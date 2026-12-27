import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 990900775847247908) (lf 57349)) (node (lf 31338833158153) (lf 774698308798349328) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416439435) (lf 7822347323339725979692) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957302051044) (lf 108864469516296) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 24740957921293) (lf 3277173) (lf 101167015591986) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 900812294920142876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916741) (lf 105561438289972) (lf 14295916741) (lf 14295916741)) (node (lf 112434676543674628493180980) (lf 15839256684) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237139) (lf 109962438402088) (lf 129757136912476) (lf 1237139)) (node (lf 12416639145) (lf 8043744272225569259548) (lf 12416639145) (lf 12416639145)) (node (lf 123709890928797) (lf 123157785346106) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056863) (lf 103358119837704) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 963875884313002048) (lf 9003074065242245660740) (lf 1269903)) (node (lf 11806208975238779568160) (lf 7896134297435675148328) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 117661569302606) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 9395896332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3342673) (lf 1099005860212703268) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8264961079325340647440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 11677368366) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 909804096918732812) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3539325) (lf 12348751928) (lf 1171471)) (node (lf 1089973376620322978) (lf 783712100559470620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164759) (lf 1008919572671742004) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 1098983324787834936) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 837764093187670060) (lf 990889780731117618) (lf 6107144219)) (node (lf 138001394393243) (lf 774711503206318120) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555800657) (lf 109964048695360) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023615) (lf 1098969576328445960) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 1335420) (lf 1099008059235991640) (lf 12953329821)) (node (lf 1630403) (lf 1080956277599633448) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 123159932829786) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375401) (lf 765703198936973348) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 6936777503711955402790) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 864770301345923088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757748243) (lf 119858445107246) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663541484) (lf 6376063012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 13153992772) (lf 9346855575561)) (node (lf 1499191) (lf 819740902410338332) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 105565330604086) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056315) (lf 1044942872669577284) (lf 2056315) (lf 2056315))) (node (node (lf 10478020867438799962124) (lf 105564055535668) (lf 1062950674377670712) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 7822239234749645635624) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 8043744292016778559552) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 16375513096) (lf 17248952513) (lf 17248952513))) (node (node (lf 29140078370853) (lf 131952335093872) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 900819992575393836) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 1008919574282502222) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162419) (lf 13153894436) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885902347) (lf 3211625) (lf 9003056034351061729318) (lf 2885902347)) (node (lf 130304812884109) (lf 927820696397660176) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 1008906378532012084) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 12819333180) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 10469269532) (lf 134153975529546) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 981894680399265820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1008906380142968886) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 1044950569250971730) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14832607389) (lf 100066497855542) (lf 1098981670956761148) (lf 14832607389)) (node (lf 106115557073053) (lf 13423149096) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258149) (lf 963886881912307796) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 801717702841630732) (lf 3326217) (lf 3326217))) (node (node (lf 100616656707719) (lf 7084306408210998558736) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 864785694777147436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 1008923972329013334) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 846777889042399268) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 5906235428) (lf 1138821)) (node (lf 10920724715757726105608) (lf 837748699420852240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1053955576127045770) (lf 954857687324721196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307833233580) (lf 115461539381256) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95117487743115) (lf 3375481) (lf 11946033202) (lf 95117487743115)) (node (lf 32439284441139) (lf 8043537106642709839900) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482325) (lf 123158724870196) (lf 16443482325) (lf 16443482325)) (node (lf 134706416615636) (lf 860290894866645042) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282159251) (lf 963862690173468712) (lf 134156257230956) (lf 12282159251)) (node (lf 33539064487979) (lf 774711498374479912) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666338460) (lf 8265105217603160948794) (lf 121510666338460) (lf 121510666338460)) (node (lf 974959) (lf 5369004040) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 105564056027200) (lf 115454627168336) (lf 1564823)) (node (lf 11806492703664705568800) (lf 7896161319033439420456) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 13825409102) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 127552744914956) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 8707628905994274553894) (lf 4630618117)) (node (lf 129204361732267) (lf 102264245534736) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 95665833541678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1564708) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3506559) (lf 134152767569976) (lf 5301985295)) (node (lf 33538930286643) (lf 837755296490618908) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951382) (lf 981901273039798324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393833) (lf 105015977639996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361555) (lf 927836092177694764) (lf 846777890384609336) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 837761893560385576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 119859653066816) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 11945787400) (lf 2105473) (lf 2105473))) (node (node (lf 1843361) (lf 113260637421646) (lf 1843361) (lf 1843361)) (node (lf 1459212463387459588) (lf 95669054717996) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196226605860044840) (lf 15033401440) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3244331) (lf 91264834125860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541129293831) (lf 3440993) (lf 9002839861568947552294) (lf 22541129293831)) (node (lf 59926403964965) (lf 963880281084444688) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953392339) (lf 11677958190) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255348851) (lf 134153237332004) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389081661512728588) (lf 963859940119330832) (lf 127556503011396) (lf 10035389081661512728588)) (node (lf 65424633159703) (lf 8264979100320919928860) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 864791192066850870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 945864786217418822) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020239958028) (lf 117658683621428) (lf 9003074058645175894072) (lf 10478164998020239958028)) (node (lf 35738221977629) (lf 819747499480105000) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 1080969471739166784) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 990895278289027080) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414891845003001860) (lf 6862891436130552741904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736546106338197510) (lf 819749698234925100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 8265105231896812109908) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 14093533220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10403029131) (lf 3244397) (lf 108863060230186) (lf 10403029131)) (node (lf 1062952877763674252) (lf 954842293893496848) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132995625029) (lf 109963645501492) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 13557555274) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1745043) (lf 981874339434151964) (lf 15570108496) (lf 1745043)) (node (lf 35737953558581) (lf 113260167282716) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 900825491073138746) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 127556167467096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 927843788759089210) (lf 9003056046445689634876) (lf 778273)) (node (lf 864795044787617948) (lf 1008916278968844328) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852564549) (lf 1008923977697722454) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 76971719819276) (lf 3244301) (lf 3244301))) (node (node (lf 6715398561535624495238) (lf 7895963147455695224848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490503876) (lf 963880282963492908) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 1080987063925211232) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 1044936275599491108) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1044950569250865188) (lf 1138823)) (node (lf 15570641062) (lf 954842291477315600) (lf 15570641062) (lf 15570641062)) (node (lf 44535523139655) (lf 8265123224305089069100) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 120959097602056) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 3506553) (lf 129754318340146) (lf 95118293082253)) (node (lf 63225610002451) (lf 774704901304713244) (lf 63225610002451) (lf 63225610002451)) (node (lf 48934106587207) (lf 14227767348) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147507) (lf 105015306551346) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 92369916461096) (lf 9002839868166017318962) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 900814494748737576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 1008908579434659898) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 129749620129800) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 123158725419104) (lf 134148203937872) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 8265105207707556298792) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 123159530176596) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 9002839847275296391180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3178841) (lf 107763280150566) (lf 1613957)) (node (lf 102816082649227) (lf 837748703581650960) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192721) (lf 102266258800686) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323242088) (lf 107764957872164) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 102265520676922) (lf 12617121852) (lf 13892722831)) (node (lf 64325524299827) (lf 954848888547082268) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882133) (lf 1008923970718318644) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 1098983325056270396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627475) (lf 1080958479508570156) (lf 8560136028093227171896) (lf 12550627475)) (node (lf 1548349) (lf 927833887449972776) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 12885917760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 13288128520) (lf 8658067521) (lf 8658067521))) (node (node (lf 1335331) (lf 1080981569252753494) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 864785690750517292) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 7896161339924160348238) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391789) (lf 1098969576328445988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 8707745999584586399782) (lf 9740061023700435124228)) (node (lf 33538124849165) (lf 113259361976336) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410819158163) (lf 1008901982364893230) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896947) (lf 882810541734133802) (lf 7986896947) (lf 7986896947))) (node (node (lf 10738606222) (lf 89619862323216) (lf 13288276038) (lf 10738606222)) (node (lf 101717107957927) (lf 105563585773596) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 109963377573942) (lf 121510733373595) (lf 121510733373595)) (node (lf 114248065300118170422165562) (lf 1044943978019749958) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 103914386186381) (lf 864791194952532022) (lf 8117450201319434911804) (lf 103914386186381)) (node (lf 68723839311901) (lf 7896044225443127574568) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 14362935382) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 127550328799240) (lf 3293443) (lf 3293443))) (node (node (lf 56628003282983) (lf 7895909104260166680592) (lf 56628003282983) (lf 56628003282983)) (node (lf 113812943986823) (lf 7822257251347178405932) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266891) (lf 1008922873085821012) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 15838576676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3375473) (lf 120957688315946) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 1008885489422041104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 963872580610506804) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867109) (lf 14094426194) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1745029) (lf 89620667662364) (lf 127557442535506) (lf 1745029)) (node (lf 66524816023607) (lf 123155772080156) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 864793391090106426) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 1062970465587028060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778263) (lf 1080966176089964602) (lf 1098986069003206724) (lf 778263)) (node (lf 516155) (lf 113260972589096) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 1080983770759037018) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 6936741460621285212172) (lf 3408145) (lf 3408145))) (node (node (lf 8486322024707295297670) (lf 756683910557270032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15570903236) (lf 113261241024556) (lf 15570903236) (lf 15570903236)) (node (lf 68727060930605) (lf 12818087944) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 990895278289027108) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 129749620555812) (lf 1335435)) (node (lf 32438747504683) (lf 79173159125008) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 1080958476622889004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 134153237331976) (lf 16175194347) (lf 16175194347))) (node (node (lf 774698310208405636) (lf 3309947) (lf 108863999754296) (lf 774698310208405636)) (node (lf 102816619585683) (lf 94568469331996) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106488855) (lf 16107044916) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 1098983324385181746) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 94568939159596) (lf 882803388868755506) (lf 1269787)) (node (lf 103916399648923) (lf 8043555127638289121320) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 13423345728) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 846767993437601800) (lf 2056439) (lf 2056439))) (node (node (lf 6509830161) (lf 14362632278) (lf 9003002015344788996178) (lf 6509830161)) (node (lf 581699) (lf 981877086065737768) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 119861129461846) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 990868890010189836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 120957419880486) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 7600923328666862616592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513271053890756624) (lf 13423198254) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419347177) (lf 12818448420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 774708755769425936) (lf 127555966140476) (lf 13892706439)) (node (lf 64325255864357) (lf 85770228891676) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054346977364) (lf 131949717749812) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 113643749955258445950943320) (lf 945863680263340100) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698373275) (lf 94568939749420) (lf 882806687940509752) (lf 14698373275)) (node (lf 68723839311931) (lf 92367298658344) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 8043735284817523802176) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 720904) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 119857707188314) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 963864884029063212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789159081) (lf 963883578008715342) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440943) (lf 990885382684229668) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1138699) (lf 3424615) (lf 9002956955159259398182) (lf 1138699)) (node (lf 11068532865973856059404) (lf 131951059927056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8043744303020015894674) (lf 109963377033268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 1062954526829281322) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 89620667072540) (lf 13556645962) (lf 1237139)) (node (lf 135802102669479) (lf 864776898684125212) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 954863184614424630) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1062960575552520266) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832378013) (lf 963870386754863158) (lf 9002956967253887303740) (lf 14832378013)) (node (lf 68723570745373) (lf 7822284270745919422504) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 1638520) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1062977062656868360) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120682653817520134) (lf 702640715028725776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151111) (lf 837764097012875308) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 8265123247394833252438) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 97861903990820) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7453250302387237781643) (lf 3482023) (lf 9002839863767970807850) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 79173159682064) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785989) (lf 12885426228) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305913909) (lf 14764728412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691175955) (lf 92363473453096) (lf 15570108504) (lf 3691175955)) (node (lf 66524279119913) (lf 7896134290838605381660) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492372788973043740) (lf 109963646009402) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852565098911132447113276) (lf 882782497342062600) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319063) (lf 12886237248) (lf 990899676335767620) (lf 1319063)) (node (lf 1564859) (lf 123156577386536) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 131954818089072) (lf 16443547845) (lf 16443547845)) (node (lf 3424531) (lf 103363488743436) (lf 3424531) (lf 3424531))) (node (node (lf 57727112241189) (lf 900814493138124816) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063694914) (lf 123156845821996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 105015306240008) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211591) (lf 1044942872669356068) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3162443) (lf 111056043720740) (lf 90119)) (node (lf 57728185999397) (lf 774698309066784784) (lf 57728185999397) (lf 57728185999397)) (node (lf 129206509461643) (lf 7896161321232462676012) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080994218402152620) (lf 111063492804616) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887652990688889487364) (lf 3309941) (lf 103366038880306) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 92369446043676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416787) (lf 1638452) (lf 16443416787) (lf 16443416787)) (node (lf 134706416615636) (lf 15838576735) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237127) (lf 11274616867) (lf 134155183489116) (lf 1237127)) (node (lf 12953526441) (lf 8265105201110486532124) (lf 12953526441) (lf 12953526441)) (node (lf 123160135155924) (lf 12483264570) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007735) (lf 107756703219720) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 981890282822516800) (lf 990900775847329862) (lf 1564827)) (node (lf 11806492703664705601592) (lf 8265069178910537269288) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 119860592590926) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 115458116829196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 1099008059235991588) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 8855256889685120040976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 954858784151732270) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 945832893937762316) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 3359103) (lf 120958627840056) (lf 1140973575)) (node (lf 1089971177395601554) (lf 95667980976156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116066455) (lf 1080977167783411764) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 882810542942093372) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644179) (lf 864785697394393132) (lf 9003001997752602951730) (lf 3959644179)) (node (lf 102816351084699) (lf 900815594260381736) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 113262583201856) (lf 53332287299617) (lf 53332287299617)) (node (lf 1958111) (lf 11408850952) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 981897979403911246) (lf 9003074078436385194076) (lf 15100813469)) (node (lf 1663171) (lf 92367299215400) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 14630748250) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 11140382756) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 9002812839971183280166) (lf 13355901063)) (node (lf 1417261) (lf 864770301614358544) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 123156980039726) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 127556167467044) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44531361898509) (lf 10939924496) (lf 115461874925636) (lf 44531361898509)) (node (lf 31339772796967) (lf 7084387479601361141788) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 7822284278442500816950) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 1062957277017636932) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164998020239958042) (lf 426019) (lf 1098979471933505592) (lf 10478164998020239958042)) (node (lf 68723570860077) (lf 7896026211044618059816) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 8855446067257749012544) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 990889780730806280) (lf 17248821441) (lf 17248821441))) (node (node (lf 24741763391493) (lf 10939760760) (lf 24741763391493) (lf 24741763391493)) (node (lf 47834057990151) (lf 100067101294636) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080992019110232232) (lf 1008919574550937678) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227955) (lf 13288128548) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5033517067) (lf 3309929) (lf 101166478721066) (lf 5033517067)) (node (lf 103365704237196) (lf 7896161305839299887120) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076883) (lf 1080963973643681844) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 13154902084) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 10940022812) (lf 14093533264) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1008916278163537948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 1080963974181027894) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 1062964968028889170) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730829) (lf 100066497888310) (lf 8560280145480326545468) (lf 121508719730829)) (node (lf 864795044787617948) (lf 927851485676027944) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852630117) (lf 1008922878186094676) (lf 7852630117) (lf 7852630117)) (node (lf 3440907) (lf 846753699786424332) (lf 3440907) (lf 3440907))) (node (node (lf 127005875314855) (lf 900812294114836496) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 13423181868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 1008923972597448790) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 101160438923300) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 120952453726244) (lf 1204357)) (node (lf 10920940896786378440740) (lf 864770297587728400) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053962173196812426) (lf 8265105209906579554348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302001836) (lf 115455096930312) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 95118293049483) (lf 3408249) (lf 11946098738) (lf 95118293049483)) (node (lf 30240126951443) (lf 8264898035527627112476) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443416773) (lf 131954818023476) (lf 16443416773) (lf 16443416773)) (node (lf 134706416615636) (lf 882810542271004722) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14429642899) (lf 981877088682983464) (lf 6936804531906789441586) (lf 14429642899)) (node (lf 32439015923739) (lf 6715389554328785485864) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160135106716) (lf 8855401027962940342330) (lf 123160135106716) (lf 123160135106716)) (node (lf 974943) (lf 115454224138248) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 1638563) (lf 990907372917112912) (lf 1564815)) (node (lf 106115557171361) (lf 8265096200508301541416) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118569510) (lf 13825441870) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473695) (lf 129751768203276) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 97867675353126) (lf 4630814725)) (node (lf 102815948431499) (lf 7896044212248988041232) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192783) (lf 100067235512366) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 105015306240036) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3539327) (lf 107764756545596) (lf 9731956875)) (node (lf 31339638579237) (lf 864776894657495068) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 1008922871206674484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393817) (lf 103360469073980) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10537361547) (lf 963864889196724268) (lf 7748479288848530505784) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 864783491727261736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 123158187999296) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067577) (lf 12348489736) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329809) (lf 1008922875703066708) (lf 12953329809) (lf 12953329809)) (node (lf 1459221259480481796) (lf 8264925065921484406828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860028456) (lf 16107110512) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309867) (lf 945847186716147748) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293829) (lf 3473761) (lf 7231970444888118886438) (lf 22541129293829)) (node (lf 33538124898317) (lf 1008916277358231568) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092925651) (lf 8265069182209072152622) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 12819152934) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728584) (lf 981874338628845584) (lf 129755526299716) (lf 10035389081661512728584)) (node (lf 93696104730989123407855654) (lf 837755300651417628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 864791192335286326) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 945864779774967878) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361549) (lf 123156241842228) (lf 882808886426894396) (lf 10537361549)) (node (lf 68723839311925) (lf 7084387486198430908456) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 105561438748736) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1044938474622779400) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 7084252365015470014480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504384708614) (lf 7084387488397454164012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 963886876812034132) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 720932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476770955) (lf 3309933) (lf 111062083518506) (lf 11476770955)) (node (lf 129754989961356) (lf 8265105194513416765456) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327672045651) (lf 12482723892) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 655423) (lf 2007157) (lf 2007157))) (node (node (lf 14295474323) (lf 1008895937198424092) (lf 15838576720) (lf 14295474323)) (node (lf 31339772813353) (lf 116558702215196) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 105565599039546) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 127550328922200) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221207) (lf 963872585778118714) (lf 909834882237677636) (lf 221207)) (node (lf 103916332482716) (lf 1080973873006903336) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564517) (lf 117661166927958) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 6272640659568023879692) (lf 3293453) (lf 3293453))) (node (node (lf 8486322024707362447522) (lf 8264898028930557345808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127556839325892) (lf 1008916279237279788) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930667) (lf 1080987064193646688) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 1098979471933243428) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1098993765584617508) (lf 1204359)) (node (lf 127555698237606) (lf 963849490866274320) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523139599) (lf 981879285088993324) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 127556167467016) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3539321) (lf 134152364916786) (lf 95118293049477)) (node (lf 63225878437907) (lf 6862963500321660567580) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426915254355) (lf 14362001460) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147479) (lf 97862910935090) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515671) (lf 92367298560035) (lf 846774591849726002) (lf 1515671)) (node (lf 94905178124558541550665754) (lf 94569274638376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1080966173204283450) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 134148203511816) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 13423108216) (lf 1098999263142838352) (lf 4362346525)) (node (lf 1153027620231151776) (lf 963862687287787560) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 131955623329876) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 846753701665669132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3211609) (lf 108862791794726) (lf 1105927)) (node (lf 129205167055019) (lf 837748703850086416) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756686) (lf 8264979110216524578862) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323242064) (lf 108864469516324) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222795) (lf 113260637044803) (lf 115461338054716) (lf 11745222795)) (node (lf 64324987412517) (lf 963856087936040988) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769431) (lf 117656066375732) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 891820491177246788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 94568939716652) (lf 9002857885863061717048) (lf 14698111123)) (node (lf 35738222026805) (lf 954855485616848936) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668512) (lf 8265069192104676802624) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034801) (lf 13556596744) (lf 8658034801) (lf 8658034801))) (node (node (lf 303139) (lf 117658683899990) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 109962705928236) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 8043735292514105196622) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 11408850980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188972292462395396) (lf 3162467) (lf 9002893904764476096550) (lf 1188972292462395396)) (node (lf 59927477723173) (lf 116557896908816) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361377491) (lf 1080959576134516782) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 909832139498405930) (lf 8255332403) (lf 8255332403))) (node (node (lf 10738606220) (lf 89619862355984) (lf 127556637229126) (lf 10738606220)) (node (lf 101717107957911) (lf 7600923335263932383260) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 116560447045686) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1098987173548294214) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 12215148598) (lf 9002893916859104002108) (lf 121506572230797)) (node (lf 33538661785629) (lf 8264979106917989695528) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 14631370842) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1098993765584617480) (lf 3318163) (lf 3318163))) (node (node (lf 30239321546759) (lf 8264843985735028801552) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023060679) (lf 7896044227642150830124) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 1080980466855444564) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 16375513124) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476885643) (lf 3408241) (lf 127554758180906) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 1008885489690476560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 1008908577555300404) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 1564760) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295474309) (lf 774711505823563816) (lf 129756465823826) (lf 14295474309)) (node (lf 66524279136297) (lf 131951865233436) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 864793391358541882) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 1099005865245966440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778255) (lf 102265521111098) (lf 945863679793578052) (lf 778255)) (node (lf 516151) (lf 116559507521576) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 1080987069293920352) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 765688907835981836) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 774698304234946576) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 6375637000) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 1044938474622779428) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 134148203937828) (lf 1597579)) (node (lf 32438747488267) (lf 6863008529720864587792) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 94566322470956) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 76972189581324) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907479523466) (lf 3375485) (lf 111063023042616) (lf 774704907479523466)) (node (lf 133603213631667) (lf 8043555121041219354652) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 983092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 105015709204536) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378259) (lf 819749701120606252) (lf 8117459203021131530290) (lf 1946378259)) (node (lf 138001394393267) (lf 8264916056523206393896) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 927851487286640704) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 91264834125832) (lf 2056431) (lf 2056431))) (node (node (lf 6510092321) (lf 14631067738) (lf 1062970465587003480) (lf 6510092321)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 123159664394326) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 1044912086343942156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 127554489745446) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 7822284257551779889168) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 113261375242286) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 115461539381284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 89619861766160) (lf 129754989428796) (lf 13892968591)) (node (lf 64325524299813) (lf 7084369465202851627036) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248956297302) (lf 102266795671606) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950943288) (lf 107758515585092) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 94566322036780) (lf 9002893914660080746552) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 7084369471799921393704) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 8265096213702441074752) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 14764703752) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368227) (lf 1080987066810892384) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1008900880973856812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110461640) (lf 8265123242996786741326) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 11945787428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885787659) (lf 3506535) (lf 1098969576328855590) (lf 2885787659)) (node (lf 103915460059277) (lf 9664659472) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929188018558074372242) (lf 12214255668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1098983323848310826) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 819744752848519196) (lf 13556711498) (lf 1269907)) (node (lf 135801968418983) (lf 13423050780) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 8043744286519220420662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 120959097602128) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 981884785264377910) (lf 990895278289256508) (lf 121506840682637)) (node (lf 106115557187757) (lf 8265006128515753967656) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315726437) (lf 1638524) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 1099005860212703240) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 6346436645261274316816) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093634) (lf 900825490133614636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 981902374564741206) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 97862440861732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3506545) (lf 8707709972986590625834) (lf 1155085)) (node (lf 131403384938639) (lf 6346436651858344083484) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206611) (lf 954868679756480564) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 14967079004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838659603) (lf 819747502097350696) (lf 15838576728) (lf 5838659603)) (node (lf 66524816023593) (lf 7896161312436369653788) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890978005) (lf 109963646042170) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792886373586534460) (lf 91262015537160) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319055) (lf 12885450816) (lf 1098986069003272260) (lf 1319055)) (node (lf 1564855) (lf 131952670539816) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 131954818121840) (lf 1892455) (lf 1892455)) (node (lf 3490067) (lf 107761535320076) (lf 3490067) (lf 3490067))) (node (node (lf 31338833174537) (lf 94567664025616) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328513094792527882) (lf 131952938975276) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 105015708942344) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227975) (lf 1062957271447273508) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 990902974870536228) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 95667175669776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 8265096202707324796972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080994218402152620) (lf 111057050353672) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887652997285959254020) (lf 3342709) (lf 107764085456946) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 7822176177757792567324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 116561655005236) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443654372) (lf 16376127604) (lf 16443654372) (lf 16443654372))) (node (node (lf 1499287) (lf 11275624488) (lf 129757942218856) (lf 1499287)) (node (lf 105565532897448) (lf 1008892086760243228) (lf 105565532897448) (lf 105565532897448)) (node (lf 1008927827197329564) (lf 927843786141843514) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007727) (lf 108856349065224) (lf 1007727) (lf 1007727))) (node (node (lf 1826971) (lf 1008911880586788928) (lf 9003002008747719229510) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 8855364989270316662824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798663) (lf 123159127523406) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 9395961868) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 93469628776486) (lf 4630585349)) (node (lf 102816082665643) (lf 819734305072136208) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071978770998050958) (lf 963865983540690990) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 76972190007308) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3383707) (lf 127555697705016) (lf 3154255887)) (node (lf 1089973376418857106) (lf 783712105391308828) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951430) (lf 113258019799092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 891817742196850748) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107127827) (lf 11544059948) (lf 9003056040948131495986) (lf 6107127827)) (node (lf 138001260109979) (lf 95668786282536) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537232) (lf 116561118134336) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1958079) (lf 828755793682972680) (lf 1958079) (lf 1958079))) (node (node (lf 1319057) (lf 1008919577168183374) (lf 9003074085033454960744) (lf 1319057)) (node (lf 1728707) (lf 783720896652492844) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 131956428636256) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457321) (lf 828753594659684388) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 6936804525309719674918) (lf 13356032135)) (node (lf 33538124898341) (lf 13422952464) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 131953073193006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663525096) (lf 127550328922148) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 18143082815497) (lf 927831143100301328) (lf 13154058308) (lf 18143082815497)) (node (lf 30239992635415) (lf 900822190524940316) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 8265006136212335362102) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615723) (lf 1062957271447494724) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 1335348) (lf 9003002001051137835064) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 8264961092519480180776) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1008911877701107776) (lf 1990885) (lf 1990885)) (node (lf 141303352131776) (lf 1098976173398310920) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88255274414894044227608610) (lf 6198808649475800924176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736550504854511682) (lf 7822239236948668891180) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080992018976014504) (lf 1080977168320561230) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375413) (lf 13556596772) (lf 3375413) (lf 3375413)))) (node (node (node (lf 80396297311661228071944203) (lf 3178861) (lf 103365502009386) (lf 80396297311661228071944203)) (node (lf 129754989961386) (lf 8043735258429244735504) (lf 129754989961386) (lf 129754989961386)) (node (lf 48933972369477) (lf 100063880069172) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 13154115652) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 10469531676) (lf 720976) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 109961632743452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1080963974449463350) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558109) (lf 1098993770618060882) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117414157133615939724) (lf 864793393975787578) (lf 8707854098070271393852) (lf 8117414157133615939724)) (node (lf 105565801365676) (lf 954873083440300072) (lf 105565801365676) (lf 105565801365676)) (node (lf 7315693637) (lf 116561655300180) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 882782497342259212) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 92368640737296) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 927851485944463404) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 1080981566367072342) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 101160975794212) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 127550328799268) (lf 1335429)) (node (lf 128105521160359) (lf 109960826880016) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 963864886311043116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 12818513928) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3424633) (lf 120958225186866) (lf 86321394720901)) (node (lf 63225610018867) (lf 756690507358601244) (lf 63225610018867) (lf 63225610018867)) (node (lf 1098999269653364932) (lf 13422788660) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443539668) (lf 891817741525762098) (lf 16443539668) (lf 16443539668))) (node (node (lf 12282159239) (lf 1008898686447255592) (lf 828760193340211250) (lf 12282159239)) (node (lf 67623924949035) (lf 6862963506918730334248) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 963872582892437562) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 120952453365768) (lf 909407) (lf 909407))) (node (node (lf 8191210140627507527822) (lf 1638595) (lf 120952453791824) (lf 8191210140627507527822)) (node (lf 141300197728441) (lf 954855488033030184) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040927463) (lf 117661971955796) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 134149814779916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155205) (lf 3490133) (lf 101166210285606) (lf 1155205)) (node (lf 129205167038635) (lf 8264979093723850162192) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412305) (lf 8264961095818015064110) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946257) (lf 105015708942372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956871) (lf 89619861889040) (lf 108864268189756) (lf 9731956871)) (node (lf 64325255864371) (lf 109961632186396) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 1080980466318344244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 990896933999181884) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12550643867) (lf 981879287706239020) (lf 846777890921480248) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 109962437492776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668572) (lf 131954281152576) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067569) (lf 12616957960) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 1008923975214694486) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 819749693805723692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404873) (lf 16107143280) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326251) (lf 1044926379994693668) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 8560136018197622521894) (lf 9740061023700435124228)) (node (lf 59927477723179) (lf 109960827437072) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211795902611) (lf 8855401021365870575662) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 12819185706) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 1008895936393117712) (lf 134153572876356) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 837755300919853084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 13423263798) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332411) (lf 108864469663814) (lf 8255332411) (lf 8255332411))) (node (node (lf 12684861595) (lf 10939760692) (lf 7748515319844572790844) (lf 12684861595)) (node (lf 35738221912093) (lf 900822191330246696) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 13826064462) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 1098986069003108360) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 900805697044971536) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 900822191598682156) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 8855419056655101018196) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 14764703780) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624254603) (lf 3342701) (lf 11409162282) (lf 13624254603)) (node (lf 1433647) (lf 963849493148254224) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 927843783054671924) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159669) (lf 1564752) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1286277) (lf 1080953531236483100) (lf 16375513168) (lf 1286277)) (node (lf 66524279136309) (lf 117658213859356) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 7600923351756606799930) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 129749620613208) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 981886984287633466) (lf 945863679390908484) (lf 221199)) (node (lf 105565801250972) (lf 109962438049832) (lf 105565801250972) (lf 105565801250972)) (node (lf 6778560549) (lf 117661166960726) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 91268860657676) (lf 3326221) (lf 3326221))) (node (node (lf 8486285992611741450374) (lf 8855193839290336739344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839325892) (lf 109962706485292) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722712109) (lf 131949717815408) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195205) (lf 103359462211620) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 120952453791780) (lf 1335431)) (node (lf 15570763945) (lf 1008885487811067920) (lf 15570763945) (lf 15570763945)) (node (lf 100948774286038799349235726) (lf 1008900882584829996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 129755190755336) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 103366441533496) (lf 6346382602072256233604)) (node (lf 92487031319406406334308386) (lf 7084324429206577840156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587159) (lf 14630469684) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 1044940128856637490) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515681) (lf 92369916493864) (lf 846774592386596914) (lf 1515681)) (node (lf 94905178124558541550600218) (lf 7822194198753371848744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1080966173472718906) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 11140382728) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 13825761358) (lf 990907372917162066) (lf 6509830173)) (node (lf 1153027620231119008) (lf 963862687556223016) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 14228062292) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 8117414146134136815628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3227993) (lf 11140726822) (lf 1543577607)) (node (lf 129204361715851) (lf 900825488254566416) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513262256791076880) (lf 900825490267832366) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132323209296) (lf 111063492804644) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 12617187388) (lf 13892706443)) (node (lf 33538930286629) (lf 1008892084880834588) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769429) (lf 1080987063388209204) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 909834883244310596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627467) (lf 107213927415852) (lf 882806687403638840) (lf 12550627467)) (node (lf 35738222026797) (lf 963862685005807656) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 8855365002464456196160) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 655368) (lf 8658034785) (lf 8658034785))) (node (node (lf 319523) (lf 1008926174237950042) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 11543150636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789388457) (lf 954876378753957966) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 846770192460890148) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188972292932182022) (lf 3309923) (lf 8707773021182350671910) (lf 1188972292932182022)) (node (lf 59926403915789) (lf 117657408552976) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 837769590141796404) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 909820589593149482) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 756694358065217564) (lf 129755660517446) (lf 5570453523)) (node (lf 135802102669491) (lf 8265006121918684200988) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 123157516910646) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 111057050468426) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805813389) (lf 927841589735833654) (lf 1098981670956695612) (lf 10805813389)) (node (lf 68723570810925) (lf 900825489865179176) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 15034024032) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 134148203937800) (lf 3326211) (lf 3326211))) (node (node (lf 56628540153895) (lf 8855139796094808195088) (lf 56628540153895) (lf 56628540153895)) (node (lf 118210990497927) (lf 8264979109117012951084) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 1080980467123880020) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 828760191729549348) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624369291) (lf 3441009) (lf 129753781469226) (lf 13624369291)) (node (lf 96218744414351) (lf 1080943083460100112) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 102262903357492) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 778328) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116558702723204) (lf 92362466721827) (lf 134154512400466) (lf 116558702723204)) (node (lf 35737953542185) (lf 10469965852) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556701) (lf 13423296570) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 1099008064269221996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 102265521143866) (lf 8117513256112264724548) (lf 86441664369572614215221262)) (node (lf 516143) (lf 117659019165736) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 123158725066848) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 97865930522636) (lf 3490065) (lf 3490065))) (node (node (lf 31338833174565) (lf 6715389541134645952528) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979639883) (lf 117659287601196) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144620) (lf 105014769303560) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342661) (lf 1062952873400696868) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335443) (lf 3260753) (lf 1098999263142838308) (lf 1335443)) (node (lf 58827831894059) (lf 7084369458605781860368) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 837765192095268910) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 12818939916) (lf 16175194319) (lf 16175194319))) (node (node (lf 774704907278172292) (lf 3391869) (lf 12348686392) (lf 774704907278172292)) (node (lf 133602945163411) (lf 8264916049926136627228) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 1015860) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 101161445818424) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378251) (lf 837764092583575587) (lf 97862441107506) (lf 1946378251)) (node (lf 103916399583387) (lf 8855211866882985787432) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 1008916280579457088) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 1044926379994693640) (lf 2056383) (lf 2056383))) (node (node (lf 1319069) (lf 15033720928) (lf 1098999263142838360) (lf 1319069)) (node (lf 680003) (lf 1008898683561574440) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 14362280022) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1062926485121859596) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 129753513033766) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 8265006115321614434320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026216531) (lf 116559910174766) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 115455096930340) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 819744752043212816) (lf 134153036005436) (lf 7600842263877932630150)) (node (lf 11363464596172608782372) (lf 900819991501651996) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1794139) (lf 8855274924974350483510) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 990899676537126980) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 11678277678) (lf 945857082723811384) (lf 1286173)) (node (lf 33539064504349) (lf 900819992306958376) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 954868682172563520) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 15570108424) (lf 8657838145) (lf 8657838145))) (node (node (lf 1400995) (lf 123156242038880) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 94566321913900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992019110461608) (lf 981897976518230094) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506479) (lf 12348489764) (lf 3506479) (lf 3506479)))) (node (node (node (lf 5033271307) (lf 3539303) (lf 8707854085975643488294) (lf 5033271307)) (node (lf 130304812884139) (lf 9664692240) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929206032956583854226) (lf 954863182198259764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 12819251250) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466515) (lf 837759151358033948) (lf 127556905664586) (lf 1466515)) (node (lf 7010591510958326464662) (lf 954873082634993692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 8855401025763917086774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1130536563082215610) (lf 115455096979538) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12684861581) (lf 1008906383028650038) (lf 1044938474623008828) (lf 12684861581)) (node (lf 106115557187741) (lf 864783495485456424) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 954876384122667086) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 747674506507878412) (lf 3227913) (lf 3227913))) (node (node (lf 96218610196615) (lf 756683905725431824) (lf 96218610196615) (lf 96218610196615)) (node (lf 7896134315035445444742) (lf 105564659515436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 981902374833176662) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 990889780730806308) (lf 3375425) (lf 3375425)))) (node (node (node (lf 15944059559947) (lf 3539313) (lf 7453367404769078444074) (lf 15944059559947)) (node (lf 855780147877691534) (lf 756690502795198492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832804051) (lf 1008911876090232884) (lf 14832804051) (lf 14832804051)) (node (lf 112434676557187077582389332) (lf 15570821224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691175943) (lf 837761900606865448) (lf 16375513176) (lf 3691175943)) (node (lf 106115288719529) (lf 8265096193911231774748) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890977949) (lf 113262180548666) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 294920) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 13087801408) (lf 9003002007648207601732) (lf 1564833)) (node (lf 1564847) (lf 11275272232) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 13422788728) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 108861046964236) (lf 3375389) (lf 3375389))) (node (node (lf 57728185999399) (lf 7822194185559232315408) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519691862294538) (lf 11543707692) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057873069) (lf 105015977410568) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260743) (lf 1098986069003108388) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 115454224498724) (lf 1106053)) (node (lf 57728185999369) (lf 819734300642934800) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982089117834) (lf 954857687056285740) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302050988) (lf 12818448392) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 86321394720907) (lf 3252619) (lf 111062620389426) (lf 86321394720907)) (node (lf 1466419) (lf 7895963154052764991516) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 117661166649396) (lf 14832804037) (lf 14832804037)) (node (lf 16443654356) (lf 16375513183) (lf 16443654356) (lf 16443654356))) (node (node (lf 1761431) (lf 11274838056) (lf 134155988795496) (lf 1761431)) (node (lf 1531963) (lf 85770229448732) (lf 1531963) (lf 1531963)) (node (lf 123160135155868) (lf 8043744288718243676218) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007711) (lf 111055640756232) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 105564055994432) (lf 111056580640842) (lf 1237135)) (node (lf 11806492703664705601568) (lf 927833890268758056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798631) (lf 131955220676686) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 120955675049996) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 6936741474914936373286) (lf 2483134469)) (node (lf 96218878664843) (lf 7084387473004291375120) (lf 96218878664843) (lf 96218878664843)) (node (lf 1071978770998018190) (lf 1008901980485484590) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 105014769303588) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3473791) (lf 129754720993336) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 819740897712701468) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 963886874261880884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1112522164304265398) (lf 945860937725395004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107389979) (lf 11543273516) (lf 7231970454783723536440) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 819747494782468136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 117660629778496) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 882798990016725000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1581217) (lf 1080977171206242382) (lf 1581217) (lf 1581217)) (node (lf 1459221260487139394) (lf 900815594528817196) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196222757368004648) (lf 15033368672) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162411) (lf 846767993437601828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 891803995751956615) (lf 3408225) (lf 8560118003799113007142) (lf 891803995751956615)) (node (lf 24741897609229) (lf 954873081829687312) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 11677925422) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 129755190755364) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 120959433146436) (lf 44531361882121)) (node (lf 65424633258023) (lf 102265050841116) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 8855301946572114755638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1098986074036666436) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020038606860) (lf 548916) (lf 8707908139066776682552) (lf 10478164998020038606860)) (node (lf 35738221977645) (lf 819747499211669544) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876131) (lf 1008911877969543232) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1044936275599491080) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 702640710196887568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 8264961094718503436332) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 1080977168588996686) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 655396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597722763) (lf 3195245) (lf 107763548586026) (lf 9597722763)) (node (lf 129753983303820) (lf 8265096187314162008080) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327403610195) (lf 864793387331960884) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 13289119814) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286291) (lf 927831143905607708) (lf 14764703824) (lf 1286291)) (node (lf 1515577) (lf 109961632776220) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 100063880609846) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 120952655151192) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 270363) (lf 12483584058) (lf 9003002003250161090620) (lf 270363)) (node (lf 105565801365660) (lf 963880282695057448) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693605) (lf 116561655332948) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 76971182948364) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 7600815242275805528080) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325892) (lf 954873083708735532) (lf 127556839325892) (lf 127556839325892)) (node (lf 9224444023324234301610) (lf 1080981566635507798) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 990893079265738788) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 134148203872292) (lf 1597573)) (node (lf 12349415590) (lf 9664102416) (lf 12349415590) (lf 12349415590)) (node (lf 1695823) (lf 963864886579478572) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 6376062984) (lf 7584211051) (lf 7584211051))) (node (node (lf 95117487743109) (lf 3449251) (lf 127555295051826) (lf 95117487743109)) (node (lf 63225878454323) (lf 756690507627036700) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 13825065012) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 945860937054306354) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 1080956280485314600) (lf 828760193877082162) (lf 14429642887)) (node (lf 67623924883483) (lf 7084324435803647606824) (lf 67623924883483) (lf 67623924883483)) (node (lf 794719) (lf 963872583160873018) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 127550328438792) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 117661167280214) (lf 127550328864848) (lf 1318945)) (node (lf 869299194305118368) (lf 954855488301465640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 119860995244116) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 828739303156154380) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 103365233573926) (lf 13221601413)) (node (lf 129204227498123) (lf 8855274904083629555728) (lf 129204227498123) (lf 129204227498123)) (node (lf 62127843434513) (lf 8855256906177794457646) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 105015977410596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745239183) (lf 92369916026920) (lf 111063291478076) (lf 11745239183)) (node (lf 33538661834789) (lf 10469408796) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348821) (lf 116556554731572) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621122649) (lf 1044940129527726140) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14698127515) (lf 1008900885470511148) (lf 8117414170323392626744) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 11274715176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 12885884992) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067553) (lf 13153894408) (lf 8658067553) (lf 8658067553))) (node (node (lf 15101075617) (lf 1008923977362178134) (lf 15101075617) (lf 15101075617)) (node (lf 11953940565910645915652) (lf 837764092583641132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404841) (lf 1015928) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375405) (lf 1062940778772611108) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188959098322862084) (lf 3514795) (lf 9002857875967457067046) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 109960827469840) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361361107) (lf 1008901982096457774) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896979) (lf 860285396771553322) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731948684) (lf 1080953530431176720) (lf 13288210502) (lf 9731948684)) (node (lf 93696104730989123407757334) (lf 900825489059872796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1008916279908368438) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 108858027212870) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832345243) (lf 837769597188259894) (lf 882808886963765308) (lf 14832345243)) (node (lf 68723839311917) (lf 102265856147496) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 14228717652) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 120952453726216) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 85771570872336) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 102266124582956) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1008922872817385556) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 15570108452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11476787339) (lf 3285391) (lf 11409227818) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 963849493416689680) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076869) (lf 954865381221548084) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329415221) (lf 778320) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1745053) (lf 89620667629596) (lf 14093582418) (lf 1745053)) (node (lf 35737953558569) (lf 119857237147676) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 8265006138411358617658) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 134153237332056) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778267) (lf 1008908582051905594) (lf 107758045757508) (lf 778267)) (node (lf 532543) (lf 109962438082600) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1008926176720978010) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 93467883945996) (lf 3375377) (lf 3375377))) (node (node (lf 8486322021408760414342) (lf 756683910288834576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15570903238) (lf 109962706518060) (lf 15570903238) (lf 15570903238)) (node (lf 68727060930661) (lf 12818571352) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 103359999082532) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 127550328864804) (lf 1204363)) (node (lf 1400875) (lf 1080943082922737680) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1008900882853265452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 129749620613128) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3219847) (lf 107764488110136) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 900814493943431196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254343) (lf 15033172020) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 1062954527366152242) (lf 7986896983) (lf 7986896983))) (node (node (lf 12349341846) (lf 92367298781224) (lf 9002857882564526833714) (lf 12349341846)) (node (lf 103916399648939) (lf 7895981175048344272936) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 102262903865402) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 828753594659684360) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 14228414548) (lf 1098993765584666706) (lf 4362346513)) (node (lf 565315) (lf 8265123222106065813544) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 14228095060) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 8707709956493916209164) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 11140792358) (lf 2617319431)) (node (lf 129205167022219) (lf 105562780467216) (lf 129205167022219) (lf 129205167022219)) (node (lf 1513271052884099088) (lf 105564793733166) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192107241) (lf 111057050353700) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 756694357259911184) (lf 120958896275516) (lf 11745222791)) (node (lf 64325524332597) (lf 1080949679992504348) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691900407449987498068) (lf 123153624596532) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66527500640313) (lf 945863686705791044) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 94566321848355) (lf 7748515317645549535288) (lf 14698111115)) (node (lf 35738222026781) (lf 1008898681950601256) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 927847084676726848) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 14093533192) (lf 8658034753) (lf 8658034753))) (node (node (lf 352291) (lf 1080983768276009050) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 954857684640104492) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108474212521) (lf 8265105228598277226574) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408175) (lf 93463857414180) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1188972292932182020) (lf 3342691) (lf 1044926379995037734) (lf 1188972292932182020)) (node (lf 59927477723149) (lf 123154966773776) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 864791188308672564) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 105014769680426) (lf 16577896691) (lf 16577896691))) (node (node (lf 10109185075051814371347) (lf 774708756574732316) (lf 134153707094086) (lf 10109185075051814371347)) (node (lf 101717107859607) (lf 864776898415689756) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 12214796342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 1044946171204460618) (lf 16846250203) (lf 16846250203))) (node (node (lf 12684894365) (lf 954863187500105782) (lf 945859281747066940) (lf 12684894365)) (node (lf 68723570810909) (lf 105564391079976) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 16107765872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1098999263142838280) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 702640714760290320) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 837764096744439852) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 116556555026516) (lf 16846266603) (lf 16846266603)) (node (lf 3473723) (lf 846774590507466788) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13624500363) (lf 3457393) (lf 134151828045866) (lf 13624500363)) (node (lf 131403384971431) (lf 1080943083728535568) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262711230532) (lf 109964048203828) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528306044981) (lf 14765514844) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1237015) (lf 92369915904040) (lf 14764703832) (lf 1237015)) (node (lf 66524816023605) (lf 10469998620) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441861204) (lf 1008916280176803898) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 9395339272) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 12885426211) (lf 9002956971651933814852) (lf 1319067)) (node (lf 1581247) (lf 119858042454056) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 123158725099616) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 101164465455116) (lf 3522833) (lf 3522833))) (node (node (lf 22542605918217) (lf 6862963493724590800912) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081278475) (lf 119858310889516) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 1564680) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162439) (lf 1098981670956531748) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 1062977062656868388) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 7896026197850478526480) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532684431) (lf 864786790262145070) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 882810539720867852) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907479523460) (lf 3416479) (lf 115461069619256) (lf 774704907479523460)) (node (lf 837769598262853778) (lf 774704906136551452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211661586583) (lf 954876376337989684) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1044940129259290680) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 837764099630121004) (lf 1098976173398556722) (lf 3959660571)) (node (lf 138001394393259) (lf 774711502937882664) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 109964048662592) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1062940778772611080) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 16107462768) (lf 1062977062656868440) (lf 10805813393)) (node (lf 1614019) (lf 1008898683830009896) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 14362312790) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 1098955282677694476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 134151559610406) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 8855301925681393827856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 117659421818926) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507124990184) (lf 12818513956) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187857) (lf 837759150552727568) (lf 108864805060676) (lf 1187857)) (node (lf 11363716799950966136882) (lf 100066027552796) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398278219) (lf 900825490804703286) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 1044942878508122180) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069837) (lf 102265520603188) (lf 9002956965054864048184) (lf 51129237069837)) (node (lf 68723570860085) (lf 100066832859176) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 954868682440998976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 15838576648) (lf 17248952545) (lf 17248952545))) (node (node (lf 1466531) (lf 123156242071648) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 981897976786665550) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522863) (lf 12616957988) (lf 3522863) (lf 3522863)))) (node (node (node (lf 5033287691) (lf 3178857) (lf 8707908129171172032550) (lf 5033287691)) (node (lf 130303739125901) (lf 927820696129224720) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929206034056095482002) (lf 963870381587218484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 12819300408) (lf 16577880275) (lf 16577880275))) (node (node (lf 1728659) (lf 864780749122306076) (lf 129755928952906) (lf 1728659)) (node (lf 9076653869361651925158) (lf 963880281889751068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 963870383869182006) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 1044950575089516626) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832345229) (lf 1080963977066709046) (lf 1062952873400926268) (lf 14832345229)) (node (lf 103916399599773) (lf 864783495753891880) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258181) (lf 113263120416846) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 9395535884) (lf 3293449) (lf 3293449))) (node (node (lf 127005338443943) (lf 6862945479326081286160) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 864785694508711980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 8855446079352376918102) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 1098976173398310948) (lf 3408193) (lf 3408193)))) (node (node (node (lf 15944059559941) (lf 3195253) (lf 882798990822244394) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 7084306414808068325404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 1080969471201902644) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434528969722038816768052) (lf 15570108511) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 864783498371137576) (lf 127558113624156) (lf 5838921751)) (node (lf 12953526455) (lf 954848890963263516) (lf 12953526455) (lf 12953526455)) (node (lf 121510733455517) (lf 116560715481146) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 101158828146696) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 927847087293972544) (lf 8707908145663846449220) (lf 1269911)) (node (lf 1581121) (lf 11275305000) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 116562057658446) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 111060070252556) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 7895981161854204739600) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 11543740460) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057823917) (lf 107764957872136) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293511) (lf 108857020432420) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220a979c1a107254bc60d38392a5df00f497381eca5db15dc1de52eb8352045a974c0450b3a0f8a973c0b70166007a1d6c39707594b96287873d0a4d116e1d2845aa5c70df405791eea597041c96552e1823e050a96fc56f0b814b760ca885102861e163f487848a57143c29552db896a12c45c852d98b26170296bc61b0c32155a96ac37b020a0b72969c19509e2143c39a928f0d724b46424888d911e2232967c50f032a13c429352cd8b2616f222dc66708b54b2e28d86a107a612aa22dc0e508b54b261d185e50aad0cae1bc832a8f5b1f6c3d652c781be1172962c59b0b2e1c9a961c2571ebd4b061d280df08b54afe1d2845aa57b160401c85a700a64aee431875f90861d7a95cc10505c54ade86b90e1082243b2923c1bb0b2607aa8edc0a506e6185439c8431248e18d43dad1db0f694ad605282728ca3161c32882c70a7e07643ab8856865b0de419652b3825a0592958c5e500ee08fa957c72b0cea1bd2141c37d05054ab61bb81a1071d4aae7b78f79049a3e2a954c55f0b4d4a9e13f92a58c4e188c2ab43a9872e0ea2951c1b700b6088a299c73f0a654a865228adb01022f8a1cac74307294a7e79580c71eed4a7639686f4a537041c254529980520eba94bc3790cb219741945295836e018c11143af8aca0eba3f9c8430fe54a4e0bb817f022d4a462ba86848dbb15242a586dca38316748e0528f896a149a946c3770e8606bc1c8528b8e8606bc1c952898c2a0dd40528270a50f227444f8872870f1cbc1b7819b069e0e1a942c6150be218ca941c73107094a062878739086214a293fc1ab072546c6048808b236200f400f527d872e15941d552198ac6008c90c520b8ac61bac2fc42218ace173c0db805b2416088493dd1d90f2146060d692568f831d0c8c040d3912a1f02067c0d302f6033a8c0c517035e14ca7fecffd0ad6159c8c04ffd9ff6158c7fe52799f8207dc81842cd86e60b3293bc0250756013c93ac75b0fd948ee1b7923aa4e700941d55271874200fc05d83e2a4df0b448e0429d803e042414e82e0a4db10c42158a50a4d71f74934c8a50f69499e4239265913e1dfa931c1a724c3041c08b525f8e72143c309841924bb18d492dd1db101d49660d59257815e034204fcfc7206a07dc79a409b8136002404f41ed837607b292ac06d081147060dd91c0a4a70ddc1ca52518ae216f2927c16d019149361d081ab01a200fc05883e2a49706ac06944c982421322924c6150c69491e30a81cf04e5109628e80bb08494916036840aa4871b4c22784daa483143c0cd923b0a5248fe3f2884d909e213291ec1ab01a148ee0cd8388a47300b406c801ea46f04140d382ff022d48d63678127062548ce1bc86d90c321c9a918c5170a0214c2917c031077148b633380e5054548ae057922983560332906c53f241a17e2913c561039148962c4803b0795488e0d28116a44307dc90fc1c700a248763c9875b912e1d6a90dc61f0c8148660d992178576094c0e5521590d21e52909c205038d484637485f8a41f00840638082a41b219444a8852a41706cc0138255039548262e685f4a40f02540a581550319481618e818ca4070eac2fc92018fde21a64438868a3ff0aec37586808e9f1d3c4408680a3fb1a9408882e0a3f718e431b8726a3f3199436d82a4a3ef1a9408884a89007021440188950ec947d601783b8a3e7187432051f182f605e4141871f05c547be30f8282a3db1afc3e488a5111147ae0358094a3cb145c29945fb874647922fbc593041a0b5c02081ee8a6f17ec29b85f6a3d30454322c113031918fe31f87150c89479e2e685f8a3cb179403b8408a3c71b6419451e18a72169206cc0db01b20632212c6290849477e1be8280a39f14743148428a363052c0aa808b031a03640dd8097003e052c0aa91b0a37706fc8dd479f8a3a10923abc7570f3d1ffe42187fe8f4f473c3d351dd8e1e18d445191db914a21c23fbc89510051d263a487f690170e7c40551d9912a1e9a3fcc7f91009475e083818ca0fb173c2e6907c904f1d3c41351d58b020f22430c5a70e971d2c43051d38b4e14ec33e47f98e961fe28e8c803239f2254432480b8af2122c1de427d86fa09f23a9c75310151f0e3e187a9910e1ea28e6c5830b4d472e33e84b90d7d4726425877390f21dca305c10b021e007a303c60b0a86181a084c10d0212007a8e3c1030202007a1c9c3770725471605280caa38719042b78642a38301140f74cc986ba06841c94b4786de0e1a346c0dd05451a1e34685450d0d2cee59d82f705d20bd45a34b3b967633241758b5c96770bb417c8b3aa37f3dbc12a9074a37b3d7c7e8824f1f65299e12a8f8c94c729a453384b314c546ee06e865d0545445e0bc817f02c944460ce910d820a045a7f3c17b030205927efd14505763f9a0e3c1b3038d3f5e0dd854b053607c27eacfd51fae4442154d10d1fbe0aa415a8fd89fbf444c1558fec9faf3f5c7fb82ab222d3f567ea82b705520ad47ef51b7a36e0adc15a8fd2a3731c5c388812d06553f5e15682b91fad46d67df82b3210544468da8fd5a2220ac415d8fd4a2233fac1579110a36f3ef415d90a8a36b3f8488582b3226544a66ab8d5508622912886d10d1fc60abc89451b3807a46c6020818ca35f00bc1de51ad805a03d28d5c257049a3dba8d4c24d04a63eca8d3c19b0709) (ReplayFast.packedGroup 6 0x1e144504f7384aa3dca9b5c0b101a14da698a8528a49f493c0a253678b2607b29b2c57707694d8e30e92e8a6c31cc45a3535f8b2210829aec12f09b94d6e3098416a6b316741f05357a42a17e2933c19524cd4cae364889f0c2a086443892690fa24cac138535590f618d29a9c1390db613729a8c3cd084e4d3e38f84aaa69b064c9a5c73b168d4d263ba87e4a68f02bc8ef53458e7a2d1a933d28124ce05129a1c84d0f794d060579322a67f1cf45a3933da47e14a299dc0a7082d4ce642e8634a66f01b404e487d8fce21f299ad0a108e6425a999c1ad23c94cc6992852aa65f068c298532d815e0332995c16d06294ca63098634a64f14a4992c84d10f54c8e30f91dea64318a48ef531f8c2e09ca98ec57307694c6e065928fa51e18d23c0c7730f014c6641387f0a62f1b1c2635287a50e1bda98ac6f72627216c4235311a5024c068e480ca8f5b07fc7e7439586ee0e523c5c7ad0f154bd64298844a5df068492952d38ea21e1a961c591257315bc2de52b582ea2152953c0c90c664a3e3bb887ca50b187421352838ad24bd293bc56f259949ce30e863aa4bf0f342555241814e032a913cfc10ad23f4a910c61f04fd484607286670549481e003801301e946c601691b0a40700b4903429d86f60a728ffc5750c0147c61cb9202a3a715748e9428183760a028eac1bb260147161bd92b88ca306d432851a786fa4a9a455c39724ed22a60119220914f06ec97748a5896a4b4a451c735251d227e3969284913b15ac8ff48998ac6484244bc36f24812256215925e911f094c961488786ea4ad2440c36f25050ebe1cb83ae844309541104879872e49ca43bc7410c81132628884c890df05f48f8484f87324752421c1b3244d0e261b7838884e30dd4138421f836e087a111c1b7044520f60cb91c48a53143c29443c587320f121e5c39907950b3e1b982ce83b306d40ec427386ea09ca137c37504dd0fee1cd83fa85970dcc165431186e20c420e4c1b3039107160d981c4839706cc0e5429783720a5a14ac1b905291fa61b791a6870b0dbc1c2438386de0e0a1c0c36f07010eae1cb83aa874f0e5c1d34445873a11121e3c399078d0f261cc83c888870e7422144178a2a105a3bcc7e90ef11f9e3f487e68f9f1fa43e747bf8fd21efa3bbc7e90eed05d6427817481af213c06b482d909e20b23c1c84f0f05205642788148fb7213c41e4775909e1dd2002c7db00091e6e3ed879a8edb1f6c3b647618fb61d823a8c8430ea1207e421881e8ed7210c3b54829908620a242ec87910ed204e43c88128f7721e43dd47b390f21eca3d2c8790f491e3e447878e8eab223c3aa47c7911e1f1a417c88f105d216e44f889c9077227c41d47d3913e1f4a3d8c89f0f61214e45288528ec722943b14839914a20e2407c8a5101d1f4645287d08f9322943e4485990de2202420c86f108120de43788369037221c40d4807910e201a3b4c8870ed120ce44b88329033225c40c453f912a14fa3a3c8950e8d208e44a88228e1f229c387485791561c3a42ac8a90e1d214e451870e8da32264368458b90ba162a3c7c8590b151e3642d858a8a7f214c29f478b90ae14fa3c3c8550a7d05d63c681748ef71e2c0ba47798f1e05d23b1c78702e9035e3bd80d68eab1de406b40658ec60192002c75500091d463a880048e9b1d3400247478e8e00123bfc1950a1e14a4423889f0efe4b8290bc1b30ac6485a987c031090e0ef2189c37106250c561b88314898f1444263449b8a26126a20ac5150829106628a841887fb0e6c1fe43f987360fe2223c39d088d149e28785268a4b143c29252ed873e4bb2972c19b25c914ce28b8532872b06bc1ca51af873e46ba94dc51b25354b260de92c8a58f0e94963526f8b3a49ba940c19925014c3639e923aa52b174c94a524587464912918c1a3246147e60df91f8a46b0dc491a525587464952912c399244948be1cf922ea3eb0e7c8fa52438a32490a8f7c37d23dd478e1bc91e284ff0df413f428586fa0a12214c51d085108e60de8238847b06f411e423b837a08ea985c3a3235d0eee1cf83ba87730e7c1dc44d78a32135a1dbc39f076d0ef61cf83bc876b0e7c1da440d87461032203c3a3080d10161d184048d1b06fc34644238a3a108a210c51d0841109e28e842685bf0dec16f42e386f60b8a172c37b05c90cbe1bc832e86530de4194432786f20c9a0f7c1bb03dd07ae0dd81ea83e306ec0f8423f837a08fa14fc1bf053d0a8e0df82a288bf0e9422f4459874a11620f4c1bb03d10f861d083e0895b146c25644ab8a3612aa254c51b09510b761bd82dc85c30dec1704cc986f23322153c1bf054d0a860df82a0854b06fc1524241837a09021f1c3a107c50f7e1d083de87b70e841ed43dd87420f72204c3a30811102e1d1840a88bb0e9422e44a58a361292253c51b094d0e461bb8390871f0ddc1c745318a2e14c226fc51909bd136e28c84da89b3146426c44dd8a321372297c5170a5d14b628b852ca5d30e8497452b1837a4ac28fbc51b23ed48b60df922ca3fb0dec8fe45f7837617da984c03110154c1e2b88684a60b187c321530381a200f40f6428183d207bc2cb8280a60347040f7859307d94bfe06f80f48f131e240ba52fd8ae216f497dc54b0d091e8e44787a28f97223c3e552f98c3e18f297bc1a501a14bd633f83ad0fe6)) (q (ReplayFast.packedGroup 6 0x3bc1b354d98cfe535e42c8796a9ab193433f54d3831205f408b54d18cb64b1aa67c6150c6553361a58880a9970dc43648852a993532463b833918d1532619f834b19d1531e19c80ff0d360a2417482cd11021f243ee54c58e764de60cb9378a9874e740e354c1837a06ec13f46618cca1982165c69505120bb416554bf8d921bdaa11c01f25ce508a0efd1df050608a40ef8556a97b06b429954bb82f61e7a9f1c0a927c552e61ab8cf28c7b1c4c38f863ca96f069c1c754b5804608042b582b92967014ca58d21d039152be01b802500a649d41d454ad82721b6c26d543f8e5e50faa55c0ab015a007a9a4d349071152a608f86c90625529e35182e4a94b1cbc2728528a9470d841c953f3833210b49f954a18d3603fc167549f89e60512a4ec4f3171d526e1008fcea93315b41d65313a6261beaa4bcf2b214a08147de54958c1612aa91cc06b037a48e2a49c06b0139524634a82cea34b522c8d2948d0d6e523e7c482551f9d52367bb82551f79469688286b7214d451ea4691470d6a4692a46c6b10d6e452254dca9b1826139c54f4a9b89ca13cc54d53298b464ca2a45cfcb21f609547c254898d8e4da2533cfd314ce4422a43c6930d79521622484a4a907001c008809ca53b1b1c274929ca903068c280852ea8ff0de4096818c9ea302e430e8f50a8fb04b41964de98e221b5436c91c30aad36d66da842d14d1297e52f8de914ea10b46e24a5f94be10c42178dc094bf29c42158a5ea8e318a405d8426983351c460c547b848e38a2a3cc2471df951de7df8f79048e4192a3ac3e504214d16a228fd48d9f086419a86cf024e4d1418a87d30fbd51ce035946ca8e330542188a00a8df067c9b5546d8bb608f23d9d26b04e11ebe0cd93448dff086419a82590f5e1ecc93487e304e21bfc5a3546b94b6369c2188daaa8d30ba4512546789161a22a32c19725121cec93487dd0711518e0408f5ea84f04842758142a7d71b3ca1345c590a64faa2e1c5c30a821712927c1910eea1e0c9275461814e064421693bf28bf472406453ef8e7206649f747cd81fe1a6c0ba87cd0599517605b81e50505516e07480f1003d1dee3bd80c8a8b311242545449a89204cc14f543b8c5250eaa2bc27d030e0b92a24d22d28920a82a2ac7430a61514e2f1823ea8a31b1c37b5429a852050aa27c2b31e8151366d384f315e9512e38c869f0d4a4b0426d54498cca136aa20c4ef2881204e409884aa88f0b7434f82a4a46b0a2491a544581ba0a7aa21c1110955510694e9313250150fe29393130de94da63979368a87b4b9c141543b81760a0aa13c2192512509c18a5439884a4ac49905437826e1372a1ac11701e2471a953c72d032217c404092a6a8671c4438a84dd286306043cf542f85fa494ca16c7130e2a5072a15c8a1028950a63c187d8a84f1f4c3db51eb805a47aaa12c02d01291dfe279877ea847089c8ef5421820e497aa0fc18109b9506e0ed827f04fa1c7ca0d47538832105c2c0875307f950760ed82832837061c1715419889247daa0bc12306254ede1ad93b6a82b0894990c0bb2641504e04194118eda1fd2a07c223006e1d443d5540d8e961fb2a05c1cd0b3e084aa04c02f25d9501e36c822d06594f861bc93e0a80b4c4c29354038302034224ac7db02421b1c0ba8495098d402e93281449e9f1cf47a7900b112d500609784fd02c94ffe0d29256a7fb471c08b53fb8a86153c344536d847a08e42f2936c909320bc4244f5187a2109a78dc3cd07cd3c267a88f0903f23c6a805c20120154fe617f928ca7ef2d1c0a293f58f061f929f9c0a701914fc69ce83aca7df184c05392a6a77b43ac1298fc6a76f4ef4112839302ee05ec9db53ed8e8249fa094c1290256007a41dc10709551dee3b9877a902320ec40853eb90e218ca9f4c59f07d94f5e30a80a5102e203c3bb87bf10e24f5a9f3c615014a211442592690ee621749ebd28927ae0322436c76d10d94f9634e8726a7c7185c20b53e18daa0cac330c6610e4d4f7e0d093dd8e820e4a9edc61704e14f660d092b2a7af093c31953d58b4e4f4e3a58792a7a31f94426852aa77304b49dc47538ea61e1a9e7c02901094f362f18240a7971b6419653c9833a045a9e3c0a50c2a4a9a9b0c35126c14f163a092f0a78706449df9385868a4e129e0c0a501914efe279872f0a514ef611287110e2a0cb40c09372a777212c42e8773108a49a405286152492221c0ff80caa77308949dbd3730e360cb29dac5db0475475e28d91d6a7671cc49d753b18e82190a9d7cb47275b1bdc9d5c85b0fbd4ea607680e7003d4e9e0ed82e3030e47ba9d2c21906294e8e3a1936e8ecf02142d3874b0ecd4cfe0cd933ea6634cc431953a188924a6a98ac739262a4a029cfc1cd0421188e13e82830c4608fa9cec79b0fe94e6e052821901924a249ccd2690edd4e5e04780cea72b02a420c526789e6499a9c9c74126dd4e4636d84dea6df069c9b7538f8236050a933c195086202049409267109605b43b980c8a71b17fc2ab538b811e022400f538989be1374224850aa70f1a6c07f849aa70b047c27992dca7070694066538188624cfa9bfc10505c14cee309933aa6fb02949bc537b805a025a9bccb47269203229bbc261019d4dd605680d0a6e318549b85373844a477a9b8d34d10fa18ca9b7c30324a54db609c84dc9143) (q (ReplayFast.packedGroup 6 0x38ac7184dff9c86392464d86b11c7d37d6146885f2a1e37d46ff8ed11da6543c64d86b11d9937fe1bd837d06ee37fc7068ef31c3207cc0f483050066384ca5a8e9e9c3300ac0e487990fe60eb42398ee89c1b387c015837b06ee326c18281f303921e643af8e351c321ac47064e1f9d36326a6fac28d10be543c70f8df51c76391c0c4872109560fb47748c87092238cc76f4e47807200ac10294b29c7700ac42f950f1da2081471d4df98a9607aa6fac66b1c3e37e4a87837906f60df472381f31c9e07a40f580110a9209041f68df5061231a2723c02b1c773a5c0e44e1faa1e3acc6ffcebf1bfe081401180392965380e2a7868490bf543c1bc83771c06217c7598e311d16391c1cc81b3055e3b1c7518e4f0d0e0d9c1b28dff09060574121825d004600e475b8e1f2a22394242fc85f1c5138ce32d80df09064afa715ce3f2a1e38cc6f88039004a390c2c08e910d0e1fac24187491c7612441e5485f86f20ddc0158e531bf20abc7278e2b0aea217c1b282431d85217e015950f1d4a3aa46fe885f075a1184232868b0cb63a9a715ce4f0056543c7698e2b1c31393e1bd837d03e607ac2a0854b1c9e3bcc1028e189c9f0de41bb8e4f1d5e536c3454e4f840a37da6fcce031d323a5472782051bf1393e727802b1d873a5c0e34e4f86f20ddc12194f91c9e09141b28e889d2f1e643f98e91875a11843434e8f86f639661bb83049ca7380c1598e5c9c8f38c41598e8a9c4f4fc40e44cbb99760722146c28d1c4d38d601c80529c4f3974701c37906f60df4700c2a1053e152c427c01303e10a361468e7c8af701ac120429182c60992147c05b01050a36148857b1bfe38541468e030056213c0f9828f0e921fac1d5484f9cb200ac6fa82490f0f32ec0e3428faa1e0dec1be81e903d600cc00885491c02380c204840f109d0a3601583971c8e06e41f985cd1c4e38d4146828f0f0d391ea8785811c01389e38e83790e4a0dec1be82431c4e15242f381f1002208e271ac02b039632ee3cc828f8fe60eaa146c37906f60a3c1468cba9c4f0de41be8243049208ec726457b9be20a46a87837906f60df472981f3040a07a40f58e311c66391c01980110a9215ec01282411c4e0a4471a8409081e213c3a487eb10f10a462e7839703720de41bd806307561fac29f874705260a4465d4e539ca6543c7334e539ca638c4746c0251c55394e01c80231ca63b0ca8d837906ee210c0e382af04863a8c1b1825502ba387a42fc0230072217a72dc0392a3539661bc837d1caf179403b82409ca700ac715c03919bf21e442fc7f50cff1d8402943b19c96543c1bc837b06fa337c2a085590a8615142b985790aee07ac0f881f3006600440098241054e549c72b83b10cfe3b4c7798e991c923bd472d83990b0206e401185cf0492071c3c887490a7e0f2c32a848f257e3b9233fc37906f60a9c1be82410cfe3a347158e951c9e3a5c1cc85810366008c2e78249038e1e443a4853f0796192c747467f86f20dec15381890e4206e43268e5309564afc72c885f0cfe119c764485f8d620de41be82410b024af42d38e271d22217a72cc64d1da2390c76f80230566124423380d503921116a8a84449ca73b3477483990c9a06e41bc837d0482160477787490a7e3a444278e59081e17342048e529ddf1e4471f8ed980460acc4214e918b020e6476c4e579c96543c66f85590ae615e42bb837d06f615040f581f303e20de42a180110482151400982a72a4e00cc00383b72a423ba4766837906fa090472b8e3f00463bbc0db8581073254a474882b310861e4476cc7490a7e213c2e985cf081e102476c55298c9a3a42a93ce191c2a38047098df11bea37e42e783990b0206cc124864d056614fc3c881c4aa43543ca905525aa36071aa91c75f00a54af601192bc8cff3b447198e8d1da6008c32682b30d6219fca6b8842aa431c840c484ab0e2e05f46a88d590966121c2988d5499bf548466f8e4aaa43392c9eac18902fa0dec1be93d5248d547e2e983faaa3b001c1de53d5841a045a66fc03119be0ef23fec8270ff934362b093d51085337e390950f031212ac1bc817d06f60ddc08b93090902511418281f32a42337c709951f1c19337e01c8cdf1dd23bbc7488e3f0566008ca8e4cdf86f20deca9180231c86392471d8e2b0d62124464d8d0d0512337aa91c03900a61d6c3c995231de6390c74a856b05660722a91c03900a61d643a485812a320f2c2488ee4aa435484766551f9c3237e4a8f8df0aa433b447198e8d1da6547e35882b319355476421951ba43a014aa8cc55d0d624af2a8bc515015205d2a88c05b01aa54440e3551590521e62a89c7470eb2014a747c48f257e3a3aa88c7510f31543e1bd837d1d43167402281f09d373a6c7508eef0d663ba2750c6b70d6a3bca74dce9b1d3e1ac4750550d8a92542e00881f0a48b176492255098022025aa83d3f5028554162b9930eaa0701743cc876b01090f162c083c4aa03132c92254ff80c6174c1fe436982c60da2a7ec5d90c0153ee3df8856a9c70de41be94e2a9f30de41be93b4a9ef05741b14c75866e31d2a7ac86d010953ce02d8084a9e31da43ca54ef8cb653b62b88688a9d7057c8d654e98cb61a2aa73caab15520ce455c54e58d62326aa71c06b047153862c080390795537e2c883e0a9bb195406a8444a9b7) (ReplayFast.packedGroup 6 0xb5c0f753d183364f42b14c06902a20272b13c1a923c958963f587490795588e18e80730c45588618e823eac3f0bb417b8bbeac3b0414911561b830e0332972d2e5247e1fa29e8c73d27a21fa2b0cd2bb00a1585e0d59252ac2b1acc8d05613976e302433a8c06ac2355dc29554a983b652a2b07c02500a249d443c560da5a214aab05c0af04f95826b04834b06662f62b04cbcb067e2f82b03c0af033e0342b02c06b0131580e02e81b8ac032ffc5e7833917b957fe33d8679183557f60bb8181019957ee19f8bcea847038415151b196be0d6453f474d837646c20dcc1b90e991e2e1cd878aa3e35304a1141dfa54a077a3e6c5130f9937a638d8de8853b154c14e4e2b8aca47c233ec5630cf9228e39588a290bf38ac42f548989ca5222706c6151c1957e6a479104a7df10bc9f7549f832a527a9b8c73b26e14cae1a1932aa6fb065c9be477f867e1dfaafbc4732bc106160718184a8bf0664a2f556f8ada55baad8c4e72b61568e2b095a29d37009c74d551786ea545a9dcc35f277157d60cb93c0a4cf0d64933538183324e02af6c56d2bd957ce23d8ed0ab8f1d04929554b821a571a909c023242552a6082954a9df300ac77c5401868a52a29b0c19326c1068e0d19400a77f06549df55f1835249823f4c73d0fd151ce12f9472a9a3120ca6855ef81624a12af6c02b075557ae0df81bd2bd30d941b695e7825a0cbaaf2c55f10f14cde0179336abc72dc42168b78abc315a41d655df8996102aaeec0d901e9510e3529442abb716342c78726abb315cc8fa531589e64c52a51c1a12945228e25a88a2abaf1a5416655d580d6019c8ef48138a52204c20c55d3825e136aae8c1a30a5d573e38f871b0cd24b5aae6c04307b9572e392871f0a36043c25595c9807e0632ae3c1e105c5526e103949a882b029c2168414ab8b439479c80c71f09570e0cf80ad031906160c281832b831984152451d8a3a02c40c655af896656baadfc333066e2ad2adec289057d56ee3108556ab731c6c3cf545f814a10c4a2f9280912f1cf444b5455814e10bc3098418835f06bca2a44d180ea1344205556f805655baadbc06b047d56d6309955cab630484ad855b3833210b4a5255b1832a0512ad7c735290d56b642887e7261956ae12f8098a81b1244a6e52a9a81a4aa25c4cb8909662e2aad4c65d0d09569e06e80f4ab4b0574a1255a3840a0722a6bd4d7039156862a785450c11389e0158e26ab3f01ac11e559d82ba46b2acdc761100154ce2349532a96700dca59559985a20a82acbc57723e956560ae836ca5330a8c19747858f0a215a33ec6e90cf922661cb84751132480494c4dd58cf23752ac9c01701e922a601b88a8ab231fd43b6828eab1f10441e452138ac2484aac6c561038d562e2ed823eab1319742448df4ab0f066c39e8389247e4b92ac2d4110755560e2798da28e9b0e6cabe80d50e99560626284c3256955fe01892ecaafb12fc76f557b8cba55e606e82a4a7ab0b448dd48278ada4f521e4c03b0b120f223a6c8270e9954464039510aaef4b4435f480390060ff2abac5170a32140a3a7c74f0fe138c62a08e30aae7325c55784e7192955c62bb930eaadf0eb49ce93d49133093c44c556d8a2e1464283556b80220252ab4c5e90df5559e2a183bca98700aca6183acaacb02a49ed556385c60a8291dc8330fd91ece39e923b0152185c3d955618e76184c0cb842f2abf4ce41c4555d8e7210c49409325a64a18d2aadc0371155556639d8382a6734ce43f1555783361cf436384e506965334aaad3ab0de9116606f8458aaa7176420255518e5e1beaaa7c6db02720cb29d7c7310d8e4eba759c5cd0aca3aca9acc04526b1228e28784ef0ce6228caa6d2d10d79552e18082e2aa930e9ca0685a4aa8f1adc0fe85a6aa8b0b447eb82a2aa8718ac30055418b265432a9fc59107bd54f618b82d1053d54ee3fe8442aa7307cc0f65537857609440e555358d6212daa99c4bf1b1d54c62ed825d0c1154be2a581eeaa5b1764204552b847a15240f655298bca102aa93d3d3038d548602e8082aa2b140c2858ed9825e137a222c2050c9603542228ed8aa2301742e683faaa1f173c12792a2aa1b0b440f754db8b02169a9fbc2d105454fc608384a6a7ab00ac0e54ef9804e008c77c52bd845604d41934ef5805a03d4779c01701393bbe98c83ac86d3132c96341d584c20de41bb836883a706d40e981d525a53ba60c993f69dcb096ca714edf81aa19542234ed38bb21822768c57529d13b363f388929d931cdc1c44ec78bd20992761c5cf0be93afe00880989d6f002c00b80969d670eb490085f49d5f0de41bb836501220d9a754c017053d3a9e14681f71bed3a961bc837b28893a8e01b80529d3f153c1504e9b84aa071a44cc5cf11313a6690a85f49d2f014495d85a49d2b16042d24e91810a21b48f34e8b8ff20fea725c7ab0ed653ca146ce4b27aa0a32729c02b004a37c2728c15d0139393e93a83ac9c930ae40e44e47804a0eb493a80509c8709ac13185db04811e2e2e9878b252938fe3b08e349c7747641114e318a9218221d8c37906f60df411d950d04710a361d8828d1c5738ac2b0855f1c6138ae75f856d1c850a361d8828d1c95387e2a486009c3315d43418e138a9e1802706d4cf0f6a221a6ffc5d924a937d62ba8682851b0a3442f8df51bfe)))) (q (q (ReplayFast.packedGroup 6 0x5cd68628fcb2e6715b43c3573188563532b97c73b0c655cb685090f90d6643f2998c73926615cae0cd873d0a5648fc3d757298e7618c2b93c87d26950a3e123828ead6f0e841cf83e88def1b2408f86f6ad0f1b1c09084ed098d1bdeb4386f6960f04ccb5b4acb960e0ce41a88aca960f2c1c19b8d16ae4b06a438a91e4ae47113c2855721aafe0fc2b8fc5752b515ab63e395bcac1b5a84b56554d8e6a5532ad7c6750e6a12ccb0695ae948727644e4c9c91485154e1518553238d44360d483012219575eaeb816b06255c7633984b509de50fab1fc4b32c7d5c6e19f8ceaac6f3b34b1b4a27837a098a505ca4306ae282a0ecc03b03b127264e489cb068a289ab8cc33d067e2b62b7dc7372df5312e05380a5189522861ab88a0ad8f5b1c69856e984b65ba24e4c33906a22722b8bc6750e56065c17b94cd2e2b3b34a4357138baa1802b88cc8105da332ab87c19b0a55584639a869309665842a34c3cd2885290608292ea943b039422e4a07940e28745204a07a8d20bdc1788a06a8d351a464d570d81fe05d2b85c8530dbe1ae2b84c4311a59204e397881293b327641a58351138d27664ec834914315c1e0c99706943f1a4c50f5707869258faaddc71f2b761af2b82c0df09195c0e0068019012d5c061e88046aa13001ca8456898e361c7cb4456ff8b6a17fc31f56fd85125002b7dc72b1a8d50162799404adf308ac03c544d8e6e0e12677cad519de0d146a34d05866e34128aad44d1b5d447e88f82af201d444e7f6911305664552b7bc59507c55adeb5b84deadeb197415156f38162108ab1fc7372c7d5ade26e84510a15487e011921ead3f1134254561b8ae65a7aadfc1792c355256b549494959b0ccc1a4834b159934460bc96b6959356fc6888ac906ae31ca8c4c1bd04cd461e17b8cd0a2df461c8b791892a664632b78c32b04815bae06e96eaac7b58f455356ebadd652aab77c4ed1b41317e3498c5eaddb1594b0756bd83260d24b5e93f502815bae2a982a2aad32a841a88c28954b0d241a58aa48e471c9438d87230e2a55a2b74c32f06cd17762ee8408adcf1c9439196c980d2019c0c655e3abc62792a58c7250e4609dc13c94b0a40b1c9439196c92d1e4812b72c007001202f2b71c0e306320a7ab70c03f07bd5b7e2ef823cadbb01cc0c65569a58a07c2452c4f30e6a19cc25a88a5259e167c423863f10b655a2b6dc14b01395b6697b81872445500e0bb9402adaf0e941cf848cadab520c0f856d383020cba558c6750ce62ac2b68c1bd037e260cb248964ad9f03dc17248a18d8e13b409088a0ad9b4c0c17256cb833258f2b64c5df0475188e00880b70c455b1e2768d28ad8b17c464e56af89fe5abab61c2e7041d515e0de81bb037e515aa13c349284d5b0640a87e4ad7f04141809222ad7b064c1a48384ad7706ec10756b9833210b4295566185ee59825d7c19306a22204766801a9143050c45092ae95272a4c5488337175d2a4e1a4833315250b7e17082df021a07b2b5bc18701a15ad62dc863ead67112c25456b18bbe567aa14d4cb0d920d1444d86f48b1b16342de5401a8020d1408f9428ad3f16342dd55bb879a5a7a35ec6252b75006e39586730d79003e007801b01392a561ab8a94ad5f113cae956adad52155ab55c4a9094a043c1ef56a9874a0e84252542f837e0e94333855690df0bf4a1781db10dd24d649989350aad5a9e17b8b08ad4b0a6c195560b837a06ecb0556a3850e19a2b50c44b25355a7e22584a4ad3b06a4299569b860207c2b4cc19910255a5e33986f4ad2b02f40c65693832a272ab3ec5b32cfa15dc1f84b8f8cf219d45c7569189de2ffab36c4ab2cda1292b47c06f04795a366be8d670cf23232b45cdaf0cf23272b44c4df02fe12b2b43c8a102855a1633d8c9aad0719d43398b32a97f001c008819f01390c463648310a80b5014a5f5671911a216c33a9670ad0319d4596567fab3e08f403780ccacfb16cc31f567b862e08eab3ccc43085a30eab3bc7350a5559d608882e4abc7147caf153138e6a19d498956738a7e1d62989c4f3277e0d5c98952dda5ba14a2b38c6f30e061af2aa8c85b2aa159be0bb84daa5cb13cc1a892e4acdb042c22e566b82fe0b9299ec73d267a1fa2b34c7390a55599e39c8524ac471f2c16754b1ac460632026d4b10099586601c96191d29599605892f6acc74764951566186924b92b2fc11105c5597601581c8acb71c549b7478780561e1a793c02300563c9a8f6d1ed294153c60ce809aa93f064ca15c35111010a3e013828f29e2071a0a4c121285651420a3c14702ce05223c2c50f0f0a527a3bfc72f0efd596623e94ea996b4ba4938827c99470f7c05b827c942f328c50b842d1969287650e82ed141527b60b1836c93cf27b44f39657885627aab2ac04103dd05460348150aca701b404c5651a4220b92b27cd930be2365ab26c5f11a61592e2f88d5aac9304e41975647808a07b2b22d27500ad58ae020962aac8700bc04e56418be22dfa6a1c0372c1d34d669a842d1a8558fe1c28ecd0d7d553633a954d0a55375633a8dd4ac7b1a5445156238302588c13e563b827204bc1b5563988921232b1bc72b0cea1af2b1ac5f7031955ae003956aac3f587c5e482e917bd58ce0ae809aac631d7c3d5415182a20252b17c3030b8558b600396288f3b1e743ff9224ac57) (ReplayFast.packedGroup 6 0xda476a57cb88fa0da227bc5110a1e13dabe4c46d075a4c64be3c5110a26192c22157c58a22144c236864b2f8a0eba27bc6e909ed5f1698c8442af8712e401c88310e920f1abe0c06700da1e7a1fcc5150a2217341fc57bf80a21d8441043c58a2a144c1e257bd8a2a1444289850f1b42360c6cc922f0a5e0f340bc84a6af771cfc29652739aae35346aa873f24e5550e28a850f104a2064aa18432af2f1454287979680c34764030822302461d1abdcc5cd07f921260108050893759a4424849aaf6f13cc1a89380af6b1ce429457b3886210bc650533d83364cf2709c5751c264a42bd8ca451aaa10b46a6538d8bfa4e32bd7c5db0c115eb603b9528af4b0114bd254bba97614babd5c1a90a5d5ea638a8426af4f003400c8098a36746cc0f857a58b3a0f7a93dd27b03955e8e35084aaa8a70c7ca2957a18a92150c2e0579f97fa2ed4bcdc67517fd5a2ebcd96852d155a36b469685190a19d46b25635ac6a47bab42c6732d09198e331865f0e4d5e7634e87270cc612b2bcdcd97192219d46ca5799aa5a17ec05991deaf2f57b4bc98432adc354fc2c896e1008a47babcac59303dd5e4e40d87eeaf23196432b8726af1f083496c5715832e1cdcb8a8388af1b06441ac8081028926be4d7978b935a516a98fc0a9263d5e2630b81cf110d5e1e2b785baa27b184c2178632859b065c1665139a27a450c2369138af0b0f3492f9349830e109a166d34901950a2e14582ccaf070f341f7577f8e725dfabc0c7090c695dfe0cc84310a555df600c840a9da7127c02183e080af1d0430e80b123861904769879e80ab015c0008054aef743f4881846f21995d96bb285c2aee31d0ca514b8f971e5dc2bbcc0c71f1933eea648cfaaeef43f4158908aaeeb15dc1dd577381da039c1be92e7031a04ac9d4577199362e3433d8ba2aedf06ec142576d832e4e72bb5c30122215da60cb8b4699f734841998cfaa9f714541ba861729f609cabb3d34901915d9610785930b755d8ebb08bb317b60d2c5f75761aec231dc1a78c8caec30d1c1aa8d20aebf153c346575d8a965b82badc5410a92180abacc42f2989154e0df8101020a154ab9ec3e1007e1e7ab28c031076d34de088944323ee35acb284cef8e361c443204ced820a0b925a5c5770c0116561d0859495a72b4c67683451a6d29fe53f8b5f068a2d2a564cac919dd5bee5cf84ed151534766bb8d1d06a22b8a367c19b0d9d5ace2b69758ad5f17a4b9e56a18e6a5beab2fc69d2d654e5630b9394abef0094afb55a38046568a74dc5671d35591e36996aeab031a74b50505f8d4a597a6b5c59d2c8d35a62889580892b144424a4d619ac235a46ba84af1ad5335e82f8cd72eb634ba66bc2ef05f6335abadc2f319813eb67d68cd199a20bcc17d8cbe99a333441778d1e8b2b16542ab57318e6a149aac8c5f3237f48041d351bdab220eaa7cbd72d0d6a1adc8834f599eb23e5a8d5d1bd1f6a46fc1238f8a9ad3358425a8d689ac3358c6b284b31ac13dc65f88bf908562fea7b1c7a30fc13d668d58f591ec609247b84f5984aa3d62b97cfc72ade4302b3fc56f0c093e860bf84da997715b40158cba9ebb3d741258fa09e233c445bd45978b2e07aa993c739264e18ca7d6cb5516da0bc459e4fa59f5a5cda7b9cfa51e553d9e7b382491ee53d9e7b3824f1f6d417e5be8b5705e22cfa80fc1a5019a02bcb3f4fb5a37a09248df4f1f9e3e44127acc24f04ae3ed278fcf3f040a3f42788cb7908562dc2787cf0f20be407c0fb8f589e1f3c3c78881f91e3d3c3e1028f0eaa3f56fc911539d9f5a4d2a823cb5b168a0bc45ce4fe9ae62355a7d6c87d2e5d3dae031951e9e8f07dc0284f1d84a209147b54f179b2636442158d7e9d6700947594f0f9f5e07fc80f4bbf85f60bcc5df4eff84023c5277dc827273a57b2103c56b221107f61038f171e1e3bec0fe8efe9e2f3c5c10181f51e393c5e78b8f46840f3e9410381fb04023eb27d2d0471f4a07fc7f45047840a07dc82357598aca157c80f517f8ac2159c2b6917eaeaf02bc98157558b2e07b278bc1f91e2d34362c181f91a195d4e0129282a44f489c2b5856d21995d4601c88aaae9f1d84027404d83ee0132826c64d0d0140ee837824921f53d2e3d68f3d1e963bf23d6d03b0f5a3e8a81dc20503ee40ea7f9cf3d04063bf2779c00b1de53d2e10281f91e293c6632586809e033fcc7a58f0103f23c627f9d04d1fe607fc7d3504d83ee0814826574d9e7e3bf4ba5c2491e455cfe0fb973eae933ce481b81f71f955d1e875824920d95d1679c90f903fe40da6b4c4b11ad15d0e83990b9048a3f3a28ecd112806034428e96e0a01b3ce47e5820521f12d9e5b68b6909662d9a784d00d1e11415e5b68b65096a2da2806d00d03fe08147d4500da01a07dc82b404d806e0132b9fc0372e7d5d0613b96deae7f159c026c02300993d4e23284731ea5591643c80252c8940ce01c803720654d5e12a9356943b199c50e573d8aca3ff2792cf2504923bfa99ccfc704aa3e028d4d1a926715cee83382491f8133a67e1824920d10cde19b8acf17b60d0467451a9a35241d41228fd0ae73092c8d59074a673419485d82491f7d41ee39d933926993fd62738d8e866f3fd41a6833717993fd654b833515891f5e3eb87bb2ac93e5e7cb907b048e3fd2476c8ed09ce26dab9bc73b0711)) (q (ReplayFast.packedGroup 6 0x145427b44b985ce57c2032c4fb28b205e4297400f873e0194222922f073e111406d821f001e13ecb1c44458e2a1c4cbc243cf8a9615341eb8862801f019406d873f043e3a1c007839f0e2a353c23083cf08420f341eb83b50b761e321cfc5131b3a3a1c1cf86730a26367a1e7cdbd1b050e7e28a85131b020e7c06d821f00ca144c22284fb2dae14b4297943302ee05ec1ff9243084e26642ab83cf1aa111162898d8c873f036c10f8e870a261c5429684fb0cdd036e74385130a1e26cc65080db088a0f346f086791961036e06d8ca11366087c03285130a1e0e7c22283a1079a0f441e789ad1b9217b4246883509c213fc6f18b030972100428785132f1512e6289850f135a05a4369879f1a121c7c35e96a3280111164d980db07d10e7e06d89b307d20e9465089b3043e0194289850f079a0f441e789ad1b92113c35e855707fe1e7c05a89ae81b732844d9821f00ca144c287839f1b7e111406d83cd07a226b46e48451089e0ecc00f86bd080202d43cf40db873e144c28784b9135a3724228844f076611e435e870d084e100406d44b988a611244d58862888b36fc65089b3043e019474385150a261c2c1f284b91c1e3b742228ece8973144c2878ca11366019410f8dbf1d0e1c2c1f2851509722094be38e0b2f863b2a25cc5130a1e36fc41984b88e170e7c289850f07de0f341e883cf135a37242f6848700621c2c26d84011b3136fe0328dbd88c236ee01883bc9b3304cc00f4d839b0611cc23884671d7a132c75c4d839d7611b423a8edd09963b9a650ce870a2a143c6e185150a1e328433a8dc09af356042ab478d8f1a3baa4d9c50f1aa9218e35e8421084e0ffc0c397a30aad20de0bf81872b72137a41ac181083a137a10fc50f043e1d52418c4a7094a061c38f84269057144428785131bb21c7c94d421f8f9e087c40f929a870b4eb41c2481f8e26589a40ed77d0aad087e10f87cf8a2614446cc421f8a2a1e3c7438787043e0f343e7421f843e06a4297847907d1087e0d491e50e261c542559349043d206e28a87cf8a22360a10fc5150a22087c6d9478f8a22354a3c6c4731d811e1e28787558a223682386c42108461c6ca0f470b89ae136438d94308da704e49c8466f9b3a367c3398d8c843f1454288821e8be75a2421045ed8da61b5c2ab458b8c3a1e7a25bc56b08d61bb415d8f18888b00e4be387fd078d10d628983c58a1e366a1d3c07508150a562c7869d0aad087e6de86731b7d034e017806d012d003e743800f0c5e034c28a850f0866207441b829481a7383c743800f0aba0e9c720400f81a63a0c21a957f00ca4c3c00740db8172007a007c461073e0194743800f0d62087c41888232f8e120471183c5006248bc25b853b0b160f441e683cf088a155c369924309ae036c03a801e8b17162c92a84d709b21c640bf84a88b1714542898db8896f14542889245096e14b438a94bb1b79111628989b2801f3a1c7128e0f090237bc230855d0a1a144c76e97c710561e6c7208023088a484c0b895a31d26090c74e82bb037e03740078eaa878b1d2441183c52f8e3b2a21ac0d31d06019474385150a1e4c3cabf846109025ef429d95432f8e382c76e80c7043e10d440d88348a77175c2ec84d689ef362c3398d888977206c3fd40d39cca3a1c2ae80d2896f145428885130a1e37641e68dba801f00b40ae9629001e47a4a55809a874f081431785150a1e10cc4108819103e1e6c43388632b4616ac2d286750a7217ca1b4c5150a1e0fe4219817390322012032c0650ae615dc73a863f02e63a1c358806506d218bc2b98d790a2a144c6e297831bc90da62bb8e82852b1ac4289850f0975087e289850f2a69080e28a850f24e505ce03285731cfd05c61018e4881af090c04d40659cca3a1c06b806482df1454287862f0865035e2ac80d39cea144c28784730d620e9c91d84b680cb3a1c2a28e7f0ade39e43f584f70fee019470b8df307f200acbe28e052f96382a032c7ed10321fac3fb85430ab2145428780252f923a0c1fc84350866031c0328e1b1c7a540471b4065817e1fac3fb83f90ab20094be4854500ca01243c382430492087a032c5130fd61d2428a83c7036602fc3fb83f90ab20094be487f1106e21643fa879b0ec20e5c2a2816f02e205cc3aa94b500a607dc069853b0c9a5f34032874701ae0da4121821f9c4219bc036806b1ca9034e3ea85130e9214541e3879b242e06cc06983970ab21c34385870702de05c410f82b3104e09242f683150a7e0a542c587cf059d087e3dc81730e1a09cc3ea85130e9214541e3879b242e06cc3fb83f90ab25f248ec83970e0e05bc0b883130f1e0da406b800500ca173c10f43698e1a1c2c448878d06d11e3e0d9870d0e1605bc0b88173049217b4032853f0e8e035c3c64755817e223428987490a2a0f1c0d987f707f2156401297c90f361d841cb85450e1a1c2c0b78171296a014c0fb878f06d2090c2f6853f0c9a1d5400280590cde388671197cb1c4119be0af942486d306cc3fb83f90ab25f241cb8545104e19bc29f85eb06d21c2c38085130a1e472a337c53d0cdd5f360d987f50f361fac1cb85cf049214fc413866f8cde38aa14ac64d05660a5273cc55910f2385c6f9802b24f913de27b847308ea3b9a27bc7f110823a0c27b8e789dab11f4963436988c211cc23a8ee71dba) (q (ReplayFast.packedGroup 6 0x38da1d0c3a107a635e222bc0b101561022085c3a107a6042c25484570aad3aae135806b04c93a761368d6a9d271c4c38f86429d0f100c3cf4e838ada389a73fc61d2ded39e687690e508e6430273ac0b10b1539960ca84e70a51396e2c98e489cab176c12f95b69ca314cc0bd879f0bb247ca725c1992ced392608296549c8b0cc4b9c92aa911f223c7e882511f15390635296749c7b392ca874e378452469a3a3c5832a8d178601b85e0888300e41ce87490e8e1104a70470d8e1a4ba2712d53b29c1388e1808ea08bc307ec02944cf8bc2133c2054e21ab3638d270dc54b0a8a16ea70bc1ef248e00f48ef4e0f890e5942705d213040a396a702c4cb08b937ce25886be9bdf0c0ca5b414989da05226f1c61d07b2109a6f0d4e7159a5c645614ddd86f20ddc13094f69bb7132ca684dd98a9615142e04dc58512442a28dc51b27c937062a2860088a310bc9ce436983420da2099c13308a213626dfc57907790a9e18c82a69b7b15aca9b4d9f8e661f843f1888d10ba5e0435f46718ce217bc3784d998e6204842768ee89b07029cbac4d73aeb64ae26b8c7412c2d35062a0854b0d15106e19f841a9a1308e403796dc9a0f0bec9864cdb83ea07dc7954ca19dfe40b2581c61516031ce4bbf8431264926ce39c977f08624f9a4d7d683167126b61aa95fa92fb25f44bc801e9357176420549998aa2151c30448818a9a151c2dd486390c62ffc19c8bce90c70d3c19a8d02906f06f48d58924906b1e348c44833ad5212a40c680df295520ae0b0826a904b037c254481b8ade1f563e286008f9f4eac1c147c58a92150c2de478f8a9a151c2de478d8aa2151c30047878a92150c2dd4755837a5dba386d1f723811c2ea218d6b20bd1c1e1be873f0c3e1c9a15fc2f7069619d415f47018ae616441f285c08cdf073c660465b8ace3a6474d463b8b061692192c25d29f10616082837b0e4e0b9419281848c4f173c2fc462595d6365c2798d908be721b4a794511a82621e2286c49129c113de2b594d71e31134e03584b9805a3942256c73105ee22043f096710fbd11fe2bb94fc886b1584102921327a6536a20dc2ed05121b2433a841b0f8a56f220dc7c90fa2575a1ffd6ad0fa90f9e2798195287d0f3ebbf923f2e6d0eee1be86270e4d05a696b864280cb16441ed400f82d2003c1dd8065079e15e4297817707ce0fe632d847f0d050f3e0b48065001e13ec34343bb87760196032881a8777003c1dd857100ca14541f88d4c877705a400783cf0cb2196c34384fb07750f3e0b4800f03520f3a1f3c4db0e2214b21e7c52f09f61a0a1e2c1371b310da61b093dc82d3019428a850f1b0901960b4806506d211144d943698a260f140b4c3cf06d2003c28981692f5613ec34185790ae20fc46a8416980ca11146ac84b9001e01941e784450e8619ac38381690e025eac27084fd15b634646ad835107cd0f3e3e780650a2211146a9439f835a14ba1b4c065079e1d0c1cf800f0cba1c4c33587070a2205a4380851306d237746a08ddb2f5613841fc83e705ce0bc49bf8cda87f31444289833106a20ce458091b91a0d0f9e37a93ab28990f3e2878755073f0f3c0328711001e196c1cf84db02fe1c4c289850f0952366a1e7c0650e22003c32d839f0777136c0bb852e873f0e7c27d958108690e969d58b468747108441a879e873f1a1c007436980ca003c32d821f8e264a6a032c00f2c4e087c032865b0cae0e7c1b4883709510da6007865b0a1a20ac1b4439f801e019432d821f0a1a0da420d883080cb087cb13800f0a1e01942bc85711e363552032c21f073e0e8cb1380650a1a143c1dd89ab089220c41e6899087470e941d183a10be50eee35e83cf10c617b42ab83ff0f3e062c1dd8726873f589c3c3421fac4e10d2101c2f1175d036e09c86db0655019628785132c4e366c06d878700ca05ec8f240db80ca05ec8f280650316143400780db2f22143c1cf83bb08420e8c10f899d0406218a10fc06501b60e7c1fc83bb08420ffc350800f0a1e087c2bc857107cd107e76686ba87f3036c032839f10620eee38c849d10690e7e0c581870a1a1c9c1cf83cd13650e7e25684d30841036e03281870e3e107c2554065801e019427b871f01b605be32d929a81b71c7cb54862108c2003cb3683cd0836036c2bc83bb001a165206dc61d001e14441fc86bd0aea15c406d816f073e35c227bc065084e0f343c743f98a22143cb1389b487af15e41da40db88c23b147768465258e3b8a032c0db0f3e109c1e6820300c90da6bc8865b06d1019621383d7079a1e7c1ff83a3001e1434287821f1316155c03283698cae0624254421f8746196c26585570a5a2672101c00f0a1e15e42ba85710c76087c1018ec10c5e589c6b94203801e15e42ba821f0ae2143c1018d550c5e14b477584cb08ca3b8210fcec51dda11942378ee309963bc206dc00f0a1e087c06d85790ae20da4265841b0a5a0f9c6aa439f8c5e3b0206dc00f043e196c38f96a90c42189406d855686d3003c2bc8571073e05bc75a8ec10c5e0da20b7c16f07f23b5c71b862f2f2d05be3fb87eb100a20640b795ed1c890e7e00785751d05087e38f88310952106c41b40db8a1e036c0bc91e51339036e38f925f131501962f687270f3e1a741ff8556801f036cb13821f01b60e7c3898065001e14546bf800f1d0e) (ReplayFast.packedGroup 6 0x125c46442c5927a0b1c162960b2d2a1d5421696ad119d0b1616396a7127a0b140df81bb037a582ca60827d116e1c7c38a871b0302061ca2b832f26de23040cd88bd0616234c45d94c705d24cf427284ef118e5164465430b918222fc19c88d2858b5a9c49e81bf037606f4a60827d0e3e1c6c0c09457065e0b1447e88fb061623da184c60323550b1649e82c529821c7ca2b871506124dbc4a8430d89562562184c93d298206ec0de82c5061206fc38d827d03020cbc4b2894106170a248444309acb65302162c2c70a1e5a9c49e932f037606f439e830b082e0c243d7830d298209f438f860d0142515c162895486130c2c0df81bd21120c2483644178eaa5ab448784170672270220bc0a7033206ec0de94c104fa1c7c306871b0302061ca2b895f2d861cf41b787e9267a1f9427088150832105c1df83f3095613744d889b70d3603fc6b4430b927a0b1c18581bf037606f4a60922104fa1c6cb6989708eab4cbc0dd81bd2442269a185c73d265e0c2c99f87af061a25a49c589a309ca26a2186c7e310ba1f9440a861328aa18d41df859f07de262a185d32f037a0cc43aa89690616247c513826500f617a49f7430b837a0c2c9f7824d04a63eda185c1bd049609447db42c7906e24f499789a52d4e2434b5689bb0c2614540df81bb037a582ca60827d119a5a5438f87150e3602840c09457065e25744b782c526de2612162c373037e06ec0de873b032e4224836903506160c3416282c725695ab60dd81bd24415a9e49e81bb037a488449e932f2c165a9cb549695119e10b44d356a98376027ab53c93d2c1620dc0dd89bb013e5a5641b893d265e5a9cb4a88ccad4f20dc49e932f086210bc4d256a3a7024cfcb4ac42b118921f6b94887d2ab1579e0df81bd2bcd23b647689baad130ce448f4755837e06f4193832903021c6c3aa56838aaa151c34256779282253419c893e88a3065c228532f817618a43aa4837927a06ec0de960b2982488438a9677265e1e341489189106d59de49e960b037606f491097030f1a20d441b4291837a0a44bd356758aa2151c30281bd2f4e46aab38c1bd28ed05260de826504c617a403d8148acdb17a48c4565d89da1bd2b28c1bf037a0d7c63a41fd8f1e07f2aafc1bd27da1e341325391864e05dc9c88328a71704e4aaf46fb931a033c97b80ad27151be637d86fd0df158ee6d38d89085636aa4f4c9ef13d212cc4f5563986560c9c2f1959eac53057c96dc06d26f52e2696d8b889adf35dc57184ed1add58562c1856103f2169aafdc56d0abe3f3aaebccab08622842adec43113f555563989555070556e61a58af6ab6f3d2c5b04fab83fe3eaaad8d1b5217938ae0128e2aa2eb11cc2339174a2ef11c4237846322ed56b61a28c80ab3706540c981911479557e0df81bd0db60cbaaa8c19303222302a63c8bd118222ec46988bf298e2322aa3d703144d550e28584d8aa771cecaaf55358ade18029e3c431278d514e39e9534a603096ca294cdb814e10b498096b89943336c65055378fee3daa293c72f0a4d4b4e33c82f72e293d760128cde8a4b1cd42924f1d9e3a3d7221fc4310c650f061e0843f25a554d6ad6970eaa0f0d7463a5501a0c63ef412490a6936706644d954f786960bdc3f454e7a0c63ef41238f76a9b7066498052e1868a4b82228c61308a144fe7de9733212d3ad675a847308ca44fa14bc655052d430e23990c2a9af09ac133835b0481530e39d8634931b5adc4c654bb8da6141a8acd15908ca454aa26d5072ed112561b784950fca4d82a1fc1f71e5150ce93287df070150c60c9812102851bd636387310de938ee02e80270ada091c2e983ad1c761faaa15c2011d053ba60408ee8a83f507c7e5503ba0763f2aa0fd06f048e3e12a09c2551fdd3bbe015856d1ddd3e3e12a8f8e9ddf3bbcabe47c38ada597214bc0d506120a5c3e1929498eb04b41934acd98ea2b32887d10f0566450a9f2c0230ace3a640e353ad8ada071a2c4c565049e17d4900887883b316240ec4fb58bd23ed29d5c19908624c9a8dcc35d23714c6e39980a7085e184c2d1931aa7330b640f74eff834e0bfc0828eff05c11e063c095b0a7231c441c9508da11a440c1598fcca70b1b248bf51958c3e21da408d385277d13269ad8811099145e68ca917908da46729b4c61d08414bce9f993992ac9473e05d91cea37346e49795349961e5a9c58f5325833a51fa63ac3511bc12b366f08acd18e94b960d3874105fe494a95cc4f515e14ab612e836ca5575e4c21b46dd8cc61172190d63b06421b72939c73f265d497e9728a80a4870bfc96a523f8e26471291dc1352df1472e5a6841b16dd2f565ea841b178d467e0ca84e725b945fe279819526d144ee279942b06a255443ef51378baa175c393510b89de2dfa80bd2e513893feeb6496949c3f150470f4ff98ada530a78dc2b9056a458277fc71324a53bc695285570bb6477a776ca5b14a612d452b4eeb8e2219a2773c4250e193b8e0af95d09daf50ec2ee8ed69c07150c7014b9ba8a60e343934b85970a10b45cd4ee19c823b7607291f69daf17ec13f4ecf86ce09aa743c0b51d0d3b2e8bf96b31ff6156c7fc4ec586c24ab2760d0170d66406a75ed615233d3aee218877e9d730df4059807503192e4e25a84af17253ad689b8467227538de2f1832a9af32c1c28343d38a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fae0cc971ca7bf021c0469042a767024c045860aa75b35ac21297a4a62310c40cc9310a75310bcb2b538d80d656aa997c5d90aee16441f283b9000e00241f0840b052a17b48fd847ea603120ca7752e780da00bc04c946f266d1f0e01582012a361f0a96ec54d0a8e170296bc0692db54ad692a86d29c4313ec298817928b11e76257972a8cff1e740ec45ab804a3884a7045a98cfe200229ac5ab0a6a16a2778c2f72c6e53324c6c98d1de14a964c6943c87a726341e945ed931a17b214ac98d05290f164c683c482d326340b44129931a04a2947c98d2ee549ee4c6938ca48726349fe5239931a56ea35ec98d0d7948164c695cea3e326348f851c7931a52aa0efc98d03bd469e4c693a8a2eb2634a2d505d931a48e282ac98d254937a64c68de8a0a32634a1a48a7931a229a827c98d25ad41164c691a68e9b26343a64109931a0422821c98d238d182e4c6860a803f263400f4557931a155a820c4452c4d40a6374853693272324466819b2c7d2646259972a931f264c4c884b3131d367e2d18d9e9157159445550278e36190a4b1c1bf03760c144b18f1c996b065465a4faf86a259727d3c47122e93bbe2348eee9f2f1854a614acd86fe2b321e7c19b079d05c62b08170851703e414549c1a962270278ed5eb02910a762aa829c9d8f00ac9d64ea79d4e38a26f1c0b91bc50a9e07182a69b7b009c6de4e87832e5cda383c5170e0d39be03593008c4318847434dc5801e39ba6ccc98d04da0b1497346f7868a1bda6b4c19525b932d63979404944f0b9c7cb49c18bbe48124ddc2f72e0d26de0df96ea8f1706dc3c547cd86e61f3214ec69f053926c61999718934f02e4b8049a38326509a4b8d3211969258e38c82e492ab32847d18fbd03f63bf24a0d7471f8d24f60df81bb1c8224ac49785550a8e15442a684b31269049e09393ea92332674215899491ef02c43cf48ef9ede09147af48db8f5e49ac13947b58a1e0b141ba81bf03761cf43d787e50fba05d446d8852887f185439c92890f6a10fa0a4c149048606f44cc91a891b323bc27988d891df23a427288ea91b313b44da47858e5e1e123e7c6c10d8e1b24b68439186660e42379c7dd24d21f941ba80a5032e221c1648174862b0c4c49e83148d371cc4162937d11850e461748dc482930e440df81bd0d36052449c86f312aa0d44193812d11ad1bce0a485550a8e246434288ef2179052634d81490376083c4d0839111b25944379834b2ced1bce46c873105ce06f413285e9128a23bc47b86c90f9e1bca47bd65112cd23be0df91b491b30b9c4b188d9128a06f413281bf236a527c3ef885b0e6217a44a086f291b3258c46c85550a8e1a1447b88ee92c70d2c1a888d8928306fc0de86c10d920ca44b3469b8d360e444a089890aaa151c4c3868511ed256e20d89408d370e444918a270722262434d88c10122237c1ab89408d370e444c4869b12c6259234dc0bf144e5944b8141498722052434d898912ca256c4b1c33f1281256e1c8895b11fd1a6e48281490d36256e0dd88fba05e23ec7df4955ad12248a46dc68f2d9d1a6e4d0833912cd05260a489151346258c0df81bd064e04b447882c5039e0e444c481bb205e0d244a64149837e06f4193812d0722052434d88df0696236241bc5330a0d207601494f28d370b141c881bf037a0c9c09681490d36268c41b81cf27160d441ab8923130613b446d8263271606ec40e90390a8e15443008507297a5c0a40ed38b060e151c0dd81bd1f5e40a482e881d20aa4a548ec8791261e209c82848db87220d4449181bd1d8d20764c685550a8e15442a6881c906f25441a888da8d3723fc1a888d482930e4416288370d36073c0a488f2906f06fc0de8327025a0ca436089a32716254448d895b11b6064c27689548d3706ec7d381bf208206f48138327025a0ca436089a327160c1c1c8869b029220dc1758305208905260df81bd064e04b49c588ff121623543988193029125566cc8955276520de0df81bd064e04b446c81bd037e0ca43608391106e25c44bc8193276525c69c5895989da266a41bc1bb07220c1c9c581bf037a0ca43608327025a409c8208fa71d8e1a6e49188f3125a235c17784ed03263664aaa93af004e0acc2b5927b2a1d0e460df81bd106e557c6f7897111e61a6c194871107211a6e41b955f12e20b144ac8def11e6073c0df81bb123e1a6c48c8289208125662a38551106e4fb4aaf8603127e25624b8c5470aa220dc9f6955f0c0625c24d1c1bf037606f419483270e3259aa499c9191266106c48f4971837a46a24acc1bd2352246a41bcdef106d23de33a90bc906f20dc48288f711fb06ec47e49558bd201ec13448378a8e15440dd81bd106e180c8d488f311fb1e3c7a548378e8220dc1c888f2906f23f441b493f837e06ec92148fd8d360b140df8019037606f4006950706520c9c04a871902fe3c7417288fd122a073c4b148fd858a23f41ac81cf11b50e461628555037e151c0dd8939034e0e44499868512320bfc33a891b039e410c82782af1f6124f610e865091fb06fc0de88f306b20d0c47e950711a923ee0fb8f2c91ef1d04a519546906f090c00c800d27be0254b3847e980f659b23aac5a30c691a6e34d8919127e0d0c4a6469b8d360cfc1aa891e8d3724e419d8974882f06ec7a5430b8e72184c94793f2858f) (ReplayFast.packedGroup 6 0x214a0b3c2c5000a185405480a50e72143c0a4833106ea5edcbb694c52d465cac3d788db0be217bc37187e50fba1f8c429877524d221742c3883d25123e5c01081ff00b6050635687668153001400c81410152230c00e8015001a059c4be4141800a2494315967481530014054814902820d841ae8925058a26849958966828318ac0a081d9ae0620d20a0c62b0a8e00642a881bd001a025418488d682470524162836106ba50d445c40a9858a001430a81230282231445f88d30e5a02a445d893f117a106c46840a9823e0b14054851502920cc40df81bb2aa223045a387e50fba545c93494cb01ee09cc34782c905ca22f20a0c123000a06440a08081273505060a0892482cf0b14052861502920cc40b34141800a048c0ec8995032205044df93a3122a18ac0dd878f13861eb498d41418a2a0644162861506ea06fc0dd872d06220e6408f86c92746050403d91890bd2383489e85c510f61a3ca8b80f705920b944ae4399a74625ba188c62b043323f448241d9803a005400c800d12fa05240028331058a029430a8167aeda1fa4a624123934200149c582c50c2a048c0b380a5254e24920b3c72d02920cc416288cb11721b1c27685f1250e227a091c0050e5a4e2c18382c50c2a0524198837504860d6caa88123118a232c46085150152048436384ed275e2d1c26485ef0fca1f743ed881524d2214c98b93952aca16140b34123a7162564183801d002a0064006812312f9059e327878a82470b14052872d0c2a052419881b12eda5314bb485eb00fa01fc3f287dd0f061dd440a9269271e20f49448273006e4a8c3d58751073251544594005a8b6001409181d90432267412182c5014a05241988199058e0c440b3835b12d225d430b84f3277e204c422884724d2203c93293e3271e518498f807d00fe22c416281b100761d443d592952ac9059e0a4833112ca4e2c4c189890242059a188c14906624cfc27984e706210b1e0a4833111ba4e2c1ad88f111be236499f421983b2048c002945b058a0864497896f11d602049c58191278226d44df877102422364932978c84330064002800d012a07640918149066206f40cc821911ae23749c588e911e23ed4a44421983320b1410c82c701024f043b9884b277e0c464ba938b13710b1e48f938b125908660a48331024208640b38938843306640a48331058a02043c093c083b3048c002945b02920cc445a88cd117e4e2c465812111a6059e397919e824b4e2c465812102920cc41ad88c10e7a467a091c00528b6049445a812311990496002899f03b208641bf96a902ce04943bf89a084330c1c002836702910766a2d899c82cf237c9c988d4824b4f0c4a6412391761dfc469400593420524092835d06c2516c00c82c504da005405e833102ce00144d2892f12de252c10c95650f6e1f4c1888289127e2572002c14906ba0d840d08377027a06fc0dd800512d207644b58e41129e0b1c091869512e50b1e363896d025e475a0ecc14906ba0d8409e800512d2155400e80190aa2123c0ec81230d821b1c4b6840926ba3b6427f92be83b31a4c4b94123858a185c39781990a1e0dd4429885710aa21143b787bf102a56cc9f9924100420762002c9950d921cbc28782c506ea06fc0dd8617000a1ef442a95650432048c4958e411265048e2aa85470aa215343498934800b0b1430b86c90e5e066428780a506ea21343ba88152b665ae49f9924127c64e540108039000a048c24b88570f7e0762091d22507961614a7d4005873601740a48331058a06c440087fb0eda00144038085024653fc3eb93a482cf052419882c506ea06fc0dd88c5119a22e445f88bb0a2a185c39786c9043255943de87b70f76213440a87d30e1e4e5418893a50512059c45e852b1c820b1a092d45b02920cc41628125118a233446085150c2e1cf4b9587af267e1f943ee84e1102a4f8c9ca83f311a613bc27288c7119604bc9c584d9117e112416394ca824b1d5c4c489bf13520b140a483310e7a4df43d787e50eea20f401087dd24d2205499f972b0c2e4f8c9ca9565263e017409284c303b3256c0ec412580720e6c0a483310f5e1f9c39e81990a1e0b1405283750362215c24b922510021fec002880729fe049427187b50de603bc4ab4757858a248c4ce850f0e5e1d5c4bf87cf12a2185c725480d837606fc72089810966261a3abc14906621ebc99f87e50fba139440a9269132a076616281bb27c64e54ab2931f29fe20343ab809f03b1248e0a48331058a0dd44918985134a1cc428a861726fa5da43f287dd0fbe2054934885b27c655944de896f06be579c9c5892f0d8226d4127885328a2131437949bda9961a544de4923858a0524198872f12461ebc99f937d0fca1f742728775102a49a441e8021132a256e9f193952aca5e24a7f8e3f1019248e0cc814906620b144bf895b12ca0d7c9c5892313065294a448845109649a43b99565049e4fca4adc95b130d392e1628375037e06ec7208981130e12cc34992f51c9524ce49c89331235516eb4e899e8283047c0c882c5014a052419880c90ee249940a05457842223caa1ec2b9193550d699588bea7370b149e0939b0eea25d443d889e92630b14b3a893112461854a9d5427808657229bcc08126f1501603b85e5047948d61528fd487ff0ffc91a53fd85b21a9a9f7c0b9003d)) (q (ReplayFast.packedGroup 6 0x1400082c512a6073c4824001801e5a740eb859f02920cc40df81bb1c824b5449f810505ce0b9434780011182264c4684001820a24fc0dd81bf25aa5a0c000800f062a18740d8864103b20b1c063830c83b3048c0a4826112c506c6091800f2d0606fc0dd87130e8206c20ebc1230002003c30e9683037e06ec32193b10e2606c667683108247003c0dd898b0b720842054c7410e223c7202ac76529e5003e054800f11fa22da007c1bb042202a4467812305ce052419888d106062304aac87e310ba1f8444687dd2d0600140f98733058a18542cf830d10fa3e5c007830105ce234445682c506ea06c445e869503ae214c35d80550b96192433b9672824702a4b5d81bb03fa22da054c1bf03760764054896125aa0c0447e891081530b0c0df81bb0246390408292d505ca0c04389878f082e589c0a4833111fe242448680a91321048e161968303b2052419882c5037625444af8311032e0bdc1c087e310ba0844091859f1f2d0b0e0ec893f12a507660ec9683058a00140e782c306120c0c48242c3800a06fc1614315837e0b0684490ed05663f1a0ecd68305820c440dd830d0422083c17381230b3e5a0c0ec82c7018a20d449842c7837e0a467af8f7505663e320ecc2c72f4d048e2a881232c4e5eac3888f1d2a6a20d414881d886230c1459d830885870b0c84982b91f7500160df81bb00090c360df8018861306fc164d0a91f7a0acc84042c782920cc441a807b12f21a6c4d0424f833203220b3c7390c69048e4cf88c308622672054c90f116e10c448640199dfa0036a278f28800b40ac7d182b3207d0006002899f11860004b4e8995085a2672002c001118610bc4ca4001858a0014054812302ce00040cc80a50e72185440b880f27ae1efc3bb8871251209cc06580c9299e18d401b80210b9e156c0ff85f92a4621aa000c0050246059c4d480a903320b1439c850f0c2a4ceca2a800d059200049939331098613141634001858a0c241fa83f7073602940d8800125024c44a2f95b5108a008401c855b0b0220e42fc920d10ca1b2c0308441098d000616283090332139c26184c500024fcc00c8773109659a2000c39b03320b1405287390a1e18540a4833106ea0004581966919b6156c42293bb004200e493487d110a638f418a827280030efc39c850f058a18541ba81bf0376000431a91dd10f621c434784972a2e49a407b824f04e500062cf855b0b02105c8f3886510d6219c3a4876b0e9653cc2d3800109660f2a184c3f70332029439c861525124bcc3de9269109a1dd44388e650196533c31a80210ab63a42164c0a902ce066400287390a1e0b140de89b327ce14a426184c5003201ec7b382c7877e0b1430a8375037e06ec70686330b8a21ec34784972a2e03dc127c2c905ca0c3200cc199058a029439c850f0c2a0dd49f9830b0ef61dbc2cf849924d2214c20b8273059219fa006c167000a048c4d4933b0152066416280a50e72185416387bd10f64a2413994cf0c6a160c2cf855b001a53fc00c8809100a26cc9f388410e9614a420b84f9096a169a006c2c5014a18543de827328aa00ec944933b00c61ce443d94cf0c6a156c1cd800d0033189c8e894fe801b04f416286150e7221ec31a855b0b3e173c3de82730a1e0dd40df801903620034121824f049202543a98f61082e194c3288854858f0b144d48199014a1dd406480cb0e722134294977f0a1e0dd499d945500ba0b1c24c84af02ea04fc27c883f0fee5ee4a7f843e858f029430a82c710e249a4944827329fe1fe491242c78c2a533c31a97b90ff253820b3c12311a5049622484a68247001405487390a1e0b1430a814906620dd40b388c502465a8cb9587af03364e7427784e50dc61f943ee88c71196214c40a868f272a0efc24b94851191048e16288c1024622d49df884b10ba227c45c812511761dfc45f4167800a02a439c82c50c2a18ac0a48331014a06640b383110c664cc49e3948910f621c43ba881524d2032c0108309058e07cc47e4309858a25fc406895b12a10b1e0548199000a1ce4162816706224f1c05286150c6621ec3ba80cb004221c4934881500f64c9c279814906625224998862b0a8e15440de82c70c0646ac28f82c5061224f44ad891a858f066439c82c506224f1c05286150c6621ec3ba80cb004221c49348815264e13cc0a4833129124cc4706851f0a1e090c1b082c70612532ca2a895b092e19fa188c3110be217a416284f328be01ec30a955d0b3e066439c93bf277606ec8c49456862317c41628615014a1ce4184831126aa0b14052861503320c443de8273251217ac2f785f10e72143c0dd859f0992205c3bb80cb019207fc01b8399042222ba264c2c5014a185418887bd04e64a242f585ef0be21ce4287837503624ceca2a839b00c600ec26481ff07324fcca2f876f09ca1b8c42987530d321a5c33f44c9858a1ef4944933b00c60e6c052861504e6160c2cf85eb0bde1ce4287837503624c4427286e3082e53fc3a98855100a1a4443043998fb2052419882c506ea06c401081ff1c7a53cc364876510aa018418a43118bd617c40cc884d0eea2054a5280cb0192008499d805d10050c260a488e712fe0d8449441418bde17c430a8199014a1ce428783750fca1f74426877524d25dfc29480cb01924a2413986e3004207fc02d85830282) (q (ReplayFast.packedGroup 6 0x1a1276cc06d08513b462c988409d7f5d6cbc34ebd805a4b5a75cd59f12813a5e76e91fc9d2b1644bd14ce986f21c9c4008ce89d231b541974e7b8e3239ea593cb271161333e2f18cce9d130de41b14e7b8bce1a8a732c6db2c91180e2ba8e030c053956433809c99ef21849484ccf863e08ea643ccf7199e321c6444e4b82fa062c0664b898e22409a359cf9b0d663e7a05ec0170179193e5c4864e9c7f041c4339175235938f646b81e8909f213c15142038d2a080a713c3b102f65a3c2a488409b471a8c3934d3786fa09fc8ef803d1a6d35d601e81ee9adb02dc8ba4d4596ce2d545b7925f16d134de40281ee9a13175c674c6d50aad1a8628d86a10aad336e2798aae92cb25946a24cc58d2a32fe176954c994f153c11f48a3885a348a381c19927d61c0c4514c87883635d2609d43925d12fa60c3817b022d1b6636c85569737069c41f49a9a28e3af2351c6a30d3e155a162c26d058a0df4118831d13512e0e2ed8556968f49b450a4b3b80e6562a593c31d03192bfe331855695fb32fc1768d1e95f705f40c580d0959f01bc05e4a8995122b3c8b486b522b92b3e35986b722c12a2689991310d6244b24fcc8b70c11270e0348094937f1c4419549bd8b364e624dcc1cd051a198416d88b70aad26d66b583ea9353410c0c649a58aca4aac43c4979934a25e456749a5869e0d345734099805e187caea809893474bdc04d49a1829202bc4d0898c81330264b03809c9343187c9a09403101239524c9c20d25992626035898928492646aeb8cac931746c41a6834f151d12ee25d8436931301ac4038155008220324c3c19d23ad26162bb8608922357dc35889110fd9260e017809892df05244b74981834a14724bfc037115525e61ac8d2092eb0b447504973a6120fc214cc0370b063a5a11cd59f00d6152414c823880a3009402895370eb125be6f4832c92db219c04c42998292007c0f88131053258e24b5c129031925a606e801e8ddf1ba437790bc92cf0a6411b801e92cb0bb46624963ac3e2eb45d8896185e2326a4a6c94d13f1257e99c90ea92bb20ec48d495b8bda135a4acc7130e3e19024abc13b0319254e133831d04d525364a68be492a31c7426e494f99d243524a6c42d17d5252ea4690a6928b0c5ca22493fa42a40a2223c53d0b8e111c25e840c927b52b472b49398c16129a49ac78b193523c634a88f0926740248c882b3223924c67c08fc7048e41b2497c661054524b64f1842d16c524ae2f684dc9253094c492c2511f39248e393837906cd247e15a82ab2105246e5f68be909662faa48ac1350262007a488c74b0a692426acb80ce91ff5a1425a84ef233923f659b8b332d962c9a478c1cf05e647b2475c367212923a61bd81050319239e0d280af0319237e2bb898c91bb0c5c90847f989ea1fe246cc67309ea1be246bc041007a0632469c0e50cce4fda468c47d08b1144601285108abb15748e648cf907e052c0c648cd891253aa465ceb105663a22464c07303190f9e364834507cd231e5f1964b1aad23167e988c3a20e08147a048c189063b42220c6a5022234dc770801f238e04d40c641d98882076245fc441284d22f6220932e9177110475c48b988823fea45bc441226d1b7622086dc916b110499248b388822e6a458c4411a1120ce2208832877711041dd418588820612457c4412f3922b622095c0913f1104947487d888258d2433c4412d91198e220866290c31104bc84841888246ca41fc4412bb920d622095c2902f1104aed466188821982409c44128fd2036220905c901311049f048078882480a402c44125891d36220874c900711048fd4801888248ca3fec44123d11916220864481b3110406c472788821c9a0c6c44103191feea4d8ff28c9f193c5c647f98e565a5a3f4c193069250cc4d147d780da4b9ca9647d385f612d4ac347cf882200e4bdf84368f7f1104a1383de8f6f1ad494147b586a24cf23d6cd8914b610b46d3479588622e0a3c5cc890966321a3c0c491194d1deeac784112a221fea34dc7930e963a52220c69b088255d473d47778242467a3b3c4b5096232c234dc0ef0d351d9665584b3194d1d5e1f485910b791d3e2a285bc8e5f12cc64d46f3804607dca5946cb8a9e103234dc4412ada39ea34cc023293249d433f469784aa5cca348d21d0cfd1a062328ff88cff008c01b81f700a5194e10695408ca3005c11f464f97262e7227bc023040213da324c2490c4d18162c883e28bf3124428c87fd29b9161e2b682ab1c4d16162c985be8a571394544451989224892288c0c70a21145e2b582b3209913fe2598d6c838b0aec12981c50f2e1e5442c88690d0214f490544f995fa2bec2598afe8993066c25986931de1131e2598dd6898b13bc2718c1289332dfc2728b768883110407785170a32125e24b8da11b5213a46c84497892e13bc2718da2892f365c2728d8e8883145c28c843f879636a46d084ed15e10f2e1cd8af709ca2bba1cdc4e72b050e661cc84f11fe90e6657784e315d50c562a785450c090c46077809a861b001c75f4309896a4b3a163c0a727b50b0eb7f904f02d219042d7927a83fb4c0ca5f81ec83b30ddc3a0866283af35aca2141b1816a02e48ba41418ad211d4374874f075d048e240957e801f15c4ad440058fc62174396861508625edca6781410c6900064a281232d06) (ReplayFast.packedGroup 6 0xec0288439017e018c028803b0e02432c79f903d035715b40fb8d4282e7104421b81731ed501360d280ef1ca900ee03190d5048601440678fd112b243acaf7804d0b5a18ac05f803b1e7e3444a5e8023007212ac0fe903d03564cdc86f8411086e5d3c41041fda1f63cfc25d81f721be1e94327403b80c63f44875862b017e432caf687ed103210dc20890df007619e42fd93408077018c87580bf0c56090c7e895ed0fda206421b841121be1fd43b0802b25c640f4a02803b1e8e5d32031c06300a207f421cd3ff1ad507f6031804d0b5a014406781fd268248920fec063087207f23d0c8e7260510e6067806b009a033c01785ad048601440d5809c83fb0fa402641abac0e07f2031c863019e01342d9843900a21c040d587a104863ecc2e780630f4a4c2a431c43900a21c040d589410f434b8c121862b017e50147e28fc71f4612ec7e141ab8f42092421c94bd00a21c0412180cf0c5602fc4ac8d11095606ac4a09025129e40ec0fb84bb0c9e41ac3d2c0ef266d06ae21c80510e021e8412994bd2bde033c97182430c5602fc03596b1280a21dc0d587a5215a42bc25d902e8f4b0574b2141ab849240d404f81ab2e7d1e8621c80510e024b8c31580bf04863c54ba68f351e62501425d8f32887310e43d287a0887310e4ba647b39f3e52b23d2c439017e482cba5843988723bf43d0cfc10aca02fcaad8fa28977563c20884ba88731e8406787a5297a094c12192e3280a39d4b588877042e014431580bf08725cfc0fb81aa8873159c05f9037206240bc43c87ed103210e429089ed20711e9606787a104864b8cb5888770c5602fc79790191e7257b43f68819087214844f68f3a8f433f1c05f8f35206a07dc01b96ed218106ae5ab8b7d05ee1eca026c0cf2bb20132031cfa3129e018c7e2404d809a3f440289141268225fc2c981ab0f42218a0d5c1ab26051e868af9141268201444bf936700664b642ac81cd009a167c31580bf11560b9c77e89a52dda21e410587ed0f421e9440c92690fc610e498f930d186922ae8af897f22824d040289367006635acaf780cf009a5e8405f88ab1e0a3c9492a8f070822346c5b182fb1abd25fe026897f1fa1174e2e980629d17159423a86e92b21018e03184111d16563a4bfd14110c601347d180bf12fe5d32026c04d22824d0433cc0510b26090c0fe80ce809b47b490e914100a202fc6ec8863207a15b4026803703ee2db472384610cf253b4884521da2824d0402880cf243a164c912c24303f948768a091ed017e482e124902510c600dc0fb96eca3db4504ba6515f9282450602880cf2f42090c9ff959ea0333bf479f82531e593ffe2f1823a85bf0dec2ab86a30cc20b7a7d4cfa91fb23ffc807900708ce17e23d9cb5716f22dc43d98b24924b457c4929018a0d3387474082551c513e3e16c8ce89eb33904bd294429e4f45047c78fe49c8b35546ad8adb09e6355499f8d1895b339147ac40998132378248fccd72a01218eb9d90ca848b3efc85c8f2d040a09123e7cfbf21720814796451d9c9a3a041248e288687163c35342398486218c67583431a6102661a68359068233ca028d20b04860144108863f0472147404c83ef1d42247c974812323ed147602883f1047308e48f6920c8473014431f82110472482c8f680bf0c5607cc1218245008a1674688851d013207c416c87cf123f4b9c73a47cfa5d2048c254451d83e647b49058051042218ac05f824507e20cde12197a50c3a4dacbe0819f005a0272122cfbf21723cb4856856100465862028c239241647b49f680bf0c5607cc12185b90b5e0834971891f2b2e51cca018afb12de25e456c8337033e4dac28e8dff048a3e8c77e8fb31f863f147e0803708220142122c24520d641a47918f270f9d25e67df902f1e5a42ac01b856d2c1d247e11c820d0b72482c8f693ed03e65d8405f902f21763cb401b96ed2bb242aa11cd20b23da4fb40f98215041e16d42dc85af04725d8431c89a10c6e565c0a482431f7e425485589791372247c65d4979a44a5b5211cc2150b7216d4107920b23da4fb40f982432352487491981e103b608e40468978a46748749f68979244b500c0e6828d033e581c768521d817e3efc85d8f2d0ace47d4b2290aaa42b43ec1298fcaa41b4fb4bb0520b848656fcafe8e4b23da092c44785db2706239cb4752039c9a09147144ad99f8e091483648ef868e0d4c1aa8ad8849751dc477825104963eca8e8c24329f24742447c88f1f7e3de412a90baa3f7175c30451ed819e4e4c8f4c2432b291b3e6a98c391aaa34643678cf49adf0f2c6b751e7af4607c28e8ce4d28f638728e6c55f0ab6432a8d9c2e122ba1c4c38f91c2a36335446ad8c831a3235642648d54840f159c103519f90ce56928c4c5af0b7218dc2b780010aae5ec42ec879ea2d35aac0c3879ea2bb1a8c1705147834e571a89bc6a326fd44ce077836c9cdf15bc30443bb8b1e164c1dd8e6f244144c60c385f7050544760399620a0bb061c991504d8d460b92813c1a706ee48dc9498ed0a0470684ae35009893a1c9a7fdc5e70aad3fd6768820e9fe701cc11f4ef386d61824779854f0bae4a627dad7230a0d3e7e9168e649a13342467482d5065d3e7692683e89f374b64a534f67a38e4bda7b0c7330d7d3c762b4856d2d5e408a36cc32f0daa1b6276ec57110c2)))) (q (q (ReplayFast.packedGroup 6 0x25be01d808f0292097c9a08ba70bfe17f497b8afb1ece26dc06f80e90d0e25bc902929b0e262b125e0c66312b52e9e2dc83ef1d420842583c60b09512b165e5929a8e4f02a4067803b04c25ad40d2830326d618fc393851f2361263e0d2936b25ee1c9c0568d61131e45d2393cd1112b21c9c2554abda09e3fea482d5871a3104ce27083cb02661102054c0a914fd21de5628ae708362af241bcae51afa1dfc67c40a9952a00ec067825b2682491c05492dd04c206949b597a124aa024428f86fb19de35e458383cb161a2d822eec073048102a60548a7e82171a4c6f940a9952a16b401d80cf01125994130895919de0c1443b86190bba00ec05480cf011e022404881a526ea500cb3e810b22ea241441b847d09bd241626e83cb120a2c3679d903903ee3f32085c3bd235a3e741f4801d0215110628f8440952b18fc01d80cf04c229fe9f6830492df147c6b048f3959a29fa220c62509de13c457b403b807625ba026cbdb17da0bdc5d9403b809a16e401d8be2809b110410a804c900b0d2c5904727a6ea54fa350d5a102d1075e0eb8bda89d71a8439344418882073414681a509d6083418092f7280618fc0578e31108113ae2208805009b00ec02684eb162122960e6828d2806235a275cd1115f6033c275863e8883013401d844127262c8401d9393009a4fb45848b1f05fe2c2c20d8b0d06ba29ec34a83310076013447981a52d3a4bdc9ba8b1b015622948ba8b1488830b9c01d8a9508820c042dc94bd0b3e2fac5f68bc117de2f6c5d996a10d2a19d420f94f68883013401d8b21060a2c3c58f803b009a2c2447981a525c6033cb4e93751636132458b802d08812a56108896e93032ef44c08bb092df013401d8b12866f0cdc54a8be091b70d1465a44ad869612b22d2cfd9200e400c7db82971fd902662d293d31d8d01360f9804d013207d446d85930f423af4afe47a19c9206943d048db813235c401d88db2c3a0bba46dcca11f79026602681f3013220162c985f70c2f073414681a528061e82054c1a52eae4bda04cc0a90132069402692f7015a0dec08280cf10ce07cc96e803b297a185a054c09906f60414054871f05ca06fc46d40a981320dec082880512b2190405488db834a033c433940326ea5a7401d9749005a45d44198298900b500c02681a5019e0264971803b28e616b49728bb5100a25bcb0488fa900b0dec08283ea8c2f5d248ba899881333a9c0d280cf1a22219c04c84b927d90fae43384b8813307cc182404d8ff64ffc5ef81051e9607cc6b5804d25ca073414681a526d600ec067940325ee2e24981886711ae028440280990e7e2f345f58be5174e2f6c5d98bef067e185c46d404d9e96073414680cf0c7e01341f54bdfa7fe3d2c0f981cd051a0694a018e3c8b2f187c2cb4bcb8e321a825dfc2f905ea2f7a5dcc075080d2eae46b81ec95bb16cc2ab4aaba5625a949644a9f80a2301218dc31b1159239e0e78bac83af239c0eb4a97978e073c5d54a9183260e224d0c3451795061647486a3030926665f38beb096a2fb217ac2f505f6326a4c0c3511521239e5f78351152d0cde1a58349153d0a6614c8337182a12c46054337866e12bc6064299980e0a64602444186f611020fdc28d1bfa07dc71741f5851a239c0fd81f51be10bbe5df8bdf05de2f224bcc565237e17d2473c28d1bf607dc716483589661c2c58b4801839a07ac14688048e5f2eec3978bb8866f12d414cc4b31805075e5ed93d117d5067e2a4854f0d4e200204cc2d12a560cba043c1d71c81015e077957e80a35a445f9403b9332015c9f6803b010e01440cf94732ec202620cfc6390ade4b8c2c989a08133015c4cc803b00a2021c858862b017e41940cf8afb0b222602028c03b010e500c31c856f1332015c9f685ad134251cc4b782390076266402b80870ade18e42d689a128e6014431580bf20ca42c404c819fabde42b46ff8173215d02667968fbf0e0235ac4bc808d83ee40ba043c9990076021c04c9473011a4b8c4cc80570c5602fc19b82448133021c02b93ed00a218ac05f93412e865d8414c408d810e015c9064087933200eca018d1115f6021c4739472810f2bec68894031712266402b93ed029200ec02882430c5602fc9a09743065a0a6404c819f010e023441a8e3126d6007c1f78e9307c60fc42bb969f07790a667df8f2d048a15840118d6b053240ba4ccc03b0486015c12585db203d253e6b7894e92a3060c4a8494f9fe23d241029162868323bc555834f15710cd61a08aaa86530cd41a68aa882630cb4098892f065122ae2798adc80af06944a7803b00a2090c4cc8e312b4222ac1bb87412c2e0bfc02b9291276249640b480cf280634442cb96e70bba59f43df8f4b1abd13ae1f8804da81200bc0264399873236846c884eb15e139d6278949c8ff71feca4b4d5f96c62db45b79681256d35164308682934b35444d28d58915f22bcbd185569a8705842834d1b9f1a30d67e9824720ed27b67d68d44934b12cc6aa497f9f8e40d40fa909c929f033c0ae803b019e22ac92c9473280618e4b0b82ff048615bc77949299f8243341599084915747a4067486386f206323d2d2791e5d19e67bd8fc1048e419a01dc03b0c7d12ee021810707c50a660ff829888733da44948f92881b01d41e2840c83fb00b4921406385723a0a01dc0631fa2) (ReplayFast.packedGroup 6 0x34c2199c3330696340a56bcad719e20d146a5513ba95a44ea6e3cd5b1a320d4456d4cfb96de2d5419c8b4c924b532467d8c8c8873249491284389b8728dc2178d2295a722dca9a49c995a610b44e44a619b8e2984539842f1b852986215843114c12ee61e28bb8a44b095ca0943c98e920f22682c3511a0948766928d97069632424bcd20d18f22abc1a88c9c8a7314e44bc521585a60c640c6514d88e6119c8a6520da41a34c41ab8ad0a41b0d24adc4ad795962b5a905d1ff0e8a22da8f6d7ad084947a628491cb878a137a8dfc5ed09b53b9e7738d6aa04b439481290f89cf71c7c73d4deb8a824bea6e3ca771bd610b46e34beb9ff23ef2070c0e117d546c601d8606a32f2cf48e58b6ca30f390c1918262a2e328ac4e88a6f0efe29aa801c267200609aa8b1cc8928a631da702d5df0a9e38128afcc2d06cd218eb7a865d01c7038c07088630541255e1bb838b06b6255a8aecfc31f9250347dd5141a3560c5c447513baba60d9a868cfbf210f3fe4855506b8d0e43f2822d0c121da39e415c956e8d1719743454da59b0e36927b5c2431ed5409631790faa03f45c4b99900e9b0f49b452c842d1b0d40665b88b7b085e27925a3cc8f193210ac64b4a17942e5ecc5a34fd985620aec7ec5007ac2a1584a935003844a0d9a1acc359069a32027fdcfc5210e0acc8704fe9985a0a927eecc99141e10c464b48afa69e22ba7cecfad280916fe2df95349b470dec6d14f47a12e3ef47a3956e9daf3b5c7ce4fb781b65eb20f3c22903cd3c1e0158f068b7f15242a185be9f5b51c42fd4ae789e213bc5734da594ae36142178da49f3f2fecade8bf89f3b5eb406d8e569f37109c7c9c71f0e3619a435e4f6ba80a46aa7b4cfe91aa91d3e2a5874e9ecf11a48cb4f499b22294c2188d92944f5dec51390c508ea43da7a3d33521512e1613185db2a69289e2398471218d279e513972d214a1ac4854479593ce2e144f393a90f29117e22f848c9e4b1af42134f0780523d7a782cb7b13ca10c45bc4ef396c235642d18d569dd351748f84ebd95e6168c57a4eaf9f7e3bec8554e5180ee007a716cd9516e6168c6c941e783ce155a6e0c54f1b8130166b5859d12e109467e58f8504a242d2110cfcb20de3e1411090fa980330144fe842d18012626a79808500ba41aa1d8c3b11311237e6af88de92cf06f44b344f7857213da713c34d26f12a4e25892d2861710ac185498d9abe263244fc19d113d23beb628bb486530ca4549433791de0cda194c347065137fe2ec89849bf709d471346498ace19226f9d4c125490f4e2a183d2984f186461341df9abe077a6f8cd5f20890c2639a83089afb00aca4c4d71885e4cea6afd60b0001132e26584790a86102c00b854508b9351e0c8944c892b13b424a48b386ee22ca2c4c5cf0b1101860db806090fb0df443e4d218e664ca268ec34d1dd133e60ca913a8ce31ccc3384c278e7e394232dc2550cb5302e51b88a31a55300eaf18b788cdf30dc3378b568ba7434483790e521b6174c81b4b059a5e34c43398d2495bf47f40f3942e957b485485a4ab5885a58424c7cfc1219609547bd490597fa2fe42598bf48c2f3f2c77d90c4848b36446bf842d14a504ce01d8001157900eea5e803a815f2c14605834b06a22ad2054c2bb05623f7201dc0a9020a033c6138c03007602bc2fe85ff04be09849a081490d460b946b5861707de300c0548105015e033c01d825f2682309c2fe85ff04c2052435182e50c2e35ac099808725ca024405f862b126a091456f8d1c815f18fc0d280a9020a241497b85ad015e33e2482c0cf007604cc044898e826702a497281050076033c6138c031a42052437d80131a8e17f42ff825f0d4646cc9a082e51ad64d9caf783ef011254b417381490df602446aa81331209351e0548105184e300c31f895905ca185e2c986169a4306940548105019e309c601803b04c2096c31f895926820b94452936699f3309c60180a912b25b32666ce6506cd32d68ba8d6085bb45740dd82dc99433e6c2e04c4f989e31466288c8785ee0bd45be4c5196ae0be46974c4f965e0bd463c4c3384ce0904616c267062e09aa613c03b037e037437d4c0d8c6e18e42c982de981731f41ab8ad4960b2c146a38349196d300eb5f80a895fb2bf4174918697df0bdc1768cc097db198c2544beb81c60632054c0a92db12f9ea90886d24112f6e2598d90979705248e34ba7802e04d494c4b53965e0d2c5bf4b3f965e2dfc59f8b4f08362df25a2c10710761c844574ae59906356467a8d5b0836333254acb45173e2cdc5ce841b16a521de43b8ae4870b1cc41c24a7fa7ea051a054ca7f015216e454a40a98c7e29fc01d80cf297a02a412f9341174e355254ad4bd0152355253fca7f297a02a44ce8bcb015200ec0678089011e3abc54a8bda97cb31446168c4f184e106c6194be18e5619d435d4bdf990e35da5edd4bd1aa92a5682181a5152a59f42d6937512b2500c182917510660ef47ce4bcba6ee00ea4d8c5ed0cd125bead68c668e4f26c4a5c40a9819e02a4393803b01220224047896f17952b7e56f834906ae348256fcadf09662b925e5c1a526d60524b5a851f007618fc4c78bcb0bf609924b7c03b019e023c0488727029202a42fe81a526d649544b78bca979b2b34a648d209797147c7b380e902661a1c285968b2339)) (q (ReplayFast.packedGroup 6 0x1a1c1b59175065e01ac8d249a9896610c45908695032a32fc58446b3973a2a345d089ef24ce2e8a162cf270d6626a2128c2c506d508ce5e481c3296e39448d4823303860942728d4b702922f240e18e511a3e223c1194f518062490a68fcbe91a3e201a5e4cbc9228e534c5f481c32526247a5e4d14706da2f240e1888f1625361e0d39242999f466c80a82551f3124b64968b6897932fa4a6981c32526451c962891fa222261c48f4b19a30612448c54ac582ba05249ef49bb944e2dca16ecfc72e664302119cb1b161e2c744ed8a7b2f6e2c82110c2211ae608cc5e48be9038600ec99182dd22221c2c9198ac506da092a16ec03b1792070c16e891f258a361a48fc0ef106b193c66b90a085bb00ec5e4823317d208842f481c32526041c9308e95031e067496f9351013639bc2eb85d927120b7458d8b0f14f62c8458c83cb06a24eba16ed4e71262578c823422184662f240e1822104a3488c0828107123d088641a82331792167c5f481c305ba444404d91ab04a22c6c58f8b0f162e2c744ed8a7b09661a4c58189bb04410b765e488350466070c16e8ccf123d20d61198be9038618ac9918f5124ee46ac58d8b1f106a41bc87d8fcb23663e1293bcf51246744449624f51979208cc31581c3123e3d448d58b1f161e2c2c17890a71f7a3ddc83191b38b9e196a48fc91f16362c7c587904596162c5c17884b321413d4601d8ccfa9e24982119c2331ca235cc6674e51837a2fa49c18d1fa44600b40359042999f070c5f48233100e0b741288ac51e0a257a128c1050b864b2c82f85bd07b615c412842dd9792170c0e18d1f259616f42b991b7163e2c3c58582f1227d09469a8879512be3f1c822909c84672fa40e1803b100e08cc728856f25be53e431c92d90b1e164440b91ef1076333c5b38251158908ce0de85ad0b6608cc1bd81051ca2176c31c86370aae198416e4e5197d200ec4038bc903862c4c627894a846700ec5f4880704662f240e18d8799ae42847958f77213a031c4f44d1f9792347a403c1bd005a01aca719043100d347e0e191b7158b2c6c58f8b1713b612ccae242338b6600ec5e481c324c205f40ce91eb158a347c82f870b23fa3a5c8fb866704662b7a68fd1b716252b162d985ad037a176c31c86370aae198c5624bc98386069c91b9263296e045c92981030e221d04bca874f0f1e2f24668864f29da40dc7e590fd21423ce401b94b499a303bc97191749793069c92987410e2a2fa491b811702065e5414183771ae6070c40694050f3e2de46c38b12977f2c7c58582ed16112cd65b68b3d05da2cb247fcb2111fe2c5257fc3d5008d2aae59a8c9b09662cda4aec7390eed070e0e187fa920b0bd468f82f918ed070e0e185c312aa164c724811702f6067455581a725be4a1c96e97a112b224148d980dd05de246c4cc895d0e1603c49d680451ca24c8a555c03b2ad60ec49919366920b070c2e189550b264b7c4ac8e49022e069c0ce928700764704bca895d2ad633444a541c38ff6070c94347a185ea2efc5d842ef911e45041b141c392aa2aac02281c307b60fa20e1c9550b26392408b819d252607d43d08aab2ad60114008800703764b9c2d981c30e3e18dc30f8619209e5d04a4a81eb05ba197414d91ab0e5e0d8c8a141c395563d444aa85931c92045c0ce929303ea1e84ab58045002200cc0bd92e705de2bfc1f481c303ca51b4984836d0496450c39741c38c7216cc2c981f5248e34dc4c685fb0cc2198c48295712afe118466b8fbd1eee426c840909f2146070cb0142ef92aa164c7248117033a4a4c0fa87a1155655ac02292e705de510c5e4890485df2aac4aa85931c92045c0ce929303ea1e84ab580450022001c0dd92e7236e0bbc4ac949506da1cbc19b9094a36f335c4a55143a36e48cc8a190bc955725549b385931c92045c0ce929303ea1e84555927725e64c8404d91ab1ee24b4a979c9550b262aac2de857107b64b9c94981f50f4249dc9b38e49022e06740bd81bb07624bcc7cf92d2a5e7252c447898f14ce1ad4239836305ea08c48ba8d3c955725549b397950b26392408b817b0b662aac30f8593037618e44c689b90d3e4dfa555d29303ea25542c987a11c92045c0bd93670c3e477c2d99795033a4b9c9798cef06da2aac3cf8bf913f62fc421692d2a5e74a4c0fa89550b261e84724811702f64d9c30f91df076206749738bc986da223a175c2f905d62f22973c7fb034e045c08192372f2a25523b2c76519354b8e5d3836aa4eb2184a334aff8ade49d457f859aa50f4a1c85052d7884e02e49b352d39f8e3cd4100909c9d834a7c84e43db8ae64b32171d05f07b657342cc82e28d673b0412a86b2850b18a414252cf8d4633a2962c03b01350a1605d82849c2f4f2c2ab4d378b26385a57fc61f0076000431c8aff0c3e18e42eb85db116e1a9469b52bf802204ec46b52b79e7e3bf412a8ef69b0f033c6c3895ea557009402752a59dce0fba94cd64d1a594a3e6b583e89827304c6b552879e7208047e542a591ae4d9a119c23305494a0e0a688d6a4f3166c9ac43858e0a0e122cdd1f723821294253859b2ca949d638581e91ad607ac08797a2a4db1854998525f855a3eea78dcf1b1fde0adc80d514385723efa7f2cfe5225a0aec8a1525981c20a92919d1b721294896b208b7a9a071af42104cf1ae36) (q (ReplayFast.packedGroup 6 0x259464d8c7d05e231825d0ceb723592d0639a86b89013326c63d82f118b908b6404822d16812e4e85390971f7a1a5c7bb4b8d917e06343df80b5003d2e2e45f818d00de007a4b2c96505d20bdc6704b879ef242c40638f2c83fb067404581fc9703410c02341c3a28e083c0e18b8719ae2e025c3c03b0002471434f858f24f625625c0c1c304861a425aec6a323891a464aa8fbd212e3cac81686911d8d2d6e66b8e5e8387083c0e14a93976a2ff44fd8bf517ba2a4c5f94b599a32353c5228d591aa22a4c6414b4f95fa2d3a5a9cd2f17de31e2464c06f11912d3e64d8c5905e231da5a0c8091c2d0bae5df82eb19360bcc5d64b27ad1e2c9a58fc86728492c3e06e88ac95af084c162406580ca0f8400880b913561e7a402cad71612201458749f18f3e340c05c83e093d72a0c04089e493bf42f485d86e9216d27160338ed88133425c81690a51f7a57ec2c1809891b727ac4e289f111b6277a505c0771dad27860af937a93b327844f5901713e1063e107818e9397276450589ca963b48041d54b1796a62d5a58ac07103192b5e56b8b5f068e2ce2585cbf917e210b44fd42398472580256bc355069e2caa295c4f30a552a160c0804694d754240f6418f831e18fa531ca8516b22e2c73a889693df2de45ab8a8316ee139c44b49ed90ce025a4d1cbeb212d063eb4e818e93173ad489c48eb9d2a155c14a8bec83cf159c74c81ca831f063c2c98e49022e06748a38be9058a262c903936703de079c2d98905031e164c7248117033a262c90381ef26ce187c1628be926e6079c2a295790ae615c412188ea83cf4c8c30f9373044e451c0f3829d005a3b3a4c5c2c517d2063c2c98e49022e067407480f10b26451c01d8959131611b49bf81ed2a12457c135498b8b2600ecbca81eb2a12187c9b98ece91d742047de8f47056642a2385ca63134629ac2588a7088db187c77441e7807600040f39322845f45848a7846d22ad063e0c79147058a42844f68cd7238a4b5434f80dd1fd200b4482871f0e3200ec00085b3045e1a8a0c7c95517d2167c385818f0e0200ec4ac883b13d24a144c5470b92aa2fa48f7914700760004162870b13da335c2d985ad238a4b5482f869f209e155c38c80dd0c9e3fa4078822f845e025a0c7c955031e415c5b382c5048625644f7929b16d211f429090a2831f16b44aa9147252600ec162824312b233bc4f791c511d6063c30e8c02831f25648e282c5048600ec4aa89ef07d233bc5f491ef228e4a4c3208ad71556193c4f480ef253e063c91696e91fa9063e4f4864f17d24a4c24696290f3e137c0c74ad7888a300a475c24312aa27bc98386872376560407789e9253e2b2c47988ea95973a4412d832a845b08b42ab45e7965e2d3c5418b7f0efe2de2117c06d045e179a53fce650a0d29ee30f8df2920b24145aa8b2d05ee2db2523ca471ac610b46ae470b99ae1c2c4828b66927f159c49f81c694db5cf403249eda222335a3b3c42d0ece12d42578db8934712d42578a6c831f193c07784bb1346045c0c789ec93df44d4b998fe293db2d6c5c88a8b173e312c24a8b96934710b45c384b31701262e5bc8b7d18062dd40cc96108ecf36d421684b31b611d9664d87670ec9247e2168caa91ff2b2c56b46b38aee48ba162c1c30d661fec1628b1f11fb4c244f348af9c1e14c23cec013257d1ace0e182c50d66070c1f846b38ff62c420e1c1c3058a4a4c5f481a9022e23a4081979512aa2c4a171caeb0102294a162c1c3058a0b8c0d486b30a621cfc30346b383860e540b0836c8d07278c5aa8b6308a22daa171c1c3072a4a4c5f481a911d20b8c8db45958ae60ef2171cbe9058a05744d142c5838606a40a485330c0e1aca119c15f01350886bd282e283870b140e1823316362c3c58f8221244604140839044844308cc0e189db0b2a1e741104595838608cc58f82c5161e534c5f49293130e03bc58b8b1515262c22110c23303862c7c1628b0f1636088453d8595162a12d42789661161116562308b0906920bdc5448fe109163fe4893416f820e13ac457871f02de1652119c23323620b14a698be903864a4c48f86830f3b0b141b6468391fe0b14119822129a62fa40e192930d0644444c38cd70c9e1a1c7f28c9b167223f44ee468393161e74544857529d21a0c32b929b0c9e42d247fc0ef058a08840e1836d131623fc5449143193523fe16280ef06da052411982210386380c2ba971f2522122c89b958107e227b23cec98b173a2a344f78b5d174602042798a7f0f5d10e6018883e858b451c3038233a9a62fa40e19293179208cc888898701de0b145d0833102ba23fc21c8b1b163a2c3c58b8b1513b610c43ce48ff84662fa45d0815d270510e6585948b16822e4c82342c58466067408b8be9058a2b149c142c5846603bc5f494d32526261c88882210386000421c815d02c20d74343864f152a0b1447f8b1e858b0b146678b8d09de2e8a21cc23301de2fa4a699293130e070c343864f08722c2465fcf1b1fc910e68d48d1f08712e860e181490d662c4a5a0cb4116b20ba459946b3a352347c4474237846e45d2119c6b306da08ca585c94b100e5402359c233179208845f481c32526069c91b9263022e040c97b86b293531adc5be46b3834e494c38886b316362c7c58e8a7b16162c5c4d489da8d67000435989e72376) (ReplayFast.packedGroup 6 0x4d1a6e5d14d22b12dae1918b23012209dc1f88243060208446e391811d42382a591c0cf06472c8c19182431e962c5c7224b238646084205ed207107e02f407a44cd8cc61332191c27703520c8c461c1cd051a044c0168f4713d90c8e46182770352372c6b583ed1906073414682e704c6085c5918b6b114a0b441918e3c9b9709dc46181cd051a06a412183011d420fb47058e1f124a40246e348c38bd2372c8098e4104be3d2c13e827f03021c6c19683f1118539068098dcb04c60894adb83ed1c3e3704abc830519da390438f9017a4e20a0a809c37d04ee404c6e583f104c608946e089252b323cb485c8fbf2b6208145964dcb84220df413b8dcb202706a4089802d1dc627b26e5c1dd03e6090c1318225044e05248d387271c8933ee7fc8efc918733ec6e540cd835a033405688c28f1b06b40e6828d0f194026096884094d7387c5354e45a15642f4868847321691e36afe878c9c1b059495985dc8b5706b4996445f818e3cba13bc45f04be033c22f821705ce0fc413b8e0d164616ac7a54b6bab6239147dd82b11fa52c8e5aa8b6b13c651945914e0d87e209dc10885ab839a17a45228d551aae34648948c390e7a383213bd00908be089c11283f10bb609740de91ff2b6e09dc2d5830528ba45d2807d68d2179402622f821103b608941f88ae49fef510c5ac4fef9f8243241028f2e97b736545ed8d8c9ecf022c049801e9c03022c8d348a585a2380222fc45f04223d9a22fc45f114a3d1e0e6828d01ce1d32452c45f04c2229410883f11e8d229622f83f11c3e09846e38243022a07ec92b9303114a5a6a7f6c2bb1ff243327f2cd6b1c153f8e9ac91f71d41382e7df8f2d0046382a711ce230421382e7df90b91e5a382c85641fb9d6e46b49bd8115022611840fd88669fb31a8c67640b98846108405c97549f634b0422c854b125526467e99733219926264c8892905223c1c4c483a89f4f4c84bd28df12eba09f27d2cf5f1ff23dea7ccd2bd021137360ed82109b673f1c8608f8120da38ec86c4d399aba398266fc67b07fd29966d98a651a7211446e64989a82226224c8c99119bd230e70f81ec88bf033c22f478d9c3e21022d5d68d124a42f222fc78d08be230c0f9830104221a1c7cc8ea107da5a3487e90cd1e82441c86b8d61091e16aa7ccc8c30422098c3c6845f0602044c0ee889f06ce1a1c6e0850b0d1a0fc4732968d225235bc8c94f73839a07a41468f7294c73f1c87482051e69230e131878d08be04541738e8f11861a1c70f8f851e963c1453181611375298e2858a2714c53e160f68f73a506481a461c26306621e3422f85e926421a1c1f8968d0d0644a4461900e88bf03a40788f5308bd2fb66cc91de88bf03bc08a845f06021034131821106620d9c75083ed17d935b67e69733218d2fb61bc8ea11c3e07c44208011007a04e44d5842317d9103607480f101de04541be93211ada36640ee91df0c8a098c8ba85d5081a48ec1b3445f81d203bc08a830504c60d9c09a845f1ecf3d2c1f88b6088bf0c141bd82d105b239940438dc12416141c22f413581d203c46b68d9903ca23a409a91749eb74a6c3908d3c9ea7471c9c14f2180e254b26f0d02f1e5a52bc8554d6d84fa02cc6b64acda52e4a420fcc1f9159935761bb83790e4d2b3615d8f5b03ee41820fcc2bb040a07e479041fb83f635724b7c59b27f91c9e4b78de1159a1c9a51cc42b086228e27a3cb611b8e3c024b7cacd12de37825afc35716bd34ce2178d329d23185442a45698ad23a427a2ca610cea297a793c0b527dd3c6e01e84269e2755e462e4ed9884e02d44d54ced99da0c1276bcc4b09513ad65068431191138be7a9846508e63ad2465c8cb1c5d3ad682c81f72025317662e91129b970a146e54e7582b2053c0c64a1d9c8228748fb45a587e24b0c1f444cd9daa13348048dd0852f39d42d28ff9052d35767318ff91c5d34363588d0c99bf284463d8c23195a065c66f4ce19aba338274cd4450d1a1996332947c821304241724e95ad163942748c05b0a2139d67f6956f229539467fb973322a5391615782bb1e8a08148924e17802654326e8c6632581347e54184f516fd11ae2358d1e9b973c043414db9a3f2574a235d1771b7211d42354db9a2ee3d9c8bd4db5992a138c64b4db19b2e349419c8cfe9abb3574237847122a535768b08475229d352e8fb83049a7b041c2548cc38e26330a68fd1791f4e45f4232919899c3456c8b3847322a1337e30a8fa499b3168c9244ccf825e1362661c7190e3e13aa63ec1650256469a50eca1d2a9e484263bcf13204207fc7d84297a0fe44648b5829722d931767ec911e815302a480e82af22453166bbb9161222a0acc7f74c4b8e321c7c39084ea874f17641d340e381c60a8a235c46b22e5131e6e584c71ba12fbe6e38e4497db5ec472247a18f424d220adc15512d9054e0ad815311712c7658e85f497d715042a4854b2af244da5e4c5d91cdd26be2f684de90132e3c4d78c9a831f063c40482f705d233625d6c025006e337a56bcb7922162dca0e1d7111a95063e4048cc305da34f204cc099031e451c0e18213007600045d68ad681332b5c5e48243038618ac04c4bc995ae070c1099147007600047b98bc9175b17f42ff8bac95af070c56b4bc98426451c31e91c519ad2efe22092b91b512eb65ae8cd692cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45d41518fd5257a1c9c5448c9a872706a4770874307253b8688681a91b8206e45f494d32526036415196270e220cac3938be929a603646e082a325263f5464d8a890b6e077c7fa4b5f9f962d7c7e940e181c20a7a733c06f0aee36ec077806f0aee06e4ab881af02460ddc733838d06b6180470f8dc1116e0c0c40d896f1e96179e78285e69daf5bbc6d44e6780de06e401883771cce3ad604b806900ce1ff26e1cdc31a592f06b638ad092a3152c4a88bc08263175c1bc91e302620dec16a88b69d2b12d42588d9a8ccf325c2598c9281cb199c07286bc99173ad46454e71a9760d9a546ca8b151a12cc5434e6784c6176c712cb4b00dd02e62128d6b01711af679386bd0f3d27be7918f6f018e41b23eacf3b018e3e1a0dcce2501de01bc4f781b90aee1f524f7c06f1c4a06e42bb84812ae20b9c1828e6705a23d2cbd589ef0a7618024f7cf0513dd399e03780310aee0ee40898e25022a12040dc957100025eac7228f4b1af63c145bc853b0796439a722c3ef008a4a946b588bb22e93896abf806e9a0757144ec445988b204bc7d8432f84ea07a20dcc1b900de00c4ab885770772048c1f283012f564fc419748c38362109a197c7451a0639b4197445183ba47c2206c69d253506e603780312ae200042bb85e9077a048c23088c30662098412e80e90602084423f8e1f1b825c4c206895b054639047118e45006600f421481b9220e424c87a90d721c2440c7a08655097e38920dcce6708a23cf47c4802100ba06e2712c4911c493626159908e88a31ac452d8d2f1b5611446c44e67a1ba3feca724e45a1fa422c7e590f721de436c15984bf1929230e03785770c02176c46182109c8347c40f848c3822a230c1314e19a15a40bc85985f92105382e81a90cf211217e48714db3aef243b20dcd0ff21e2423c0dc90dc9273037c49c4db1851a399c28c8e709a0700046e094fd1a0636926bdcfd906090c6618c83669af30dec1824ccd9b820a8a651cf45142d323679384269913369462e4c7da1923fe47e74c699416098a62fd68d13212e8e7e68ff9218d2e761bc829e9703089c13e4b6b8e263b5a51fcdf31dc2405a4c4c989147d2d7e23390c296470d245af4ad383f63a82539c69518bd1e761068584851f1e740f64185830a0c120fdd3211f4e5e942a08ca2819b016c066406f83f60a3c0378a3d82c25742037c28f00de54d42eb85db28fa07ec40d8e0304c60834bb88243290202346d8815f144d11ee23d94e8851f384c03781fb1036083414782612516090c4bc808c851f01bc40d830303f65eac037881b041a15bca7e8dc114e6097412181f306ce0c1c51e8461051d28f628483010d1a3992191cfd3207e07dc7a04295852a20ea0fdc06f147a01bc40d806f064607eca9a85d70ade53f404882610292097c12181f31c06500c37d93cb1af21c9cb828e9483f701bc0fd8a818f0e54d20fdc1fb06460984045809301de097c03795350bae51f46e082431c323d1c0a48a211b4a057c7898a272e5d07ee0378a3d048601bc191825f04c254d46e08eb710360c0415191e30e4e07ea51ec30310350c8e037832310351dfe0638f5e84ef45c413b84b30efd236eba488da86470c0c1914a3985363e624c4ca3914790cbe6e0834315a502367df8f2d011a3912191c323103601ba191ce13019e0cba147d22706463e946d9828f07a73e8c7e094af1df90cbe0008a7304ba01bc106856f048617a417395351c3e3704a7e83d3065e04f41af8301054205340738161125603bc22e846b13110cbea9a87870bae15bca7e8dc10e8a0004106836706f22b4c1808ba70686041c540868d22ea0cbc1ea8a849503142c9a9968b0732440a539cb8500dd28b645f860488bf117c7314a21a34e410c4d34877a16243b415d8fc6906f2e0400f445f9ff238a2066c0cd1f810a3e7fc845f051d03362888efc80df03343e080cd00de0984925883707e244a241bc0cd06060bfc037836106b60cc42f483f1145a2f7c5108877106e4c4c6bd85a321d128b66468c89155a4e14634477f93ae29e43bf8a3084fb366413e485f83ba007a3c6cba3173a13cc546406f819a1e3493f8e1f0e2a0bfc6f7806f04be02449a381eb1e96217a510cb6f16da2cb45b493131501217e6f78dc12cca3c446f782ff0d1a4e442f3406f819a1e346e082ff0d1a48ac93f871104c648a4afe85db00de5bc23c6c0cd07e20bfc6e08e13190644a43468c5c81e703ac0798b8c8d073e9c6b5467b829231f22d5cfa32ade40c2191d0671ff23eca13bca71026b29cc510841b14590336709832304c209dc09a83f10b5619ec06695b68cf70c043c68210826b0c8c12e826104ee06a412183f1026a19ecadb8c83244e387c0f581ed10be0b4400888d71f0a0534494846106ce3c1c1d683071cca1fac4d591d91ff64a5477990728cf70fc409a82770646370470f82610352090c0f983010422388c64181f110be001c00988d7054624a40a68f0701ea11847fc97351fa63f3c77e95191f8504d61f882770646387c000825d066206a42f493210cf61a0c7a58e49060a0794168889f0a5e0d9c73281350a1119ee13b83231b82000410881dd0602097413081a902261034346852f113e3334284432386460fc41218b2301222dac7058dc71fca3c0485e90d1165a19ec5b74e0b86462c8c12f82772e4a) (ReplayFast.packedGroup 6 0x55c018857706ce1b6406e896903c23332066c32d00ae07cc057826104ba090c91385692e6a0b744c886b5019a326a37bce792e5d1bc6378820e819b0ae47af80cd1f651bc60e6828d25262fa49b781a7246e085438a91df1da10cb61d0832d00dd0e8602b85b907420852351ca7f06cd0e8602b85b907420844abf8c668743015c2dc85fd0bfe02bc12e800104220fbc711859d074225c21d9c3b319350b7e7868f5705663d0a0fac43f1f4d04d628785130a2a36da075cf9916b9015e09a8be900ae15bc057826104ba000440d85fd0b5a18e431b91472646155c16f81f519ae03aa0fac6370c7215bc0fa89550cc234dc60686a320ba0b82291cf771f7a418c84d8e3b212d09de5c7919280af04d402b87fb1c2607664f38b7c81d73b044f2405781d617f42ff81350002015c7d240eb826a02bc3fd8b892d3a451c2fe85ff04c20974000929317d23e941f7957f2ae2048c26d93231ad60e8421f8b5d1f4e335c075418589b610fa09ac0af0de204d41b0818525fa06e20c2c0af026a0d84378856f04ba00042fe85ad0c7218dc93d830506f61a8c3308663253633b460280ef2afe0fa209ac6f110361bc400085fd030a000437885ad24f618dc31c969d0bfa15bc057826104ba17a44b9837706b60bfc0ec86611a7a34dc91088db13b204d4abf850b0c9e11ac3128b0c826b5a74057826104ba090c2f48277091a13844948291244e04d44f7805b00321444160427781e2045405780010b5a49ec31b86392d3a17f42b782610bd20f94ab888c31772254421f8fa7026b09dc09a89d714e229e45128a31032a5bf209ac1350e6a12cc2918a2b13a21bdc53749d999362aac1d989cb013e316c0e78f6d018e3c524e5cc9b17ca12cc612497386ce4b3c18246678cce326a46dd5c511b5217e70981b88de31bc407797208de31bc47098e670de325cc378478d90be295a378c0010de20c1408280af04c22e24749969d05ce0fc43c68115024655fc94d913b1c8a10fc7a58fa713d2340a3c6d57107e11bc600085ff015e0d6c17f93b107e251140919204865b4c24733422d891655fa057c22d1c2602ba15bc72b0de108b61169309015d08b611680af000202640e6828d051e49ec32b865910060fc2147c5ad0b3a0fb2116c0af26120f2c00080af0bfa25cc0c2c575260e18e431b86591dba368c72c40eb93d22762057c32d278a3c8419680af2a12097c0758f850bfa17fc000937b00d2019c991828f0b5a18e431b9367045a0adc08a8184856f0b7c4aa9345165d0a3e1478d790ff90a3eb4e94d31f4a12042438d3d056d02be79080eb1f0a0cb42fe85ff000203c407480af060a0454089837b0d4611b43c683ef0b5a18e431b880324f633a42f68661051e35ea3c6c30506f6098c5c58d6b00e6461c6bd40af81d60cb4b4e8f211f0a17f42ff800129a63e9424084871a7a0adc2d686390c6e49ec05786611faa283a15bc7fb13960adc65f8a8d0f1a2c8c54449cb993629f45958b3906a22a2242fc4b314a90ece50a84b3142503ae7c28fb107660cb42dc885f04be03ac04b806707de3dbc10a485f9f623e14243832d2f7616e424083b300023c8407483ef015e272c42f8ee122aa42da790c0ef1f092ee6204801117723c8420286450e3a136a7d8c32d079716e41f840eb842203ac3a640af9f4e2e1c39380af295a0f2a4d8c5071f6a26c27d3c7d521cd3e16abf8f85065a00042ff85fd1f4a045408993dd060a0dec35183f107d216b431c863711d6200c93d85ed1ba219844d58ee71af53e9604c83f107d216b431c863723823e664dc91369f0b0cb42dc97209edf4c8c711485f8422098c42f8e229e27325c64884ef19393c1613a8ace9b0318141f44601885a12cc6c042b79e0a180415b82b520393b864bc8a889beb12146fa4ed7a40e4dfc39141c58dd60712565c3932c190e6e1cd8ed68dab1b54565431b8e220c6a679ccf32c110cbe01e832e9bf70d749ec4dc189121a1a6dad1d120d1177e0c08dfa84f3177c13c4969837e25a2608c1bd1705267e000803b133d243e000803b121d0f061ce83c097371cacb854adf807646224dcc1bf1371233e01688ce838b158c0e2449583261252561cadf20bd0c6e38d831a8c230ddc5cd460f8c1e184429f4a9d982e30442768a9c931b16c42ab445988b21514960435387a2323219dd75b062a2632094c12902c90ca61a9832906762b0a679c34706760d546794569a12e3ddc8318f2b215215a484e4c67841a0fc2142d1ed05092c56b848a36865b0cb430343358652319c19a8bb084f309e4b4749ab874e2c544d54c4b9b6a3242158c2b11f752e166cc8a6ba0aa477a196ce67065a450c64d8a6b1036279a535c0e7041e2e143a6c1cd051a1d32300cff10572459a19ccc9d18f20ce463543938e26312a196cf6f103637041c98ee100de15dc23f86012e26175c2ed82631d6e5424017809723e201a40338a6b0f3e0cb46d28f131e122cba770d4b71dc1347e68f86249edf37bc7704f458ff64b344aa47578eae0fc2086c1e1021a269a791c1992d253c167ef912e9dc33b840dc91429dc30e4c0dc8fdd19363b8487286b521d93b867ee909c96d72c1c3058b6a90bf089c42f4b85970a0852266c47d09990e4e1c98e6725190e4e1c9881b1b8200040dc96270e2e06a45f4811701b2041408183f12afe)) (q (ReplayFast.packedGroup 6 0x320a4cece2307dd233606f88cc9337223c59d824a932b46ac14c49899c3653b24c0c06f04d525f641d8298885700dc215495d9cc65ccc7144957a5a23d824a4c0ab0d0d243e01d85c3017e3bcc487445588aa550a497c2d11bf24fda48ccff50429243e8648f3d2ea2434a486d2271252591400c490ba16642dc8559533215d23b6b4295ff17791f0e78e8ffc882f06ec022801e8433373c17b8d3a82e700e43e140ab81de02ac08281a504320dec433803b11da05cc3c7937522e905ce0b983f1015604140d28117043202ac082837b02e600ec485806f1d9623b40d2886708c202fc5b084171fde45d4019842b1de63cf2485c0ab020a0dec10c81a501e23952476d6bf015723b4055814901d21bea476c1a511da0b7a1a0c21505890cde19b83409203073c63048ed843202ac0b981a5022603c472a8ea729060524230811301e245d472a806b051a398c714845f0d32480c6fe40ab81565b623bbcc9d19b6325a36bd5011345155617482f719c512e64b08c62815700ec0b980ab066b01bc30340ab843205cc230803b0156090c04780e9066a0ddc18194030ffa471c2a3878f082e1d5c25c4335866a0c1225cc45f12021b5a215d2ab004a393a19ac0e9043202ac12d808f0112090c0b9846103e60cd4a0184b92cca117c3fe80ad136e471c1f485550c0a4c1c074833102e60694215847d25361c4c8f286a288570e7c2468449133a25f4471899f1336265439e842b0eed12e60748219011e090c0b98461034a00ec05f8881238e19141468e631ca638a4763856d0f3222a43f983af1c290cd6074821103761bea055c173007612e405580ad22ea151c1b683030f1e1d5c19a44b98432069425c80690c8a0ddc74444b9897208621a0c3411301075e02681d68433547c47680e901e20c0c01d82191ea523b607480f102e600ec7a981bd02920db40378266866b0c0c20b890086530ca419a48d5887e3b6a0b9c1a502e60b7e688811682e703bc2458461034a00ec08980f101d2121c240839f019e0344a018afb015602b405891c712d206ec2a885470292495426c83b91caa090c13088d507ca4fc448582df161a00ec05f8173168e2c644a442df837623b448c8e0a82e706ec0de82df12ae00e44868fa91f72401448c8172921b487c4ae85672345242e4859573168e4632485c933125e246447648d582920cc40dd82111e96243448788d51e22242a4aec56b243d242e4ae890a92e72c34597497185a2491a36bd1c70ff9135ea5692b1047e1b5c26b4957a23640041599184925f44848ce82b320291c361bb95fd245638f2334cc2d1d3e30ca2c4ca9b1539113e34a8a1e83cb13b42798b9682a303c40a880ef1d4a1c340f2836706da045408983cb13da30b20f2c1511d4a037438683cb0e820e2c08982ff05465b8c342965f0c3a18fc51683e882a30f2c00081512d6a18fc2d685b303ca19a41f4444b86f204e45c58e6482a30f2c386862b00020ddc3a0838b0a6618fc8ca864123e616b42d99205209e037c23e844b089e03bc08980f107d20f8c00888bf007e255cb6f8151087e162226fc4df150a472a386c70d07965ad49e2830505a203bc230897911f521f66748b0e8e1b0f2c1f88001278a1c3424681e587d203a407881152d6a0c142d68959125e33b438a8d6b03ca229c5f6917500e621f2386c3cb2d6a4f141f483f10b6616b4000847d0cd30c144ac8cef19da19a46b5870d03ca155c31091748b133cec88090c71f0e1624838496da6e60d9a497c63f0b6616b44ac864124361864a17928f19d90cce1998cf0923f256441d48fb91f6378247fca971635101e26a840691b7236c56488ff148612cc2168d0515f1236e4e48ac88cf7480c7304359833a19ea1a0c3590681206e5ea8c1487970f2c05746f1931234d42188d328db331949c38cb28d0b2e7449743cb8796023233cd0fd21160acc7e54409af321764a85840882b7026c016815a8b4b438488184bf21e915a64ee8b31085a2cda29dcbb12b0e2eea275cc9f123e284213fd3231aea09fa046c08d0b4913368088fab1e150236046840580ae067e2ba95a10d0904c679780c71ef503365e28c0718122edc20d8bd0811b015c00083f10ade16b431c8637011a033417f836d0ad20d92066c00100ae0fc42d686390c6e0fa404681310ade5a741828377034e044c202819f079a23ac45b80cd093a11ac29d8b731b2e363c6c884e51619067e8cf8001202e374426684eb06d6067c593941f0cf224c4385864f1c5e1bc436c44eb81da039c0a6818d117e3c9c30244cd85321332202c05707d218dc31c85ad0ade0004077836b1bd210141ea84eb0a36176c66844058c72015c20246f193de031ca3c46d99dee3d7c34c8f6c899b5d24196d5c513b504c6b15832d099902361f483f10c6e18e402b8001278a0c141bd81050db239bc2ed88b702621a9408a808d01de03b44b6824b1525023604d87270496023236cc6370c7216b42b7832d1f1e304a2b4c12d2a623422266c59d238235ac60982ff06da49c445a4405833e39ba1d0c17911d50cb62b781cd2c560cb414688ea865b073414685db116e0b6469b40cdab420584266836b0a0e1b4c2ec85fb080a54b436d8ba6815f181c02bc0570742384a02bc0af00ae0cb406683a108fe098412e800125262fa4378820f042a00c403c85b12486) (q (ReplayFast.packedGroup 6 0x153c35382d523c625bc1f285d926d25eec36085d30532118401d8e0b1c324b9407788da8d83015c12583112811129666184a48d0700ec2b783b90c2f015c30444cf877200ec02b8a54888f1eb460582fb18050ee624e86390c6e15bc01d80010d06111c38c83b90b2249ec2f68663253601921dcc49d0d0617f42238243077218e431b856f007600042f484cf0f82185c198825d04c21b04213817b030e571c47589a501a9185e31c92f0899f127434185fd088e090c1dc86390c6e15bc01d80012d3a185c26789c9084e10840c3924511d61b6c49289b893935ec486090b11f8e356c68c834b1df5133e1dc8683093a17f4223969d0c2e18e431b856f0076000426797b121ca2d144d244cf893a18e431b856f00760004213842102f6061c03889ab11d6133c36d8fe7179a26e64d290b48c2f17f4121849d0c7218dc2b7803b000217a4198825d04c21b04213818711d6356c68c8d551aa235644d284c90c2d1b0636097b11f023f1c860906d0ada016c6ad8d5522fe27224aeca4d149212cc52546838ade5e8430443b9ad3a0ee22fccfc31f463f242fc8fba888f18e42b788170b810ee6acb83b92b8a1a0cba484468d0715bc96c43b9807615bc00083b90d06001c0048cb50ade00ec00097a105291276055863902fa47947398189031616e424e94f91cda2b7c4dc8db524063774730449d8b7207cc1468243093a381c01b895d1cc62b1471c495d8ade48ba24ec03b000216bc93d82430b7207cc31c817d23ca062c31b97b1084e12744ae4ac58ada243a4dcc91b2cbe266245ec59114da45a447546838b224b7a24ec5910ade0ee49b280072a7e0f84b2f8187031222f43cf41fb83f618e431b856f0b221a0c7f1935915a60834769849d13720b8254fc08f14fd2a762b38a1e952f16bc10a4a938ae636ea4a4c9490b852a362b58023057208040e441ab818e06aa545c25b23bd1a6e2b082050d36484a544c561150f0814542c039121d1ea604780568ed3016c3d4876910d2543c04283450c4d29fe0ae811502262c7a53cce23042929c6389874119d929be46b979494ab0f2c1624a43a6864a22516c05704d5024e04983bc944b1cdc35d4a1f806e07dc4874949a5b20262093cbb71422308c6548cad024e31ba436c0272a06252236ec02700463bda0a2d4f310da189a061c16d01860512194c3790652398226ec4ab094e1c4c38c84dd0db913e6385808109f128561b5902306c9284e2a285411c2e4fda4f7d22d295a51224eed43b2dc1276e04f91f32f61276601d81508a673eeca1f902a87431cfc29991c3184e0e8432149d79b020fc2328d1ab2282194414f49d1853e0a8400b8ca691cf2e944738b088447173c11149c9805256149e74879ae4e3e5a40cc2671d5608ac1b345379d72257a234d0cd1ff23f4a0f2c46915162e7c5c8844903c911a623484f309ce2e542248b9888d32a1c54784490a55111e01d89e4886706a47a840d593925cd479c90c51f9607ccba480d51df643f47e58e73057619e485a865305a25b8c01e87fc81ab164c7e590c5005615b42b8930127aa4944bc790ef211618ac01d83cb01aa21e487d87eb0fda1fbc58e8823103221a42e685cf1b8214dc86d906f21ee01dc23484471dbe103c272843321c927268069734937b023c04b49b789f6112471085310e3259ba4cfc5b9133b5a746b04949804e071a499c2750761243e0119524921b06f4821823f047a366445a48819d423c6c0f848339aae29142178d4c8f1f423c79482051f751e1e46b89bc8df7489458946ed8e263baa344c36104d5131601884c48bc7178c11e465fa22e4acc45844e99cf60b92262c5730771115e2bb806e88ab11e41de40e385a2038a206cd852aca310a1cccdaf0be236aa16fcbf317ee13a45ff42778dda1bbc88441a5a2021bac88140e1893a166432f86a681570dec1bb8e8f16b5023e4a4801d019e0244070808f01560de41bb82392d163ac2070c01d011e057472540d1829a1912058ca9f098a2fe2056c31701c1023e00e80ab034a03b407380cf158a233cace8bca803b2bec9ff890f04ee00742b980ab1b7500760d282df04ee00ec00e85c3007658bc17380ab034a5afc9cb88811c361e1c06886fb29da1a3405680b101be115ca9f93f1011e4cccbd5871123d1023e6b08f691266458a00ec2770156069401d83e90b2210349479251003a1f04925923d249a1e3c3e2940326ea38fc22b850b01be11542358399161a2dca00ec40d07d209dc05580cf0d12023c00e80f48d130694b3293750df6181406f8d4a881b09dc1f4803b048602ac0d280bf03e65afc9cb85b7019e034468894032cca4dd44db8605235a007406f8833081a1c4c34491e5121a2d1c37b427784ee243e06780ab1de9151eb478e37116114162b393571d3509de0d282df04ee267412180ab034a00ec06780d124ae500c04780b1076e141417f87c1129238f4b468f691e96407a282c99d04ee00ec2828dc71de642e2282c99d034a00ec13b80cf011e02ac1db806f1d96034405880ad2b3a037c6a583dd121d09de4ce83f107de02ac0d2803b019e495c68894032cca4dd40478d6b1b764c247a585410a86151c1f192550df620cc06f87130e3247948e58f110a0a0e6413b8b2e933b02ac0d280bf03e65afc9cb80d124ae500c4db899d076e08444208d41121a) (ReplayFast.packedGroup 6 0x176c12e8325164d18160478a448bc301949d84599811e0cc42cc836106b6356c67a86c915b629142f485e11aae4c546aa839508af01bc22b922e8bc34b94572459997c6356cad0859916c2320c0e092911fa619d46ac4599a726181a254c4a9094e16641ef45dd9e7a031c87445d78bae1cec3988dac8baf34b43968d308ba728340408aac8a3b3d2c1088b108a3700dc2b281ff1eb90f2601181c711521e4421783c889bf1d1c95d85e089b7080448744cf8ac218bc8f0865a894b0aac84944a3811e0f2a250c0c7243d12768838f8d21ae3f4c7a08c350d3511d60d28b2085034c8c1408a9703e1117e75091e684ef007c45f860b2b9613720d2c9df04ee0692204d02f1e5a00dc79690bb21560ee62b28f5c876f4c8493092e90c0a084a194cd370c3e491a0eace7b26fd060e023802d1d6902ae047809a808f39cc02381831c5202ac0ea8ee51cc60ca428e8e851d4e11cc7fc418b81be59620c1c0ab02be34e2055c0471d4a398c1948ea71c523a1472e8e7708ea0acc74140478306023c5d0817d0e2e47940c18e7303121c8402384a90eca023c00083b71d4a02ac194828d039a00b40ae83b9011628846444047830650241db8ea50652037ca7591ad2b3a011ca7183b90a3a39dc74086ef1779011e0478001051a07340c4818b012638042a2804707aa4b020c1c17d0e2e4794055871d0306120424380ef09b62bec392818b01a61e7c6d288d4876f1c5c0be88af005a0edc38e87250e2e060c39083770902121c26d80ef1aba248c6b78eac87730de41bb8cf3119502ae14681cd0772084405543b980ca1c9438b864086530ca4a69837b23760a340e6872106ee33b2194c40903e60ddc22f868701de0ca41dc4499a8120f2a22fc3772b290f5e24583d688134c240f98243051a398c714845f0ada39cc2378465143e38244668e1087731184245845e87474d4c9e6935c87433f347c3825522010a4e3668293282d0c9e64d8c6505e23202161c08f1fb90a5e0179652850712645bc41fba4120174a7a41cf811e00049214173825a3a641934159884209e4211415397862ea40e78b12826f0acc68640f38e260b5434240eba4b63482032d69d068616e42b7922f02b218dc1a185b90b5e03cc0758065007607ecbd8840102a618e424e8001058621843308663026e08342b78283099e591c4f0817318d10a0e6a7846b13c2142c0b08c6883f7054c31b849d0c720d0c01d800101d60b0c33085b90b5e03cc0ac806510c2198c09b820d0ade07ec2d7803b000217b42dc84cf2ba611ac4cf8625231907eeb148c6902c205ce18186a282b30d0c09b820d02a618dc31c849d0076000407582c30cc603cc2d785b90ade29b49b497b102b205cc2f689af2a2a05fc07884de82e7141c6a1815f04c5056631b8639093a0d0c01d800101d60b0c430866301e616e42b784cf0d05054e31b8639093a0d0c01d800101d60b0c43086610cc617f40798137041a16bc2dc856f04ba282c53693692d3a5ec40a983b9099e174a0a9c9af03020a0c36985dc81d703cc1a180eb0b5e127431c856f03f627e2079c343026e083407585af0b72127431c86370ade00ec000817301e6198c2ab8c1124f637c42ec88b701c212849b481532d3a5ec43524153861a054c04d40f3a7e215bc1a185b9245e18e424e803b000215bc1a185af0742155c45b84a30bae1764608927b02e618dc07585b908125a74a8a846103e60004346823301e6141c36983a306d65ec41258c5d052d03ce0ac814f01e50e860b98637007600041a185af093a04dc10685b90c7215bc2a786612b42146c34e84a50bda5aac45e83a1248a350c6344173af7618dc01d8001068616bc24e80eb0b7218e42b781730cc6155c608927b0bb222dc07084a126d25ec40ad86a592622f8a204c6370c7233da0b9c637068612742dc86390ade05cc67b84ce82e718dc1a1849d0b7218e42b793651a8a11ac6a74137868616e424e86390c6e15bc01d800102e617f4161866310c204dc2678d3d0811133e917848c881318e41a1803b000205cc1618637026e15bc07585af099e127433197bb0b725ec410784090d0725442e9d365133e45ba267c637068603ac2d785b90ba504de31b834301d616bc2dc84cf026e174e2e9820e826f0d0c2d78637026e03ac204820e8ba74d64a388880899f05cc2fe86370c7212741a1803b00020b0c331856f1a7904de1a185af0c6e15bc0b9849d0c7200ec00082c30cc600ec000969d077217b44d7951502ee04dc82843b98a0e03bc2814173ad3a03ac1a185af093a15bc8fd880302e607eead086a682e700ec2b78343179203ac2dc81fb26d25ec49c9922f219e42747e390c11e6a2bf40b941fb893a00ec000856f068647ec4018cc30bb616e40fd820e80cb019476c955281d703ac01d80010c6e0d0c2d785b9093a15bc8fd86092b42200c2ec85db0d4a27c4b4e85b900765ec41dc42db85b6083a1dcc6a50b7200ec872891b133a0c4449840eb87720d0c2d786390c6e15bc01d80010bfa03aa1dcc30106870ee401d85d307960f9402b856f099e12748fd88032b420d0c09193f08ba700ec1dc80570589133e1dc803b00ae0b14267803b0772015c2b783cb25ca0db40778dba899f133c09183b9099e0f949f884cf0ade4c3c34185db00760ee402b84cf058a18e424e88b70b5a)))) (q (q (ReplayFast.packedGroup 6 0x159c3794047808e04dc74240479c523a9c0238db51c3a009c0c48e7d2b1a1e443a4817d1cbe021414681cd06f60ddc2bc83d707f20c1473994751b6104de71480471b6a062473e8e1d004e3a9472e828d026e39ca0c4cdf7010a0a340c4848b1d0a15ac50f4189952602120bec2e729a5021633d817d1cc60de41be8e611c9a395c7348085276a538c11d8e811c3a171c2b2825706f20ddc7538e2910da14141a889a0810b0df41bc8e571cd2398c12180471c3a00a402e8d39027a02143b587991cc63a9c0c4467b842e05f47318377008e3a9c33d8e291c3a3b1c02d87990ed64f3c09e86ee83133b1c714417d86fa05f40c487471d020c9472680471c3a398c714856d1d4e00a46da81c70f321dac40e813d06f20ddc1b347479cc638a475380470d2e3872397c73b15211cb679384228e4b3e2c06390ea8e4300dc35888492576157238ecfb7256115760ff855c8e2f12ccb98470f83263b22377c3790e4e398236dc08f10665a74bd846d38e8208f2366c0650b7a01bcbad46c180762912027c0c700421d843b6804f0006483a353c2d71c791a96b1187b884e71854139469b8e661d522c0cf2b212e426485295e500721604b1246858c5e355a265c4cb08f20ef4004800b1c09058e7b8803b16150276035816304b6027233cc08f2a11198e2338f188ca3041c433801c8c83011c4674637808e29fa1a9c7210f0d056e023815a802b00541a9461b811e201a2f0c047101916ae2f1936c868716e41a140f38e3e03ca203c075080d166601e8f0486371c7418d4597811e4e320f4c1ef0a9606ec2a08a6b03d10f0e0cd808f1e450f061e183c085df090c177456983e63d120a4c149147115362b28b1c8a6f06f45c54513817e1d9a275c57924e9007600e937a86a7001c1a943bb9abe2e12072c1bf01c90ece0238b1e867315345f5433386660ce211ec64302df0194320415389f614b20a8c3730e561a543874135919208f2094c149033a04a204aca9509662d0c5ca841b16a10236046863f02a20da48a392e5012a4f141ad813502a605bc1bb81a7020e219c13fc03b26f505be97293c50e824e4c8a3809502a20d6c1b4813502a6096c13f807b0b3e023419882e70f82326c01d816f0766183432043b3993629cc2758513076509fe30f83bb04fd13ae6388ab319620dc4364811f0f090ece64d872b07662ca462a8c73183a12cc47843b399361cac53983710d92532c38788890f761afc55583b3139612cc480888682df32dc59c8c6519661cd425988f1243630a209acc9b0b3e0b9c9c9874106ee00ec33593070d0e3b74ac0860d0c3e1874b4e813514e605bc55c8cb7143232946598191156905be39586bb111249a4a658c1d16523154504978918d9054e0a88369278a0d6c04a808d27261d04972803b0002190490d89590c3618642cb81532d3a16cc82794d7002e0a7c4d8877712e5054e9729393011a1d043208597012a00ecb4e89db1659054604a8c830b32025404693930e824b9401d969d0b56491c0a887010c8225648f9883b0c3214dc2b486672e9105462d585b30b32451c0468741034e0ddc01d864123e633bc30c816f02a200040a983e9000e004445f823d01de270c8d5416f812a00ecb4e808d0e8247cc2cc93c50b56190430c85370d0e13ac0b78a268b5702348ca4599811a465404a93c50662451c1738bbd007627cc64d969d17761c0c046939325ca491c47385ab206e1c0448f872e89ff08ec11f91311191112e2399748854f027c16e416f82c2142a0a9c16f13ad025604687410c8200ec00082a70b66413cb1392e52726165c30c861b19de47cc90d93c5034e0ddc27f86870cba05bc2cc83e913ae12ec0038011002622fc0778dc10bc20d6c225831d012a10fc0a990388bc303bc1b5937b29ad166698484ff854e16cc3a0962725ca4e4c0468959278a13fc380883b0b3217841ad94448bc34b949e29393011a1d043208597054e589c2d984ff12b21c0441d85990c3247cc90d9147007659ec1bb8a9f0ca22c2c04f86628b331d04320803b0002186490d92050a06528c664823b0cf212040ae89948a0700c424092fe89ff02343a086410076000415385b3209e13fc902803b228e05443a0962725ca4e4c04686410b2e186430d91f324364f140d3837707d212ec06f959d0a0606040a6883f0012535cb458b270646198a281d1f32436190401d88bf031a39fc567845304ce46ac2818a2717e513fe3a0808d23e625649e292e5034e0ddcb71922d25360fa445f89d6854f4e4c04687410c82186c2e085731bb24c1c97285970c3218348f9921b278a069c1bb803b09fe54fc25d87bf2e4a001c00982a713b60efc0008b6313c62db45b78599125a2da4053872b19920d6c225853715365a6227fc55925ca4e4c04687410c82165c27f8b6d16de19d47a090cd20663d7227fd2e5272602343a086410b2e25649e29147034e00ec04f868d02265a74ba4883b12ba0ddc00c8323018e0a448cf835b17be356433a84fe82a746ac0a945d38ba62eca046c5e125ca4e4c31b8685278a451c046835b0076015c2ccd1971659023630c803b0c1215dc04685988d0b4b949c98597228e3c24b4e86838c3a186401d97b10796015c4c24663980624c4589466193d62c4a32dc5b7131918e68768fc72182018c84e41e39fae155c0f182a2864b) (ReplayFast.packedGroup 6 0x1ac0368281288647dc8fe80e5044108a6088803b2a1105562da85b92f1e4982088c02d0b6a16e4bc780650b5e00ec000815d02aa052c45482db02221d3404593b304ca037c74b8b6b0452117a16dc15f24e616d42dc806503e625740ae8abd245e5cd2088c14b02aa00b401d800105b624cc74b8111116d24ce56989331d410b6e0aa814b115200ec000944305b6187c40b4939848623bc8f5903a85b700b4a2181f12baa24e400f42d585aa0b6a4b5ca1714be0bdc3784967ae663f424b1d1c92efd25760778d6092a3044c16247d396262fcc5fe8bdd0fa62fe24a6c113113d0de66e2837882a337140a845c59b8a1712496cdc51735248e6e291dc923f3714a1449199b8a532a3c4cdc50f1105d66e281748ec737143b147799b8a1de242bcdc510ad21566e2885490a737144294901a35605748d448ef957a0574a4548d7833a2324486480d934e2032468c0ed101922ae0a5812d1335219e0ab80d083df22a40f7416d9c4e05b468e47518ea235dc57184f51ac51d4657388ab1acd190608981150c811b4623290b28d4f1a9c45488668d4b249463a8dc68087010c009802d0296055445b467780ca2a020e3c02303ee071a336c3cd27e1183604789d28ba326dc38987110c19151e2af83ac8a2f023c4f0450f89020ed227ec2552425130e014927c89531a9444343eb91de32621f0c6e908e2145a1acc94b1d82429c7958fbd1726159c1f2921f00724262185c3e1083a200a16fc0ef2581068e51e81a285173a1cb60945483a7065cbb341a39dc6068c04781d32d3a02bc13541af811e00046cc82270515068e04781d32d3a02bc0ce80ef0616056c51e81a306b206bc9598239111e0b7c85b4359947a023c185815b094e03bc0e9969d015e0d649fc888f2d162f745da8bff069642f21acc0ed01ce0c2c45e8d99011e053c0ad8a3d034603bc0e9969d015e067497582e706b2151cbaf813486b33a6463a8ad9176a2fcc5ff8bf7179e2f0c4d68cde861728f408982c501da03bc18583bd0ae60852185c08f033a074cb4e817f020a044c162928d119e07cc253800101da410c081818701de02bc2548e9918ea3f5411c932106b201ec0af8ce106150d66089928d020a06740e9808f2d3a02bc07784a7030e040c00080ed20860b140f9817f119e12a474c8c750472041c1ac81a315b223444b183ea8953178411882392d16299c72844a781de1a1a1a7c7112bd10c2e6578c7b11ae0d3c5db41b98372181a0e9c19d03a614ba145d0430319074e28084fd03a60a2c1bf85010597023c5ac428b9a321d0c0b092f083a7074c083808f0002067445e80e701da053c01f8f27116e12a42a58ed483a7041c25384ab0d3a4b1a024c69506e6168c21881990a1e1ccc309830b1a424c6cada91dd004221d443d80490f96223440a828b0d762f846b886770cda017426185d103a61d4416586d091e3167c7a548eb995a37546e948e78c0e43ea387c27324d61cba20fc737083e1c3a46dc4d702751e9e3d3862691af28446568c7b1b06327a328c9cf15d210bc5794047808e1942353c0470d4d13fe02384fe84ef011c13b4281808e0a02464c0471191137602384dc8cbf011c32f48d5808e48522a3c0470a8d034602380d08873011c21c40ad808e02b2467c047123123360238baa90fb011c43e48cb808e26aa45fc04713d922f60238e74817b011c05e48b9808e2c3a29bc0470a6d22de0238b8c89d7011c27542a5808e0a92458c04724b122be0238e3c915b011c4c348a9808e235a440c047117d219e02388b890c3011c4584841808e22b240bc0471081200e02391d68ffb011c40b470d808e200a322c0470ff9185e023864481b3011c06c418d808e0632306d45908923e8228ac0572b2d0fae893912d1fc21a048954353808e2324120423f8012564a0fec96727950246048800103f904662ed808f0c2d038e7b4803b2f61030618180c11626023497e979f06450306060820d0b2608fc046925105fe35d41c5874f01c600645da40c1808e08fc106838b06a6164c046925105fe1c344fd8a6f02322f0c1b98d75248e47045fd85f70b3e2ff43a787c501c62ed4399911d052234dc99080c5018e030438f860d17e212ac31a851517ea5c3443d4353808e17dc1c583ea847f0e2c106823f05fe011cbca962d14dd08fe11f820d00ca35ca11fc0470bee08341c591ab138223244598353063a3fcc04687c48477011c11f823b1fe602cc3fe44518012005c22847d78fae369a403c009100d21260c88193107f023c51b481d841e077410a80652726187c0478d5f17d24c8c9b98227234e4dec767480d808e06744b54807802e2e02228c4511be51f5e6d48cd51a02106c64b47bfa60a019490d47b589e61ed23ddc35b1bdd18f601d85b900ae18f23c8c61d04791e1e47481e88f0b015c6ff4767ab2e015c3eb4755aad2307a3a3c63f1b491bce04683048ddf1194741467b9d4247dc9744159a8e250140ac456584ca46a44a645058c3a51c496b44cf899e4f4c74d424984923b0a1fcc08f13f50df6047912886f7023c9504135808e04d21a4c37b0692315c1a88c6486930d5c1a48cca86f72aec553834b15810516013856702890b8e1718bf286f30dd47484377808e00bc4f6428d8ace1584882425784860b120c4c0a5049d05f604789e4826f008c0fb9006810b)) (q (ReplayFast.packedGroup 6 0x138427d86f515dd0b760248aed00f22bd439b808f139e065c1c487e1111a2b6c41786930d7e4e1c2cf8111877e0fba03cc11115a22bd40bb8a8305f22aba024cadb00f2023416e8af1011e273c57a88e111ca2bcc0bb8107034e2a0c91b92611d7a2afc17391db155e2a8c0248ae9079a02ec8e793f1100622ec28184d507da1f1420542dd8f8201e20bbc17715ea4e4c18181a724c22bb43498af30e660ee404789cf033210c425982dd15322bdc55794b726de33141ad87130e2a2afc563941d0d920de455142dda7260b7457b43b9a7262bd418181a724c22bb4579808f139e21341c9839515e10e4e259977e86670dfc03c8aed06662bc41b1c4c9155d0cce04789cf032e0dfc1b197370fbe216c4bc833286c70bec1788a83221a2afa199d2af155d0b7657985f10486239a0bbd3a315e104461b18af480f32bd456883630e6e023c4e7819707121f9440a8111077e0f3403c8ae928aa2bca088c737011e273c0cb83890fca21341998af1020e20ec3478111096a2bac092817715e610fc940417790761a749f894430a061a342418aaf13b20b22088c08f139e065c39b83890fc222341998af1079e1afc579859f07de01e657a8737011e273c0cb83890fca20543ba884d06662bc41bf83bf07aa0f3457482dd27e65ae49ca841500f612d455183f315d6238c07880e922ea36641c98177022a01e4118822702210e4e08388c926450cceb4e833286c70bdc5574333abe20ccc8208ada8667023c4e78af305ce3a1c3f2881515d25154ab083bf15b64fa428193f085df023c4e7837f0e760b864bc976885bb103c05f8651085a5a7457842db9fa63d0450f903e853712142bc83b51bea015cad0429597b63a546ce84af1b4d0a0622d905f245909fe06e953c84a737ec19c4237807e08420eac333121507165968b6f06962d52026c0670c8100feb4e803e80870d9c616836c807f16d42dc806503e6013401f8043133e4e4c0e28fa31dfa3f4401b83b91f8225740ea872706ce3efa0eac95d0a1e121c7e694ad1add071601f85b9008625744cf81d5126a4e4c23085b500ca16bc0f9803b000207147fc90cb0a1e0f5c243910922020aec6b790bb0bda44ea0eac04d041e045408980650076090c1d981d5111d07162dc803f0086267c026820f022a044c4ae803b038a090c1298255076607547bc41c58ace00fc021899f0b72118402681f31ff207141eb82299e5e287c81841c58b7200fc021899f08c216d40f981c5245e11a20e2c03f0086267c23081f31ff216e448d8935009a083c1808065007618ac0e28229090e3cbc494840927ca511461683172c5241f2114c03f0086267c23081f3038a16e449a82b3009a083c180895d0c5608a47948f3b13de35ba114d3e50046173c49f908d20e2251485b4043809a083c2dc806503e600ec31590fb1f96010c79c80d500464c741eb848721fa24fc87b403f809a16d42dc806503e600ec000862b007e43ec7e5804304524f9479c42298b8e17342e7839321b641bc03b820f01aa143c0188b06808724e4a45403f8b7200fc13f8043002254fc05a858a8087019402189592535010e2dc85b5245e09fc03285af03e600ec00082810452469c021968b29d208da114c03b0b7209fc140937b00763bb42dc82290ea2142c3ea42818002112423e917501de0f6421f97b121cd09fe083806512b212aa11bca67132100fe032803b000200fc016806d046e2564a4a4237807e01b401d8001005a182c032823707b22564412801e846f00fc01d80010b5e16e41ef804325b500fe02685b50b7201942d7803b000208dc4ee8f6b04fe099c4cc8acb007e0044201953e807f16bc01d800100ca01342dc917507b200fc1078645080e2564b55427f8b6a16bc01d800100ee4b242f28f5b08a6102a11bc5b50076000411b85e5052908de2dc806503e646ac133899908c203bc08393f10a06049423e8589174508a611485b50b7248ba114cfc700ca00ec11482432e8e257c0169604845307cc16e4221a1d63f1c121825312be18dc85841d780723d744c7890e82ab3f0477e8e8d1f8504ce0ee889e81cb252c4d1404d8b72075c98e80e50b6a5e3c03281f3011a04cc13391ab009a2e4a099c08d0b72075c07285b52f1e01940aa948b1296223c4cf8133169d07862398a6682ab078404685b50b725e3c0eb804d02aa42820f0c08d0b72075c98e80e50b6a5e3c03281e1169e0194072826b048616e40eb931d0b6a5e3c0f98133133e5cd20f0c1f31725075e07285b50b725e3c03281f303ae48bc5c941d783ae03942dc80650076000404680ef169e01340f0881922e9075e07285b50b725e3c032803b0002090c4a5888f2356023407782ef169e0d8c89b81e1046d0756046913282ab16d42dc978f17d24a4c07280650b5e267caf888ad133209ac133881d0266481c0f84133a3ee23748fe411186c61c9c84a40e580760444a84811100764dec2da85b92f1e019c03582810b7203949ac8155138a01ac036806700d216d4032803b000239ec99185b901ca0444bc785af204e23a40d481d510fa1c44099829b06ce09948d485651236075a0aac06b0b6a019401d800100da39ec0338069002e044401685b92f1e07cc38a904f0c3a23a40bc82e10cba03d42309627245e5ec431c40e5822200b42da85b92f1e05540bd822904fe) (q (ReplayFast.packedGroup 6 0x27c01b833b219e16a428c433b8b220f9419d43fd8ad60ae435a94d915190f6e2b981190f390f1e01883c7101643b21e3cfc721d6159c03190e321ca19ac3748f3509ee42741e387991106486433190b105820f6c81a81c7011e08821edc0dd0062164c10682d104fe0f6c453932303d50f1e03190e31f8e43ac3748f3509ee427432590e50ffe20a426283e5219e00e4a0684910a32422422183c7206a037432984bd097e103c9fb80110d964362119c03909b5018e03182331f8e4c0487682a71e6a008c87390eb0dd2439423890c11afa1fd43f887ef0f362164434921707c21924858908911ba41b2031c56f00ca018c1fe850f08910ff615384a280c7018c153c4811525018e84e823321ce3f1c87290c108de4b4c03188c121d908ce872847d07fa43b415395711cf2023c21c909d0d6a35948768fc7213a0ae40009571218200ac73c856f21ca015c03187b70dee08cc4bf86471262164c5c1443980ca55c42b783cb1cf243047e3879d1e6a1a6481a42a787fa43b423e80df1f8e439487584692a0a430473c802b08723cd4afb87f50f36485c858959d190a257c16088d3054d10e67e390c1005639e487590ed1afa1fd43cd9217216256741f48f8108be257c21c82c1054e07cc937446987fa43b423e8fc7213a1214860931d1e6a0f9423494b4890b0ff48768fc7213a0ae4872847325a63a0a1fecfc72be64c2486080599bb6436487585cd29a212f4af687eb0fee0ff402c805d0a2e3e02234c039219d117e7e390c112be3bea22dc57d0afe171222bca132599115638683cb089301bc75f443984aa3fe21eec66b2182439473c85470d624aa21ddc59107e50ede23092c708d50c96a0693191af90a0e08294228247023c00081b10b15034609180650c565eac08a8113011e04641738b89011a0a0c18083b701de03b4b46868701a242f4492947d0b2e4aca068c0e701da03bc180808f00020454089959d029a034410888a91b323c9c22f83dd064a12721dbc5e91b8e0c2c1888fa7170e35bc1b392ad0f650c4601688be8617293c4e68a4b141a28d4526867519f10a0e091808d00ca5eac08a81190bd20c140e28f4b05a20a0c19897631b8e2494352825f25650a0e091808d060a01942f481192f5607147a582d1201a298c749808f000204540898683050612ac7ac8de31a96021c9d6859d2642227c18584d5255a253a141c08f000235849ac88c301c507160e28b6f16d2023c4f1819916aa2cb4173830516da1c0c256867516ca2d9c67c955701de506457041238232115c30341198622023c1e580570aee1e1400080af024638c403297bb12b604641db8ee71d263d2c94d82831f4e27a487b43b7811e02bc1d8c06507dd046604780af00ca0fbc0478001079615dc3c2805702465684abf8119006251d407486bd077619ea188c08f00ae0c4424c433b8ade0fca103c3c32b362b520efcfd1056642420e4c7130e321c7ca3e884082ff1ea41f9410187aa4d9a020c0410bee164c72481f302023cac7de90a12152008c2b581c90f321d7c3f995f7212e05fc1f28e35213105fe2b983f28203164c72485f703e6041c0208e3326123ef4850909f0dde425a020c0411cb600fc2c981010ae216ea080c2070bee0b22020c2070bee0b240208e5b0bee023c01f81f3030e1a1c230848b0c060d641d886d68083396c2db82070bee05fc0bc8105119e04040478041030e06ec22981df08923d9c36a808f00ae0d9c2f08264840f17dc72d817f02f204144678101011e07cc02081870b2606ec1518863053e151419d843907e61154121822500ae0edc7958fbd2132081c5424455811e07cc8288231076e3cac7de90a9213215ac01c890f0136539a19dc10502020a8c2a2829f030e05e40bf88cf007e07cc9dc833b07e60d6430d815d1d3110e608281010546151472d803f0bee164c2dd81050202061c0bc8863245a041c04781f3235a10e41ac898b011242847bb84f91f7a428484b8681213d114e0f9805706b11126929838f0e2a2a2a216c14d02ae063220ac4fb0ba1102e2a4854307e510260ed94a9285a506c96a871f044a22e2203c7fd07e50f8e46a88b0873f0a7c33282a2835b36b42188da8819f0ae42524089ad3a02bc203803b266606b4389871507de0fc41cf857708fe2d2c47b85490aa2181c0679375005e02241f18455160d101e0328403811e02ba1f9c5c1007e16ea04bc02f0136025c28a8eaa87bf15ccb0d935f0b750f661368a7887af23245f643d5807e0b14032861f007602345f491ef26464dcc2c98e49044e045c0ce937b058a164c7248117033a3b3a1e7c5f31d85091e02d856d048e14421dcc205099d0ac615d82b0864307ac457832110010de63e08da486c7056c12543338e7e00ec00086a10c7d0bbe805878885bb00ec3698a3682ef00ec02b8079807e18fa024c04915da05dc578807915a22bd41b18af680f3023403c4177ad3a01e60248aed15ea2bcc03c84b309622b6c5788aeb15ee1f0456897ab09c213ec19986c715dd01e657a817715063af4579807900922bb43498f611122224c42687e705de2b4404789cf07261f04578417782ee2b4457a804915da1a4c16e8af1078612cc5578ef115ed0b7603c817715a22bd439b808f139e065c1c487df10b60124576910d157e0b742588aeb15ee2abc4bc86752f56) (ReplayFast.packedGroup 6 0x1bc07880652d1a3f4c86688c52e650cfe8948026837b03c43434155878e0f6c1c8821501e226241ed833f011e0e441e382c902aa0e541f04155805a06f41ee815487c3322c0134155867e0f6c10a820f0b2607cc0de83c7048600c4016800703e247f4a6f83f30ab2055219fc3db041e00b40de800b001230b414f8fe903b60cfa1edc3c7000e0f6c3fd895526ce0f542e143dd81da400a1edc02d037a0f1c0188b93166a48dc4824101820202620dec031078e0f6c0de83db078e15bc1c8976487b71fec10a8b61078f03b407883c683af14cc159832282ab075cb99815483af3f0479790cb217e159c0eb43c78f5200c41e3850b0d0e5a2c513862522050f5e107895515ae35b2164c2c9019e497c7e943c7805a00c412180070f821a1cb45900307d20fc491389910b2254e416d43a5811e28b21c8c03f04290b5e16b827503190da611b8a70867f153c61941bd8ade25220d0c1bd0342037404692370226045407a868d119222d42a78d99067e24320d0d1b9072101ae04781a100d600b4a1291b901ba0bfcbaf890c834301ac0d0836926f50686035802d251606f41c8814b2372068406e8553031a3c9c1cecda5004d0e4690395a7122a26fc978433f9c4a535a05ed6e501790cee2d68adc86535bcc000872c86373c1c77c8f0300423d9218acf27003e0c543cf4221832e088218ac07503190c4e8e08ee91ad50b06047874684c33d2c6014249a2524da4bd8423b97f600ec4fd42339abe03c48ba80e907ad088639883a50de9072ea4083bc837f1b24144833f062506ce47696128317386c9834171a2ca3fc412a8f94823320c491c844d1919027e210872d01ba3e4a04ec17b2f5102162178dde80c71c7c070842880b32cb45aa8b3d07222d32013d0e500c643a404280270d62027a013c085013a55c487385e900c6298c02c8fc721d21584735930921da06cc0c58027010a027498480631f8e21dc08c8261026f023c31b4027810a027409b9089261243b4ab890e70bd2018c53180591f8e43a42b08e6b03663f1c7c08027010a027498490ed00c6298c87481711086563484e8877048624c42ed8317047506ce3cb879310b21d2c8e985350b4e1b94370845a826f021403180591f8e43a404f8561056606ca04ec06300b23f1c874856121ca027487686b1026e422416081b3a9aa22143cd818bab463cd209bcf3521ca018c874809d21da1ac402c90eb010a04dc24390e70902438c325867d10fe1d2c442879b1f8e046490c92130aba42c44a0827f206904de7e38063013a04640df90e521d243b435880850062298c2b095a7011e088479a8435026e243c8679035006625344ba4119a1ca43a487686b1287a427204ed309010b018c53180591f8e43047fc8243010a4ef44a0895f09a642c2042c08501a201647e390c100c6298c7fc82430681021602c90c11f8e018c5318e831afa1fd43cd802b21d2021404e909d02e20aac8769589211102767e3806321d2298c86080591afa1fb43a58ff90486021404e90351d06439479a8dc121da0b0448880dd27ee18ac18a409da18200ac2b085830c760f74315860321d9021686080591f8e3fe49de894112be42c4016809c80b33f1c8728085218239e4237846521ce438c02c80851cf24394860846521c611bcaf990e6813f4c2487640859e6a018c8748fc721ca081404290ed08e2119c87390e309964364ab88fc700c643a42b0818b0a063e044af813d10d9021623080311b7d018e872806321c60214232846303664302042c06321c63f1c8728085213a027c876864b078d027e7e3811921ce021484e809f03964304a158f348397046487384890ae2021484e8fc72ae246bc1da83e521d6257c8678f350ace08ca04fc2b9055643b4844857109121a2a042c11921ce027c0428571091235041f94085813e092486080851e6a3f1c16088770d3240d410682d104fe284c1948584813f0924042811921ce0fa404f8c67063649bc24482c0813f43047e38d7d0fea1e6c2b68f35206a027c01b81c71c8e02fc0e5431b98ce49bc34382c0849304640d9d50521cd021679a811921ce3f1c0d981f3041a3a0c81a90c12ae2021487541b38232439c03190e321ca06cc2b98487076a0f9486793f10f0106ce08c90e7036642c40b0806321c63704876864b1e6a3f1c87290c11d0655bcba9809f0486166c1b687c10f16023c0e5c3cb044106ce7e3811921ce3704876806321c6192c79a81b3113a43ac2b795710d9906ce7e3856b0046439444188850fe61e6cafb81cb218255c49de411986360f6c7e3833b2182018c8718d7d0fd6208c2b8839d0b3e439400790890caa5034a6e8edf219e124c25e84c10b220fcc08c957d20da5eb486c41198fde21a43f590c10ada13840d98e6b023243ac12486490c1e1b9c49143db863615c47e3833b2182427479a942b055656a4844431b9f8e018c87190e521da192c18d909d078f0ff479a431b80c60cec270848d21da43047e390e51e6a57dc3f888590636422416083e1190a0464875431b9f8e43b403190e321ca0cec8608f352bee1fc442c84b721621fbc434864b09c212342cf8e6b01ba567418d90eb12be1ba433e8e2b20521aac35785cb0b92248a18dc0dd011e0c6c07984548677138403190e31f8e43941e38065045a43b43258f3500460ff484e83db206a))))) (q (q (q (ReplayFast.packedGroup 6 0x2854343902302ba05840d18235050236e412987a12d16346a129d0a329ce02c211ac6871cca0b2496a8c4b19ae428a10cc14d02ba058403880ef033a3dcc12988cc824f03bcabf823501de01c40ad812902c2039c0768951033a05340c68d99011e000406885490bb2150c49593fb0a9e0cc41db821906ba55e41648126843303bc07380ed00e225440ce815b025205340c68d990a9e058404780010a9217642a1892b27f60edc61e823503463c9c068845d02ba0cc42f4836514ca0c1c2d2852311d6086418682e90c2a13949d5423581de01c40ad812902c20534047800101a215242ec854312564fec2a7815d20462854183957f076e313c291415b80e2254407380ed0bb6235a094c15b025203bc076808f25da0f2c5f14165829e04b4097833282b706741c7812900e21e84077909504722b340d990a8825301c44a8808f06c501c607380ef01da068c047832505ce0c04181807102521384a75815b046a0e7c0b2868725da0f2c125899918b214ea11ac15b01ce03b41928113025222f46cc819d1192178c193416581ce03b41928113025222f46cc814f060208d40ce81650422205c2a0930e82cb03bc192868702b6039c07681130252053ca75807106060c0411a819d02ca0fb429b817315b208e41a1c1b3217905963439763201d056e09480ed01ce0c94089807101de53ac04781a3117a0004793813384d6015c071802682530c94068812900e208d4073826b0e9a0842094c071064a044c076819d011e056c959812902ca04cc3114165833a01c404783250226056c0b2812f25660c0c07781a3068655fc1e586cf06650d0e038819d011e0c94089815b0cbe059409792b3060603bc0d18ad9066708e4195c687036602c48b3432780e20c94089830101ce03b40ce88d710c2153c096868d065505a65da8bc317ee0ffc5e74071811e000407380ed064a219c7938d99029a05740b08113046a03bc0d1819d042229e40b488a90b32152cbd191a705be01c466780d10d0e099c8d58299016206cc8ce4325846a0852186ccaf1bae0bdc69f4219843232aa174ca1114d20bdc51d41c3864e070c17482f719cd072607392d503924712022d359020e039c076808f00020114bd28f2711a104ce0478001026508d6186976b01ce03bc076819d011e00043438325060637bc92992632526073c0b0835d0e2a0a7c4678bed046a01dc32d84590dd90c9607781a3033a0ccc19292610d0e5a2c14a90fc864b0c34089820d06490cce0778687007e07cc0d1808f066608340138a61142e328c3788fd31e8240fc1a5867f217a1d6c0b0815d0f2603447c68e9b22110cce07786870346023c013896b194642a2192c0e701da023c0008f2710190c3601f82dd83460ac6047833e85470f8c151402b804a00ac77e41419d1614f40a0429b834a2ffa067c0cf221d0a1615891b484d31194192418988620622130c03f0a09078e3998cd8821f043c57f4015802600520ddc1bb03c5096638f8ed6849b157caa4423d849a1da20f2c1e51a3d030e0c880c282931a7c0a4422d8e2208f20c3d47123820a120bcc179030e22c2040c08114b217c452e41f597860bb45fe41ed94020bb44fa41cb87322ff20dcc43d0781067e01783ca82ff0d34040825882d30674bb588168173009cb4e80b902d21c0403d4169807e01ea05cc03b00f615cc01f80b9214202345f495051b764a1424080ef0f5a302c9f880491e561cdc11d8667018e1804b5e8121023e3684a568d008173023401d8447015f2fa4942407b91fa08543fd8b7c80cf2efc312402f805e5a7403d822d005e01944f380b9017e009c3d682dd1ab100be01780b9017e15dc30380af1c3e09a40bf8ef30bba3e22017c07b017202fc01385770ece145404d802f1306072c03386070b1601943d6819f13cd01ee03d8e1300f605a405c80bf080905a605c80bf053615dc1da91f500ca5eec0b4407b817215dc0dc807b076a47d4032969d02d357140fa89a480f706e417380b9017e000401385770bd20d0c02b808905ba1eb4585833300f600bc4c18597061a019cad08e310d06182446f8169276259e460580a5032e3b2437f87dd24d20fbc0f68237039a25d498f834f23c633f20f6c1ed04c10cce0dc834307de55fc05c81b92b8a0b740448343004e0ccc0face9327424a6c077847903e90cce05f87ad25d218047a5823716f10b7604480b9017e015c1a185770c3a190c22286090f0a18844c195c502460a520dcc0b9017e009c05791290f8206e211dc78d14b502e6047833305ba08ec013805713ca20cc2df847f01723d2a199c23b0c0d0b7611d860704d309a43d4890884d3009c02b912910661f0423f83df10be085211dc3c7047605dc360423b8c5608ec1e3803f0076009c2bb85e9141e2974199860906aa295c2ea82dd070e296c3ef885b04d10f1e01d83c700ae1b021e3c03b141e29744f2862b047607040cf803b1fa619d452d4269833612b433a85210df1035e01d80d6837b259421881bd198e31fc1768d48837b155425c415591965eb4134408799f63cba005c3db005a002c0aa83c707c206f40f98dd91fd2170c379808f000e03b4078808d1fee537c8018086837b0f1c0188243037a03c462f43e1805a0f6c01881bd078e0f74078968c87bb3f4c88490cd1f1a231434b43db84860f1c0aa81bd0062) (ReplayFast.packedGroup 6 0x36da076cdcb045d039e85a86d1215502565be8095155503369b3951d251d02c6022811520060d9c18e82a48153593c5f94093910e503c138408b874a0cb2038c08f022a044c1d9406f834634aa035c93d2f590166022818280af0e44162404d8966521c9688716808b067404780ed01de0134022836127ba016402b977500de3b1202cc045009a1a24047800101ce03b40358f27030201640ce804d008a0d849ee807101de068c0af8f67110236940458f09024e170a045c68710122b5c8c9406b80b20134022836101ce03b40d1808f0116052c049804d0116052c095804506c201ac721408b808a01341b08645296d016602680451e8e1a22022c04d011e011402b80b0808b067407680e700e201ac04580cd00b201340d1808f008a0b740588129015209740d7846d025e0e9ca22824905524b4c5974129809a067407680e700e201ac04580cd025206046cc88a7067222ba058c0cd009a022c7a3807101ce03b40ce826704d6053405881ce82533d1c1318071033a053445487868153097405440cd809a03bc076808f0252033402b977500dd0336026808b1e8e039c076808f025a00047938599019904a6045807101ce03bc07681290266229c2a08dbb051d04ce047804d00ae3d1c096c86704d504a60458045022601347a3805900e203bc0d1819d011e04a40c68867025e05541248d551a32353c6a98b6109c63d3a094c08b008a044c03880e701de03b404788a72f462d62045c1290346023c19f808b009a033409480ed025a01c407781a30bd25dd47a581c5013104b6026808b00ca0332094c08b009a023c02b80cc824f16541f440cd84ca0574133408b809a039c07681a3033a023c04581af02960534049c3a514f60cfa045c05900d603bc076819d0116053404983bd0b2a150c7a583530482044c03880ef034606744648105020e20d2049c06b009a090c07781a3033a024c9fd835302260f5a049c06b1cae01c407781a3011e0004049854b0a8a24ac24b8b0d1375024e0358e5701ce03bc0d1819d011e0004abc809308b2117408388c90745024e26c846b092e4234648408b80d6395c02c804d01de0334045857b0746150c2a792c701260752066c19d009a016413580a984be176c706405980d6013403880e701da0674047814f02c202a402b80cd024e176c0d78353022604144aa944500b1049e02680ef02c2039ca758262819b023c0ce807101da053c02680ef02c2039ca7580011152469c13180b1835e232408288ae8153013407380ef29d620aa035c08f0002039c076812d01521914793804d06be068c099812d01da067407380a9022604a4038806b060a01341af8127029203bc06682df011e00043228f27280e090c0d1825f01620e72094c0a9009a0d7c131826502be0342093c08f0002039c076812d01521914793804d06be3d1c2cc826281631a1c0478001024e0cec05887650c9e3c0478781f918ee1bac2638467099902c63439745101202c2093c6872d1a358405840cda88614dc50e406b81da02a4026835f01de0bfc03581728163406c7aa91a1153a416a035c06b034102a602680ed033a02a4026835f01ce098c0b9874d039102a611581ce809b01c44a8804d01522fa445a40a9824e01c44a880e701da0674054818d1b32218448080e700e2254402680b101da0674054818d1b320d9410c815b02ba0584430812701de068c09e81290d0e06cc0669079229241248a28f911fd623fc277814482b7511c8e241298162039c076807112a20674054818d1b3201341b2821925de48fc17540b180e225440ce80e701da02a40c68d9910c2013409394b70472425448087a0815301340a694b7025e05340a7804d00e203bc0d1823901521e84058912e815304bc0a6814b029e0134093807112a2039c07780ed03462b6446b854f27f648d46258170809b02a407380ed00e2254402688bd1b3203bca75812702c2223c0a781a3033a1a1c0d990fd217a0a644cc88052596233419140a981ce03b40388951009a22f46cc80ef29d6049c0b0888f029e067417f8687036622bc7e991091e820c8c81f8567006e243a026c12700e2254407380ef01da068c0ce804d05fe1a1c0948d990c8a219c409812f115606941959445016202a45de4129825224040d991031fa644242b380b1025e22bc16d412990c20d740358dfa809b049c038895101ce03bc07681a3033a023c000815b031a3664793804d0252240447788d70a6e09e4a0285990a92150c26e85bd1e96193a094c4a700e2039c0768951033a068c077815b031a366409383050366440c7e9910921fa02c42b3829928960b6c6b584aa809b03bc343862b01ce03b40388951034603bc0ad812702520134480956711ad013607380ed00e225440ce81a301de056c0c68d99024e04f4047804d02ba0d940d991031fa644247c680b10ace1b749a983cf280a41da026c0011e4e366423a8fe7034a01343538297182e302413b9749095e303a0adc14d11560592094c071144e049c4a880e701de03b40d1819d011e00040c68f27004e300452389010a6e0fa2093c15b02520584068812702b604a403880e701da25440ce814d031a366404780011e4e068c11a975b2cfe23347a58795004d08d60ad812900e2039c0768951033a05340c68d99046a38c4466423581de056c094807101ce)) (q (ReplayFast.packedGroup 6 0xa960478a2a853700042ab4297811e281214ac08f14a10a3e04789fe8503023c507427b811e271a13cc08f14e909de0478a2284c7023c53b4261811e28a2109c08f14b906f60de8b990a562e5a08cc3710425039e1e6811880bf039c86840238046047402f82ee80471734bdc83fb0242104c17740038046031c00184a084bf156c01084de84bb46a414d4253811e51aa126d3530b563ffca1b4245ad3a141a120c5792b5108e6032863e846f019403c414580ca181a071c6c90ff100fe01f92f880cb038c03283b081c700bc01380652d3a02bc0714065805e019411b814480cb00bc0328214828b00bc16285ff0bfa05143598098845b1c6c11642378f520b1211ac04506d908be03489548457023c6d242198cd2099c1158ea88427047c0ba41ff8d2a2152014c02923790756339929c831b0634216831905c9073e2a585932ac507265528754838b00941d641bd897a5bec29584e7151d06be0ff872083430c7446d4097811e025a069c08f01a5067e801836c833b002c4b4418f9e96076204ec52d013a14ba0c5d7650ad20d620c1c0a5262106061128e64803f007c464827c82ef00bc135808a82d33f6c156901a8003023c0004083896626ca035cfad00d501ce34a80cc80d33704041818b0d0e15c40418993011e000401782e70cd6044c08a804501e205dc0d889a70c2e45d448a83c500e601a403a957b235613a4133816900922f3c19e8bb480b3023c02c4177af56020c0b9c08f073903365128ecd1d91020e007808d007e0c14082808f000215c465080cd0d0e4c1c7019581209a1a1c0469309008a03a407883e906da4d8c18940038006020a0b2c1bd140d05860cb819313a904ce309813282bf184c92e935a82b715c4bb2414b8c2a04ce399863481a3023c75b40478352011a05fc6fd0e0a18d2042c4b1010902a60228502805f00bc068808f033d026e2b983e5077500ee0a5809b017e487401d835f2d161a1c85e403b99fe365c64880a90076365420d830119a502fe0548133017e060cb4586871b663d020a5c03b060602a605483951b22052c6c9808f14a610c4013414b82b602a604d8d4f0076058461e81650152364c31e93a7031d02a66928165243a02a43f2884d02be36440478a5302964a020b2c09b0076058461e808f14a6353c69287a9048607cc4cb81651b2605ccab090a51afe4c84a1d86290176089c0ee879f234e44fc069845282e734940478a53032e00ec04d8d4f0f5205946c997370fca20543f087cb02c230f48538f2b03e6167c2ad821300f607340ed909719a63d74a5080391b1a1604a2a83cd1afd05866a7809b0f5205848538d2502c2023c52981970076026c6a787a902ca364cb9b87e310ba1f9c30a873b06de05cc31a8f49034644346ca804919a6365c34a8149083d05ce0478a530076026c6a787a902c205946c986151a4a065cb9b87dd24d205c6a05888682cb090c0f9862b007e02e485290a7212e14e412641619a9e00ec692809b243a02a43f287dd0fc621343ba926910ba05dc692815f1b221cf40478a53014a364c7a480450c2a5dfc0c48273107a533c31a804900fe156c26f415f80760576886818e8153023c52981970f5e4d2c0ae8d90813732440228bf30152364c013808f02be091430e86d31a4a0d1c6c8809b05c611041b6850b1f29057e054815dad3a364a054c62b0152181c343968b2211056e9c9803a82ab0114024414f885e49020a6c1cd11e104ce0478a528077009c0a681332d3a00ec3c88244829b009c0a796270267009c0a6814f0e8604ca0a7c08f1e91053639f803b1b221d046928a53032e2dcc6ca8d070fca21346a7814d048a365c3899421052a3634b8b8c90829b1ca4294814b808a019a099cd971b263494099808f14a638b4ab08d7f0e26365439b819707121f8c42e87e1111a1f9c1b78745034601241a880272f56353c27094211b1a1a4c35d8149070a18c20a4c62d0dbe215a068d69d011e01142f4808d05ce05246e3830b046e0c04068969d022a023c0228113062202345c3836d255a002c351868d2dc603742a586451152390413d881682935a740a4808d00ca17a47a581c48293011404680d12d3a01942f4808f000205242ff850b091211f46a58305038a4d6416892051186038c5314149ad3a0454047804502260c44046804506da371c2f482e7011e2e1c18541459ad647049ac8ac323ed04ce5b982fb1b2904be40f883a825b0114ad34129807e035e6b58260819b0194045803b04d63aac022937a8163045416b408b80ca022c06b8be28117019406b803f007600040588701004e022cb4e81630c3a230a045c0b1007e1c0401d8045013616cc03280d70252033404540b18076011404d806501ae167c05889d905365a74285408b92b200ec045969d12f9022eba4808a8253019406b802719de25643838163007e51c4990943b084a49bc38e40d7808a035c44740b182524c1c32b86591c06003c09680b1007e3764121808d025d02c6099808d04ce00fc0588cec82674c1c32b8659007e3764701800f018204be676836d060a57a40ce911d05ae4a3a096c0270d0e00ec447826b09120354bdd8bf913f614847d3412982520342017c02f066904ae0169492825315d423d802f066a019419a8e93094643e4b4e929b1349049e0f98ff8810b023c3858513010a) (q (ReplayFast.packedGroup 6 0x3f6b4e816081d701b403291ab01fa090c2fd8f9d25625eb420e81390c89028e05180ca81231e44193812905460da2036c05900ca18ac0758461020a3cac02b8243214e0474048806d21363acc05c9096823b002c02b409180ae02444de4105846e023462740fd846e095a075c045047e0072071c0250a99036e01d8687144d03261b683371e59031e14b95650529025e0228096810b0214b1d40bd8486051205ac6ab029102160428f168167053cab08a890515024e01a80372921012e02580592d3a1f046ab81a3005e0b9c059809309c25eaa059c049007e1cbc3f087c719063564302811f024233d46a98d5b057e0a1c73280db042e0db4a3290031871024e01f80491aae18146e3873b1a8d012eaf881a30f825eac02482cb1ab63564641884909f622846a9404789622dd201fcd19002b00fc6938d2f002a00ec58284b120d500560308047007e349c697869300c25a74696806f107e012c00a8cc119ae061c07f8c370cde1854254401580c2012c08296270e2a00540d4830b001202d41ce404b9a6234a4363806103462f040378b572d3a34b469785a30bae0124424803f1a4e25dc41f8d230656029c98d861302be1a6c02583f507ee21ec43987db102a216cb4384190ce206e2037c0610a3e024c0378048812734640498d2f007e349c01d84b11a6213d4582813d0e560184343910d1eaa33045a980bd018d024e4248d2f1a62018463c8047114234a2023c4fb2f5500fe68c803f00c220fc82094431a460efc697969d221a34b41958b5701d6515201fc0610a3e01bc01f8d2d2d3a018201fc0610c5600fc049832a807f012401f8c370c2a20fc0528d31254e2f7431585d7198201846978695008e34a420a803b160a13d448f8ceb1a32028620a90410165011e66086950c56175c698803f186e185409781f306e60184363815110ae1dcc06481811a3100fe68c8cc100c2028469786951a621ca4097803f008e34b441f90411a460cac053861301c634a420a803b160a067402484f5254e247c11140e38c261a540f9837300c21b1c42b80c903460122064c83f014e0dcc4bb897b109204840a780c90ef2008403e80fd01f10286b138060807f1cfc01f404780c2068c023803b0ee2216c9328cc100c220fc024821f1a52175c69884f5023a02ec050816b1a5e5e34071822397ba02cc675411d80c206a46988849100604e49708cea81432124696877510f61dbc407877306e625dc4bd883f014202ec3b18d2306560474309913d1a5e18d42f585ef02a21b0c3a9421f808e1dbc41c8061035212f40248d310a125a1c298843b043d011e3b892650ede20e40978061107e1054694819d009204840d480471a622f04bc6968717ba10ec94d871f08a20bbc0179002833b068c0304181a082348a097c3052be20182049d0411a31018641f8d2b025e346202ac06100aa02940494147a512221c2c1811b806e04ca049c11f0236024a07cc0f92a2504ce2e7805b0042014ca8987590eba476429f823d0526088a097c0271146019c19640bd896211845828d310092521c4488889111625e4343882d0f92216c46c8f5508ee146ca5040b3827206a40d18803017a02cc05b819d0301031e6988d2f08c22c140d1804909ea5a742eb883f025e0cac06390411a4e042c448878312f2051a097d69d025e348c8208d27096242848c78069232104be2eb8d2d107e04cc43a887b111a205408594551a4e0efc097433b80160db2117c22f0f4a112c191417b960259a43848956809b1cd402640bd82f602f2071c34501c50c56358855c862701148d640478346011a038c04500e100fe032803e858307dc1e441ad835a084a0fec33b03f90a7e12282c0849f068c1b641ff86e607fa103c43112c6093a0b4c31307860e3c1034089848a022433b829e819f42840678168853f0a7c01782a1842a1fec0ec429f80ca384a126c43129b65dfa122c123048906ee3148722802f004400b81ba848b0194158412380ca100a080d4050499035e755819c80270a7c15080132a5d02be1ba80a50ef101e6063804f104210da033c7910e7e187400a8067008a142c06b824480cf187400a87910e7e011402480670e8201e405790b680cf0114033839b01af0c2c2008122815f01144bc407980ca187400a807901ae18fc057810081af1e443a080650c3a00540228113022a0db403c800b062a0e7406e80bb14e2035c31f40af8e0202ba1cec0d906290e460d3830324c10e3e0cb860c84533fe41144387aa8a22921c2c967219505864ec850a81cf0234b1740018002039a047c08f02c10de600091be803f000400f4165811e05921bbc0011b0d0dc604785d286c7000441b4249811e09221afc08f12d502f604780bc83db023c0f6435d811e58ca04fc001013d020604780808477023c11d431580020c52103c08f040d0d66047837886ab0004461434f80023e6a1a6c08f0bcd0cfe0478660867b023c1bb433b80022452084c00102110ce60008432866b023c2274333811e3e7a196c08f16290cae0478dc2864f00047934325811e406218cc0011e4906c600081b08627023cacd431180024812186c08f18310c2e000917485df000482842eb8002410a174c08f13f90b960478a0285c7023c50042df811e27d216ec08f145d0b6e0478a1a85af023c51842ad811e27da154c08f1465) (ReplayFast.packedGroup 6 0x21e0048d1480db00246f6405d80b200ce343805d0906122c230803300d200bc03683f10002009c3029279011a049c098406d80d2122c230803300da00bc7658f4b045101b67a583d280bb01a4017848b1d961184019831b000201741d787eb0fea1d243cd806d1efa3f0c79884fd21a501b624580d500d200bc765848308c2021c0368c7d21e202447e7408789160354241846100d23bf479b8087012309a47a593d50f1d01b6543850d1f9101768648fc11e5e2a1c85f4033808a00bc95b802f29160244389871f09d637044c783a108de00ec01780692bf2522c048871f0e2613ac4478dc1022646ac08a88c9131e57943fa87610fd6208c1d0846f06360174121848306160264019915d00a601b47a540918226045404840998486135c00082551eea3e0cabe95291efd01b66e082d90bbe01b407080d90341024601782432356223c46489c111660db2046c0090d0a3f3a040c88f04d6011454c835717fd018600480890002072c0048091011200040409299068e0bdc04c8061212a0d7404640618122022402c888f0102093c0304099801202244638000810300240448091000201841ca839900b21d0c91880990cea01240408f8c813300240308743246202240488001072a016404c86fb0382084ca31804881334e8c03040918012022400081cb01222f740308bff069619d404c90bd0a020db204cc09117fe022489981a481232ffc0048089000201841ca81cb25162fec33a80c1220e168c048406180120184199802680c301840138009035a0024044800100b2299c33a81ca81230c0c37d4061a2860024164835d011200040e5809105ee022403080ef246e0dac8a081f48123022400090a9291a5e6a046c00913ce062c2db82c481173e347bc82bb1ebd00a626187ef10d21fd43b687eb23b2158c44c80292a1e53cc31380c52801019e004845680270b440094065801215a202bc00905610096004817280470ca406f809e80070a14ad882af2125000679f90fb0002000c10a90a71e3e26a48824003804a3e2c0008fd1051a3c7c882802324261e643b58003004d008e87d80232212009444791ab000244147c58725035e019c81e4023a61200940008f1f21960e14121888f2356015c8848023207a019418e806d011a022c6e09100811b0c74058408b89c2017484891ab04863f440808f6b29a2437c77790f280db177c32240659fa2000486590fb1e3e00941c280572212017484891ab04864ac486f8dc1220211bc777803b090643ca011c0011e3e008c882405da28255ea02bcfd1219657b43f6874b004a000478f83852356223c65d90fb220a077c18a8056804b000478f8025070a090c0368340804b0004007c05900f500060048025214e003c00090cb1fa2080465d82b902b64422012c00f00d24424012824300da3e2c02e81df008a0dc202ec00900da223c8d5824322820d944e8957905fa1d3a012c0090002432c7e895ed0fea1e6c03487c32212003c7638827038e07cc0ef903d14261e72007c0012196009402e846107521fd43cd8fd100ca003c853406580b20192036c045005a090c09b94932351019600090cb004a017423083a90fea1e6c0138f8b0e4a019485380691fa2442412381ab1b7a41d481e90bb00cf09fc0ef828080cb0004865802500ba11841d487f50f363f44007c201151a161c884800f21210176013800121f60fa40048001219600ec232847321e644240348e33079a127c975822a800315cc262930f22025eac1f28573054e002487d80270a42435401890f308c6124402e822b0002366a02ec0091b9220c478b405784fe40f2011c037239a3d74865400984725a740118057012202340b786190f7e019c013857300ba022c034806d00ca058c8d596df2cf6002418884810b29023602e809101161d0411a4057804608b4013857300ae026c203873f0491008e11c805d012201a40458331013202e40468045004502e602e806d00ca522c5f1402380ba2f8c032823700ba015c036804910920244173803f07021f7c3d8836f0f860c6c31591ab131e299c10b83ab16c218146ac837b0fd6518c0bf86af1efe1fdc0e081411a3a05b40b580228133024411b806900ca01b44ec803b144e1384046969d0fa6522c0f0898e80bb090c04882e700ae01b4032862b011a00fc135809906623cfc7998ef71dfa173402e86dd0ace079c2fa81fb17ce219443588490fee1fcc1c083fb2f721f9420780a70fd21dd406583af08223cbc11c8f3107ca1b6a04cc15501220b9c036806504d60cc4046803f10920e043ee9269027a099c10b90030132031c0338604813302441738331007e21241c087dd24d204f411b809901722d840368c392d3a02941378bef03ee1dfa05cc09105ce0cc401f884907021f74934813d00ae01b4033969d081a1ed4279829f0faa01a407e850b08f239c204ccc49058e356c0338d8a8123023411b82570172015c11b8c4f00ca18ac795909b212e429c2e680e280af08e4048805707aa04a402b8067012208e42628098812308e402b80670c3a024498e809b06a90246036806500ae019c0758be304d608dc6ec840b008a02340058115020a036c0cf80e901210416046805700ce1344be58645036210749f882ca80af17ec082806d00ca099c02b4105808a023403285fb00da099c11c836d02ed)))) (q (q (ReplayFast.packedGroup 6 0xb22035c09701560e942624023804e016401880a9098a0f9405580690ae6048c1338595090e01ac01197ab02bd02ae055803302b502ae01983f9008a02fc2628027024600041f281ab006606942178bf100662a640cb81a5013a410405595c517ea2ffc25880b5007613ec5fb40bf898a1f0400a40bd8b1e05e40e740b7982a066417140ad82ee000204cc4b52aee0c2202dc2f9003500e6521977e806b544c01a80390935006e02d80bd1936026464e80b7003604ac02480ad19060a0402d835126c21f943ef87e3102a216c42e803b1926250c4a384f50ff2075446c9041249e323c38286c30d8a02fc2f7807d014e1d4a05bc01b0132327405687370256320c1b7837f0502016c64989790092410420a934d191e32543ee86130d8e13b4110907b0d52214a00dcc9d0256012402d97ab00364d843f2878306a2016c27084fb2862325200dc6930256016c00d80c7007604a42588203175e049c17a910d0359006e14080b71d0e1f84446810b00761a4c258801a82170a0405b8e870fc2223441780ad091e1cdc641805b195e12c40858d9f0b3e2ce488681110db102de02d8145028202da0a2c2f506fe016c0ae8b3282830bc417a805b0d0e04ac1bf968509622cbc173910d25d608fc1a4916106760baa095c1a300b7016c14040a38e721854052818903a6081c3ba86b710f6059a02dc0a318f2325c04c805b2f6e327202dc05b0282028c63c8c9701321ce45508ab9000a0b8202dc0ef00b5028e64e812b192e066404c8739015a00cc12280010bde052c30a8045028a13cc9df80a328be060c42293bb24d21f4447c88f5028d051604c814b0c2a04ac64b8739015a29f40a287bd10f6221c0a6863482970504610412b8256326a09ac6150f7a21ec443940b0c6904ae0958099015a01146f7830306b604d430a81450f7a21ec443940b0295051604c8c97109a1ddc94041358282325c04c8aa1183a13cc09a414182821ddc0778f130283026464b928110a21f9c0a2814118f24e0474382f5162d016e02d8c90828b05140958099015a325c4378c79112e0b9c204414598b6325c04c80ad028231e44b0889682833274022804902564edc64b809918d604d6940884724ca0664970412b830204aa02dc033026a016c0228a98826b011402d814518f2325c0a0809904f604d455080ad03365ed442887e71d0e0b9c64d82f505e229f42048aa6828b04d402d84610132325c022827b154206649db8aa919362ae455886c928820cc4a5b82e705fe58f209ac13502831184789413d8c2a2114425885124d21dcc42e87e7110e20f47cb863304be0e2209acc9701321ce40568c9b096a599c425885d026a0604a674135813202b464d8c97096a599c425885d03c62114934805b048a011413d8a7d2512085c09a826505ce0cc43818ab880b7016c64d41358c2a05c4581405b88c204f42858c9709e2325c25a90f680ab221c01b805b00420152095c245000100962078024815b02b414040c39112226c5a0862f056d02b60b180ad017b1f0463c40b786fe0bd40e1910d167102d69b087e706a21cec1b784ed275e02d411040ad9936068c39d837f085e32746418c8f009225e4820936119261f843f287df111a1e0c42d80ad007602dcbd584e109f6030c24a8c94816f320c64d8c9d034601242178c8f2082324c9b087e1111a1a4c3ee808906de0004317862d125902b634988d92d0a12c431786b881471854279955c81370694019c243008a00cc0a28243111e04ac8d4403384860d7405e8001031606140d380a30136263c0198a67291611cc8d5800102b2090c35a948d0606053c88e81130c8a270409a80b7046600ea051c03314ce522c000948f0d62062a04dc03314ce46aca45800102b2090c0c281a70136523c03d86b106060bfc1c68b7d1e960cbc19080450062094204dc185034e00cc53391ab291600040ac82430ae6026c35a948d06060e340a0814f025e13fc18f87fc8137061491b809b0ae6069c01991ab02b2326c05681af06062df40e080a2815b2fa405682c8830b0564121823482b302244474033848600cc447824b0aea5eba019c0330486022411a80452356090c0d3839524a60dac3438dc10e220c7424181850741028e7d18f5f004e46ac000824302b23f0c3bd85fb1f89024e04980a282671f743e887e50eea20f4afa813326e1046e08d8272805300bc03891ab00ba00a41b68337068500a6017807123560174064836d066e419485e8029090e0972014cfbf0dba3de400090ab1d5e0acc014416f900e089c0f4415b82de009a004c00902b5023e004808e835f00244c94165801205920d6c00916f502160048084835700240e541a580122fea0d0c00906bd06760048980831700241cc418780120d620c0c00907d505fe004834c82ef002437d41738012386a0b7c009066505b6004875682d700241be416380120b0a0b0c0090649057e004822a82a300243a7414f80121f120a0c0090b1904e6004830c826f0024129413180124b32097c0090b7904a60048ab6824f0024631412180120b7208ec0091a2504160048c4c8203002468540fd80123372075c00918a5038e004827881c3002413b40db8012098a06ac0091979031e0048cb8818b00246f240b9801230ba058c00919c5027e0048c448133002464c40918012379a046c00919c9) (q (ReplayFast.packedGroup 6 0x22491b803f190e425c7fc89550ff64d9c00889bd008501460228301246e0db410a80098012009a025c571026101266c49106808f012c02b403980b20e9201bc027013a1b6a01ac3812ab2023a010d3b700b5001602280350f5200840008b7d007e00cc02d8039000a05f45bf8197035a011c0248903120e0d4401b4047832e06b402380b50091011ebd58b7702c213ec82080470075001601c802116fa016c5bc817d096605a40d6803f0e7610c4051813d250213840de81e5295a23ccbb4800516fd00e601a87a9035a00cc81280232e6900de052873b10f25da435b855b0b42519438782cd006e04ca01ac045004200d40198a9901920cdc1b6803900de016c04d803326c21f749348615011200042f78051110e0fe2028ca1f1f7d00e60198bfe806b048c05640218f82091402680ad009a026c02687c1004200cc5fc4021809a00d4183839100b601440198039008a2a64279802105c612cc14740218c2a02949d5818328be4a042f58021108a49a41398271006e4a8cb18805280730c1c02d804d00aa02940cc84312efe081c01c824d24da21142e792a3004249a43d582730ebe3a8a02ac303246e42840f6801a80a30e440198307181e306c17284b3014a06642188b03040e00e4936855b0b9e1e9c951403580b618541c8804d0f820dd4035873900a201540198c0f126e306c49d82e50d2612cc052819908620e4c1038039049a211410d802110a600d418780fb0ec5015668b8bd90552020c687405180b61f04026806b0e7218541c8837500a200cc48e8bd312420ab45eb84b3072602940cc8431040e1a4c422926d10a61b8c031405180b600cc91b8391060601b454c80ef00a20a6436487390c2a01540cc80b705be0ba403981ff0ce6246442680c30a4901569e480f70e721854293884510a249a448c8073014a081c01c8183015e06dc10e892700a901ce19a82e280db48dc39c8615072206542798345023e050c6b4877d086204e419a891880d748dc03580331036006a035c033182d01363e0805b00d601343dd92370fad013691b801b07221eec0228049032a01cc03a80a5009a01b40438091011a047c14482ed0f9901360ca804d023a0314058811f037e03fc08c87d8809b13cc0ca867500ee040406a82ed009901de33a841b07ce12cc07e407581c6038406d841b024101ce02287bb034e012491b936f0e52006c1c883030c2a01cc1098075026e48dc10984f326de1ca400d83910f7619d419a891f04c101d60ca881105ae0a9416d82ed2b5d01ce0ca8375014a10c409a884d0eea4a040c4813f022e03dc0ba406b808a01243e0806b16f2016c5be817d00e606b430a8243014a10c45bf84f3277e20449d5945f030621142f5807f006e014c93487592cc609c2039c195035a18540be80a50862221c3dc87bd24d21f2c426877510e25dfc9df81890196059c35b86ad122e244c5a4807d00fe0b3c04980f880d70bfc02294b706b605fa031c0a50c2a4a04aae8183108a156c2d092690fa2046c944405b80b62c9403193a3186e011402481931892027c39d804506fe018c0e4801b188e0bdc1c187df10b61f843e5805b164a19d47d7806b188230e48868c2b083601cc618859f014230fc9cf94a080c7018c621406b80662ea2031cc49052e0114024809f00c6016c59297b700dd018e00d80631d7630c402d8b2524ce1eec5d4406389e60664075867500b62c941c88105009a0bb491b80b880b707cc03b8057164a0a5c0228049032201dc6218c4700d630f404f85a30862016cb088c3f020e021461d946900c501ae04f85a3052e10c425a805b02f5018e04f8b25188e168c03581a700ee310c39c829708620114024819118560bcc34a9611013230fc61e92cb020e07ac07480f1010a30ec1e694210cda06c41b1806300ea200a042c297013e029cada889509ce0efc0928c4080ef1f04035cc39007e01dc624808500924d843f1885d0fce048c000809f0e760a5c0cb836f164a025c61d9041004e30fc3178c4705f61a4c0354097885e34846234085834601de04f803f052e312462197b702a901ae0a480cc802b26d47a54009802a00240b9801b059205ac520868c802b00542a2857100d6057c01183e9002a15142db857100d6006c5f48045079a0f4403b835b246e55e4bca80cf12aa025203bc01b048600fc64380770c5225b203bc023251e1a42035c01b25d60a0c164401580460fa42c89293008a00543e092eb035229041b384bb282a233c0b64015804605b40f98089003601140af813700d6096c107802d01a24c8407a902708c21b5c17b801480d704dc01183e902da057c1e883cd0036002c03582f7041e01dc91b801480ef06ec0b28ea108a20dda035d0a11d8208ea011c4c500d6008c05583e50ae601dc1ad8be9246e009c0549309288a0d3c0c34077898a025c01183e5008a2fa4018802701524fc405e8077214202fc042812d28e2109c12c820e817f01dc2628023012e02f40549293008a16c42b9848706f210fc8514077898a008c04b80bd004e00c45f480450156048c1f285730342059418c810d08460a7403b80d304cd02f602283392f56121c11f4097804602ac12184c502460f942b98131004e000404b803f0036321c7958fbd213240b40328567058206b204bc57302a204bc035802301560d6c00d8deb017a) (ReplayFast.packedGroup 6 0xb45d6800c8003006c198800f00461ea403487c305ce00fc0088003000a00041178041005a004c01a800d072e00acaf0842b0fc21f740da81d10fd602943e39269002e193429f85c90b9e09c2001c01102260c14005800f00d2008c03380510212529c38f806300be037c03280030079004601f833105ce003c2cf81cd0022001401a8f63006100463d4805900d9003e0228011042a004400e800f034e2fa491b81170206002c7a58377009a01ba00ec011001e069c949923703de37ac1504011801e0c0c005805d0036003c17f81a7022600449038611003a3d2c5c78012803b1ea48ea832f067a099a008c00f0226069c17f800b01d200447a5804d0042019c02b805300aa007c09d8715021e054c04a803c8023003c17f91c107dd003e007801b18a20b9c10a400f80320114008821118ce0fbc1ec800f0f5201aa00ac05d0025004602c8015007e1ea412183a5066200040248011006a009c31787e1035a1e8c7a581cd006e009403c401580b2589c38987a9074a01ac021800519da005474e801c80a7014c02d405180a2016a026c26d009900161368004802b09b400a406f82de016a036c19f00b5007e00f805a8007000c2fc406ba006016a033c80700b501960018b5e80c728fc02d405f9dd2016a02bcd9900b501566f9805a809708c402d404980063f3a020c0031f8100f60018fca806f000c10440318006082a017c0031f7d00b60018efc8033000c7de401780060af2009c0031fa500460018f5e801b000c7d14007a3be016a001c089000600440038023002e006a003c0110036000c006800712aa012c16440118022000c3fd93090066006c00180128023000c00d80070591000e00380330022006c02e80190006030411a4019805e00c2008c031001a001c00d805d00b2002c0018019005a099c10280110046053c2fb803707160d6c464835304ea0364073841707d100de2c98059001a011408a900306ce254c4664031800200340bb803100b209aa018c00d000e00c41ad8eff167d00c600681ad05ce0cc401f95590fca1dd402c8267042e00cc0be819728ca02cc02d8b710c5202ec08a800b01b23ba41824013ae66004a017c05d000e1e3c46282b3003500b600381d6803b0fbc707803700ad00360f9801b001a08540118017802600ccb994013800e42141559096801b003402e801b03e600cc00397331251003600d800d00460174008c0070091003602c805d005e006c008800700190046003800105220ee40134007800e008c03d80070046003c0038241003600440038017006204b40098060802f022400d8033000e008c1358081006204b43e7848708e9004e06e802f04ce30b47f494450a9e0b4c08a805106a5004600880070046003a008c0072612001c0118215005e0044135801b006201840964011800e008c10a821105a25b8c01880dd00a600f2003c01d00ba001c009801d00ce007401787c30036004400b807100a9005e02c819c800f004c00e802f0036001c008820d002e01c4040802d245a03b4031402d8602007200bc02f04ca089418094448027006c00880130f9e0aec46240138022006c00e802d008a004c038833f0115004e008801b003a00bc016804501ba1f0c0198007033a09948d6822508c2004c00b402d803a00bc00d8033000e00440f98dcd042248b40ee80d700e2020402f401d8036001c0088089003a0b1413282252af6450a00ec0110036001c10781db2376450a003c01b003a00bc0008567002201040038461025a00b402ac08100663cb450f902e8083010400d801d00220154034897100c700cc47d82bb219a0c8c7fc40558036010400e802f0002159c019801101ba01744978017802e0aec0fc8ff900c5005e7968f011ff2005a020c01b003a00bc00881f30082118406e8313000202047bc86972155001e23080dd025a001c1c34041806607cc00d801d005e004402e87c3008208347fc80550576018e7a68a1f20a501560198ff9005e01743e180171e59010600e805d006607cc00d80110422234c7f6805e803b004400e801b2286197414193c8803b004400d8041228655ec1628089003a30b2020c011042a0224107859303e6006c020865d0ae2213c14d82d52a9655ec0fe802d29da00cc23080e5056a421a020c0112286006a014c3a5003b3aac00e4017943e412a008c0450082005c0089445062e1a34b7191bb0066022406e8053005a002c01480f102a206cc1ee40539b321912020c011288a0c5c00b868d0a8a46ec06e8041058a002c13e813100ca0762020c0170022511418b922d237600cc00d808903e601045f491df0e2a4dbcb0f898b0dad010600b820f042a07cc0089445062e4c84346854f245a46ec019801b0112002c133812d256a11842468d4325d63fe402082b92199005e0228011002e00f4346805500a6054401983f10a3900f6346854b2dc607c401e864480ab005c0298011288a0c5c014c3030051014e00b80110112016410c401780225b8c34691bb00a6233c0ab801680a7152c0f58151031d005e008868d0a8a153c2a594450112083c0f88017000e0ddc33c804280a30b4416980dd01e6002c6cc8115246e0632008c045246e0044044805900850046028801b01ba0b140058045002248dc5208ee9007e18a4643815f2139004602882c5001604b423080330036))) (q (ReplayFast.packedGroup 3 0xa400682ed003100a691b801c804b00cc012401d808a006c00e920d005d0006000836a804f0004030402580020692011c001036500860008a98803f0004162401d80020db200bc001053100460008c0e801f000460d400d80022f1a005c0011829002600083f8800b00045ff400397fa00060238001008a1ea40144001801e002400d800f00d2002c001812d000a002c0018001001e01a41b080f501be008c032803a8007000c01c4005850a004a001c0010606016400d800f00020d6c0a8957908c2008c3d480690f86010401681c50fea090c148804f004d000601c8045001e000410681f300461ea403487c30082) (q (ReplayFast.packedGroup 2 0xcc00d8001000e000a000c001072a0072000c033001200cc000805d0026006c0138022800f19d400a4001803e00cc00e800b007a000400784b307220042000c025003a00cc6f7936f001600f40228001004210c438a87290606069c9df884d026a498c5f48017000e012c177400b803a00cc181801b0016) (ReplayFast.packedGroup 0 0x401980048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34380 : (runProg 6 (evenMask 217) (s34380,get4 s34380 0) p34380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h74 h76 h82 h88 h90 h102 h104 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7261 u82 82),(R u1 Z3 1)⟩,⟨Z984,(R Z4797 u124 124),Z984,Z984⟩,⟨Z1912,Z5390,Z1912,Z1912⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z5994 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨Z261,Z3847,(R (R Z7489 u24 24) u88 88),Z261⟩,⟨(R Z1179 u88 88),(R Z5063 u36 36),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u74 Z2171 74),(R (R Z5541 u90 90) u126 126),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2990,(R (R Z6394 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4214 u36 36),(R (R Z7562 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1428 76),Z5178,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2387,(R (R Z5676 u38 38) u102 102),Z2387,Z2387⟩,⟨(R u63 Z3235 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4530,Z7768,(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),Z5286,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R Z7291 u82 82),(R u1 Z36 1)⟩,⟨Z1046,Z4834,Z1046,Z1046⟩,⟨(R Z2024 u104 104),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),Z6071,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3879,(R (R (R Z7507 u24 24) u88 88) u108 108),Z300⟩,⟨(R Z1283 u90 90),(R Z5088 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2231,(R Z5562 u90 90),Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6490,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4267,(R Z7623 u108 108),(R u15 Z622 15)⟩,⟨Z1483,(R Z5207 u126 126),Z1483,Z1483⟩,⟨Z2465,(R (R Z5716 u36 36) u126 126),Z2465,Z2465⟩,⟨(R u127 Z3259 127),(R Z6778 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4618 u38 38) u102 102) u126 126),(R Z7848 u108 108),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5310 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R (R Z5807 u38 38) u102 102),Z2652,Z2652⟩,⟨Z3508,(R Z7173 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,Z7321,(R u65 Z128 65)⟩,⟨Z1075,(R Z4857 u124 124),Z1075,Z1075⟩,⟨Z2099,(R (R Z5476 u38 38) u102 102),Z2099,Z2099⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6215 u82 82) u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z354,Z4006,(R (R (R Z7524 u24 24) u88 88) u104 104),Z354⟩,⟨Z1341,(R Z5126 u126 126),Z1341,Z1341⟩,⟨Z2301,(R (R Z5599 u38 38) u102 102),Z2301,Z2301⟩,⟨Z3124,Z6559,Z3124,Z3124⟩⟩,⟨⟨(R Z692 u10 10),(R Z4378 u90 90),(R Z7680 u108 108),(R Z692 u10 10)⟩,⟨Z1508,Z5240,Z1508,Z1508⟩,⟨(R u113 Z2525 113),Z5738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z875,(R Z4726 u126 126),Z875,Z875⟩,⟨Z1782,(R Z5342 u36 36),Z1782,Z1782⟩,⟨(R Z2697 u124 124),(R Z5833 u124 124),(R Z2697 u124 124),(R Z2697 u124 124)⟩,⟨Z3553,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3794,Z7396,(R u1 Z211 1)⟩,⟨Z1122,(R Z4882 u126 126),Z1122,Z1122⟩,⟨Z2136,(R Z5517 u90 90),Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4153 u38 38) u102 102),(R (R Z7545 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1390,(R Z5152 u36 36),Z1390,Z1390⟩,⟨Z2348,(R Z5648 u124 124),Z2348,Z2348⟩,⟨Z3183,Z6663,Z3183,Z3183⟩⟩,⟨⟨(R u74 Z716 74),(R Z4462 u124 124),(R Z7726 u108 108),(R u74 Z716 74)⟩,⟨Z1540,(R (R (R Z5268 u36 36) u38 38) u102 102),Z1540,Z1540⟩,⟨(R u49 Z2545 49),(R Z5768 u36 36),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R Z6904 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z951,Z4773,Z951,Z951⟩,⟨Z1815,(R Z5372 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2743 113),(R Z5858 u124 124),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z7227 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R (R (R Z7273 u82 82) u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R Z991 u24 24),(R Z4814 u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z1920 u102 102),(R Z5402 u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6006 u68 68),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨Z276,Z3858,(R (R (R Z7494 u24 24) u88 88) u104 104),Z276⟩,⟨Z1236,Z5068,Z1236,Z1236⟩,⟨(R u74 Z2181 74),(R (R Z5547 u36 36) u90 90),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3015 u90 90) u124 124),Z6406,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4230,(R (R Z7566 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1452,(R Z5194 u90 90),Z1452,Z1452⟩,⟨(R (R Z2399 u102 102) u126 126),Z5694,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3241 63),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4550 u126 126),(R (R Z7818 u104 104) u108 108),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),Z5292,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R (R Z6956 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7305,(R u1 Z42 1)⟩,⟨Z1053,(R (R Z4840 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2029,(R (R Z5430 u90 90) u126 126),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R (R Z7511 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1289,(R Z5103 u90 90),Z1289,Z1289⟩,⟨(R Z2238 u108 108),(R Z5567 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3073,(R Z6514 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z645 79),Z4282,(R Z7636 u104 104),(R u79 Z645 79)⟩,⟨Z1495,(R Z5223 u90 90),Z1495,Z1495⟩,⟨Z2478,(R (R Z5720 u38 38) u102 102),Z2478,Z2478⟩,⟨Z3264,(R (R (R Z6793 u24 24) u68 68) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4646 u126 126),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5318 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2672 u36 36),(R (R (R Z5813 u38 38) u102 102) u126 126),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3521,(R (R Z7181 u82 82) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z147,Z3760,Z7342,Z147⟩,⟨Z1083,(R Z4862 u36 36),Z1083,Z1083⟩,⟨Z2110,(R (R (R Z5480 u38 38) u102 102) u126 126),Z2110,Z2110⟩,⟨(R u49 Z2917 49),(R Z6230 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z377 u24 24),Z4026,(R (R Z7528 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1361,Z5134,Z1361,Z1361⟩,⟨Z2319,(R Z5606 u124 124),Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6578,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4398 u90 90),Z7687,(R Z697 u10 10)⟩,⟨Z1512,(R Z5246 u126 126),Z1512,Z1512⟩,⟨(R u113 Z2530 113),(R Z5750 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z6835 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z888,Z4756,Z888,Z888⟩,⟨(R Z1788 u36 36),(R Z5350 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),Z5839,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3813,(R (R Z7402 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R Z1127 u82 82),(R Z4887 u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2141,(R (R Z5522 u36 36) u90 90),Z2141,Z2141⟩,⟨Z2961,(R (R Z6370 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4170,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1395,(R (R Z5157 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2354,(R Z5653 u36 36),Z2354,Z2354⟩,⟨Z3194,(R Z6678 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),Z4482,Z7731,(R u15 Z730 15)⟩,⟨(R Z1550 u126 126),(R Z5273 u36 36),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u49 Z2549 49),(R Z5775 u36 36),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R (R Z6912 u82 82) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z964,Z4778,Z964,Z964⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5376 u36 36),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2753,(R Z5869 u124 124),Z2753,Z2753⟩,⟨Z3620,(R Z7235 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7280 u82 82),(R u65 Z24 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4819 u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1978,Z5408,Z1978,Z1978⟩,⟨(R u63 Z2811 63),(R Z6014 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z287,Z3863,(R (R Z7499 u24 24) u88 88),Z287⟩,⟨Z1251,(R Z5074 u90 90),Z1251,Z1251⟩,⟨Z2191,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2191,Z2191⟩,⟨(R u63 Z3019 63),(R Z6430 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4246 u124 124),Z7577,(R u79 Z557 79)⟩,⟨Z1469,(R Z5198 u36 36),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5704 u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4574 u36 36),(R (R Z7826 u104 104) u108 108),(R u15 Z760 15)⟩,⟨Z1655,Z5299,Z1655,Z1655⟩,⟨(R u113 Z2623 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,Z6981,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3725,(R (R Z7310 u24 24) u88 88),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1063,(R Z4847 u124 124),Z1063,Z1063⟩,⟨Z2050,(R (R Z5445 u38 38) u102 102),Z2050,Z2050⟩,⟨(R Z2881 u24 24),(R Z6194 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3927,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u79 Z335 79)⟩,⟨Z1295,(R Z5108 u90 90),Z1295,Z1295⟩,⟨Z2245,(R Z5573 u90 90),Z2245,Z2245⟩,⟨Z3085,Z6530,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z656 79),Z4302,Z7640,(R u79 Z656 79)⟩,⟨Z1500,(R Z5227 u90 90),Z1500,Z1500⟩,⟨(R Z2503 u108 108),(R (R (R Z5724 u38 38) u102 102) u126 126),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z811,Z4682,Z811,Z811⟩,⟨Z1752,(R Z5329 u90 90),Z1752,Z1752⟩,⟨Z2683,Z5817,Z2683,Z2683⟩,⟨Z3528,(R Z7187 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3764,Z7360,(R Z164 u36 36)⟩,⟨Z1093,(R (R Z4868 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2116,(R Z5505 u126 126),Z2116,Z2116⟩,⟨(R u49 Z2927 49),Z6310,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4042 u124 124),(R (R (R Z7534 u24 24) u88 88) u108 108),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1369,(R (R Z5139 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2330,(R (R Z5615 u36 36) u124 124),Z2330,Z2330⟩,⟨Z3149,Z6590,Z3149,Z3149⟩⟩,⟨⟨Z705,Z4426,Z7693,Z705⟩,⟨Z1516,Z5252,Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R (R (R Z5755 u36 36) u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R (R Z6866 u68 68) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z924,Z4762,Z924,Z924⟩,⟨Z1798,Z5356,Z1798,Z1798⟩,⟨(R u49 Z2717 49),(R Z5849 u126 126),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3826,(R (R Z7407 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4899 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,(R Z5526 u90 90),Z2148,Z2148⟩,⟨Z2976,(R (R Z6378 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u76 (R u74 Z500 74) 76),(R Z4186 u126 126),(R (R Z7554 u24 24) u88 88),(R u76 (R u74 Z500 74) 76)⟩,⟨Z1401,(R (R Z5161 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2361,(R Z5661 u124 124),Z2361,Z2361⟩,⟨Z3198,Z6695,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z737 15),Z4502,(R Z7753 u104 104),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5277 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5780 u36 36),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3393,Z6935,Z3393,Z3393⟩⟩,⟨⟨Z969,(R Z4783 u126 126),Z969,Z969⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z5382 u38 38) u102 102),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2768,(R (R Z5962 u68 68) u82 82),Z2768,Z2768⟩,⟨Z3637,(R Z7244 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R (R Z7285 u82 82) u108 108),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z4825 u90 90) u126 126),Z1025,Z1025⟩,⟨Z2002,(R Z5415 u124 124),Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6026 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3871,(R (R Z7503 u24 24) u88 88),(R Z296 u102 102)⟩,⟨Z1273,(R (R Z5079 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2198,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2198,Z2198⟩,⟨(R u63 Z3031 63),Z6446,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z618,(R Z4258 u90 90),(R Z7590 u104 104),Z618⟩,⟨Z1479,Z5203,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5708 u36 36) u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6768 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4598 u38 38) u102 102),Z7839,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5306 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z5802 u38 38) u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7027 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R (R Z7316 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1070,Z4851,Z1070,Z1070⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5464 u36 36) u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2896,(R (R Z6206 u82 82) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z344 79),Z3986,(R (R Z7519 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1303,(R (R Z5114 u90 90) u126 126),Z1303,Z1303⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5585 u90 90) u126 126),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3092,Z6547,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z660 79),(R Z4310 u126 126),(R Z7647 u108 108),(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5234 u90 90) u126 126),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z5733,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4706 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1761 u102 102),(R Z5334 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2692,(R Z5826 u124 124),Z2692,Z2692⟩,⟨Z3539,(R Z7198 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z194,Z3787,Z7387,Z194⟩,⟨(R Z1100 u24 24),(R (R Z4873 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2131,(R (R Z5511 u36 36) u90 90),Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z6342,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4134 u90 90),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1376,(R Z5147 u126 126),Z1376,Z1376⟩,⟨Z2343,(R Z5636 u124 124),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6622,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 Z710 74),Z4446,Z7722,(R u74 Z710 74)⟩,⟨Z1520,Z5261,Z1520,Z1520⟩,⟨Z2541,(R (R (R (R Z5759 u36 36) u38 38) u102 102) u124 124),Z2541,Z2541⟩,⟨Z3351,(R Z6881 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z941,(R Z4767 u126 126),Z941,Z941⟩,⟨Z1809,(R Z5362 u126 126),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z5853,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R (R Z7220 u82 82) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z244,Z3830,Z7433,Z244⟩,⟨Z1171,(R (R Z4903 u124 124) u126 126),Z1171,Z1171⟩,⟨Z2167,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2167,Z2167⟩,⟨Z2981,(R (R Z6387 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z524 15),(R Z4199 u90 90),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u15 Z524 15)⟩,⟨Z1409,Z5166,Z1409,Z1409⟩,⟨(R Z2373 u38 38),(R (R Z5670 u36 36) u124 124),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3202,(R Z6721 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4518 u38 38) u102 102),(R Z7759 u108 108),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5281 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z5786 u36 36) u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3405,(R (R Z6948 u24 24) u88 88),Z3405,Z3405⟩⟩,⟨⟨Z974,(R Z4789 u36 36),Z974,Z974⟩,⟨(R Z1892 u38 38),(R (R Z5386 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),(R Z5978 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3644,(R Z7254 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R (R Z7265 u82 82) u104 104),(R u1 Z8 1)⟩,⟨Z985,(R Z4798 u126 126),Z985,Z985⟩,⟨Z1913,Z5397,Z1913,Z1913⟩,⟨(R Z2801 u126 126),(R Z5998 u68 68),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R Z270 u38 38),Z3848,(R (R Z7490 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5064 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u74 Z2172 74),(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3012 u124 124) u126 126),(R (R Z6395 u24 24) u88 88),(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4217 u38 38) u102 102),(R (R Z7563 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1437 76),Z5179,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R (R Z5679 u38 38) u102 102) u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3237 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4534,(R Z7778 u104 104),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),Z5288,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R Z6953 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z7292 u82 82),(R u1 Z38 1)⟩,⟨Z1048,Z4835,Z1048,Z1048⟩,⟨(R Z2025 u104 104),(R Z5424 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),Z6079,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R (R Z7508 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1285 u90 90),(R (R Z5093 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2235,(R Z5563 u90 90),Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6494,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4270,Z7629,(R u15 Z630 15)⟩,⟨Z1490,(R Z5212 u36 36),Z1490,Z1490⟩,⟨Z2472,(R (R Z5717 u38 38) u102 102),Z2472,Z2472⟩,⟨(R u127 Z3260 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4630,Z7851,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5312 u124 124) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2665,Z2665⟩,⟨Z3510,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7331,(R u65 Z129 65)⟩,⟨Z1076,(R Z4858 u126 126),Z1076,Z1076⟩,⟨Z2104,(R (R Z5477 u38 38) u102 102),Z2104,Z2104⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6222 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z357,(R (R Z4014 u38 38) u102 102),(R (R Z7525 u24 24) u88 88),Z357⟩,⟨Z1343,Z5127,Z1343,Z1343⟩,⟨Z2303,Z5601,Z2303,Z2303⟩,⟨(R u63 Z3125 63),Z6562,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z4385 u38 38) u90 90) u102 102),(R Z7681 u108 108),(R Z694 u10 10)⟩,⟨Z1509,Z5241,Z1509,Z1509⟩,⟨(R u113 Z2526 113),Z5747,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R Z6814 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z876,(R (R Z4730 u124 124) u126 126),Z876,Z876⟩,⟨Z1783,(R (R Z5343 u38 38) u102 102),Z1783,Z1783⟩,⟨(R Z2698 u124 124),(R Z5834 u126 126),(R Z2698 u124 124),(R Z2698 u124 124)⟩,⟨Z3557,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3799,(R (R Z7399 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4883,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2137,(R Z5518 u90 90),Z2137,Z2137⟩,⟨(R u113 Z2955 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4154 u38 38) u102 102),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z449 65)⟩,⟨Z1392,(R Z5153 u36 36),Z1392,Z1392⟩,⟨Z2349,(R Z5650 u124 124),Z2349,Z2349⟩,⟨Z3185,Z6667,Z3185,Z3185⟩⟩,⟨⟨Z717,(R Z4466 u126 126),Z7727,Z717⟩,⟨(R Z1547 u90 90),(R Z5269 u36 36),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2546 49),(R Z5770 u36 36),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3365,(R Z6906 u82 82),Z3365,Z3365⟩⟩,⟨⟨Z952,(R Z4774 u36 36),Z952,Z952⟩,⟨Z1817,(R (R (R Z5373 u36 36) u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z5859 u126 126),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R (R Z7231 u82 82) u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R (R Z7274 u82 82) u104 104),(R u65 Z21 65)⟩,⟨(R Z992 u24 24),(R Z4815 u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z1922 u102 102),Z5404,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6007 u68 68),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨Z281,Z3859,(R (R (R Z7496 u24 24) u88 88) u108 108),Z281⟩,⟨Z1238,Z5069,Z1238,Z1238⟩,⟨(R u74 Z2182 74),(R (R Z5548 u36 36) u90 90),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3016 u90 90) u126 126),Z6410,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4234,Z7567,(R u79 Z551 79)⟩,⟨Z1464,Z5195,Z1464,Z1464⟩,⟨(R (R Z2400 u102 102) u126 126),Z5695,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3242 63),(R (R Z6758 u68 68) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4554 u36 36) u38 38) u102 102),(R Z7819 u104 104),(R u79 Z754 79)⟩,⟨Z1644,Z5294,Z1644,Z1644⟩,⟨Z2619,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2619,Z2619⟩,⟨Z3464,(R (R Z6957 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R (R Z7307 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1057,Z4843,Z1057,Z1057⟩,⟨Z2038,(R (R Z5434 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2859,(R Z6182 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R (R Z7512 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1290,(R Z5104 u90 90),Z1290,Z1290⟩,⟨(R Z2240 u108 108),(R Z5568 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3074,(R Z6515 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z646 79),Z4290,Z7637,(R u79 Z646 79)⟩,⟨Z1496,(R Z5224 u90 90),Z1496,Z1496⟩,⟨Z2479,(R (R Z5721 u38 38) u102 102),Z2479,Z2479⟩,⟨(R u63 Z3265 63),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4658,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5323,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2673 u36 36),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3524,(R Z7182 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z153,Z3761,Z7343,Z153⟩,⟨Z1084,(R Z4864 u36 36),Z1084,Z1084⟩,⟨Z2112,Z5484,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z378 u24 24),Z4030,(R (R Z7529 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1363,(R Z5136 u124 124),Z1363,Z1363⟩,⟨Z2326,(R Z5607 u126 126),Z2326,Z2326⟩,⟨(R u63 Z3136 63),Z6579,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4406 u90 90),(R Z7690 u104 104),(R u74 Z702 74)⟩,⟨Z1513,Z5247,Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R (R Z5752 u124 124) u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z6836 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z889,Z4757,Z889,Z889⟩,⟨(R Z1789 u36 36),Z5352,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),(R Z5842 u126 126),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3816,(R (R Z7403 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4890,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2142,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2142,Z2142⟩,⟨Z2965,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z492 74),Z4174,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u74 Z492 74)⟩,⟨Z1396,(R (R Z5158 u38 38) u102 102),Z1396,Z1396⟩,⟨Z2355,(R (R Z5654 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3195,(R Z6679 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z731 15),Z4490,(R Z7741 u104 104),(R u15 Z731 15)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5274 u36 36),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u49 Z2550 49),(R (R Z5777 u36 36) u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z6917,Z3378,Z3378⟩⟩,⟨⟨Z965,Z4780,Z965,Z965⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5378 u36 36),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2755,(R Z5870 u126 126),Z2755,Z2755⟩,⟨Z3632,(R Z7237 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7282 u82 82),(R u65 Z25 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4820 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1981,(R Z5411 u126 126),Z1981,Z1981⟩,⟨(R u63 Z2814 63),(R Z6018 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3864,(R (R Z7500 u24 24) u88 88),Z290⟩,⟨Z1254,Z5076,Z1254,Z1254⟩,⟨Z2192,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2192,Z2192⟩,⟨(R u63 Z3024 63),(R Z6431 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4249 u126 126),(R Z7581 u104 104),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1470,(R (R Z5199 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5705 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4582 u36 36) u124 124),(R Z7829 u104 104),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),(R Z5301 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z6987 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R (R Z7311 u24 24) u88 88),Z88⟩,⟨Z1064,(R Z4848 u126 126),Z1064,Z1064⟩,⟨(R (R Z2051 u36 36) u38 38),Z5450,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2883 u24 24),(R Z6198 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3943,(R (R Z7516 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1297,(R Z5109 u90 90),Z1297,Z1297⟩,⟨Z2248,(R (R Z5576 u90 90) u126 126),Z2248,Z2248⟩,⟨Z3086,Z6534,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),(R Z4306 u124 124),Z7642,(R u79 Z657 79)⟩,⟨Z1501,(R Z5228 u90 90),Z1501,Z1501⟩,⟨(R (R Z2505 u104 104) u108 108),Z5728,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4686 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1753,(R (R Z5330 u36 36) u90 90),Z1753,Z1753⟩,⟨Z2685,Z5818,Z2685,Z2685⟩,⟨Z3531,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3765,Z7361,(R (R Z165 u12 12) u36 36)⟩,⟨Z1094,(R (R Z4869 u38 38) u102 102),Z1094,Z1094⟩,⟨Z2121,(R Z5506 u124 124),Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6318,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4046 u126 126),(R (R Z7536 u24 24) u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1370,Z5140,Z1370,Z1370⟩,⟨Z2338,(R (R Z5618 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6598,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,(R (R Z4434 u38 38) u102 102),Z7696,Z706⟩,⟨Z1517,Z5254,Z1517,Z1517⟩,⟨(R u113 Z2537 113),(R (R (R Z5756 u36 36) u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6873 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z925,Z4764,Z925,Z925⟩,⟨Z1799,Z5357,Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z5850 u124 124),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3827,(R (R Z7408 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R Z4900 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2150,(R Z5528 u90 90),Z2150,Z2150⟩,⟨Z2977,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u74 Z503 74),Z4190,(R (R Z7555 u24 24) u88 88),(R u74 Z503 74)⟩,⟨Z1403,(R (R Z5162 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2364,(R Z5662 u126 126),Z2364,Z2364⟩,⟨Z3199,Z6706,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z739 15),(R Z4506 u124 124),(R Z7754 u108 108),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5278 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z5783 u36 36),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,(R Z6939 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z970,(R Z4785 u90 90),Z970,Z970⟩,⟨Z1871,(R (R Z5383 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R (R Z5963 u68 68) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3639,(R Z7245 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,(R (R Z7286 u82 82) u108 108),(R u65 Z30 65)⟩,⟨Z1037,Z4826,Z1037,Z1037⟩,⟨Z2015,(R (R Z5417 u124 124) u126 126),Z2015,Z2015⟩,⟨(R u127 Z2837 127),(R Z6035 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3873,(R (R Z7504 u24 24) u88 88),(R Z297 u102 102)⟩,⟨Z1274,Z5083,Z1274,Z1274⟩,⟨Z2214,(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R Z6474 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4262,Z7601,(R u15 Z619 15)⟩,⟨Z1480,Z5204,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5709 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6772 u68 68) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4602 u38 38) u102 102),(R Z7844 u108 108),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7028 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R (R Z7317 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1071,Z4852,Z1071,Z1071⟩,⟨Z2083,(R (R Z5473 u38 38) u102 102),Z2083,Z2083⟩,⟨(R Z2906 u104 104),(R Z6210 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3994 u90 90),(R (R Z7520 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1306,Z5116,Z1306,Z1306⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5589 u38 38) u102 102),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3093,(R Z6551 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z669,(R Z4311 u126 126),Z7651,Z669⟩,⟨Z1505,Z5236,Z1505,Z1505⟩,⟨(R u49 Z2515 49),Z5734,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4710,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1762,(R Z5336 u90 90),Z1762,Z1762⟩,⟨(R Z2694 u124 124),Z5828,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3540,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3791,(R Z7391 u108 108),(R u1 Z200 1)⟩,⟨Z1110,(R (R (R Z4874 u38 38) u102 102) u124 124),Z1110,Z1110⟩,⟨Z2133,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2133,Z2133⟩,⟨(R u113 Z2946 113),Z6346,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4138,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1382,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1382,Z1382⟩,⟨Z2344,Z5638,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6638 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,Z4450,(R Z7723 u108 108),Z712⟩,⟨Z1528,Z5264,Z1528,Z1528⟩,⟨(R u49 Z2542 49),(R (R (R (R Z5760 u36 36) u38 38) u102 102) u126 126),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R Z6882 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z948,Z4768,Z948,Z948⟩,⟨Z1812,(R Z5363 u36 36),Z1812,Z1812⟩,⟨(R u113 Z2733 113),(R Z5855 u124 124),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R (R Z7222 u82 82) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3831,Z7442,Z247⟩,⟨Z1174,Z5057,Z1174,Z1174⟩,⟨Z2168,(R Z5535 u90 90),Z2168,Z2168⟩,⟨Z2984,(R (R Z6388 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z525 15),Z4202,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u15 Z525 15)⟩,⟨Z1412,Z5172,Z1412,Z1412⟩,⟨Z2375,(R (R Z5671 u36 36) u126 126),Z2375,Z2375⟩,⟨Z3203,(R (R Z6748 u68 68) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4519 u38 38) u102 102),(R Z7762 u108 108),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5282 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R (R Z5787 u36 36) u126 126),Z2594,Z2594⟩,⟨Z3408,(R (R Z6949 u24 24) u88 88),Z3408,Z3408⟩⟩,⟨⟨Z978,(R (R Z4790 u38 38) u102 102),Z978,Z978⟩,⟨(R Z1894 u38 38),(R (R Z5387 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),(R Z5982 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3645,(R Z7255 u82 82),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7268 u82 82),(R u1 Z18 1)⟩,⟨Z986,(R (R Z4804 u38 38) u102 102),Z986,Z986⟩,⟨(R Z1918 u102 102),Z5399,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2802 u102 102),(R Z5999 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3849,(R (R Z7491 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1181,Z5066,Z1181,Z1181⟩,⟨Z2179,(R (R Z5544 u36 36) u90 90),Z2179,Z2179⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z6398 u24 24) u88 88),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4218 u38 38) u102 102),(R (R Z7564 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5189 u126 126),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2396 u102 102),(R Z5686 u126 126),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3238 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4538,Z7793,(R u79 Z750 79)⟩,⟨Z1629,Z5289,Z1629,Z1629⟩,⟨(R u49 Z2608 49),(R (R Z5792 u38 38) u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R (R Z7293 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1051,(R Z4836 u124 124),Z1051,Z1051⟩,⟨(R Z2027 u104 104),(R Z5425 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6083 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R (R Z7509 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R Z5101 u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2236 u108 108),(R (R Z5565 u90 90) u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z6498,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4278 u38 38) u102 102),Z7631,(R u15 Z631 15)⟩,⟨Z1492,(R (R Z5213 u38 38) u102 102),Z1492,Z1492⟩,⟨Z2475,(R (R Z5718 u38 38) u102 102),Z2475,Z2475⟩,⟨(R u127 Z3261 127),(R Z6781 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4634,Z7852,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5313 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z5811 u38 38) u102 102),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3512,(R Z7176 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7332,(R u65 Z130 65)⟩,⟨Z1081,(R (R (R Z4859 u36 36) u38 38) u102 102),Z1081,Z1081⟩,⟨Z2107,(R (R Z5478 u38 38) u102 102),Z2107,Z2107⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6223 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z364,Z4018,(R (R (R Z7526 u24 24) u88 88) u108 108),Z364⟩,⟨Z1355,(R Z5128 u36 36),Z1355,Z1355⟩,⟨Z2304,Z5604,Z2304,Z2304⟩,⟨(R u63 Z3126 63),Z6563,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R (R (R Z4386 u38 38) u90 90) u102 102),Z7684,Z695⟩,⟨Z1510,Z5243,Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z5748 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6817 u68 68),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z886,Z4751,Z886,Z886⟩,⟨(R Z1786 u36 36),Z5345,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2699 u124 124),(R Z5835 u124 124),(R Z2699 u124 124),(R Z2699 u124 124)⟩,⟨Z3563,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z218,Z3810,(R (R Z7400 u24 24) u88 88),Z218⟩,⟨(R (R Z1124 u82 82) u88 88),Z4884,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2138,(R (R Z5520 u90 90) u126 126),Z2138,Z2138⟩,⟨(R u113 Z2956 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4155 u38 38) u102 102),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5155 u36 36) u124 124),Z1393,Z1393⟩,⟨Z2351,(R Z5651 u126 126),Z2351,Z2351⟩,⟨Z3189,Z6670,Z3189,Z3189⟩⟩,⟨⟨Z721,Z4470,Z7728,Z721⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5270 u36 36),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2547 49),(R (R Z5772 u36 36) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z6907 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z960,(R (R Z4775 u38 38) u102 102),Z960,Z960⟩,⟨Z1847,(R Z5374 u36 36),Z1847,Z1847⟩,⟨(R u113 Z2745 113),(R Z5860 u124 124),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R (R Z7233 u82 82) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R (R Z7275 u82 82) u104 104),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4816 u36 36) u90 90),Z1005,Z1005⟩,⟨Z1923,(R Z5406 u124 124),Z1923,Z1923⟩,⟨Z2806,(R (R Z6010 u68 68) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z284,Z3860,(R (R Z7497 u24 24) u88 88),Z284⟩,⟨Z1239,(R Z5071 u124 124),Z1239,Z1239⟩,⟨(R Z2183 u108 108),(R (R (R Z5550 u36 36) u90 90) u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3017 u90 90) u124 124) u126 126),Z6414,(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z3017 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4238,(R Z7571 u104 104),(R u79 Z555 79)⟩,⟨Z1465,Z5196,Z1465,Z1465⟩,⟨Z2401,(R Z5696 u124 124),Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R (R Z6760 u68 68) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4556 u36 36) u38 38) u102 102),(R (R Z7823 u104 104) u108 108),(R u79 Z757 79)⟩,⟨Z1645,(R Z5296 u124 124),Z1645,Z1645⟩,⟨(R u113 Z2621 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R (R Z6958 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3713,(R (R Z7308 u24 24) u88 88),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1058,Z4845,Z1058,Z1058⟩,⟨Z2039,Z5439,Z2039,Z2039⟩,⟨Z2862,(R Z6186 u82 82),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z331 79),Z3895,(R (R Z7513 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1292,(R (R Z5105 u36 36) u90 90),Z1292,Z1292⟩,⟨Z2241,(R Z5569 u90 90),Z2241,Z2241⟩,⟨Z3079,Z6518,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z647 79),Z4294,(R Z7638 u108 108),(R u79 Z647 79)⟩,⟨Z1497,(R (R Z5225 u36 36) u90 90),Z1497,Z1497⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z5722 u38 38) u102 102),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4678,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1736 u36 36),(R Z5327 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2679,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2679,Z2679⟩,⟨Z3525,(R Z7185 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3762,Z7350,(R Z162 u12 12)⟩,⟨Z1085,(R (R Z4866 u36 36) u124 124),Z1085,Z1085⟩,⟨Z2113,Z5496,Z2113,Z2113⟩,⟨(R u49 Z2921 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4034,(R (R Z7530 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1364,(R Z5137 u126 126),Z1364,Z1364⟩,⟨Z2327,(R (R (R Z5608 u36 36) u38 38) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3137 63),(R Z6582 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4418 u90 90) u126 126),Z7691,(R u74 Z703 74)⟩,⟨Z1514,(R Z5248 u36 36),Z1514,Z1514⟩,⟨(R u113 Z2533 113),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R Z6847 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z917,(R Z4758 u36 36),Z917,Z917⟩,⟨Z1796,(R Z5353 u36 36),Z1796,Z1796⟩,⟨(R u49 Z2706 49),Z5844,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3817,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z227 65)⟩,⟨Z1129,(R Z4892 u124 124),Z1129,Z1129⟩,⟨Z2144,(R Z5524 u90 90),Z2144,Z2144⟩,⟨Z2969,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4178,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1398,(R (R Z5159 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2358,Z5655,Z2358,Z2358⟩,⟨Z3196,(R Z6683 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R Z7748 u104 104),(R u15 Z732 15)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z5275 u36 36) u124 124),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u49 Z2551 49),(R (R Z5778 u36 36) u126 126),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R (R Z6918 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z966,Z4781,Z966,Z966⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5380 u36 36) u124 124),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2757,(R (R Z5872 u124 124) u126 126),Z2757,Z2757⟩,⟨Z3633,(R (R Z7241 u82 82) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R (R Z7283 u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4822 u90 90),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1999,(R Z5413 u124 124),Z1999,Z1999⟩,⟨(R u63 Z2815 63),(R Z6022 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z294,Z3866,(R (R Z7501 u24 24) u88 88),Z294⟩,⟨Z1257,Z5077,Z1257,Z1257⟩,⟨Z2193,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2193,Z2193⟩,⟨(R u63 Z3025 63),Z6438,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4250 u126 126),(R Z7583 u108 108),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1471,Z5201,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5706 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4590 u38 38) u102 102),(R Z7833 u108 108),(R u15 Z762 15)⟩,⟨(R Z1657 u88 88),(R Z5302 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,Z6988,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3727,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u1 Z90 1)⟩,⟨Z1065,(R Z4849 u36 36),Z1065,Z1065⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5454 u36 36),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2884 u24 24),(R Z6202 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u79 Z341 79)⟩,⟨Z1299,(R Z5111 u90 90),Z1299,Z1299⟩,⟨Z2254,(R Z5581 u90 90),Z2254,Z2254⟩,⟨Z3087,Z6539,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z658 79),(R Z4308 u124 124),(R Z7645 u104 104),(R u79 Z658 79)⟩,⟨Z1502,(R Z5229 u90 90),Z1502,Z1502⟩,⟨(R u49 Z2509 49),Z5729,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4694,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1759 u102 102),(R (R (R Z5331 u38 38) u90 90) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2686,(R Z5821 u124 124),Z2686,Z2686⟩,⟨Z3536,(R Z7191 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3773,Z7375,(R (R Z166 u12 12) u36 36)⟩,⟨Z1095,(R (R Z4870 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2122,(R Z5509 u90 90),Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z6319,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4122,(R (R Z7537 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1371,Z5144,Z1371,Z1371⟩,⟨Z2339,(R (R Z5621 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z6611 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u74 Z708 74),Z4438,(R Z7717 u104 104),(R u74 Z708 74)⟩,⟨Z1518,(R Z5258 u36 36),Z1518,Z1518⟩,⟨(R u113 Z2538 113),(R (R (R Z5757 u36 36) u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R (R Z6877 u68 68) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z926,Z4765,Z926,Z926⟩,⟨Z1800,Z5359,Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R Z5851 u126 126),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R Z7215 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3828,(R (R Z7409 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1167,(R Z4901 u124 124),Z1167,Z1167⟩,⟨Z2153,(R (R Z5531 u90 90) u126 126),Z2153,Z2153⟩,⟨Z2978,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R u74 Z510 74) u90 90),(R Z4197 u90 90),(R (R Z7556 u24 24) u88 88),(R (R u74 Z510 74) u90 90)⟩,⟨Z1405,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1405,Z1405⟩,⟨Z2367,(R (R (R Z5663 u36 36) u38 38) u102 102),Z2367,Z2367⟩,⟨Z3200,Z6710,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),(R Z4510 u126 126),Z7755,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5279 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z5784 u36 36) u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R (R Z6946 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z972,Z4786,Z972,Z972⟩,⟨Z1885,(R (R Z5384 u38 38) u102 102),Z1885,Z1885⟩,⟨(R Z2776 u38 38),(R Z5970 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3641,(R Z7246 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7289 u82 82),(R u65 Z31 65)⟩,⟨Z1038,Z4827,Z1038,Z1038⟩,⟨Z2016,(R Z5419 u90 90),Z2016,Z2016⟩,⟨(R u127 Z2840 127),(R (R Z6046 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3874,(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z298 u102 102)⟩,⟨Z1277,Z5084,Z1277,Z1277⟩,⟨Z2229,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6475 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4265,(R (R Z7613 u104 104) u108 108),(R u15 Z620 15)⟩,⟨Z1481,Z5205,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5713 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6776 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4606 u38 38) u102 102),(R Z7845 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5308 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z7029 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R (R Z7318 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1072,Z4855,Z1072,Z1072⟩,⟨Z2095,(R (R Z5474 u38 38) u102 102),Z2095,Z2095⟩,⟨(R Z2907 u88 88),(R Z6211 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z349,Z3998,(R (R Z7521 u24 24) u88 88),Z349⟩,⟨(R Z1309 u10 10),(R Z5117 u36 36),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2295,Z5595,Z2295,Z2295⟩,⟨Z3094,Z6555,Z3094,Z3094⟩⟩,⟨⟨Z671,(R (R Z4334 u38 38) u102 102),(R Z7673 u108 108),Z671⟩,⟨Z1506,(R Z5237 u36 36),Z1506,Z1506⟩,⟨(R u49 Z2518 49),(R Z5736 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4714 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u102 102),(R (R Z5339 u90 90) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2695 u124 124),(R Z5830 u124 124),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3542,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3792,Z7393,(R u1 Z201 1)⟩,⟨Z1111,(R (R (R Z4875 u38 38) u102 102) u126 126),Z1111,Z1111⟩,⟨Z2134,(R Z5514 u90 90),Z2134,Z2134⟩,⟨(R u113 Z2947 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4142,(R (R Z7543 u24 24) u88 88),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1388,(R Z5150 u36 36),Z1388,Z1388⟩,⟨Z2345,Z5640,Z2345,Z2345⟩,⟨(R Z3175 u126 126),(R Z6655 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u74 Z714 74),Z4454,(R Z7724 u108 108),(R u74 Z714 74)⟩,⟨Z1529,(R Z5266 u124 124),Z1529,Z1529⟩,⟨(R u49 Z2543 49),(R Z5761 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R Z6901 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z949,(R Z4770 u90 90),Z949,Z949⟩,⟨Z1813,(R (R Z5364 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2738 113),(R Z5856 u126 126),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z7223 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z249,Z3832,Z7445,Z249⟩,⟨(R Z1176 u88 88),(R Z5059 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u74 Z2169 74),(R Z5538 u90 90),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2986,(R (R Z6390 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z529 15),Z4206,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u15 Z529 15)⟩,⟨Z1425,Z5174,Z1425,Z1425⟩,⟨Z2378,(R (R Z5672 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4520 u38 38) u102 102),Z7765,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R (R (R Z5788 u36 36) u124 124) u126 126),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R (R Z6950 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z979,Z4792,Z979,Z979⟩,⟨(R Z1896 u38 38),(R (R (R Z5388 u38 38) u102 102) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2783,(R Z5986 u68 68),Z2783,Z2783⟩,⟨Z3647,(R Z7256 u82 82),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R (R Z7272 u82 82) u104 104),(R u65 Z19 65)⟩,⟨Z990,(R Z4813 u90 90),Z990,Z990⟩,⟨(R Z1919 u102 102),(R Z5401 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R Z6002 u68 68) u104 104),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨Z275,Z3854,(R (R Z7493 u24 24) u88 88),Z275⟩,⟨Z1235,Z5067,Z1235,Z1235⟩,⟨(R u74 Z2180 74),(R (R Z5545 u36 36) u90 90),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R Z6399 u24 24) u88 88),(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z3014 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4219 u38 38) u102 102),(R (R Z7565 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,(R (R Z5192 u124 124) u126 126),Z1447,Z1447⟩,⟨(R (R Z2398 u102 102) u126 126),Z5693,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3239 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4546 u124 124),(R (R Z7798 u104 104) u108 108),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R Z5290 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2609 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R (R Z6955 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z7296,(R u1 Z41 1)⟩,⟨Z1052,Z4838,Z1052,Z1052⟩,⟨(R Z2028 u104 104),(R Z5427 u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6174 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R (R Z7510 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1287,(R Z5102 u90 90),Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R Z5566 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3068 u124 124),Z6510,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4279 u38 38) u102 102),Z7633,(R u15 Z634 15)⟩,⟨Z1494,(R Z5222 u90 90),Z1494,Z1494⟩,⟨Z2477,(R (R Z5719 u38 38) u102 102),Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R Z6783 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4638,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5317 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2671 u36 36),(R (R (R Z5812 u38 38) u102 102) u124 124),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3517,(R Z7177 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3759,Z7340,(R Z139 u68 68)⟩,⟨Z1082,(R Z4861 u36 36),Z1082,Z1082⟩,⟨Z2108,(R (R (R Z5479 u38 38) u102 102) u124 124),Z2108,Z2108⟩,⟨Z2912,(R Z6226 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z366,Z4022,(R (R Z7527 u24 24) u88 88),Z366⟩,⟨Z1356,(R (R Z5129 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2318,Z5605,Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6566,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z696 u10 10),(R (R (R Z4387 u38 38) u90 90) u102 102),Z7685,(R Z696 u10 10)⟩,⟨Z1511,(R Z5245 u124 124),Z1511,Z1511⟩,⟨(R u113 Z2529 113),(R Z5749 u126 126),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z6826 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z887,(R Z4754 u90 90),Z887,Z887⟩,⟨(R Z1787 u36 36),Z5348,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R Z5836 u126 126),Z2700,Z2700⟩,⟨Z3566,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3811,(R (R Z7401 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4885,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2139,(R Z5521 u90 90),Z2139,Z2139⟩,⟨(R u113 Z2958 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4158,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1394,(R (R Z5156 u36 36) u126 126),Z1394,Z1394⟩,⟨Z2352,(R (R Z5652 u124 124) u126 126),Z2352,Z2352⟩,⟨Z3191,(R Z6675 u108 108),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4478 u38 38) u102 102),Z7729,(R u15 Z726 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5271 u36 36),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2548 49),(R (R Z5773 u36 36) u126 126),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3373,(R (R Z6910 u82 82) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z961,Z4776,Z961,Z961⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5375 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2750,(R Z5861 u126 126),Z2750,Z2750⟩,⟨Z3619,(R Z7234 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R (R Z7277 u82 82) u104 104),(R u65 Z23 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z4817 u38 38) u90 90) u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1977,(R Z5407 u126 126),Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R (R Z6011 u68 68) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z285,Z3861,(R (R Z7498 u24 24) u88 88),Z285⟩,⟨Z1242,(R Z5072 u126 126),Z1242,Z1242⟩,⟨Z2189,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2189,Z2189⟩,⟨Z3018,Z6426,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4242,(R Z7573 u108 108),(R u79 Z556 79)⟩,⟨Z1467,Z5197,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5697 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6761 u68 68) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,(R Z4566 u36 36),(R (R Z7824 u104 104) u108 108),Z758⟩,⟨(R Z1653 u88 88),(R Z5297 u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2622 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R Z6977 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R (R Z7309 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1059,Z4846,Z1059,Z1059⟩,⟨Z2040,Z5440,Z2040,Z2040⟩,⟨Z2871,(R Z6190 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z334 79),Z3907,(R (R Z7514 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1293,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1293,Z1293⟩,⟨Z2243,(R (R Z5571 u90 90) u126 126),Z2243,Z2243⟩,⟨Z3083,Z6522,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z648 79),Z4298,Z7639,(R u79 Z648 79)⟩,⟨Z1499,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1499,Z1499⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z5723 u38 38) u102 102) u124 124),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3267 63),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4680,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1737 u38 38),(R Z5328 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2680,(R (R (R (R Z5816 u38 38) u102 102) u124 124) u126 126),Z2680,Z2680⟩,⟨Z3527,(R Z7186 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3763,Z7352,(R (R Z163 u12 12) u36 36)⟩,⟨Z1086,(R (R Z4867 u36 36) u126 126),Z1086,Z1086⟩,⟨Z2115,(R Z5504 u124 124),Z2115,Z2115⟩,⟨(R u49 Z2926 49),Z6298,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4038,(R (R (R Z7532 u24 24) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1366,(R Z5138 u36 36),Z1366,Z1366⟩,⟨Z2329,(R Z5613 u36 36),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6583 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u74 Z704 74),Z4422,(R Z7692 u108 108),(R u74 Z704 74)⟩,⟨Z1515,(R (R Z5249 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2534 113),(R (R (R Z5754 u36 36) u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R Z6865 u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z922,(R (R Z4759 u38 38) u102 102),Z922,Z922⟩,⟨Z1797,(R (R Z5354 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u49 Z2707 49),(R Z5848 u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3823,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),(R Z4893 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2147,(R Z5525 u90 90),Z2147,Z2147⟩,⟨Z2972,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R Z4182 u124 124),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1399,(R (R Z5160 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2360,Z5659,Z2360,Z2360⟩,⟨Z3197,(R Z6686 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z734 15),Z4498,(R (R Z7749 u104 104) u108 108),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5276 u36 36) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5779 u36 36),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,(R (R Z6932 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z967,(R Z4782 u124 124),Z967,Z967⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z5381 u36 36) u126 126),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2764,(R Z5935 u108 108),Z2764,Z2764⟩,⟨Z3635,(R (R Z7243 u82 82) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R (R Z7284 u82 82) u108 108),(R u65 Z28 65)⟩,⟨Z1023,(R Z4823 u90 90),Z1023,Z1023⟩,⟨Z2001,(R Z5414 u126 126),Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R Z6023 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R (R Z7502 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1260,(R Z5078 u36 36),Z1260,Z1260⟩,⟨Z2197,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2197,Z2197⟩,⟨(R u63 Z3030 63),Z6442,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4251 u126 126),Z7587,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1478,Z5202,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5707 u124 124) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6767 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4594 u38 38) u102 102),(R Z7836 u108 108),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5303,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,Z6990,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z1069,(R (R Z4850 u38 38) u102 102),Z1069,Z1069⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5455 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2886,(R Z6203 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z343 79),Z3982,(R (R Z7518 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1301,(R Z5112 u90 90),Z1301,Z1301⟩,⟨(R Z2263 u36 36),(R (R Z5583 u90 90) u126 126),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3091,Z6546,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z659 79),(R Z4309 u126 126),Z7646,(R u79 Z659 79)⟩,⟨Z1503,(R Z5231 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R Z5731 u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4698,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1760 u102 102),(R Z5333 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2689,Z5824,Z2689,Z2689⟩,⟨Z3538,(R (R Z7195 u82 82) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3774,(R Z7380 u104 104),(R (R Z167 u12 12) u36 36)⟩,⟨Z1096,(R (R Z4872 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2125,(R Z5510 u90 90),Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R Z6330 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z429 u10 10),Z4126,(R (R Z7538 u24 24) u88 88),(R Z429 u10 10)⟩,⟨Z1375,(R Z5146 u124 124),Z1375,Z1375⟩,⟨Z2342,(R (R (R Z5623 u38 38) u102 102) u124 124),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6619,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u74 Z709 74),Z4442,(R Z7718 u108 108),(R u74 Z709 74)⟩,⟨Z1519,(R (R Z5259 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2540 113),(R (R (R Z5758 u36 36) u38 38) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z6880 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z935,(R Z4766 u124 124),Z935,Z935⟩,⟨Z1808,(R Z5361 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R (R Z5852 u124 124) u126 126),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3594,(R Z7216 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3829,(R (R Z7410 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1168,(R Z4902 u126 126),Z1168,Z1168⟩,⟨(R Z2162 u10 10),(R (R Z5532 u36 36) u90 90),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2980,(R (R Z6386 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨Z512,(R Z4198 u90 90),(R (R (R Z7557 u24 24) u88 88) u108 108),Z512⟩,⟨Z1407,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1407,Z1407⟩,⟨(R Z2369 u38 38),(R Z5668 u36 36),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4517 u38 38) u102 102),Z7758,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5280 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z5785 u36 36) u126 126),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R (R Z6947 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z973,Z4787,Z973,Z973⟩,⟨Z1886,(R (R Z5385 u38 38) u102 102),Z1886,Z1886⟩,⟨(R Z2777 u38 38),(R (R (R Z5974 u24 24) u68 68) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3642,(R Z7247 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3694,(R Z7290 u82 82),(R u65 Z34 65)⟩,⟨Z1045,Z4832,Z1045,Z1045⟩,⟨Z2022,(R Z5420 u90 90),Z2022,Z2022⟩,⟨(R u127 Z2841 127),Z6062,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3875,(R (R Z7506 u24 24) u88 88),(R Z299 u102 102)⟩,⟨(R Z1282 u90 90),(R Z5087 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2230,(R Z5559 u90 90),Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6482,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4266,(R Z7617 u104 104),(R u15 Z621 15)⟩,⟨Z1482,(R Z5206 u124 124),Z1482,Z1482⟩,⟨Z2454,(R (R Z5715 u36 36) u124 124),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6777 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4610 u38 38) u102 102),(R Z7846 u108 108),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5309 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2647,Z2647⟩,⟨Z3506,(R Z7030 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R (R Z7319 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1074,Z4856,Z1074,Z1074⟩,⟨Z2096,(R (R Z5475 u38 38) u102 102),Z2096,Z2096⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6214 u82 82) u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z4002,(R (R Z7522 u24 24) u88 88),Z353⟩,⟨(R Z1311 u10 10),(R (R Z5118 u38 38) u102 102),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2300,(R Z5598 u36 36),Z2300,Z2300⟩,⟨Z3096,Z6558,Z3096,Z3096⟩⟩,⟨⟨Z680,(R Z4374 u90 90),Z7677,Z680⟩,⟨Z1507,(R (R Z5238 u38 38) u102 102),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z5737 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4718 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨Z2696,(R Z5831 u126 126),Z2696,Z2696⟩,⟨Z3543,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3793,Z7395,(R u1 Z207 1)⟩,⟨Z1112,(R Z4881 u124 124),Z1112,Z1112⟩,⟨Z2135,(R Z5515 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4146,(R (R Z7544 u24 24) u88 88),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1389,(R Z5151 u36 36),Z1389,Z1389⟩,⟨Z2347,(R Z5641 u124 124),Z2347,Z2347⟩,⟨Z3182,Z6662,Z3182,Z3182⟩⟩,⟨⟨(R u74 Z715 74),Z4458,(R Z7725 u108 108),(R u74 Z715 74)⟩,⟨Z1534,(R Z5267 u126 126),Z1534,Z1534⟩,⟨(R u49 Z2544 49),(R (R Z5766 u36 36) u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z950,Z4772,Z950,Z950⟩,⟨Z1814,(R Z5371 u124 124),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z5857,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z7226 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z258,Z3843,(R Z7446 u104 104),Z258⟩,⟨(R Z1177 u88 88),Z5062,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2170,(R Z5539 u90 90),Z2170,Z2170⟩,⟨Z2989,(R (R Z6391 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z531 15),Z4210,(R (R Z7561 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),(R Z5176 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2381,(R (R Z5673 u38 38) u102 102),Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R (R Z6752 u68 68) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4522,Z7766,(R u79 Z747 79)⟩,⟨Z1606,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R (R Z6951 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z980,Z4793,Z980,Z980⟩,⟨Z1911,(R (R (R Z5389 u38 38) u102 102) u126 126),Z1911,Z1911⟩,⟨Z2792,(R Z5990 u68 68),Z2792,Z2792⟩,⟨Z3649,(R (R Z7258 u82 82) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34380 ok34380)
