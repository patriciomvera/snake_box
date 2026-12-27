import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30256 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 417827) (lf 13825065012) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 747674509863337996) (lf 129206509461643) (lf 129206509461643)) (lf 16846315699)) (node (node (lf 9731907719) (lf 100066497396790) (lf 9731907719) (lf 9731907719)) (node (lf 25841409253391) (lf 9150566957436944203852) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 1044916484659019796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599003)) (node (node (lf 3422724115) (lf 900799095143661584) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 1004406082942500914) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 801732000385220646) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 14698111123) (lf 138546787024936) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 7305649318299359805448) (lf 1564859) (lf 1564859)) (node (lf 132506789404873) (lf 127555697705016) (lf 132506789404873) (lf 132506789404873)) (lf 3473723))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 119858981978166) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315496973) (lf 111060070252556) (lf 7315496973) (lf 7315496973)) (lf 16712114405)) (node (node (lf 13624270987) (lf 548928) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 131956025983066) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 6789203550022498926628) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658288700)) (node (node (lf 10182836931262867980292) (lf 85766202261532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558569) (lf 1099000917242314812) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 134151559610406) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 121506572230797) (lf 918844280247222312) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 8560054936911655288840) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 909830486070214716) (lf 16040943819) (lf 16040943819)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 85766403686428) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 918844280247222336) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 738671709997269012) (lf 131405532684431) (lf 131405532684431)) (lf 16577650871)) (node (node (lf 10537246853) (lf 1135019267223158860) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 9396019212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 8117414159328276348964) (lf 138003542139091) (lf 138003542139091)) (lf 1056887)) (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (node (lf 103916399648923) (lf 15570108511) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241445) (lf 127554758180906) (lf 15638241445) (lf 15638241445)) (lf 3195173)) (node (node (lf 270363) (lf 16912449576) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 846751503984590856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 134153975529546) (lf 7449731119) (lf 7449731119)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 119857706909736) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 8855355999663247949896) (lf 11745452171) (lf 11745452171)) (node (lf 1513271052682756168) (lf 801722104780570644) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 141303956283625)) (node (node (lf 13892706439) (lf 16913031292) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 1004406082002976804) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567320846287716428) (lf 8560280132286187012132) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 2056383)) (node (node (lf 87970997764232) (lf 9298086840443081441308) (lf 87970997764232) (lf 87970997764232)) (node (lf 33539064504349) (lf 76974940848136) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 134152364916786) (lf 16577781927) (lf 16577781927)) (lf 3522863)) (node (node (lf 1237135) (lf 1135007169977434164) (lf 1237135) (lf 1237135)) (node (lf 127556839325832) (lf 6124985642184786214924) (lf 127556839325832) (lf 127556839325832)) (lf 17248952553) (lf 3260777)))) (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 16643981364) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 765688908372852748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727329415221)) (node (node (lf 13490004101) (lf 13087719478) (lf 13490004101) (lf 13490004101)) (node (lf 11745452175) (lf 9150666036628746534988) (lf 11745452175) (lf 11745452175)) (node (lf 16443482261) (lf 6936723459416915230756) (lf 16443482261) (lf 16443482261)) (lf 16846250203)) (node (node (lf 5570453523) (lf 109960827043856) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 1004418177570586674) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 8560118003799113007142) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 12214255656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 70922862567481) (lf 738665112927502344) (lf 70922862567481) (lf 70922862567481)) (node (lf 136904835899593) (lf 9003002001051137835064) (lf 136904835899593) (lf 136904835899593)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 918836583665762362) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960038027404) (lf 127552744914956) (lf 120960038027404) (lf 120960038027404)) (lf 8121147479)) (node (node (lf 7453250302387237781643) (lf 136350381572160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 138554572243056) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553853078) (lf 8560090981101837107236) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139105067049149)) (node (node (lf 10182836931262867980292) (lf 1080949679992406044) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 13557555274) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 9003056034351061729318) (lf 1925283) (lf 1925283)) (lf 3490065)) (node (node (lf 121506840682637) (lf 1117002666804314152) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 801715506368626696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 1044938474891575356) (lf 15772246187) (lf 15772246187)) (lf 3260753))) (node (node (node (lf 11074183301) (lf 89620667170844) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 13690830912) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 91269397528596) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528306077753)) (node (node (lf 7526974222789667537028) (lf 981902377450422358) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864371) (lf 1004392886789505044) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855819) (lf 108862657576996) (lf 138003407855819) (lf 138003407855819)) (lf 1007711)) (node (node (lf 14429642899) (lf 900805692213428252) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 1826924) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 6936804531906789441586) (lf 7449944167) (lf 7449944167)) (lf 3326245)) (node (node (lf 221199) (lf 837765192497971246) (lf 221199) (lf 221199)) (node (lf 4899528713) (lf 9127526408) (lf 4899528713) (lf 4899528713)) (node (lf 16175194287) (lf 14764703832) (lf 16175194287) (lf 16175194287)) (lf 3277149))) (node (node (node (lf 13355901063) (lf 138549404860456) (lf 13355901063) (lf 13355901063)) (node (lf 15771984011) (lf 9150512912042392404040) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 8560117993903508357140) (lf 1728595) (lf 1728595)) (lf 1153058410315284712)) (node (node (lf 1140973581) (lf 7379400270195359711248) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 1004411579561197604) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103053766861) (lf 1098968476817391652) (lf 139103053766861) (lf 139103053766861)) (lf 1958111)) (node (node (lf 101165808386184) (lf 136349911810076) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723839311925) (lf 6051198663690790535176) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642343) (lf 1098976173398786098) (lf 66528037642343) (lf 66528037642343)) (lf 3326259)) (node (node (lf 8191210140627507527822) (lf 109955995140148) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 6567779557548658819084) (lf 58829979639883) (lf 58829979639883)) (lf 7852679219) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599102173218) (lf 918834384642506806) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6241755211) (lf 8560090967907697573900) (lf 6241755211) (lf 6241755211)) (lf 112434676557187077582389300)) (node (node (lf 2885787659) (lf 12483584058) (lf 2885787659) (lf 2885787659)) (node (lf 16040452239) (lf 119860592590926) (lf 16040452239) (lf 16040452239)) (node (lf 16376283284) (lf 8560036937906308562980) (lf 16376283284) (lf 16376283284)) (lf 2072701)) (node (node (lf 14161191059) (lf 113259361976336) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 12348809272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 846767995316830246) (lf 942187) (lf 942187)) (lf 3326211)) (node (node (lf 33537050976269) (lf 12482723880) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 6936723444023752441864) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1080992019110461640) (lf 111063291478076) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522881))) (node (node (node (lf 1089541) (lf 89619861864464) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 109963645616186) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14765629580) (lf 76973062422540) (lf 14765629580) (lf 14765629580)) (lf 16712130803)) (node (node (lf 9887797112474035109892) (lf 981894683016511560) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92487031319405306755432466) (lf 1004393985495842824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 189121973370952) (lf 101166076067876) (lf 189121973370952) (lf 189121973370952)) (lf 139104664395965)) (node (node (lf 10537312403) (lf 837755296490618908) (lf 10537312403) (lf 10537312403)) (node (lf 16644513974) (lf 14093639762) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 101166478721066) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 121508719730837) (lf 981897974504865832) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023060679) (lf 6936804508817045258248) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429734148749317144652) (lf 127556637229126) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3227987))) (node (node (node (lf 1543577607) (lf 1134996726765027356) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 13825065024) (lf 1400875) (lf 1400875)) (node (lf 5302231057) (lf 6567806583544469602324) (lf 5302231057) (lf 5302231057)) (lf 113643749955258445950943288)) (node (node (lf 3154239495) (lf 14631067738) (lf 3154239495) (lf 3154239495)) (node (lf 29140480991253) (lf 1004406080929234964) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 127554355527716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105595)) (node (node (lf 10134659209) (lf 7527172387765978988572) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 108858027212870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118569510) (lf 103366038880306) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3162411)) (node (node (lf 1319063) (lf 112161863598126) (lf 1319063) (lf 1319063)) (node (lf 7047159881) (lf 9002902895471056437256) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 127558113624156) (lf 16040911023) (lf 16040911023)) (lf 3162467))) (node (node (node (lf 22541129293831) (lf 100060054863924) (lf 22541129293831) (lf 22541129293831)) (node (lf 1400997) (lf 131954818023496) (lf 1400997) (lf 1400997)) (node (lf 102158438020456222074355730) (lf 9002857866071852417044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1153058410315186360)) (node (node (lf 79724190736521) (lf 900799095143464976) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 12819152934) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 765703202024013862) (lf 14832738461) (lf 14832738461)) (lf 2105473)) (node (node (lf 3959644179) (lf 837765192095219752) (lf 3959644179) (lf 3959644179)) (node (lf 16980091067) (lf 8559955857719852957704) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 8560136028093227171896) (lf 66528037642281) (lf 66528037642281)) (lf 3408183)) (node (node (lf 4362346513) (lf 981894675969933364) (lf 4362346513) (lf 4362346513)) (node (lf 120410416455883) (lf 738667310608580620) (lf 120410416455883) (lf 120410416455883)) (lf 111830139851395719213236274) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 9150485880549023481910) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688525) (lf 828739304498331660) (lf 51132458688525) (lf 51132458688525)) (lf 16712114419)) (node (node (lf 10403029131) (lf 112161125400640) (lf 10403029131) (lf 10403029131)) (node (lf 16174669969) (lf 119861129461846) (lf 16174669969) (lf 16174669969)) (node (lf 48934106587159) (lf 765702102512386084) (lf 48934106587159) (lf 48934106587159)) (lf 68727329235005)) (node (node (lf 14161240211) (lf 136349106503696) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 12819333180) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 11140792358) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 113254932676648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 8560036922513145774088) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 127555966140476) (lf 1925227) (lf 1925227)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 13087408144) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 113262180548666) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644899552838074382) (lf 6789140490831622602772) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880279)) (node (node (lf 13758472331) (lf 1135017068199903304) (lf 13758472331) (lf 13758472331)) (node (lf 837769598262853778) (lf 1044940126038065160) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 828752498637864996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606779068)) (node (node (lf 10537312389) (lf 10469408796) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 14765514844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 7453331375972059414570) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 8117414157133615939732) (lf 1117010363385823272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489772093634) (lf 9002839845076273135624) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 13556711498) (lf 1957999) (lf 1957999)) (lf 3211609))) (node (node (node (lf 79187223900077411688054791) (lf 10939269160) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10994736874783047434250) (lf 16643981376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583932489) (lf 6789203541226405904404) (lf 7583932489) (lf 7583932489)) (lf 113643749955257345633878072)) (node (node (lf 13892722831) (lf 16107724912) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286613) (lf 1004411578487455764) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605901) (lf 945846088949710884) (lf 68725718605901) (lf 68725718605901)) (lf 2105535)) (node (node (lf 12416458901) (lf 9298059818845317169180) (lf 12416458901) (lf 12416458901)) (node (lf 1548349) (lf 134155384815704) (lf 1548349) (lf 1548349)) (node (lf 15638257831) (lf 115460666966066) (lf 15638257831) (lf 15638257831)) (lf 3359023)) (node (node (lf 1269911) (lf 837769590141796404) (lf 1269911) (lf 1269911)) (node (lf 128106595147913) (lf 1044909887589253128) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211053) (lf 16375513196) (lf 7584211053) (lf 7584211053)) (lf 3539303))) (node (node (node (lf 9740205138888510980100) (lf 112163272884276) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351821) (lf 9298276015816687157320) (lf 1351821) (lf 1351821)) (node (lf 16309248211) (lf 9932832788) (lf 16309248211) (lf 16309248211)) (lf 8389615675)) (node (node (lf 9731940489) (lf 9664102416) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258007) (lf 1099000915765919782) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 6936777503711955402790) (lf 1826911) (lf 1826911)) (lf 8658034801)) (node (node (lf 10537361547) (lf 109955995041832) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 6567779555349635563528) (lf 532543) (lf 532543)) (node (lf 108807751456828358694338600) (lf 111063023042616) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522871)) (node (node (lf 1335331) (lf 13690830900) (lf 1335331) (lf 1335331)) (node (lf 120410282221707) (lf 6567788564747913576460) (lf 120410282221707) (lf 120410282221707)) (lf 16443662515) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 14362001460) (lf 1351843) (lf 1351843)) (node (lf 129207314768011) (lf 8560036924712169029644) (lf 129207314768011) (lf 129207314768011)) (lf 16309182643)) (node (node (lf 110510650499207) (lf 900827140072210486) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810471) (lf 131955086458956) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482323) (lf 1098959680724369428) (lf 16443482323) (lf 16443482323)) (lf 16980598971)) (node (node (lf 5570207763) (lf 9664200720) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 12819251250) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 9002812839971183280166) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 12550627467) (lf 100059853537320) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 738665111585325064) (lf 1564855) (lf 1564855)) (node (lf 136904835915977) (lf 12348915768) (lf 136904835915977) (lf 136904835915977)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 30239724199943) (lf 9150566945342316298294) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468941) (lf 115458116829196) (lf 59929625468941) (lf 59929625468941)) (lf 16980549861)) (node (node (lf 11476885643) (lf 1597504) (lf 11476885643) (lf 11476885643)) (node (lf 30240126951443) (lf 136354072559706) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553951430) (lf 6936777502612443775012) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672121417788)) (node (node (lf 1243008891726479364) (lf 900805692213231644) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524816023607) (lf 13289119814) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 91266713583654) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 121508719730843) (lf 927851479636181032) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768226848834) (lf 9002776794681489833992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 1044938474623008828) (lf 16040943787) (lf 16040943787)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 107212853116956) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 13422362688) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 9002749779680795328532) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 9150697582724241866934)) (node (node (lf 112710479093893) (lf 13825761358) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538930286643) (lf 14966423564) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439131) (lf 8560136017098110894116) (lf 121510733439131) (lf 121510733439131)) (lf 1056863)) (node (node (lf 1499287) (lf 8855274910680699322396) (lf 1499287) (lf 1499287)) (node (lf 138001394393267) (lf 15571083368) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547813) (lf 11409391658) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 270359) (lf 819750793317351470) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 9002857859474782650376) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 14093582418) (lf 16175194347) (lf 16175194347)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 1335336) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 9150503904843137646664) (lf 15772016811) (lf 15772016811)) (node (lf 1513252360850833424) (lf 9002812830075578630164) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 141303956283577)) (node (node (lf 13892968591) (lf 1117024659922944112) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 12819136548) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853197) (lf 9003001990056021557284) (lf 14832853197) (lf 14832853197)) (lf 2023663)) (node (node (lf 101165808402580) (lf 117658213859356) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570860085) (lf 630578720528236552) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 891810590002561074) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 1564823) (lf 900822184887795764) (lf 1564823) (lf 1564823)) (node (lf 15570903176) (lf 81373255860236) (lf 15570903176) (lf 15570903176)) (lf 140753663541480) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 16912449588) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 9002776796880513089548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727597867061)) (node (node (lf 13490069641) (lf 1116992774085738550) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 9298239989218691383372) (lf 16040452267) (lf 16040452267)) (node (lf 16376365266) (lf 91270471270436) (lf 16376365266) (lf 16376365266)) (lf 16846250171)) (node (node (lf 10134659219) (lf 9150485859658302554128) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 122607492595762) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 828753598149492774) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 1286173) (lf 1116992771199516712) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 9002749773083725561864) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803273) (lf 1044936275868319800) (lf 136905372803273) (lf 136905372803273)) (lf 3408193))) (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 12482773050) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758972044) (lf 9396125708) (lf 13758972044) (lf 13758972044)) (lf 8121147447)) (node (node (lf 1155085) (lf 138549404860480) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 138555109113976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798001593970114710) (lf 801730900873592868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719069)) (node (node (lf 1243022086335799300) (lf 1116978477548240924) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 66524279119913) (lf 13556768842) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990851) (lf 1098969576329019430) (lf 1990851) (lf 1990851)) (lf 3178773)) (node (node (lf 121508719763613) (lf 13690830888) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393167559) (lf 8560090965708674318344) (lf 118211393167559) (lf 118211393167559)) (node (lf 1126030764498567338) (lf 9003056046445689634876) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342673))) (node (node (node (lf 738671712145571973) (lf 900809546141335580) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10920724715757726105608) (lf 1080976068271767616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8781650092016033906830) (lf 747678907909849108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528305946681)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 1004393986301149204) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410684874907) (lf 111061680865316) (lf 120410684874907) (lf 120410684874907)) (lf 974959)) (node (node (lf 12282159239) (lf 918820090991345692) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 16376127604) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 101167015591986) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 778267) (lf 11677466670) (lf 778267) (lf 778267)) (node (lf 57730333745223) (lf 127552476479496) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943823) (lf 15570108504) (lf 16040943823) (lf 16040943823)) (lf 3293533))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 102816082649227) (lf 117661166649416) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 9002839851673342902292) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 9445854497302812360888)) (node (node (lf 1140957193) (lf 85771570872336) (lf 1140957193) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 1004418176631062564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510733389981) (lf 6567806593440074252326) (lf 121510733389981) (lf 121510733389981)) (lf 1958079)) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 6124985639985762959368) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243881) (lf 103366441533496) (lf 62129454243881) (lf 62129454243881)) (lf 3375413)) (node (node (lf 1318945) (lf 112155286831156) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 6789140486433576091660) (lf 50033081278475) (lf 50033081278475)) (lf 7986896947) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 12214337590) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315497035) (lf 801717706734059532) (lf 7315497035) (lf 7315497035)) (lf 13724918087124272316468)) (node (node (lf 5033271307) (lf 13087752250) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 131955220676686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184259220) (lf 747687705345048612) (lf 134155184259220) (lf 134155184259220)) (lf 68727732084845)) (node (node (lf 12013723795) (lf 117657408552976) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 14966784056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 8560136018197622521894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 51131384569877) (lf 1135009369000722472) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 91268592222216) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117020816129425608) (lf 115461338054716) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3547567))) (node (node (node (lf 872488965) (lf 107212047908880) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 9298059835337991585850) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1098955282677858316) (lf 1695823) (lf 1695823)) (lf 16712130791)) (node (node (lf 9731940491) (lf 13423108168) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 12818907144) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510664) (lf 828752497295687716) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 1153060609606975708)) (node (node (lf 10537312389) (lf 85766202359836) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 14966997074) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 7453313361573549899818) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 121508719730829) (lf 13825065000) (lf 121508719730829) (lf 121508719730829)) (node (lf 118210990497927) (lf 101164197019656) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408012) (lf 13288439878) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3277139))) (node (node (node (lf 2617319431) (lf 10939170856) (lf 2617319431) (lf 2617319431)) (node (lf 32438747488267) (lf 14362001472) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583948873) (lf 93468420816916) (lf 7583948873) (lf 7583948873)) (lf 113643749955258445950812216)) (node (node (lf 5301985295) (lf 14631329882) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412517) (lf 12819005460) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 11006738468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105591)) (node (node (lf 12416376981) (lf 109961632350236) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 1099000917913403462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040927463) (lf 8560136024794692288562) (lf 16040927463) (lf 16040927463)) (lf 3244331)) (node (node (lf 1319055) (lf 113261375242286) (lf 1319055) (lf 1319055)) (node (lf 5973286921) (lf 9002956938666584981512) (lf 5973286921) (lf 5973286921)) (node (lf 16040714415) (lf 14764834908) (lf 16040714415) (lf 16040714415)) (lf 3195235))) (node (node (node (lf 22541129293829) (lf 102265520603188) (lf 22541129293829) (lf 22541129293829)) (node (lf 1548459) (lf 136352864600136) (lf 1548459) (lf 1548459)) (node (lf 14698602707) (lf 108861583835156) (lf 14698602707) (lf 14698602707)) (lf 1153058410180968632)) (node (node (lf 9731956877) (lf 9664004112) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 11140849702) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 8560054953404329705510) (lf 16980353181) (lf 16980353181)) (lf 8658067577)) (node (node (lf 3959644171) (lf 100059182432296) (lf 3959644171) (lf 3959644171)) (node (lf 16980091037) (lf 9002677715489687502856) (lf 16980091037) (lf 16980091037)) (node (lf 62129453998121) (lf 846777892263657528) (lf 62129453998121) (lf 62129453998121)) (lf 3424567)) (node (node (lf 1319069) (lf 13422362676) (lf 1319069) (lf 1319069)) (node (lf 129206509478091) (lf 8560027917512914272268) (lf 129206509478091) (lf 129206509478091)) (lf 16577896691) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 103363488743436) (lf 59928551710733) (lf 59928551710733)) (lf 16980549875)) (node (node (lf 11476770955) (lf 113262784528448) (lf 11476770955) (lf 11476770955)) (node (lf 1974417) (lf 131955757547606) (lf 1974417) (lf 1974417)) (node (lf 65426781003799) (lf 8560054952304818077732) (lf 65426781003799) (lf 65426781003799)) (lf 68726792364093)) (node (node (lf 14161436819) (lf 138548129792016) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 12617244732) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 120957419880486) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 524328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 747672312182259720) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 12617351228) (lf 7315742795) (lf 7315742795)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 1134996725959720976) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 117660227125306) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 6936714443421567451156) (lf 131405532717255) (lf 131405532717255)) (lf 16577880247)) (node (node (lf 9731940485) (lf 981896882039767116) (lf 9731940485) (lf 9731940485)) (node (lf 1089973376620322978) (lf 1004392886252634124) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 9002839860469435924516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1139548161054572732)) (node (node (lf 1237015) (lf 1134992876326256668) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 14764728412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 108863060230186) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 8117414157133615939724) (lf 14630469672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 103363220307976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 120959835799626) (lf 7584211023) (lf 7584211023)) (lf 3277145))) (node (node (node (lf 9597689991) (lf 109962102112296) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 16912449600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167980561) (lf 6936777493816350752788) (lf 5167980561) (lf 5167980561)) (lf 136905775554793)) (node (node (lf 11745222795) (lf 16644333688) (lf 11745222795) (lf 11745222795)) (node (lf 64325524332597) (lf 1004418175557320724) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398229021) (lf 1044925280483475492) (lf 51133398229021) (lf 51133398229021)) (lf 2056439)) (node (node (lf 12416360585) (lf 112160655638556) (lf 12416360585) (lf 12416360585)) (node (lf 35738222026805) (lf 6051162634893771505672) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 11946098738) (lf 16040911047) (lf 16040911047)) (lf 3408175)) (node (node (lf 1269903) (lf 100059853537332) (lf 1269903) (lf 1269903)) (node (lf 15570903238) (lf 9003056017858387312648) (lf 15570903238) (lf 15570903238)) (node (lf 7584194665) (lf 1098987168515063878) (lf 7584194665) (lf 7584194665)) (lf 3178857))) (node (node (node (lf 79791760605864921497911300) (lf 1335348) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548429) (lf 113263388508236) (lf 1548429) (lf 1548429)) (node (lf 14698569875) (lf 127553281785876) (lf 14698569875) (lf 14698569875)) (lf 8255135803)) (node (node (lf 10805715085) (lf 1134986279256490000) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 12819185706) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 97867675353126) (lf 778331) (lf 778331)) (lf 8658034753)) (node (node (lf 12550643867) (lf 112155286732840) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 6789140484234552836104) (lf 516155) (lf 516155)) (node (lf 108807751488355205487591464) (lf 115461069619256) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035)) (node (node (lf 303139) (lf 1080976068271767604) (lf 303139) (lf 303139)) (node (lf 129206375243915) (lf 6789149493632830849036) (lf 129206375243915) (lf 129206375243915)) (lf 16577880275) (lf 3195253))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 14630469684) (lf 1368227) (lf 1368227)) (node (lf 8634058124478226456770) (lf 9002758782482003574796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 9224480056519836713138)) (node (node (lf 13490004103) (lf 981884785264377910) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594819598) (lf 136353133035596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787605) (lf 6272640672762163413028) (lf 14832787605) (lf 14832787605)) (lf 16846315739)) (node (node (lf 3422740499) (lf 7527172381168909221904) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 11946156082) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 6936804525309719674918) (lf 1827023) (lf 1827023)) (lf 141304157634800)) (node (node (lf 14698111115) (lf 900819985864507432) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 8117306057544056471560) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 134152767569976) (lf 136905372803301) (lf 136905372803301)) (lf 3522875))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 131953610063926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 9395961868) (lf 121509793849485) (lf 121509793849485)) (lf 1135043461982863588)) (node (node (lf 13624369291) (lf 131952334995520) (lf 13624369291) (lf 13624369291)) (node (lf 32439284424723) (lf 138553095848026) (lf 32439284424723) (lf 32439284424723)) (node (lf 999917328870719638) (lf 97867541135396) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105067245789)) (node (node (lf 1243022086335799314) (lf 927827290380107804) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 66524279136297) (lf 13288333382) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 8560280133385698639910) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 88521223348365) (lf 981894675969933352) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 97865662087176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 1098981670956761148) (lf 16846250187) (lf 16846250187)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 819744752848519196) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 1117002666804314176) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 6272640663966070390804) (lf 999912930287337614) (lf 999912930287337614)) (lf 2039929)) (node (node (lf 13758472325) (lf 13826023502) (lf 13758472325) (lf 13758472325)) (node (lf 31339638579237) (lf 122604942622732) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139083) (lf 846766897147379748) (lf 138003542139083) (lf 138003542139083)) (lf 1007735)) (node (node (lf 1761431) (lf 9150422815860589019164) (lf 1761431) (lf 1761431)) (node (lf 103916399583387) (lf 1564780) (lf 103916399583387) (lf 103916399583387)) (node (lf 134155989721252) (lf 134151828045866) (lf 134155989721252) (lf 134155989721252)) (lf 3260709)) (node (node (lf 778273) (lf 837765192095268910) (lf 778273) (lf 778273)) (node (lf 5973286983) (lf 108860778528776) (lf 5973286983) (lf 5973286983)) (node (lf 16175194343) (lf 14093746258) (lf 16175194343) (lf 16175194343)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 1597480) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 9298077857433082495048) (lf 12550758539) (lf 12550758539)) (node (lf 12396716463577138528272) (lf 6936804515414115024916) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 136905641238713)) (node (node (lf 7600842263877932630150) (lf 1135043453861691459) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 11006631972) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353243) (lf 1044925280752042020) (lf 16980353243) (lf 16980353243)) (lf 2023647)) (node (node (lf 101165137297544) (lf 119857237147676) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723570860061) (lf 8559919828922833928200) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 1098976173398622258) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227955)) (node (node (lf 1826967) (lf 918836583665713204) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (lf 1990771) (lf 3178861)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 837769590544482358) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 6936777489418304241676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528306044981)) (node (node (lf 900799099506311300) (lf 102265520652346) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745419407) (lf 9298276018015710412876) (lf 11745419407) (lf 11745419407)) (node (lf 14765670548) (lf 747687704002871332) (lf 14765670548) (lf 14765670548)) (lf 16846119099)) (node (node (lf 10403094675) (lf 9298059812248247402512) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 1099000916571226162) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 9002839861568947552294) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 15944730714125) (lf 102258876825640) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 6272640657369000624136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9150666052579048063176) (lf 9003056044246666379320) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961))) (node (node (node (lf 1597587) (lf 89619861667856) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 1116994970222854202) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027404) (lf 134149814779916) (lf 120960038027404) (lf 120960038027404)) (lf 7986798647)) (node (node (lf 42333143965709) (lf 963880282359513160) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319406406334308386) (lf 1564767) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426882121) (lf 9002812838871671652388) (lf 66526426882121) (lf 66526426882121)) (lf 141304224719037)) (node (node (lf 10537312403) (lf 1134992876326158364) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023593) (lf 14966931530) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 8560090984400371990570) (lf 1990819) (lf 1990819)) (lf 3195157)) (node (node (lf 103914386137229) (lf 1080976068271767592) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 801715507710803976) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930637) (lf 111063962566726) (lf 68727060930637) (lf 68727060930637)) (lf 3162451))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 1117004865827602496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5302231113) (lf 747678909252026388) (lf 5302231113) (lf 5302231113)) (lf 66527500640313)) (node (node (lf 3154255887) (lf 14362894422) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 1004400583371014164) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 11006574628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 909407)) (node (node (lf 14429642887) (lf 10469507100) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 16375513183) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 8560118010396182773810) (lf 7047274535) (lf 7047274535)) (lf 3326247)) (node (node (lf 86441664369572614215221262) (lf 7527172397661583638574) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166964745) (lf 9127690248) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 884824) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 13087653934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 119860189937736) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470404365078690807826) (lf 103364025614356) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1153058410315284664)) (node (node (lf 2214731789) (lf 8855139796094808195088) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 1099000915631702052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766813) (lf 6789167522324991524902) (lf 139103053766813) (lf 139103053766813)) (lf 1827007)) (node (node (lf 3959660571) (lf 9150666010240467468316) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 6567707497755597504520) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500754985) (lf 846777890921480248) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 2214830097) (lf 524340) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 6936714439023520940044) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8255332403) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1116992771199598646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996941) (lf 101164465455116) (lf 5167996941) (lf 5167996941)) (lf 13724936101522781798452)) (node (node (lf 5033517067) (lf 1135009371618508858) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 136353267253326) (lf 1433745) (lf 1433745)) (node (lf 16376365204) (lf 9002758795676143108132) (lf 16376365204) (lf 16376365204)) (lf 68727329366109)) (node (node (lf 14161207443) (lf 119856431841296) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1004418177973239864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 846767996659007526) (lf 1892581) (lf 1892581)) (lf 3457287)) (node (node (lf 85835946946058649289785356) (lf 109955995140136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 747672310840082440) (lf 581699) (lf 581699)) (node (lf 1117024664621465800) (lf 12617187388) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 900809545336029200) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 112162668904506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 6272631656766815633428) (lf 5302214727) (lf 5302214727)) (lf 16712130775)) (node (node (lf 10537246859) (lf 13423370312) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 9127583752) (lf 133603213631667) (lf 133603213631667)) (node (lf 189124053770312) (lf 8117396144929766834212) (lf 189124053770312) (lf 189124053770312)) (lf 1153060609606975676)) (node (node (lf 1286293) (lf 900805692213329948) (lf 1286293) (lf 1286293)) (node (lf 33539064487979) (lf 778328) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 8560118005998136262698) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 6936696433977169445004) (lf 1135020364117164072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 8560117987306438590472) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590604) (lf 134153707094086) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 4496719912) (lf 4764803079) (lf 4764803079)) (node (lf 58827831894059) (lf 14630469696) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302198289) (lf 8560054943508725055508) (lf 5302198289) (lf 5302198289)) (lf 113643491687329514818043960)) (node (node (lf 9731956875) (lf 1117012567442522202) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 9932890132) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 134151425392676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105583)) (node (node (lf 12416376969) (lf 8855337961075482624028) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150619963546) (lf 122609103372362) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577798375) (lf 9002857882564526833714) (lf 16577798375) (lf 16577798375)) (lf 3260715)) (node (node (lf 1564833) (lf 119858445107246) (lf 1564833) (lf 1564833)) (node (lf 7047028745) (lf 1098953083654438920) (lf 7047028745) (lf 7047028745)) (node (lf 8855513644349823500462) (lf 15570141288) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 10939269172) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400973) (lf 138551887888456) (lf 1400973) (lf 1400973)) (node (lf 16309215443) (lf 111060607123476) (lf 16309215443) (lf 16309215443)) (lf 2056315)) (node (node (lf 9731956873) (lf 95667175669776) (lf 9731956873) (lf 9731956873)) (node (lf 30239992635415) (lf 14966636582) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053652125) (lf 9002776811174164250662) (lf 139103053652125) (lf 139103053652125)) (lf 8658067569)) (node (node (lf 6107389979) (lf 102258474123304) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 6125057697579801018376) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500509225) (lf 9002857885863061717048) (lf 66527500509225) (lf 66527500509225)) (lf 3473719)) (node (node (lf 10805813393) (lf 1080973869248479284) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455051) (lf 738667311950757900) (lf 113813212455051) (lf 113813212455051)) (lf 16846332147) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 9150503894947532996662) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628109) (lf 9002857861673805905932) (lf 7315628109) (lf 7315628109)) (lf 139104933028069)) (node (node (lf 13624254603) (lf 119857706909760) (lf 13624254603) (lf 13624254603)) (node (lf 16107552912) (lf 136353804124246) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 765702103854563364) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419804)) (node (node (lf 7748434236364146507923) (lf 85765396955164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 14966816828) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 127554489745446) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 86322065875085) (lf 136347495432232) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 9002758780282980319240) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 134153036005436) (lf 7315742763) (lf 7315742763)) (lf 3162443))) (node (node (node (lf 2483200005) (lf 89620666974236) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 131953878499386) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 90169885884436) (lf 113813078204559) (lf 113813078204559)) (lf 16577781975)) (node (node (lf 10537279629) (lf 13691543628) (lf 10537279629) (lf 10537279629)) (node (lf 1089971177395601554) (lf 1004400582834143244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825607806998102042) (lf 103365099356196) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1153060609204125884)) (node (node (lf 5838921751) (lf 7379535384781250838556) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 14967079004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 111062083518506) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 16107044904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 846751502642413576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 127556905664586) (lf 7584210991) (lf 7584210991)) (lf 3293529))) (node (node (node (lf 10134560903) (lf 109964249595944) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 7896125307828606435400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583932433) (lf 97866467393556) (lf 7583932433) (lf 7583932433)) (lf 136905775554745)) (node (node (lf 13892706443) (lf 16644595832) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 1099000914557960212) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605853) (lf 90167201955876) (lf 68725718605853) (lf 68725718605853)) (lf 2056431)) (node (node (lf 12416458889) (lf 9298077833243826683932) (lf 12416458889) (lf 12416458889)) (node (lf 35738222026781) (lf 6124949611188743929864) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 127555295051826) (lf 16040911015) (lf 16040911015)) (lf 3457327)) (node (node (lf 1564827) (lf 900819985864507444) (lf 1564827) (lf 1564827)) (node (lf 13490503816) (lf 1098953083654602760) (lf 13490503816) (lf 13490503816)) (node (lf 13577380161132323242088) (lf 1098993765584830546) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625))) (node (node (node (lf 9740205152082650513412) (lf 1597492) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103365502861452) (lf 117661435084876) (lf 103365502861452) (lf 103365502861452)) (node (lf 16309182611) (lf 9932996628) (lf 16309182611) (lf 16309182611)) (lf 16980599027)) (node (node (lf 720655664502898824) (lf 100065222246416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 11409285162) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 801731999043043366) (lf 778327) (lf 778327)) (lf 8657969217)) (node (node (lf 14698127515) (lf 426024) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 6936714436824497684488) (lf 516151) (lf 516151)) (node (lf 108807751488355205353373736) (lf 12348751928) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803)) (node (node (lf 319523) (lf 1135019264605519924) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 6936723446222775697420) (lf 129207314800843) (lf 129207314800843)) (lf 16577880243) (lf 3277173))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 16107044916) (lf 1400995) (lf 1400995)) (node (lf 8043708269824413548682) (lf 93467883945996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007157)) (node (node (lf 9731907717) (lf 12215148598) (lf 9731907717) (lf 9731907717)) (node (lf 11745452199) (lf 138552156323916) (lf 11745452199) (lf 11745452199)) (node (lf 16443400341) (lf 6789149506826970382372) (lf 16443400341) (lf 16443400341)) (lf 16846315707)) (node (node (lf 3422773267) (lf 8043681215233716191248) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 14966734898) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 101166210285606) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 14698373275) (lf 918834384642424872) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010401) (lf 8560027915313891016712) (lf 35738222010401) (lf 35738222010401)) (node (lf 132506789388489) (lf 1044936275599753272) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 900822184887844922) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765629642) (lf 120955675049996) (lf 14765629642) (lf 14765629642)) (lf 2023543)) (node (node (lf 13624500363) (lf 131954482479168) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 136355548954736) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951382) (lf 801730899531415588) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139105067245757)) (node (node (lf 1243022085866012676) (lf 10469310492) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35737953542185) (lf 14966898758) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 1044926380263669798) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 103914654638229) (lf 13422362664) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217785703672605851654) (lf 7748434226463977652232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 9003002003250161090620) (lf 16846250155) (lf 16846250155)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 837759151358033948) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 1135017065582231616) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 6567788569145960087572) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528306077785)) (node (node (lf 13758603405) (lf 1080977171206242382) (lf 13758603405) (lf 13758603405)) (node (lf 31339638579221) (lf 1099000914021089292) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733373595) (lf 9002857874867945439268) (lf 121510733373595) (lf 121510733373595)) (lf 1007727)) (node (node (lf 12282159251) (lf 9297996768450533867548) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393243) (lf 884831) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892455) (lf 1098971775352274986) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 221207) (lf 6863008546213539004462) (lf 221207) (lf 221207)) (node (lf 7047028807) (lf 111059801817096) (lf 7047028807) (lf 7047028807)) (node (lf 16175194319) (lf 134154512400466) (lf 16175194319) (lf 16175194319)) (lf 3244381))) (node (node (node (lf 11208417415) (lf 131952334995496) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 113263120072776) (lf 15772115115) (lf 15772115115)) (node (lf 1513271052682723344) (lf 101165002326036) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 141303956185273)) (node (node (lf 1187857) (lf 702640710196887568) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 14966620196) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832853149) (lf 9003056033251550101540) (lf 14832853149) (lf 14832853149)) (lf 2023615)) (node (node (lf 101165808402568) (lf 131951865233436) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738221977629) (lf 9002641686692668473352) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908841) (lf 1044932977333436466) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 1564815) (lf 12482723892) (lf 1564815) (lf 1564815)) (node (lf 50033081294923) (lf 6125057699778824273932) (lf 50033081294923) (lf 50033081294923)) (lf 7852679251) (lf 3195245)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 10773132748219717271556) (lf 900819985864589366) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1679437) (lf 97865930522636) (lf 1679437) (lf 1679437)) (lf 13724936103172250681444)) (node (node (lf 1138699) (lf 900827140340645946) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 117661569302606) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259220) (lf 8117315080136474017828) (lf 134155184259220) (lf 134155184259220)) (lf 9298289549712696230074)) (node (node (lf 12013707411) (lf 112159850332176) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 12819300408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 103365233573926) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 18143888187405) (lf 900822184887795752) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268288241696) (lf 6789149491433807593480) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465828) (lf 108864268189756) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 819744752043212816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 7527172404258653405242) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027404) (lf 909804096448970764) (lf 120960038027404) (lf 120960038027404)) (lf 7986667575)) (node (node (lf 9887797105876965343236) (lf 981894680869027912) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 1004392885984198664) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549304248486510664) (lf 6936804524210208047140) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 141304224522429)) (node (node (lf 1220755) (lf 6862972507520915324956) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 14094426194) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 9002812842170206535722) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227925)) (node (node (lf 121506572181645) (lf 1117004865827602472) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986823) (lf 9002812823478508863496) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 13288276038) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195219))) (node (node (node (lf 1006706695) (lf 13087506460) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378424328) (lf 1135019264605519936) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7583948877) (lf 9002758786880050085908) (lf 7583948877) (lf 7583948877)) (lf 113643749955258445950943320)) (node (node (lf 5301739535) (lf 1135024764781297750) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 1004403881905946644) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 120957285662756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 115457138689183988937637950)) (node (node (lf 14429905047) (lf 1116978477548437532) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 16376389748) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 9002839868166017318962) (lf 6912794663) (lf 6912794663)) (lf 3424553)) (node (node (lf 1319067) (lf 109962840309806) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 134149546344456) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 16375513176) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 1122313) (lf 100066497314868) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 9150566955237920948296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 8560136008302017871892) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1121531563521933496)) (node (node (lf 10035172900632860393480) (lf 9297861653864642740240) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93091568025198314593337364) (lf 1004403883113906214) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353229) (lf 93469628776486) (lf 16980353229) (lf 16980353229)) (lf 9445859000902036996286)) (node (node (lf 6107144219) (lf 9298239962830412316700) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 81372987424776) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642313) (lf 8117414170323392626744) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 4362346525) (lf 918844280247222324) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 90169349013516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7718199347) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 7527172402059630149686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 8560117989505461846028) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028083)) (node (node (lf 9597722763) (lf 109962102112320) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 138552290541646) (lf 1974447) (lf 1974447)) (node (lf 48934106587207) (lf 6567806592340562624548) (lf 48934106587207) (lf 48934106587207)) (lf 68727329366077)) (node (node (lf 12013756563) (lf 131951059927056) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1099000916973879352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 9002857875967457067046) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 112155286831144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 8117315064743311228936) (lf 614467) (lf 614467)) (node (lf 1117024664621449416) (lf 120958896275516) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 10939924496) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 9298077849736501100602) (lf 31338833174565) (lf 31338833174565)) (node (lf 7449731147) (lf 6567779561946705330196) (lf 7449731147) (lf 7449731147)) (lf 16712130743)) (node (node (lf 112710479093899) (lf 1080973872671359048) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213598867) (lf 14966390792) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 8560118002699601379364) (lf 51133398278219) (lf 51133398278219)) (lf 9445872513900345000124)) (node (node (lf 1220741) (lf 918820090991247388) (lf 1220741) (lf 1220741)) (node (lf 67623924949035) (lf 1826904) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 103365502009386) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 14362001448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 828737105475076104) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314358860) (lf 115462277578826) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178841))) (node (node (node (lf 4765048839) (lf 100066497314856) (lf 4765048839) (lf 4765048839)) (node (lf 10994520702000933650442) (lf 16107044928) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583948817) (lf 9002776801278559600660) (lf 7583948817) (lf 7583948817)) (lf 113643749955258445145505848)) (node (node (lf 9731956871) (lf 16107462768) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286629) (lf 14966489108) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 891802893421166628) (lf 1810525) (lf 1810525)) (lf 2105567)) (node (node (lf 10805747849) (lf 9150485866255372320796) (lf 10805747849) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 1099000918718709842) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 111062620389426) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 1826977) (lf 136351119769646) (lf 1826977) (lf 1826977)) (node (lf 57730333745161) (lf 8560280116893024223240) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 134155988795496) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 109964249595956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1548453) (lf 9150666034429723279432) (lf 1548453) (lf 1548453)) (node (lf 14430134419) (lf 115458653700116) (lf 14430134419) (lf 14430134419)) (lf 8389615707)) (node (node (lf 88520417976457) (lf 837748699420852240) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258023) (lf 1004411579695415334) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135028616763637916) (lf 6789203551122010554406) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8658067521)) (node (node (lf 10537361555) (lf 4295393320) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 6272631650169745866760) (lf 1564735) (lf 1564735)) (node (lf 108807456308923179341512744) (lf 108863999754296) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506487)) (node (node (lf 1319057) (lf 1135017065582231604) (lf 1319057) (lf 1319057)) (node (lf 129207314784459) (lf 9002749775282748817420) (lf 129207314784459) (lf 129207314784459)) (lf 16443662547) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 25841275035655) (lf 113261912113206) (lf 25841275035655) (lf 25841275035655)) (node (lf 6241755149) (lf 108861046964236) (lf 6241755149) (lf 6241755149)) (lf 16980582645)) (node (node (lf 11476787339) (lf 1335360) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 9002776810074652622884) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419772)) (node (node (lf 1220629) (lf 837755296490520604) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 990895278490615868) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 11140956198) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 103914386186389) (lf 138546787123240) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 93467615510536) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 8117477222917199183932) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 89620667072540) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 138550948364346) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 8560027921910960783380) (lf 131405532717199) (lf 131405532717199)) (lf 16577781943)) (node (node (lf 13758505101) (lf 13691805772) (lf 13758505101) (lf 13758505101)) (node (lf 1089973376418857106) (lf 12818939916) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 846766895805202468) (lf 121510733439179) (lf 121510733439179)) (lf 1056891)) (node (node (lf 1237139) (lf 7527109337371195686940) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 15570821224) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443580645) (lf 11409227818) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 8117414157133615890572) (lf 16643981352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 8560136001704948105224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 13556875338) (lf 7449927727) (lf 7449927727)) (lf 3342681))) (node (node (node (lf 11208302727) (lf 112161125400616) (lf 11208302727) (lf 11208302727)) (node (lf 12550791339) (lf 112163608428616) (lf 12550791339) (lf 12550791339)) (node (lf 7583899665) (lf 8560090972305744085012) (lf 7583899665) (lf 7583899665)) (lf 136905775456441)) (node (node (lf 11745222791) (lf 16912769148) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 1004400584444756004) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718491165) (lf 1098968476817227812) (lf 68725718491165) (lf 68725718491165)) (lf 2056415)) (node (node (lf 828750302433935496) (lf 113260167282716) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311931) (lf 6567671468958578475016) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 11946262578) (lf 16577781959) (lf 16577781959)) (lf 3506479)) (node (node (lf 1826971) (lf 963870381587218484) (lf 1826971) (lf 1826971)) (node (lf 127556839325832) (lf 6051198665889813790732) (lf 127556839325832) (lf 127556839325832)) (lf 16175194345) (lf 3228009))) (node (node (node (lf 9740205152083120300036) (lf 138551552344116) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1433647) (lf 119860458373196) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 134150351650836) (lf 120410953375891) (lf 120410953375891)) (lf 16980599019)) (node (node (lf 1204243) (lf 102264245534736) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 14966669354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 8560090982201348735014) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 12550627475) (lf 131948911951912) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 90169080578056) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 120958627840056) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)) (node (node (lf 352291) (lf 963883575726948404) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 91268860657676) (lf 120410416439435) (lf 120410416439435)) (lf 16846315731) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p30256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c188431587060c5218bc383062d0d5e1c0835686a30e041a8434f87020d3a119c205046508be102822e846b081411a499d840e267215cc20905710af610482bc89030e7c240422d840a08b21dfc39b077d12ae28184aa8953140c25444a78a06129a187c383061d0c4e1c183128583082416042bb84120aea15fc209057d09be103826e87830e6c1e043bd87360ef21dcc39b07710eee1cd83ba88130e74204440b873a102a251c5030945129628184a4942b171c50a44d58a021352268c50109a1133e28084ce89a714042694deb873a37aa779c39b1de53bb61978eec9e1b150c73c4e1b8a06386a0dfc209037d16ce10285b29e1714fc3124f099be608cc2ac83de9e0f050c782c13502c13c0e088810b1d4239ba780c53f0b1e3bfe29086248e9f20243a74ed5828a3b540b0477390121dca77ec25f069d3bee0bd81b48fff1ccc3ff4ef980c63bc41184ef78ac215643354ef580be01ac1ef4ef380d6158c1e04ef181be036c0174eef8a46008c1184eed870618dc0a183129bdb060c6f64ed7828a3b5a775c1ef06ba05b40cc47398f261ce2774c1f702bd3b9e34183509dcb15642c94ee38b8a170c2974ee18706050c18748079012201a76fc5590b1d3b7636986db0d653b6e0bc80b503693b6638086b49daf140c31e83b109513b562818df31d9218f42544ed38e023934763852e9da30e742d4852e86a70e041a94ecf839e07640af4ecd83e607640dc4ecb9d8e3b2602f82329d8f15842ae86ee9d8b097c1a842af84020aba761c1f302bd3b0634183529d7f16740ff8e349c9b1c04726471b8f9a1c6a75ec1f702cd3aee0a183149d7308142ac822e9d6f0334142435587020d5275ac3810d060d52759c6f30c161a82758c59d0b3e36fa757c5d10b9a14ba259c49709653ab60ff809104b53aae6e583cf1b5d105e6138c2b082e3082754c59d03fe024471c825b1d4f381c38f4ea58db61b443384ea38dea1a82750c145094d106620c8dd29d3f073c0ec81609d3b0e042fa85f906a13a6e0ff809504b53a662fb848c9d2f073c0ec81669d2b150c3124e93820600f41748e1d1d23385c09347338f9a1cca747c5e10bbe1bba39ac7870e693a3628f85210d1d3a2e28b85190d1d37ce2b18df29d131bdc1c746bd818e02f405a86bd00c600ba718c539006e38c26fec2791bf938e60488e3a8fd314e471c47518a761f943f4880d10061d443a18e051c613a1e29d859d03fe024471982591d0b381c39f4e838bd2040409382af1d031d8c3954e7f9cc21bfc3774e7d8cbe199c3774e7b812a09623b1c80d0ec539e61018049043139de0fb8e7581b203f2739ce73048608f46454e739a0e08e4658416982d214f429d8dd882d3334c29c8cd482cb05940e881689ce3046c24042fd86fa0bf2737c39b00ca038c1e04e6d860237ca735c09d080d39a60be8179080d399e3c4875990421d62732c1d503ce03f2731c14502cd398633f867d0a5d08c610282309cbf02742044df3840a37ca72ec5a50812101401386850a5d396e29f86650b1d13b634084ed0d7139660b784ba9caf16f410e8284888f141407184469cab02742054e538d0a11e42684e518cf605d419d4e4f87021a2c726c5c30ddd392e28083810d1a1bba35bc61f0d6d06fe301811b057906f60de81cf037d38d62898e350b69392629b82149c8f153c02b83a89c8b028c29285230a3e09bc0bf802e80f7084c03d8e438e821c6640787188ce71a0c377466f8ce61b4c3374e418e021aca71fce270e8538f612382129c7700cc21080eb015d38e634b85b49c6f144c71ac7e5101a1f42108c1fb042138ce0fd803b042d38c60fd8e2f85ca085a716c59d0b6138ae34b85089c5307cc0b14e2790061fa2712c6970c291c3638687fd0c29388e0ab815103d13886300868d057d387e08181289c3b14f417482169c3719040a784a69c3304a470bc7450e631fbc3984e15815e115c2d84e138cb619843774e0d8d0213422dbc39d1c1916ce2ac830700ce08ca284c5b70a1216ca708c15902a607a2707c59b082e16d2706c5a9014e1022705c2791855382634583509be314342bb410b821a042c0f444478ba6111a6efc5050ba6112a35ec19d034a02d40f4810b1bbd1aee35d86d10d79377e10280c9005e06740d28dde8f3b08246f8474d8a0a111a389c7130e991e56406879c8e131c243ca4e07901a1d42702c0050002167412c47dd828a07a23d9c59d0b3634f2287c7db0ff2143a385c70d0f65183e38587dc8a1f15e4287860e8ecf1c343b34e038f3a20343f24e018a7e33526ffc27b197937f613b8c1a8e9720343a54dfb8eca1d4e40187529bf305240a6802e9bef052c0a3802e9beb050409f802e9be701ac1194a158a020fc4223439186f20e424cec09f051209ba4c5c10f0579260e4c1832906360c9c4c549839306285418e899c93070c7c19589829be3043c2fc82bc9bdf07cc0a181669bd705e40be840a9bd335e420d8d829b13074c0ed81ba996b36241728cb49bcf0f446cc421383f6084a606cde91bd6379a5f6cc0d17da0b4c60e4deb9bd6331c1628d549bdb1b64368826506a937a66f482db05860b5c6564deb85920b7c6514de79bce37a66f482cf05ca32826f4ccbb0596353a6f3ccaf1a920b4c6ba4de588a629ea6f1c45b089a24426f0c459089e299a6efc06703d1) (ReplayFast.packedGroup 6 0x13527f9c14502c13fc6050809708553fbe01b82430a7a0b7c721c07d1c8608527f6c1870d1a13427f5c6ff0c3e19b27f4c0d501ae00ba7f3c17902ee3f960438081005d3c5678a83929fc705b47f0c67906753f7e1b88eb485ff18fc18b413d8c5e04f417f4fdd8ee61dfa7edc48309a93f6631486529faf05dc0da4dbb882e10646dd4115823204540f44fd588e6128a7e9c91908a22a527e8c38102f607a27c0c0e10b8e3e027e7c17b06a93f36553891908ae2a527e5c5d301c6112278fc0dd1e3d3e9609e8fa49f933ebc6064fc78cf612ea7e2c919152a1154539459787e2109a2cac5950a2a165a7e1c25f06a91dde09e862f039a1ddc17e4fc1825e04dc0174fbf88e6129a7dec053044d3eee23d848c9f2f3e5c0cc4fb9828e0c3a7dbc21b053e0c5a7dac30f0c760afa7d9c0c703693ec61508e509f5304f47d44faf821e0ae27d6c14f09513eae0a284a89f5313f41bd862f05420bf43bc87d69f4f11cc36d84d082730e7c1ce84ce816f13c40ec8141027e3c8409c80b69f4b18bc17e4f9f87e23e7a7d1c18103d13e8639b81989f3f1b4436a8f9d89a63e6e0ed874c9f333d0c0cd4f978e6e1e0a7cac1451c393e4e3c387829f2311cc70d4083810600ba7c7c6e10d713e36345826706a93d861c08f609f170104749802e9f131e1c0b78677039a126425c4f879a2a08e46624f859be60f827c1c14302c53dd61328f749f030ebc2244f7f87560f6a7bec3911ef7066c7bcc7370f1d3dde1148f75856600ba7b9c5410b250cf60b6833c9ee305dc0bc802e867b0d9419e4f6f83d20c2c1494f6d83e604d474f81b49ed705dc09881b89ed31b4c36d86b89ecf16d47b2c7250fd93d8e31c86ee9ec31a1c1a985fd8bfa1bba7afc60f0e813d766f5844a9eb71a2c1aa4f3186d63cc27acc6e305250cf633c833c8fbb140c3ee46a387221a8c7abc7ef0f153a260998e88942b28541f880e101ba133c23d802e9eab04d40b24f5388e63a8209cc0c3027206da7a8c60f0fcd057e0f0815e9e9f098c2d54f4d9bee0c527a5c68d09a93d2623984d49e8f050c1894f45808a03227a1c73910393d0627784309e7f135c7824f3d89e2122a25dc17509753cee0e981e102c13ce602f82309e6f1cdc3bb4f358ab208c2799cf1507213cc637b83909e5f158c1df4f2d83b603f2795c16f09ba3ca633b84ba9e4f022c73b4f258a763c8e7198e3f0b693c860f98135036d3c7e1fa80a89e3b0fc42234f1b830e1a342694f1983de3c5e37e83909e2b1ca43c74f1380860862788c3e5085d3c2631186b29e0f05940a183309e0b09ec2184f038a7e164a77ec0431d6d3be6749808c9dab170414247358e6a1cea769c5591d913b2e33b84b89d8b07840b34ebb80923ade2a082189d27016c02e81e89d1304c401747158e1e1c52741c1cd0fa939ee2e384489cbb135c24a4e5983e63c1205bc0b7005d39360f98f069c93171c2f14e1d875612a2414c11b0c060afa413c3851e0520961028ed28d7b011435e4823840a3c22410c2051da9207e1c18eba902b0814765481384023a0a287c5350a1d203e1028ef8901b0e0477e441988361062404c67f1c99200e1bf8eb68ffb0e1476247f786f23a223fac1fb1d251f3e2cf8e7a8f9b13ec72c47c3807a38723c9c1fb1c911ade1ce8e5c87531bfc35b42ab84020aaa107c1fb041d0e4e1bc839284b707fc12d425d83fe097212cc1ff04b10e8e1ca83a286fb0e541d442ff86fa0bfa113c1fd044d08960fe8224850b0dfc14243ef872e0fba17dc37d05f50ce61bd8338842b07ec10a425783fe095a10bc1fb042d0ac610082b0855b0804156438f86f20e3a1c6c37907190e2e1bc838a88df0e6423743a5872a0e921d3c395074d11ae1cc846a88e30e64238446d873211b225dc4fb09751e463c987908f0b1e4c3c247798f261de23b0c7930ec107363e781cc8e6f1f3c39b47a18f9e1e823c3c7cf0f851ca63e7872880231e1c00847498f0e1d22392c7870e491c763c3871c8ed31e1c3b4470f8f9a1c3a3e5c7cd0f951ef63e687bc8e471f3439140598fea01623f9c7f50fe51d763fa875c8edb20243b647ef902a204a3e0c8150f811df640a877c8fa320843e8471190421c423bdc8210ef51dbe410876e8fb31fbc3fe47c98fde1f223ddc7ef0f751f1e40187c68f4f200c3d3479f90061e7a390c8030e411ee640787b88f4b203c3d2473d901a1cf2383c80d0e0d1eb640687ac8d9f209436747d790521b3a3eac8270d9d1f4e41186ce8fa3207c36745f18fee17c22a8c7d90aa1144e3e985128e7b1f44289473b8fae144a38ac7d50a25073639e81cc8e231cec0e640598e2a0162008c71100211c3e38780108e0f1c1c0084f0f8862102a717c1fb0a7238ba19dc37b06750cf61bd833c897b13ec25e44b989f612e221cc4ff0871379622c8de487db0e5c1f64ee787023b9a706c5011c193b261028ec89d43140c7504ed1840e3b42760c3811d8139b62b18e6c9d37167c74d4e69873a39a2735c39d1cd539c63018e709cab0e7472a4e338a7638ca710c2091c4139461bd8e509cbf0e7472f4e47872a391a729c5011ca538261c08e089c0315047004293870a0a4a10cc2030431112e282844a899b1404266440d873a1032203c39d080d10161ce8404931708244c544458a0a1112221c5050885112628284488623)) (q (ReplayFast.packedGroup 6 0x179c39e43ef96862d242998005042608ec12281fb0836166c1cb80ab0dd21b5c2f183ef08562c542f38b530ada15ac5444b538a6638da58ac48502b62c521f7c53316a6411c21a87e50f2a0fba71ec2a315b3122456b400785462b5c5a48485168614cc59687db16660e5c20d8f0d169e179c13b8271163a2bfc34b8ebe800b2cb401d8b4908362b9c2cd8007000a2d0c29984850fb62ccc7868b4f0bce38d434b82771639288e29b8e3c91ab14dc10942a3a1920a8c24a454b8a0614142a6854b15963bcc56c47db8a0614142a6854b0a272bd41f4cef3164d0a8e59e90c916861b5c28186e50a0a19a45968b4f166e191c15187db15ea144c25b83e916660f0c1e590a9164e14841dc451395ea079428186e50a0223542458e71160e0c5c0ad8a2305e62c4a1f4c54d03fa191c29a8397096e2ccc85483e90bca1464289860f0af208ec3f047db969e2cdc3238535072e140c28085051de62c9c2a587db096e2ccc1cf8e7121522c1c1f485e50a32080439e87f90c260b4c3f0cf1315cd1f6e0f285030dca140446a848b1ce242a4290815b06263b22151cb43169e2cdc3238093072e1b9436b86690a06141455b803307ae0a8c57a8ef307be29ca151cb3707ae2d3c32385350a0614040fe854d0482014c2bc87db0fc21d2c38387d91f7a122c1cf8e7121522c1c2f282a30c252d4e281850515f23bcc5a943e98a0a0fa454a50a98a06140485450cf9e1a2baa864d0c915ad43362fc90cb821e0afa864c487015614042178b33165a2cf425b841914fd1f4e40387d2a18f109473543a780ae153c1d350c5950e13cc4ad50c38a0614042828407080a0094860c527090142fe13b86b8a17b122435a50bb8a02141485cc0a70b52103285bc5f9057d42d613d81b6a167140c28090a68fff1ffc30a50b183ca075c0b050af8dfa0e32856cf570d4101fe38c807ea15712b44db50a982221202853c39f1ce1429603083baa1471a340c383548d471bdc33b86a2a1430d6c16a8e509e5f01ac797509f8e0619c2339c7010ce5427608085e905aa049c740ce8105613cb60e78f2c844b015c112509b8ab241f284cc2870461425e3be833aa12b425416982d516d142565b682e916f1385620d80930b363852849c557077942463818669211f1b8c2f14e379c6e4212846c647095d422e2908232a11316a420550879ebe084a842c4210bb616c2841c17d09a9420628685b0a08f166c2ed9046a0ff0cfc15f43ef8126166c1f7507d860208ca7dec54d1f790fbe20d83eea0f70c0415e4e919d2238ca83cc01d081141de1dc83c100c20f8a83ac03b006e2d82839c26503060d3a815c10905960ac481582168a1700f419a810104b61d5470387670e7e0ac4285821695732bc41c1823b04720cc40ad8665157141a610b81011d212ace5718ab316062b4c168803d20d2085c29d8b44a0d32c0c569810105a2417601e8e90a0571d8c39f47119e621c443c44f7d83de3df24ecc00b0561202e3c8880a938b27144ec821d12e91da6212902a8e770ac43b4873aa0a71bec1c950498e0e1caa559cab315c609e455f4ab3853e2acc29e9056a04b148428c85929c3f005c01280c895674104812829f15e22afc5978ad3007a412470f9053042a08e4559505382063a42559c0f91565412617490569c3f2d1470f827b1631387e01e9025165e0e041c182170e7e1d1c3a287431c0e1ccc3ec8e271c4a2d2c2fc82c1002e009470f818b0326032459c840f084a2ca474d827515f53a6e2ce85b506ca3a6a712c5e71c4941061c083831f5d40e614d85909c7f38fc2d84b23870a0a72578d05d15e2414c8208af120722c8c8348537048e0f3c8245071812a167c837c43507dd4176834905d15e141b605f829ca083410459f506b8e4638ea000c33500013d46299854b078e176c2bb8f510b6141a657190410dd61b6413c85e315e240141c28e650539419e0818126a0cb0cd457d506381ce0322830c09101262bec8278b28a0bf39e40b0505d806e414a82dc383066141662938624a0170e0c805505787020e0c5a590211605415604880aea0a740145595051806e40f2827c381070a41362d480a704dd412e38e807ca093015481e471b8e8e1c6c03e5047882616c2822cf5f0aed410e2ce873ca08340dc578503f8b3e0fba813c53505aa409a81ec07d0e331c643a082129c2f04041688e16a04f17a4813503b9bc6299c2288908a0730e0c1c2856300d608d281bc383070a3ae281ac58b0cd140ce00e80c89c2b1cfc3a387430f2a1c8c7138e1507dd40c67bc8198a05f1c8c058502d8a960e8a815c4bf1ca940a603083bea04f191c309502587020e0c6fdc11b0c060b02000c0010006096c6fd82b0a047049c3ff8612a04317e415d501f812202c280ec3351d5b167475647218e421d0a80dc6471411385e0938e170f25406601e81271c2e085280bc557077d40562f7810908dd404e1c0838305760ae428c9011802e0862805d00b0661403e09387310e8a085a806c53d0bd2200630988010e92085a805c6d90dce19a2804c043200f150c10c500587060e14801c05f045940061b487f69f67074c0ed8fb29fff3ffc4f4835f13c53ffe1b18369144d3ff63c887d69ff729c45338457121117f630085fc841f00f41074ff9815a07b40cd4ff78c36188c757464f8c5212b43274ff583b2) (ReplayFast.packedGroup 6 0x359a8bad07707b540d636a86e3206945ce2a98590a2e307bc1b3838ea2d7148429385d49e8706647a18eb2904b1bac36e86e90dc63b8c4128207041245aa0a5c3130622052c118516f8dba1b5427786b2a2d745ac18b516d88ea129a8b5c1d906ad45a627881bca2cf08141048310a2cb154c2c74f979e620d940b68f96a2c7154c2c651618756453a864c5cf2191457e297915d873e0e6c251515b84120e7c301852ea2b3050c1978ebca2af19ec0ba84b8a2ab14ec10951538c0612428a8cdf909511b0614f86048cb311d475046558cb21b0432a514f88ea128a8a6c17d036d452e07281e8a29313540ec84aaa28f19dc0b786a11e8606628a2c4f10861450e2a18dd8a283274422889d2a27f009400f80e4a27b053c18b513b82b60f8a88cc6d50dc619a25b9cb73223144e60ec83169d573aac5e4513788a6294203fc03700fd37a66f48c14a26b14fc5e75133829e0c52702c7e50fda381c3a48e05042508962a78224a22b045c88a513183de0dac3fb47c18f821e2a84ac4f11e412dce105909516e60b445d7512f807a084a870d11b00d6174c870512d80ce08ca895c2d5186944a64148316a24f442c669512588ee00ba891c4e90d654486666911f87a62dfa88ec18706ad446e0358230a23342545c55117871e202c32b511586820afa329c6f30c16194a889c155095100d601a8b7ea2230454240510f87b201848494e5f884a397a886c60b065235d2665cccb08362fba885c42117dd41268248128a213044c15e510780c20ef2882c5e902020ac2881c117057942160bb811c8d7b081435e502b8bde40aa748c03b1d21142e166850a8eef13f43bb4f7784123dda401c1f1100538961738e24a00b14cc8424e17807a385a05bc1d1016d2056802881490270b5440950d9822e4362823c03b04253f8e01e90468ce70e043394f0989de3c2272bc37f1cad3ef61208fbc9e630d947f148ab83de3cc23e7c1ff0f9d1f0e0fd87c2912b047c47248519156440c44a835d10a1440e1af836b108d22ae44688ab06ca2122880c3c7199143fe048859d04b143f625f840aa1f70fd487cc0dd08893eb63208faca1ef154c2aa86eea133156484c50ef89ce43ba87ac62b05f943ce12f90a2a1df11cc87850e5a1de29b27fdd0e51ff543c60be84d0a1df245422a8a90a1db1b8c36e86051dc5219e2ba856f10cd43ae03483baa1d32f241e48daea1cf07640e881b6a1cb439422a845f152543964888453122d438e2d0840ca1c3156c1de50df80ca07a26f1cde3121e115453d50dda1ba245c22c890ea1bb117c22d8a829ccf294422a8a428873034c2e0843890070e2c7338802a1b7436c86e83c7179543765e290db87aa0f246d847199e1a39e42a0900a80ef1c6403b50d983be077486bc5fd057d435627e8a9c93af275c0668918a1a70d6c1ae8938a1a30a8417750c98b9614ba861c6dd0e99405605284c70815403e36a86dd0d653e8e37f86689ce314047d14adf85d20b5456f4b09892e40524dcc10302022c221e5c5030a020cfe2fb848084bb07940eb89b9023e05844dc85030a020cfc59985f7090209748048ae684bb03fc29b803d04ba403a19fc9b920122b9c12e833f020600f47488b48867f2bd402f8ac3067e0f2c73849b9966e144c56583a10ace239456b8ae7090e2ccc24b90c313720f7a861c50314d526e659b86d70a061b942b3815b0ce22c4c3268245137142ee2fc8624a08f0b7410a4b178a862be602382188b3f167c56f82e31601167e16882cd15c10f2e28983a11c850cfe01f8ac284bb1b5c372856705d20b74168825d15f22c5c58683010cd20cc212ec2d105ba0b8c28985010a0a2cdc1e58af5163a2c4c583805f060241f485985f9057a0aec116851f16660094199833f04fe103457f8b2d012a167c12e83310eae19143de84b2a08b097c7ef45138a0614142894a23806e288a821c301066140f627881b69d7f00fc738c0f90119390e2b383da9c7b12042484e3786020af400f907c96a700f40934b1580a640f2558c23b048e2ac2577c0531c852b3e2808505013a1032472c27911c92b2e1e58b3691cb001456145e583fe14cc821456d857a0d5a2a5c10f057e146410c439784ee2b42002cad7072e2b9c5a18b490a66001485d854b090a15b457f87db166607fc2ce83991c6d15b62428b330bce15ae2448b4e8a9742ec57f8b430ad61794854856d0a9515ae2b58b430dbe1b5c3728f0d0d6619a42ce81ff0a661f6c59e8b4f08461a544728e348adb16740ff853316661f6c59e839908461a542f38e348ad72d0c2a58647166d152e7868b4e87df09dc590439796920e5c5a183ef0ad62b6c1cc854b0b3a00ec29b81fb210a38dc3f287ed0bca17bc7038749159a3ab41098333048a08ec15d8acf06022b2a2b5c3970b3a0244002803b168614dc37486d72186103c2b543ef872e00142b685010a0a101428f8407003a2d0c2ce853715de0fbc3a14aef8b3a00ec29b82131446091411d908501221f94703825904fe08c4558815b15dd15b61cb840f0b3a024401d8b430a6e1ba436b856b8bc642143f287eb1c0e1c8c12c905504fe039c14e43ef9c4e42121cbc005054742ec57f4007a08a084a002c2a315ae001c5968e3d15ce1b9436b86691692166c0028b430a6612140fd839714460fbc55b4397872e1cfc5998b4f0fb6))) (q (q (ReplayFast.packedGroup 6 0x492a926c5850afe14ba922d24505d20b4c62e524b8ac60ef2924c63d0951491e1cf84771de1491661e82d51949490e28f85170b2549062fe82ba900314f4400477785421dda91fc5ff0bf61bba91ec5f50be61bba91dc58b0bc5466646688cb00de466276ac0d31da948e631986310a5d48de197881ea46b18d433452338c6a48c61d58e1d03c21122917c58b213d48b62c185891cc148ae37f86b2a4530eac7e5512b97be0b545f44c97a256325a913c027081548960b485aea447127c03483bea44318d42544fa986363ea290fc55f0ddd28ce7ff8a3292ff15bc4bf521d840a0a4a00cc019004202327accf59062d0cfe24a833f09190eee03283baa43707c41c85219a15a0e42519ca4706b628ca799c1f11e6603ba90bd20f0885485609a81b8a427023402d8061089148461dc920f877e01943a6520d80c202328e2c3730d751dc62d284048387070c0e0877085fb1e343c487730ef6471417e520b8da21b6c33652098c3e481e27986baa40b16042c38e60a253053c7d68e1b143a44a28f0c61f1f45475e2c2857f1cc146be00e840a8257050c18b412584ba2d0a001c12b000604928d2c55707b216426acc103020235628b6c35f123d453e490899f06ca2632899d1d7235d446e8f08d809c4b14e471250e18c7245b27c4c6f923493dbe31c914e8cb318e432c4c938c8244ca50ec56322351cee27d8f888403080439d4a15870a3dba508c1391429261e4c38a1d1422293250ec321065a2872508c325142128666498a0f94320c941968a0e8abb15748704c219936269a50cca190642291220ac4150842104c61052039b06108460a4d79882635e2900c03b1ecd47fe126874f0f1936fe2d08404882b30ac20a8dbea13b0cd484e51fd82aa07a28fdc5530ba947e63ac8e569bcb0eac7d6444d9bca113454151f788b226f2226cde5089a2a4a8fac55b0876441a81fc05f23e1374605284cb031134966878cbd0476366268dcc3d189208ec63d4ccf97fe2fbc11d8c289733346c667823b1ba12e165c28b99048e08e46924ea781a6395a688c55d045d2ef66888bbd047232fa699cd05176208e46574c93932a26a41918984985f154c2a0859097b3166c2ce8d32930f26bc4cb8323130d2ede2a0916497372e6c65c8bd917112e6e5db8bd9046e2e6a5dbcbb70472342a5ecc243047a324a5ebc421082630ba5cbce391d4e43fa5c7cb8f1a4e339411c8bd8971f2e3c5c4823b17352e3e1238b8e812b025481f4b85972e2e1411d8bd69a132fcc11c8c0299c3090c11c8d0c991f08f464a471580ae1c525b2cb5d04762d925dacbf304822f9a5cccce10482323a5c7cc93048233925c3c3af07b92dee6848b8f170e2dd411f8b7a971f2e3c122823717312e3e5c78bb49a133424124823d04863242684cd09190e090465b4d09848e08e468451f38a6e14ec6ea51f18aba08c25c7c23b171d47be2748188974f179c2f48ba697433344645824116fd2e365d0823b171947b68f68bbf16fa08ec5c851eda3da330c1208c88a3db08e41238d12a3c70d748f14de19bc2297a855c8bd08b2235a64dd0ab137d2a262ba85731511321664d8241048e321264dcc9b047233ca8f5cbbb07aa36628f4cdf502cd479e01e8b6e9ecf16740488f67015d479652b8a4908b2290a8f1c16d1ef947861e38d768cab1bec32a83929bc337845385137948644dc52b51df8dfa0e4a8eec7f30bb9476e0e881e101f947661cd83dca3af475c1af836b1281475e51f835d12d5475605f842aa3a7046c24851d184be05ec1b78354a39f19dc0b784dd09713efe7df84f6a39b2a9c54a845314e546ae0c091aaa2070d548818350a39705b426b8ff909de29228e4c37309d9457e32c915e8ee31dc487a478586f618ac18f82a10fae1de43c291c7a1ea47160e3833a9b771394359441982fa3c8220bc4171b7610642118dbea3870d8c5144655901619523bec77d1e6146de02b8226a12f0dcc36e86d509ea1ae23b8d0970ee1400637d91b693a7033c06689d29fb300fc0644f4386da3d0a6a4c451152523ee30586f303e20ca4800880b1fb123be6328d4905a232ba473c8ef06d20dac47348ef91de0d9c47d4e3d89c638f2733ce6712054586371916121914706088848aa37f20a4866848ca37b006401380c8a3770ebc0365033802640ca8a4c6dd0dc645228dcc2a11f2d46de3798a5aa2ab00ec8aa4a2d86c228b2513c361144d46d613280a8a36742dc4148490a3631bec1c751af929a28ac1b28a5aa35b156c1e051ab88f61352620cc4105aa32aa8d4c5f90579469e06c8444a34b1bec52b4c6185a631828d1c44f12bd445e37d9116a343035c036407b806e01ea8cfc477094d46762d1826ea337156c1dc4d4f859a353a8aecd7518ca0b546a45151a2ba45424a3c35b06ce0da44a351778bf245da8cccfc102c1465e7d282a1145546568ca88dc94ef1bec37e8a76a32b233425688b4a327295c528844f1491464645f88c5089a22d28c7c4df09ba29fa886c369221946360f7836722e23de40ca4f7b83de0d9c7bd917092df0d9c1b4896ea3170d5c1ba51898b4210228c3c5f91d29461604c809703d1460e009801501c9460608b8341057145fe03283bca2fb0a847d25113a20e444a8bdc39f091545e68ad848aa2ef456c2485125873e44927a1c67709ba05bc7a14d6785a2) (ReplayFast.packedGroup 6 0x8d427e8a6b0f7e0fc426789d515ab155c81487b0899f13f426747bf89fa1efc5354a21846a13f45108a6b15aa0fc43dfc7bf14f92b5627e8a2114d608d40578ad509aa076c572874c95ab08d426684fd144229ac36e874d01b2244c22d8ad49c2b07640f090c309a92d4636e843b1fea129a510c14513aa2cd41da80af094e18d42c9450d83b610f426a4235815e13fc27d84fd046a2a645488b350a1a0ed45368e2516a2385425380d90da618d448a845f1441389611a8b1a9c2b13ec11a84fd153213fc5488b350a1a29b41da88d111a602bc3a68b51094e1b4c31c86350a5e0fcc53f8459144328845504b5189f613f40a28a98966b129425181e10dc6112258dc4fb09fa2a643718ea095e7489c2974a218b26178a4eac215168111d62e391d70ddd08d627f84fb09fa2a64548823514da27541db847501b2037421e891508b629fc51080c50855288627d88d109fa449454c447589f608d4536847514fe116422d8aa10536245223ac4ff09f62a44510874d09fa2a644ea83b511a20e7c05783f308ea14ba510c4fb09fa2a6446884ff15220e7c0578a2093ab13ec11a8a6d11a213fc54884fd15320e7c05789d50892288623a90c893ab13ec46884ff152213f454c80af03c2036492484a9122a1b8c31c845b088614bc1f98a7e846b13ec46884ff152213f454c839f015e14347d68fcb144227548b0844903c203849248235137608745794b11a4923874371863908862c161f9852e899f110c8d385c71226117c54d44cd899a133c36e8f9a95fb061c7a54ae589fa232c27f8a8f09f62a6446686dd0b8e432454d847908b2133456ac4e314f91f2e8a484428f931a14344852e8f8f171c3a647bf88b2116c54d87bd8536244a3ddc91308ba2a6a3d7c0d908911ea6371843b09551e7e85588b28f2f155431c852e895f155c2c94471850e2872235c3c707a22d4210acb4d042a13f459a8b3107a2191c23584ae842b2d345a385db09fe2cd41e88471168e2cd41e88b4d015e10742108b3b1582121456a821515f22b92235d26308d51da63dc87fa8a1b13fc27d84fd15320eac54842158a6a00f4174850d0f6e1efc3dc87090e921fec816925f042a409c5928b1104761e7a238c4610f521eec28644678e06178a231c70324690fb62e39212874710f48bf40af8a2e2d341d183ed081e2d1c210841315822cac04e8769166211ac3da87ad0e921fe471280af1682150457287c315aa011406480f904f62ad47188b1a815f2d341d183ed168e1084560851708262cac3b48b31081e027423587ad0ff238943d787a5015e13fc2b385db0a8a119c023906287db0e8c5a680af09fe2d1c23883ed0f461f9423184610bb62d042a08ae50f2e10943de479787da1fe43f2872b0f2e1ef6595859b04f61fa458d479781ce145c04e87691662389470a80c887db145c3ca87ad07da2cac3b4879688e32b045a38b4d015e146427f847108c61eac39287490f7a1504572803b1c661f0c82a8e2f05a62b5457e8b1b160a043c83f47bd969a02bc27f847108c61ea43dd8b410a1a2cd23cbc46b1661143627e908c88e32d1c5a680af09fe13f42388b410bb611843d487bb211a2cd2238c54115ca03ac55a84711c661f0c16f926915a911c659a80af09fa1d1c3de84b087472d3459d926b16822d1c20e9271158210c43e58b47015e107434a853109fe16d428683a30f92118a1d1c41d09fe13f40758ab514be0f6459283a308e21f1c3cb5271969a2cec5a3841d0d2a14c413a8afd0b3a16d43e5c7eb0f9611c2935cb4d24d649be59d926d883a2d1a935cb3b015e2d1c27f85db08c21f263d487c908e102be057926796820f4459a40f7807e395421e809d098e07a407b80c8815f0f0c28e851b0a2e14545568b47015e103c210841d08262b0459d8b2b013a1da472f8e55166211ac3d687f91c4a2cd41e983c5156a2c9401f843d00c240a4064802f1bf203dc7384e25835e06cc56a8e2516353856018804515aa0ba4833446b8bce13ec27e846a815f02bc270cb25078a2cd2238c4fb09c102be2a08ae5015e2cc42388ad524ba1ed43a487c288e302bc59884710f632ad41e98b348f3f2c147368af288e3179c5a3854115ca2ab428e851b09f613e427e910f00c2010470a8ac124ce00bc07f810d08e21ec43cf83ed165610f47115267a21e2ab427c80dd24cd499604e802e9c2b179c27d84fd24d61cfc3d6846a815f2d1c2a08ae5155a147428d853109f22cd41e98ab5221e01849328ad500820444017808f01ba499c560803b24d638543a3874316561c8c71380a7015e2bf422f8e2ca4d738cc16f926982b62c42933c0991c4549962a08ae50f862d1c27d874724ca1f2c2708b3aa4cb1504572803d05d20f0c5a38b350a2a0f4c55a9029221e2ab428c85170a621cfc3a387450e861e5439187d91c4e0fb4595843d0ed22b0493286971636499c400864b1d222c440808b05222a05743ee5267968e14c428885b108be41541398afca4cb18542888f2289c31a5427052638f5a1eda930c097013a1d321f6c4ff09f6166c1f6502d89fe13f4816525f848a3f8a92ec4fb09fa040c236525b822200ba92cc6351d41495e2f782aea38b13d48e24ebd81023af292ac6970a7216ba929c45714014946021805f011940ee81d8a5ea49f0e0c31b86eea113029c844524b80d6)) (q (ReplayFast.packedGroup 6 0x13ac274895f152e29441b59218846b020c05784ff09f62a4430386c903960714361823514f6109c21584eb09ae13a4055895f152e100c1ac8365075628e2201cf990d410856041853f0a2a02bc27f8a6708d6441c55a40af815e1b4c2018f53042910ee4b3845f11d5100e10a80af08f213f453e926f087e13f446588cd042a10ec05786d50da2020c241840307fa14bc2508ad514d5128605786d509fa0eb422483db01b216043dd443f842a02bc04186c9039613f429f843f14d60f8c23c8a7d24de49b43558a9f0c42139c54e8a0312c60db4759881b0e6e022c7fc891288f3138c7cf445986d611e210ac4fb015e116410a8a6d087e234427e8a990c8a1b4c7d583b522be490c933421589f613f410a8a9888b302bc250843b0daa13ec46988d115461c0c9198aa114da10fc22c845f14fe245406c8a3b160a1d32255c4851d41128627d84fd153111e63508f57236110ee21d80830bee02bc36984fb09fa3a8454c443b810617dc05786d50da2100c1f8843b1fda134487881d90106186c27e90e1153e29f44b18a0309be0db41ba8b1e887702bc36886d5010617dc20183f109ae1aac27386190cb21b240e581c509fa2a7c53e896314062a741b68eb310361cdc816819a8807110c286874c815f020c34e80af0bee17cc201843b1c2a129a21dc0830bee13e458d84ce8807020c05785f70d3a13e4267843b16690eae13a90a2815f12ac201869d010602bc29f843f075608d47bf84e314bd0eae04180af0a7e392421f851d0a2e145425584030d3a13e425f84c7098a0fc459a84790a1a0eac3668a5f14e21b9c250845d03d207dc48440af8d3a12ac266840309f202bc23984e3166a0eac3cf44cd873e0e741cd87ca815f43240578e2f0f9214bc1fe874d03ce3dbc37744ab88061a7404184fb09f2234c4688483166a0eac1da8a6d24ce10fc864852f095618d492144ab894e07840f1874d0b4a1bba201c69d010613ec27c840311a6234425584cd07560ed421d8a6d099e10fc29783f30f5110fe21f8082899b1a7404184cd0bee2cd2266c69d080613ec26684ab11a2234c864844903c2036448a87bd14da116c53f83f31c491ef627d840311a6234434e84cd219211240f08b110f5349bc53f44cd810613ec29f846b07b629b2255c40309f608d42138a7e88071a742018473099910fe29f926688071a741f8840303b610fc7d384aa88070fc41fe869d010628ec20186db0dba17d422483ab0d9a1e7e3cf829b16a11b361ce80830a5e14fc59586cc88070fc434e808308e613440ec87a908920eac201853f24de1b369338a5e88071a7493784028d3b1a7427e84fb1532165c27e869d24de29f234ec4fd09f62a6427284e7153e258c34e836b14a51a7604184fd09f62a6427284e70d3a258c2718a7d153e135c30386c903961b0c350881b0e6e3fe43de469d89fa13ec54c84e314fa139454f808309ae232c46686070d921b0c54d85ad0d3a20643f9823507fa26dc36690d50c32188491c90c916551b3636686c30ae21772816c421168d3fd60c3868d06a5207640e879107212b562708ad524cd3f562ab90289f3718d470e4f978a7e178a55acab516813e4640586509edf1b6c24e850c895703640f381e109f21bbc255839b076a10f41d5808316a21f2429f82350bc63d2e86e8a5e895712ac264844296a322f4459845b106d2d363f28e2c956b0f5455a4b3b91e611744de4b2b89f249b455686ef098a2cea51dc5cf076a1122235c46b16811b062128e54899f48f42fb86c0880711241da874d07fa0fc41ce808309f2133c45e852f08061b062f981e3094d133e1ce85f7117a14ba11ac235168d11e63718b511669100e3e486ef0e9a18e41fe852e846b104c59542158daa1b4c91840af8a4214941da8e2e8107100c2678235015e13f410a808307360eac1d783ad11961f2424584910a1a135c27284e7023e2a7c4b1847907fe13f44658fc088f313f446581c515fa1d3451d86e321921b047cb4083842a100c11a808307fe43e2041c235015e133c20183dd09fa2cd446688cb09222d34342848b09c629f40208479089239ec3718a9b0c0a11740878083122511e627e88cb119a11e25a6d0c9088611241ff847981c23f0210ac403099e08d405784f909fa0e7c10a83dd08e6232c23d84792192110c22483ff099612fc0e981e71f16125210ac39f0806133c11a8215015e13f41d583af075a232c23c90c90a5e0ff43a681d303c203745a083d923322ad2510c3ab1f2a1b8c2214181830200ba201ca21099e08d40578b4d07c60f742ab8402943f1174549440389fe230c46287c909fa2a3c0e28f9108e6122c24890ef143e135c272811f12be2a5c2018afd14723e5c1508a00880713fc2728a97118623143e484fd151e43bc4af811f09c6135c7c88a1f08e607142db84c7080610242938f4b002e280415e8357237228e27a5c4ff118a230c27e8a8f1bf2129c31a8a010c162a52201c4ff1186231427e8a8f080638c632c852e944313fc46288c309fa2a3c2678235042a02bc2398491008227541ec8b4093ab11cc7b78fd5094a1b6c31e81d91bf214bc20184d4899f13fc2678a6709c228842ab89d4944313fc2678a67220e1ec2267c235144211cc2674e2fa192110c22483fd03c23896924852e95cb1c0c37780190f911efe2e39172899f) (ReplayFast.packedGroup 6 0x46c70d47d9813e02842d547cb8c6a467a3dec6e30daa19c2200c0dd08011eee8f98cd30a66334230ec6170c3a14ba3d8ccdb0c92337a3d4c38501b602940f447a588ee12423d1c42117fd0dde1bb8c288f3f0f0428f840c856314441584785882636f23bcc4bf09ed1dd627b84bf09211dbe8d584f68ed730fc1668ca88ecf114452843b187360ec4718475588a226ca396d14111e91c6665b864719751c5619a89d904b51006200874c8dd3171c8d646cd8c6a129a364c25f05251b1e19289da88eb1bfc23a46c39e5e3f2a34ec1432259194e320913c8c430bd466a45f784ce17c634583568bdb0d8c1508fb11fba3e920fec1fd1de517ae13882928bbb007400a808c8b1b1694262840a8aef413413983528a93148428c858c8a1b13143b840118732015424b80110f6a11ba284c2d305ca0ba462d44ff89fe0b441718d5489ff31c41658c6289c318dc91b44cf86ba3c621dbc5c7076e1122266ce990c4912c62818f628943125487e849088ff179c081902288d70a3411844598082496a211c6f702de13747be405986c601621fcc6dd0dd21b5487b8e5a870f0e1c61641078eda041a1d5c41f083a30aa1c4c10924ad0e1e2108dd886ef10846ea43398dc640fc18a42fd9b320f1c6c742f7840e080c13e42f584164914157cd6105a231fa156c5371b010aae2108c2485532f5c6e642838a3e145c2c742238a46146c2c742218a4a14742c7421f840e48720fece1b1be506367d68a1d1925041e19483690c160bba082cf710369003e0828ae315e20e041c18385020e003c0c68b19059627120c6c00f020e0414571827304f62bec55f8b451d5a381c39f8e3322aa0b4416982c515a62d2c55c8b0e801f041c0828ae30702063455f803b001e0b4416982cb058a2b4c5a58b19161e2ae41398afb168a14ec8aa87470e861c8c713821f06ea1a4435881fd0395087e5a2827315f60414571803b031606c480f81fd88462ce20c6c27504f60eaa007c107020a2b8c1c08385001e0cd457d904d04ea2ca45a28abf0b36106c29d8e3320c23c8c3a38365205d003e0078af1020a2b8c0fe8b1904e609ec57d8abf168a41847198e870e7e0634111821d10aa1c1a0c6c10515c609ec55f8b451c661cfc1398afb1d0e418457881fd070621c4383821f12e5003e1c2838315e204145718107031a07f400782a50552270c1418b1904e609ec57d8abf168a095429d8e330e7e1cf411089728507041c0848b2f07060a944ed86e10db20d641af89e1090e1ad20c6c107020a2b8c5788383031a2d2c1418b0f046e0bcc4b94283820e2b4c0828ae315e2416c3328b3f031f08ec70b418d820e2b4c080810515662b8c5568af107020ddc303853d0bd21f0c39f87470e8a1d0c70387630e661f6471382af05ee0bd4090818b0322063c0c68b1904e60dd457d8b450d220cdc2ce90ff244a184414182810df23a0a083c10515c60e041c18b0320ae37ec7d78b2f0fea2b4a082d01316060bf45568af107020ddc1c18339161e0bcc13c8abf04ee09c41fc8b19168a2bec50682c3203a0e1c1c4828305021d543b382ab055a041c08285ed0bd63a0a19cc71915a6404c581838103aa077413b827907f22c640da8abf059a064449842fd85fa404c58142fd867209dc58c871915a60e040ea81dd070a09e41fc82fd157d0ce619c901316060fe613b82710757419458c4339961e0e041c18385138e27241908970816300e40c880b0863f14ec71f915485fb06d40c8892e85f715342bb421582860e0c3778317069a43620e5c59d0b69071e0928494838707fc048870682e707f438a4171a152122a02cc31f054218ac33c86f30c160bf410a81c30ed6201440887f721a20bb432986510d3e00f40fd853305f61dfc798833b067207240e381cb02e205cc2ce90f50f0a1dd43bc8549075615d4123823b02461cac39687b90962228439e87070be2125c02c43ab807a084c3a3873302450bee30586790de60a8418f82150c562014328876b05da0bf40e187f70ee60bec11d899a83870c7c15081c2842b1dbc3bd91c6838b1a7c36385dc830b188430c852e81872d7c5b382d316b502be2ab83b8810702bc04184ff09fa2a3c061821512be0fe41d583b3076211ac88784ff09f62a4446288c30f9213f454786c9038a1b0c23988c51186181c7508635152a061426884d7091213940b28a97063211645284185830a3f0474f44798c6a3d4a235c0c3015e13fc27d8a91118a230c27e8a8f07f20eac1d887c9076611cc1f18ea10116022436986e31222060426884e314f6178c50f4181830a060221fc03f24c90eae27f80af07550fe627f80af07f20eae1d58a6687f302bc27f80c3118a230c27e8a8f09f62a441ee808913a90eae05787b124ce443c2704215815e13fc27d8a9109ce08521d2c145046b07cc0b04215815e13fc10a8431018e13fc0578215a4de29ea061cb47010614fc06185db1681030e11a80af09fe13ec5488083075649bc53d83f9086208541e188c5118613f45478a9308c21e8c3d287090f5a1f9c21f80c308d643c423f802f009a0ecc1d28b2488d71b4436e8f96887f13fc52884ff12be29ec21880ab0a1213f427f8a8f09f62a440e581c506d622ac3c78737032a11cc92e8b30875708d40418517015e13fc27d8a910c0e1b240e286c309ae397c560902d14f6)))) (q (q (q (ReplayFast.packedGroup 6 0x3012008c019041207e438880c302e6042400886950e4e302c602859d0c5d1c9e1e98726802308240fc80111826358c1e2872781d620d2008c03705a6376c6ee8c330022351a084c727021232aa393c69517ee3aa464f410997ea327466b8cd9006600460488109002105ce434883b00ea22e2061c20903f2030c393817316ee2e045c48b8b16ea0e542a7859d0d2a14e471a472784122eb45d7869511bd05ce01d82d3173a2f745d18bd117a6167429d8091072a153c08481728e2308243448b6317062f545d4803b05a62002344c7270d12348c618871119b91c9e6788c9918121c4611c80eb10591a262ce8ea917e23004317c23910ed14ae00c852b0c5e1a161e983c5178918be41a8897109622e445688af03da21fa295d0e91165146e1f9868f0bfe146a291c1e103a63bf482f451b86ea038c826827d084a122a23cc39d0b8e038406e81e70a0a146c73e858b0afe0efc22185a508150e7600d8479073a1a24342924d0a37171c233439d873a171c38181e70a0a1bbc319839e892707bc0f6890288f30e7423c84928a130824103868d06ad124e292839e87d707bc0f68830873f171c38180e1088648ec1df439d8b8e1c0c0f38505073a39f42f1439d87fa0fc42e3870301b21a14340868d06ea178c00d924d237a0bda1cdc01b03c20374070816708b2058a154c37902de1c42111c68306e23b620d9c2751f9d04e66ec8dc1083630b2016c4ef092500a661a8c5105a6315a011c3eb0e0d006e09c88a700360e7c01181b3109e122c24680290c0e047c43e88e106da00b441988d304461cdc40d88791145088e0cc88a2805b006c0d9802911c2008c427887d06da0e7c246811f0916181c295802d073a2bf444982bf1dda22241508f310efe1db4868831d10c906ce43e88cd11ba18a4011801b073e122c303884f232a2194451832b07361bec0f7836723621e344038e430ca100a600d8a3880470aa400dc8a7119a2afc00d81b309e62b8c54c401b957e008c451887d109e0d9c42780ab0052006c54a84ef09c6238421188d28047088c55f80230a36148c00d839b116a1644284808d21b514261cd80f921b5088e45388cd157e142446c822301560e6c1ce8865117620e4317884f03da0f740378457118a287c222886d1dde032c27080ef111247e4393462f95aa2bec27e839d073e06cc0d08b051112228c31786fd03e20c841c9878d0f121dcc3e88fa50cea0a7c841835311a619ec449450987362a8454788bb10722c4428488a7119a13f426b88bf15f623744368629019a28ec46284ef09e2138c2e088e1109e234c379867703da1cec3ea4b11914e233426b81f1117e28ec46284ef09e2138c06788e1109e21fc4694a8f917628ec5478838961f0dac2114805865e2012582c1af03522722569c1f3036a2b060ec8162957f2b4c55f8ac096070f446d84afb86f20dfc284886c95832b0445f4ad58b7616f44628a1f10d92afe1cd839f15f62afc20d8ad518452afe1cd839d073e2afa57dc39b073e371424b8db295c7238443e836911452b5624b8c1e95a7229c4664ac1873a10aa55fcdb7092e36b254cc39b073e364c24b8d8e9177022c8ec4883a062486a43fc3790e761e3c455419983de05bc0cc48798cee1bdc35042998532023242ec1df0ddd0c4631b831082732afc09c40959c060252421c17b069d12de7038b4c8273210c09c82a9873e12da09cc87d0272210c0d78ccd05520b8c63c42a98272210c0d98d9482730aa409c48438272210c154c39d0551210e207885d0052006c1cd839d0192022c8d39190827304e445f442982b6124209cc139199a0e7421484ef04f610ba214cf0510ba14ac28d839f0852189442144298a5600b443c848918f221f416882dd1ab610a46be4879873e2174421cdcf0922056c6be82df10f904e609c8d94896f04d42464139999a04e444184b710f213bc43f88429107220c45d887890ff21fc1b588a291770e742134883999a12de16b82e310ba35f40ad8c7888530cbc15e4139873a10a409c8db888530e7c6e14139999a04e421484f110f110a6171813518f104e61ce81391b9212dc21488ba90ef00dc29d8e3f042521761cd90e923b22afc5e48ccd10ee220c42e488f89221ac42464883848e2a646e54877873e370c1ce8db910ee14ac0168883057a356c16982d10542373c63c888f096e12246e44a998a36148c2c88593052e2a6255fc51b0036086255cc54f236d2ad636d86b4955b13bc21341b183621242550c58b07b510a60638428953318dc7779236952b0a6c0644a3b87360e74506483394762382284c295106513fe28484fe91630c24119488f873a0e7c4478afd11612a465da82471a112a3e22888c49477213c26e88d290670a5c41948a787360e7c44dc145094920ce50f889b114e115c4194a398c3e45ea111c39b04460f6a50fc5d307360e74071844a941b171c221413982fa04e24f0c0e31bbd276e1728ca693b342dc41481171c19275631b83111dee052a231c58b08c527261978f82938f07cc7e849c59996334a4e1c1f3229925c692c88291dd9258e4b182e509fd258e4b18c43059e30da4b1c2cd05ce32b2497c36f1df523d618a855f8abe190481448a1830646d2438c0a50819132626484928c4349143104855a30a452a402c6371fd51fde22381fc8feb145c82c47f38ca6) (ReplayFast.packedGroup 6 0x65607091ba81a310c4275840c80e301c406884f30036065c03880d104aa22f429685250a3a14a438084ed15e60a040ca82811b4210746cf4197854a065a153c421181d036606c874c854b080c103872701a10a0644f82f706b621ea12ac73b01a1094e31a91e0832f20cc13f829c81a30344104820700e23b9c0cb8849111a0d8443a4197840e01c406882091dce065c423835b107d065e103807101a20824773835d032d07e63af875d039a0be436740d18502221c1f588330412081c0388ee71122094c400833704aa20ac348820303f20814431821d19f2322468a82a7054a0a8429d80d1172203e48de8837081e227c71a83210b7e200a068c53b106608740fc8247006e085c39f87430e0e1cf471380d100aa16fc31685af1cae1d842a84337906608145fe821d10c50a061f58209040e01c477388330406227c448884d0e1e20dc14d88d70b7a1bf4267878f0f2221ac2f788bd0412081432988cb09fa07bc10380711dce22440b6883306fe478c26b84db11a21a041d488db0c521f5c19b8cf90502137a387c89f109a17bc103820301ce46f413e45ef8412081432988cb09fa07bc10380711dce22440b68833040609f405580bf106e033426f878f24360e2c37d83190622236a26fc07110660dfc10482050e6e07340cd813b09bd16b62778f6889bf0c5c26b8f6887d70bdc26f884910ea0d841f544df85ee0fac1ad835d107d108e169900c87d7081c69b42f78412081c0388ee71121065e1b38872832b104c6cd407382fa139c7904071832e01c444f88df06be2242038c89f11be01c437b81950f1e1e2c39487ef00e6218c17b80ab109a031c05e8833106e22f406681f101de107410182051f0d0cf60f99214832b0824102838d0632219c43140738dee01c40cb883304fe080c102820700e609f40558863109a031c05e88bd053a20dc06681f12436116c3c788b30e5203bc03791ed0b16236c759887a80e719e44484071832e01c40b6889080e3237c038878f00e501c646f80710ef61e24039c8ab113d01c60cb818b10a2237c44f889111561e2c3f78f31067a20cc12982550cf207bc37b87290e6e080c0fc820707d6137c431882b117a16b434f827d084602ac05f85d7032a20dc08080cd01de01c4039870f0fd616c429d8dfe8b5b081443d82a10c16221c27088da884720cc13f8203040e41b413e43eb8dee05b4101820710d63df20cbc8df0846065c1048207069e05ec4248369107d065e4198209040e0d3c0bd842310ee21b4422821d032e081468f41978a120dac44e84dd06da081c101827d0972065c1f5829b017e22942d68898897308141038cee832f080c1028c8b0b3a080c103827d01560824102853b19f6142444e8209040e0d3c0b583510cea0ccc2f784b90f8a1ce40cb803d20d117be2f7800120552116440836b108921de42c836b1079108e419842310ee087443e44238412081c1a7817b10da14241018881110a108c422487d8412081c1a7817b0a12080c42c8861107a108e435842290ef0814687486d841208141038351069e1b6c89c486b815609f2433c3211dc2221a432c23d1919213e10482051dc1212e0a292209077187c337483390d60a5c41948398e0648ea41ac7010bc520ce419886b043e235c4618457106d20ce14a886a9063219c2b988e2905b080c10284bb95222d945ad43e78cf213641f384ba843f038c2e9821e900302ac17b47d58412081c1b88ee68f8713740cc477f89ba21e23bbc209040e0dbc421473b818e0bda393c0bd04f91c4668b8cc704722f0a284c1870a111a561f88f9c8d13173414946858036475c747462f85660d5a304c01b0c3e1b6c9168fa28a5706bc291c09d1e89146e53a895309ba29b223ac55f103d04462a68537047615e200cc2e90f8600f470c40118036038406e81e70a0a1c0c2e38011003214b491f923d1d12124200cc111003211d223cc6f7215a0e3223ac5c70e06178c00d85c701b203840f385050cbe39f42c5857f0b0a0efc22185a515e6493457288b3073f1a1487440198036044400885c70e0603640f085e30b1615fc1cf83f300324932088c01101b207847cd81110033006472c41118036078491083b5087a0cbc92c84690e0614140f385c70c6a1bbc7cd80110316036407080dd03a6076c2f18e890b0a030c7f987c9242600fc81e8415036a06dc1ac84d713f2431453f8a1b146a05d47d88f931d95004600d85c70e06036407080dd03ce07840e98505002218d492c8f9b244248fc21e84790a3611d40629213005e04447f9451b80323fcc242842688f3004428285c70e06079c92c923f0c6a036406e81d308f2146c45e847580361c0c28281e70b8e1bbc2f185850a46030c926847506ea169c13e451b83a6037406c801108f20784910843d082911e60648f45007e3fca1cec36912b905ce27b833e821309cc1ab40c380361a1c345924c8023006c1ce85c70e060cbc18c80d903ce032c28280110bc6197c23a867310f622441bd88d1109a232c443816f07d61dda008c5c70e06178c00d8479081e0e742e385d701c60cbc070822d01b2079c0ed80cb0c8a141473e86650b1615fc2c2839f077e0fcc291851b06661a1c9268ed10056082400c8481069e09ec295887b0022030c5d38baf0bde2f4a061c51102e6182406187270d11030e6198bf70c5e)) (q (ReplayFast.packedGroup 6 0x29ec27c85c114920d6c0f883290df63ff41c742858a0229fc33d850514f6140c53e81e50dca0a6c14a8a8313a229244d585bb01a60d6c37e83271f5242bc50d87890eb21dec1428fb71ca122d6208850514f622d4456c9d1052e22b245ac4110a0a29ec4fc85c1149226ac1ad83271006086c10e88b389c2286a457ca7b115b115c54148a996b20b4c58548a7882214045438a7f09ba256a452cb5705d22baa20fc41f15ba2b241698acc883f2b7c58682d115d905c60b884948823107c20848a39382182c4df489f8bce17a444ecb3321662c1a208c41d08222d5220fc5010a0a39ac20e841f15892266277861f1db9225e15f8316899313142644893818e06f2448cc4105d23182446c0a302ba47f2445ca1d1f5918562f485390d2e167430a87f91c0e1d8c38a488981ba038436746398c72052425248878a7e199485d488585d23162440c681224521f631a866c8e37288c01b871a90f7031c84a487783e63c8409a8ac0906f137441b486381da218a42fc0ed10bd21d6276816090e711ec098848c90df01a486f486d8b12160c211486b904a06da433cf071cb1217620585a50d7121460f98ecf0369213615f8c0c9093086c76385590249211e66382d519452116070802e907f08a47ac483989de1aea41bc16f1d961f04898483188ae23ca31cc4a31f5a18e415e482f852e4132416c5250ab2155c036802e9057161406187c903110d1e1a383748cd71a0435a457d8dc61b54335457b86e606f2283c57d0a0e15ea2adc55b243d187623e85f90239006e00d861c88b3006c22c41858036061221fc01b087d1f2600d87c88f2f006c3cb418180360602082c01b0209209600d8f70901f006c91648018036475a3f6c01b24711f5600d8f4c8f8b006c902477f803649323bec01b23d11dde00d8f748ec3006c864475f803620923adc01b21d91cf600d8ff68e73006c7f2472780363f9a390c01b1fd11c7e00d8e888d9f006c7e046bd80363aba05bc01b016d18be00d8f768c5b006c7c545ff8036203a2f7c01b1dc516f600d86bc8a5f006c73f452980363982284c01b1bed13b600d8df48973006c6fc402f803600ba211c01b0a5d105e8958bf686ff17fc260848083f3006c70985a7030903b6038862d04f603b40fc82f106fe0cc421184b90c3e062c038831906ea142444f860700e20d64013852903de0e2c3c6878b0ee61fbc09e85bd09da233c92c84831e1e10bc20b88c08b7b009c29488c924b2120c787842f082e29fa25cc84d0eee2242211c423054221ea211c209040a33ea1bfc1f905e203b419880ed00e209ec3168209040a0dfc25c8cfb0c8a080c1028c8b040a108c01d803717c2056c5ae44b983f203b4038827b0c5a08241018205040e32546818c051a5633d462784b902b638e45ce437f8c5a081469086450c5a08241028cfb0c5a080c1028c8b007a108a0fcc1f901da0cbc44341f991b603b419881f9106e03b439c889e864b0b4462243118b82200a0fcc2050412194c038827b0c5a080c073829b044207e418885ef105a2e3c29d803b0b3a14b4104851d040a10847b390550d221c9439186250fda1d1c8028e3319fe0b4c694431181da18b4104820502b6022c3938c4b19fa0b4443d41f98536088403880ed063209ec31683591066080c1028c91106215c445b88a50df60e343c487591daa3c9c46340ed81da080c316820503f2321c192831114120cb410482051dc22202188c0ed040618b410281f9190e0c94195884f111507e6076862d040a0c440fc8d07064b0c9419088a8862303b4038827b0c5a0824102820701ce0a6c11086cf048a300c67f8cf31a4e00ec21082c50a76085c390905483f3213c419882f01da222c038862d06b209fc29682090a3a0814440829d065a07c41c586fb19ee200c3c6886f0d9616e440382d31a1a19443128567106903b610282090622221c038827b0c5a08241018205040e03b40fc8c8719ee33b45fd8d0b00760dfc25cc71f0e46381c3a3862e86ff108482a41f98642227a076c73d00e209ec316820517fe20cc06680ed063a18b410284b91a3e1084041862d1066080c1028c8b0b3a0dfc01d853b1c663c9439f87470e86381c3918e271d5a407c2d8867902da16f437a8e570eb607e43be473d8c5a1b3e1028d068c5f3ab41508e328c5b227c367862f0c5a20dc39cc83304fe1ce414e473b8b8e20e239cc07106b20c640f8838b0f121dec3c787370f1a201c43d8205041201c40a184e1062e236c31386d30db61b8c37d85e30ace1944303860b11be1f541b984df0d66213444888d109ae4284775472791661ce446d462d8d9e08141048143062e1b8c313829b09c20884329862f063201c431683590042149439383bf0f5e473437d838d0f1a201c45985750cae1ce625688ca8e4f0084292808b1e4e0f041f0470f996208ec6c046cf90660874443462f9066087442788868c5b09ec0384201820217a410045ef840a081c10185cb990a2e345bb40d181a210aa2dfc58b0c6a427a2a8cbfb0476305a27ec1dd10b90bde28c82f689db0dac3bf44eb86b2258a1fcc6eb07f1137e3408dba899f378c81d444d82fe18ba1dbc0e1076d10060a08ebc87d7172c20043a9803609fc4198ef0866f0d848e542f99c7a125217bc52122ed0a9626e91468503138c5084255889a37820cbc53b1c09) (ReplayFast.packedGroup 6 0x125c2f3807d09661edc70387090f5a230c1be846f15ea151c0058301045e3ebc13f82870666095c57f407d853219141f7879b0e3a01f40d643ef8c8a0a6446181ada0862bd20c7c3cd000e2b9c0c783ef169d063e1e181ad1686063c59343ef8a7a2adc28983e9806e08e458a43cd83be001c248815b0531001e0038ae704ee00121e5d0870af106b61e1869a800f0f2c0d6803d04162d0c09287bb0fb608ec59b8b4907a2176c00343cb82222cf400286b109120a6444388a8800b00141e58ae705c62c721e5c1ad169e0f2c58e407d806e014c11c807c879700141728ae683bf044459e84690906121420f4005800a077c5834397800a2c1a0efc6df03be09c41aa8397169e0a162a18284872f0e5c1738b1c872f1d6456b429985322c4a142d011216d001600282cf059a0b2c0d68add15da0e5c44a41ad82222b6459e4005853e001416a81ad0b3e2c8408f9009216106b6002827705a22b9a002c29f035a2b5c00282851d762b9a1cbcebb15d90a1616981110ad62cf2002c00502222cf4244829f072e09ec1424397912a10420d6cad1035a0f345708ebb11c906b60d68ad085330a641cb8f0d04ee0f2c16382c315a10f2e14c83cb0a82086400b839704ee1b7c0ef827106aa42dc7868b0105b22b321cbc29907960fa417082db1d760e5a1f4c29907963aec56e82d907dd0f2e18c81e50532225445d438983ca075c0d6816285330a6418c86ec85e7381c7564299835a2b9c16f8b4e835b04442448b3c82e33bd411941118532044437281e502e222e4092821b062a2d0c45681ad15ae0bcc3ce8b370c9a28241628b06835b044437281e502e222e4092821b062a2d0c456823b0a6e3f8c16e90190e8e03fc39983cb137217e40d642f382e2044436b86e50ce106b65a980ff057a26e20b8c11103ca140c3728505035a0f0c14c81710e161c4c779910f03760c5402683e90f32121c7868ae705e6144c55b8237006e01f2179c7170ec6144c5838b3305e60b141c44799917e1e6413c8ae68f331c4c0dd81ad0a0a0134887829907862d3c7f78ab687d3135c281850107d11c4e0b88b268e1705c426b85030a020cfc00f8b270377140c28281c682e304440f281d702c622d40b890a90a4e2b3c45f4171966e05c40d684d7091a122c14c870b02222bd4102855903ca1b9438983130bf2108c08783a107ba08140dd84d700be010401783fb084d1c4e0d684d7091a122c14c870b1e1a2bd41e1879d1da62b9c5998b07156e2c2402a8243006e412c3da470b87861c2c59b88c316651c2e26b848b091a2cdc08886e503ca086c18a879d160e1e64385879b0e260bcc5848ab9046e433a1f4d0a70f3a122a0e3c557078106b614c8b37038e0f140d68b371092044437281e5062a0fa47f58a0f11810fa609a88bc838f21241f48b37035a063c57b8ae9046e071c460c5031841071e08886e503ca0c5436b866d090e071a45dc1d702c5212608886ed83ae07940b143e982e239e214cc1111625071e3ce8ae702221b940f28315164e140c57a8b0716660bcc162849713bd06b62ac81710b2206b408884d703ca140c372850100be3b2479c83130532429c020848c82e314fc0b841ad822207940eb8166822304440d685030a0a0fa20d6c1110dbe1bb436b81c71092086c09285030a0a3bcc0d6853f0cca3b7c1ee82971e7122a658382d115ad071e08885030a0a3bcc0d681c707b90f3645d8b2105962c32084c10906e9071e26b815b092906b608888c1118a071c0ad88ad0376135c24590b3119222a41e688bd11962c341658b21035a10c2465c2d3160d23260e3815b114a27ca1e6c3cd156d05c626b851902e1230610d88c10249231626b86df0dae1aca0e3c1110436135c0e38495118314fc3328ee4916f15642c847599d7622522ddd0c10819072e85a81b8822316ec5738b370eb2072c0888b43031e22e433288b703ca140c0eb8161090e2ccc593849714d522de0dd84d70a061404282815b24860cfc012840d084d1d660e5811116862cdc0c7825d878a2c9a0c7c5030a0a02ba088c111023e22e412e85bb09ae1234859818e8223072c088869b9596140c2828b37164e0f5c8528ab6822322e40e581110c8a097411d850318422cda088c56715ae001412e8111158606b445e861f14e5072e46281ca8823001445b41cb882219144608af5078616ec5738111968614dc08887df1c4e2c745a481bb081e1a6c70781cb054510464608af516860f0c2dd8759082223223acc4d703ca140c372850106620c5c0ad875891932b9c55b80530e35063e573818f160d231e149829c918b3cfc0dd48c3892e391a460c8bf1172199426b86df0dae22d456787f504f61ae245fc1bb09ae10c245ec5010a3522ee16982e5160122961e48ab6883f1404281841f214e229456d42a385462cb245cc8b509ae06ec21881710a4e2b3a45bc27b157522d60dd84d7084d22b62dd8ae6914f00942404759a14e12322e0c56f0ae624aa2ddc5bb1d76150426b85030a02086400b833e8b77225426b85030a02125419f8543202113e613982928823086c5588241155d0a1656382d3157906ee20884d70dbe075c0ef8285146a13e4453836f036606ea27cc6df0dae0dc435c4285882227e42828a7b050a243c4568503082229f44fc8285121e22d454286290a0229fc33d837b0a0a))) (q (q (ReplayFast.packedGroup 6 0x40fa4c1c381024d0c8e4c18322803701c400d86b49617187c9154b0980d205141e04b0797660f546c04b058da6423a580c10b022a124257fc51f07812bf620684c708612bee052818108192b1e563877c95ef0ecc0174af5843a285a579c5a50d1d2bbe276802f0216058a576ca410642138450b4aeb999a0f146644ae98d021aec279818895cf0e0c21188df08de052a572cae5183526164bc899506362612572c41b1b212b8e68a8bc1048236a21dcd24b077243ac17f46c78ca6492c7d643238646282419686c686ff0dfc2484ae18aaa190a56fc49d09212b7646f8f4695b707840e9816295b349848494ad78b66058256ac8df062d2b462d58422959f0fcc2d54acd88ee1292343c68b0d0e21b2565c4b51cb52b2677282fe958f01140b2496386ae1a1c4b14ac58a7e144c3124ac38a2614bc2484abf8dc61b543364abd8aae49224e3c381035a075c4e34abb8b561e5a55ccdcd07a62f3255bc3d317652ac636d85ab11bd2abe089882a95431a3488e4a99a20233421dec00f07792a562e1818520692a4600283c0951f0fd43a64a8393da182c52c4a3b948e27a43058a44947300141df4a358ce608b2511c1f5036d287e50a8357060a06b250ac6db06860c5a472c1bf1b891e4e35488e4889b11343c94a1191be06b2507c6db06860c4a501ccbb19420b5461c441785d2105a4ffc2990465277e18481ac8c7306fc31c49c78d0e108a258c4b10c7a108a4dccd5f05a231f24b9c3d119a1258e3458422925712fc85c48e58d5e06b2471c4ef085d0ef62ad83bc91c331ec5b783cf18e5237e31f863b08450e1613f8833070a09ac1a284ed024d23760c084d291b709fc41985d10b9a061488c48d98b4a06b246bc65d0cc606b2469c46f13150f265dd83c91b1d233e04f80e48c93233c3248dab0c96368a324c6490c9a3692468c1f303691ffe3ff8128919f35d46b886471ad923362db8414919701c438087c50d6922c62b088b091931bfc35a48c583b6074c0dc48c396fe0f5466841a98352068409348c183e61f7245fcd7505d2319245ec2b7084522ee3f681e8917305740aa853c916b05740aa8126915b0b8466348a9904a049a452c10f005d227e07d80f3024d100e0b78677080522760ed81e1023922563e487b8911b13b4714426d856609b4017420fa0ba083a3cdc79b141121be0c2811090ab029405085009093394c206484786820d2413e482b88de0af2413c81f09c215542c948158db21b9c3364809803e008400e857f10551fee4e58a511d4e284a229c45312bd1f864f98a0108a6281a3edc5df22e51ee62d2840c8f6f031c43b47b5913207a23d7d1ff07251eb654b845512351ea63e484d281870e0406181ac8f3727cc3ccc4ad14051e4e0c1802e8ed303d40934759822a00ba398c1830e4f05fc017471791e611544d946d7808a05440ab853d0dae03240ce83ee8e27029420540f183e60204393812701aa03c438f81b682bf074c0af470b8706050c093470781d62f0a377c4ff108e30ea376c7af24251b964de89a708a623cc3d789b28dbf3b4421546d790c614f4022871f01911a6e0a281628d0b0ea4149467380ce018c093462d8236180c83d46138146049a2fec53b04210c8e4c1897314120c8c4bb4005800a21ba2adc0050ab517ee002888c83f300140fc45e7800a1a122f2c005248116f600287a88b3f001442a4579800a271a10ac005042903de00280f68ad7001486b453d800a4612297c005247d144e002923c8a0b001477c4503800a493a280c0051c4512d600290f6896700147474497800a19ca237c0050bf911b60028fd0822b001408a4435800a18b220fc005142910460028f6087df00147494389800a209a151c00510110a660028ec684bb001440a4257800a16f20fdc0051cf907a6002852e83cb001470941d7800a393a0ddc0051c21042e002810a835b00143774127800a07a2092c005247e4442088c7ed0cd901f629085fb1e720c5a02bc05f1e6901567e98a84800b2cdc00285050a0601f41e190a504b9008e29085190b21001612b8023169e227c03e8005010a015459381bb168614d432386130ed212d202ac05500fa008c5a7889f000a015c25a87b90ff6184c298853d0fc1015e0118b4f00fa0014325864716262d0c0ad849115ae11a421a889d165a04040d68b4915863a4477e8ae680ab00142828a0080470e240888b3d09062ccc03e80052012056c5738ad7020600f45a987310e8a015c03e8b3702b62b5c8048ae7000a044459e84831666040c5a9872b0f5a00f40fd8125158606b459683990a0614148878b27092e11b44ff8055004504960888b3d09062ccc2448ad7020600e414c839900fa00140f281d702c6049c804872b0e622b9c3d6874503f61c1c02a80579686049411d879280ab013459b8111167a120c599807d0a0a443c5938b0900ae015214cc09301220a8a0d6c111167a140428290c680fb2cdc55b807d02222cf40f281d70ad6058203ec3d305320014281807d0a7a077c28281ad15e90f361ee85570b1d0e5e143827c86fb14642c7407d80fa2b9a14cc3d304af00144f941df806e08e457741ad9de60f720c7c5e70bc901f63ac90b0800f3cd414b8ede800b001413b800680ab2c1c84d8af4800f2cdc1e681df031e0e5c57381e503ae0584452800705322d3c55b8b3300aa) (ReplayFast.packedGroup 6 0x341242bc8571de51a56271869498f313bc24a4865964e2192639cce1197531be3398f348ac3137448a44a39e5e386c6f984a3094a1584896414d831a08b450e822f029a49225c1c5570b2121964328b8298d3045c1aa48bf917e32ba632c113057d318e3a684ce98c3117447c4c5f8ec2110a25fc491097e125262bd1df07263e245534c558a420be2628d1c3149d279e4f3835f141528de1ad8369146d31063438350948f3104523836d12912fc61688d50805300a45f882d105d234ba609c6630a26304a627cd19199a08ec6e54c4b83b60d52622c2f9135d1316218842b098a1ee2620c36906ce2562600cc01077d30fe55082731fe930d66f38d94986744dc1b38452946728ac1b18a5a93ef3ffc51989f6986308ec62682d11a01309e22e8d488ecf1d9c48143ab8756374c2108c269553178c7249188952f2aa448d8457152d30a660782d3185930966ec82d31abd308e2278a00983f147c76486888dd31ba42f1439d873a27ac49b836b13f9304e34788d6981707640e881e109f206d21a0c3030682049a377c6ef18130b941658d608ddf33541678ca489d713ac377439d873a293c1b6894a873b0d9c1ce4c059722330a600ce8d0ab52ff6844844697f72c742154bf7875a0fcc2114b4b83b22d2a0d5c1ab0346049a5f5c49517d612423fbc7f714392fd63718ab090a7145477f41138226214a511c17d14452fc664b8c9e9447139c5114a8998d232dc1688d4c94c32f8c63e841b18e90f2e29b83ca93eb236420249af8922125425084bf2181260e08b811313060aea4bfca0912fe25e42b889f492ff15d44bf49ad94c22a244d6856f135d2fae261848097bb2364205454380863adc78985430cdd23662d088d897af138c7dd4bd58f72438c2814bd3940e494c47c41f583ea24ba5e8d0a52052173c06c4bc58d4e2e525e1c50313fd2f0608791d294230e0c5084bbf943a0f6a5dac51f0a2e149c36f463f8c7e3ce25d4c51f0a2e16425d3d15305f12e8e01d803d17c522be457890e972b1b6c368866892db41347fa90b8925710ac495843086fb14841be492986fe07ea229c95308a6259a2e0c5c112da15d449449b3937a20c44d94a638ec21122530c9a114c615c453049458ae225125c8cb9105c60b2c62f4b919aa60b446374b8d994a30f41668cbc971334b41688c54969707440da40c38e06030a136c20704d9225e0a188968c2b0b3c30a439b83a60e6a154c1ef0551041603881048503218c1404aaf83c62aba03ec60300f921ce273887285ef149c17b454b8092152a441c601169514ae212852a8f970f647ea414982921f2a14cc21b053121fe0f6888289f7137443f42a989f60aa2466c64122511dde104877690af111c50e473585c60b9463547099fe203922a7c40f11990e9e1558dcc872b00bc0bfc17f10ad00060c5843300020e541d3800318ba31fc30a8c52874f1cac39787091c4e495469083a71b690e5669b8d0f18da363c6a88d9d03fe000c1ca854f0bd214e439a40019b3631f46ec8d431abe17a4000909c9703365469f8dcf1b9a18546ad441d883a35fa5bed0a3214d2b464318ad08bf7027c2fd4b77813e028c2804b7589221254273848095fb2bf42154b63885610345aec4e308612b265ae8b6306d20dac49c45098626459c28449979592164a4a7c94f132e0ca45a089ae932f265c1958a4c929f25ec5a089ea92672d04499832b129d107620e8d8296cf1014203851f16cb00741184b6393da0db44a64b5d92d6296c1b38a0a950713dc261849094cb2a0c52d47d5a2ce1f524c9c3711052223a45ec26506ad215e03888bd06a9214e08b81268637214c42b831b10b115b601281830ad926464c989909283250453289ed06c228aa532d0d306ce279a4a0c94d21a62502517c9ef14c628bc5328059142d264e8a7836b06ba264a4c8c92d22da24824c4c989138225f44df805913211bce379860b0ca128b65168a0896b7188c2f748bd84ce22f41a94b598a4e169c57081ac897312e42534ad18bde2b425abc8011db12d56051826e96a7123408a833e86ff0dfc24a4b51926a27a41b589f68983130424844b1896206b25a7c80103f52d3638086b896970d0c15d4b49814a101a160c9c705812d1e2c38422909321242114b45868615aa0ebc1d70efd2d0e0c187dc96830c9c1968a08967f187c8f086db1db12cf63418ed896731b7435c423d9672090c11e8c8896732df411b8b9084932ce41248cc304862efa124c24504922df259ccd71195e091c5d84b15962a32bc644823f19852c5658a8245046e344a59bc6fb07192aee36d8aba966b108460d4b3382fe1ce2598c5e30b8617140c24b2fa2de20d2596c70b222a3b82595c70b014a1ce2594ce73176523d650e88f4964f090c11b8b94964b086c117829995e20a62590c0d501ae1b3a58fc60b0cee11e258ec5e31c92438a579c7030bbe197c06144c9835a14bc2648af29117222c3294b1b8da21b742f14a958b8a2a5258ccd0704822eca135c35304d618ba58acd05047635c2581c3830a1200bc0938117062d1c4e0c0871295233cb47328e7515212bd64cd89bf1322249c37d91e2878f00741e043c5878a36bc1e38dca878b0f1458149cd93422bd44e64acd82922b320d8c1b109ed1c3e3878d06962708fc1228c8a8aa315445f54b1199de08ec6a04b0d8b92)) (q (ReplayFast.packedGroup 6 0x337c16789da99bf35941658cde92bf259c475845712bd12c636d86e30dce12c24c1c983057933b67e58df3195127866548df313c131864fc8c61140d336e7698df307b52b7609a8ec2862329244e8890f062229ea4bac5150a3e14848658adc90a325d448e835d12ed184e09a861310a10f3e5e78db5079e375a645c4131b213006600801d003e322a66bc59d0b3634e262dca85095a29f2291c52305c20b2462d452398e20b1c6aa44118822148c6524ca78a521ad2036c4ed00d912de25b8eac8c27030405a84ed1d85027e04f8612994b10446534c9f821e15aa62cc51f20f10f1e1f583c69663218c59845a78696169a5ffc63319e92e6e3818863018615aa5a8c59d0ecd2c9e1728d84835f06bc7a24b25948e2d42576c0a108152b1622d88f28e2f1c5c4d349a9859e0b9c62c4991818e45120eaca870c162a12057c991135202bc14b8a1d15da07545628eab15612b160ea80af13520a5c5768991158907566be80af13520a5c50e911b15da05344c88165053604d459281d514bd2c966108b0904ee3c346b58b1990722b22584cd811766091c6584aed8e061ef4752850316492b9e14b8a1c95b3186c3118422893f124424f8c9e935326a405789d38e061ef42f149a9852e02bc4d48991158a32ac55849a9815e264456c82771afa274c58c89a9132a059409a8f0d12f2248c1b3864895b32dec6be89a713a736041eb8bb2932302bc1f149858a7a0322432c0a101c91d9e29d8e3f042d1d5665282c919a90bce17980c88a63352c65882d31b09148e133842285e7027413485aa85571d9c524428180d61f52023c0471d6d075e55084f683ab103c2919203035e1072057c2ab015e15fc14b816503ae08bc2c28cf713a6075417985df0bc2218c09a813710de3adc432829b15720e7c3aa828113550aae057857f052e05940eb822f13a6075417981371d6e21944c240af93a6075417985df052e02ba140c40f055640cc56c80c8815f26448128cf102ca3a5c14d8137025e0c8c75b82f1031a2ac457385150a6214fc55c839f224228741df80af164e3464026874d0502253c81982aa8503175c20782810902122c212907504261cfc3a1874b1c4e42041134ae79dca209a558ccdb132a25e419489a893a735f40eac2f3052e2ac4562857f0b0a33dc0b281d703aa33c474b85df0bc2218c09a8137025e21bc75b882b0bee0a6c43185850afe17844378599052e08bc2ef85d715ce2ae41cf89d322421d541df80af0a7640cc3a690751a0a084c13e874306ea389c34885ae95cf15fc14b822f0b0a177c431898517362b9c40087b50c3e3b64576827b17fd2b9e1ba89f704792b16191818d0f36308455bc32b064e2962558cac5156e15fc14b816503ae08bc17981371d6e2ac2562cab702ca0bcc14d8135158a297c291cd030a46480a562c165026e3adc09a8ab705e6490c67885df052e2b143cd8c2116523b942ac8a1d046214fc224801d16c609ec41c8a471ad52b160b281371d6e2adc1798297029a2ac659489a693a7447c1218cd68eab0efc057806507e61d321d8d20f015d0bce2f085df0b0e16043aa82f31a0a162c1d88165052e218c0978e790646253c57385a513a6075474b83dd143a3b842b58fdf06aa2b1413d9127070e0b7c4be49d38eaa0a5c2f085df0b02218c2c3858b076205941918ae70b4a0bcc4a78e79025e34140ea8e9707ba28747708b9b0ad62ffc13d835485e70a5c1ee8a1d081e1d542c583b103aa059474b85810b0e177c2f088630bae39e41918ae71dc2166429385a90b4a432c1998fdf06aa2b1413d82f3112b26fc4cd832912f90bce5cd81690b6239cc3f28b6105e62e7a3aac3b119e2162c2ef829b0e9a22544a787550536162c5a08766932337bc19148958762162c2c385df052e218c1ee842b084e287455883228763059468489910762225420e89aa912b0a6c295920313550ec61d8899102ca16042c385e110c610c478280c701721b3c6b58f81112a1ae456443b1932234240b28581052e0a6c431842507ba35f41d888f31e822d744e983af19f9274e0b281351612059c0f5899b136e249c4e089d309f626ea1d8c99102ca161c1ee81d50b02162c2f0829710c6063409b812f19da0ec24c8cd0919e2177c14d874d1322342e3aa89aa932334240ea84270b02161c2ef85e110c610ac13d827513221f1476c851315a134260b28587052e0f7450e8e7916511d563aa88f29a0b3b444179089209e11bc61f4d039af2360a558c0c504ea02e42128ab10fa9264613d8275018e109468189911ad5340e4318381138e1b6c568846f06a133b629383fb15ee33b264cc01f1931169e2d3868e9a03044c15e41f9840e07e267ec3f50d9d075e43187031dda18dc33690cd0bf2075a0eac1d503c6059a67bc70302ca0514366848710f933d636d863115a133ce2ce831e99e3074c7624ced88462b8446c4a398aae28e266ecfcb1ff5336e5a08a45065627a266cc4850861335e11b8b9299a7155c1cf4ccb8892038479a4cc9890a10ba283c5db0a0d32b625a84229953174c6544cab97920f546e54ca981c60a4a653cf5b0845327e2488495093a3efa64ecc450b552c6658c8d80993300740c486728297052c75c4bffa216108411b8bfe992f14fc2c74c9190da32362d185a703c9322e0c48004990f28741ee4c858472) (ReplayFast.packedGroup 6 0x3fc1888395070e449c3108019174602b45f18813181d0e5631089f88623188447c41478b164242000c00106623eb41d986411bca1e940a1838310c60a5c57388cd11160c4450a836f0966127c1f18709028d0c467d683b31dae0e0c188808907b2051c3bb8b1b18950c461f18e9f0b0e17842ef8410828f02240ae8b43005d012e02b8c8680030cc41c1849110c60a5c000827304f609dc02585810b0e17842ef8ac308460c44042808900ae051c36d830517fe113425f83750902062c4c880ff0c4200664fc8387224e006463e842117c50c460a1838307ba3a7c72c8a1d143e0dd2025c00104ee09ec1ac82970662050c248831910c62c141f183db0dd21514044807d143a1bc418b829f1782429c5d384bf1b4610544fc8a49071a1e343b68807150a342c53e8a87062218a430586f304760bb2000c29706620e0c24884950bae0f0c43187590b02161c2f085df1586377c211859900960214044805702ba3bf41ec814709d61b6c1ca8bff04fa12fc2128e6b0002378636d886304ea0bcc2128bfe8097124419887590bc2177c6ef83831586161c2c08297028612541ee8e9f1cb228742089133028e3784275804b04ea2ffc2128774809709f459a804b13f1378675b8271002a005c6228bfe8eb30a5c0a18b0507c60f6c37480850112287418b8d9f10510e563ac83951419377e8538a371051358e3e28b1a870b0a241c24bff97fe2fd41984c51824a44fc2404a379c960c147fa492b9b3a354416a8c6c91f728dc6284849950a292453e88fb150d012e215892b00963e046b146e987c60f6c03086e887ef1a5426583f710912cd659a8d9a9ac73b44053847d005d3456044802e91b3003c46c4d05801e2b0a5e3cd43012230aa5cfcbc71b3118565e68ba5177618545cf4bc79bae35746a086151ba9106e5e68bc708362d82661c02508ee12e231ccfad0c71051e1c181ad06fe051c66146ef8dde3452488c9031222295a60dcd051835229e453840a9057358c4154ddd95420c147254ddb8026007c5fe41d783ae0dd26e8cd8505a6352a4bacf3912ea400a228c4511401372e042887489b3295426c8a4892cb136c4ad896b09b225926e4c1f11e2a03ba393c34f20e61c9a6e1ce9f11a1338e2498f4296ef2ddc36741c7838e0f72338c7ed0ce2160c4374cb5864635aa44ec293113a1a12456ccb5115a0b6c16b8ce29983330461c8c0d070211ba6e0c3ad14c536ee0508a629b3f0acc6cf4da7858a35aa593c2d7164d353639a90cb18191b7e29386de896312c48af4cc19f921cd2638d0331a992df62798b7c968b1b445a241f5817a07d2452c20911491c6e120871a81ef109407b4ae98d062ba255dc6e315752d662d18b5884d709ac1aa4b2b83ee2caa36fc51f0dbd100e26e840290bb027442e420185aa080227dc1ef09f52d1636e8b4480371bfc00d4c6985be35aa621c5d318772ff45474c398e6a262c606496188ae25825fec3af1ae127f615e8c69057527ae0dc817702fa120245fcbfd19510d362e980e30699095e10d8af104ad22b666082df1b4d0d7e4fe89eb06be279239ac73518e222fc4568c3a917f0b6c16c8c428e6b22fc39a8cbb05ce30e26dac0891b67021401744b18da612c26b7c25f21950f361e683e2996b32d46b74c7185ba0b5c16f8c709b6344cc6d7c6491412148e291915c9b5b044c15c44dba31e136a0f3c1e70dd61d326d5c2290d0930761d685cf08851c1e3838c1c9b531d3422285cf077d35966b289f29b4b009408e847b081503862238a1d01c1368e4228da18ec21d326cfcded005d17de414848e889b11342fb4909a1ba24226c9c8890e9935e64448448974f2f045d3485b81da216a457c8af066133be83d852120f91f3e5148bd28eb3218c2fd88cf0eb10896703874b0f9e34ec1128cee95f7076c2248afa9aeb0c141a181ac9ae321142244d6d98da0ba46ce4d65940e117c47c4d6387020ae2547c02f108a2a3a1a3c37507020d1a6aacc7b05a235726a9c845087e11126a6c8631c3e10fa470c2e911c10d1e0938347035934fe2458d3f090135261a58c9e9a8f2f3c1698ba48f2f1e5c7d544db950e136c552439580e2413405383949a7f470424a406d80da00ba484cf4b14e211744844d39816a34be060802e93d302d406081f30e3e21d249ac9e313d20d7449a4d2b86b6247a457c8df02550386222844301c247c2227c44f115d34a6279857a9a4f076c0e981b49a4706fc2484cc397820c5a27ec303060a0d361a684fd024d2f6e5ed82391a5132fe123823b173932ae6618cbf0c8e331a5b8cbcf07aa375a5b5cb7104762daa613cd231955244622b8a50889f309c488844f122d28a654b860b1f99211606e8844929727ac4a5836114512cee59d89aa96fb04d42bd493d86b624f2590d1db03ee03f4590816094832df4414495194820d9c4a8412b82560cc2691c3d307a22f2a68cc2e305ca31fa5c9cb9304762f2a68accbd1aa20b4c6ce4d138c023f3a1a6c127069a3192686cca9053928fe342829c93c3278414e49e793ce28ce519836906b628fa66ad2591c360cc24f3c9e713d9333666a8bcf047234825e4cbc91a3208e46664aaf93162abc0b04d098232374264acb8b19ce090464a4d0581d62eea5bccb8b059e2de267ec4eb18c133de5c68bf118d933d61658c5c99bf12440df84ea93b7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19248e6434582c6124409f848105f212fc6f48a5e86230c6c0458027080201f4038829b04fa0c443678b77014e0e52188c07d04fa0c6c045808700e2009c0fb829b02c613b405391d517a2469c12a41738b2a0c8c4d68a8902e509962ca8323062105ce2ca897f1b010466680916b1055034e1e8837680fb0c6c03e81f701ea1c2c18d80f50636022c01381f704ee09cc06981730dce1b6437581e3068e3fac08c417381a60c6c045808700fa009c0fb829b024e14043ee813f068a0994011838702e60dd415e8c3e870f3fac30f86ff111e1b8c26f8124868b01f40fb8127027e1f7418d850101a609cc13b808b010e0204013829b068a36a408c817307fe04ea08cc29b0b2a1eec348832324060462069c1f71e82034c37386d90dd6078c1a340d3863647541f28f0509ae2d747a0829504e6022c043807d06b2009c0fb829b01ce049c28087dd027e034c13280230f960be4303853f0cc216448b984b5089219d489b84530dca1f840f7832708f20e2c3c787870f9a2a92132c13f04c9034e0698f1f0277218c27640d38b2a04ec87583c501a50d162ca90a5078a28649018a5e84cb19bc752861f2352099218dc02703ee13ea0ebc9a707ee29ca069ca4314ce273c4a98a6d01a629d2076c0ed10be0c6c901407d84ee01f2051c2371a3901f603e808b010e02040ee81db004e07dc14d80a30b2a0e1c2c8851d0a7e06645778abf06ea02940eb8344870f149431981991fd60dd20ebc8991fd5028e03e81d9004e07dc051866f02c6122430f8f0507560dd442f8198814701f43dd82730116076c0ec802703ee058c09780a30d223d0408c9203082a0c8c4278b2a82330a6c073894f135a305c6c58cb7240234d2051c1d706e901f674b8027804e055403e81f7001e1da203ec02700fa080c0ad9009092204640cc8d090102021c0c081dd03b612540fb8f131dfa1464240838723aa0cc427b86ff07d501f603e802701ea09f4045815503ee0ecc051812687670a6c827839583ce475412a40a3853601f414a802701ea09f4038808b014606645aa919d209a145c36f83458e9a095203ec07d004e05540fb80f5068a1c2c09383310dce1b64375861f068d0d1614a802700fa021c040815b03ae0dd444789930c3e186c3588f4102320cc41d5888b10be060424041d790c6066203ec295004e03d40ad849102aa07dc0eb83830e1601f4580911511162faa0ebc273004e03d40ad8491092a022c0aa81f7037e0cc41d9865f0cce0e541ba834703ae0e041a291d523ea212a1cac49106e231e41ca84c3801e049a1cac1bf1a1210541ca43b382b61244234849502aa0c640fb900b024e130c1f586af06ea0ecc0cc470997221dac60243eb8922402c88c92350249009e38483eb004e3354242881300e22c82409cb210eb33c141d5885e804f009c0fb875907ba155c54847a58c1223223acc02722760faa359c527112d03f600e8afe804f009c1038b20804f03f414d8595065e0fac011898b0cca2ea413e86b306ea30fc69f81d71cee4754206802716411ace14d80fd0b2a199c332802309be34fc277829b03ee1aca07ec1f707d604bc09b875901f91dde8f0875b8da61b6c85e8f688eb31c84613885a8e733cbc1498ca923351c261018b208dd32b946cd46b39cea095231ec5190fb516ee33289288b33046405284cb0b75156e15f88a10102021c4528209165602947d783810a0114b685291070c7a3a8227dd1db02cd034e06982a889bb04d41f5c1f707d5135626a8ce50a72339a26ac5370a6a14cc674447793f2308c503444da3ee269a1fbc5750ae229c21f5cf3b01f90ece076883d10b2218441b8868870f022c04381f708ee1c8439c87dd1656060c41488cd088e1b1a1a2c1f701ea30fc08a81270902060c2968738862325fc3cd8d8684cb07641ba8357040e0994276419983062cca0a3c14302c104765388a9b095a2a9a056c1e1023a211200cc4dd1375000643180010032056c1f1815b0e02137c2c585810b0e1f142ef8331194e0f743598383142213bc0a38f810159051e0978159026a1c0424286a90f2633542ad83c1003a00142038189068a2ffa00cc001003206645e09041168a051c89d8331060a12ca0ccc01906b2000408f831910c604d40ad837504e609dc14b8c3f028e44ec02583310256159c2c085870ca6189c31d89631a7e05ac26b8199179225f44518dce83330c441c38199153a25a45558aa313ae13ea0cccb370f1a1e3c40387370de62a940cc896a870f253452a8a5919c6296a188ca0911f227b449c900110fd00660008863028e44ec2c085870032410419883050bc2177c0eac9c7193d0066000913b0b0e16040a38331026a054c0ac81370706006424585e10bbe14bc0ea8d3f052e222a0eac86309160cc41c185df1fea1f2489981d5130a14f41fb842683ab0eac2188d9d03aa27e200cc00102b60f740978137026a051c89d8ebb0b0e160443184850eb6006427b8c3b03fa04ac4578de10dbe09f200cc863090a1d6c3e48297026a3fd4899815302b20cc41c1813709c6261424284d7023e218c00c8d93082a13546ce89f902d60aac542860b2002243c43f895c815b0fac367401990c6131c0dd800511122192000c14700021c044318d630d6a0cc41c182f118f209ec26f8491052e088c4c98277119a1ba42ef8ac30902) (ReplayFast.packedGroup 6 0x143a121c24318f913f623784fc8eb300ec82a4721982e176c60c471b8bb6360238cc73514111bae3988eb48dcf3bf435c43cf8db61b4c14c83ce8dcb1b4c182882a8dbf252c36f893f06b624da36fc35d06ce279236ccea50f7a2f0a36ac1d303c2156a362c3c5220e309a0c9c05505560cb468540038326000a35cc0af0b29192e029871a8c7f009c1ec920c8c2f017c75f457b8bbe35c2046c027011906960d2836d06d625da0d2c91d06d224820cec6d30255066e4d48d4f18d504c633f8f4e825b45446618af6817b04b484240b38af602d405e80b306e601c40cd853f1646185c0d2819d0c3e165409884350799185e1b980b30af602f40cd8b230a7e031c038863f0c2e192c35e829c8c9701c40f2880f121118fe1b980b30af602f40cd8b230a7e01c4141837d22ca163c76f81dd0aaa155c060837300e202d48a8863f13d6123231fc0bd03a6185613a88c68bab1b4c55a447780e211da2bdc3730af614fc903457b804e0dcc904837309e6362405980710b2a163c1be8f411b82113a27ac271147d077635586a50a2632b2059c1dd0165113637d865083bb1c041b98071018e13d48e29097089a36247b486b90a7e125c786852904fa155c14b904d08960772059c57b052e02cc2798d29008e07722bdc0b309e615ea19ccd19067115ee2e3870123920dcc03886bb0d7215ec29f852910ba155c462844a81671c048e4837300e2066c29f84f301663da422986b91d76125c15185290aae18542ea80c110ba112c09888448c2b3aec279829703b9175613e9089133a1d320eec3730d763da4229849703ba224c06390cd04fa25b421641dd85360dcc03887010d721f1426741c983ba2acc05588d083370dcc90340e9839203a40cd45c18efe2e522d3cd1719120b4c67c455b8082058a296c7190c9a192c67344fd89fa260a292c5190a2a38da28ec02709f7010c906418f8732063a26ec5db0ca1000614d8000862311b418844d58a5a226a255c5e902021ffa0e3c1c707c511e63d18d1e88ef203c46444738b3a096a229c6d516710b5616a9104889b13d40de441b802e007c046440180b603921fbc1db01590fae1da84b0879f0c2411743b38836091c4e243a789ea1aea1cac47312c90e1e5fa8316867335b465e432192ae29145378b0f14f10c6e47083ce8623319418b430f88de169c0d64255897e4222121c1911855089e2a6822684432d7c2108bac842b1b5436e86b483ef1b1432841f5861e18fc7a341e38ca60bfc1e04173926a03ce07983671279051e29d84d481eb11344d540f1848a090c5e540ed92a227ba069c5c11246255c2b88954817f22446b48ce905a2320a05dc20500d600ba045c6bb1dce47ba043c5db1b350206052840880ef0a3c4ef4027804e01dc04081f7026a021c05e810503ea02ec0b18143027e0ae443b84f103c6288c5be869b01160a6c13b829501da400c05f80d300462ea45ba868f030a198425a40d3853602fc337848323ca034c07880f506420c9c4ee40f5a406273468340f1989e0f446c08ccf1baa346c4b98d59064e3a42069c9a701a626aa05fc323240605ca05dc00f00ee03d404081f7004e04d404380bd020a05540d5875901e101de01380bd09ba009e01380f9004e02fc14d807722b209540a181f7070614f40a382210d9e16541ee83af232611dc05d836712b6468c4b340bb80ee050c0fb8027070614f414d8255028e456411086cf0b2a0f741d780bf008e02ec0978721105a059c72d827b052a012c141840908ee464c2ea83190e1605ac08f80ab1b361bbc18282150de24634645895a84ab0f8c12a802700ee050c0fb83830a7a09ec03886cf0802009c12a8c27063201dc0a18383113e05ac08f80bf22b202ac14d91e512a629dc8c689f284ab01dc0a181f702c106568f689a680ef009c07c8076823304646eb85391ba9046629985351bb101f603e8c7c81e7289c4a440e7869236b2059c6d91f1d01f61738dd880ef009c059807d00e202ec27680bf03ee0a6c0798279052a01dc1f183dd00962b1c43a8557025e1b3c72d8331032a199c00781190dde11da03bc295004e03cc059807d00e202ec27680bf03ee01dc5638875025e1b3c19880e7164a1ddc30f88c906221aec4168eb90dba16341d891a081cf0cc413a827901e602ec059829b184e008c41690390cca262c07383d30c2a44d2073c9db170101de14a802704f202cc03e8071017602fc0fb829b158e21d41988077134e039c011866513161bbc4f940e780e247b46f98d111af2095203bc02703ee01f403880b3053609e414a8ac7017621d419886cf009a309c8908ab900463ae4332853b131601dc5de83d3177501de073897d00ee4482132cb7905960b945d74199984e405c1cf40d78c3e20e206acbf1197901f613d802680ef351c01b8076804f009c03e80710332078406a80d70d9e03d4774419980fa01c401381f7063609940a1870b02c6066414a833912ea3b8440f86d321b1034e06983a684cb0c6c013840100fa01c40fb82650cb205140b1812f0d9e156c03886cf20e60e541c38543102a2ddc13e438786460e1a1cac0712012121c13e8ea10dce2dda1c3c311068b44cc6b543118eb612ac35d426580fa01c4013840103ee0c6c04583110a8640241918f130a323bf428a902922360d14367829b2406099452f90fb1866)) (q (ReplayFast.packedGroup 6 0x644705420183fe01f40d28c7d025237541428dd90232080203ec1a518fa09dc6cd82cd00fa0a146af41ff834a09c413b81ff1bb2450c80490071d3a005c101832f0c4a3a7c75a4203a35212aa0ffc2770666069463e8d9b0252375429a82e703fe357c100c2010406191c6e64203941211fc19788e48403069463e80391c1507fe16a87630ff2166a0d2c27104ee04a46ea8e791e1a145428b914303fe04d40d2820106a21b6c368866920363732100cd9b1baa37343238a09172a006c89941ff9cf2450c13b8d9b059e357c09a81a59cf214644c582f10a4a347c8a182771b3604a46ea815b179a37341208fbd07ae191c0d2850e825309dc02382011d7604a40de820304e207fa101cdd31b36376435d807d0d3224ea0ffcd43008e3aec09481bd1b3630ac0078efd179a15a41008eb70062004c2a08665000e16bc68f8d5f00a60404166884103861cac09041299b36011c615800f1dfa2f342b48eb7002e004c2a082030252199412183f91abe0a6c1668271000e350c45783351c1203ac47b412984e23aec6cd807d1bb2011c615856904023adc01880170026150477e8d43178e04a46a181ff1b3601f45e68cef1a3e014c2f488290c223a7c7ad45e98bd23712308c829037e180c8ad90a306062af424045e98732040c82445af9d6e005c372854104ee09c412190b7110e009c2298fdf092e076c2f545699d7631f21fcc5410406199478083f905060772121c6e50bf2221c8d490b70d561a940d6875f159508060238ebb048609dc6cd400d8d2e14e42f483350b3a0b5438a87650fca1fe43a985af0c2211cc2b4800d040112ae74f834e854f00e40c884aa8127303c153809290d3085441a4865804e24222cdd0271b99024e2cd80930fd23d9405845eb8bd60a721f7c00f07dd21860f790528253357c0c88039020217a419a8e8102511c9601384ce85fb0f0c90682fc8e3b247c4a2894280f303ac019871d0e4a01e40048e3a8e2b381c3b185e90e291e961e6854107c50c1e1838a348d7f187c3d243838706190415141f78d7e07da42fce070666096a3b4d04111a51bae03886ea8b47168c3b44859802e330a010c02110b11b5e00786d68dcb1b8c372446b80c611aa0c1c18311791b863708b448a3b0f6428e485d807e354a42dc07119491046038841090b3004c5fe43b18aae0ec2427c07118810d7e47d835e909304d444647d38fa61942228c45113f120f62058dbb0809204e11e8d328b9f06944cf898106ce24b2216c51f16c50ed60f9886a83cf135c216896483c329cc37d8a428147028c66840d98b9e1d340f083b503a6076c06c8c1d03ce204a416c82d0dfa1bdc545482d94961bd452743b5876a173c06c874d088e004414e43b58b9e1d340f081d303b6036460e81e7076a204e2ad8504876b173c3a681d303b6110c1da85570ac6036460e81e70a421454282803f102610ac41a89089027141401f815b0c4a10ac20a8a5f13f2204c64d83d11a3625cc40ac2e91bad204e424890e801700e405881910016048a406c541116d1ffe7b28e2c863f14dc2ed84211be20c7a07bc43d035203da3f0c2c51ac11ce610d8af12066018c03381a8877723e422a8a008393076c0e981b6836b3cbc65483bb0e7104c62e6813083671c0c33640bd9af635fc2418d84815b15e40d981f3139205fc33181b506e6072405e80ad046a097446d8c0a84bb009c14e40ad804e2c8c01388630112021441281c903e621ac2bc81b506e605fc4e4902103661ef405688d705220a72056c8630906139c66a80ad1d1a45d205ed02104362bc47c280891d9209743de900307523a3423d80bc8f7b07cc4318089010a05540d5886a817b218c0f08f3b01be036c05e8d14839309ec0dac02703e6218c76d86710eee031c060900709da07240d4844f004e06d23bbc1f310c623447eb8db51d3d19c60f98863037206f474f809902ee00fc6d9457983e6058c0b281b30f7a2724431808909da078466d85788703218c59d8c3b136506ce013886303e60e043328165139219840d985890eee2b4c139829d183e19c23bbc86303e60e04332816302ca022405a84ec87030e0411a81650b66009c14e858d074a05040e3458d9952174c13a8c0a870306cc0f989c91da60e04431881503e602140448aef157e15e6013829d04c20a4a1c0c02710c60224042882503e6055459181268367009c0d981b581c60a720d9c0271322113a0bfc1f3004e218c1c0817b026a27240d981b502c215e40b183ef0cbe16343bb85890d0e160c04481fb02fe0ea401788450bf645ac2b6417f86de05fa3bbc02703e6167e0bd83810a0a00fc497458d90c6162c06185c70b92177407241b5826a06d215bc0890b2106ce0f981350366058c0dac1f310c60dbc4978edb018213b20d9c1b3004e07cc09a87e102aa15e40bd886306de24bc76d880d018206e41a98401172a120c05641b383e604d43f0817b07020fbc43181b3056e0dbc4978edb1a5d06ce1b781f3026a05ec0da858d172a06ca2c6c1f302f604d43f0802713920af420d8663036a06e401281550af20e041f787770ffe27f42c688130b3e0a5c22748139c9227823ffc3810696097c46b840108820f6a3f0c1350f9b08d40a081f310c627a4497477d90c610d43be47a384ea0d523bbc36f1f651dae589870e8ed30a2c8fd450f8e96) (ReplayFast.packedGroup 6 0x46224fac627160a159c38749ef9e6a47c42f14879814a130a3b0c6190ec2079240ec5870b16021400340fd880a03f420346f79212283426743638b92171c89f433b8dee207443c42a18cf20a841b1833a93d7148428c823115a915262a48f0a93d30a6c1f649e58e6a35924f0c0271ff5277e04f827c8e331924337871893bb0fcc62f49db804e4942477cc6d11de0b741638ca290c300544304049808601240b2495da41a0f12254c14512ba12a24ebc16500e22b4c01f888c939f222456d49cd804e1b5a4e3c5251dbd12be2a084ae847b082c11e8c85176126b642a86ce9353050c884499f810a0224398499d90c622243e3498d892625321e8cd7d07a2360216dc6d30db61b8c7e7856a85b30b6c16c8c7e868b0dd41a2469d9a62360c7438c14834f156434e419f833e069c2614035807a00d235bc6b71692101c6df87d90985261637f84de93070d0445149818572344c15e497f835a0d0c2b544fd89fa1cd24bbca1d17090f561ea80eb120925d656289a692e709ec35d431fa2aa3d7c18f47e185be1f82221c7bf0885226644c823284c7098c14e4819885610544ad4133826604123f8c47104f91b2e147903e80f7196c46c893a801303ac29d904700f61d1c004906a8563218c5ab41c58dea071440382b10ca2206436591dc838b1bd43f88817038925ae0e78ac092d3218c25885570f2d259e1398ca892bb009c43181451cc63a840b180610bba1162140c01d050105060a0813f1a7125564318a948bdf122c2978d3e8583218c2f782c091f735e447d49518c3a1892498cc5b14bd24864318a8e8e8b06b43e4886a8e1b011449845118e8a14443864851806e479a2fac4ef099d1586475856112350eee1dd89f28be717d42f984b28af715ec3dc436190a225444908361131925461b38d2a92970dc4866899292932f4c7e683291221251614c8230906708246cf47d390c617ba35ec27f10661af2041c0830fa5073604181cc8faf020c3eb47d181061f424a1c6ad0d4e06b2284c8a50a1124fe7698ad68ce719cc119493d828615a2421c9f710862c9227ec4fd09d524ee29f8513084524de43186ce926b12d42c949318192054c0ac853c925b03e463848b391662a12494c089010a1c7c446491f816a2232236c46d11452476821828f03f523ee79d844891ef0efc21e869e91cb004c00e8dca90eb07cc4318edb10e919c609a867091c323440bc877691af00fc0d085048267218c09981510ad1221601186310365218601f8ac68ab705140f985690ab6398a3b5c85508b11c3e37d8f9110c10abe50182af05a622122a8c0d92052283211fc23f0aa1028e387876b014508fe11f8237048a300a11fcbf3047e2f9a092cbe117be08ec5f2400f801e0492121c00f04850c1e0078306916b003c45a477d801e1df23dec00f0f7903de00780f69173003c45c4855801e215204fc00f013d077600781dc8623003c18846d9801e1b6227ec00f09f90d06007834081cf003c073430f801e0c3a03bc00f00ed234e0078dac918f003c6ba41d5801e07522ddc00f0b7523060078c50869b003c1a648bd801e327a45dc00f180106a600781a89153003c60948a3801e319244fc00f147122660078c9883f3003c0fc4891801e3232435c00f17b921060078b008227003c08941ab801e06aa3fcc00f13e91f760078bc28f6b003c5a747b1801e2d4a3c9c00f16b1132600784c88ed3003c5774765801e1e4a3b1c00f13fd1d7e00788d68ea7003c4604715801e1ed2355c00f117519ce0078672800b003c00245fb801e17ea2f3c00f0bcd179600785e48ad7003c2b5453d801e14f2297c00f0a5d144e00785128a0b003c28246a5801e39c234fc00f0fb914060078500896b003c25a44b3801e12ca237c00f08dd04560078114886b003c21a42a3801e0a8a0fdc00f03f507a600781e883cb003c0f241bb801e06ea085c00f021506b600781ac8d330a248c14669801e1c0434084b48c8f003c4318e4105462b62308c0611d7d081e0078207192117a601384408b5f0b7462e45a3801e027c1374441934e23cc22f89bc859f0b341678c7e8607003c45c8fd8824f056409382730606003c33381fb193e1a0c007810f0dca1da464f8a37061d0c0e09386670b5e056c13a810f0dca17a42d18e750539049e007810f0dca081c0ac83310606027c30885af0c8e16541be828321960d2c1a481ad086a049c22091fa8c8f003c2ef8d490965184601385e106fa35bc14e45e9801e177c5cd45af801e097c1458c9e888311041ee459b801e027c5774569801e07cc4544535802e0acc284452d9616187c340867d1a7d143e5fb8da0820b07cc08244ab801e1b4c36d86e306aa327a23fc5e10bbe01c42bd8a0d089200fc0ed827d082220ba1fcc5c71f96332a0a4cf2f029202ea19ac28f1e690b0e16b82c305b230da16ac5c707622832158c1f70d3d0a1629687b1196509062e385d304b9080e0388275018a1c9a100c7851ba9077e29d81de83ff10ac631412583b605f409241a5a06e31ba0a5c6a50d560a62090c5590295040631c8a4080fb09dc0d281ff00fa09e40bd88d080fb069403e8d5f10520a14248407d80fa09dc6cd82711a860cd40ff818b034a31f40808e0b012200e4090872b1c0e1d8c158825a83ff069463e82711a8609dc6cd81ff00fa08046af83351262))) (q (q (ReplayFast.packedGroup 6 0x27b452d807314aa023c1ac885d063204d402c85ed1f622964529878324b21e1c2348e5d22ad058652d807314aa023c34d83190eee0d6409a81f310c60dbc51589ed02c229644e48a13133617b47d88a530f0218d40a28ff324b2118c3ae8e1d01121ef492387fb14ad05863bb836f145619e44f6813503e61d9c34d835910c601645098143046a02243de8825076a21ec26b84e714923acc52a881b10221e1c3bd915707ce39442348a51053e0fda047c69b06321ddc1ac813503e6181c1508a5909b2135c0d184f309ce13c452d87f52002295433b86a1102e20443b9877b0d9a0e940b08a530286284c3e6808e8d9b292452a877713da0d6409a9009116a2bb453089c505a20dbc7288a2a89b304d426c8d2914b5136626c81f3026a06dc0ed89c30f61136634d81f3026a06dc0bd8a2b05421ddc4f6899b0d221fd44e18a5502f2076c18c83591fe61ef45218f0f105610bc26c42a18d3627b418c813503e627240bf861f142628ac52d867910be06dc4e1816b14aa0a842f6878314a61e1c8738a550d9a11a476584bd1e22136242fc61f14b605fc51581f3026a272450984e70906295492c85ed14a51a6e3bb813503e61a6c529887709e6139c52d8a5502c6050c50989ed10be05fc51585ed063a266a42fc9ed1426296c52c805910bb0dbc5154777826a45a452488d102f2009c481877710b3116c521482b94b619ec52c8a6520023acc2ba88171036201c3c386510c9e455c3138a53103b11a475043c78a3e0f1a0eac10f0dca07523d9c703166242423cac57d08cd1e166cc8d0f0c962eea3b3c86311c91d8e0138b3a8e83346c1718d248e573b6c4eb4727826a07cc0b0887501822d2a38dcfb5103d16ee2dd83148d8b149c57088d88d7f0fd4215464d9dba125a107c071041d0c1e2e38920801f073c00743038a7638b207cc0f906050b660ec830683370b640cd461980e21afa133c68b04cd07e62c581f88c03187c4c24535929642ea140c01305010e9e012853486c7150476f40e783b6039a015c02b10b1008600f8020869f0a6c1b142099f9e05ec300834e81170e9c04541d5841207522fec52f118116d62378aae8a171f846e840f781ee397a0eec53f03b9141e1e186c481d307b407441f5828607d20ccc3c3033108fe038872681cf073c073421f843e310a0c8c191047d0b86415830d12fd0b2616482e1186d11ce1f880e0858f31fc6b082c7055d10464ba89aa870b40a4057436590c6267c044838506ad09662088217933e3a5a107c2150c362d6a080c427089d023e8cb89ec800709ec07c90331fb2023c04b80990a02040470f8c7106060d946c1809b1a863ac41078c7d007a366c2858d5f0c06085c15f8d9b1a860ccc12d84830eae374c3998002842f082c0b48217057e217c39f420f98fa00f46e2906702061cac1078e07046e091412c8d1f1baa09fc79a436584f60d9416e8c7c86cb319c1718d72820303e47ec809701321404181810118ce0d94108c2e304210d9607c8c7106063f64080809b17b2025c04c850118ce00f41b28d030e361d9a1b2c0f906063f6404b80990a020404633803d0a76026c0478c71007e18fc681895b08e60b8c1b2821688e703e41818101042309ec6b5410181f23f642ee80970132140404d808f18e240cc70f8863007e04044ad85070c7e2174108803f0c7e14ec07c83650bfa085c11b803d1892207422743658f661cfc3a18e070f2a389c2da864d08e60d9413d86188c9b34ec8378d3c8c3334dc6c890711b1d141e080895b0a7603e47ec80970132140404d8c710a0e1ecc30c803d042e1d9c39f87431c0e389c2ed8d411b7a09ec74d8d988c3331ec122897a8a0f03e47ec809701321404108c2dd05ae09ec636410181f23f6404b80990a02026c0478c71020203e47ec85dd012e02642808c710f0a186413d864d0422104e16e82d718d90846122853b078608443a0860f0a0d040601f863f04f61ecc29d8c8b08260b5c69e8c75007a142c10b8d570e8e1ccc83381011b6d18662098db88b773b8431d90ca8b431a9c356876300ee2512103c619040d133e36d8a0f117a0c4a264c581168d11fe1ac913303ff097c13e41f98b42009c2ee841b0b0a07e432f87db096607fc23f84c5099d11fe32f88630bce2bcc33285851e2615fc381847f10f21f2c264925883ff15fc2c2802710c607e432f84b30836179c57987db02aa16842ee870306ea07fc3a28879222616ea43cc0110f8d07fe21884c5002206aa0fcc5850fb6009c38185a115b615fc43181f900f607fa0fcc02703f209cc2c287db0b42177420d870310c6482c088888510fa32720fcc0270b4225ac56d85850afe1c0c77e88790fb60a5c20881f9209a1cd43a683ba90f33bf413e426784ce0d422d0c15b0b4221e40208abf004e4834376872490f30104046815707de16142bf87030cb621e4293889111b22b4409a880890f315fc381886310df177c49d45a180820234013815707de17742bf870310c610ac2d0865b00f623642e38afc8b4316840ad842b1dfa16143818863022216a413e45a1804e056c020808d02ae0fbc2158efd00be13842c2857f0e06218c8c0886f07e6168403d87171cce0eec1938530806741d45bf803317dd2116422802f10f21d324fbc8631bb626b46c9403997462fbc01c8c3c8b9317242e285c716ca) (ReplayFast.packedGroup 6 0xcc46f9865f10960a3c3b2852c8037019c2c3825d005a022c139827b003609fc2a0869d1961006e00d851901f6432c2a0808b0a6103ee07d80670b0e05947a085e480cf006c28c855900ce0a6c2358ae7052e177c2248f351d72007c15f8f470bea3b7207dc27b0059019e2ca86ff00cd022e016827b0036022c2c38027053a081428c851710da0c8c2a080fb1f960f640b290cb1e8e1b4c36d81210fc2449c784894e824328244be832d13d903ee10285190a2e21b42c380b3804e2522045c39f15621bfc2c2806789da009c43e8f2f19b900b6016808b00cd00b628c801b016603ec15f8829219600b207dc541003614646a685d502420a5c14a8f471be63f2c5e9408b850e0a5414b85250a8209f405988390e1a33f2016c02d06a1019e28c801b0d76150428b8f35003a007c13782bf04fa019c0d2808b004e1ce2033c5d51d72146400d8f35003e0afc03383130a82145c00e826f04fa08542ac846b143a11240e780fb03760a74275858707750ed624281fc86a3150400b8025003e3cd484c8295019209f208bc3711071006e28b822306e21564221868300360ed413a8fdf039e0d4408b85951bda02cc02582950aba031437580bb00be0f722aec2052066032483e8860876b16542a083b5052a012a276c5190dfe3cd475c89d5003e0afc221c68306e21ad21cfc55901de0f0c2ca86ff073e009c2ee85e50c2e3ce4769832f110210ac43e86c317a90e7e1e180ef0b2a1bfc1cf8f2f1be601ac2ae87dd0d0625c42ca40ef81de156414b8a1d1e720e7a0d4c61703f1066679a850f003a1312077c5df01de02bc0d4819912e61c0427681ad0d02125c07783c30886490c0cc839f0aae206c360921089db06a40cc827b0ba906a607783c30886490c4318cd30f0503be0cc870104f20f0c22192430536218c2ee803f0c22484c57581a90a7e1e0c0ee89350cd21ee421380ef000506a675f805b05361774431803f09da09ec35d81a910723f62221c19908860f0c2c287da8887218c4008701105609ec35a41998332110c26ac1f9015d110e1e185df088606647a086a9053602bc2ee92430c9a218c408870109be122c248840b0eca055c4ce86cf09aa016c5968ae08d5306641e185df0536218c40884430c9a490c7a080af0836177438084df0816120442686db0d5212a40ab8494909b12040d6849d0ded1936380853f10561a9c49a44438786218c2ef8811088614fc41592431e0619343348557107a0f0c781855705361bda415c86310020792326c5df10c6490c0ee8430888720e41e182b124862cf4380866b03320a6c43185df102202bc37385dd08362134205841513f106661e188630bbe20443da8f4108861c04326866b0d7617540cc882b167a206e40b8ea083330f0c2ef88630f6a490c0ad8485073e155c7509211235e0662326c4430bbe193427285df10c61ed41e18f41088619343b28811103620ac320833090570a6c1e184910902007c20d81989037177c43187b507861d942aa924302b612141cf8cd502b2484480a889e8c9b218c3da87010c9a3b7424a88bd0255110e7a083c30bbe218c3da924310221c0429f893b0cd2155c41e85df0786490c431893b0aae14fc2218724902f20a409548118a42149c28c86ab2049082659a8e5504111ff63438ea48ff704d447047d7828a3e6a3e6c94306e91f061978ced04b913062608a830eea3d2231ec13502091046398835481eb03d4208457d998230e431e857c8f071784437478186e21ff23bdc25f19511dde1b88ec08267021404481328d27176434987d68ebb24ec3308f028ce70a3438586728e57001447b472983b63d7236cc13503e61caa366cf13065e145476446a195762fd4570469b85d236122f2c0271212113c1ec85e48cf3113c2f2cfcb05390d3e1a785e48af304d42bc46778a7a277a2cbc6310c09148e009801d04521f521a7c2b9069e234a287ca1d07f11366431865f01851166044808510c613b422c816288c73b4c36c40ad826a02b2220c1f520050fb622083ed0e2d0f9e33789be876b0e5c14e42c98a1e298a163c30111062472157c2af058e0b7c164419b8336148a11acbdb192908266458d9a81eb0a6c07a416782ce058c0fbc085135906e6479899103ee0f94213899b124e138c0dc89ba83ef26442eb88631366266c49386fd03e205044dd816f037207044e084ef1e82033444a897d015626fc1c9918d0f1a1e3c08f88070f0e123424a84690c0e186c31184bd03ee2fdc72141c191561f0479541b98856109c05584ef161e27020a0c4e30b2d03362778609161502d6130853d04f9016602c80c71492009c481885900b209d413d823510c602d406084ed02820214412802f0ad20d3c07780cd1f1a08247e784c9163503be0598834819b28ac09a805904f607cc01388630182050404288250372135c11a829700de240c4e580cd04f20ed452c80ab14b619e44f68a3307ce31b440d88110e521dec07781c11fc20b446ff43e794663aca0a0c14100b10ed61da8a43004e240c02c80c708b629221dac2350543162c3d9423580b2009c4818a57018e11745244141826a218c0a0823482c304d40f988630282058a047cbf9182208ec5f44059826a34a40398a55011e1a6c18c877706b2058452189ed00b2284c197899b06de28ac41584d7026a125202cc7770d36)) (q (ReplayFast.packedGroup 6 0xfde47e845f14490b363d68a74858723bc1618c6705c60b34650412591d2240448681c1120d023e09282d1011d0ece0f98753113d030e0128015018505b60b681cc846f08dc5ce439f971e09dc57143518c02120444743358ade15cc4df420187660802179c56308d50b7609a8374859f03ec36e85df0c0a1af414e4295865e3ae4333855900e20a3c14381fb0b6a0a543e488988583046c41481bf07520d0215bc5df0bc225fa14acaf3109e22da136c70309b23922133cc6d14c21b7a130c483094d08166c280491b0107de12f8aa083cb0104013841b011a017c0fb820503ca023402f841b053a09cc8078684840b009c431829d04e61cf434241f7804e04d4020808d00be48340a8815b10c6079435d84870c3e12942ca8f6908a6207c2b2879d06462b646be8d6b2236099c079879a83cb13bc48441df92560b3c6b082e718b907766478c7283b316a434440c384c21a1204cc0b90d7d01b6681809d2405019e46c842a809303ec29f806700920862033c02710c603ec29f806700da02640b28adb007e185c906841b0bba22343ed882704f6112430a85e10a26030c92187970a7e164c92188631e160774334833e81871784289886301f614fc32d85e70afe030c160913311de0eea04cc06d00ce009c29f8045013222dc0ec808d0fb6016c30a41d980ce14fc04c88b700da164407d8cf1004e154c30a409980da0114033802710c603ec29f85e10bbe026492185930d72077c49a85570dae106c2ee81dd0cd215ec2134099826a079404c8ebf02a2055c02d88090985026607d80ae80db019c07d853f00da155c2c98099015e14fc0368067170502662ab863f03f20ada036c06700d901ee01392130daa1122036c02701f614fc03d87db0bba01b456d84490132164c2ca855509661314392406d804e177420d853f0fb6218c0208157011a35c4282805b0132490c2c9859503be15542f0866900da2bf43fc4099804e07e47fd407b804e03ec29f8cf1015e3fec3df844880db10ac222872480cf019c03d81f7040a009c431853f091204bc09b809904da09d476f858f053a10c42ab83a904c21794036409980f607dc04c82051d6a4334013886300ce03ec29f84890eb604bc2298f4706460764678827d04da3b7c30a426d8f8a2d320ecc13510c603ec0ab84350a0210746b58ff10dbd02660fb807b10c603ec0e781d903b63a5c04280410d9e166c04c827c83ef01ec10286ad0d4e12d4139806710c603ec64b85df0f0616ac0fb80ae848718ac0d2420580ce077e29f8f010be61892033c65b0cc2162c2c1807b10c603ec29f81df0bca019c1ee84891d2e009c43187a9090e1fdc14e88bf089d077e32d86610b0601ec431818509122364213407b90c603ec29f816515b602141ec81df0b06162c330865b0af217941028463066a140c03d844903d210ac3fe827b226631b41038dff05ba35aa103c02717a5081607d81df0b16160c56d802710c6081c0c286890539077e07d816501120f640428adb0a7e077c2c08e7b000e177c43185e11276144c07d853f040a3b441348849005e09d4566842b0a9e1e4c7dc826d0a6a1b7c4a78d6a840b03ec0b2802710c614fc303856706a207cc1218c931f56226c5668abb0c4e120c21f84310756261c102895a8487009c07d835103e607442ef88630bc224ec289896b02ca14fc14a853504fa090c36d86a105e610fc2d68950852b03ec56d85df0526218c2f0893b0a2605940fa829486a3177c43185e11276144c07d896b15b61a7c385829595c2090e1518f0a83bf03ec0b28adb004e218c29f8edf0bca0df4141916505920a7430a829304c22d8a07dc0fb0cca14fc8b2866501f63c040ef866501f6218c14181dc83df077c07d88630cca14fc921854922c607720efc66501f6165429f802701f619942c785570cf2199429f80fb0b1e155c2aa916505063b7c01388631e020f34213808502b6022457d848d053a411440b41a5889a202c82940fb90c6199429f833101f617e444383050fa60a8c24b81dd237d03ee33283310286218c29f89970b0203ec3fa878281f7199419880fb0d6214fc0a189970b02218c3e2864706120bc418c86071e0a0dcc13d83ab1492256c4fa88b281f714fc33283310286265c2c080fb004e218c18c86070ace06942f087830bbe1f145a681ad09e613bc27286270eb60c2424181df07b2057404480f903de1adc40c820580aa1c3c15541ef87ee39ea0efc3c31d3e3b044a08c6d1b3603540ef40fb804e199429f8ebb200e2be480480171d3e219c102824301f63a5435884ef0eee07bc36f8c1b121d07be4a08b3481f707bc29f86650662050c8038017040a090c4cb858110c603ea102c53f1d76199426681ef066208141c18968840b199429f81ef1d7613343809007002e0cfc34090be83df3aec8048f3b0cca14fc0138edf176e17aa0efcbbb197a077c68741a58cca1fd442980710f0504860f881ef11d900d601a8c3c81f7149c3c1408b96de0b445d2406791b20612016c02d04f6006c03383cf143a009c14e83f90b0e12cc0cc872480cf00b400d85190a2e0814033886d0b0e009c1988309051e1d940458495004a005419882290b6608140ac85bd108a0402045c20510da0cc411486cf0929019e016806704f60a5414b828f003600b4184876508622422033c02d0036) (ReplayFast.packedGroup 6 0x196e43189628caf009c38b464d804e1cb202ac02700a9191e0138d0a8c87009c54b444f804e113a315c02712bd18964318aba8c13218c3da44b990c612e22eec0270bb90aae01382aa8c0b218c58145f790c61c4a2fac8630ed117ce4318af28bcf218c34345b590c6237a2d9c027136516b643186aa8b53218c444459f90c621b22cdc0271061164e43186088927009c249418590c606122c8c8630f91060643181808afb218c412457b90c6203a2b9c8630fd9141601385048adf218c3bf456b804e48322b2c027242512c643184b08abb009c473455b804e460a2a9c0272065153e01390e48a57009c70f452990c61cf205bc863016d14760138fcc83d3218c0f4450190c614a2064c0270191039601380e489f7009c47c402f90c600ba26fc02711fd108e431842289a7009c48c44bd804e23c225ac027120912a601389128933009c48b444d804e243a21bc02711e50fe6013890a877b009c475439b804e240a1c9c02712350dfe013891486972f8411c8bde862b26c449289b5161e2662043c0871b310bf665d82471b190ac634d8cb0846f22dc016c049005905b61bd816c83bb2dec02481dd177208dc5c541dd99c20772137c4bb08422e3a0f2c703155106ce7ed84d280bb010c046805b03ca22d410c851920120174013841b09f606cc137922117d509be046805b116a009c20d83311f5a2faa0f2c04304321464138827920123bf4046805d004e106c2ee84fb04ee06cc4ed854313ae0ac417e826f03ca175418a42fd95622c1458d88692406207c7d5910305f228ba158c9db004e073c4f0429d94ea290c19d8a6c836709dc0d9426f9dfa009c27d844c8367056c09a804303663bf4804866f03ca2c945588d6a83cb009c56482fc8367055c0218027201207942ee841b0a0a2ba476c4071809201c4020863e80e30f640d98595052e0f64030851d09220a740d985571d7e009c2ee80710f962b6c2ad896b2486488c47a81bf064609f41378ec1159235aa0d9c491053a1f2c24e81b307b2009c28e89e4853b0f642ab910f00c2009c75f815d05620cbc0fc8ed30bca10ac218872b09e20a743bd8d0885631f2c24e83d900c23afc28e859515ce0a6e2ca83310966194c40b834b04f9073e1388d0c839b009c29541af80922c1204dc1af0092026a0d7c09b039a0a6c13d85df119606bc057803f242617d20d7c09b04f6232c15892430e0219ac2ef81cf039a0a6c1bf87251caa49843a682d5035e074c07c8ff281371c04724829b0136342c1bfc4ef0399026e0e684ef06fe00fc13c8701052e073c14d8e1f206603e47ec809b04f61bac0518441161a15aa1bfc3e3039e073414d837f09de40ca1bfc37f0e02392458d83bd07890ca61938329137d0dfe0e7829b072640cc75f837e8727073c0e684d701561c0414d84e91c9243944a989f304f605bc59f8e67156207847bd437f8e020a5c0e7829b04f2392423189ef04f609d438b80c50dd605cc8f641cf89e607364b9827b08a6012441a417589e21c92067c701039e033c58285e3163617142668724819f0de40f8854f15620e4c3c787890f1a201c0e780cf24861c9414d85f512d2188c78286ba819f159c380829b0bea3f1402484df1c82439433a8683146205d453587870c521f4432b8a67019e10dc0e684990979073e2a783f90d02073c1cd87011c920b543408049248612a4277901508162bb40dd802506fd12a63808e490092171c2f7439b8e02392416a80492486171c431839b08922bb42778d7909290e6e2ab8384839f153c0f88ab107260fe434086830db61c04724804910c6171c408878f0f0e073c35d84d707361b9c6a689f113c620748ab439b8a9e0fe4341839a839f1a0c0e7839b86620a5c46641cf8db6171c3b2870110c63924024924305363a84254839b039e02bc3e385011e0a177425043f98e02392402485c7053606b41fc8641066202bc909807b00822b7a1fcc7011c92218c2e3881100923b6416a84b5035a190c1fc8553248609ec7a088fb09be46bc80b45538536177420d815b18890fe60a187011c920a6c1c283f9015e106c1b8871a8a9f1c04431854f0b8e392441587b50afe21f41c2807b015d153e43187250f6616142bf88010e2a1c9437184cc8a932cdc1c581f1121514b62798b4c89833cdc8be4411803a2d8a1f3c5db1b310d260ae88b50692228a111c28904be228a0fac64907cd058e431803f04ea1042082c8350092088a036c163020a103c0368725094e480a036c163020a218c036892882c7041420781630a2612920b1c1f3026a3e0c1914105820a07d4191851302c507d60f981351f05058e0f981350536167c09a829b083607d40b190b70bed07d60b181f50f6e12920fac10506460a5c0fa4163820a058c278894e82c713c42524105820a07cc09a886302c50416260851303e604d4296892f0982218c4948025010a02244128adb0e160ae4082837313f2262466d8277055e012405144c183e604d4252896b15b61302296c13510c600fc48f45138b16274a281c5750f5d13b63808880899b13bc32344c18d3e24c46be44a7807e27a2252c7250b8e129401f86110dd912960fc870308c73924392444d8646446a0d4c795035207e477e829b07761c0c270827b0af9111626084f6888700fc1e1895c887f0004057443595ce324a0b1c0b702c5)))) (q (q (q (ReplayFast.packedGroup 6 0x5d4072c13510cd011e02384e702ea05ec198836f008e068c45a80e501c623341b985dd0836017409a855109e22bb43fa89ae81cb05ec0f9804703460fbc2ee88b5052e03920bac04702f6068c0f98175116a141414b80110ab505ee02380050e0607cc09a817b0da607e42ee88d108c605f45fd417b800a05d602381750e0604d400885c71c92112474f83b282f313c40234005808e13c400241779cf601861dd873d0d86153c58f82cc800b011c09a81f302ee018404d81a1000a05e409f8145077e14844298b7482f3018472c84a70e4901860bb813503e63bec6938b4b1eda017403083310abe05e43f8881682f307cc66a84a3077e1484188417786621c942e3813503e605dc4688fd71a4e05e4394844b0b4a14b43fa8fad135d05de023814303e61b4c72c404782f6067419e8135118a07240f9832f008e06f444980c10e4a0a5c2e38177160a1a243e38a1d0d6637aa023c17d037a026c76688c503de011c92190250d1e11b425984eb0c820eec16a88931bd5072609a819d118a0cf40de817b03e60cc43818279069e07240f784eb1d3e0eec0e5c6111cf507263818135033a224c231419d826a07cc13d81b702f210640ce81c90e06118c724846721c610aa0e4c27b026a0cc40bd8297119a219c20d8419067d06760f9813504f606dc0e4841902f206749218f050e4a102c3e3419d83f23a7a0bdc13503e605ec0e541918e7a0eec30582cc831b124c1de871a8247117c1cd410d851e0b8207fc22b04b903de67689e0817b144c2bc401f85720aec00f908a812b18e45d340398b0e00e4057808507b2055c44d8fab0d3a116438782690c4900e614b818d0b0e16fc56d816512d61d4c1ec8fab0d3a1b6c01c8639021100e67c68323068900863ca83e2800f001c01083e2800f0084003879502c90086003802107b239ec3ca8ada8043022403780070e76171c01084330bae20d458285e316361bc41ed8ae7012a07cc036857d1322055400088b50e62181c80380cb087a21cc01c80ab04ea09ec2d58fcf017a279c10440bd86be073a01cc0ff0632062c1e187fb007210541ac812b13f20a7c05e82ef0eda1e341c68058817b048c39787a708c102561ed8ae7160a171c41a8089000e1cec04a80f712d62b6c40f87c7125a02f425f83fd07fe04ec3b08da5230e0c8c633920312b60d5c1398191070d02f6003873b09ee259424a848d0756181c234894f017903de04a8b051f2a171c41a8089000e00840ae80f703b6043207bc5c7011200840ae81550e6202541ed8ae71636178c41a80070e7622d421e876f091a046c0ce409587b62c6c2e388350112008421985d7081e03dc395843d000210ac803827b04ea058c3dd91331b36335c2d88d91012a34da07bc5c700420224490813f004a2c6c34a83db15ce2c147ca8297106a001c39d87c707e603dc4b587d503aa0c8c12c861d060e0e7413d827513fa0b0a1cec40f06ae09cc05183878b9e35aa0c8c19116290d5e2eb8d831a62028c6588cf318290c1e051897c84b32e9c2bb83570689075613b827106aa40248998ba71b5d03de04488b502ba00043898b550f62401c3e680f704f904360c084f70f610376640823b189901e607580790f561192003c1370b8e0084003812f060d001e0038701026e04d42e38021021a037493080c8821b04d40ea84f681bb171c01080070e0204d41d5895b04b203740868d9684b3136c0eac93707fe2672086c135073903761c380dd008202ba06ec273000e1c0436885c70042043406e87c70b8e008400386d10e0209cc086838710aa02ba086c135114a00bc086918a800f171c2f18049000e0754020843e800f171c2f180490b0e160439d80211196001c3cb813504b202bc0a891330b7632d23cbc5c70f2a178a1c3c13702b2054c2e38021025e1cc20eac73b0b8e178c0108587000e1604139879702b6054c0ac81d507ba0cc43c9843d070d1e5e2e389f7015d1e5602480008f27042c39847898c4e12ca3c1c0151d6d1dfe5b0842117991dde147825c8ed7026c07c80fb0ed10ef60f883bc806b214401a476987c621920e7c44d1e662922013c027039d1d864318db48a93009c2a44125804e0492166c0270599110e01384428243009c090412d90c604b2167c027059d1d76431875c842f218c10b40cd90c603323a2c0270f9d0fb601383ec82cf218c0b341b9804e06e237bc0270ded040601381008e7b009c7e243f7804e0fda264c86309911ce643189dc8e63218c422472d90c61d82395c863139d1c7e43189ea84b3218c12c471b804e263238bc027227d044643181108e2b218c4d6471390c6267a1eac02707a9098e01382628e1f218c3b54561804e1582386c0270e191c2e43187448ddb218c69c43bb804e0eea36bc86311f5184e43186128dab218c49e46d3804e235a34cc0270d311b3e01389748ad3218c2b442c990c60b22361c0271ccd064e01381928d83218c41e45eb804e17aa35cc8630e610e0601383808c2b009c30a45c190c6170227ac02709e9106e013841a87d7218c1f54401804e10021c3c863070d17f601385fc8d6b218c38f46ab804e2442354c86311b91a864318c3a8d3f009c6b2443b804e10ea34ec8630f2d1a6e43188ae8d13218c6b8468790c635e233cc0271fb119ae0138c608cd3009c5144665804e233a330c86315b1) (ReplayFast.packedGroup 6 0x386c4668469092e2a1c7df88371e3629fa0cac047082a026c02085dd008e06540fc81cba48603ec25041a9899612320cac7250b8e01b404d804100ba177402383ab224e20d40f2837701ea13dc3ba84c7047622d423c885308d5058e023827c8137023402d856b1cf61c92036c17500d9011e0e58195007e058c02e861701360fb416681a9008e1b0c15880fb04f6110c4a9836b1a490ac60d4819502c6072c13d815b00ba00bc1dd41a982c606a40e5873d01360b3436182b1077609ec88642b1832a058c0e5806d0d86026c166803f07da017430b827b0092110c58a836b12a506a60ca81630396017413d83bb0f6601240d4815b005d072e0ca803f02c6023402d81ca82c70a8413d8195010a058c2c08587056201b4003809b0bbe012413c85e104ea0bcc4b5873510b627b44be9133168235aa179c3030329058e13d82b106220bcc0ca808500da001c04d8b05163609e40b1831f000644cc65e431f810a02e43b0802b17ae0f6c3cf8426862306540428007060700fc0ab81510a7a0a5c20085f485e706541588b1b07b602140b18b0509ae0bcc573881e85e7065466d82f285f7109449642f3832a0ac4036809b226609e40ca806d01562c5457a42b18f2a2c140ca88b9000e00fc04d800110a604b404283c107b506560ca82b10f2a02ba158c27b052e0ac405781950a1e3ae418080fb04f21bbc1dd42b184f602bc0ca80d101362b2415680af032a03ec13c816901362b245dd8d0f07d232f2156cbbb07a6365212dc6c7077108465a88ba0839b2eec1238d98832b084484881951d3e026c072827b039a44cc58d87a2839b02bc07281cd04f6065479d821101362eec13c80210922096c2e3874d084a1de20e6c195042212520cac0af0f660b6405c8135008a09e4108809b025e0f8c5828ac904f647ac5dd825b0b8e1a240e6819484b7366439e8657048e32aa108c3e30f66039404d8b1704f62b248f58bbb1b32269c1238cbc840b146c03a856083ab2d044f641cd9e5e00ac05d41b389ee00040c081b28343187c188419780b225320c3c4210ffe38e20b3c4830001027e3af87f4813b02740644071967a3ad412f825c805f1244275873500e2046c414860302aa057485390a3030e015c04f834907de00bc34c8c4503a901c6275811b1052180c39a8d23060218e4038854502ce097412f86bd04fa00fc34241678e6a13ac31c80710a8a348c4148603065e2cf400087d3000a1774308849f02ce10b4883416787d61a2c5da8ace82c30bdc15e40b1865e06fa02bd0f304b900f67aa818c80772ecc058800b0063360c65880491b0a00c460a92030076179421580571c66068439f86971c0e35ac1398d31007a43fa02bccb10a620ac45938c671ad601040a8812f02ae21540b3877d03de445201dc0491b0a360c65885d7052e177c2f0803b00ae14c41588b2708de319c6b589a913164454020812f02ae2cb410c85050efa1f642644031809232c46c1827b006235ac0368b19000500ee01d8e3316a21d0c6988e2704e638ac6b540318bca103c024827504f600c46c2403d84fe0972018cd311ad616743f4825d04fe1d42005cbb30162002c01e8d811b06176c1e88a70801700f46c08cb102c2028c1f686cf0062010401f88d518ce30541ab874704e61ccc391800b1ad505860b086170d96177414b8ae71e72147c03d8b6282c31b2c3928ae700f500f601e8cb1032e05849018d83182a073413982051a61073601e8cb1032e0584108827c82c3058400141979b02360c2ed83c319620ab468380a305f60c7c3f187df182a1d2471382751a620c0c8978d03083a0734633403d881e32c46c18197014600f460a82051a62084623883da840b32c46c085db06061f9470390ff04fe2efa01ec05f1b02176c207803f04ea34c401e815701720f6c17985f4807b319c01e821116a1065e6c08d83081e32c415683c3063e30542ed82751a620c0c2ce81970fce3d4413f860f1aee0bec50e8d0681632ecc048cd8304f2305490180b10122176c77e8d80816314e42998204812309dc1388d6b1a6216740488e2d0fca1fac703872304b6407405883331a96152c633434f848e34721a2ca810f862a32076ca4912b629c425a80ed0dfa21fa19fc77b04b90cf63bd8816866f028445a431181ae48ac2bd8bc4845704241a940b7816e2b7206bc61901ae187c464867f0cfa17044324133845604ca136c5c704d9006e29f801a84331b4410c41d5800e075216ac00705a907c60f88a42860f0dcc30942e78d061e02170c0fb1765072628b81c885b304d438641d183a20b6215dc33707350a9e1ac884284d30b9c1534259870217a2115c15b0f79086636e84ce8413149c38f4203808208620f7c8852049075602e8550839f09ec101400d85ce00320e4c5270e7106f629f872c834314ec71985111e4903460de81a101f60cc40e4808501120f6436a8001050609742f280c71f96036c06841c9837a393419841bd834207cc09a832f0b1609743b3893f037a0e9472c858d038d06f607d8991000217920d0c17501f607cc09a859503420cbc12e8667004624fc0de8e59074a04fc5ba41bd975217942ee80c701a2259c07185d309fa1a7a0d0c13500ba09dc13c8dc282fb0f0c0ba817d10c906762e985d10a0d05f609a83c302ea13c44328f05112505ee2f48175808e)) (q (ReplayFast.packedGroup 6 0x4481280bf00920074023842b2486177c00a85dd08362d8c7d68565026e311200ac0110bbe0074023842b000a09f405392430dae2d8a002c0bf0022007420780470bae01740029243204a1b9c2a084af1d6e04a42da87d31dca03ec00a8017096604ac21584c51c420afc1f280d1086604145648bbb079229d4092807901b227ca010c01d008e45a2002c01d008e10ac21880050e0221a427480551639001605f801102860a5c0028e95230e0084803400580ba026c0088005159247ac4f9801114ea01745648bbb003a011c21583e516ba049407580d98e0e182c19040bf80220cc41918073015d026e02e80ae80ab0054803401180220154233407b992a32fc11a4067899a007202ac5c30b8a00440c290908023177c008804709a90046024801100aa007426c81fb0c12019c79e837480cf007402384c5085600540538eb702c50156381852f0ade011c0fc801d015e197c03340118b8e015403d8011089101ee2e38703003a3924023842b07e615bc29780550c1217cc2bf858503f616444178431074649640249017002601a475b8163035612440ac88ba80ab1c0c00e8e490092161443e811107e60b52018c0470bae12ec5c785cb028e061c5b58b688043004c104401d803a011c20a80bf00420364018804701ea01ec0448085000e0a5c07e805504fa199445a87131c8a1b7c79c8d2480ab0a5c07a807b000e0214044802102ba056c02a801d01361c0430f85a112961ac4353833102561234354888b0dc617f204dc02101ea01ec07e895b01b2021404480bf006200741ba8b1b07b606cc573809b173103f6010829701ea01ec00380850112292405f80550062011c099863d06e60dbc38b8359216e03f41978b1b00420c643af85b90c9a286c10e8803089903f6003803100420cc4429888b22e9015602a80bf817e191a02ac03101fa059c06c801d00aa03840ca872482cf03d407ec07b0002008206cc02101b201ec804800081b3036407ac031184e0f8c52f40d9808e007420a409b86e23c6c26d40318062007404d899d0e4900c601885df003a026c37b872507621f1c0e98ff281371e540104031804203ec04d4021804202bc0378031000e144c0c9800a804300c4003802080e701bc01d401d803a001c0398030817f001c07a40a38b8e2b9c1808449013f076c084407380e6007404f800700f603d40518c27000e297a051c04706ee1dfc1239126813f0074003807300f6171c023883504ee05d45648d9917762cd41ea8dfc80e700742e38007008e05d4039870304da18242bf865f0b0a20bc1ba870b0f0609f2039c01d000e409492180731ee612bc2a08eb70ab21554360869b002e388425940738bc200740039025248605d407d807b0b8e011c039815902a6027c05183b70b5204dc3c940a38d0e122c2f784cb113d027e00e90150b5206ea039d24301f63cec2248255097e1254248827d09ee229c24e876480ab011c137403180f602ba010c0af00de072c01d401d8e4a00740578021160a007406c802980de002a010c01d0042162c0c98031015e007614b8047013e0cc40a1801d1cd207cc26180a100e6101a00ec09f0662050c02385b7004209f400e8319014610142038dbf1692147c28b8527004a028435b81bb116a07ac3928167090203f40d484f70d621d94313830507c2015415586470ace0694014845109f500a602385d700522dcc05f860d030e105c1a541a98e4a0f8407d848e82cf027c19880a3080a2d2420380a1116a009402385b7004209f400e8cd50ca619047d68383072a1de415b89770c8d028e04f80470b6e008413e801d01460dc427286811c8227640d7812a8147027c19880470b6e008413e801d06ea30fc42382b3060a0adc39280470b6e008413e835906320f940c6805505561934829878f0f42028c19b87608147191c02383e1073e12ec1d08421087229ea04fc0470b6e008413e809f0146059c1ba868d0e4a00044aa875e82cf1804051c0470b6e008413e809f065e1c0c2028771080e2d243fc8527004a02842b681bb0c6a0d441ba409f808e16dc010827d06e639a40ba813503e606dc2868167014610146df809f0361028e0238072810309945dd401d804216dc023827d052e2d9c1e781d103520c04550801d0a3e0a8c23583750356106200ec29716ce16dc0d483011542011c010827d0b92102400a801d01423cd436a883506e90086051808100421c92040cf130a2e102404083368397011c0fc81928147028c05741a9845e3164116419595ce0f82051c0a300f62c1404880d9a45e064a051c047015e07e40c980908137000403dc04701b201ec901807b094a2ac404d845b0735026e2528ab100f6026c22d84d281370cb407a407b8136036439285c700f5026e0ca80a30136010406c8adb0e4a177425087c6832b028c036809b00820364252806f0a3e40a401d89870706127a051c7250b8e1294051855724861d72051c0d901ea017457380a281b301b404d80410bba106c39285c701b2065421e88b5039603ec41a8b1b013e102c80a81a8839726bc24f84910942127415141958bba026c02080d903ca072c0ca83c514bd079602381f903c9036639285c7008e03640fc846681b3017439280d90b8e485c22380f5032a2924036895b031a055418c806f150a297c4e885750df61ebc10e8a1b0c82) (ReplayFast.packedGroup 6 0x3043b58164803700440628045007e005c13c8e9f00e200048d980308023000406b827904ea004400e84ef09e6154c06486eb012e009401c82150c2a015400d8ede80ab012c02a824900c236141728cb080c30cac1948a2d126501561b081f480970004335403989120592012c01d09de0b6400e84f309de09d4012801100720124023c0010ed100e6000801d09de09e4018c4eb0cd5009600080c9012e154c375852b216e33bc10a8614803b000400e86bb0092186c3118453002209d406b802504ba0cc40a18031051a03fc11480050cc215a404e83f307c62782018c0011e761852012c01d08a609d406b82d9025e02e449b800104ba36ac198401d80021aec0248f6908a6004413a80d7060e09740b2812f1d2e1a147ef90cd1e8e37cc19183df21b605cc6b5401184ea004400e80b9107213bc2298f69004a000404286eb126e2b6c30a91bf1e8e336a012c001003a13bc7b48839002202e413a80d7010a1d840ad815d0dd612348df811504ba0a34095401d80021794008827501ae09e412e801d09e60bec2a9852b01f2000c09886eb139a00c42418529216e009444e40318e6a0a1450440258296198200ec00104ba114c00e80c30d0a185406481d31ed5007600086bb00be273437586710a5603e485b82c30cd50046000808d0c2e016c432800109de114c30a4007a00e1aea002c5010b56108a000c047003a3d0400e8005008e10ac5ae8031000200e400883e3011202141ed8715009600941fd80071dae12c42a280550121001e008801d000a001c62a917480ab0014000801107b610d4191404b800a00445828007025a1e7a01cc2a1000900c600e8047000a10c400880070542120c018803390a645d2018c011160a3a8200ac563071202ea008c01100920074002804708563d0401c858b052e012c05780850e2a2e9c77085e10bbe1b1468284c880231e54002c01500220074023803106620c2400284b3052e0662002c297006200740bc818d002a004419883010632086c0028359143a2c6c01986f10e020dd40518109187e1b0c32b873d03b605dc28d82050a0500ce58d80050062005450e801d02f20044198830106320d6402389ef1c92178c14c80630b8600cc1ba8109187e21c40f38176806700440188b1b066200541848066806300540028011003a02bc20d805f052e0234118814d0882010428a85210a6a0be200ac015015e0054037803b0062004444a403180de005401d801100432adc0ea4015802a001400e8047004200c42ef8765086100c63808015003a004419892430db63c242da402180220cc401881e1002a03440a180fb000a0d6400e804706ea29d40108a15085610c42e383e507e2135c09280330aaa0c147b989a713e604240b581db0892157c66686211476182c08f887f12ad00ce0088331002a0344002814306ea28542594031802a004419880d10286001400e804701de0dd450a8021085610c41f283f109ae171c00280ef06ea063407d856700220cc418c83590bc212cc49a88c70c4e1904084816b006228244f68799222d00c60c685670062253452c900114ca296c52a8d611c020b44152403187161e343c788070f0e00c45558f29154500c688b86f3095a2a7a010c011066200140a1801501a20dd450a818d0ace0c641ac86c30e7a064437d838f0f1a201c3c48650802b001413b817500aa00cc08f8005004209cc00a8030806700540028011066200841398319031a050c5828317053e00cc2e5804709762e3c00e840f0bae051c71687e51c0e3ab41998b2f06e900ce00881e1000a0d644df8979097a26548d880cf0f1a041c53a403180220784019803118fe26fc4bc84bd132a182c0678a7480ab00840088331003a00143dd8143160a0c5c1398015081e011c2eb894b06ea0ccc4d38b8f097612dc2e54033934e011c01987bb003a103c2eb8b8f0976172c03d8211030e0ba45bf4021984e00560aa841b00da17740088331000a00740238b05052e0c5c0108401085610f41e285dd052e0014008833100da106c0aa8b05062e008400a84008043057400e8983068222d42fc837509da062200ac15500220cc45828317000a01b40c6815d02b6106c1ac801d008e171c41a83751e0a10ac15a834109ae138c21e8fad05f2181c14e4005800a005402a80610b8e20d40108ac9186a34944d34021826a008202ac07900aa001400e80470856026c14b896d04f9026e00280150a8a0074023842b0b8e0fcc04d83c50d0e13ac4f9409b87d63cba03cc015160a02fc008801d008e029c429846b00c2171c2248f2f029e0984218406180220054053801d008e1cf41dd865706560b34361836908622d7426b806080ab005405f801106020c2c02a8079052e026c053c20f1069026e00e804710a61fd4208823080f32c14008801d008e171c41a885308d611242188261070901565738079002a00741dd80e107e6171c43480bf06160c0400280471f9611240e9827d00aa168c77d8ac90e3101e600a8869017e0c0400280110e6a2b9c02a873d0d8644341664055821e171c09b8688802b0054573801d008e004400a85571e0610ac1f285e10bbe001405f827d052e41340828055015e28dc0688ac9177601e418282ad159204944f980eb17d901e6187812a80ab004400a8557008e001405f90290abe11d414d8ea0802b))) (q (q (ReplayFast.packedGroup 6 0x3cac1c9802b09be0d747e38f3f1b3100ae08b801c8017011c19690530f1a201c05180550786023432a81a50486193c3138191005602741e9845f0f5e12a4005821b067a386a015c047078601c408e807508aa196401587af00f2086c3bd889680bb0f0c08240298786023402e83c302fa007401480b680cf03c4584405d808e0ca40254059825e24dc3b08b86808f048c0a3804b032e011c4cd87d714a6016452d80d7100a06841b88a1314560c7426082ba80b3011c0cb818b00ce0e6c22e8a49013201643b0813f025e01b43898083075a06cc7648f39065e0172041c1c907b6167c2f3861d08fa0bdc2cb406d808e065c036818b0736019c22e8a4900b21a441ba80870b1202ec0a640598132050452a86910fae294c025805907ba28ac1d7893702ca0c6419785ed142501663eb83e301320f742f383af037a24dc74f8ba7045500b60168096808f019c4cd8a59008e0cac0254047828e0e6c22e8a490062111c1fa81231f960ebc78e8a55008e03ac0378059031a065c52c80a307c624dc0248c7914b62b245328402808f266c52c8571024600ec0b1803102b6057404480590736117452480a3028e3c74914844701c6087c52a8a53116a0454314871314560dec33d8841091a181c023808314b644cc2ec81c482c7048c1f1812307361174524814705c200c49148fcb088e0ebc1fa8177126e2e9c5b9804a829b3f2c01841239486048c0334139801a185c08c412d8d9200c208cc3970061042e07185d302161a8202ac64500a903be298850b0ea902a60cd804a814330340254061836e018204dc2af0095024e39a804a804b00945be407d9d4a0124905405d9dda18dc1d382b500b901b61ac80d7159205fc4f3405d81c6087c16480890b120f8a025c06d00962644025812d01de0504502805d1412033450589ed0dfa24e40e0816f07ca01f202ec04b01de05044f68a0500961be44c8893902de017403ec42708562ab426b80ab15923df202eca0507ca070450580251e81015e6548030801b003402e40558aea015a021c9670061009e29e8678801b4024138827704f2010c006883900aa01f4049815502b63c4c75b84950a2e138c74580a10062026c88c86cd0186009c5b1409b806201ec1988077004e026a050c8391e2612542718e8b1e26145c41c82790c8a01ec018833100ee3d6401380db16c5024e0218279001a015403e88390ff63adc2a18093025e36c2049c279001a021402a807d0ec21afc04987150855024e0cd80ee80fb2f042a591b280ab02140218713047e0d545e086dd00aa482c02180851782015400686a1107209e43fd8eb700fa036407c836d01dd01f6324809a80ab33bc0a6400d84f209dc3fd808504e2010c054815b092a003485186eb09ed0036054815b1e26145c13c827704e2058c050849103321fec4148181001a1ba46cc8d9b0bb60152006c1990272024c1338119173e003403e413982721b7a006c00d0d2e09a460340939ac231746af80931aad028605084a0830302a40ad8491105209dc0ef41639e26146428b808502b6057402188b50e2617dc451841503be27e2054c19904f209dc3fd808504e2010c33780a9047e3c4c28a816303362b6c504864903023d1c0b89133042a05d20c0c5d52265058e13b827101523c4c28a8043010a08fc0cc866f04f21fec08f812f0e2a055c0eb86e30eb600c4899814d0c921ba43398a09149a256c0b1894f030245c47bc834483af0544042871504ee09c40548f130a2a0664189817107b6075c013907683af3a8451084850201051606d8030815309e40218bc10ec202a442a82030a96145428c82171142262c25585ff103d02a65e087610ff61254248896b15b60bdc05484bf0902051422285d51c3a03d20eac1b90329074e40a8c7a83a313c424641cb851e0a347648633068d03a613f80308033006406480c11382187c0d080d70d5e20ec33685890c6215cc16481c9017633c200cc0bd0192266c0c680c10fae26dc4938141086e0dac0ca8f190f1e1e1c39b879106f21bd400c89bb01d20cec35182a9239e126c34941b788be134a02bc3350329011e27784e521121ac400d827d0092402402340018002015a076c00101d906ce000833e836300043bb40ff800203fa07bc00101ed06be00082368357000453840278002009a090c001024106a600087c0833300042f24195800226f20c9c0010e890406000810081670004059419180020fda0c4c00104c5061e0008362830b000438e4179800229da0bbc0010f4905d600085ea82e7000440640ad800202b20b3c00104b1058e000882c829f000430a414d800213d20a5c00103ad034e00080d2823b000408e414780021aaa098c001079904b6000869e8253000421d4111800222da083c0010cd1041600085e881fb000462b40f98002190a011c001004503d6000844e81df000410340e1800225ba06cc0010c55033e000837c819300043b140c1800216ca05fc001050502ee00091a4815f000461740a780022eda051c0011f11027600089e08137000428e409780023b7a048c0010b1d0236000859480f70004382407980022a4a038c001093101b60008a0680cf000452b4063800228f2030c001154d015600089fa807300044e340318002097200fc301003d009613d801a803b0004432401b80220114062801b007e) (ReplayFast.packedGroup 6 0x11c33783291afa00c40878069051a0a3c086830b061a067c036837100f501b641483750eca122a034c00304162dec6498c2080cf012c0018b7105be2c1a029c05300ce03ec00183e300ce09cc034904300d901a6033803100a6021444180690ebd0216033805304e60c0402b8663006203ec4a588db118e20a41ba81d10e49014e13d80670096021410581690136014c1e180ad20a20fa4026909b015502b61e1804b010a000c1ef81d31cda192c055409b8096021412382390062074c16380aa80a7019c02580850136074c029864b015618b4248409b81360232055cd2105d23122029c0670096074c1058003006a05a4109873f0e9602140568e6d01560ba46168d2100a6089c17881bf1b8e09cc1cc810303863512055c04b015a39b40e9820b000600d40b482130e7e021463e8c7f01563122056c003063502ae3a580530a9a089c17881bf18ee09cc0c78c52810b000c5b782e9179d019e00181648083000c1058066807f082c01f40018bf200040ca89bf0df200c4042808902aa057418c806f008e0cc482180b504460c14302827d019602ac6e48436800317e40aa815d032a0cbc018861f015a198c32e804120420d3413e80010156166c18a40a380ca012a04dc32f1a4502661948046811f010c32b406584160ce202fc00b097a06540aa815d006205ec22b89a30086038c2e9805f11621684019c07b068d008614980308007000c064800303aa000c082400f92ce0272001c00300ca01ca001c03102ba000c105800f00420224042808f0662410c1828033051217ec3024033801e082c0018021011e0cc40ad815d04fa00cc0898341236500ce13e8031011e410c654833101120ea408d87f3085201244a58032811f00c40ad832f037e010413e9181110622d4148875f0921010614480e7116900860078021001e012c0ad820b0082023c0174041811a003c8218041083600c485b825f16210106007841b0dca00c40ae80030416094413e80210662023c85b894b06820a44020408f811a106c372803102b6151417b89930d7a010603d897e8043106c0ad832f02c1003e025815502b6057418c80030416003c4e480990c0e0124020809b062e023c010862704a209f41ac80af008e002c2a4878d100e00c40108251195206ac0bc827f0146115c26e8a68813705740ad800f1392002c02081ab00960c64023806f043604e41ac85490f1a1d3c12685db137101060258099009200c40ad8003041602dc01080a1072d0086105804104e61c2411d802105c6026a010cc6d05960082020cb89008208ec19240b78096003c04c804900620554001820b04a209f405080430ca60bfc8ba40af81ba30c46b340a3a1fe1d5c39184210eb1028604285a1051a22d4099871306e9023e105808e8133056c17a400f8096082c0ad8621066200c40aa815d0006082c30f800f00b609f405a81890512097c14587610d4a22a202dc331015a022430f8663006205540ad815d04e60dd40e5871303660d9455085f1116a1b7406d889d081a120c21780f4801f0cc430f8663009200c40aa815b02ba000c02d80970d96208414681cb116a068c007848c812f010c04e405b809600c4105839701310106675823b1a5900fe01f82e301a900fe67a8c6c804301045c84003804201bc02d803b007e02140aa80030096016c010806f007622e43b0815b02ba025c024803101420a3408a8cd5012b025424640a1804201bc01d815b012e012413d809881370b4467c409984161d0204bc02100de00ec13d820b02b60ce40254003800615a401880e301e902561ed842510ad01e61c590af0241016e75f805b0c2e00c40a780698ba60272010c245004209ec6cc82d70095019602383270095008618c806500520082032c03f0c7e01860a6809c80b32ecc0758720808308ec62340298052010402c402980820f74024802900c2028413c809680c300a4018807d23a2012455f8079021e3aec0328061057218dc04a406584ae0e5a014c07901323aec0248abf00fa00c4020802900ca0e5c6f987dd008a20cc452882924c207f2032c03101ae0184452804508fe204c0ea80c8805301ac0328069025a00a204cc049013201e204bc04900f2162404b80999d76028204bc03100fa474455f854b072e09f403081890ae6025608786b505020ae203cc1650083012400683d90332010404a809a8083012c0068041010a055c0a88715085609ec29e88a5181901661ee8e9719e205940248abf00b233c407a80311e0a0ed427c405980922afc03e85830b120ebc3a6807900b21bfc2d687dd03b200c202cc7d700fa02f402c83c707fe13dc8bc81088107020c00e809d19e2059404384e100923c1455f848509461122043c27300c5020e046816507ba04c42a08083018202cc07a8f05090a07f459440839d2e3d540b283dd075e00c44b385d3104600b40d3821900f606b4186810880f3026402c4071812e02fc34d406d80ae0272031c0f700610186061803080bb02bc13881730525015613a86ed13020b6c291402b811a008c270898a805316ec7d7400b80c2011c02e832d014600c4014818d00aa0f0c0468129013a038c2e9800b00e201d43d7821b09f21dec6cc835d00c5002e1e1801d013a00c422383e51e3a00a40948061031a01740058607008e0cb4829878f0f0e0154046845f06fe)) (q (ReplayFast.packedGroup 6 0x7c04084eb0472169c0ac8294802b035c0088003041600c402585cf0dde00fc5dd80fb0cba056401b801507bd011600480c5017209d413d804f006204ec00880030416012c19886ef007e03ec0ac83df0216019c1848014801300240224053865201a460a91551d0a014a004c04f0022000c105804b001201ac018839700c203ec00f80a3010101ae139806b035201ac032804f009600c407d80930b12197c00880cd05ba07dc2f381fb03060b3c8718cc880d7002402580110006082c0358091013703ec00f8081047204642d3409180d6012c027913b013501ae025801100620cc403280fb00e2034428a809302b201ac01682290ce602161ba8083826e1ae2035c04b04e600c403280fb01260cc40a180111eb2037c06d893680cf3d6406f81e280cb013c030c00307c500d60088d55048e00d202ac0110006351c12380548013012c027800307c60f0c008800301f6351c032800900cd013e030804f04f60146036804a809f0184028827b01ae012c02780c5017209d40088003041600c403582a7009a2eec07d82390b4e0524041406b80960044105808480a3018413d804f018e09d4008808d0016013402582a71dce03ca027c0c704f6013c06b85cf134e000c156404f80960c6400584bd018e248c0f6808d032a09d413d80110006011c018836700f2115c5dd8d990f1e268c29b8fcb19524144035804f00a2073c0b6898e81170124077406180c2011602580450416004407784890861018603080110416012c0458090814708e42d340918122018405680d714ea082c13e800300620e5c12f8fff014502b602580910416018413e8003011a00c41cb825f0e4e03cc051c0371775027600883e9048e33fa04dc011007d024610580610022012c042c085011703ec377406184e6022c04680fb0062012c049809100c1024e00882f4812306d466c9258811709cc0188061036a022c0238359063202140d590af0f1e1e1c008842b07ca26441298a7506ea07dc4a98f2b14d9022e0428273006201840da80110662096c32986410ba6000c0728359009610c4215847309ae1d941f2812503e229d4539860b053902160018c2681073f2c04e406d80da0b2c6d3406d8022354416b8d4a80d300446c182c51abd011602280110b5e352a033c011184901960088c2880ab00446ae82d31bad014e69890ff1b05011616282d118cd00de0258011006e36641658d5c806f012c01b864b0096004404282cb19f500de008800323d60f5c1658d5a806b0044001808a805700440018bbb05c60b2c5b6401f981200460258011009200c4029820b0056007c0678035050e00e404981351a9a30e4851802d04fa011431780b909ee25944564035802200ac00f804b009200c40298003041600d401b8127195204d413e801b1592064c388401f802200c402a801f0022014c018820b072e0a1c02580490006024c014807d008a07bc4fe8d4d1d2e09aa02ac05301ae00440258047064e0124018820b006a00dc08f810f024e09f46548045026a138402c81bf031a122c0b58ac90716135c3c78fa101b100de001820b1a3231b41748710806b000c105823d05ca0772015c01100560124029808d032a012c105806900ca049c13e81b905b100ae008803100a600d4015801f8a4a007c48e85e7022100ae0298031002200d402480d701a2173c0018bbb041605a401583c300d900ae0298011009200ac051403580960124001820b003201f474b81ef1f863532008c04b0022014c0018047006a00dc736801f208605fc06b804d06ce0da41ef90db12b1013600181cc806f02ac01ac20b00221eec02980030e4e00d4198864501ae173c5dd8d9923d600dc82883cb009a151c1198090806b000c02987270062082c00887bb05e20c04197800b00aa17e401a8159044609f400d85cf012100d6029804b0416000c01a82130e7e1d2c041809080ab014c025820b0f76026a008c03100a6000c10580470096019c08780ad0f3a433412f90f304fa1224022805500223a5c25583550a46142475280b9065225946bf40ad8096011c001820b0cde0ca45d980ad04920b9417e40ad83ea1b6474b8361208a173a04dc09b012102ae0558239069d02ae0018b9281370b940018bcf07d23482048c00300da2eea041c2e3010631ea042c0030f09020e6248fbd16dd01a6034804a80db0fa46874069964e31a46ce40678096104c63382e31ad501661d481ba80a7014c087800300b21b94370803104e6019c4c581bf23020cc42908ea1037639bc14881fb07be018a033c0590062014c087806700d2033c0ac81370752260a034c05906021382033c00307c601640188301001d0166029827b0096011c034879d13163ebc290851906e2016403380290121019e1e1820b02d219bc0b8832901050166025800303de19bc0338329035629d46c2860b00b20fe2034c031008e014c025810f041601a4024816900da0f0c01480cf0652432c1b8808300f60432041c00317660fa4683406d80d2000c041406980060f8c0298069090e386c2fc9115219a0d0c24484d100060dbc4a586070096082c3dd803104fe011c13d907504e6043c08f8359053e06d486d81ab14ea1bf4036828d051e107c0f583910f1a1db41778327026e059a036c00304162dec1098923134a1cfc11281c080d3000c1f180530096) (q (ReplayFast.packedGroup 6 0x3c003801100963aec07d827d024e1bba009c025126d00460038135000e0044007865f06b2047c18c804b008e01e43c6876d004e0a7c2c48013059e01140dd8241008225a424285990201004e2c485830cbe07a40fd85e706e900461ac8007023e0c64025800f008e01e43c6876d004e0a7c139833102b201c40a985150022013c0a2804d126d00460168051004a0212003c00f01a2003c02580071d6e005c009801d01f600e41978f3b1d3e208c00882b903bd010e1978cde807309dc003c00f003a012c07d8006803b012c007801d1e763a7c01c8187014e05d201cc0fb09d600e406780fb00222f0415f401d8096063400780fb04ee18848218359053e0c6402380fd0f1a1db400e80431326041a018c29f004d005600a803080a7017401840518ce600c2027cf590061000e0019120809b037c0184045852200c2020c5cd006100fe0018cb6806f000c6574033800632e2013c00305d500961148030803b000c17640198006331a007c3e3000201cc025800f008e0c9c00c400f80960f8c000809900e500160018047065232c2000c00300960004002800d0836056c007800b065e00c454c817d0c22007401780d7235211fc67b401d8006002c197800d153237cc04b400f8002003c0258047003a0da40128a74803b000c00081ab000a011c37e800d06320e3465e80030002003c002817b00de0c643c6874f0496086c04b400f800a012c007801d0c3e00d200ec00f000a00c4000815b083600340258033005e007401390b6803b06ac17380f3003900ce001800506620c6402380010356003c0c691df0f1a1d3c018806f00661a9c3568077011e010c12785710e7900ce002800f001a012c0ad89930c41003e0018005000206ac006804b164a00cc007832f006205540ae80350cc6072c04b4035801a056c003c32f000d00ce0018001164a00140d5800d001e000c002804b066200040d580470dfa0c64592838d0f1a1d3c53a803102b60554006806f04e600cc310804f0436092c02f4033800606ac02386fd06320e343c6876d053e410c17680430c161cf200ec003001d001600287270002007400fc32f010d00760728004800f12440df8620800b001400f801d184e000413c8e790a2e04dc097803100b209c40038035065e018a003c16b1e1a04dc08f80071072135c07690150829007600188c30006001400081ab0066035c00e40338002012c01a802701e6002200fc01f0062001474f8f3b0066002c86d819d065e37cc0ba4033806209c4000804b00660cbc07b4033806a3f7c0798032806b2c94019c14b1b31009e018801b03fd007e001800511863cec74f80010096007c0138009002203ca013c01b0231007e001800103560076592800f87ce3312002c00306b200040258319008e00c413d807904e61e343b68005023e054c097813705d601641d4829f001e20fc07b400f826e24dc35c80a506ea238c00e400580060c641ac804700f21e2c3f7878d0eda00c413b80010096230c0d580050c0e0bb414f801f0c3e236c3af8a7506ea19d4346800e803f181c0d58f3b1d3e0c641ac804700f21e2c3f7827300620cc40a180371eb2188c0d88a7506ea042403d8ddd0cea003e28d8ea2800b09dc000804b0c42124405880312086003a000c01f07c600c4006800502b6012c0178047004e09d400d8ca900660004692836901f100ce0018b8c804f000c1f1815502ba00c400680b50ec2056c025827d0512044c5c6401f87c605540ae8031001a001405a87610112056c3b38119051a22c42b4811509720254013400587c6007c0218005132203d2002c00307c6012c00f804304e609ec1ac808902aa011c0ad831900f21e343b6802b0c0e0bb414f8005065e016a002c0030632011c1ac80790f1a1db430382ed053e09ec018833102560bfc7ac804f0dc618ec06d83a90c46001444e847b1e82101a015c08902ba00c40ad800d09220b04310401f84f6056c0ae876700621b2c14688b1014222d4099871306ea1d9424a4015808e0da41b380e10aba251c3bd8960802300c412f83550dba04b2004ccbd0007012c00a80110416022c0258015000609ec0364003802a01440158003041609cc3dd8c270012007c02580150022000c5d982c50441002602580150012268400c803104fe014c023402b802a010200fc19508ba01fa00ac04b005600240088003041600cc00a82d90136002400a82d9000604d4613804d0596007c105827d041a00440018047006211fc1ad8367072e097c30f8185013a2eaa019c035008a00c4068815902a600cc01f86670cbe0a340d881fb068e164c0d7403f801200fa019c15302b20344019404f86ea3d6450a809e80670234198803104e6013c14681b1005a0c24019404f8022000c4b386531eb2037c0e34045809e00d4018804704f60d64015831900120044001820b026a05640a98c2700f21e343b980550c3e198c32e804505ba080461f85bd10d5015609a8031066202ac14681b1061208a40dd80830f99013e02a802a808b004477683190012000c055821b1be60f7c4258a5d027a285a01ac03501f6024a01ac035005500fe4b380f4806f050c7ac81b101fe0c2432d87cc805700240644015802213fc01580fb048e2e42004c00904f60144027800904f602e406380c5008a005400880030416012c03280fb0b12) (ReplayFast.packedGroup 4 0x140008003001a09dc13c82710012184c003804b011a011c0748d6b06ce034c6c58c17001634d2003c00304ee0004004800501ae001c53a800f0095001e0018277008e035c00680010c2600245d98005000e47ac2e780750ab9003e02383691ad5002e0068b9717650026002804b0012011a003c5410092008c0b98eb71d76209c05480170579000e0058003000e012c0008005008e003c30980d7148e04141938036801f002c0018007009609cc1ac8047000a06ac000807d1eaa3a5c6788165007a047c78b878d0eda003c30f883b157e06bc010400f86b2011c0828109064e00c2001c003001701bc0258001000a011c0828327007500261938104800f001c002808c800f002c00281ab00022ac401f85db006500060008049000a02340258035000200140038ebb1e76014a003c001000a0234197804b0092008c003800913161bba004c0430095001e0008005003e0232002c00f000e00a4002807307b205340594005801e001c0148005030e3aec13880a702be0082002c04b001e001c0148004800f003c07d80070096056c006802b005d001e0038135001e0044003801301f611dc75d8ac90011004e00780070022012c0ac83311d76054c33b8013003a09d402b80fb003600540838018803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30256 : (runProg 6 (evenMask 217) (s30256,get4 s30256 0) p30256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h76 h84 h86 h88 h90 h96 h98 h104 h106 h108 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30256 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z6927 u108 108),Z1913,Z1913⟩,(R u113 Z2956 113)⟩,⟨⟨(R u76 Z172 76),(R Z4426 u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1141,Z5809,Z1141,Z1141⟩,⟨Z2135,(R Z7170 u118 118),Z2135,Z2135⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z414 1),(R Z4849 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z6408,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7330 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5234 u84 84) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6755,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2679,(R (R Z7649 u34 34) u98 98),Z2679,Z2679⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R Z5643 u48 48) u112 112),Z924,Z924⟩,⟨(R u40 Z1940 40),(R (R Z6993 u34 34) u98 98),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u106 Z3005 106)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4539 u48 48) u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,(R (R Z5863 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2235,Z7215,Z2235,Z2235⟩,Z3200⟩,⟨⟨(R Z480 u12 12),(R (R Z5062 u84 84) u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1399,Z6532,Z1399,Z1399⟩,⟨(R u113 Z2531 113),(R (R Z7361 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨Z706,(R Z5268 u84 84),Z706,Z706⟩,⟨Z1765,Z6790,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z7710 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4135 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R Z5708 u96 96),Z980,Z980⟩,⟨Z2022,(R Z7051 u118 118),Z2022,Z2022⟩,(R u127 Z3063 127)⟩,⟨⟨(R u86 Z290 86),Z4618,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,(R (R Z6063 u34 34) u98 98),Z1287,Z1287⟩,⟨Z2327,Z7244,Z2327,Z2327⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5134 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1479,(R (R Z6559 u34 34) u98 98),Z1479,Z1479⟩,⟨(R u113 Z2571 113),(R (R Z7450 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3489⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5309 u48 48) u84 84) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R Z6837 u118 118),Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R (R Z7747 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4234 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1052 86),Z5758,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z7105 u118 118),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,Z3108⟩,⟨⟨(R u79 Z344 79),(R (R Z4720 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,Z6192,Z1304,Z1304⟩,⟨(R (R Z2369 u42 42) u48 48),Z7287,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5171,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1506,(R (R Z6721 u34 34) u98 98),Z1506,Z1506⟩,⟨(R u113 Z2635 113),(R (R Z7596 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3543⟩,⟨⟨(R u79 Z751 79),(R Z5520 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6885,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u88 Z2903 88),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1920,(R Z6941 u108 108),Z1920,Z1920⟩,Z2972⟩,⟨⟨(R u76 Z182 76),(R (R Z4456 u48 48) u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1158 88),Z5814,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2181 106),Z7177,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z4864 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,Z6428,Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z7340,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨Z669,(R (R (R Z5243 u48 48) u84 84) u112 112),Z669,Z669⟩,⟨Z1619,(R Z6762 u118 118),Z1619,Z1619⟩,⟨Z2687,Z7684,Z2687,Z2687⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R Z5654 u96 96),Z960,Z960⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6998 u34 34) u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R u63 Z3024 63)⟩,⟨⟨Z244,(R Z4546 u96 96),Z244,Z244⟩,⟨Z1254,(R (R Z5870 u48 48) u112 112),Z1254,Z1254⟩,⟨(R Z2240 u108 108),Z7224,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3213⟩,⟨⟨(R Z484 u42 42),(R Z5070 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1407,(R (R Z6538 u34 34) u98 98),Z1407,Z1407⟩,⟨(R u113 Z2536 113),Z7396,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3397⟩,⟨⟨Z712,(R Z5275 u84 84),Z712,Z712⟩,⟨Z1789,(R Z6813 u108 108),Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R Z7730 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4146 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R (R (R Z5721 u48 48) u96 96) u112 112),Z990,Z990⟩,⟨(R Z2028 u104 104),(R (R Z7058 u34 34) u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3086⟩,⟨⟨Z295,Z4674,Z295,Z295⟩,⟨Z1292,Z6104,Z1292,Z1292⟩,⟨Z2338,(R (R Z7248 u34 34) u98 98),Z2338,Z2338⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z551 79),(R Z5138 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R (R (R Z6564 u34 34) u98 98) u118 118),Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z7567,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3496⟩,⟨⟨(R u15 Z732 15),(R Z5443 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1825 40),(R (R (R Z6843 u34 34) u98 98) u108 108),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2841 127),(R (R (R Z7759 u34 34) u98 98) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4250 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),Z5766,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,Z7115,Z2083,Z2083⟩,(R Z3118 u108 108)⟩,⟨⟨(R u40 Z357 40),Z4758,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1308,Z6200,Z1308,Z1308⟩,⟨Z2382,(R Z7292 u118 118),Z2382,Z2382⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5188 u48 48) u112 112),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1513,Z6731,Z1513,Z1513⟩,⟨Z2652,(R Z7632 u118 118),Z2652,Z2652⟩,Z3561⟩,⟨⟨(R u79 Z757 79),(R (R Z5532 u90 90) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,Z6904,Z1885,Z1885⟩,(R u49 Z2921 49),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z886 u22 22),(R Z5599 u96 96),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 Z1926 40),Z6968,(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z2987⟩,⟨⟨(R u1 Z200 1),(R (R Z4498 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1165 88),(R (R Z5828 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z7185,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3177⟩,⟨⟨(R u65 Z441 65),(R (R Z4879 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z6455 u34 34) u98 98),Z1389,Z1389⟩,⟨(R u49 Z2518 49),(R Z7348 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩,⟨⟨Z688,(R (R (R Z5254 u48 48) u84 84) u112 112),Z688,Z688⟩,⟨(R Z1630 u24 24),Z6768,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2696 u84 84),(R (R Z7689 u34 34) u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3619⟩⟩,⟨⟨⟨Z35,(R Z4006 u96 96),Z35,Z35⟩,⟨(R Z966 u84 84),(R (R Z5668 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R Z7029 u108 108) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z272 u22 22),Z4572,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1260,Z5968,Z1260,Z1260⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R Z7228 u34 34) u98 98),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,Z3222⟩,⟨⟨(R u106 Z492 106),(R Z5103 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z6547 u34 34) u98 98),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2541,(R (R Z7424 u34 34) u98 98),Z2541,Z2541⟩,Z3417⟩,⟨⟨Z716,(R Z5287 u84 84),Z716,Z716⟩,⟨Z1799,Z6818,Z1799,Z1799⟩,⟨(R Z2776 u22 22),(R (R Z7738 u34 34) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4186,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,(R (R (R Z5728 u48 48) u96 96) u112 112),Z1023,Z1023⟩,⟨(R u40 Z2034 40),Z7069,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z3093⟩,⟨⟨(R u15 Z317 15),(R (R Z4694 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1296,Z6128,Z1296,Z1296⟩,⟨Z2344,(R (R Z7254 u34 34) u98 98),Z2344,Z2344⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z593 76),Z5148,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1495,(R Z6583 u108 108),Z1495,Z1495⟩,⟨Z2619,(R (R Z7578 u34 34) u98 98),Z2619,Z2619⟩,Z3517⟩,⟨⟨(R u79 Z743 79),(R (R Z5477 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1835 40),Z6855,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2850 127),(R (R Z7763 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩,⟨⟨⟨Z147,(R Z4371 u90 90),Z147,Z147⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5783 u48 48) u112 112),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2109,Z7127,Z2109,Z2109⟩,(R Z3122 u108 108)⟩,⟨⟨Z380,(R Z4774 u84 84),Z380,Z380⟩,⟨Z1341,(R (R Z6254 u34 34) u98 98),Z1341,Z1341⟩,⟨(R u106 Z2392 106),(R Z7302 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3264⟩,⟨⟨(R u15 Z630 15),(R Z5210 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1535 86),Z6745,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2665,Z7640,Z2665,Z2665⟩,Z3574⟩,⟨⟨(R u15 Z766 15),(R Z5546 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1899,(R Z6912 u108 108),Z1899,Z1899⟩,Z2935,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5615,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1933,(R Z6980 u118 118),Z1933,Z1933⟩,(R u106 Z2994 106)⟩,⟨⟨(R u65 Z225 65),(R Z4518 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R (R Z5853 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2193,(R Z7197 u108 108),Z2193,Z2193⟩,Z3196⟩,⟨⟨(R u65 Z450 65),(R (R Z4899 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z6494 u34 34) u98 98),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨Z694,(R (R Z5260 u84 84) u96 96),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6776,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R (R Z7694 u34 34) u98 98),Z2700,Z2700⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4036 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z5683 u48 48) u112 112),Z973,Z973⟩,⟨Z2003,Z7041,Z2003,Z2003⟩,(R u127 Z3056 127)⟩,⟨⟨(R u86 Z283 86),Z4586,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1282 u90 90),Z6018,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,(R Z7236 u118 118),Z2318,Z2318⟩,(R Z3227 u118 118)⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1469,(R (R Z6554 u34 34) u98 98),Z1469,Z1469⟩,⟨(R u49 Z2546 49),Z7436,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨Z720,(R Z5301 u84 84),Z720,Z720⟩,⟨Z1812,Z6828,Z1812,Z1812⟩,⟨Z2806,(R (R (R Z7743 u34 34) u98 98) u108 108),Z2806,Z2806⟩,Z3726⟩⟩,⟨⟨⟨Z113,(R (R Z4210 u84 84) u96 96),Z113,Z113⟩,⟨(R Z1046 u22 22),(R (R (R Z5748 u48 48) u96 96) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2042 40),Z7095,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3097⟩,⟨⟨(R u79 Z335 79),(R (R Z4712 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1300,Z6136,Z1300,Z1300⟩,⟨Z2356,(R Z7281 u118 118),Z2356,Z2356⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z603 76),Z5156,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1500,(R Z6688 u108 108),Z1500,Z1500⟩,⟨(R u113 Z2624 113),(R (R Z7591 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩,⟨⟨(R u79 Z747 79),(R Z5509 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1854,(R Z6881 u118 118),Z1854,Z1854⟩,⟨(R u40 Z2862 40),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3792⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4388 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5788,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u106 Z2115 106),(R (R (R Z7132 u34 34) u98 98) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1357,Z6292,Z1357,Z1357⟩,⟨Z2401,Z7321,Z2401,Z2401⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5225 u84 84) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6751,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2671,(R (R Z7644 u34 34) u98 98),Z2671,Z2671⟩,Z3579⟩,⟨⟨Z811,(R (R (R Z5555 u48 48) u90 90) u112 112),Z811,Z811⟩,⟨Z1906,Z6919,Z1906,Z1906⟩,(R u113 Z2947 113),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1917,Z6929,Z1917,Z1917⟩,(R u113 Z2958 113)⟩,⟨⟨Z174,Z4432,Z174,Z174⟩,⟨Z1142,(R (R Z5811 u48 48) u112 112),Z1142,Z1142⟩,⟨(R u106 Z2168 106),(R Z7172 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4855 u48 48) u96 96) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R (R Z6410 u34 34) u98 98),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7331,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5236 u84 84) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6759 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2681,(R (R (R Z7650 u34 34) u98 98) u118 118),Z2681,Z2681⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z5645,Z934,Z934⟩,⟨Z1944,(R (R Z6995 u34 34) u98 98),Z1944,Z1944⟩,(R u106 Z3008 106)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4540 u48 48) u96 96) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,(R (R Z5864 u48 48) u112 112),Z1238,Z1238⟩,⟨(R Z2236 u108 108),Z7216,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3201⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5063 u84 84),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1401,(R (R Z6534 u34 34) u98 98),Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R (R Z7390 u108 108) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3378⟩,⟨⟨Z707,(R Z5269 u84 84),Z707,Z707⟩,⟨Z1786,Z6792,Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R Z7724 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4136 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,(R (R (R Z5713 u48 48) u96 96) u112 112),Z984,Z984⟩,⟨(R Z2024 u104 104),Z7052,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3068⟩,⟨⟨Z291,(R (R Z4634 u48 48) u112 112),Z291,Z291⟩,⟨Z1289,(R (R Z6064 u34 34) u98 98),Z1289,Z1289⟩,⟨Z2328,Z7245,Z2328,Z2328⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5135,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,(R (R Z6560 u34 34) u98 98),Z1480,Z1480⟩,⟨(R u113 Z2576 113),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3491⟩,⟨⟨(R u15 Z727 15),(R Z5418 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,Z6838,Z1818,Z1818⟩,⟨(R u127 Z2834 127),(R (R (R Z7754 u34 34) u98 98) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1053 86),Z5759,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R u40 Z2052 40) u48 48),Z7106,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,Z3110⟩,⟨⟨(R u79 Z346 79),Z4722,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,(R (R Z6194 u34 34) u98 98),Z1305,Z1305⟩,⟨(R u106 Z2379 106),Z7289,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5179 u48 48) u112 112),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1507,(R Z6726 u108 108),Z1507,Z1507⟩,⟨(R u113 Z2636 113),(R Z7603 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩,⟨⟨(R u79 Z752 79),(R Z5522 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z6891 u34 34) u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R (R Z2906 u104 104) u118 118),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z5583 u48 48) u90 90) u112 112),Z864,Z864⟩,⟨Z1922,Z6945,Z1922,Z1922⟩,Z2978⟩,⟨⟨(R u76 Z185 76),Z4462,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1159 88),Z5815,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z7178 u34 34) u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z434 65),Z4866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6432 u108 108),Z1381,Z1381⟩,⟨(R u49 Z2511 49),(R Z7341 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨Z671,(R Z5245 u84 84),Z671,Z671⟩,⟨(R Z1627 u24 24),Z6763,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2690,(R Z7685 u118 118),Z2690,Z2690⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3959 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R (R Z5659 u48 48) u96 96) u112 112),Z961,Z961⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z6999 u34 34) u98 98) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,(R u63 Z3025 63)⟩,⟨⟨Z247,(R Z4550 u96 96),Z247,Z247⟩,⟨Z1256,(R (R Z5871 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2241,(R Z7225 u118 118),Z2241,Z2241⟩,Z3215⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z5071 u84 84),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1409,(R (R Z6539 u34 34) u98 98),Z1409,Z1409⟩,⟨(R u113 Z2537 113),(R Z7397 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3412⟩,⟨⟨Z713,(R (R (R Z5281 u48 48) u84 84) u112 112),Z713,Z713⟩,⟨Z1796,Z6815,Z1796,Z1796⟩,⟨(R Z2750 u118 118),Z7731,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3696⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4150,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z991 u24 24),(R Z5722 u96 96),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2029,(R Z7063 u108 108),Z2029,Z2029⟩,Z3087⟩,⟨⟨Z300,(R (R Z4678 u48 48) u112 112),Z300,Z300⟩,⟨Z1293,Z6108,Z1293,Z1293⟩,⟨Z2339,(R (R Z7249 u34 34) u98 98),Z2339,Z2339⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z555 79),(R Z5139 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R (R Z6566 u34 34) u98 98),Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R (R Z7568 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5460 u48 48) u96 96) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1826,(R (R Z6845 u34 34) u98 98),Z1826,Z1826⟩,⟨(R u127 Z2846 127),(R (R (R Z7760 u34 34) u98 98) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4354 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1063,(R (R Z5775 u48 48) u112 112),Z1063,Z1063⟩,⟨(R Z2104 u42 42),Z7117,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3119⟩,⟨⟨(R u40 Z366 40),(R (R Z4764 u48 48) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1309,Z6212,Z1309,Z1309⟩,⟨Z2383,Z7294,Z2383,Z2383⟩,(R u127 Z3261 127)⟩,⟨⟨Z618,(R (R Z5189 u48 48) u112 112),Z618,Z618⟩,⟨Z1516,Z6732,Z1516,Z1516⟩,⟨Z2654,(R (R Z7633 u34 34) u98 98),Z2654,Z2654⟩,Z3563⟩,⟨⟨Z758,(R (R Z5533 u90 90) u96 96),Z758,Z758⟩,⟨Z1886,Z6905,Z1886,Z1886⟩,(R u49 Z2927 49),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R (R (R Z5604 u48 48) u96 96) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 Z1927 40),(R Z6969 u118 118),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R Z2989 u42 42)⟩,⟨⟨(R u1 Z201 1),(R (R Z4500 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R (R Z5832 u48 48) u112 112),Z1181,Z1181⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7186 u118 118),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3182⟩,⟨⟨(R u65 Z446 65),(R (R Z4890 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z6456 u34 34) u98 98),Z1390,Z1390⟩,⟨(R u49 Z2524 49),Z7350,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨Z690,(R Z5257 u84 84),Z690,Z690⟩,⟨(R Z1631 u24 24),(R (R Z6769 u34 34) u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2697 u84 84),(R (R Z7691 u34 34) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4008 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5671,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z7036 u118 118),Z1977,Z1977⟩,(R u127 Z3049 127)⟩,⟨⟨(R u86 Z276 86),(R (R Z4574 u48 48) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,(R (R Z5990 u34 34) u98 98),Z1273,Z1273⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7233 u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u76 Z496 76),(R (R Z5104 u90 90) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,(R (R Z6548 u34 34) u98 98),Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z7426,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3418⟩,⟨⟨Z717,(R (R (R Z5288 u48 48) u84 84) u112 112),Z717,Z717⟩,⟨Z1800,(R (R Z6819 u34 34) u98 98),Z1800,Z1800⟩,⟨(R Z2777 u22 22),(R (R (R Z7739 u34 34) u98 98) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4198 u84 84) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1037,(R (R (R Z5739 u48 48) u96 96) u112 112),Z1037,Z1037⟩,⟨(R u40 Z2036 40),(R (R Z7072 u34 34) u98 98),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3094⟩,⟨⟨(R u15 Z320 15),(R (R Z4696 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1297,(R (R Z6130 u34 34) u98 98),Z1297,Z1297⟩,⟨Z2345,(R (R (R Z7255 u34 34) u98 98) u118 118),Z2345,Z2345⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 Z594 76),(R (R Z5153 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1496,Z6600,Z1496,Z1496⟩,⟨(R u113 Z2621 113),Z7585,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3521⟩,⟨⟨(R u79 Z744 79),(R (R Z5484 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1836 40),Z6873,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2852 127),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3767⟩⟩,⟨⟨⟨Z153,(R Z4374 u90 90),Z153,Z153⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5784 u48 48) u112 112),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2110 106),(R (R Z7128 u34 34) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,(R (R Z6255 u34 34) u98 98),Z1343,Z1343⟩,⟨(R u106 Z2393 106),Z7304,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z632 15),(R (R Z5222 u84 84) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u86 Z1546 86),Z6747,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2666,(R Z7641 u118 118),Z2666,Z2666⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1900,Z6914,Z1900,Z1900⟩,(R u113 Z2940 113),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5621 u48 48) u112 112),Z917,Z917⟩,⟨Z1934,(R (R Z6982 u34 34) u98 98),Z1934,Z1934⟩,(R u106 Z2997 106)⟩,⟨⟨(R u65 Z226 65),(R Z4524 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5857 u48 48) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2205,Z7199,Z2205,Z2205⟩,Z3197⟩,⟨⟨(R u65 Z452 65),(R (R Z4900 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z6495 u34 34) u98 98),Z1395,Z1395⟩,⟨(R u113 Z2528 113),(R (R Z7358 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3357⟩,⟨⟨Z695,(R (R (R (R Z5264 u48 48) u84 84) u96 96) u112 112),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6777 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5694 u48 48) u112 112),Z974,Z974⟩,⟨Z2015,Z7042,Z2015,Z2015⟩,(R u127 Z3057 127)⟩,⟨⟨(R u86 Z285 86),Z4604,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1283 u90 90),Z6036,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z7237,Z2319,Z2319⟩,(R Z3228 u118 118)⟩,⟨⟨Z512,(R Z5114 u90 90),Z512,Z512⟩,⟨Z1470,(R (R Z6555 u34 34) u98 98),Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R (R Z7444 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩,⟨⟨Z721,(R (R (R Z5303 u48 48) u84 84) u112 112),Z721,Z721⟩,⟨Z1813,(R (R Z6829 u34 34) u98 98),Z1813,Z1813⟩,⟨(R u63 Z2814 63),(R (R Z7744 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4214 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5749 u48 48) u96 96) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2043 40),Z7096,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3099⟩,⟨⟨(R u79 Z340 79),(R (R Z4714 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1301,Z6148,Z1301,Z1301⟩,⟨Z2357,(R Z7284 u108 108),Z2357,Z2357⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z605 76),(R (R Z5161 u48 48) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1501,Z6714,Z1501,Z1501⟩,⟨(R u113 Z2632 113),(R (R (R Z7592 u34 34) u98 98) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3538⟩,⟨⟨(R u79 Z748 79),(R (R Z5510 u90 90) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6882,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u40 Z2871 40),(R Z7796 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3793⟩⟩,⟨⟨⟨Z164,(R (R (R Z4406 u48 48) u90 90) u112 112),Z164,Z164⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5792 u48 48) u112 112),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u106 Z2116 106),(R (R Z7134 u34 34) u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u88 Z393 88),(R Z4825 u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1363,(R (R Z6310 u34 34) u98 98),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7322 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5226 u84 84) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6752,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2672,(R (R Z7646 u34 34) u98 98),Z2672,Z2672⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5556 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1907,Z6920,Z1907,Z1907⟩,(R u113 Z2952 113),Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1918,Z6931,Z1918,Z1918⟩,Z2961⟩,⟨⟨(R u76 Z176 76),Z4450,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1154 u24 24),(R (R Z5812 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2169 106),Z7173,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z420 1),Z4859,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1371,(R (R Z6411 u34 34) u98 98),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7332,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u79 Z659 79),(R Z5237 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6760,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R (R Z7651 u34 34) u98 98),Z2684,Z2684⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R (R Z5647 u48 48) u112 112),Z940,Z940⟩,⟨Z1959,(R (R (R Z6996 u34 34) u98 98) u108 108),Z1959,Z1959⟩,(R Z3013 u90 90)⟩,⟨⟨(R u65 Z238 65),(R Z4542 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1247,(R (R Z5865 u48 48) u112 112),Z1247,Z1247⟩,⟨(R Z2237 u108 108),(R (R Z7217 u34 34) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3209⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z5065 u84 84),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1403,(R (R Z6535 u34 34) u98 98),Z1403,Z1403⟩,⟨(R u113 Z2533 113),Z7392,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3380⟩,⟨⟨Z708,(R Z5272 u84 84),Z708,Z708⟩,⟨Z1787,(R (R Z6808 u34 34) u98 98),Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R Z7726 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4138,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,(R Z5715 u96 96),Z985,Z985⟩,⟨(R Z2025 u104 104),Z7053,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3071⟩,⟨⟨(R u86 Z292 86),(R (R Z4636 u48 48) u112 112),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1290,(R Z6096 u118 118),Z1290,Z1290⟩,⟨Z2329,(R Z7246 u118 118),Z2329,Z2329⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5136,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R (R (R Z6562 u34 34) u98 98) u118 118),Z1481,Z1481⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7452 u34 34) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3493⟩,⟨⟨(R u15 Z730 15),(R Z5419 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1823 40),(R (R Z6839 u34 34) u98 98),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2837 127),(R (R (R Z7757 u34 34) u98 98) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),Z5760,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2053 40),Z7107,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3112⟩,⟨⟨Z349,Z4731,Z349,Z349⟩,⟨Z1306,(R (R Z6195 u34 34) u98 98),Z1306,Z1306⟩,⟨(R u106 Z2380 106),(R Z7290 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5183 u48 48) u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1510,Z6728,Z1510,Z1510⟩,⟨Z2645,(R Z7626 u108 108),Z2645,Z2645⟩,Z3557⟩,⟨⟨(R u79 Z753 79),(R Z5523 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z6898,Z1871,Z1871⟩,Z2912,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5587 u96 96),Z879,Z879⟩,⟨Z1923,Z6960,Z1923,Z1923⟩,Z2980⟩,⟨⟨(R Z190 u84 84),(R Z4470 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),Z5816,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7183 u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z437 65),Z4867,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z6448,Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z7342,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨Z676,(R (R Z5247 u84 84) u96 96),Z676,Z676⟩,⟨(R Z1628 u24 24),Z6764,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2694,Z7686,Z2694,Z2694⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z5661 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7000 u34 34) u98 98),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u63 Z3036 63)⟩,⟨⟨Z262,Z4566,Z262,Z262⟩,⟨Z1257,(R (R Z5915 u34 34) u98 98),Z1257,Z1257⟩,⟨Z2250,Z7226,Z2250,Z2250⟩,Z3216⟩,⟨⟨(R u76 Z486 76),(R Z5072 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1412,(R (R Z6540 u34 34) u98 98),Z1412,Z1412⟩,⟨(R u113 Z2538 113),Z7420,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3413⟩,⟨⟨Z714,(R Z5282 u84 84),Z714,Z714⟩,⟨Z1797,(R Z6816 u118 118),Z1797,Z1797⟩,⟨Z2767,(R (R Z7733 u34 34) u98 98),Z2767,Z2767⟩,Z3697⟩⟩,⟨⟨⟨Z88,(R (R Z4174 u48 48) u112 112),Z88,Z88⟩,⟨(R Z995 u24 24),(R Z5723 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2031 40),(R Z7066 u118 118),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z3091⟩,⟨⟨(R u15 Z308 15),(R (R Z4680 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,Z6120,Z1294,Z1294⟩,⟨Z2342,(R (R (R Z7252 u34 34) u98 98) u108 108),Z2342,Z2342⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5144 u48 48) u96 96) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R (R Z6567 u34 34) u98 98),Z1492,Z1492⟩,⟨(R u49 Z2598 49),Z7575,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3506⟩,⟨⟨(R u15 Z741 15),Z5464,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1827,(R (R (R Z6846 u34 34) u98 98) u118 118),Z1827,Z1827⟩,⟨(R u127 Z2847 127),(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z4356 u48 48) u112 112),Z139,Z139⟩,⟨Z1069,(R (R Z5779 u48 48) u112 112),Z1069,Z1069⟩,⟨(R Z2105 u42 42),(R (R Z7118 u34 34) u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u40 Z368 40),Z4765,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1310,Z6232,Z1310,Z1310⟩,⟨Z2384,Z7295,Z2384,Z2384⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z621 15),Z5190,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,Z6735,Z1519,Z1519⟩,⟨Z2656,(R Z7638 u108 108),Z2656,Z2656⟩,Z3566⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5538 u48 48) u90 90) u96 96) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,Z6906,Z1892,Z1892⟩,(R u49 Z2930 49),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,(R Z5606 u96 96),Z888,Z888⟩,⟨(R u40 Z1928 40),(R (R Z6972 u34 34) u98 98),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R Z2990 u42 42)⟩,⟨⟨(R u1 Z213 1),Z4510,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5833 u48 48) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z7187,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,Z3194⟩,⟨⟨(R u65 Z447 65),(R (R Z4894 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z6472,Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z7351 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3345⟩,⟨⟨Z692,(R (R Z5258 u84 84) u96 96),Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6774 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2698 u84 84),(R (R (R Z7692 u34 34) u98 98) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5676 u48 48) u112 112),Z969,Z969⟩,⟨(R u40 Z1978 40),Z7038,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u86 Z281 86),(R (R Z4576 u48 48) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,(R (R Z5991 u34 34) u98 98),Z1274,Z1274⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),Z7234,(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z5105 u90 90),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1452,(R (R (R Z6551 u34 34) u98 98) u108 108),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z7431,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨Z718,(R Z5291 u84 84),Z718,Z718⟩,⟨Z1808,Z6826,Z1808,Z1808⟩,⟨(R Z2778 u22 22),(R (R Z7740 u34 34) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4199 u84 84) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1038,(R (R (R Z5743 u48 48) u96 96) u112 112),Z1038,Z1038⟩,⟨(R u40 Z2037 40),Z7079,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3095⟩,⟨⟨(R u79 Z328 79),Z4704,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R (R Z6131 u34 34) u98 98),Z1298,Z1298⟩,⟨Z2347,(R (R Z7256 u34 34) u98 98),Z2347,Z2347⟩,(R u127 Z3250 127)⟩,⟨⟨(R u76 Z599 76),Z5154,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1497,(R Z6624 u118 118),Z1497,Z1497⟩,⟨(R u113 Z2622 113),Z7587,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3522⟩,⟨⟨(R u79 Z745 79),(R (R Z5499 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1837 40),(R Z6877 u108 108),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2855,(R (R (R Z7766 u34 34) u98 98) u118 118),Z2855,Z2855⟩,Z3773⟩⟩,⟨⟨⟨Z160,(R (R Z4378 u90 90) u96 96),Z160,Z160⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5785 u48 48) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2112 106),(R (R Z7129 u34 34) u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3124⟩,⟨⟨(R u88 Z385 88),(R (R Z4809 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1355,(R (R Z6256 u34 34) u98 98),Z1355,Z1355⟩,⟨Z2394,Z7306,Z2394,Z2394⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5223 u84 84) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6748,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2667,Z7642,Z2667,Z2667⟩,Z3577⟩,⟨⟨(R u79 Z786 79),(R Z5548 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1901,(R Z6915 u118 118),Z1901,Z1901⟩,(R u113 Z2943 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z5623,Z922,Z922⟩,⟨(R u40 Z1938 40),Z6991,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3002⟩,⟨⟨(R u65 Z227 65),(R Z4534 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5858 u48 48) u112 112),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2229,(R Z7200 u118 118),Z2229,Z2229⟩,Z3198⟩,⟨⟨Z455,(R (R Z5059 u84 84) u90 90),Z455,Z455⟩,⟨Z1396,(R (R Z6496 u34 34) u98 98),Z1396,Z1396⟩,⟨(R u113 Z2529 113),(R (R Z7359 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3359⟩,⟨⟨Z702,(R (R Z5266 u84 84) u96 96),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6778,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7696 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4122 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,(R (R Z5702 u48 48) u112 112),Z978,Z978⟩,⟨Z2016,(R (R Z7043 u34 34) u98 98),Z2016,Z2016⟩,(R u127 Z3061 127)⟩,⟨⟨(R u86 Z287 86),(R (R Z4606 u48 48) u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1285 u90 90),Z6052,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2321,(R (R Z7238 u34 34) u98 98),Z2321,Z2321⟩,(R Z3229 u118 118)⟩,⟨⟨(R u15 Z531 15),Z5128,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z6556 u34 34) u98 98),Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R (R Z7445 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3465⟩,⟨⟨Z722,(R (R (R Z5307 u48 48) u84 84) u112 112),Z722,Z722⟩,⟨Z1814,(R Z6834 u108 108),Z1814,Z1814⟩,⟨(R u63 Z2815 63),(R (R Z7745 u34 34) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4216 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1049,Z5755,Z1049,Z1049⟩,⟨(R u40 Z2046 40),(R (R Z7097 u34 34) u98 98),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z3101⟩,⟨⟨(R u79 Z341 79),(R (R Z4716 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1302,Z6168,Z1302,Z1302⟩,⟨Z2358,(R (R Z7285 u108 108) u118 118),Z2358,Z2358⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z608 76),Z5164,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1503,Z6715,Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R (R Z7594 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3540⟩,⟨⟨(R u79 Z749 79),(R Z5511 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6883 u118 118),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2881 u24 24),(R Z7842 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3794⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4408 u48 48) u90 90) u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z5803 u48 48) u112 112),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u106 Z2119 106),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z401 u104 104),(R (R Z4834 u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,(R (R Z6311 u34 34) u98 98),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7327 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5231 u48 48) u84 84) u90 90) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6753,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2673,(R (R (R Z7647 u34 34) u98 98) u108 108),Z2673,Z2673⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5558 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z6921,Z1911,Z1911⟩,(R u113 Z2953 113),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1919,(R (R Z6936 u34 34) u98 98),Z1919,Z1919⟩,Z2965⟩,⟨⟨(R u76 Z178 76),(R (R Z4454 u48 48) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1156 88),(R (R Z5813 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2172 106),Z7176,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z423 1),Z4863,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1375,(R (R Z6412 u34 34) u98 98),Z1375,Z1375⟩,⟨(R u49 Z2509 49),(R (R Z7333 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨(R u79 Z660 79),(R Z5238 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1618,Z6761,Z1618,Z1618⟩,⟨Z2685,(R Z7679 u108 108),Z2685,Z2685⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z5653 u96 96),Z941,Z941⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R Z6997 u34 34) u98 98),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,Z3018⟩,⟨⟨(R u65 Z239 65),(R Z4544 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,(R (R Z5869 u48 48) u112 112),Z1248,Z1248⟩,⟨(R Z2238 u108 108),(R Z7222 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3210⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R Z5069 u48 48) u84 84) u112 112),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1405,(R (R Z6536 u34 34) u98 98),Z1405,Z1405⟩,⟨(R u113 Z2534 113),(R Z7395 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3392⟩,⟨⟨Z709,(R (R (R Z5273 u48 48) u84 84) u112 112),Z709,Z709⟩,⟨Z1788,Z6812,Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z7729,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R Z5716 u96 96),Z986,Z986⟩,⟨(R Z2027 u104 104),Z7055,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3085⟩,⟨⟨(R u86 Z293 86),Z4638,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1291,Z6100,Z1291,Z1291⟩,⟨Z2330,Z7247,Z2330,Z2330⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z550 79),Z5137,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1483,(R (R (R Z6563 u34 34) u98 98) u118 118),Z1483,Z1483⟩,⟨Z2594,(R Z7488 u118 118),Z2594,Z2594⟩,Z3495⟩,⟨⟨(R u15 Z731 15),Z5431,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1824 40),(R (R Z6840 u34 34) u98 98),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2840 127),(R (R Z7758 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4242 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),(R (R Z5764 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z7108 u34 34) u98 98),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,Z3115⟩,⟨⟨Z353,(R Z4754 u90 90),Z353,Z353⟩,⟨Z1307,(R (R Z6196 u34 34) u98 98),Z1307,Z1307⟩,⟨(R u106 Z2381 106),Z7291,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5187 u48 48) u112 112),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1512,Z6730,Z1512,Z1512⟩,⟨Z2647,(R Z7630 u118 118),Z2647,Z2647⟩,Z3559⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1873,Z6901,Z1873,Z1873⟩,(R u49 Z2920 49),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u22 22),(R Z5598 u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1924,(R (R Z6961 u34 34) u98 98),Z1924,Z1924⟩,(R Z2986 u42 42)⟩,⟨⟨Z194,Z4476,Z194,Z194⟩,⟨(R u88 Z1162 88),(R (R Z5824 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z7184,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3175⟩,⟨⟨(R u65 Z440 65),(R (R Z4872 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z6454 u34 34) u98 98),Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R (R Z7343 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨Z682,(R Z5248 u84 84),Z682,Z682⟩,⟨Z1629,Z6767,Z1629,Z1629⟩,⟨(R Z2695 u84 84),(R (R Z7688 u34 34) u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3998,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z5663,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z7011 u108 108),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z270 u22 22),Z4570,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1259,Z5964,Z1259,Z1259⟩,⟨(R (R Z2263 u42 42) u48 48),Z7227,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3219⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z5090,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u76 Z1430 76),(R (R Z6546 u34 34) u98 98),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2540 113),Z7422,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3415⟩,⟨⟨Z715,(R Z5283 u84 84),Z715,Z715⟩,⟨Z1798,Z6817,Z1798,Z1798⟩,⟨(R Z2775 u22 22),(R (R (R Z7736 u34 34) u98 98) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4176 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z996 u24 24),(R Z5724 u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 Z2033 40),Z7067,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3092⟩,⟨⟨(R u15 Z309 15),Z4690,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,Z6124,Z1295,Z1295⟩,⟨Z2343,(R (R Z7253 u34 34) u98 98),Z2343,Z2343⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z557 79),(R Z5146 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R (R Z6568 u34 34) u98 98),Z1494,Z1494⟩,⟨(R u49 Z2610 49),Z7577,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3510⟩,⟨⟨(R u79 Z742 79),(R (R Z5469 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,(R (R Z6847 u34 34) u98 98),Z1828,Z1828⟩,⟨(R u127 Z2849 127),(R (R (R Z7762 u34 34) u98 98) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4370 u90 90),Z141,Z141⟩,⟨Z1075,Z5781,Z1075,Z1075⟩,⟨(R Z2107 u42 42),Z7125,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z374 u24 24),Z4767,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1311,Z6248,Z1311,Z1311⟩,⟨(R u106 Z2391 106),(R (R Z7297 u34 34) u98 98),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z622 15),Z5191,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),(R (R Z6738 u34 34) u98 98),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2664,Z7639,Z2664,Z2664⟩,Z3572⟩,⟨⟨(R u15 Z761 15),(R Z5542 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,(R (R Z6907 u34 34) u98 98),Z1894,Z1894⟩,(R u49 Z2932 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),Z5608,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1932,Z6979,Z1932,Z1932⟩,Z2992⟩,⟨⟨(R u65 Z221 65),(R Z4514 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5834 u48 48) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2191,Z7189,Z2191,Z2191⟩,Z3195⟩,⟨⟨(R u65 Z449 65),(R (R Z4898 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z6492,Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z7352,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨Z693,(R (R Z5259 u84 84) u96 96),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6775,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2699 u84 84),(R (R Z7693 u34 34) u98 98),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4034 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z5679,Z972,Z972⟩,⟨(R u40 Z1980 40),Z7040,(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u127 Z3051 127)⟩,⟨⟨Z282,Z4578,Z282,Z282⟩,⟨Z1280,(R (R Z5992 u34 34) u98 98),Z1280,Z1280⟩,⟨Z2300,Z7235,Z2300,Z2300⟩,Z3226⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z5106 u90 90),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1465,(R (R (R Z6552 u34 34) u98 98) u108 108),Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R (R Z7434 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩,⟨⟨Z719,(R (R (R Z5299 u48 48) u84 84) u112 112),Z719,Z719⟩,⟨Z1809,(R Z6827 u118 118),Z1809,Z1809⟩,⟨(R Z2779 u22 22),(R (R Z7742 u34 34) u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4202 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z5747 u48 48) u96 96) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2040 40),Z7081,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3096⟩,⟨⟨(R u79 Z331 79),(R (R Z4710 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1299,(R (R Z6132 u34 34) u98 98),Z1299,Z1299⟩,⟨Z2348,(R Z7263 u118 118),Z2348,Z2348⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 Z602 76),Z5155,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1499,Z6672,Z1499,Z1499⟩,⟨(R u113 Z2623 113),(R (R Z7589 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨(R u79 Z746 79),(R (R Z5504 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1838,Z6878,Z1838,Z1838⟩,⟨Z2859,(R (R Z7767 u34 34) u98 98),Z2859,Z2859⟩,Z3774⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4384 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z5786,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u106 Z2113 106),(R (R Z7131 u34 34) u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3127 63)⟩,⟨⟨Z390,(R Z4814 u90 90),Z390,Z390⟩,⟨Z1356,Z6260,Z1356,Z1356⟩,⟨(R Z2398 u112 112),Z7320,(R Z2398 u112 112),(R Z2398 u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,Z6749,Z1553,Z1553⟩,⟨Z2670,(R (R Z7643 u34 34) u98 98),Z2670,Z2670⟩,Z3578⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5550 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1905,Z6916,Z1905,Z1905⟩,(R u113 Z2946 113),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,(R (R Z5628 u48 48) u112 112),Z923,Z923⟩,⟨(R u40 Z1939 40),(R (R Z6992 u34 34) u98 98),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u106 Z3003 106)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4538 u48 48) u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5859 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2230,Z7201,Z2230,Z2230⟩,Z3199⟩,⟨⟨Z459,(R Z5061 u84 84),Z459,Z459⟩,⟨Z1398,Z6519,Z1398,Z1398⟩,⟨(R u113 Z2530 113),(R (R (R Z7360 u34 34) u98 98) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨Z703,(R (R Z5267 u84 84) u96 96),Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6783 u34 34) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z7708,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4134 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z5704 u48 48) u112 112),Z979,Z979⟩,⟨Z2019,Z7050,Z2019,Z2019⟩,(R u127 Z3062 127)⟩,⟨⟨(R u86 Z289 86),(R (R Z4608 u48 48) u112 112),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1286 u90 90),(R (R Z6062 u34 34) u98 98),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,(R Z7243 u108 108),Z2326,Z2326⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5129,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,(R (R Z6558 u34 34) u98 98),Z1478,Z1478⟩,⟨(R u113 Z2569 113),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3488⟩,⟨⟨Z723,(R (R (R Z5308 u48 48) u84 84) u112 112),Z723,Z723⟩,⟨Z1815,Z6836,Z1815,Z1815⟩,⟨(R u63 Z2824 63),(R (R (R Z7746 u34 34) u98 98) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4218 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1051 86),(R (R Z5757 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2049 40),Z7104,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3106⟩,⟨⟨(R u79 Z343 79),(R (R Z4718 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1303,Z6184,Z1303,Z1303⟩,⟨Z2368,(R Z7286 u108 108),Z2368,Z2368⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z612 76),(R (R Z5168 u48 48) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1504,Z6718,Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3542⟩,⟨⟨(R u79 Z750 79),(R Z5515 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6884,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u88 Z2892 88),Z3795⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4420 u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1129,(R (R Z5807 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2122,(R (R Z7136 u34 34) u98 98),Z2122,Z2122⟩,(R u127 Z3152 127)⟩,⟨⟨Z406,(R (R Z4845 u48 48) u112 112),Z406,Z406⟩,⟨Z1366,(R (R Z6312 u34 34) u98 98),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7329,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5232 u84 84) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6754 u34 34) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R (R Z7648 u34 34) u98 98),Z2678,Z2678⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5560 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z6922 u34 34) u98 98),Z1912,Z1912⟩,(R u113 Z2955 113),Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30256 ok30256)
