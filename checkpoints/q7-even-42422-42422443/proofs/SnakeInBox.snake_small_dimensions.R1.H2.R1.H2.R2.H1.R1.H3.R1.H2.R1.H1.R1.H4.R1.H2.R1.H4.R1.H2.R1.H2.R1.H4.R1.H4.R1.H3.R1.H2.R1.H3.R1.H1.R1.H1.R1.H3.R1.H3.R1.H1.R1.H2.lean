import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 8117450172732132589576) (lf 57349)) (node (lf 1026919682161262724) (lf 107214866939962) (lf 8707773020082839044132) (lf 1026919682161262724)) (node (lf 127007486189767) (lf 918844285615931420) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 1062924286098661384) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209028) (lf 3408225) (lf 118758664650764) (lf 79791760605869320014209028)) (node (lf 16107552912) (lf 1080987066810892384) (lf 1062942977796210730) (lf 16107552912)) (node (lf 100949364644900102929432590) (lf 1135017065582231592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 882795693293994020) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1946329107) (lf 89619862323216) (lf 6936723450620822208532) (lf 1946329107)) (node (lf 9002857885867424759972) (lf 1080976070419546128) (lf 9002893916859104002108) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 8265123229802647207990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 107758515519556) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719763613) (lf 138551552344104) (lf 1062968269248233492) (lf 121508719763613)) (node (lf 4362575931) (lf 113263388508184) (lf 1099008059235991632) (lf 4362575931)) (node (lf 1827023) (lf 9298167929425630068808) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 909801896485683208) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1062968268442927112) (lf 1335443)) (node (lf 1035927981061849222) (lf 138549404860480) (lf 7231889380094826070054) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 8855364982673246896156) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 108858027065356) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3482023) (lf 1098979471933243404) (lf 13624270987)) (node (lf 102816619585683) (lf 927820693310210064) (lf 9002893911361545863218) (lf 102816619585683)) (node (lf 62128917192777) (lf 1008926169741606952) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 860288695038050342) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 113260637044760) (lf 801722102901522452) (lf 3691192343)) (node (lf 135801968418983) (lf 927827290380009496) (lf 972886384317087812) (lf 135801968418983)) (node (lf 138003542139091) (lf 8265123232001670463546) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 990900776048754758) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 1008901984982138926) (lf 7305676355290286866468) (lf 86441664369572614215221262)) (node (lf 8389107741) (lf 1135024762163740696) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 1080987069562355808) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 8707529810309797806088) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 990873288056143884) (lf 13221568645)) (node (lf 837765199679471754) (lf 123158993854560) (lf 891803991053746214) (lf 837765199679471754)) (node (lf 12175328513094792527882) (lf 927840484519739432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507057873101) (lf 1004392886789505044) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222795) (lf 3416479) (lf 108857020432396) (lf 11745222795)) (node (lf 33538930286629) (lf 900799095143464976) (lf 7748515317645549535288) (lf 33538930286629)) (node (lf 1089990970954113218) (lf 837768491032854580) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461493) (lf 1004423674591936554) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428896601853558792) (lf 107212853215260) (lf 7305757411287486660628) (lf 10330428896601853558792)) (node (lf 66524816023605) (lf 138546786926616) (lf 8117513256112264724548) (lf 66524816023605)) (node (lf 68725987057755) (lf 1008919572671742016) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 118761350226002) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1318945) (lf 98966986227764) (lf 7231952429390097743908) (lf 1318945)) (node (lf 1564847) (lf 1008892084880736284) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 8265123247394833252438) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 8707610875103090622472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 765703198936973324) (lf 11208417415)) (node (lf 1351139265865924620) (lf 113260637388878) (lf 828755795293700138) (lf 1351139265865924620)) (node (lf 121509793849541) (lf 102262634922024) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960527) (lf 118760074805268) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422724115) (lf 783715955024183312) (lf 1062970465587003404) (lf 3422724115)) (node (lf 103915996995733) (lf 900799095143661584) (lf 1098979471933440056) (lf 103915996995733)) (node (lf 1531287651155066900) (lf 1008905280631341108) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16577781943) (lf 1004406083345154104) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 107214061027368) (lf 891794095449096212) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 1008908577555300376) (lf 9003002008747719229510) (lf 94905178124558541550665754)) (node (lf 123709890863261) (lf 1008918480139583560) (lf 123709890863261) (lf 123709890863261)) (node (lf 974959) (lf 134154915668084) (lf 974959) (lf 974959))) (node (node (lf 303139) (lf 1080971125167358006) (lf 7305793448880598712356) (lf 303139)) (node (lf 11953940559313576148996) (lf 7379535384781250838556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 14497079391) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 972878683709046792) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 972886380290555912) (lf 1106053)) (node (lf 56628540153895) (lf 13691805760) (lf 1062939679261327396) (lf 56628540153895)) (node (lf 118211393151111) (lf 900805695434719260) (lf 118211393151111) (lf 118211393151111)) (node (lf 16108011748) (lf 105014366601228) (lf 16108011748) (lf 16108011748))) (node (node (lf 900799099506311300) (lf 3514795) (lf 828760191729549324) (lf 900799099506311300)) (node (lf 1466419) (lf 1135030262339436640) (lf 8707854088174666743850) (lf 1466419)) (node (lf 131405532684431) (lf 131955086458920) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194349) (lf 945846088077295652) (lf 16175194349) (lf 16175194349))) (node (node (lf 3557007381) (lf 10939072536) (lf 972868788909555732) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 8265069165716397735952) (lf 990895278289190972) (lf 9002857885867424645268)) (node (lf 15034163414) (lf 112162668806202) (lf 15034163414) (lf 15034163414)) (node (lf 16846250203) (lf 122610043617348) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939732) (lf 837765199141748782) (lf 6272640672762163413028) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 131955086458904) (lf 9003002015344788996178) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 1008919579919646798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 1062924286097981448) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3440961) (lf 738671705165299724) (lf 872488965)) (node (lf 31338833174537) (lf 927851487487967304) (lf 7231952430489609371686) (lf 31338833174537)) (node (lf 119310502125705) (lf 963856090218020892) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 122609640030220) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820593553129611) (lf 3277173) (lf 118759872757772) (lf 909820593553129611)) (node (lf 8929061900174174208146) (lf 702640711002193936) (lf 1098976173398556722) (lf 8929061900174174208146)) (node (lf 12396716473473078771784) (lf 1080987063388209192) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846315699) (lf 122610043371558) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 119859854393368) (lf 9002812830075578630164) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1134992876326060056) (lf 909834882237677636) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 1008916274136809536) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 1098987168514957382) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564833) (lf 95668451344430) (lf 972870989006585892) (lf 1564833)) (node (lf 139100905971869) (lf 1080987063388209176) (lf 139100905971869) (lf 139100905971869)) (node (lf 106994141370981130044981282) (lf 138552156323960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 6936714436824497684488) (lf 3219847) (lf 3219847)))) (node (node (node (lf 882795696851320965) (lf 3342663) (lf 765702099425329164) (lf 882795696851320965)) (node (lf 8633913991695749628042) (lf 13691543672) (lf 945847186716491814) (lf 8633913991695749628042)) (node (lf 113813212455051) (lf 98964099989544) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127590605) (lf 1004403881905946644) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892968591) (lf 3539325) (lf 945866977925742604) (lf 13892968591)) (node (lf 64325255864341) (lf 1008885487810969616) (lf 9002893914660080746552) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 927840484519837748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706416615604) (lf 1004406082942500914) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3959660571) (lf 927831143905607708) (lf 972880883537641492) (lf 3959660571)) (node (lf 35737953443865) (lf 963869282075574296) (lf 1098997069488488516) (lf 35737953443865)) (node (lf 68725718605853) (lf 1008923970718318656) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 1004423677276291154) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830173) (lf 878304194132918326) (lf 7748461263454904713252) (lf 6509830173)) (node (lf 11806492703664705601568) (lf 6862972507520915324956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 1008923972329013334) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 7231889363602151653384) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3539285) (lf 891803990382395404) (lf 1122313)) (node (lf 11142328850567594819598) (lf 981902379597906006) (lf 7231970447087142141994) (lf 11142328850567594819598)) (node (lf 1062970472097464516) (lf 113254932676648) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194319) (lf 1004423673115541524) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 837759150552727568) (lf 6789140490831622602772) (lf 10134659219)) (node (lf 134702322573461) (lf 918844284810625040) (lf 1062968271664152632) (lf 134702322573461)) (node (lf 119311441748167) (lf 927841584031465526) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693423836756623476) (lf 1099000916973879352) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 33537050976269) (lf 10939269160) (lf 9002902902068126203924) (lf 33537050976269)) (node (lf 138001394393267) (lf 117653516058648) (lf 8117513259410799607882) (lf 138001394393267)) (node (lf 1008927827197264028) (lf 8043708267617806041160) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105595) (lf 1098999263142862940) (lf 2105595) (lf 2105595))) (node (node (lf 1351843) (lf 107214866481210) (lf 972885282657959972) (lf 1351843)) (node (lf 918844288368394372) (lf 8264979100320919928860) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 666607518017028104) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 7231970428395444469768) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 9002920909869565952008) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 117660831105088) (lf 990910676283916324) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 981896879422521372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16107995336) (lf 105015306240012) (lf 16107995336) (lf 16107995336))) (node (node (lf 109960827576452) (lf 3309923) (lf 846777889042399244) (lf 109960827576452)) (node (lf 92487031319406406334308386) (lf 1135039060579942512) (lf 972878686527619122) (lf 92487031319406406334308386)) (node (lf 1071978770998018190) (lf 1008919572671741992) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2105585) (lf 122610043355172) (lf 2105585) (lf 2105585))) (node (node (lf 810733704834072708) (lf 100066497314840) (lf 6936741465019331723284) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 981863891657768976) (lf 8117513251714218213436) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1135009369000771642) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1062957271447494724) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 112161864310830) (lf 7453232293481722200100) (lf 270363)) (node (lf 35738221977629) (lf 981897974504865816) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890961569) (lf 981902380201885782) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034801) (lf 6936642379230459625480) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 828743699054886924) (lf 1409392645)) (node (lf 1400875) (lf 109964249989192) (lf 8707691956389057855526) (lf 1400875)) (node (lf 13490495625) (lf 9298140883638609985564) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 120959097602060) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3424633) (lf 891820483057057804) (lf 1171471)) (node (lf 31339638579237) (lf 7895909104260166680592) (lf 9003001997752602951730) (lf 31339638579237)) (node (lf 12396716473473078722576) (lf 1135039055815114792) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8121131123) (lf 1098969576328912934) (lf 8121131123) (lf 8121131123))) (node (node (lf 14429905047) (lf 138551552344088) (lf 7453313349478921994260) (lf 14429905047)) (node (lf 35737953558569) (lf 109955994943512) (lf 8707773037675025088580) (lf 35737953558569)) (node (lf 138003407790235) (lf 117661435084864) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067049149) (lf 122610043666506) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564827) (lf 819754099167117364) (lf 6789203550022498926628) (lf 1564827)) (node (lf 138551150198940) (lf 138546787581976) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 9298122896727891165262) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 738665111048454152) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 891802890870751244) (lf 4764852231)) (node (lf 4093992973) (lf 138552156905596) (lf 9002956955159259398182) (lf 4093992973)) (node (lf 129207314800843) (lf 963870381587218472) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416012) (lf 1004410478975811604) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 120952453726220) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 810727102059282448) (lf 8707755016679445807160) (lf 64324987297813)) (node (lf 7852417093) (lf 1135006070465888308) (lf 7852417093) (lf 7852417093)) (node (lf 8121147507) (lf 122607492530226) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 7305793440084505690132) (lf 10537361555)) (node (lf 12416630964) (lf 100059853537304) (lf 9002920943954426413126) (lf 12416630964)) (node (lf 8389369885) (lf 1080987063388209216) (lf 8389369885) (lf 8389369885)) (node (lf 9445872510601273245884) (lf 1098993765584724050) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346513) (lf 112163273752630) (lf 9002839860469435924516) (lf 4362346513)) (node (lf 581699) (lf 810733702887145500) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 9298167939321234718810) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 7231925392399170682888) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 1062940778772611084) (lf 22541666230281)) (node (lf 11745419407) (lf 117660831383638) (lf 8707709972986590625834) (lf 11745419407)) (node (lf 1062970472097464516) (lf 131948912050216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 1098983322371915796) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 112161125957648) (lf 7453223277486374420500) (lf 12013723795)) (node (lf 101716973625493) (lf 8265042144118633463824) (lf 9003074058645175894072) (lf 101716973625493)) (node (lf 119311441649815) (lf 1135007169977516086) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693423836756623416) (lf 118760075132988) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 85837127537679366701088780) (lf 117658683621416) (lf 118757188567060) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 8053587992) (lf 9003002010946742485066) (lf 138001260109995)) (node (lf 1826911) (lf 9298086864632337252424) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 666607512983797768) (lf 2105535) (lf 2105535))) (node (node (lf 1351717) (lf 927848738104918074) (lf 7453376408669798318116) (lf 1351717)) (node (lf 1630279) (lf 112160655540252) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 891787499385962504) (lf 1958119) (lf 1958119)) (node (lf 3178789) (lf 8117414143935113560072) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1062924286098538504) (lf 1597575)) (node (lf 127005875364007) (lf 123158389325888) (lf 9003001990056021557284) (lf 127005875364007)) (node (lf 40136939708425) (lf 1135019266753396764) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 107764957872140) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3285391) (lf 101160438923276) (lf 5033287691)) (node (lf 100617462112403) (lf 810727101253746704) (lf 8707709977384637136946) (lf 100617462112403)) (node (lf 44535523123217) (lf 1008923970718318632) (lf 44535523123217) (lf 44535523123217)) (node (lf 7718199347) (lf 1098968476817285156) (lf 7718199347) (lf 7718199347))) (node (node (lf 810733704834072708) (lf 10939269144) (lf 9002776801278559600660) (lf 810733704834072708)) (node (lf 101717107859607) (lf 85764591550488) (lf 9003074060844199149628) (lf 101717107859607)) (node (lf 104575551798932480008470554) (lf 112162669264954) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 945864779774967878) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 963865988708352046) (lf 9002758795676143108132) (lf 221199)) (node (lf 68723839311901) (lf 1135020364117164056) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 1008926176989413466) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657969217) (lf 666607517010395144) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 909808493555515404) (lf 4630683653)) (node (lf 102816082649227) (lf 117661435715670) (lf 7748515307749944885286) (lf 102816082649227)) (node (lf 58829979639883) (lf 112161863352360) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389501035) (lf 134153237331980) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956875) (lf 3187075) (lf 118760409694220) (lf 9731956875)) (node (lf 33538661834773) (lf 9297861653864642740240) (lf 972880885953560632) (lf 33538661834773)) (node (lf 133605361377491) (lf 8265042160611307880494) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131061) (lf 882798991828877354) (lf 8121131061) (lf 8121131061))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 8117396136133673811988) (lf 31337759285257)) (node (lf 66524279136297) (lf 119852807553048) (lf 990899676335702084) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 13691191360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 1099000918181838922) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826967) (lf 927840490224205876) (lf 801730898994544676) (lf 1826967)) (node (lf 516151) (lf 112160655343644) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 8855446074954330406990) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 6789149491433807593480) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 118758261948428) (lf 11208302727)) (node (lf 7315365925) (lf 981897981551394894) (lf 6789203553321033809962) (lf 7315365925)) (node (lf 8043708269824413548682) (lf 1135007169977434152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211051) (lf 81370236452884) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956873) (lf 123156241842243) (lf 1098993765584617484) (lf 9731956873)) (node (lf 101716973740197) (lf 7379517363785671557136) (lf 8707773031077955321912) (lf 101716973740197)) (node (lf 6241689621) (lf 927840487338524724) (lf 6241689621) (lf 6241689621)) (node (lf 7986667575) (lf 122610043469874) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1080971123422527516) (lf 972885281584218132) (lf 12550627475)) (node (lf 1515700) (lf 1080963973643681816) (lf 972892981521170502) (lf 1515700)) (node (lf 139103053766861) (lf 1135039055815114816) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056863) (lf 122610312216668) (lf 1056863) (lf 1056863))) (node (node (lf 15100813469) (lf 981891933365026870) (lf 972880884611383332) (lf 15100813469)) (node (lf 1630403) (lf 918834390011133980) (lf 1630403) (lf 1630403)) (node (lf 2007269) (lf 105013293342740) (lf 2007269) (lf 2007269)) (node (lf 3473689) (lf 7305739390291907379208) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79790579942186610048679940) (lf 3440987) (lf 882798990016725004) (lf 79790579942186610048679940)) (node (lf 8781505959233624260750) (lf 1080983768276009050) (lf 972885283060613162) (lf 8781505959233624260750)) (node (lf 61028331806795) (lf 963880277192015912) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 860280998322323492) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 963877532305375248) (lf 8117306064141126238228) (lf 14161436819)) (node (lf 134702859460773) (lf 927853683088670736) (lf 7748515319844572790844) (lf 134702859460773)) (node (lf 9076798002144061571270) (lf 112162400829494) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 1099000917242314812) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 131952334995496) (lf 972892978165727252) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 981894675969933336) (lf 1098993765584617552) (lf 9224227824150620029082)) (node (lf 778319) (lf 981894677983346760) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 828737101985054728) (lf 2056383) (lf 2056383))) (node (node (lf 88255274414891845003001860) (lf 1008913531397734458) (lf 8707755005684329529380) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1008892084880932892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 118756383383560) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 7453367386077380771848) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 8707745983091911983112) (lf 90119)) (node (lf 1026919682161262724) (lf 1135009371618508858) (lf 9002920925262728740900) (lf 1026919682161262724)) (node (lf 113812943986823) (lf 7600959364060951412764) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175128777) (lf 1098953083654496264) (lf 16175128777) (lf 16175128777))) (node (node (lf 110510650499207) (lf 3440993) (lf 990885382684229644) (lf 110510650499207)) (node (lf 16107552912) (lf 1080987068958376032) (lf 1098971775352045610) (lf 16107552912)) (node (lf 131405532717255) (lf 113263388508200) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723024) (lf 1004410480049553444) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 29139004497941) (lf 107212048367632) (lf 7231871355800711905300) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 112159850692624) (lf 891816085681651772) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 1008906380142968886) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980598971) (lf 945863680263340100) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 810743601377476654) (lf 1098997066267262996) (lf 121508719730837)) (node (lf 35738222026781) (lf 117661435084824) (lf 990910679370924114) (lf 35738222026781)) (node (lf 1843297) (lf 1135017065582624840) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 74772159496200) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1098997065461956616) (lf 1597587)) (node (lf 8486322024707295297670) (lf 138551552344128) (lf 972870989140803622) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 927827293198991388) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 111063492804620) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3506545) (lf 882808885621522444) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 963849490866044944) (lf 9002902918560800620594) (lf 6863008549520194945170)) (node (lf 53331750363153) (lf 1080983764853276712) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 860290894061338662) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 113262784528408) (lf 7748434233061047418900) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 1008892084880637976) (lf 8117459212916736180292) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 8855446063959214129210) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852565098911132447113276) (lf 1004423676470984774) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 1008913530592428078) (lf 7453250307880231714852) (lf 1319067)) (node (lf 103916399665309) (lf 1008926169741606936) (lf 103916399665309) (lf 103916399665309)) (node (lf 876647) (lf 123158993502304) (lf 876647) (lf 876647)) (node (lf 141304157569248) (lf 9002677715489687502856) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 1062930883167813644) (lf 11074183301)) (node (lf 1053944579064422562) (lf 123158994116704) (lf 972886382303821862) (lf 1053944579064422562)) (node (lf 99740291233317385788735498) (lf 963869282075574312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127639757) (lf 860278798225293332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892706443) (lf 3441021) (lf 1062958370958917644) (lf 13892706443)) (node (lf 64325524332597) (lf 112159850037264) (lf 972885284000137272) (lf 64325524332597)) (node (lf 981902380672499858) (lf 837768494790950964) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 1062954526829281322) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330428900450345598984) (lf 900827138327379996) (lf 7453331363877431509012) (lf 10330428900450345598984)) (node (lf 31339638497305) (lf 98960341893144) (lf 9002956971651933814852) (lf 31339638497305)) (node (lf 53332555816989) (lf 113257751363648) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 118761349439570) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830105) (lf 107214464286772) (lf 7305739405685070168100) (lf 2214830105)) (node (lf 11806208975238779568160) (lf 1080949679992406044) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 981902374564741206) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 9002758780282980319240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 828753594659684364) (lf 13355901063)) (node (lf 1351139265865875468) (lf 113262784872526) (lf 972878685990748202) (lf 1351139265865875468)) (node (lf 130305886871749) (lf 1135009369000722472) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 118757188689940) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 878297594512916496) (lf 1099008059235991564) (lf 5570207763)) (node (lf 134702859460787) (lf 112159850233872) (lf 8117513249515194957880) (lf 134702859460787)) (node (lf 1761367) (lf 1080962874669400116) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1004418177973239864) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 100066497314856) (lf 7748524305053594992660) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 109955995140120) (lf 9003074066341757288518) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 1080976074177642568) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 134154915053663) (lf 974943) (lf 974943))) (node (node (lf 319523) (lf 107214598504502) (lf 7453367401470543560740) (lf 319523)) (node (lf 112713432342661) (lf 918836589034422300) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 120959097626716) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 8117396129536604045320) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 8707754990291166740488) (lf 1138821)) (node (lf 56628540203047) (lf 113260637044800) (lf 1098968476817162276) (lf 56628540203047)) (node (lf 8486466157489772093634) (lf 9298059818845317169180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131956832239816) (lf 90166329114636) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 900799099506311300) (lf 3539297) (lf 882803388063301644) (lf 900799099506311300)) (node (lf 32439284441139) (lf 1135030264486920288) (lf 9003001993354556440618) (lf 32439284441139)) (node (lf 1071978770998051014) (lf 13691191336) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974511) (lf 1004418176631062564) (lf 1974511) (lf 1974511))) (node (node (lf 83417800140907063963435012) (lf 13086556184) (lf 8707610881700160389140) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 8855364976076177129488) (lf 1062952873400860732) (lf 1499191)) (node (lf 14564376776) (lf 927843783054721082) (lf 14564376776) (lf 14564376776)) (node (lf 16846250171) (lf 990899676537126980) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282853224602) (lf 95668450885678) (lf 6789149506826970382372) (lf 990895282853224602)) (node (lf 8389107771) (lf 13691191320) (lf 1062970472834891868) (lf 8389107771)) (node (lf 106390194929471084095471648) (lf 1080977173957705806) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 1098953083653816328) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 747678904554258444) (lf 1409359877)) (node (lf 31338833158153) (lf 981894680869027912) (lf 828753596270444582) (lf 31338833158153)) (node (lf 13490512009) (lf 9298122869240100470812) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 14497079308) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946263563) (lf 3252619) (lf 990895278289027084) (lf 1946263563)) (node (lf 8929061901273685835922) (lf 7379400270195359711248) (lf 9002956961756329164850) (lf 8929061901273685835922)) (node (lf 12396644407632502259728) (lf 123153356161064) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16309182643) (lf 1004423674323501094) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 123156241842200) (lf 6936804515414115024916) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 98959536488472) (lf 7748542345840383574084) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 109959216431168) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 1099000917913403462) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826977) (lf 107214061633582) (lf 8117333094534983532580) (lf 1826977)) (node (lf 103916332548252) (lf 123153356161048) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892581) (lf 8265105228598277226574) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 7231862342004387381256) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3539273) (lf 828752495148040204) (lf 1105927)) (node (lf 4093992997) (lf 13691191363) (lf 118758396526630) (lf 4093992997)) (node (lf 129207314784459) (lf 100059853537320) (lf 129207314784459) (lf 129207314784459)) (node (lf 9298240007368016167116) (lf 846758100181942292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 1098989367538040844) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1080943082922639376) (lf 891813886658396216) (lf 33538661720085)) (node (lf 6241804357) (lf 1008905279020466228) (lf 6241804357) (lf 6241804357)) (node (lf 1135041812513980596) (lf 882803389875388466) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6107144219) (lf 927848736091652124) (lf 8117414150532183326740) (lf 6107144219)) (node (lf 66524816023593) (lf 981883680853491736) (lf 9003002007648207601732) (lf 66524816023593)) (node (lf 8389402717) (lf 1135024762163740736) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 1062964968028889170) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214797329) (lf 100066497396790) (lf 972878685588095012) (lf 2214797329)) (node (lf 11806492703664705568800) (lf 6862999529118679597084) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 9298167937122211463254) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 765686708812726280) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 909818389160312844) (lf 13745036271623)) (node (lf 11745452199) (lf 1008923975214694486) (lf 846770193803214890) (lf 11745452199)) (node (lf 120960038027460) (lf 117653516058664) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 1062930883168165908) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 878304191582781456) (lf 6936714443421567451156) (lf 10403094675)) (node (lf 103916265447589) (lf 7600959357463881646096) (lf 1098997068683182136) (lf 103916265447589)) (node (lf 135804250415315) (lf 1008906378532094006) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259515448) (lf 882808887433527356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237020685) (lf 13086752808) (lf 7748542319452104507412) (lf 51129237020685)) (node (lf 103916399583387) (lf 119852807749656) (lf 9002956974950468698186) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 8265069196502723313736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 1099000919389798492) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 112162669617210) (lf 8117450188125295378468) (lf 1368227)) (node (lf 8412634141899923931268) (lf 8855274910680699322396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 738665112055087112) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7305757404690416893960) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 945830694042075144) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 119857706909760) (lf 1062968270321975332) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 1008918477186793500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 105015708942348) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3342691) (lf 882806686598234124) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 138551552344184) (lf 8707691962986127622194) (lf 92487031301390908245950482)) (node (lf 8781650092016033906830) (lf 1080977167783411752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1004423674189283364) (lf 1990771) (lf 1990771))) (node (node (lf 85771907383428) (lf 107214597963800) (lf 765693305882492948) (lf 85771907383428)) (node (lf 101717107957927) (lf 9298140877041540218896) (lf 9002956967253887303740) (lf 101717107957927)) (node (lf 51133398278219) (lf 918844287629197370) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 1098986069003329604) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270359) (lf 112163273687086) (lf 747687703466000420) (lf 270359)) (node (lf 68723839311925) (lf 1008919572671741976) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 1008923977966157910) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658034785) (lf 7231790284410349322248) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 846758097832804364) (lf 2483134469)) (node (lf 3959808043) (lf 1135017068199903304) (lf 9002839861568947552294) (lf 3959808043)) (node (lf 14564270217) (lf 8855446047466539712540) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 120952655151116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3449251) (lf 909834881834975244) (lf 3154255887)) (node (lf 31339638579221) (lf 8043483056850111528976) (lf 9003074055346641010738) (lf 31339638579221)) (node (lf 1728595) (lf 138546787581992) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1099000915765919782) (lf 8389599349) (lf 8389599349))) (node (node (lf 963870385950048390) (lf 89620666974236) (lf 828743700665794580) (lf 963870385950048390)) (node (lf 35737953558553) (lf 13690535960) (lf 9002920942854914785348) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 119860458373184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 1004423676739420234) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 878304193998700596) (lf 7231925407792333471780) (lf 1826971)) (node (lf 138551150149788) (lf 837755296490520604) (lf 138551150149788) (lf 138551150149788)) (node (lf 1876131) (lf 8265123242996786741326) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 972867688592605192) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 909817289648668684) (lf 4765048839)) (node (lf 7315365931) (lf 963883580894396494) (lf 1062968270456193062) (lf 7315365931)) (node (lf 120410416439435) (lf 1008906378532012072) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135037413930598604) (lf 891794096455729172) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10035389081661512728588) (lf 3473791) (lf 129749620490252) (lf 10035389081661512728588)) (node (lf 93091568025198314593337364) (lf 7379508356586416799760) (lf 9002902921859335503928) (lf 93091568025198314593337364)) (node (lf 5570600981) (lf 900818889574252596) (lf 5570600981) (lf 5570600981)) (node (lf 8121147495) (lf 1004418177570586674) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361547) (lf 1008895937198424092) (lf 7453367392674450538516) (lf 10537361547)) (node (lf 12416630964) (lf 112162400288792) (lf 945864778902536262) (lf 12416630964)) (node (lf 123709890977997) (lf 123153356161088) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056891) (lf 1099000918718709842) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 927841589735833654) (lf 7305757420083579682852) (lf 6509830161)) (node (lf 614467) (lf 9297969746852769595420) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1080983765390327898) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 9002812823478508863496) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 1098969576328445964) (lf 40133852274697)) (node (lf 16040452263) (lf 1135024766928781398) (lf 9002857878166480322602) (lf 16040452263)) (node (lf 129757137707204) (lf 8053588008) (lf 129757137707204) (lf 129757137707204)) (node (lf 16040911023) (lf 1098959680724262932) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 112163273441296) (lf 738671708118220820) (lf 14161207443)) (node (lf 134702591025317) (lf 8855337954478412857360) (lf 7305793462074738245692) (lf 134702591025317)) (node (lf 135804116164807) (lf 918844287360761910) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693423836756607032) (lf 122610043551804) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 85837127663781805736280084) (lf 119857706909736) (lf 990873288056635412) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 138546787123224) (lf 9003074068540780544074) (lf 138001260044443)) (node (lf 794719) (lf 8043744296414825070664) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 738665108095467528) (lf 2056439) (lf 2056439))) (node (node (lf 3557105701) (lf 963877535123947578) (lf 891802891542118436) (lf 3557105701)) (node (lf 56630687948871) (lf 927827290380304412) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023655) (lf 105012487913480) (lf 2023655) (lf 2023655)) (node (lf 3195173) (lf 8707709954294892953608) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1098953083654373384) (lf 1204363)) (node (lf 819750800901554310) (lf 131952334995520) (lf 9003074047650059616292) (lf 819750800901554310)) (node (lf 44535120453641) (lf 7896134290838605381660) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 107758515421196) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033385995) (lf 3375473) (lf 118759604289548) (lf 5033385995)) (node (lf 133602945179827) (lf 819734300642705424) (lf 9002857882564526833714) (lf 133602945179827)) (node (lf 62128917192783) (lf 1080981565829988392) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 1099000915631702052) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966516703364) (lf 13086752792) (lf 6789203541226405904404) (lf 98966516703364)) (node (lf 135802102669479) (lf 85766202163224) (lf 7453376426261984362564) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1135019268766662714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 1004418178912763974) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778267) (lf 963877534318641198) (lf 6789167521225479897124) (lf 778267)) (node (lf 4094074909) (lf 981902372551442456) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564941984) (lf 1080983771027472474) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 7748299118475156291592) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 81369229328396) (lf 4630814725)) (node (lf 129205167055019) (lf 117661435977814) (lf 972885282792177702) (lf 129205167055019)) (node (lf 50033081278475) (lf 963865983540641832) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 134148203995148) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956871) (lf 3219847) (lf 990899676335603724) (lf 9731956871)) (node (lf 29140480991253) (lf 810727101253877776) (lf 8117414170323392626744) (lf 29140480991253)) (node (lf 120410953375891) (lf 8265123225404600696878) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566517) (lf 1004410480452206634) (lf 8389566517) (lf 8389566517))) (node (node (lf 84626873552489231146975240) (lf 837759151358033948) (lf 8707691946493453205524) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 123151745089560) (lf 1062957271447371844) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 138552156323904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 122609640030288) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564815) (lf 1008905283517022260) (lf 972875387053162532) (lf 1564815)) (node (lf 516143) (lf 927827290380107804) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1008919574282502222) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 7231871349203642138632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 990882084149297164) (lf 13355786375)) (node (lf 7315169293) (lf 1008919577168183374) (lf 9002812842170206535722) (lf 7315169293)) (node (lf 8634004080183119200394) (lf 102258876825640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211047) (lf 122605479264276) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715081) (lf 107212047581200) (lf 120960775323660) (lf 10805715081)) (node (lf 101716973740181) (lf 918834389205827600) (lf 9002920936257845018680) (lf 101716973740181)) (node (lf 7852498965) (lf 963869284357554228) (lf 7852498965) (lf 7852498965)) (node (lf 16577880279) (lf 1004423675128807474) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 107212853674012) (lf 8117450179329202356244) (lf 14698111123)) (node (lf 1531963) (lf 100063611633688) (lf 9002956972751445442630) (lf 1531963)) (node (lf 121510733389981) (lf 927853686846767176) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007735) (lf 129756869156972) (lf 1007735) (lf 1007735))) (node (node (lf 15100813457) (lf 1008906383028650038) (lf 8117414159328276348964) (lf 15100813457)) (node (lf 1663171) (lf 7600878299267658596380) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 105015977697340) (lf 1876165) (lf 1876165)) (node (lf 3490073) (lf 7453313342881852227592) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 891806189405683724) (lf 79791760533807327459983364)) (node (lf 16174669969) (lf 1080983770423492698) (lf 8707746001783609655338) (lf 16174669969)) (node (lf 61028331806791) (lf 981894675969933352) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946257) (lf 1004400584444756004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 981891930814890000) (lf 8707601874500905631764) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 963882480107700240) (lf 972885284268572732) (lf 134702859460757)) (node (lf 8191327264458147414166) (lf 8043708257722201391158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 891820484734795844) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 10939727912) (lf 8117513229723985657876) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 1008916274136809496) (lf 129756868477008) (lf 9224227824150619963546)) (node (lf 1843423) (lf 9298140907827865796680) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 846751500762972168) (lf 2023663) (lf 2023663))) (node (node (lf 98967120789636) (lf 1080966176089964602) (lf 9002902910864219226148) (lf 98967120789636)) (node (lf 98531217821732469624815622) (lf 1080949679992602652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 122610043125768) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 882780299124572168) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 9002893888271801679880) (lf 155659)) (node (lf 1368103) (lf 1135014320964337722) (lf 945846087204864036) (lf 1368103)) (node (lf 127008023060679) (lf 8043681221830785957916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175112393) (lf 1099000913752653832) (lf 16175112393) (lf 16175112393))) (node (node (lf 110510650499205) (lf 3473761) (lf 1062942977795899404) (lf 110510650499205)) (node (lf 16107552912) (lf 123156242038880) (lf 1062968270724628522) (lf 16107552912)) (node (lf 113813078204559) (lf 117661435084840) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200706640) (lf 891802892548751396) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1946361877) (lf 1135014318145765392) (lf 747678907372978196) (lf 1946361877)) (node (lf 9002839869819446395028) (lf 1135019265948090384) (lf 9002902924058358759484) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 9298167919530025418806) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315739) (lf 1004418178778546244) (lf 16846315739) (lf 16846315739))) (node (node (lf 846764701413228692) (lf 819750800632234030) (lf 9003001981259928535060) (lf 846764701413228692)) (node (lf 68723839311931) (lf 119860458373144) (lf 1062968273408983122) (lf 68723839311931)) (node (lf 12987084341976450695248) (lf 963883583645859918) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445859000902036996286) (lf 118756382703624) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 9003001974662858768392) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 112163609141320) (lf 8707628905994274553894) (lf 31338833174565)) (node (lf 110514274869385) (lf 8043744272225569259548) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 115461539381260) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3539313) (lf 103359462211596) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 1008885487810838544) (lf 9002920932959310135346) (lf 8929061901273753084066)) (node (lf 62127843385361) (lf 119854821228584) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 882810541465698342) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659603) (lf 117658683621400) (lf 972875385979420692) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 1080949679992307736) (lf 8707755023276515573828) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 112163608395840) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 1062958370959122502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 1080959579020197934) (lf 765702101975515172) (lf 1319063)) (node (lf 139100906021045) (lf 119854821228568) (lf 139100906021045) (lf 139100906021045)) (node (lf 942183) (lf 1135030265090900064) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 6272631650169745866760) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 1098959680723648524) (lf 13221666949)) (node (lf 1053937981793255562) (lf 131955086876784) (lf 8707755006783841157158) (lf 1053937981793255562)) (node (lf 120410416455883) (lf 1008905279020367912) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057823949) (lf 1004396185324437524) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 3473789) (lf 1098987168514752524) (lf 11745222791)) (node (lf 31339638464533) (lf 927820693310341136) (lf 8117450199120411656248) (lf 31339638464533)) (node (lf 1089988771729391762) (lf 900818886352961588) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 1099000916034355242) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330428900450345582600) (lf 112161126055964) (lf 846758099175309332) (lf 10330428900450345582600)) (node (lf 66524279119913) (lf 900818886352863256) (lf 990910678431400004) (lf 66524279119913)) (node (lf 8389369947) (lf 1135020364117164096) (lf 8389369947) (lf 8389369947)) (node (lf 139104127525053) (lf 122610043732050) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830097) (lf 1135014320561684532) (lf 7453313358275015016484) (lf 2214830097)) (node (lf 11806492703664705601592) (lf 85769960357916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 9298140915524447191126) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 6789167505832317108232) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 846767993437601804) (lf 13356032135)) (node (lf 1433647) (lf 1135020366734786638) (lf 8707691958588081111082) (lf 1433647)) (node (lf 130306960629963) (lf 109955995140136) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194347) (lf 122610043224084) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422773267) (lf 819744752043212816) (lf 6272631656766815633428) (lf 3422773267)) (node (lf 99517816152213) (lf 1008885487811166224) (lf 8707809059874974351416) (lf 99517816152213)) (node (lf 12618104422856248672326) (lf 1135006070466347060) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1112522164304265398) (lf 118760075100216) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 102265520603176) (lf 972886381095862292) (lf 1286173)) (node (lf 103916399648939) (lf 13690732568) (lf 945866977925791818) (lf 103916399648939)) (node (lf 139103053652125) (lf 112163608789064) (lf 139103053652125) (lf 139103053652125)) (node (lf 909407) (lf 134155385634932) (lf 909407) (lf 909407))) (node (node (lf 352291) (lf 1135014320695902262) (lf 882795692287361060) (lf 352291)) (node (lf 125907840311429) (lf 7600896313666168111132) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 134153237332063) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 8707691939896383438856) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 9002902895471056437256) (lf 1204357)) (node (lf 56628540137479) (lf 113262784528448) (lf 972892979239469092) (lf 56628540137479)) (node (lf 7896134315035445444742) (lf 927853683893977116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15436906696) (lf 105014500835340) (lf 15436906696) (lf 15436906696))) (node (node (lf 109960357789828) (lf 3162467) (lf 97861903990796) (lf 109960357789828)) (node (lf 63225610018867) (lf 131954482544752) (lf 9003074050948594499626) (lf 63225610018867)) (node (lf 999912930287337614) (lf 138552156323880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952557) (lf 118760074936356) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516339626131) (lf 95668450738200) (lf 9002758786880050085908) (lf 99516339626131)) (node (lf 31339772796967) (lf 8265105194513416765456) (lf 1098981670956695612) (lf 31339772796967)) (node (lf 123159866687688) (lf 1008908577555349562) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846119099) (lf 1004423676336767044) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282651873428) (lf 107214061174830) (lf 7231871364596804927524) (lf 990895282651873428)) (node (lf 68723570860061) (lf 138552156323864) (lf 1098999269853921372) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 113263388852302) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 6051198663690790535176) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 765693303332175884) (lf 2483101701)) (node (lf 1333096278779019272) (lf 1008916278633300040) (lf 7748461264554416341030) (lf 1333096278779019272)) (node (lf 14564270277) (lf 8265123215508996046876) (lf 14564270277) (lf 14564270277)) (node (lf 16846250187) (lf 14496292876) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 3375481) (lf 1062952873400696844) (lf 1946296333)) (node (lf 1482805) (lf 918820095554453520) (lf 1062968271261499442) (lf 1482805)) (node (lf 12396716465226540187664) (lf 1135030259721961512) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224480056519836713138) (lf 1062954526560845862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 123158389325848) (lf 7231952420594004721684) (lf 12282159239)) (node (lf 1515577) (lf 100059182333976) (lf 972888583340376132) (lf 1515577)) (node (lf 120410684874907) (lf 1135017065582231616) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 1004418179181199434) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 1135002774548742190) (lf 8707628904894762926116) (lf 1269911)) (node (lf 138551150198964) (lf 1135030259721961496) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925349) (lf 8855401038958056620110) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 7305649318299359805448) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 846766893925957644) (lf 2617319431)) (node (lf 2885984269) (lf 13691805816) (lf 1062940778772955174) (lf 2885984269)) (node (lf 120410282221707) (lf 112162400288808) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063399416036) (lf 1004406080929234964) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3383707) (lf 115454224498700) (lf 1187857)) (node (lf 64325524299813) (lf 79172890591248) (lf 7748524324844804292664) (lf 64325524299813)) (node (lf 7852499027) (lf 1080962874132135988) (lf 7852499027) (lf 7852499027)) (node (lf 138554908639412) (lf 1004411580500721714) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6107127827) (lf 963877533110681628) (lf 8707709960891962720276) (lf 6107127827)) (node (lf 66524816023577) (lf 1080962874132037656) (lf 9003074065242245660740) (lf 66524816023577)) (node (lf 6510321693) (lf 1008926169741606976) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 1062972121699680338) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346521) (lf 107214598045750) (lf 8117396144929766834212) (lf 4362346521)) (node (lf 1597507) (lf 810733699129049116) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 8855446081551400173658) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 972870987127537672) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 91264834125836) (lf 22541666164743)) (node (lf 11745452175) (lf 1008923977362178134) (lf 972880885014036522) (lf 11745452175)) (node (lf 129756131049668) (lf 119852807749672) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040943823) (lf 1062930883168428052) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 89619861864464) (lf 7231862348601457147924) (lf 12013707411)) (node (lf 103916265447573) (lf 7896107262643771342864) (lf 8707854095871248138296) (lf 103916265447573)) (node (lf 119311441748119) (lf 1080963973643763766) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259515448) (lf 1004410481660166204) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569877) (lf 13691543592) (lf 9002920916466635718676) (lf 51131384569877)) (node (lf 138001394393259) (lf 123151745286168) (lf 1062968272872112202) (lf 138001394393259)) (node (lf 1135028616763637916) (lf 8855365006862502707272) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105583) (lf 1099008059235991647) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 112163273785402) (lf 8707745998485074772004) (lf 1400995)) (node (lf 1026930679425286276) (lf 9297996768450533867548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 882780300131205128) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 846751502105542664) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 118756383260680) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 119859854393408) (lf 1098997067341004836) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1080976071224852508) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 105015977410572) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3178861) (lf 891813885987192844) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 702640708586242064) (lf 9002839868166017318962) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 113257751363624) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679251) (lf 1062954526426628132) (lf 7852679251) (lf 7852679251))) (node (node (lf 98966516703378) (lf 102265520603160) (lf 972870987932844052) (lf 98966516703378)) (node (lf 101717107957911) (lf 8855446040869469945872) (lf 1062968271932588092) (lf 101717107957911)) (node (lf 67626072694859) (lf 8265042167208377647162) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558077) (lf 1099000917779185732) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 778273) (lf 927837191689322542) (lf 972868789983297572) (lf 778273)) (node (lf 4362575901) (lf 1080977167783411736) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 117661435363414) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034753) (lf 7305577260705321746440) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 882786895388639244) (lf 4630618117)) (node (lf 32438747488267) (lf 113263389204558) (lf 8707709970787567370278) (lf 32438747488267)) (node (lf 972888033719779464) (lf 9298167905236374257692) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 122610311200780) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3506553) (lf 107757508788236) (lf 5301739535)) (node (lf 64325255864371) (lf 8264843985735028801552) (lf 7231970454783723536440) (lf 64325255864371)) (node (lf 6107619411) (lf 6715425586424339398702) (lf 6107619411) (lf 6107619411)) (node (lf 68727597867061) (lf 1004400584847409194) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13745439023113) (lf 783715955829489692) (lf 7748461254658811691028) (lf 13745439023113)) (node (lf 66524816023607) (lf 113254932480024) (lf 945863679390908484) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 123158993305664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 1098989367538040895) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 98966985769012) (lf 7305712384087305895972) (lf 1237135)) (node (lf 532543) (lf 85766202261532) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 981897976518230094) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 8707601867903835865096) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 90165322481676) (lf 9597689991)) (node (lf 7315218445) (lf 963883583041880142) (lf 1098997067475222566) (lf 7315218445)) (node (lf 129207314768011) (lf 1080963973643681832) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135039063399366860) (lf 1004411578487455764) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10035389081661512728584) (lf 3506559) (lf 134148203872268) (lf 10035389081661512728584)) (node (lf 93091568025198314593222676) (lf 810727105817378832) (lf 909828285167910968) (lf 93091568025198314593222676)) (node (lf 7852417045) (lf 9298059832039456702516) (lf 7852417045) (lf 7852417045)) (node (lf 8121147479) (lf 118760075051058) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 1008913529384468508) (lf 882786896194338836) (lf 12550643867)) (node (lf 12416630964) (lf 927841584031383576) (lf 118760544010310) (lf 12416630964)) (node (lf 139103322218715) (lf 1135030259721961536) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 120960776134748) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 927848737836482614) (lf 7453331372673524531236) (lf 6510092321)) (node (lf 680003) (lf 6863008536317934354460) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 9298239996915272777818) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 6936804508817045258248) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 828755793682972684) (lf 40134926016521)) (node (lf 16040452239) (lf 1008926174237950042) (lf 7305793452179133595690) (lf 16040452239)) (node (lf 1695823) (lf 138546787123240) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1099000914557960212) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 927848735286345744) (lf 7748371182666264117268) (lf 12013756563)) (node (lf 134702591025301) (lf 900799098364952592) (lf 7453367414664683094076) (lf 134702591025301)) (node (lf 118211661586583) (lf 7600959378354602573878) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 990895278490615868) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 119859854393384) (lf 1062930883168305172) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 112163608395800) (lf 118761349333072) (lf 7010609527555859234970)) (node (lf 778331) (lf 8265105225299742343240) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 747672307484426248) (lf 2056431) (lf 2056431))) (node (node (lf 2751766533) (lf 981891933633462330) (lf 972886382169604132) (lf 2751766533)) (node (lf 98531217821735768226848834) (lf 963856087936139292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892551) (lf 945830694914506760) (lf 1892551) (lf 1892551)) (node (lf 3309861) (lf 9002857859474782650376) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 8117513223126915891208) (lf 1335435)) (node (lf 1035927981531652258) (lf 131954482479168) (lf 6789167522324991524902) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 8043708243428550230044) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255266891) (lf 122608700391436) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033517067) (lf 3441009) (lf 990893079265738764) (lf 5033517067)) (node (lf 102816485367955) (lf 79169132363792) (lf 882803388868755506) (lf 102816485367955)) (node (lf 53331750412305) (lf 117655797940264) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 860280998456541222) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 13691543576) (lf 6936777493816350752788) (lf 1237015)) (node (lf 135802102669463) (lf 900805692213133336) (lf 891820483728162884) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 8043708259921224646714) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 118760544133190) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188431) (lf 981880387217866798) (lf 6936741473815424745508) (lf 188431)) (node (lf 8389107765) (lf 1008923970718318616) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564909216) (lf 119860458618970) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050865) (lf 972858892499451912) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 945837291111350284) (lf 10000343173)) (node (lf 129204361715851) (lf 119860458971226) (lf 8707745999584586399782) (lf 129204361715851)) (node (lf 12175328519692063694914) (lf 98960341893160) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 134155384815628) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745239183) (lf 3375485) (lf 1062957271447273484) (lf 11745239183)) (node (lf 64324987412517) (lf 837748699420753936) (lf 8707709980683172020280) (lf 64324987412517)) (node (lf 133605092909203) (lf 6863008549512073887796) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389300) (lf 1004418177033715754) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10330320810210796666888) (lf 878304192388087836) (lf 9002839851673342902292) (lf 10330320810210796666888)) (node (lf 35737953542185) (lf 131948911853592) (lf 1098986069003206724) (lf 35737953542185)) (node (lf 1810525) (lf 963883575726948416) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 14967046224) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826959) (lf 1008913530995081268) (lf 9002812838871671652388) (lf 1826959)) (node (lf 1564859) (lf 963856087935942684) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 9298167932724164952142) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 747672310303211528) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 1062939679260966924) (lf 11208351879)) (node (lf 7315365901) (lf 1008919579315667022) (lf 6936804527508742930474) (lf 7315365901)) (node (lf 8634058123378647646346) (lf 963872580610506792) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 945837291984273428) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662170760) (lf 878287698908119056) (lf 129756868476940) (lf 87970662170760)) (node (lf 134702591025331) (lf 819734305072136208) (lf 118759604486200) (lf 134702591025331)) (node (lf 7852302357) (lf 8265123228703135580212) (lf 7852302357) (lf 7852302357)) (node (lf 16577880247) (lf 1062972119552196658) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 8707745989688981749780) (lf 12550627467)) (node (lf 33539064487979) (lf 1135007169977434136) (lf 1062968272603676742) (lf 33539064487979)) (node (lf 139103053766813) (lf 963882483865796680) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 129756868477023) (lf 1007727) (lf 1007727))) (node (node (lf 123156108116112) (lf 1008913531129298998) (lf 8707709969688055742500) (lf 123156108116112)) (node (lf 1728707) (lf 8855256896282189807644) (lf 1728707) (lf 1728707)) (node (lf 1876133) (lf 107764958093380) (lf 1876133) (lf 1876133)) (node (lf 3522841) (lf 828737103596027912) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 93463857414156) (lf 79791760605864921497911300)) (node (lf 1425552) (lf 119859854639194) (lf 8707755008982864412714) (lf 1425552)) (node (lf 61028197556295) (lf 1008916274136809512) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 1004406082002976804) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1220629) (lf 1008895936393117712) (lf 9002749779680795328532) (lf 1220629)) (node (lf 134702322458773) (lf 981896878617214992) (lf 8117450201319434911804) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 8265069186607118663734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 909834881834975295) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638229) (lf 13087211560) (lf 9002956945263654748180) (lf 103914654638229)) (node (lf 9224227823600260169882) (lf 109959216431128) (lf 134154915053648) (lf 9224227823600260169882)) (node (lf 1827035) (lf 8855446071655795523656) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 882780298318807048) (lf 2023647) (lf 2023647))) (node (node (lf 125356406513826) (lf 1080971125435793466) (lf 972888581192892452) (lf 125356406513826)) (node (lf 98531217821735768159698950) (lf 85769960554524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 990866691188293640) (lf 16577781959) (lf 16577781959)) (node (lf 3457321) (lf 7748515291257270468616) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 891787498379329544) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 13691543616) (lf 118758262308900) (lf 30239724216359)) (node (lf 127008023109831) (lf 8265042150715703230492) (lf 127008023109831) (lf 127008023109831)) (node (lf 131956832239816) (lf 105013292728332) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 79174032212100) (lf 3490145) (lf 1098971775351734284) (lf 79174032212100)) (node (lf 1966224) (lf 123158389522528) (lf 1098997067743658026) (lf 1966224)) (node (lf 131405532717199) (lf 123158993305640) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194349) (lf 122606553006116) (lf 16175194349) (lf 16175194349))) (node (node (lf 3556974613) (lf 107212852920344) (lf 7748380189865518874644) (lf 3556974613)) (node (lf 9002857884217955877012) (lf 8043708236831480463376) (lf 9002920938456868274236) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 900822184887844922) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315707) (lf 118760409915460) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489084564) (lf 878301994572759086) (lf 9003074038853966594068) (lf 990879889489084564)) (node (lf 4094124085) (lf 123158993305624) (lf 1098997070428012626) (lf 4094124085)) (node (lf 12986944728738600452128) (lf 981897982155374670) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105473) (lf 990866690986311688) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3408193) (lf 9003074032256896827400) (lf 1089541)) (node (lf 22542605918217) (lf 112163609403464) (lf 9002812839971183280166) (lf 22542605918217)) (node (lf 14564270279) (lf 8265105201110486532124) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 115455096930316) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3178869) (lf 945859281344233484) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 79172890460176) (lf 945853783786258482) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 1135026961187029032) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315731) (lf 1004418176765280294) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 117660831105048) (lf 8707664924895688933396) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 85769960259608) (lf 9002902928456405270596) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 981894675969933376) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 1098987168514752575) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 1080971124630487086) (lf 7748398213060121411620) (lf 1319055)) (node (lf 139100906021021) (lf 1135026961187029016) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 131955086524528) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 6789140484234552836104) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 747687700647411724) (lf 13221798021)) (node (lf 1053944578863022218) (lf 131955087138928) (lf 8707773021182350671910) (lf 1053944578863022218)) (node (lf 129206509478091) (lf 1080962874132037672) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091597) (lf 1004400583371014164) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706439) (lf 3506557) (lf 111056043720716) (lf 13892706439)) (node (lf 64325255864357) (lf 963849490866176016) (lf 8707746009480191049784) (lf 64325255864357)) (node (lf 1089990970752647314) (lf 112162266153012) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754100) (lf 1004403883919212594) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1269787) (lf 112163273539612) (lf 7748479269057321205780) (lf 1269787)) (node (lf 66524279119897) (lf 112162266054680) (lf 1062968272469459012) (lf 66524279119897)) (node (lf 6241869853) (lf 981902372551442496) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131228) (lf 990907373118521426) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346525) (lf 837769597188259894) (lf 828752496758816804) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 1134992876326158364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 8855446079352376918102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 6936741458422261956616) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 882796790993436684) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 1135020368882270286) (lf 9002839863767970807850) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 13690732584) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 990873288258060308) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570453523) (lf 878301992559493136) (lf 6567779561946705330196) (lf 5570453523)) (node (lf 134702322573477) (lf 79172890787856) (lf 9002956965054864048184) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 112162400370742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393785) (lf 122610043519032) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944730714125) (lf 107214866432040) (lf 8707754996888236507156) (lf 15944730714125)) (node (lf 103916399648923) (lf 113254932676632) (lf 972892981789605962) (lf 103916399648923)) (node (lf 1135030266232520908) (lf 1135019269706186824) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 115457138689183988937637950) (lf 1062972122370768988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 417827) (lf 102265520652346) (lf 7748515306650433257508) (lf 417827)) (node (lf 1026932878649893058) (lf 8043618171436002656284) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 105012487356424) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 9002839845076273135624) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 8707773004689676255240) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 117658683621440) (lf 9002956954059747770404) (lf 88859811120685952419553314)) (node (lf 8486430125394151096454) (lf 963882480913006620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16108011720) (lf 105014769303564) (lf 16108011720) (lf 16108011720))) (node (node (lf 109960827576454) (lf 3260771) (lf 1098976173398310924) (lf 109960827576454)) (node (lf 92484965266054652776169490) (lf 1135039058432458864) (lf 828760193340211250) (lf 92484965266054652776169490)) (node (lf 1071978770998050958) (lf 963883575726948392) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974509) (lf 118758262431780) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626117) (lf 107214463729688) (lf 6789167512429386874900) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 8265123208911926280208) (lf 972892980850081852) (lf 93696104730989123407855638)) (node (lf 15034163400) (lf 1080966172667019322) (lf 15034163400) (lf 15034163400)) (node (lf 9298289549712696230074) (lf 1062957277017636932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990895282853224596) (lf 900815593925050414) (lf 7305658340891777351716) (lf 990895282853224596)) (node (lf 4362575925) (lf 963883575726948376) (lf 1099008065946943596) (lf 4362575925)) (node (lf 141302345474265) (lf 1135020369486250062) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067521) (lf 6789068426640514777096) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 801722100888010764) (lf 4630585349)) (node (lf 1333096278779002888) (lf 109962102505544) (lf 972878685722312742) (lf 1333096278779002888)) (node (lf 119310502109321) (lf 981870488727535644) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 14967046156) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 1098981670956531724) (lf 9887580933094851559428)) (node (lf 33538930286643) (lf 7600761199080276983824) (lf 1098997068280528946) (lf 33538930286643)) (node (lf 12396716473473078771728) (lf 131949449314344) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 1098983323579875366) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 13087211544) (lf 7305739396888977145876) (lf 14429642887)) (node (lf 66524279136309) (lf 4295295000) (lf 8117477227315245695044) (lf 66524279136309)) (node (lf 138003407855771) (lf 113263388508224) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 118760812568650) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269903) (lf 1135014320159031342) (lf 9002776810074652622884) (lf 1269903)) (node (lf 1135011022429913244) (lf 131949449314328) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990885) (lf 963883578008715342) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7453223270889304653832) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 882795691481792524) (lf 4764803079)) (node (lf 7315218469) (lf 138552156643452) (lf 1098969576328790054) (lf 7315218469)) (node (lf 129206375243915) (lf 927841584031383592) (lf 129206375243915) (lf 129206375243915)) (node (lf 1080994218402152652) (lf 882786897200971796) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361882121) (lf 3408255) (lf 14496169996) (lf 44531361882121)) (node (lf 64325524299797) (lf 1134986279256391696) (lf 972886383511781432) (lf 64325524299797)) (node (lf 6241804309) (lf 98964100087860) (lf 6241804309) (lf 6241804309)) (node (lf 2023543) (lf 1004413779524010034) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 9002857866071852417044) (lf 6107389979)) (node (lf 66524279021593) (lf 98964099989528) (lf 7748542346939895201862) (lf 66524279021593)) (node (lf 68725987057693) (lf 1080983764853276736) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 1098993765584617535) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830169) (lf 112162401181750) (lf 8707691955289546227748) (lf 6509830169)) (node (lf 565315) (lf 8855247889082935050268) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1008926171352268890) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 8707628889501600137224) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 118758396182540) (lf 40133852209157)) (node (lf 16040452267) (lf 1080981571400237142) (lf 8117414162626811232298) (lf 16040452267)) (node (lf 129757137707210) (lf 123151745286184) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040943791) (lf 1062972117538930708) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 107212047908880) (lf 7305649324896429572116) (lf 14161191059)) (node (lf 134702859493557) (lf 8043681215233716191248) (lf 9003002001051137835064) (lf 134702859493557)) (node (lf 135804250415303) (lf 100063611715638) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264583224) (lf 1004418178241675324) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 51131384569869) (lf 113260637044776) (lf 945837291111841812) (lf 51131384569869)) (node (lf 102816351084699) (lf 131948912050200) (lf 1098997069891141706) (lf 102816351084699)) (node (lf 1135030266232406172) (lf 927851482454802504) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105567) (lf 1099008066416705644) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 927843788759089210) (lf 9002893903664964468772) (lf 1466531)) (node (lf 1026932878448541828) (lf 900805692213428252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 891817738707189768) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 972880882732335112) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 990866690986868744) (lf 1335431)) (node (lf 100617059360903) (lf 123156241842240) (lf 8707854084876131860516) (lf 100617059360903)) (node (lf 44535120453701) (lf 112160655999004) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 107756703440908) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3244397) (lf 909828284765110284) (lf 5033271307)) (node (lf 102816619602099) (lf 79167521751056) (lf 7231970451485188653106) (lf 102816619602099)) (node (lf 62127843434569) (lf 981902372551442472) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 1062939679261450276) (lf 7852679219) (lf 7852679219))) (node (node (lf 98966046916740) (lf 107214866432024) (lf 8707628896098669903892) (lf 98966046916740)) (node (lf 135802102669491) (lf 1080943083460100112) (lf 1098997068951617596) (lf 135802102669491)) (node (lf 50033349713947) (lf 927853685907243066) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 108864469598278) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221207) (lf 927848737299611694) (lf 8707610890496253411364) (lf 221207)) (node (lf 8389140541) (lf 113257751363608) (lf 8389140541) (lf 8389140541)) (node (lf 1013431976714764448) (lf 1135024767532761174) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657969249) (lf 7453151213295266594824) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 891794094777597964) (lf 2483200005)) (node (lf 58827831894059) (lf 113263389466702) (lf 882796791798988838) (lf 58827831894059)) (node (lf 1663051) (lf 1080949680529866780) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 129755190755340) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301985295) (lf 3539321) (lf 945863679390810124) (lf 5301985295)) (node (lf 33538661834789) (lf 702640714760290320) (lf 846777890384609336) (lf 33538661834789)) (node (lf 102158438020456222074355730) (lf 810743598491795502) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131109) (lf 882810541734133802) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143619751945) (lf 878297595318222876) (lf 972878684514353172) (lf 18143619751945)) (node (lf 31339772715033) (lf 117653515862040) (lf 118760409792580) (lf 31339772715033)) (node (lf 9224371956933029675162) (lf 131955086458944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 1098989367538212938) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564823) (lf 107214463828020) (lf 7453286336677250744356) (lf 1564823)) (node (lf 516155) (lf 900805692213231644) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 9298140911126400680014) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 9002749773083725561864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 945846087204503564) (lf 10134560903)) (node (lf 4093943821) (lf 981897979403911246) (lf 9003074048749571244070) (lf 4093943821)) (node (lf 8634058124478226456770) (lf 100063611633704) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 1004413777510744084) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512712200) (lf 3539327) (lf 118761349333004) (lf 10035389081661512712200)) (node (lf 103916265447603) (lf 819734301314039824) (lf 972888582535069752) (lf 103916265447603)) (node (lf 7852499013) (lf 112162266611764) (lf 7852499013) (lf 7852499013)) (node (lf 8121147447) (lf 118759201955890) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 1080953531236483100) (lf 7748515297854340235284) (lf 14698127515)) (node (lf 1515702) (lf 1008906378532012056) (lf 1098987168514834502) (lf 1515702)) (node (lf 123709890977949) (lf 131949449314368) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 120960775348316) (lf 1056879) (lf 1056879))) (node (node (lf 10805813393) (lf 963877534855512118) (lf 846766895268331556) (lf 10805813393)) (node (lf 1614019) (lf 819740898383806492) (lf 1614019) (lf 1614019)) (node (lf 1941733) (lf 1080987063925211232) (lf 1941733) (lf 1941733)) (node (lf 3424537) (lf 7231952413996934955016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 846770192460890124) (lf 40134926082057)) (node (lf 131403384971407) (lf 1008926176385433690) (lf 882798990822244394) (lf 131403384971407)) (node (lf 44535523139655) (lf 112163608395816) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 860278799299035172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 963859940119330832) (lf 972867689397911572) (lf 14161240211)) (node (lf 103915996881045) (lf 9298059812248247402512) (lf 882808886426894396) (lf 103915996881045)) (node (lf 135804116066455) (lf 1008918478931623990) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 1004423675799896124) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186389) (lf 123156241842216) (lf 1098959680724140052) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 927851479636181016) (lf 990907372917112912) (lf 9224227824150620029098)) (node (lf 778327) (lf 8265123239698251857992) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 765686706262343688) (lf 2056415) (lf 2056415))) (node (node (lf 6778331173) (lf 1008908582051905594) (lf 8117459195324550135844) (lf 6778331173)) (node (lf 98530627489893313900199942) (lf 981870486714056732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892519) (lf 1004418174752014344) (lf 1892519) (lf 1892519)) (node (lf 3326245) (lf 7305793433487435923464) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 9002956938666584981512) (lf 1597579)) (node (lf 1035923583015338118) (lf 13087211584) (lf 6936741474914936373286) (lf 1035923583015338118)) (node (lf 1477224663142137864) (lf 8265069172313467502620) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7181262891) (lf 108864469516300) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3457393) (lf 1062950674377408524) (lf 11476787339)) (node (lf 133603213615283) (lf 112159849906192) (lf 8707746006181656166450) (lf 133603213615283)) (node (lf 62127843434513) (lf 1135024762163740712) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 860285396503117862) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910035) (lf 13691805720) (lf 7231925398996240449556) (lf 1677910035)) (node (lf 100617327796375) (lf 112160655245336) (lf 7748524331441874059332) (lf 100617327796375)) (node (lf 121510733439179) (lf 8265105217603160948794) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 122610043633734) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778263) (lf 981891932828155950) (lf 7231889378995314442276) (lf 778263)) (node (lf 68723570810909) (lf 117655797940248) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 1135026966556016730) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 8117233999950018412552) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 118757188075532) (lf 11074084997)) (node (lf 129205167022219) (lf 119860459233370) (lf 9002893904764476096550) (lf 129205167022219)) (node (lf 12175256455500754599946) (lf 900818886352863272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 738671709124853780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 3391869) (lf 1098986069003108364) (lf 13892722831)) (node (lf 64324987412501) (lf 79169132494864) (lf 882806687403638840) (lf 64324987412501)) (node (lf 133605361344659) (lf 819754096281436212) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576181) (lf 118760074985514) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330428900450345598996) (lf 89620667170844) (lf 7231970434992514236436) (lf 10330428900450345598996)) (node (lf 35737953542169) (lf 8053391384) (lf 972892981386952772) (lf 35737953542169)) (node (lf 6510321755) (lf 981897974504865856) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527069) (lf 134155384815696) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627507527822) (lf 1080962877555081268) (lf 6936804524210208047140) (lf 8191210140627507527822)) (node (lf 1564855) (lf 981870486713860124) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1135020364117508174) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 972868788104249352) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 1098968476816801804) (lf 13355835527)) (node (lf 1351139265865924644) (lf 1080977173353726030) (lf 7231952432688632627242) (lf 1351139265865924644)) (node (lf 8634058124478159274122) (lf 1080966172666970152) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1004418175557320724) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 89619861667856) (lf 134154915053580) (lf 1204243)) (node (lf 103915996995749) (lf 8264979093723850162192) (lf 1062950674377605176) (lf 103915996995749)) (node (lf 1531287651155066948) (lf 981883682867068980) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 16577781975) (lf 1099000916571226162) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 9002893894868871446548) (lf 14698111115)) (node (lf 67624059232307) (lf 112162668757016) (lf 1098997069622706246) (lf 67624059232307)) (node (lf 139103322218701) (lf 981896882375311432) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007711) (lf 129757339123820) (lf 1007711) (lf 1007711))) (node (node (lf 1335331) (lf 1080963973643681827) (lf 9002857874867945439268) (lf 1335331)) (node (lf 1613893) (lf 837755296893321244) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 115461539487826) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 7748461248061741924360) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 945849385739436044) (lf 79791760605869319544422404)) (node (lf 1966254) (lf 1135026965952036954) (lf 118758664962090) (lf 1966254)) (node (lf 100949364644900102929465358) (lf 109959216431144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792662171728) (lf 882810541331480612) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677893651) (lf 1008913528579162128) (lf 6789149498030877360148) (lf 1677893651)) (node (lf 6936804533563976614036) (lf 1008918476381487120) (lf 8707746011679214305340) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 927841586850152502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 909834883244310596) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682645) (lf 138549404860456) (lf 990910675210174484) (lf 121506840682645)) (node (lf 1548349) (lf 1135017065582231576) (lf 1098999263142838352) (lf 1548349)) (node (lf 1827031) (lf 1008916275747618888) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 891787497707765768) (lf 2023615) (lf 2023615))) (node (node (lf 125355399856260) (lf 102265521111098) (lf 8117477209723059650596) (lf 125355399856260)) (node (lf 118211393167559) (lf 1134992876326354972) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 1004423672310235144) (lf 16577781927) (lf 16577781927)) (node (lf 3522857) (lf 972885280778911752) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p37162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52faa40c3dd2901519e0f69466a873179ca1c420183d208029f5c57f27d54fd61df93f4a7b307ac9ec54cd808a214aa65c1830121532609f94c791061f5e45987d6a98b17dc1105255a2124952a61c5d90c1252562db86c48ff722cc3fd4871911221c240cc8b31031441e8839494a98309b404f8244a97f01943008412818b03140608024a97b00442d881fea97715cc3cd8588a47748ec26a84d122b148ee8bc84dd267d48e6380855d0e9513161ee84c4a21348ec26e9108a20f52ec88384dd247152ee26a84d1220552e61ca94b78a9a524aa5ac1e90bee4f040048220a967071c1c194b1829205caa57c4d5268152b60af80b9037d21b63c98577295212d443a8877119a230443f886d0b12064c27354ab8bae18323f3c8310fcd524e0ea9492a953053c37d84b50a35529e38183768b1b15cc2c643ed80820fb2a52c5f70c19199633386650b8d528e2b987930b121ba4625c883116322cc4584b518ae607242a68588965b2d446258b2f066a2cb2625c34d0676312a5a8c34f06720d2c5a8490ba946242c1a6896aa9470d3c1a5891a9fe33fc4a51816d02de3dc2a51cf9f02d23e1aa50c5f70c113fc67c88f7b02d63fc2a4fc059293b00f4043549b84d6090aa2bc5e928ad52668c2934b09a64e2262bc76b0ee61d1a262c6ab09892d6e62b8b5aa92f15fc36f840509fd5256886925109a648fa989d14f2626134c98044c581f213124bec97d143e0d2449750a7a14e40cc26990a2a92715cc3cd8589282e0f22677c3db0c62171a1bcc3bd06f10fbe23083ee98af33bc1a4833318ad33be639833719dd524602383ee96b72d6c59f833116e1523e07784c6a91b004400c8086a91700f40899489802a021aa43c57f0af61422a42c2ab004a08e40ae837aa907016411054818afa15fc260547f8bfe17ec3c2429383ce0a4aa3ec3dd01de1312a3dc70306f151e669c8c1707063462a06c79d281951de1ee84c4a8eb178c0ff47bb90fa1eeaa39c03d011951c6993933308ee4cf2a37c1eb0bee0872a36c1d7074e1594a34437b877a0deaa35c3bd0e060deaa34c1550315519e31880a7048d51963c486b50e3d08560f1804d0429518e339866f0b8d16763d0859ca8c330bc0568b10a8bf426c09c903e8223010c088545d8f161c7a41dc87d107508062f480470401516e348868b0f0951663a186c68fa3208c3e85457808e07faa2ac1d90eee1da42b0859aa8a7407481284d1200151462da85b70e1d513e2d685af0e1d4ece30093b2a89b04240b9448f8af602fc247544b910a5126450889f0d05511e32f83bb0166099aa22c78f078d510e2b98797094e162aa1cc1e905fa50e2a20c3cf0b9a0f82a1fc0cf15fd50f61ec85810afe104a406c8b9101950ee31d8da4a873010c1005437817e0372914d229045608a48c65229a452089c8e05435a86a174c2e7934ca86b47b42e591eea86703e4264430f87720c3aa18c02f07c201eca17c7b71069504e1da9412a85b00bc1f0542b87b2017c0648412a85315fc32a802502a206faa13c825100f23344035425835206ec06e47e191821f82a11c6ff0dfa171a10fc1eb043d4ece0f593b2a843089c904541f8bb218220ccc19901a55076380855d0e991d462c080c90ea1506e2eb86250c9d50662b981d52826162ca0bc82d110f2224443541587720cc4a09c1d5079550461dc82070cbe09a40ce8310a81f1bec0a783608e170ef4385940d8cca1e12a05c57d077a1c343c2418f8d361b220c6c18d0346063aa04c5ef00a60feaa03c07d0fe71fcc3dbc8bb0f6d50162ee85d728074ba49fbd3f72135500613280cd05014ffe3818784a7fb21ac46687d2a7f71e9c41948979156225a9fcc5b30b5a09129fbc25b23954fd63718131064d213642688b910654fce12d909aa7e3004c005808aa7df007c00583eca7db1a343438784a7d71b8c09884fca7d3048c36a93e782864f9637893e38fb6222445a53e18866023a9efc3b902421b5c18886f127bb205c46688ac82371c0429b41158bba07f2048c11b001a0452047c0910012023a9edc57b0b394f561ed93d4a7b317dc18c806104414f5e0758110a7ab18c4053845aa7a74f4c8a782f322554f4e17c82eb22794f4617c82df22514f3e1eb842d07d94f36385837681d703ac07481be8ea319d424743e987ae0fa23a7c74f0ed21d429d5c1ef05d24eaa9e5d3b9037d4f262c0848e908f21f442353c79172213241fc3d707dd1e9e3d3883ea78b0f5c2f483ee90a70f5c429486585da0d62420c7a9109d1eb63d68864901f1eb440747a98f5221020fdc1e905e207ea9e1c3d707d9214e2f283ee8f631ec442941ff83d207fa3fcc8b90ff14f060f485dd03fd080e0f48202a77f07a42ee8202a77b22143e4c8a10f914eee0eb81868cab04ac09780248ca319542d68650a77304b40948024a76f1c040ab8536a76b02cc06a53b380ca08829d8c57d088a123a9d7c81d119a22f21e4c3b507914eb604f826d04911b3605680d08d8f1b342d786c6a75703b435082a6a75306940d6818aa74f054c0ab845ca74b1dc43b7817902fe06fa9d1c1a7035e062a9d0c4d709964b9a9cfc31306a94e7651f939b896a28ea9cccd61094e2ba29cbc4a1092e36229cac33f068224ba9c9d393272a00a40169028a72b4e4c7c680331ee14e4e0158031006e3dca9c8c1d5078d) (ReplayFast.packedGroup 6 0xf042c087510f0a111c34d85c6aa3f0a1ca14d4c51f0e335c2b294f719c20e9c66189c31382075ca8f864708de11cca33820104f632dc11991a51cf246a42168cd3092a336405f8669286e124422480410bea016ca148410aa3f333c1bf81d50f360f244128807105a221c671951d01ba09fca8f8cd309421632a8fcc49199e02145a78359277e0d248e3849b2396336421486750921547605880bd196e197ca8dc23304cd54663e5882caa2f158ca7b55158f360f22a89c751050154463cd83c9282e162aa87cce1296f0dfca5b8cceaa1b128424a8ce319b2542e05f93b0aa1353e434151cd8bb218327c3cf8719c22f442a69509169e31246678359069204548e655099f0e338429e950786fe5416a498ccea9ff1c0429c54e7905e22927c3cbd118920dfc5a78f8729fe2b5403894e7011e333c1ac8349015a3de2a81c7a51065539e038853d0386333c1a494fd10521f5c2ca850329cd53fe29e94fb83b6166a7c3cb4f17a2531462494fb19a601dca818ad5011e53fc0568f86aa073124a6281db0b3601dc1bf95030692333aa81c1c30aaa337c082814b028a05cca80c7e10fa953ee5e88b4f298a31241bf94fb15aa01c46678359069253fc7f193b5239953fe2af8cd6a9fb0d241e154fb8386076c9ed859b0a06155466d8cdf020a048c0a584b502e61f8c3ef886f10ea139c3ad851aa9f3228c2c654f783b2166aa7ac7db105953ce7f38fd709ba3e3aa78c14b0dee12d428d48a3910e228aa77c66304d1520e2fb9482a9db176ca75c5f50c19505606a94150d0553a637b851aa98b53145a754e78286048c66d54c5999e53141d954e59152232aa71d4d329c31c84a6fc8a9110153769de80d4a98b53146708ce50a960dfc3c781cd18920d241e394db905a221ca5d54c583b253142cd54d983b24f6aa62c56119ad52b641d87eca953010c9df549b911e21faa42c15719bd015602a8057037d51163d787eca863175c304542d8342224aa0cc0d30d0250563e688a4a81b19a424853df8bae52829e8c3ff09fd4ed601f93bea723153ca694b5b81f21aac1544b2d8012005408c497d83de5212485c1eb298921b636a886c91af0f3ca1848d5a4764d222c4c7930b11234e1da941891a30cec9ef46cd838a1b32466c57d295923062ba94a8917f1bfca0648bb921625f245cc1eb29350fbe1ed83ee91672cb45ad48ab876a5112450c3cf285922263cd941490fb0bdc9e8428f83ce0a3a1e5c3b50795099e1dd826688870f4c221487b83a24ed22c5c5730b150fd61e883f487f70f441fd431187720c42109c1e30425083e0f1820e8423078c1084269877609a2220c3d3088107e60f081f8852b079c14a429183ce0a42418c3b527210f1e1da83c6878b0ed41e243c3876a0f0a1f0c3cf07c10fde1e883f687f30f441fc43fd87a20ff225bc3d5096d14662ba85188a3b15d428e447f8af211fa3f5c8310fd520be418882e8fff20c43ff47dd90621f723e6c8310f99068644481a08fcb22243f2485991122162411c88910f51f2e44487ca8fb722243ed40079046001a3fbc8230fed1f1641187c48f7b208c3de48139046204a3d7c87d0f5d227e450889e901722844054805914220123fec8a10ff9219e4598866902b22cc40a486f916621ba454c8c1117d21de4608876903f230440f48039182200a447c8cd111d1ece46687b290eb233443a486b919a21aa42bc8cd10ad2076466881c902f233440b4899913222a242fc8ab10bd214645588508f8722ac3e1485d91762172446c8b911191e9645c87a48ecf234c3b348cf91ae1d9a465c8cf0ecd224e46a8766912323443b3488f91961d9a2d4c88f0b51223644685a88fdf224c2d447ed912216a20d0c7ed03411fae3f781a08fd31fac0d047b38fd20682003c7b3000d1ebe3d780068f571eac00347a58f4a001aa6bc47308b95356022883e86c30edc1b04363876e0d8a28dc5750a3513962bb84e489cf15dc27344818af2120221fc3d3087d10f61e9843ca9a715cc2c445858ae616122c3c5730b0d53060f694c0a9770754a5d54a7877a529a1f6c3d707d9046e2be811a8b3b15ec2ce548383d6520aa48c3d7292133be0f68ceea8f70ef4a3d548f87ba523aa21c1d3288553463cd9412a8671aaca19540f876e503a08ac1e9022950261e89408a99f176c9e753cd877a4f329dbc55d276d07ee02181fa84f30f0413c41fd83d207f2249c581092509060f68240848b07b4122424383da090a1f5c3d707d514ce2be853287cf0f5c1f3445f87b6117a22cc3db08b1115e1ed8456891b1604246448b8b02122a248c58109210c961df832486530efc194432b877e0caa260c3dd09810df61de837c86ef0ef41bb4375877a0dd2110c1eb044108760f5821c844707ac111424783da091a9d6c1ed27590a8e0f782a2854f07bc15344c987ba1322261c3dd0985086e0f5821a88230f6420845018afe140227fc57f09fd13f62bf84fc86470efc1914327877e0c9a155c1ef05550a960f782a4855307bc154424983da0922209c3d90825103e1ec840e88170f64205440d87b2103222dc3db08b511761ed845c898f0f7426344f98afe13e227dc57f09f516662bd8598a76319a49d8453b8afa14ea29bc57d0a6d14d62be85348a7315f429c53a787b64e9a2cbc57b0b2d16562bd85948b3715ec2cd54bf87b2)) (q (ReplayFast.packedGroup 6 0x5444a8081d70cfe4f2c671827b196e549ca34818b1986054c1c08233048249aa9e5cccf2a024fe4a8b8ce103aa54440eb867f0cf2549ca348cc307025454416882519ae221c40393caaa4f4fe4ad68ccf2a02545c670951103ae19fc29e95550702330c0aa947b030a03b4a7bc03d022d4fe666795112a02075c33f8ce50f1e0e5c852952719c256ac66f86f72b3a338c13d87a127f2166c29e94f72ac15676672952719c2333c1cb95010cfe19e431d930b2b3a1942a93cccf03aa549aad6d5012a22075c33f80dd2b5a4e8aad5c1570aae062aa80ccd717a254041ca8cceab2f16b42de86c8aa63179c0fe550197a25444a80955119c20724a988ccea7f3096c12a91d724d64efc0fe800b27f154066728cd72a022f4433f83a12b2d54065e8950117a256acab88ce10742333cad7d53b0f1e20b441388230fca22a4a8355ab911620bca9d8cceab4b100c2485585849e49aaa88ccd7050e19fcad28ccf2b5e2b54ad5951719c2074ca8886470dfa1d3cac28472ab5f5694ad595ad8aca335aad5cce5199e2b540e895a52a4e3384ace8cd6ab531d343a786fd2b4f176436455a595aa2f44056867f199e0e5485255a38abe166aad0c8771101567e0ec85612ad156760ec867f0ac2062ca3481571986337c1c285452611566e1e481752b331f9441640d3816a034aacbc5512611545e3cf95168543085c1508024ab2b177430647ab901e1eaaab5c1492ad5564e0a88153004955ae1c6956aab230d245a7558f8242050a425c7cd1095563634f947cab170554a3555898b1a531ea638144ab0f11c4ac2c5e50d91560e3b587730e9956063cf87030e9954463ce867f2a22191c3a655118a7a1594a88839719c955fe36d878488ff198c23f557d8e0e0de4352c6a50f0955ee3318266aaf3010c1015527872e549aabbc82d110e16323d8c7b10fd9521633f853d0a8252140c555758e0215543a6553b873254eaab9c77b04f155c62a7878d0b1555be1189446aadb0524ab5c6f906c555a63d0859aaacf189c12155658bca4f0aab1c78f2ac30f24aafc7212abb22a4413555b84660d8aaacc07301a9555e0ab952eaaab0754a8854f9a9f21a02aa9c43708fd55463cf855f29f5552e3fb883ca77b4ef42c65549878e5516a7a8142aa1f4ee41944481816e1202a86c70d0a7553f6082813e9f0f0f24a8c80d290f7539c34047e78fce232233fc37f189219fca7e8ce12a961e7443d8cd70c8e543c1d38565199e0754a8a882d0f965434aa28ad51f0e096c126846f28ce4a02aa2ccc304f632dcaa282332502548612d907caa1b333c0ea9515104a207440385650c8e1e744e189c12a42330c13d81d7196e551423982332a920374aa6842f19a6543466f954f829e1bec1b1554da102096c942552195aa09f4251849d0cd6334c66c86050c06508ca908746aa1f2f44a7e950e8a3b053c28e554b99ca53f4670854b06fe53f4a828ce0aa9302c405f82670cc63362aa3c5f700b2087aaa2c24328ce190423754e1a9c2162a0ccc19902e9550e0c88362aa8317dc10f553faa320f22a9ec123028554ee3c783c8a9fb19fc3d08c4906fe54eca8b8bd119ae157ca7d859b15aa07046678b4f069253f403888290fae04140a2553b8cfe1e8466b951f0765541e29e855319be052c37b851b02e6135438f550183862d3aa5bd501027919fe143837f199e19fc67081d5296e1e1c1e48825100e20b444395070f460e9c9e58cd6aa6b178c0fe552b82ae14e2a83c67f19c2335ca5b876d19c60dfc5e88ccf039254c45e884a709362b5466c9507017e4f24222952aaa3b01d406a467fa96e338c1bf879f19ca333ca9a951d0cfd54e630084108cff18ec33f553599ae54d42b081d9296e333c3cf8ce50eda338c624837f2a72334c24b84a519b22b5405f8491286e016ca39818702aa0eb2a9cc56103b2165c2818b4f19b60d240e68123115620a43eb8143027e01a403880fd15aa061ca9bc1af01b954d6a5b879f076554ce0a585492a5b1bdc28e552597a2333c6248b4f06b202441a481050aa244e2a8ec8a5105e50a4a7bc1cd169d52de1bf8ce319ae5494a5b83a70aca333ca7b879919c207541e4882d104a221c40382872797333c0ea8ce30f32330ca8e827f0b1a0f040eb80dd13862704250849b19a6336404180850b0219d43a8849128ce112413c8025276605449e554b7aa5a52dc67055318a9a5442a5bd4b717a154be2228538aa5b335ca92855f29f62b546248ce3199e2f440e3837f298a20a43eb952d105a1f2c0568f86aa5b166c2ca81db169e2b541a48071094a050c66981230a06336aa95c54319bd54a63ae867caa4b335c1bf8ce50766547c6708ccf03aa5494a93c54b2a2154961bf8ccf19c633943c581d5079220a43eb8c49094e126c56a8cd903ae160405f943700d22d3c1a483ad077a05540df811d0285548e2228750aa3f07642b0859aa9db058438685388d0b04140b9467f8d0a1d5c33f54c5838e50a63cc83c89f0f035c0388b4e9d0f155c2cd487b98920dfca628f87199e335c2b294f719c21e6c0ea83c9105a1f2ca148ad52a3e191c7438cd3094601d406a887b016202d465b8cd90cd61244a7684729d0f531466b951f0c8e50a456a8f870aca53dc67089c3138209f41e0866b0c0a180c08a94230e8e548466c849d1d0e063e0c78784aa43) (q (ReplayFast.packedGroup 6 0x10b430742b3856639dc1e095e91d3a093c7578eacabd30acc73b95672bd157ee21683e6abf31a7c36155f7885a57d62ed83e6abe70ef41df95f181f21aac15555ed8c4a192aa67c43100820faa757c68f04fd3a9602294ce9d47179c0ff4e4384860904706c5ad001607fa159c2b31c1a0bdc72182f91d4a3aba706ce0d2bda3a8aaf7c043278157b612e82512bd93a9626e94571d4957b67568e9d2acf0ef41e09566abd7013c1fd55e38bca0fb27c3c4e928f93a7e2748427197b17d42084cb58bca0ad621783ec85670ad474f8f8705650ad6af18e77077e0ad4159c3bf07820acc65a83bd197a578c73b82331d3a090c31395e99d5a096c70655e3aa6208047528eaf295213747214ea18862579a159c3bf06a20accaf18ea0abcf176c1f655e58d3e523aaf1d5e306620cdc5a155e396560ccc61e42b39f0e3a7c1df82b31cee0ad615895e285673e1c74f83bf05663abc15a95e285673e1c74f83bf2872390c15995e386a23a827c3c3bd077e0a9415193b10b5e1a840068e4304063abc1688e769adb197c3404af3876e1be44474aeb8f3207447c346a98d522bac6b5849f15e12bae253849b15d51aa65798d6d093a35f2352c6a90d49578637c8720abbf1e84a7d55dd83b61672aedc1a7279111fe05b847eabb3028423655d783ae062aaeac02d0456174c163807f0fe71fcc0fc55d38daa048c3c981cf2ba34f9409f55cf82c21c3429b4ce58f1a3392ac4c1cf00e6128cac455cd817202ec01255a38f3e568aa8cd5190795572e0a486f906c15726370832aab8f1e342a0858aab8b07642cc55c383b64f6a069c1d3093a034aab6c3a1046655b2ae0c1230daa139aadfc33b024256f636b8310a87750ec6d04d1d8df21bdc68e55bb8c761c92adcc1310a0156de0e78142ab6b1b5437640f381ee03cc0df55b3971a153c58f55b182aa0e8c0c24393839a0e4c3c7833f078d56be1de8155037d569606386692b4956b6039958eab53152ca49559d8cea03242485591808a045aa8ac1d504660e0437d814f2a2a0d8cac5c81f104d2016313824484cf509c1334801874e562a3abc1d52a29147637d851c84c308cc1c0826110022014403882b04ce1d5c1e4557d82aa51eaa97c6a10d91549e41283ca8c23052c2a3944c8c1f183c2d58610833307143e587e5033153860268212a98f01cc0a154858c5e091aa34c6f70e41515640f87d4904320840b9540f82520c8a145c28b281d50662a581cf19c94ec607682a2a62304c427f4ce5a9a6537c38f4ce18f1a538266fc3dd07b614d266dc44d02be14e266cc44519a5335e056941899a71da43b68539199f06bc9e44cc38fce05d2410c7e510412d3e3eb87e895ab1f9c38f49c18296146a33fc1af0a71063ea8183e082a719fc5a794c702a6063c56a81d7199e0e04a348cc2831f063c4e08ce4831f2d3ca638cdb19c6338466b867f031d2706a938153969e531c66d867f2622054c66c89c119ca335c4e1c0bf0cd212440eb8647286e06343a78473007a176421593c29383335c988815319b202fc66d8669279210dc5a794c719c6338433f8ccf03aa5454416882303ae4ec40c5948519be051ca964153969e075c0a994c719b6338c670867f1386270424a8cd3274706349d1818b28aa0372988cb4f298e336c6718ce10cfe2b5466b931119ca063e3ce8647031e1de43a65311969e531c66d8ce319c22b540e98ccf2a2a20b4443854b2975338e0ec956899b72d3c6718cdb2a5e2b54abe9310aa5f336c6718b4f02a6129c988cce12a2e54ba66dcce3298e2d3c66d8ad503ae4c4466c80bf2afa33842cd85970eda1244ac88429286d56469888cd9017e2d3c0eb94c72afa33842cd876d092219fca1b818d00b651caabed31119b22d3c0eb94c702a619fc4e189c10942334ca1b818d0316515601e80832b254c465a781d7298e054c33f849b19c253ec2bd8771031a4e8c07594f701b9336ea638b4f02a619fc4e184a7094a127c66b8ce119a633640ec951728aa166c2cb8ce50f0e140c6678cdb03a20f2441688232aae337c37b84b50a8a4c4428d88c12866051c1bc8cc2a98f335ca638b4f0aca54be6729527872e333aa92c3bd2af9541601e80550049531e5a78561298e338265bd3172292137497d4c4980aa021a5e8d4df29a52d3e5a78cb717a233840ed859b0f3e54946724bd197a21534667879b189132de5a78cb72a0a3384aa88cd6aa2301041f45507872a566aa82cccf17a20e54a63c53d2a09452e3eb8829079531265e88ccf038e534c445882f282656446244cb799ae2f4466781c719ca0e6429e95af292633825a7d4c7196e335c56a8ccf0cfe2d3c671879d0c8e56a25a7cbd102a619fc4e184a7094a127c6708cd319b21e7c2cd85950346140c5a7809119b60414a808cdf0a8e12d48a5917b070650cca3d8cc2aa031c04a974cbf83764f2265bd4c715aa335c66781530abe338425384a319c6334c3ce818f07820efc3018cb7197e0d4c10e8c490662081c75054c799ca531c5e88ccf0732154456a867f015a42aaa63d4c719c22f4466781c72a76209c454882d0fca208c3c783992a0e335aa63cbd1199e071ca9d882d110e153ca5d53f99fe648d411391dca797072408294c716a1063e0a9867f13862704251849d19a6336466b85810cd2191c30186052846063c3a44153999e) (ReplayFast.packedGroup 6 0x764ad55571839255c2a80c5592a01555e2ad955690631e6c418570d807e4f02b85c0bf28194ede2be93b6ae1300ec1f0570782aa0df2b82cc83093a321ab81c51f08b90466021818305ee0462b80c53f29754e8e0eb93a2adff1124061848cadfb016c2149472a6231b8c98856fb8bb210cca5256f98be217cc3c256f78d420b743644e1f8bee387aa67c5db299d5bd636b830e9617155c67146a996161aa2804c1570a6d36e60ec8596962b2c5420e841b26412c5680484171ffd2c2e5858b15093212946dc4b1596162c2424b8b14ade718a422f4b0b8946128424a8b0aade3156c26356ef80be06fab76d6ed15fe12646c456ed8946125457c4b01adda128c2508b00addb2bfc2528da0add7045c0c356e983ae02ec0df56e79f065b9680c825b1f61384e70982bb05a24aa2709ce1322ed5b8e35282a8adc3160405f81beadbf073409f56dd83d60f643009422924f150ca694925924a249c2e356db838e07440e68a949b9315cc2bb8dc8adb35b64084810516855b6658d810717995b5eb6b854317f6126c5f956d79a7e126c6a756d58cba5122b69c66d0b8d5b462a9844519b2166c0d181a70a721dd49e4550783921e6ca8348d38f36234ab67c0a50a4e1172b66c76d0eea1d1ab65c1d7286d568646095a10b0d5b260e9849d2b8d5b1e19a833317555b163c995b4ad8720bca6854918bd25242762cf392cde3b12b60c69705255afe16882bf1cf55af62a08b8cad771a8436245e78bce0be40fe486b90d622b2b5cc2ef06b13b26b5c8e7b05963b22b5cc2bb057239f2a40c57f0afa520426185af001a4f0ab3dc5e72cf5599e2319666ad6f133c7a256b5830a15aab59c7490ad55ac600d845ead5f1d0432656ad807e07fa770c2f304013b1e41b88970c790ac676382b105823b22763cee1056e3b1ab55c31305495aa631a8468ad4f0cfcb52c13f29ea0f1ab51c04303fd5a8600d800b02255a7e1568090ad3b11dcb3c569b83065a661768090ad2f0bf417b8748acd3060c2bd857d2cd15a5602182f7277d5a4e36b888ead230bb41d9564d8af615f4b26568f8c4e091ab46c04328e9536e0ea879b29b60f2ab28c57b0afa59443a18566ad17305c2a18da2ad1315ec2bf8506a77b127405a81d3277a0352791c49b0d013aa62bf85811d5252fc78f440d9bfe103479156878af615f42a3854d1b315a16313864c9147228c34056838bce5a0617c8202acff1a8407682e9055159162329644acfb22c444856518af606ac0d9857d299a5942b3dc2f303f959e602985ef07f150f62bf857d0986520400a85b7287959de4288e10aceb073c3c98c4ba9a6312c378405180a21e929f4c34f27d110362bf858100b61094206567388ce1784a6a56718b7a1322b37c57d0b0259b6053863108bd59ae35082a8acd31d0c2b556678afa160422c8457001616b441f566589362e22b31c57f0afa50cab30c0ed022d55ee05b957aacbf0724a25858aa8271e6ca098267816e198c133565d8f3219740e8849f2cb751241e556598f2e129ca259442acaf1e641e25449a89220aab2ac57f0afa593a088c0ed0221594e34f9480aca306142b4564f81de130aa19c3dd286559363a281830ad5592e17581fcac9300fca3a564785a207e2abcc5e305ee55e2b22c57d0b02590e3128456ac83016c206563f8f3e158cae2563d869a58ee1e5961d905222c437855618f1e1bdcab0553980ca54e2adcc5730a961acc2c48c4b0dd954de1d2947aa7ff1e749ff552f834654da108c05304213f3e1268fcea8b317d420751218e0214ca71cc6270c9d38c613588049c4b1b7c2e34e238c62117270fc26b043d38560ab853a9c270af48904e11812e18642204e0f89c6142a703c6c10e910dee05280a706f5379e37195b88d3300cc0168f7c88870ba4a9743af85f60ef40c183ae851f1e541e38bd50dd9083e70c8e151c125874159803b0baa384470382bb01c2083c707828f1c260c3411281f90fe21fe440682930b4a1a4c34c82131c4a012c02680531bce387c71583bd078210a4274841128ee16d400d8248851f136426e8e31046a38e2107c0e10576175401d84d309b213747128e311c5638e434f820f1c2608d61779458841f0acc186822503f21fc43fc880d278e0a4c14785a70b4a083c1098235009601340298de71c3e10a4274840d098211d4288851f0886388aacdc1c72b3538de347941a875f1d0c1d74e159c6e3852365c5d90d9538de704824b04b2383cab38e3697ab20bc45b47ef852a204c3f74bb397aa081c5d956398f2a58de37688b7105e0f2ab1ac795079558ce1cb8bdeac6303bc089562f877a0ec2b16c5ad0b7a1b0ab15c5d90d8558a62d28292ac4f1a3c3275625877a0efc35082e70549588e3fc8210ac3b58747038e192be6134c7125621809a04e403c561f8d1e0a0ab0ece19077e4eacaf98e2509a238e2b0dc5af0b6e183275bce19049a3adab0cc7eb10e65702420c8410881585e00493c2ac2b1a7ca3b53cf8bb24f3aaa5c1f92a960f8278bc419083a3c5ab09c8470fd958460c18112ac1f048cada960da7c604fab05c51f098158262de86c4ac0f002400a8116ac0b0ef41e096038c62029c12455fd90e2224a159d5fd0565580630f8440abff002441f4a9b95360cd454e55fd877e0f04a3755e9884a0fb2756c5db29a93a7602d84109cef)))) (q (q (ReplayFast.packedGroup 6 0x1e6433e585d8f3219f4a739428afd7529cbf5947ab0b706940da80dcb0b30f641eb8434964760b40e681c716451f9e37c81490fce1c82c2bc6bf28c5340eb638d0293c7278c497582b8f061e0431582493056027c0df4ce58d66152c67258558abe11cac29cbd50ddd084e0298212b0a301cc0a046858aa21a129c8c7892721613e36a942cb09b155ca95583b8f2a60eac25c1cd03862aa2c24c0f9098d611e2aa8746b08b4cf49ab84192035610eb768ae8aed75dac9ed4add8dae0cd4ba74ad7894e34da54dcadd15360d3419d8ad695bb2b9c553833315b961060d1859ab07f102403357af8eea1decbd7583daff60cd4489583b8f1235524f1ca1f0666278ac1cc1310a152f462a78bd0b06f1e641e3582b814660aac1ac795078d60ce05f848cb0631e4c3ca8d50ae9f1e54ba7582f8176019aba8c7952ea1490e027804d248560b60ea81c9039e2c6ac15c62b04914d5658a9015266e10649aa58298a8e35329cac5d92fa926de2fc840a8eab5f0c3aa490f936e4e540a9834d121d26de4db8a1f068e246ac13cb6d03862fe2c12cd371a6a126c69758238bae5f52c10c53b0ad9607e2a48d98b03b1734b9458158f061dd43c0876d30295c16b828ac2958b2b2424a8ac4b037017c20758198c560912c0bc0a3037d6056a3f8222b02717142635811852e54dc0d68326b01f04c4be0832ab01b06bc1be57ff86765ffac05c5632bbd506637c838b28315ff63ba877b09725ff2c04c34d3001601e1a697f2afeb5fd43e957478c8e5d1ab97c5732e5e249aa32c6b50f265192c02c3dd2b9e29fac01c62b048560061ca81050a8e5d8abffc7890386041435997f0a9fb070ca7e54e58dee539214fc3a3053d5c9625c85590a6d0a7e14f9724affb0a7c356574b82421b5cba557fb92360cec4e6481badea206c40b88870fb622b42c4813f09b61bb21c8c3910c214f769ee972caff312e435657f783a612742c648ab838e22aabfac14b0f6522ae3ca83992c3a22aabb1c1c32ec60f1abf9c105039a0e642a888ab2ec720a441687d70fca5d8abf8c1210dae5832bf7c33f02a55fb65798824825b0c9c192812d043d5fae0ae8244afd3191c3a3439f8f1207241cf57e7839e56e2bf2c1052c195f8e310864cafc305541d1829706f15f7e0f581ef06490e7e1cf97deaec75d8c09f57df8a9e1ad4a32d46529a55f762bb94f10dee21de43b88caafb70b7c3a457d98be21822bebc5511043572c1c6814910415f562f88606afa7188432756d38ce25b4abe8c13921e55f3e3c486b30dd95f362b094faaf971e0c3c080eb02255a9619996a4af9305841d853e3a7c65b7abe3c1070d725832be2c2f30e915f0e1ee83d909f15f060f783dd0d56171abdfc29b064d5ef619a972caf770afc8dd57b9839e0414a648b50af6f041c35c81448eab195427f46f38d3e1b22377c6f30eaa1bbabdac3850df25ece359871ea8cb220c44088b111521bb43ad9464af2313fcbc884f8af63027c1224cd59b061ae466a57af8a7606b428047e78fce05cabd6c1232a915eae35d81528e4b1e2439286f297a32f44af057a9820a0512bd3c4b526f15e962ae952a8e4b5e1c392560dac1a1bb2bd1c5030b395e8614b93f4af3f04c419557058b065c12bcec12709cd2f3e0828107179d5e6e3c98cae9c27384c90590f3057e46e2bccd31106ad5e5e2a783992e655e5624d81cf29f15e4e2819310af2304ac263578f852e54dabc6c1212de95e2e29c853302b651dabc4c38f2e615e1e45488aeaf0b1e5c2c257838aaa14e2188c81906211fce3f98078af031b5c19d86f0a9f31e5ca7c4b4f969e04fabbfc6d702424f9abbec16102b2131abbdc14327c61bb2bbcc13106515dde01d81f8aeeb22c43745773802a0222bb8c02d00663e22bb7c6b30de55db61d3874c842317bc108576b834a13fabb4c1a527b50d9e07a8366aecf071c1cc88aaaecb21dc4134cc38296330ca344e07886602320c9c7750eda381a0a2c6f3116a1f6c0a0c14503260502bb1c19702e52b2e5658ac52ec3126c564575f869e2dbabaec06104415d6e59e8c7106663152bacd1c11f4e10748e35549839a5522babc5590e8d5d567d99207083a47a2b9dc16106f950be032821e810350bc04055ad80c25cea9f2c6d727ca56b2ba9c04d2e515d460e6974fac3a0f1ab9bcfb12e6e4792ba6c06309e210421b3c36705515d2e3eb881911625bd409f82bf0dd95d263da807cae8f1dd43b6855f0e8d5d1612297438016004c04657418dae0484a16405780b2015c195573f8f265cf60e7858cae770c64110573183aa5cc2373c6e7111d5ce67db841923f55cde20c91f2ae6b0dac1235733a976505c41857318f3655dc418572f8df6526ab96c6d70de15ca60179728ae5710ac02d9458ae5301f4b93d42f11415c960aa8378acfb59f4378572391622272b90c1d70309316e63a838b18b55c7e02d840eae3b519c236571b8d2e038414a571998ea0e845da571781c25b02b8ac88f115a1bb2b89c01304890a860f782a0938715944e154d78c52535aad0c53f2b4158861149620ab731e24adc55bb8f1656eaa0cc78d283156b60e595ac924f072449356af8bbe5aba9ffc3bd27fd53c62a394f08b1315cc2c457118f262342b84c5d52e115c3e1ca94c48d3300ec34c55cb871a572a743c1d91d0d54ee0e3953aab57) (ReplayFast.packedGroup 6 0x61b423698b5a8ce46a22fcc5f90b8d62a633b920f0d165014bec586db15262d4c368d38b16b0d2c1a78b648d13096c8cd46738d1219cac55c1572bad5a2eb458d9cb0db0d245c55829801a00540464677b15619dac07cfa521595f4ea9098d321a6093490446778cee183abe5d7cb04b609548cf57cba0f2093c8275421a71e4d1c26e91808cef19dc9079421318e46a2b6bca6f096a29ea7d2d04d1f4955163148456a09b0974129825920913e967d2904d049e41da7d2c25b1f494e5ec0793ea9b17635c9cb84951b150dbe051836f01ea058a33bc67730451ff614b8be08cef064cb2486768fb31ff43ec514787fe4c4233bc6210be2064c21595450bae193c232873f0e8a1594be998330cee02f40c980db318e5f2c18397c120fe451aaa2c76d0eea5514c5a874aaa8b064c0428083316e1db4ae18621065a01a41bf83a90e820b5c17685d70862193c06c80db04fe11acaa298daa2e345c499b84dd26f95516aa2917109b64df2aa2c3db0cea18843278b230c6a60a4c6e954530da255c50d94b9150155163c187750f02336c05296d7037e0f0c08e9544b1bb2c942a68ba8b05319d459187750cae62f4b6b8cdb30da285c48c979514155b5eb6b9828b1b74d148bf84dd27196366a33846ab1af4e5c6d057cb807a5f2ac6ac14329ea0f0ac60c7750ef614040d68536b16f608c907c433032541fe907907f316e094482b84d120bd41fe12b824b20fe134484358b9849a49aaaa5c5d50076552a85bc4d5216d483ec5c824b04ae41e28a3d313214e451c8f3824d24d143d687a920f21f943d626884dd21e9451e26884dd228d4906c608c88a35346a49205873b0e65f120c9c68b03252eae1a58baab1a7548494058d183b650da2fdc5fb043962f6c5e986ab19f33b419b8b6eb05360a45fc4b3198ca31fc1a68b3091471e5c451858ab197379c28458c98bba182aa84c1d52a115486c64824f2a41632682a82552349064e0c9860eb18b095c842588585ba0caa0c9d69703255d8e0829762a43b322c683cc67066a31320c9cd07032603343bd9885318e627420a82ad243a61fe7d3825b1ef14876c39987f243a09548315873a33609548254d07b18e341ab4bc5dd2fb1341ec64867303d252f40c996972fb609fc68382f9310a515c20a9873318a632c11498cda0063e8426e9026b19748f488584dd24ad631684f8fe524ca48c4963913b25264bc40c7c02903ca025402683cf01c217440c75873b19219cc0f494bd032609fc68382f9310a515c20a80cd318a3f9491892c725e20134c3957db8eea1db417397dab1936324c63c26f04fd3f067e091cf318e3ed27e0d8cb318e08947e058cb9fca089c91858c9832619ccc4298c52f89631e1158229232d5f16be291ceb18b1decc4e57c5a13e0934932506184b64182a10c7750eda0bacbe24fa584aa09748ce4f779f4a3dda830c22720c146a6aa691a904aa4162926d24d28424062c61d02124a6089c9094fa584aa096c7d258ad84aa096cc56919eb183321c24d8c82a4834a1486e824d2425064ec4286730ef649040c997d8a483616c16b989497d32fa492058bda9ce617ac4ed85b313950a6c5e9428b17f32bc638834d167961a6c348d62b17b539cc335601813a5802c5dcfff1f3b408c26e8f9cb173467c128904eb16f46bc8cf84d1234d62d636097d8b16708a488358b189b64b22339c27f0ce650c2c57c5af0c1148ce1158227246546661149198afa7119c2f097d2a88b014ca2258ada35e137487258ab8f061dd43c0877b28b562a65998c8b069a319a89ad12d227a134489a431386120c4c183544989365122c36c7830eea1e043bd802530da518ac53c5fb043d62962fd8273043d47ae87691ef09b647aac51c7a72d394b9ec5184dd09a64b9ac51d2c909aa4b02c50d231049e487280fd01f1f263e6c2688fa2a03f628426e84d3203d628680284d51ff9627eb4e90f0a41f134c9075881844e6202c4ec3291165626e4268440a3cf479c87684d523dd626625a810522dd61fe113987eb12f175c305589586560d5ac49c113060d48be7f091cb044e48ba35fc6c10d7e1992c38c38330e1624652084a11489405680a9207044e492ac46d8893119623e692834916e96226c4798891f61623e114822b2325623691591c7044e3f72c45c35705ae5e7ac44c2251f79621e2eb864eb10b09cc13f4f779eee093c7b95883866a2d52830c24f20c13f3e7c48fcf1f6962060269406aa9b093caa6587f809a61f62e79406b0f743dc09c91caa80f00b4a0381f8810322840178080b0f34d1c9c2d38f09a24e12c3bc04f009a41a2c3ac04f009a4912c39c5d12e5161263559848b0af173c0fc56978eea1db4b4b54c58b9a50d2920d87317f14776027804d2481341e3ba876d0e92064cc2b4be197c22fbc1c48d0696472c8c8ee54498f325124a625873871234325f0c39507022f82c38c1492b3560b619d8ce8b04f0cecbf851ddb05a609a856d0ad24e209348ee586f8f2a614c1e556c7871234225f5c39507022faa681c1cd12552d5eb638d03069a2d5a4f1d7fb13c5456e8bd84d122b561b607986acb0d71e641e558698936356ac1ec335069a2d4abfdd83d069a5feac33c7990d0155deabb94d0ae4703b4089467dae4619f2c32c1d530c71e6c2c694170ead618644f867c97d30e541c08be8b0bf)) (q (ReplayFast.packedGroup 6 0x39ce06685c90af215cc739993f07c139ce01d8e3b8bae177474b405980b2387a6f2c4d51c9d35ce6b985d71e221774740825b1c3535ce20a85b30b6216bc2d58571083a105c6b98de51bf23c746f0972b00b613447a198fd09ba135c731948f1eae00f40778523004a030c0df817f2c6137962d785ab1bca37c42688df509d2104400a94769bcb17746f28e851c07096c7104de58b563a7427484d109ba5bf472e4d738bae16ac7928e011eba3a7427484d11e951ea62bc85750c3210f22d0c07d0f7a21821fac5a11c063a642bc85731ae6168470183f51e263a642bc8577327a0fd478985db1d3215dca52860d1d6217d4a048f288b430fd47508f1287eb3d8c2d099351ce600e474c85790aee15cc3d483e10b3e109c2198f291c060fd46b9ce3b1086033c42f84aa8f53168474c85790aee20cc3d38427086665022d0d9351ce600e474c85790ae63d8c2d085c907c220d442e84a90cf2183a2d0d9351ce6168426c8f688b4364d47398e9909a63d446f285790aea15dc2b985a1106620d43d3885d095219e43d48f371e5213a46ba85531ae53cde2bc857707ea17ac30547a98aea15c42b98d5f1ac214842c798f4887f025c21f45a1b26a39cc74c84d31ea200e46f285790aea15dc2b9944107c23db42d0859f27da119479b8e3b087a213c3d4885d07ea12ac79480cf0bea13a474e8e02a7db15d42b885770ae6357c6b08d5d0a42163c27593ed31e93a66c9a8e73082a3a64789841d082e380c7b18f290bea3a7427484d31ea13a6620a99351ce6579c701841b1e523d8c2ed85f52786002402384111c763a642748f51099e57d47b4846704b63db2af3c4152bcd64f6211993cb28b176c41f5937869a5832c9ad9373269650e3d08594b283380cc9ecf29009e0fdac9dc0450bc2118c41f59398af215ccca05937b2763a64c9e8e03326e15e42b99709106a2174c9c84aab27b64f401e993b1d3215e42b99709106620d43d3885d0956033404385790aee012c02d83f71e516506b84993fb22e12aac8ec5790ae66472c9dd93b1c7564f620b8f632dfa3ca2c9dd93b2e1a380ac9dc035008615e42b99937019e12ac42e8835288251d47b65939819e38eac9bc41d326b3c4c7528f62b26700a403e541b88c6506ac98c42308c260cab2fc65d0a9a126cb2f592f8f2e162ac21d8431ac212746ad592db006580c9e4592b839601c49f44e23814e388a300c0650c01649e1d4874ea23f1e84334859b034e12425a2d92705a20af488f4abb957601cc5954ad3968a01c456946018c02103a54cc07700ea2a62c94c6df09fd52161b69484b24f43b415f91b2b24b16d42d6860cb2471a941524cd5af56335258ecbb700e22c724e2d7ab15261ae44e257ab8d665eaac90c6a70d461e12c8fc6db0f0a1a9c28050f989ae137487c591dae12645c25453af85d604521b1d3af06c5646e5ba8ae900e231dac8cc4b1322f217c41b59158d3a1a6c3c24175838a0e840568174b2271c0c1be59118dee151438d4cd7838a335aa8ec1d109325472c87c1d107020f22a77cdcb070a347a773c0b729dd3b967738ee5037d64363cd81d5079620a44589902a7fb041409f93fd09cd55de3cc81d5094255dac85c3cb033a20a43eb9472b2131e6c0e9914b027d641e32e849f0d0154660e89518b20b197424f9414b2071b5437858ff87fe4f44b02c1b509215466a8c80d4a99f20a4a6854c782461b543ca83cb10521f5c43788b12dbe570426a86eca8e7072ca634ec3a9ea61aa2c6c7970b193a561ff959c8d071d84341458d83a6129c2c64e79869a5342704d70d01b9083eb8596cb041e159432384730bb657a227bc745030d083e05f970b2d96016cc7f8669279216043ce868f0bea3a741079473239a075c73c84f7030e38243a34e79ae421d24704c6ff274d13de398817b0f0a13dc0df420fae1a533c3bc96051c1247343a387490306083c73c825b1d8539e6126820e9c1339e470482551d2964060eb80dcb1ff02fcb8581d708560372131c1f304c563f627a8063082163ee2ed93c2b1f3043c0c658f78c4a117a4dbc40b136e17f43c258f5adf2181ac78c6b931e163ce2f493c2ab1b4edc380958d0e8d63c60a986bb196563be0f58278b1db55cc19558eb8c7661e2c74c1d10791614ec2983c4b1cf151425a9388b1cb0744c3758e387b60f5c2df85b10c9a11a2a9fc5b70c0d035ea9f80d6b1c316ac2da864cb1bf102c208805f279163761a5986e998707141d080ad19850fa602283e8b1b7188c32658d78c061814a1158d386b24fd2c63c795316f0754abb426784ce1d5a43dc79910f60f1271bc4631c6d62a6347860eb09717d4215860ab077175c2da8608acbf1e5cb2f45f987b217e26acc7970f1a35625fbc54d0a7e2fdac18cd811a520e64603562180565882436c53f10d9531631a94c4b0471e4cc1d58118396612abedc791306104461728110af071c04bc157bf8dba5efabc6c33b2f1912063318480853f1c1c14f57a58e025e92bbcc6e32ef150be300942eaafb0e9cabe47ef83ce1fba33bc7750eda17c433986770e91487633a866904fd33e690e8cf92fb634e267cc331069633e2bedc33919cd483e0c9868b0c1d19de360860c8ce71a1cc114193832610c40c98677315222cc33980830ef6483cbed98a50649483e9078677315222cc339877b3022) (q (ReplayFast.packedGroup 6 0x67c3ac95d09c7f136c26a8e3f1e413c6603b8f18a7cf15d42b98dcf14ea064c1ed83f50d6637442878ba327ce191c3ce98d70e8d4f9e2b985751b9a353472ec763032a1d641a686f117aa61aa729c0bf0921121e2b985751aee15e46d984871b9937a615a8ea51bd2397420d84e91ca53da602293c2895715dc2ba8d4707ea370c2ba85730aee37043b1819f0eb21acc6e2951717363094082834d27c61bc20c9c3f50aea15dc2b9819309563da46e0855f1b8a3db63598dc29ed315e42bb85730aa611146d54f19869e3482765cdaf1d331acc6d84e278aea15dc6c844ab832615d42bb87db095636423edc57709e315cc6c944ab83260fd42aa8577046f365c3598d9483bf17d42054193800215d42b885731d32077c0c982370956115c22e800b01421f6c1f58ddd1c4e124427885911b31389e2b8876d0eea388633498f48fb715d42b985031b3112ae0c985790aee15cc2308e1b0fb6105421384331df637b4067804f0956217c1fb47db8fb6183a243c4a5161e02fc24347db832611840ef8e9900020fd42ba850f0abe37d430685f51df6106c6f69743011e5c2c22f42378326077c74c8001035e029422e845f08c208dc24386690fb61242243d7d50c0e17d424842379c3615d42b98503086637b4a978f688327077c74c8001032608dc0d780a508be121c2818f6303be121c2818e99032608dc052845f116b00043edc4070c19121e0ef8193046e0fd42e885790aea15dc2b98ba3090e01a420e88a12a5e35dc4198b0f1d121e9c03583f71c41121e2ba857303be2e8c0c98237035a0fd40ca819f0eb2121c07b84c709ba04f43ed88b51b9e1ae4690978119ba0cb4bdf8d00890f077c74c8193046e029422f81af035a121a0c9c1df0af215d42b981a5034e16446d98193090f121c2488e890a1d34863b18195033e1d649f344878ef6120c280419383be15d42b985911b32077c2bc85750ae616446d981a709d212441fa85750ae616446e7850f0d661ae46e88cdd0aca064c0ee423783be3a641fa85790aea15c42b9823709da121c22f8db308ae002c050856109ba58c46ec81be890f08dc274848703761e0c248448783be08dcc2484ed1d3214f41fa85750ae206540cf8573037e5b840508487018e5c0c71384dd1746373c35986b91ba233742b29537185a3484765813f065a0cec9fa8d009d9715d42b987d50fc252cc6a64e219c4210cc0678df09c4f13a42ba85710a06163c2af9921098e00340448df5082e10746f84df59af61acc6bc423783be3a641fa823708ae13442ba85710ae6377c2788f191b32105c2818d5e846f3b2c0ef8e9907b600041fa85790aea15c42b984d11bbe389c11b8a751b66389422484f10a02195401e985b1bea3da60678b0e846f0f6c28185612d4208dc22f8e2509e214040da8f6389223d4633497d489e313c424281be8f5b137472e41df9d32147c29281df1ea21eb4281858f0aae0f6c00083f50ae23b2c11b8e251ec663d433487849ec713446ef4f4b846e389432a81130a0203b42fa8f4a9d970fd426e84d11cb91eb67a8845307ea000474c81df1d96149428f84dd09a239741ed8573148238946ef857128b6389c1ed8573148238947b187ad07fe10cc10547ad8ae629043d68d61007a10746fa4f638ae62c04a1f8d61086637d27aec4150a1d3d461fa8f291d9715e42b98eca9e971ab42e341df87ea15e42b981df1d97154c2ac84451d7336f43598dba91b35be42e341df8a4a147c74c83db00020fd42b895fb1bba3c0c26a8e4f03be140c2c7855731ea5a8422d86690f0a389411bc00f0042044a0efc3f51e52077c000851f2bf63a641ed82370a1d2116c488a2c8f5b0f6c71286550a020fbe2fa8606846f0ffc20a800107ea15e42ba85771e063bec21986951bda013c1fb88450f5a12dc0738ecb03de389428081b52fb21242105d85b0a01077e74c800107ea143c79484150a4e149428f83db0eb215dc2b983ff1bce5674a0681b50a021b6c36f8cef0b8e003c0ef81ef150a236449589a113b60fbc1be86b70d62234475c8efb13ee082ca0482372c253a6674c844b08a23ca41fa4f37869a3502794c5790ae636242aa8f259b1e1acc6c64e9987ea3c9474c85750ae63662792c5790aea15cc2238db30abe3c4e6da86b31b6d3ac62238d989d33140cc924e9784d650ba747c4db1cc5217e42f884285cb0b94b304e898af215d42bb85731b820ffc6d94e858f3e570a739c64f0ca619a43ce87010f0a389636d8e248003176c0004e6d88165c7c6fc84e91be938fe7a384e91ead213e42e884e9c7700540894e0b890a606a700c5750ae6156c2b08d768003175c0008e1b00023c442ee825b1d0137ae00580869ae703340678ded011e10cc78345c9807a58c2254c4650ca110fe2bc8575087d00061fa8d730002175c2ee85c9106a21742bc8573095212aa2e4c5c9114238046f5803b288112a62548e03819a39b2000c3f51ae6000402d804b0bba38ec2bc85771c1620cc3d383f71c0639ca705d709288200d47054001800252742ee8e8509ba38fa742c001323a39b633c82869c77000471d970910661e9c2eb8e85293a13747364e858af215dc025805b07ee3c92739c5dd1d09000606685af0af215dc2b984dd09a239ccc9c84ab10b621743d38835288200041fb85dd1d0a38fc7448f871d1d) (ReplayFast.packedGroup 6 0x30bc542867f07ba04f400085730f52156451984b914825b4a542c4270d5928ce2bb8573104219fa3d4cc2f027a00041fa85770ae61ea4517cdcb0d6637223d4c3dd09725b4c54286b315111ab6617813d032600042bb85730d5a28bc1ee8a3315be372c54487a895bf30bc0c9813d0d5a28bc519866907ba00042b98adf0cfe15643ed88450f512b7e0c98c2f027a1ab45178a330ce200042bb857309d2104400493c31b2615643398468946715dc2b993c9091606bc2748dcb2a02364a517c6ad185e04f40c980010ae62b7c51983d918da4f2451781af15121c0429d4c6d985e2dee0008f5095bf329c2bb85731b9620862ac8d928d5b04f428381931a421f9c1fa8001027a30bc66986bb0ae628cc1ec86ad145e003c51689bb13ee4f0c4958a4118da156c4a946ad832630bc6908a3309de0f643f3813d000206542b987751c2a20845168c071a2a5b4c3568b7b05120414beb4821800204f4617819319a614f469087e714660f6427787751c2a208429d8669094a2b7c0d1984b286d20863348775032a15cc5408d2318665b4c4108ba895bf1dd40ca857311fa2ad456f96d3154a20863568105104134860008193027a30bc2b983dd0a0e13a425c848b306619a4b698a2d11fa12945404cd5891660cc3348b0d094a371a669cca70cfe333e27485068cff122c24687750cfd329e29985350eea333a617c13d07ea15e42b98c2f1d7131b62a8806f820a01ba3f3c1612a1901be0cd8195033e1d641c687e702e601bca5b4c2f827a064c2b985792f4a307c2b985791726041479b8dba945315cc2ba8f1919411ea625c96d280df107403780771dfe393c77587a905ee215474087f730ad04f609e83f50aea15dc5148dc317361acc6e29517184a04149f6834d1a8d28a609e819307ea15dc3828a292da208da514c5790aee3b2a382c79f19a904f6281860f07ea00040c985030e0a28a4669813d185e33d42bc8d6f19c61e842cd81a319be14e429a8709096613a46368b97184636fc08285511bd23c2c20b8f20985f4f2424581a7080e166c0b8c7a10c0d04f666983f50002064c2818705145215d429e85530ac237d467a848f194e15d40cd8195033e2e946178b11020a01cc09e87d50fc251840b84cd38002140c6694ca787ea15d43598ba71e32329a67ac5790aea3c4a669c68b2fa928a62b8855f2aa2568c0d393e714522c1e7a893c8945315e42ba8d69160e36d45c88d3f00e60d3469047058a06064c00083f50e0a1e7c5148cd319ab1554c20978299a715e42ba8571147e361c51e848b279213bc20381bb197f508c3c24a298af215d4bea86730cd25b347948d868e0b0004281819307ea15e4382876d0f42181c2fa848b1e491c16382819300020fd42bc8575032a1c5c7438a291b1a2e2c5248a4d182e36a408297ab0aa228bc3bd87752da65ff425c86ad1a3220861448820945f122c9e484e9080e06bc6b9853a94531acc5c68f1919191c5e6ce86b31b3d1c16281819307ea15e42ba8df51ade1c1466987172bb6166a382c3f50a0615e46b785751bea33540c9858f0aae1c5c65f857907ea35bc0c98a29145e0004382871719ea122c38484070b8d35be6b786b31ae133d60c985710e2e122c277878494530f741ec8a2914675ebc24547058af215c425c86db0e0a1ab43c2829b0e2e33d46b78b771ae25ffc6014a2f94661acc5174d738e0a1c242e34717800215c43ba87831c4112ae33493c88327064c2558dbd0e2e140c00083e707ea52cc6b983db0af215d42b88b8517022e2c48e84510d662e343cf87010b361d1c0d48e729ae700042bc8d73223e36326b9d86d27d91c5e25580012bf6064c1fa87171ae615e42b984ab1b1215d46cc8453148236f40c983db00020fd42b884e9097614b425c96d32966135c2488e671bc638cc0d380bf287e54146fe4d7389a2135c7a347179c360fd41ed8193095636f42bc85731b1215d46cc84511e1657447888717099a369478196cd09d2124405f8d7315fd57466ee85790ae636242ba8d99148200042b88e729d3315dc2b98d490ec606543ac963c9b7b142c0c984ab07ea15dc6988d9517060d349f6842d296512ae25584450aee36f42bc81931a7a0fd46d78e99085a2e3ca598e3e9d3315e42bb8dbd095611140c98daf0ae636ac00083f50ae24f9c74c4e3f869a4fb26dec4ab088a064c00083f50af215c46de95d10a064f9c6b78dbf1c7e135c26684db0aa21c5c6f48c231e222c2cc7098969c7f36f42bc84ab088a574453085030896064c00083f50ae2378c71f8f4711b21e8430755d19b7a12ac22285790ae636ea71fc4d109aa3c2c7528e6691b30f6c29584b911b136f6255844503260fd42bc85731c7e36f42168b9329663cde79b93eca967137426d8f0a9b7b12ac2b98579088a38fc0c983f50d6636f4380860f0f3a5fa271fc4ab088a112c0c983db0a0631b62b8800127ce0fd42bc86b318da35146b8834d1a424fb420d8e3ea7cf568c3cf870103525fa4c7a4c6d8af215c45cc89212b461e7c3808e2503521e14ba398f48957064c00085790aea12ac9f3850318da447c5c84c6d87ea15d46368df51af2349ca8b834d180a04149f64c6d800215e42ba8c6d1b6a447e307860d0bea447a636c5751e3252cc6368d20a9673c641fa8575083638fc9f68c6d869a31b29f6c763032a))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc1f6845507fe2e746e483f707da11541ff8e9888ab0fdc1fa813d032611543d683ed0aee15cc245848d0ef606d49e88a33145d11561f684bf0862115225fc3f5000204f40c983f70eca0fb4211848b091a1dec0da80c3018e4f441fb83d707da064c00085770ae629acb6984bf004a0f8c6c9445587ea000409e819307ee1d9422a8ca729aa38b41fb83ed027a15dc2b98df9084664c406784f516191d96222883f008a3a3c7ab851f08ab398c26a8f4287ef0fb409e87db15be1d941f684230af215cc000813d032615dc6d58a5b14ba1f6c22a84150aea35cc58484b90b8e184c78e8df91e5e013c1fb884310a210f2584c53b035a108c27d48b582b6009222ac0010eca1f6c2bc857314ba296c2bb8dab07da064c09e83f5116a12e456f85c708aa112caff4adf8aee15cc2bc8dab292e616c5c98c91161201c46fc48b587da1d9421187db0af215cc2bb8dab027a13ecc2d8b091bf2033c7164455897612e428f85c708aa00940228e8f1ead1d960c9813d07ea1d943d6cf0709a2135c7a1851f1ead1d962bc857307ea3ae42bb85730af236ac0c987ad14b629741f6813d0fb610d42fa80010972171c3b28d888f5b15e42b983f5000204f40c987db07da10d42fa8a5b14ba35cc3d685328fb75cac1fa83ed0af215cc09e84310aee36ac9888cfd17261f6ca598dbb06764fb23edc5730af20fd43d6ceb9032615e42b985591b111d9622585590c8611a21f6c13d000215e42b987651ad61eb457e83ed1e3a106c6fc47ad8bea15cc2bc87651ad604f400083f5081e00243d693c31e86134478347ad881e002409e800109664f0c736841d1e0d1d960c9813d00020fd43b281950eb215cc3d683dd0fb612e445a8a2d2da62c4c27984071ae6171c2288751279232e40d781bb017e14e45788adf1afa358470095011a5260c4c2e98e90c6a209431988072add2b7e2b88573117e2b7a589d6d30916124422881b53252171a45ac7ad03261f6c25c83dd027a000445a8afd07ce4f0c222800f2da6122a57ecf07082e3c7245ac8b50fb7064c09e85770ae635d43ed844516262bf42fa8e9d160d2bf62bb85731aea064c3ed844515fa2c4e2bb857319a92bf600085f52c2e10423d6c1930f5a2bf422287da960f3c1c20e8df895fb064c0008afd0a7606bc5834afd832615dc2b987ad14d629b400087751ae617d42454adf9afe1acc6c047ad827a22d427a4487835e121429d41938ae6121c2ba813d032615dc6e085791b6613d474488b489eb13ec27c81b50ef6124225ec33b27c9121e2ba8577090e12f427a8dc4897b121c0c9813d00020fd425e83d919ea0ffc2038adf0c0e16743d08669034a07642ca93c909fa15b4223844908c21dcc71287ad001e3d2a2c9d55f078d121e09e819300020fd4a8b879f0b2a4f6c2af81a51c4e4fac25e84fd0dbe121c1ff860c890f15e42ba8d3f183a2e4467d8db5020a0ccc9f64193827a15d42bb8193090e164c6e2879f0b2a1ab62af8d908b2715dc2ba848709eb3db41fa4487827a064c24383f5097a0ffc67a85750af2121c1fa813d032612f41ff879f0b2a157c6c344bd8af215d425e81a5034e076427f877b092234fc6da8b91183a041471f44bda7b61dac3b6879f09fe581467a448783262b7c09e83f50aea121c27a84bd29b2164c2b685948b2715d424383f5027a064c56f84f50b2612f49ed81a900021ab42bc85751b0d1ab61ee85750ae219a4c908491098213cc2038a3d197d164e6af8afd094a366a27ac5712b86076c3b687710f3e165c0798cf50ada130c263848f092216f427a93a7037d121e0c98adf027a00042b884872b8657740ed877101e654fc2634487832604f41fa8575090e165425ec7a10f3e1ab46fa4487832604f42c993db0352157c56f800107ea15d42b88df519ea121c2528b130cd212f2589c3dd324212449e484c1098e101c22380210b8d164e0c9855f15be00041fa85710eda1dc42c987a119ea03cc24884c3080e181a56fc13d07ea15d40d393db0f421e7c6fa8cf5017e1ab624384a5097b374c3598dd4890f2c443598b12832704f400083f50af215d42bb85731b8236cc0c98d77090e102420386ad16f602fc0618485161e12946cc8dcd185e12f400684c70aea15cc56f44bd8ae615d453a85771b820f7401284bd0b8e19042364c2f8ae615d46bb93c30aea15cc0208df900e62e8a5bdc5750ae636642bc85750ae636cc35693c90aee37042438407032629d41ee813d00020fd422385c70c162b7e6e785750ae615c43598dd11bc21e74c9046ad8aea15cc0c9857916f636ca243c5730aea064c2bc8db307ba00047b185730aea29d42bc8db30aee370409e8001036a64a427f877b0db6122c75885c6832715cc2ba813d00020fd46cc85730aea15e46d98e892b3a32ec2bb8dc12622340453a83dd2dfe064c0da8655025e12441f19815086a00f465082072211064ec9493d10ef61b6c24584470b8d04f62bc85750aee15cc0c9813d0d5a37046d98751090e13a424598330cd20a02243c193027a15e42ba85730d5a36cc3a88487279202fc13e47ad95be1eb47814adf89a23792243c5750ae604f435681930aee37042bc8db3150a3a243348001090d2a16245848d0ef61ea60da85008d5b064c61786ad0f52109c245848d0eea06bc29d47a9985e064c542848b0326) (ReplayFast.packedGroup 6 0x142a431c5750aee1d966a3834d173517f61f6866d096e01bc00085750ae215dc3b28d471422283c2aa8705032611442cd869b0b8e069c2fe84908ecb1d8c21f875900021abc37688b7105e06541e5466d8aee19b403784b70aea37147438c2b087e00043578763032a067c3ac8ba1020a58341a68d4a8cdb12dc03787651d0e19b42fc482191625f3a3d6c335115519b625b87652da210fc03785770cd91d9621f84b700de15d42bb87ad2a3e1d942fc47ad80de389a3b2cd47300e2e6a336cd311b2e601c5c145f98aea15dc61296d1181d12de0378001096e17e433646718d3a1a7c804466d8aee15cc2ba8dc11b261114653869f0d86179423545f98002176400084b700de15dc2b98dcb0aea3704357875f033606543ac86c30d3e364c222855b0fce309c68f838d115a2e7225bc5750ae615dc0378dc1000220842ba85730aee370438084b7088a364a25bd78b0d3e329a244c1610e1a0de2241c483119220bc1e4443f80de10fc6e444838e3e1c7429e86351b261114237443f80de15d42bb87651b85064e38085550f0a06a42cd413d873222b2037c0010aea15c403781a7037602fc09e819307ea4f6c281859b1af22c446ce84a50abe374c33487ac87eb15d42b98dce832715cc2ba806f027a064c1fa8d7707fe02fc58780010d5e1d8c2ba8195033e1d642b98ba30906340419d843e89071abc6f3984927ea0cb421fd77b00e232821fac13d032615d42b98a291745064e03781a700024f6c281859b03260fd42f2859708c2157cafc8a8487eb064c03781a727b6140c09e80bf07ea10fc2418417011e37c2241c08f1bd910fe20e841b1df50fd600086af0ec615d40ca819f0eb22de457784b72ef601c463d419380de069c9ed859b037600042b8848909de64543c287292c5504f603781bb034e00042b88193322a04f42cd85552c5504f60c9806f07ea10fc241848b08a20f6c36f81bb0ae20004c8a813c89071dcc2798486887f06ec0da85710f0a10fc1ec8407000215cc52085d91ae510fe280852b09150fd60c9806f035e54040dd886283271dec03781b509121404000869f035e064ca80962a83271dec03781b509121404000869f07ba13fc33481930a064e520c9c66d0ce204f600085731482120a037c0010d5e1d8c3af81950eb215cc21f813d00de0fd41ff848d281a12441ed844508a229045c38da303261a7c241c5d90b8d064e6f398c119ee14f419d97f10dda04144578c1311524edc6d2943b0e35039e2d985c50d8501be07380010bf201bc281813d1d0e5b4435787630ebe066c0ca819f0eb2064c9e4848d0cd213a465387e70a7a28ac2418a2f1e322ee2241cb8d16be2c7c5c4838d28ba5e1c374419381ce17e4037813d2da2140c7438763032612442418a6b171a2c7c5b288ab307a0efc4314a6b80021d8c3af819b032a067c3ac8a2f18322f8c5f8834d070a5d42517c6af020a58341a68d3b115a0e3468448ad8aa222b2515cd6718022dd46898551071a22b656a86848bf304f407385030bf101be09e80e70a0601bc2fcc5550b36068c08d84e9115901be073813d1d0e01bc28185f9090622b60c98490890713bc241940a8bf3039c09e8e8700025b4428185970326124427480010d8e17e4431c0010ae21eb6c8a962a8bf300046ef8ddd09a63764a3c82fb1bb501be00096d10a06165c246870509d2329c3f3853d00dd165e2f283e680df000436382ad1716359460b8da900de346209ec13d2792123433483ff272a000209ec13d01ce00042ba857307b60fd428183ff14ea0fdc24844b7869a349a22ad5172c5510fe338840709210fd60c98491080e4734000413d81ce000435787630aea1d642b9869f027a586a0c9c0010cd24e5209ec50307fe2e8c6e7959d281a379c65d8dcd1a020cec37688ad100e205ca088ca081cf00042ba8577027a0fd40c986930d421a7c27a84831e5e3d0c76b80e7096e218c428843f1c59064e3bd97c30cda0004bc883ff0812064c2f293c3001e17e20c9c00103260fde2ec96d287eb000424883ff080e47320c9c5750ae6003c5158a75160e570c044413d83264f24222849107fe0fb41f384910812101c1ff93c908a211141ed80010ae215cc1fa813d0b8e28bc34d81b709f904f62b9800f027a290451295dd01122c1a1fac3db0d3e147c2e3859514810fb62ec8000832719a4338941f000104f65208a45144a570c25288f080030fd4000813d03260fb41fb859727b6069c3d68455279212341ff8f50945f35cc3c293c90db611442e347ad87da04f42cb81930b2a15542a98ade8b2f0fdc1f68193027a0fd43b5876914d628bc2cb81a3034a14e427f84230f5928be0c983ed0aa628bc3cf8adf87ea15e47924a6b827a0fb4517879f07ea15e45358d6f15fa5cac5834a6b827a064c1f683f70ed628bc00083e72786154c0048597034a516427f4a2f827a0fdc5178a338eda1dacc7f4a2f800204f40c983f70ed65f0c3ed817107d91f6e2db85bb080e2c4a1fbc3ed032615e42bb83f71b5e1d96b688d94897f066c0ca85771a62303c5c183992a76566434243f787da064c09e800107ea15e42bb83f70d6612fc2ca93db0aaa069c6d88455279112fe1fa86b307da064c2bc85770f3e36c4b688d9688ab1d943d643f787da064c09e83f50aee1db42ca85530aaa08da1f6c3f70aee)) (q (ReplayFast.packedGroup 6 0xbf4b298e6909a63d223afc04731e51a7e0f194448d2b15fc2c0842303bd19b60098dea8bfb129c64844f189ba134434a8e6881c738d4071825b049a095c2788f6685f70bec04844f19d823bdc313868f2d5d038e0718ec1049a38d2206d89b2e11038e7b5966f1e6617f43368e3504b6025c7b3869f0c4e0b4401b80e309e2174c0f0840d0fe207e43af8eab1c62004c70f475f844e37fc21898a8881b59bc79983d3101a1e943af88b91d56014c026840c8ebf0d6c1b282951db51d6621694a48d3f13747864695acaa3d22336ce690d2a189c2eb868f0c9e59bc336846a8d2b3d9c12d8e348cdb3a947ac45fd8eee1dbc77b874b04b23d9c2b8c627097f175c347864c81c7038c07084be89e31a5c34a84bf9db6598c7a4443fa6be13449ac43ed87da44a4268912287db137426992aa82b7056c07d419f83b216720cdd5290e3906562c6941730d5064e2a288c0827b151c4e0406fafea04fa000c579087e17f41f6806f00021abc3b18579032a067c3ac8577097e154c09e85031a7a36bc5c7834d2fca58343768c1b01fa22dc0ec8b0b02ae06244178dad06fe60da09ec06f00021abc3b18579032a067c3ac84f1027a2d9c6a1819317e65f94082832d068e0cec6648ce927ea5e8417182e91a160e24725419387da12fc2a9866d000104f61f684bf0aa6000409e95170ce21b0c2f285df08e504f6278806f00021abc3b1875f0af2066c0ca819f0eb2064c2b88c23027a2e5a2b8c3ed097e154c03780010d5e15e40ca857116420d34c37457180de000436386af0ec61d7c2bc819b032a067c3ac813d17320e6445587ad0aa20cb45aa8ef5090f0b8c9fa413d827a1a7a0c9c3ed09e212fc00087012b46068cb9295a70ae20fb43cf85fd09e212fcad181a3090e13ac0c9870507b6554403780010af21f6c3d48c0312922abc35f84a518411f6e03780010af22ddc4908aa10d7e12945ca47a989e20004360810507da12fcad181a3090e06a4382844b0f3e01bc2bc857111b238fc53044f18a1617f225fc4bf07da0004278866d83b2545c0ab86c72b560bec0c344f180de000435787630af206540cf8759181a2e04697866d1b1912fe00083ed0aee1d640ca819b0af21d7c357806f0bfa155c2aa84bf09e2300c5908c231e322eea278c3ed0aaa13c234fcdbf1a8a19b61a697e4897f140c25f45fd8bfa15e421fc06f0aea34fc5c8843f1b6917f600085d90bf913c61f6806f00021abc3af8579033606543ac855309e117f61f687650d5a01bc000875f0af2066c0ca87590aee19b434f8d3d0bfa306a3b2c5571b7117f66d886af0bf91a7e000869b0d3e1a741f686ad00de1abc3af8579033606543ac84fd035a14dc2ab855309e23032336c3ed0cda1ab63cf85550b2919b636180008bfb04f45c744f19a5e363c09e8b80897f34f46d88b8f027a306a243c5550235114e22193f482bf057c45a4445a7860024a2c43f5808a044a1f6c57300de15e41f68c1f00021abc3b18195033e1d646dd8b93020a0fd21f6c5790ae601bc2ba8db307da156c6c443ed800201bc2bc85750ae636cc1f68763032a067c3ac867117261abc3618dbb0d920ea40c680fd07eb64dc6a0417185ce0de2037c3ed088a01bc3b584872f8628cc25f83f502e21db42b987db09e2114c42285c708a24f2405f8b011ac1114e037817108a60002278c06f07ea05c40008cd90e6a1b0a243c4bf07ea01bc3b480010d5e1d7c0cd81950eb215dc2b9848719b2555c39a8c271b96352409e8b9c890f15dc25f84f088a71e743614445897e0fd4037876d0ed2114c222848b090e13a42844453800201bc25f81710ae6368c1f686c30f3a34d46d08e5d170d10fe1a6845287eb01bc21f85730aea0fd42fe8d4d069632822fec4bf07ea15d42b984531a9910fe3cf8171087e00021fac3f5097f05c403780010f3e10fe1f686c282e305c421f84be8bf31c7caae9834897f15dc2ba8dc31a8e218c229c0010d5e1d8c0ca87592c6d10fe037843f0f42000434f85af0b6e1db43b584b707fe181a21fc17100021a7c2e285c30b5e01bc3b8876d0ed615d42bb85731b8212dc1ff8d7708a610fc27e81ad034a06d40958ba32792112425f85711e8637e4af495050bf912fe2ba857300d201ccc2d8b0e887f15cc0b8857500de1dac3b680010d3e15dc6e0843f096d114e2b981710aea36620b8c45300de1da43b680010d3e121c22281710a6e06b40d784910ed615dc2b98d93087e13f2229c06f0ed21db4000869f090e11140b890090a6e06bc24887a10f3e114c1ff84838b6e16bc303417180de000439a87690eda1a7c24384450ebe06543ac85770ae605c425f856f1b961abc3638d49053e53bc24144878916121c9e444bfada201bc000873502e2155c229c577097e365a0b8c06f00021a7c2e285c30b5e16dc3b687690ed612dc1ff84872792114c22285f909fa19540b880010b2e1cd42b7869f0d8e043c7a185fd9e0e134c73145f98b1e10fa25bc7a9092110fe1ff850e87ef35cc2e384510a7101be03784b70cda545c2fc806f087e12dc00086af0bfa1dd4356859b03461d9466f85370d3e51dc01083f68ecb1d8c2ba8195033e1d642bb88632fca2e6a356c4b70cda01bc2ba85770aaa1ab22fec66d096e10fc03785750aee17f445685550ec922b603784b70b2a166c0d38491084e) (q (ReplayFast.packedGroup 6 0x638a5add66b16b603d408d486b8daa0d34ae0886b0dd932366468c869a270e146724cfdade2061a67dc7850a560eba67bc7390e5a1e1267ad917095932365dc97971919338614b8358968b153c0e48ce095bf029422f4623968a2b7a310c6210c461e1266cc121067656da5e7c3471879101620286e3272d2d368c190f7057a4492084cbcf164a04245a64cd585ea0d62669c51f0ad513de3a884f6997f16b4b044cbb8c6211b2649cc93093a32a265cd1e9241a134c87b4ca7a30213749c74ca1a1ae134486f4c7b806a0f82636c697052930be3cf855f0b29309623295ec984302fc2554bc9a80a18225c8c6e32f3d2b7e56f91ee9453147cc24486387fe394a3bcd2f11722428227bca29297d1026053863104890ebec9084c68343147c2634167855a63c2068c0b50af220a441687d70f96068409d816701a1035e0e88395015a035a1aec6690812124215cc241018664b20ddc3332b1d046671581191eb60ebc15c411983760464422835d04023a320ddc1bb1d1a0ebe08c9457108906ee0dd8ef104b2092c3bc8f5a86bb559c75f824d1c5506ee0dd8e8d1c560d747ad9567049a3afa1aece2b03760ae612d8e8c837706dc0dd81a903620efc17584f6823330846128e610572046417c84dd1ec104661d78ed5184a398471581191eb6559c75f83bd035206c41e08ef1030a05a41ae8863179113de4598ee48573309461083df05723b54b1295f324763d8215cc1191eb6309427b8ef12ace3afc1ae82b889ef0ef40d481b1075613dc1d642b9984a398471583bd035206c477881850571309671581191eb63084ab38ebf2af209447784c219c5604647ad95671d7e09347464779aace3afa1d7d5f31e820ebc2688f60875f57cc7a083bd2cfe134c730411982323afc12a8e2a82330464778825d1c5504661e083bd2c0604647b083af1cc21de4b17874309b23d523bcc1191ec20f041de96031c560ebc0d481b1030e1d0c12d83ad05f23a321d7c1191ec21de40d883af0a723d54af284cb1e81046608c8e8d04b638aa08cce2b09ba398426b8f5509a23d04077811904ba3bc2106c80d03c61a5c070888d0f4a0834b604c1b8b7a131a42cc82d10b2127c32e80b52aa620ac44f99070c6a11ba601c57f2afd2eee35282aa976709c410f4baf8bbe5a02341c6830de12e761dc81210fd52e6e5c3966517012e660d68378972b1e3c0a585492b350a6e36e832906560a6c1ac4b93b1c250c25c8c25524cd2e3e357874a96f71594c93409f8482027cc0b4b79869653425bbc7750f021db4b7c941e96ab197c3cb858d094e512a589c52109812c4689d84d3258d2c26973913491a3081c4684afdb092379a535c5b7315d28ae16d8358923f282450380248fb7247c48e80248ee31dc4bf78b8a8ee30d041a68b468ecb0504392c1cd22951c5e21980b88ca70734a63437b8b8216cc3294301a0ba092c842429f88d663dc23940b983b215ec6dc93db0eca1dac3b88a2b01721c5c0bc8afd02625c343b28db90e2e0764a8b95dd0a7a15849ed878714561dac05c81830af61dc40bc8afd023a06d43ed829f06ae04ac02a97c30ed20dec361830112fa09fa247c25d20950dee0ec951727b657746dc856114561dac05c97c30eca29ac38b81830af61dc40bc805515fa04ac0da87db0a7a1e1c08e829f291e1c94bc8876d0ed216cc584802506f6123cb95472586ae1c9436188b328091c963288d3b31d634da14fc069053e2c243928b0d9a760e2c6844b0980d21c94583c3970702346a38bc7651b7215840ec93db0ed628ac05c87710f0e14f4aee95170af61c5c09881ad023a01a40c2837f0e4b2c1c69c8ce71a7634dc5b2833b0c761acc3924b07960e369c6ce8b8b1b52073431d9560960f60f41e28827115255245c48b8d0d6656ea38bd7c309fa13fc02d871701ee604cac94afd89fa2bf42e2948e95fb5f0c27e81bf01de573256fc1f1168a4a8415d915e95ab04c44594a6baa2220fc21285af2f2102e66dc85612bba545c3288a6b085602e246ac34b2ebd10fe5d783491aad02e65358a2b03b24f6c3b8876d0f0e36e42b095dd0eca545c2bd80b8846f16d42d6860881732a940418aaf2b2610c4b868e53082a2b7c00d80b9098609fc58380a930da08e456a835911aa5c8417a82371b1e345c1c58afc846f10fc11b8477266e4df42689374846f4d9c11b936e887f10fc99048d583062352583ce2308ae09e42d694a091ab0dfcc368ad5046a2bf491d937d2476235421f847726dd2bf66c68d8f1a5e1accc294adf954a020c557959308625c34729841508b20094c368ad506ae04a438b4ad5a136472c97492dd25864b3c96b80970c3211dc2064aaf8b7216c43044aa58b7616cc304471781b206fa325c5c10b66192a11bc237096a1c5a550c27904fd29aeaee860e945f07b4c774a2babba02143074a29a7d64eca507c3c10f4219ac3c249c185320c8a46cc5db0bea108c30648b58f2a048c9f19902915b564c0c248abaf9649ec8f6824d217917a602385e907d5211670c88451cfe096c75b95671e1d218e15983bd077e2eca15cc2b902d22f2a422c1bb03520f04704827c8fb703aca7b47ad839a074455244f1905222c41a687933205038e0718e930bba1eb478684f103f91eb607194571d251ea6b2480dc8ec7079404a87a489e3038c74984f11ed6) (ReplayFast.packedGroup 6 0x4145048e4b0a0628c47278e5d22aa11dc8a94e5d89a2105c8bb4e4f87ae0f648b484d122a138fe6d68a4d2b3e256c6d78a63096a38fc7258105125d392e1ec83db07ba45ac8b7847722c538fe6d68a4d2b3e37626d6cdad149938d626890d49b5b38d42af8dac9c6b0f5c1ed846b149938ce0ba89e311a525ae24d896a8f6723fc6f285751bd6205c3d98e332dea053c144957d13f1124e1ec83db092538ce4aa8deb11fe052c6f287b29c63070c0e588dc9bfb0f641ee86d51bf938b6931824d213538ae09196de9c4f170c2d885bf0b720f641ee86d50dae24946f3891286870d0c1a781529c435b0c45b4d7d87b20f7436a86d71af915de2bb857514d13866aef98e29bcb02d40598de492530f6c1ee89289c130d3c4ba49d587b20f744ea8de714a9239e1ec83dd11cd38061ec83dd0246048448f4dff8f260f641ee86ed2d8a37f636b891e9bf30f641ee89871bce266a49cc3d907ba1b5436b89389beb39e40ba4df187b20f74b0797f114d2379c4ec4ded939a0a7a249c0bf092537ae1da83bb01aa268a6f4c65d0cbe379652e8d291345286605a80b31431378e0118019003e004448385610fb53786bb484fa9bbf1bdc3c7871e9bbb562cae54ddb815a566a6ecc0230022044a045c27b0115374e0d987849b87096c8ec4d2187ae0f746e18d21099e136499f4dcfa3d2483426892149b931d1425f4ca1994242e26e2c2572135370e1eb83dd22b245e4265917e9b7b1a3c8d44db18baa5dda426c41708ee31ec4268e10813305541ba4051813201426d5c7e70ad934fe94882bd25d52e6614b832506461dcc5cc4a23b0b2287e2d885b90c19287632f865d1433264c6948a36942b197c32e8a631a5226aa506c3d707b60f7499684d126cd01feb93807e842717bc1094a0987ae0f744c6d23b2692460c269938692831dcc3a4491f93ca379c539491b87720eec4c34175931a286448d81751446008c00c801f07ae00441ed89cd141a247c5048a111282072450e846c942327a400f83d70aca0a7a504c175144600640088023003e246c4e6891f13d20f5c29e829e93d315645a249cd87b20f6cc19498d923605d46de8a229237035414281751446008c00c801f07ae00441ed891f0b17191c236417582ea18d46d84175941236ac0ba8a190f1a15cc69f80d5131a0eec00f85bf07ae0f6c235853d048a52f448d88bd0b16223a48dc3d707ba1c8438d86af20fd05d60ba89410e222824477c5611a29232e1eb83db08d105d669f80d5131a0eec5048a1f02ea1e246d58dc5143223bc48d88cb103e55b248dc5750af22854b688a0c91df370c69f83dd07b627a43f38a150296287c3c4817501aa26341dd8dab0aea233c47787eb12365f74508491b87b20f746f389cd0242246a69fc3db07ba1be469f4dc59b56287c3c4817501aa26341dd83db07ba15cc0e4854f29a621fc443889315e634fa6d5c0d5131a0f641ed86570cc6122c50648ef81aa26341ec83db016602dc6d588ee9b5f0f641ed8d169b5760cc50640d59b5603546d74dc38386246a06ac27b01a9287631a8647143a19746dfc49b114536ae06a8dab1b7b55445044dbb8aaa2d126d5ca191b5625046948a0d01aa09ecb2f8a1c9b6b0e6ca264dab81aa09ec6d58dae9b631f7c5044daf941236b62df85b10c9a1f7a6d5c0d504f636ac6ce8a089b5716c42df83d707b6193c2b2846a9b3b0f5c1ed856508e1366e3c880b53209362618d82209b0f01c40e5878927d124a649487e7122d35fe1ec83dd0242048c6bec9dd1bce29b26bccde713a135d631a86809adf18ecaf048e791ce379c47c4d6bae7e236a6b4c8192b7d357ea2585849a8f351c54387971519351e3c88793150534f65488a0514ce29fc549893113ca19743c883b7029e15e405a86fb03965d0268dc98107ae0f74a46893100e2514a49cc9391bce2532661c79132552d161ed83dd224125ae32e94f8928715442a589548e47346c4a140d581aa28222c5ca1f02eb0f641ee86d70daa27346f38a1081ab351c3918a1907b60f5c06a88ef1a52283424e846903a60f5c1ee86350c8e288c3c6858b110222a40ba89411a3228542a086f70e364ce4268937682eb153c0ba458baae2571c69e40d59a5228344778d470e46286424e81d3016a14f43ef864714461e342c588850f920354477417583a61e342c588810fc20f6c1ee83a102ea330c5a28147142a1bd429d40d592d603523efc3d707b611b2391c8ef07ae0f6c6a5846d0abe288c2a98a150dee567c4a0814b0a7a008c1eb80110c6a0e8405681750fbe1f9443a88c70a361c8c08984d509a240d26a5c3d707b611aa2abc5571a31351e6948a0d143a1974477849f016a351c511878b12d6357ca0a4d47a91a23bc4b58a1d1a52283424f80b51a8e352c50c4d5f8396246a6a5c0230032007c008891f0abe0f5c1ee8ffb2026132c80b4d479a8e28540e980d50f92221429f94429a8f0f6c1ee87010a6615645044d418ab63462694c6751a5134fe4f486f70fce285269eca151a322502694c3d907b603242494d27835a06940c4496b91de246c038896a9a474e0c9a284d1271934861eb83dd27064d14269917e9a37241c20a801907ae004446e808900e6346c68f900109a63e7a68fc4cf09963e4a68dc3d707ba3e6c80e84d91ff934660ab8cde9a2f19a42454d15ab3e)))) (q (q (ReplayFast.packedGroup 6 0x36bc541465f8ae6232c35983d907ba379c18587890df2197c534814f0716339438f81d5117a035440e955b1bf1197e2bb857311960e2c43686d50d661e2437c8ce50e3e074c0ea88bd11f6035457989cd133e198c52c4573871a04f446583d907ba257c2b98de714e629444778a8b10da350453f4573827a294446583b7027a0e344af887713ca15cc545855714fe197c1ad85612b3e386469e89048cbf15d46fe83d907b60f746948daf135e2a4432f8791112621c44738a8514e515ce405813d071a257c43b88cb1bfa0edc1ec83db0ae61e4c4688a7f0a7e233c43f888f0cae25642458a6692b3198c4d7838101a9234609e838d11a2257a405c13d071a257c40588d19a32156c528480b827a27941c6895f119625645458a7f1016256c4d7893111a226024adcdfd1a520354533833512b620941e381cd1261256e2ba8877076e223c32e8a512b3e2a424acc13d14fe15d44f2838d12be21dc4658dfd076e1e4c29f88cf10fe222c4478959105e035419a883092b3197c4d748cf8b12073c498487787b60f7437a86fb1c2a29fa1c6c175119604f41c68877151607243c9895929a6222c417838310620d2c4c0465f8cc6197c464ca671b5e2a4243bc8cb027a23241c688cf101621da467c3db07ba1bd437d8a7f0aa614ca43bc8cb076e04f4464838d12b237f41ec83db07ba233c5338d291b5e5b444d78a91150a15dc53f865f10ee29ca467c8cb027a23241c689591bfa05244ad8a911a96154c53f88cf135e035413d83831bb62412467c57902920edc1ec83dd0cc602dc4678893104623045398de713ca24c40e18b9c92b715e446583b7027a23241c689591bfa0f641ee865d119e224c3ee882312b6241470c855314fe23045398de713ca24c419d8e0129f9256e2bc88cb027a0e346fe83b70cba05240e280b5285a3804498495987b60f7429e85470a9a29fc5458cdf0a66068c3b4859a871b0e3446581650b8616c409e86c306b6008c1eb801107ba1acc089892f87624c4a481ca8514cd232609e88c90df22942464c13d1192154452848c9827a232c5288789071a1acc38f88bd11922074417953b01aa55b44c9413d827a36ec4f48b450a7a240c0ba83832926290a481c13d07ba4edc4f4894690ef21dc46048f58f2212f22c6c1cd30d504f62c6813d2a2e162c47a817491c71e5447148f591961e540118019003e00444a387db0a8e0e0c471c34d2ec5202e3ca81748fbf42d471a90cc8ecf1e441ec83dd143a224c36a86d71af228ea2c6c13d147e162e1eb83db0abe11aa09ec13d0b1a0f5c1ed858b147d16362c6876702ea14fc46583d907ba21b451d8de711ea27423b3ca430b1b1f7c09ec8cb07b20f6c1ee8d47120604f45418a7b10da14fc5378de713c216343b380d5134e198c5428a5e8ecf0cd41c097328b1b0f641ee886d14de379c4f086d7076e0f6cb978959150a284209ec9031a8e04f453b858d14b234a44e6895a8b1b1634403849b0cba542406a899f016e546a2c6c49b0cba21fc44d8b5112a235d46ce413d9a8e0edc46583d907ba15d437d858d1afa37a444987671046202c471892f13ba379c53684b5027924be2ba8d471bd2232c6be888f0fa624bc496833b024253f209ec13d125f28444aa48e7896a5e72471cd29139a268c47f8233288d16366a388cb0b1a238c4e688e70cba197c4cb886d0a7e03544ea88f5866a536a473cd470b1a238c473849b0a7e357a473c9cd076e232c43689d50dae5cbc508894a91c71bec2ba83b711960f641ed83dd10da23e447386d711c6223c43f8d6b09362a1447a48e38cba197c47a8d2911c516360a786fb076e074c25395a11196163443f85750a7e24bc4d586d7111e197432f8a551a52266a4d5ca012cb124be2c6888b10fe074c1ec83dd125e280444786cf0a0204743f580b3016a26aa500c65d0cbe26ae4ea8d291bf124be2c6887f03a61b5c447865d0cbe24bc06a8335032924be1ec83db07ba2a144cb49039a8e0edc46583d907ba24bc5218a47143a28fc479886d0ae614fc37d9443120628ea4adc99f16aa23ea497c9cd146e15e46a383b711960f641ee8a43148e287451f886d0a7e126c37d8a3b2f0a240e6f3887f2d262742465ca4d125e0f5c1ed8dad151a351c5008885113e240c46589ab1cc235b2465c92f140236b46a38a8d142a240c442889f0d0236b45468a01111620bc06a863b1526232cb87895a9197159446549039b5a2a344978a87094e240a500c92f150e280453e853f1b5a351c546858d0b0a240e481849b139a298a465c92f150e28046d68a8d003e0f5c465858d1bda240a465c8cb110a227c31a8dad151a28544978d47150e2f4448189cd1e46298a5e8c4a70d0128065008d4112b528064978a8713d22a4c1ee83db0fce28046d68d4707ae2f426d6c92f150e0f5c1ed83dd1b5a1f9c4f48a0115261e3472e855b12b62f460e4838d17a2398631a846c9cbb24bc5438dad13d22a4c3c683dd07b61f9c50083d71a32256c0e4838d2d522f426d6c7df1b59393e23b8e4e9c7f52ec0ba47df8c8e1f7a6d6ca7d152624bc543853f07ae0f6c236863502ea1e341cb94bb29be51a2538c3d707ba4cd426e9378946345dc2689154925f170c2d88a4d1a96157c2a986c314fa24bc71f8a70925f36b4526959f12b636bc531802307ae00441ed892f0226) (q (ReplayFast.packedGroup 6 0x1514c738635271229b423c8a8510d921de3b388710cfe34642b985c30b621b0c46583d907b60f742a59361271211dc4368daf30662a14b6b84a731c623ca436c86d096a2962438c3d707b611ac528467f8ece04f446586b30cfe28123b3c1650a26232c29e85850ece158443886b309a2137454589311bfa0f641ee81cf1c02162444187d710de04fc273833b123d21c60b285850ece15842b985c30b621b0c46583d907b60f74438938726b611dc28484e3150a21b2438c1650b0a1d9c2b085130ae6170c2d886c31196134c43888fb096a23aa438c5610a7a0f5c1ec83db08ee3c9c8b4818308da4c1431a847914fe0e5c0ba447988f2000428a88711bfa2a2c3c9949b119d21c600087893222231c45e8887111e38fc6be47678ae600042e185b10d86232c1ec83db07ba29442b38a3f0f121acc37b8767096a28ec6f38a8513a228dc6f183b90dae0cec23c97148ecf000446583d907b60f749ad8f4f08ee28dc6d78a85148e28ec6f1876710e257022c2c13d07b60f7443b4513827a0f6c1ee85850a2621dc28985850ae6232c1eb83d907ba23e43598a5114fe15845458903263e11dc53389cd1b5e24142538a9092071acc29e84d5096a197c53948f98a2616142e185b10d860f5c1ec83db07ba51c49a188fb096a23e451b8a85147523e62e185b10d860f5c1ee93430b0a144c1ed83d928e223ec25a88cb0ac223ae4758daf10d923ae46588eb10db299c4ea8a5d10da248a475c3d907b60f744e68a8511f223ac53648fb87b20f6c1ee8a3f14b215844e68daf150a29dc47d88eb894e5b5a289c5850ae6170c2d886c307ae0f641ed83dd1a3223ac33f934b28e24d0c2898a3f14b236bcc71467f82aa170c2d886c311961acc4e28a51300a0e8caeb8d15120a2a2c29f8d1a8b0b15cc2e185b10d86232c1eb83d907b60f742c2867f11d624bc359895f300a151c9a09323096a11dc4818a72925f0f5c1ee934b2686144c4a88551300923ae2e185b10d8604f446583d7140a27d43598545269519fe2e185b10d8604f446583d707b20f6c1ee87e70cfe28144f886b328e1161609e83db07ba1614448cdab13d916162e185b10d86232c01183d700220f742c293430d66257c0898931020a455a2c2c5c30b621b0c09e83d707b20f6c1ee858528e222442b587e713e227e4468c9cd1b5e22be47584a713f922461eb85c30b621b0c2c283db07b251c409e88cb004600442a9880b115e12d44a88113112224a2457c3d70b86008c2d885bf0b7200444a68113124a2246082915e90170f641ed83dd09c62a144ea8a6712965ffc49145858ae6170c2d886c3027a232c011801107b20f6c1ee86b309aa28143f38a7f096a29cc5428a670226393a2b9c5c30b621b0c09e88cb00460f5c00883db07ba161499593330d66133426a8a0514a215cc8a987e714fe12d453981130cbf0f641ee8de713ca15845458931119e073c700833b299116162e185b10d8604f41ed83dd0cbe16149b584cb0ae6202c43bc55b0fce27b2405c5c30b621b0c1ee83db0b0a4dac265857307b24d4420b936f0cbe202c2b08a3f144e12d42818a3a9017170c2d886c307b616141ee936b099615cc26983d926a23cd49b783d70ace11b431a800111960f641ed83dd0a12379c542880b0f1222446be8a7710ee2972448c8cb0f12224448989d9039e6444a6f85889123232c3c48001027a1b5c4368923125221de23d94e5322121b636b889090172a2c49889e50f26073cc1345858cbe170c2d886c311960f641ed83dd0d661adc26b8a0d09a229442b9934f0ac2161420b8a8b18f624c4284883309c6379c46787a713ca220ca048d688cbf008c00883db07ba197c26884dd022645aa32fc5c30b621b0c011801107b60f749b584d3022645b22c2c3db07ba1344864457387ae0f6c1ee932f26d213449b845578f2616121c6c3d707b60f7499484d126c90d8e36b83350dd909261ec83dd13e6379c4e441938ee61d2a0c8c113293104f646585730f120f641ee81910492155c1b18a3f0d6604f46f38a3b0daa064cbba8878827b0d8c2b981910492170c09e838d0b621b0c46589d10cbe23cc40595df155d202e2ab8a3f13a21b5c2a287891bc60cecbe788af115221da32fc557147e053c2a285750d661e241eb83dd1432197ca4c8de30dae072c19d8b9d116e5f3a32fc0230032007c00880fd0fb6072cc134363827a06444778249827a0d6c1eb857311961acc0ba83850b8616c436183dd1bb224ba0c8c249071a232c2b989550d66250c3c486f90cbe0e2c672871f03220d8a32fc38d119615cc4aa880b01aa08cc49b42498ae621b468c824914ee151432f424990da352c68c85730b8616c409e86c306b6232c00f85bf147e14fc359880b01aa09244c98233251521b6436857311961acc52180230032007c00894190fb5224619d97e690db14f42ad88cb0ae6197c0ba880b8df20754689465f8ae6232c359865f0df2170c2d8813d0d860edc1ec8d7d14ee27742ba814f101654b44368a831b5e2974448847d08f24d5a448c7890df20edc44788bd10ef5ed40ba486d9afa1e246f4889111625f3c19d892c90171acc3c486f910ea22f41c5871e8cbf0f641ee8de70aee232c2b987890df2170c2d8813d0d860edc1ed86b30cbe29b46be8a77032612d4411936b26b6224c23e8de914ba) (ReplayFast.packedGroup 6 0x24b43c985c3004616c42df85b900220f641ee814c8163220c45880891196170c01185b10b7e16e400883d907ba02c44968793029b249471381131bce05344f186ec829b1abc1ab83d707ba278c58440b1827a24a4441886f11961b54273819710fe21d428c851b0c3a02c427284e3143e1054044850907ba52f49ba920d08ee103404b90d680ff00bc03f40b189c602241eb83dd0a124cfa00cc0230032007c00887da811304940118019003e0044044858b0fb502261ec83dd016204943cf814d0112140c6f0414d87b20f740588de7024a04f446585b12aa227b433f89d10e0605542ba83b90dae048419d8947038604142a3814b027e2d3c3e987d5102e1f84187817305120dfc1bc81ad0a021dec2498a37016e264c06a8795300102261ec83dd0162379c09288cb0112157c2b1867f13a223cc71889470aea0ee4090833b143201be082806e81130494044858b144d022600c801101120534092813d004616c41eb8d4b13da23cc0aa80730226062468f81051f3d0536092858b02990626011801102261c8a0aac7030f3e0e9c2b1957d03b205543a5844303110536058812507b20f6c1ee9517150a0642058c1250b16545c0a680b1032328dc4a380230032007c00887db0226041472540b1824a162c33f9517128e052c0a68a3b1b7615dc46580230032007c00883d907b634a4c19848d132623cc05883bb038a1f6c0919618829b4e6c33f4125829a04944af85130322170c2d886c300460f5c0088931022604145188e4a824b04940a68a8b11de29420a6c14d11961acc0c885c30b621b0cbfd835725c105360a683d907ba379c23c414d87b20f746f388cb0d6604940c885c30b621b0c09e83db13f229b43f397a714ed04960a688cb03220e342a58557110222a444188b1024a1e4c2c185c30b621b0c37483d907ba379c3ad871f0e3614242c2414d919606441c6854b0aae220c458813d029a272436b97cf0672259a0a6c8cb03220e342a58557110622c444387930a2615e41ed83dd0fce05341dc86d72f9e0cd419c80d50446224c37b89748447198c4b0414d87ba0f6c3f388cb03220e342a58557110222a4092879313b21bdc38f814d072e03520a6c5c30b621b0c09288cb0f260e340c8854b0aae220445499110dee21fc42b888310ce221c44585130af200641e685b907b20f7448d8223130e198c05b847f0902224c21d84390d9e1b5436886d313ae1404489811d039e1fac28b814d09be138492885cd00721a7a1c6c125119606441ee83db027a28143f38a7f0a7e155c44188b11bfe170c2d886c307b20e344f28de72f4e29ca1c6c3391301049646587930b06144c2bc8191027a0f5c1ec83db07ba1acc35c86b70d6227145028dfd0fce29fc29f85571106221c437838d087204944f283b911ce29cc1f984d10a2a4c7423e889287e70f741ed813d140a1f9c52881910b8616c436188cb26ee29c432f856a824b0f741ed8a050fce29fc1e683d91bce0a5c53984b526a6139c95383f3024a1fba33fc13d07b60f744f687e7147d1616a5e8259242915ce25a84e7032e53a2289c5130322170c2d886c3027a232c1eb83db07ba15cc2c2933d26f24df4265867f0f121d9c4f88a5d0fce155c52c88811152233a3b3c3d907b60f7454285088cff0f641ed83dd140a299c3f38a8514fe12d453945858a26232c3598a67151634a44e68daf135e24145aa8a908ae706442e185b10d8604f446583db07ba27b45288a430fce1acc2a5856726fd144e46583d907b60f7423c8a85101628dcacf856110d911e60c8813d1196008c00883db07ba11e43598a0514a229cc49887e711de29fc089989912bd11e60c885c30b621b0c01183d700220f7499e937909a6132c518937f022616142b0939c8323170c2d886c3119615cc289847903221d9c43b867f09a622442a9887108ee202c45787910f122322457c13d11960f641ed88af14b224a4c198e311c1237c2457c5c30b62232c2df85b9096a29cc4a68925300e05d2438c4d3004600441ec88709123144c33f84d30ece064423c85730b8616c4361813d004600441ec83db07ba15ac3f389f911a227c423b8871822645a233fc767032211e42b985c30b621b0c09e83d907b60f749ad84770cfe15ac3f389f913e236bcc1988ae8cff232c33f83d90ece170c2d886c307ba4d6c2b9847708f2064443b880b10e121de09e83db07ba2242438c3dd00460044089917d11961e241ec935b08ee3d3c29e813d07ae0f6c2a988770dee21c428d8875117a233e730991090ef2544082892890e31e2400083d907b6052c37b894b120e24e44a6848b2b82195cafe467f87b21d9c2e185b10d860f749ad857308ee11e409e88cb07b628144af87e714fe052c33f476788f2232c359895f07ba0f6c09e8a050fce29fc0a5851309ba134401180110cfe044c725467f92be00041ec83db1016299c5398d29306612344d7890501620eec0e289311c0258620c8c4790a26170c2d886c300460f5c00883dd0cfe1d9c26581908ecf008c00883dd27121364089917c8cff008c00883dd09ae134426e811322f511e628985730b8616c436183d907b60f743b3867f08f20764671859b0eda122c436847726b6132c9b0486db1c628da23cc76710e219fc68c85730b8616c436188cb07ae0f641ed83dd10ee290c6f58a7708d2))) (q (ReplayFast.packedGroup 6 0x22c13d80bd145e1db45228a070042005c00e800f2b860e0c24b8a250a062924c3687db0ca628e2045c19101ce053c51288f1002e07a40f6800f076e022c4b680751eee3f3ca8b837a876f23c419a8a35144a12641c1414f91e20cd451a8a25093225140a7838383d216cc2e081ed0c9e5f4a0a7c335146a289424c8017001e022c4b68075015a3e0a073c8f1032207ac0f680e7029e29143358279034e0e0a0a7c14f0f32281a0a7c94503220cd451a849f0cba02d40f481ed015a335c8268aeb140d039e4788335029e158c0ec83830c96291452780e714921acc19a8a35093e18ec9c043838042005c00e800f2f46281cc3687db149228e40e894c6829f053c6718a44866b032433a8a2e829f23c40f78021002e00742e081eb03da003c22d8a350af2197405a8335172228e41c18a2f31da1dd408e81ad309a0df43ed8a3d13d6072c52483b70df6053c3c8984e870707bc0f58b911472008400b801d03da003c0d781b506561b3c3b9984d06fa29243ed8a3d13d61e4409181cb076e1bec0a7942c866b28d432e857903b223c40f781eb03da273c1c18279035e0fcc2cc963f0f0e1da45278a49140e0df436b81d1066a0f2cbf689ea87e723c40108017003a003c2818a3914921f6c19d81cb298e281a1c1c9cf146a02d42bc85c1003a116c0ec857b0782008400b800f0eda1dd413a95c5309a140c3ed8a3d147204cc09181cb0db212d40df84e7028e2e744394191932210e40c889a12aa20a0c21c8191134210ec2d9800f0c8e4f0cc2a41918876263c0c8893507060fcc4c5949330c6150c25084a3092a26744d288e12a16265221dc191126a262c21d94b9134110ee21c838313161e7c2af859513522434281834d298e26620c8c90d032209fa19fc65d0936619a0c8c19108720ea44c1833f07e6262c1c183c310521f5c0f781eb2b3e26843cd81071c565a9c4cc8121090110e64d683f3131610e4ad489a0887326b421d899d0446262437c8191075a10e42ad815713161e3c1f983830792209c4548825076a07a42d985c103da567c0ec96d1134a19340c389950c7611fc17685790cba5f1437389a8887726b42a289ad13160fcc1c184392ac218ec4d2959f087510e64d68191126a0ec4111898b07e61e3c4ce814b0a92376c47083830b8a00840f481ed098e54ec21c9561105a209c12a825b0fca22a48d3817309aa124a1eec4a3318d0e0e4c581cd12190646272961f09ca16cc2e096270a2a24d41ee89a1032211e40f785c107ba26840c889ad2fd626244c5879b0a2a24d41c1987087bb262c28a8935038e139431a83f30b6617041ee9551135a1934ab095df0aa626720c8c3f313161d5c41388a90f36145449a84e50c6a07bc0f684390a9e06441c186f506ed145627285c10a2a0fcc2d9864d06f6567c4d089ad2b52262a28ac4e504fe191c4c84513b172429221cc3f313161e3c5ca899d04462624c3884390a9e2682272c1ed07e607a4c0743f393160e041cb838f131226b41f9898289bf01c40a0433f93160cfc48644938a92377a240cb91130911fe3c5863b0e3904ee0e58071027511f63c58d6e844705841114479935a15344c8955113410fce0f781ed074a529a1c1c989126a0e0c4d6953b104a20741f94383931224d41c195510877524c4d043f3838e0e0c37c83f32ad510e60e383830792209440e81492aa226b437c956b07ba566c1f9c2552ac50f76aa8855113590f6e337827887b307249c843d78f265cb21e6cda31b1a126c6d3417583aa126c32e8174877709ac13f438da7f60f8219cc5470aa215346e84249a14a4c240b59144844707bc0f6870d06f906462a78720831314ec29a87010add05d63cc965a82ab54bc0c2414d839a3b0cb6f4125a386471423b91c681ab1e6cc5b40898db2239a037c7b10879008e05a849d29ba5fda00fcf771f9d00663c694d28023232c00c815507ba0f6c06a87e700de006400f81cf11961e4c044801112720534625401181aa0494abe82890e060f741ed87e70032007c0e788cb027a0044bf0817513b220b429f88870b11004604485c3004616c400883d907ba1b2408b82a7319628220bac01f003237d4465413d839e1e4c36b8121103503560378019003e073c46587930112049409e83d907ba27b449e80d513d215944fa853f0b12220c3eb88b1117604fc07e81071a4226cc28483a909c6349c12485010dae1dac3b98b8f0dd905561a6817481ab006409e812102460922037c8cb003205d41a688cb003e1e4c00c808907b20f745a8888311625ee49e5811d00d2288c28485010d9e1bc200fc1750112007c47f8de50032072c0928a4313d229dc09e89f90e0635fc4658d7d1bd61e541a697c7137a01bc4aa97e113ba1ecca93406f8aea01ba00fc089024a290c4f48a77003204f44fc88cb28da25540ba879530110066044892d11961e4c00f8019024a2734508890716a2220c45881c9011227a40a680230022044c71383d707b20f74a5186f1247614246f389e28163387c191401f827a245c044892d024a02c400f85bf1002091406a8d290e06055446d8923093a38cca6d97e1121d055609e853f125102c6092801913d20224058814d829a14fc2a68950829b25542a38a768163022446580b1125a1e4c2c48b5103a62372058c14d016204f425a8928829b220c45888cb0112) (q (ReplayFast.packedGroup 6 0x529c0f48fa504c211fc145c1e90b6617040f69627301d098604585b30b8207b4119838924e20a2c32740b3816607bc0f68099294e022c1bb88e8816713940f781ed0132529c0f484930166603c32389ea8167139c0e2808b016607a40f680ad1f4a0982278c79f2ae9139e06681ef03da0264a5389e701160dde119837689cb0e240f781ed0132529c23f4493a802022a134c757284e09a2111c22305aa07bc0f68099294e022c119847f92760e544f3422383de07b404c94a70446279c28d82d48447088c1c482d58116099413f828b83da07a4347980e8447088c4a9808b05aa07bc0f68099294e022c2d985bb127e146c3ab8825100e24ccabd828b12923f1cb85842b0c19088e1118377127d10960f481ed318a46b21f9c09903d207b4c07864712890dde04c808b04ca07a40f68389301e41dc05688f10c8e0a02111c1ef03da0264a53808b04ca07a428d980f20ee0a0c3238945015a23c204cc22306ee07bc0f683970742139c04c893e86ef07bc0f68a2104460e041ca8a030132257219fc08b04ca09f219ac3c90eae340a16ac26504fd0a2e0f481eb03da487c113919c844707a42e081ed097e603a0c8c2292329040e5c8850881170644081808b04460a2c19f849d11bd0a2e19a827b12de126c4bc42238116040c0c881e903da0a2c46f827b017a28bc4b489790cae1dd40ea822312ca0e04a9094288447088c1bb848112e60dfc49985432aa90a2e145810312d10a2e14581030116380c16a4383819a0a1a16ac97903d207b41c0955512da5f4c323854b12fd0a2e081819105160644081808b05aa0cfc0f781eb03da1d5c4168887070619ac4b28279044606bc4b999132d9225fa1c1c10312f10cfe19a896e85ab1e6c19a81ef051655543ab96d513de088c52b85430a822524abe8a6485170dfc1bb89648117040c045897684c71a3cbe94103820607b4131868f03d25f4a131c191020609ec045826311fa09ec47689010696534441488b10f3607bc0f5990311ee5ef45c888e484c7064419a810303d619ac0f68279036a098c045828b125601c434785188517040c0c8827b07e5098e24e8a0b03de07ac1318b910646294c19694d114c213c449042639416274c490888910521f5c0388cd914c1040e08183830116064419a8a41146a126c5224103850e022c0c885b30b820a2c081864d067e098c5408a1b2b522a3a131c191067e098c16a8191017a28bc32b808b066a18ec5108a65151251244ae42d5832202f416a433f86fe1092131c0bd067e098c212c5350ab662aa19fc22307620b560eb855b01ba0ad6750847284c707a40f690ac82070a2c1118191017a28bc3ba876d01160cd40f4920f0ab20ad42398635084a14d41d5874b0d5e040c5058a1b142e26d40f9849b23ad040e0c88535017a28bc3bd808b03de07ac1318103065a0cf419883251361040e0c88535017a28bc32b808b066a595c43d88291056205444f8103067e126c16a89b8867f26ec16ac1f305a9040e0c8808b066a11fc19f89531376040c495447f929226e4081892084c707a45408957137e1d5c0f9833d1052209c8ed881510060b540b58262884b15640c880bd145e483c212443bb0be539cb2b42b5851615640c880bd145e483c11187750eda0ad43a683ab084b075c0ab8492856b0a2c2ac8191017a28bc90782230eea1db423185392a5654bc1d584312bc61d2a145c191017a28bc3ba865701160cd40f485b30b8207b421d847f03ae120415a89e71416286c5098a170f2e126c34097d31136193440e920f0aca26d41c3828b092614544e542b5832202f45178775087611fc24081d701ba007419a85b3001e109429e82b5053d124e010800f2dd512060f781ed2e0d10960c880bd145e195c21d8481092610940ea985c884b064405e8a2f0cae10ec23f84810926022c53a89f70df610945448d032ac510960458191066a296c05e81d701ba00742e0845f145e195c0f4920f0aca26ec14f833d03e621ec8ff849708ee28b421291f68927022c0c8833506fe0ddc2728493070227da249c1d51b7d12060c8848106fe0ddc249448181162a0453c8757105a221cb80447f832202f45178657011614d4240847f0aae071c2bb8a8114f21d5cab0882d151e1f949078611137d15de0e38191017a28bc2bac65730b9155e0458191066a25244a989570936555223fc08b08fd12060458191066a282c50d893f1426285c24d85430392228a23fc47f14ea151c4a9447f8a9a14fc4a7443b8c6a00742e08191066a117c236846f017a28bc04581e903da10ec06e81d7090215ac90783ab1f4910ee2d9800f056b10c49e1408b83220cd42d9801d0b82022c21d847f2aa2076c05e864d145e1db4a7d93db0aa6117c06e82b508d914d61bf83770a3624fc1c489e68a370e041ca893a8a3307a40f6801e8a2f2e44285451583de07ac0f681ad035e63b2240c1ef03da068c0d3848106f9139e510838b13cd13961c089ee8927286c1c089fa86ef07bc0f6837506ee06bc240c775145d11fe045819108760a1a23cc55308bd10ee19a85b3003a17040f581ed001e19ac3d08279034e568c2cd855308be10ec9e184bf08d910ee00e85c10f42166c2a9845f27b610e6347842d08d90fce00b800f010d0ede2d985bb0c19053e831904b044e3de2073c1b504f1022e0c88335146a) (ReplayFast.packedGroup 6 0x175c326420f8ab61134235406380c65bba09fc1610e1a573c2628378817f198c0c3405baa2e321405f8ac700b6323c36c8c97193231aca368c5d0702545461d81d50f360f24416888704f6326c24d853f325d02fe02d8c8f0db2325c6358c99093a02fc62e83810a7e555205fc6d1027e083a02dc6d9192e3264368813f12e2321402d80bf18ba083e1d3818c817f2b1c635879b2a2a643c61d882d10461d4421b853f0a39016e0eb946d041e02fcb65818704fe4874130849128ce016c13c8663010a54e236ccc990db20e9c62e81570da204fc37693bb158d1bb6635879b321e20b44438c6b0f362cdc3768c8f093a5cf2376c7012aae321236cc6d1027e0632368c565190904fea8b8c99190a159459b8c6b193a0d343688c790dd204fc63589710dee323c36c8ac7032a1bb237bc97109361bb66428c9b0c8e1e7432a87468db331ac3cd8b3701fa083c64d86d900d21d92368cb3718d60d343cd80fd2b122b1c37684a1092a1b42376cb3718d61ba61a698c68db3126c0ca8c8f2d962b1a09fc6d9193a2cdc66a8c6b03aa1e6c07e86af304e31441a686e90dda1b3c37b87d7102a04fc08e832705120ba4621838f05a51bdea678c6a8dd3388463546e7818e009236cd51719311b46647820f19351afe0e98ce48d73052ca7497652ecd1adea1787510c011ac624f97608d3f584c1fc4685a0424d1c20e937a8d031c043a44019911e21fc00c43f7896a21aa008c01107ed19fe0088d728cdf0044712415f8022057a332c0111159198e00895928cbf0044a8746558022635a327c0110d7d192e00896d28c3b00449d14611802257322e3c01128c50a8600882a08b7f0044a8245bb802219922dcc01112f916ce00894228b3300449dc458b80221952012c0110049161600885c68af31194b214519884e182a103c3cf18f600d4a81400f801e0cfa010d04704aa4622007c2070116099404c81ef03d207b413f80210d1e0eac1d991a93226003ca9742338a86541a103c09901160994308851904fa081c17682ef011607a42d985bb03da15e48d48233235a4124306842d315915e604c837f03de07a40f581ed2352003cc2d952f06ae0cac367877306fa18722bbc0e10d2e1fba103c5190c22022c0f481eb03da081c8c59189046616642bc857706922442103c08b0a32184410385b90b0a15e448883490b151616045826503de07ac2dd81ed0b0916e6045820704ca09f428c861103de07ac2df83230b72616a30ec91513ce0b544ff45b98116099413f800f0b7116fe04581e903da15e44e3891104660d248cd45198a3216fa308c08b04ca3aba28cc1eb03da2a94347800f0a32089c83085c3a44a093483845bf8116099413f85b983d207b46de45b1839a63522ccc08b04ca07bc0f585bb03da0c8c09681ad0ee60df44ff834f1229162e0f481ed30e51616191812d035a1dcc1be4577811607a40f581ed040e0cc42bb4579811607a40f581ed1396246410383370aef62848c540b7816e11b22abcb9106ad14d60d88dd2804300841db447d871611f20bac34b02e9146e2e6884c8a2b1e0c5bb419583aa0652273d6ed3085139605a951c89271a9c589435d818e0d72240c1d50f5911fe2bd8a0e884b04a44e043f38f363562000c0011cb10e460008f00818b0044132808b01890cbe197974a86f70d1cbdb43778c6a553219ac1c30d090b561a6975084d31974bca42678f125dba0f9c64730a902ce0e38390811b1e54bde4021811a008405981e90b8207b425f91a8816702cc50384272e1610b400e85c1097e10e405bc4730ab6117a059c09906fe524c29e842d0b8212fc239854b149d023605981d7004207a40f6808d2b3e57741bd95f71156281c05b8519083a2894bd18a39123a2924c368652816f5774007c017001e381a046c1d70042026404581ef03d62a2450b80b7105220943fd8807011a296cabd8ee70466081c4fb89db09020e8c3b989bb06560cf40f9985b00d208ba046c017001e5c2ca1b842b011902de04c837f0f1e0cd2059c02103d217040f684bf2fa50086045826704660cfc107980b03de55f404c837f011607ac4f389f713de198c05b8269040e271c5c881ef2afa083c2e28021003a17044f585650c8e02cc237428b8b9a18f2133c08b04ca09f404c81ef2afa602c10783a904ce0b5404581e903d607b40f99189040e0a2a16ac09906fe022c4fb8a1714b60cf4abd8809100e207c412833507861d4caa1428b841e075c3ce809906fe022c2e281ef0042005c0f4801d0b8207ac2dd81ed0516272c5058b912af6104c40491a11006097c31a97d308ee468c059c0b308bd0a2e0f7957d01320dfc04585c5004207ac3ab8825104e201c401957b04be27bc51a89d30c6a54542b28b9114ae4edc0ab958d19f9099e04c837f011626ec4da82671371026604c82d4816751dc9db4099867e02cc04c8017001e0a2c1bb85652bae0234a97437783da02640f794a7140e0e044f5428b81160ddc04c81ef03da529c55289eb04661a3c14543778166026419f801d0aca575c0ab952f06ee10c414f4377867e02cc04c808b04ca270c13f428b83d207b47d2842484c302fc9e4422383de07ac090812312c62e444b840b3816624fc13080990446022c132828b2aa20a0405983f284c307bc0f68099294e146a059c223013202ccaa881ef03da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80478441b983660a0415b95ef03721df43d982df064e22ca3d9c57f0af614247b28e650afa0c0ca1984d51e891e0600693c086733d4c72f84dd1e090ade14082b68367521c0d9965305023d1417e943906710bf611a857f0afa2d2c25a8b4883670a0417e9487067239946fd82f91de606ac0de81b3030a38bc06e8f3d02d2215a3bbc2eb07651dbe0d582fb01c615ec0d9857d2d69125ea50832a859f17d421a4281822a0bac3bb81b305b20de417985dd03f61e040de81ab059e51d4347800b046e5284123827901ba0a02167c1ab0366061417d80e30eee1dbc2bd857d2d650ac62db86c8855f598c75a4235855e0ac49d7948705620bec0718e91046a3994b2682c19ebe096c7174235846a3d941688e9085630ac411ac5d9055e08d4b7b94871db10ac615894871ec90ac62bd857f0562142477942b1892e0b0416682b1059a0b3c72082351cf603b41569590892f0b0424b8e8b1ea60b3477744978966594cb2a84968d97598c76f42c38036091a157c2af056f06cc0de81b903561b2a11ac2ad046a0adca4381151d2108d614482ad058608d408a8ec8846b0abc0de81b9035606cc11a86cba90e3b9211ac2c3275e03f414482fb046a038a161c289055e0bec07182c30d9639249d78235846a1eca365c2fb01c6060cb4f42c3a90e3bca157c2af05830ab408a42af855a0bec07182af10ce0b0474d82c3299639f2160c2af10ce0b1c1608ef905f6038cb268f6f04b638f2157d4871d220cb43be81b9055e0c9c35082ad05821b2c17d80e30e863bca157c2af1015219e4338e9b05923902433c2c5058e39d2158c4d11d050abe19682fb01c64eacb3482b11cf60abc73e481f9dd2207c73a4857819e2a52426c68f1725207e09c8e04867306f40dc81ab03660ce2405ce91058a3992400cdfb08363cf23f7d4331e351f562fb860a8d7759c422f46958d1e50c20efc57f0b02077a24bc57d0afe1ecca1987d51cbd12562bf857d1d9e50cc79643f58afe15f476e94331e990ce67728dfb0272399217dc49506721aec29e87770ede15ec2bf83f50e9a125c267869505f610b428242fb85f639923b3cecf1da211dc7664695892e132c267877706721dbc29e83f50e9a125435d82fb1ca1125e3bb83390ede14f41fa874d092a594c35d84971e0a136434a4497892a594c19c86bb092e1ddc3b7853d07ea1d3434ac2fb1cbd125e24a86bb2ca65adc65a8df71e7638a40de857b035615f40b580cf01ba2ad429f8ab287eb1aec40084952ca61d9c1fa84971e0a118c7968f3b08ee1a5478d4497867212543a0965307ea3bbc2ef86bb0eee06cc26c8e5f092e110c1bc44978af615f45f4853f0a9a2fdc1c08be687eb125435d88010996125c1fa800d0fde201ea438f088fdf1a549e78f311e7a11dc78f43f5899e132c24b86bb10021fbc34a83f51cb6395c23b8e548fdf133c2658339092a1d047768e5128723a0c12b8e1c892f0ce424a87412cde599c75d8eed04a2387224ac3390a7a1ddc3b7857f0afa16043a3849531ee599c00d84c3092e3d4c2658f14892f133440343398d7615ec2be8339092e14fc2a28c34892f15f42bd83391862152c61644958d761d9c2bd857d1016125c3f7880108ee213440f8495067215343238dcc892b15ec2be8c2d092a301240fc53f0a8a151c61a86471865200640f854710011fbe79c84cd0fdd20062bd857d0b0230742a68db2892f202c2bd857d0b02215c2a3854d1b66127c24b8b0f100235da426c84d099a132c7958f6508423c5242bc80b0d7615ec2bf857d103e126c24b8c27185a301c25a884d08ee3ce43f7cf2d2caa1fba426c84d09ae1fbcb2a8f451e361084782484d9ea650f4795481f8af615f42c08c1f0a7e3072405c80b1e76595479f87ef89b61fba405c4cd1e7d20063b3853d037a06ac235843101b91fbe3f78e648d771aec40547ef9cea133426b8e5f1ca210b4a4046bb90025a5435d87670a7a152c29f87ef103e11cc2378ea52cde46a240fc5810afa36dc31a868f1baa09a45d3481b8016006c08b480981ba0a1a35dc6bb0fdf20043b3853d10121334265881b1d4a1fbc78a481b9c5e3d943a094391ebe096c7484809acaa20047a296550ece14f47528f0509ae3d4c3f7c74108e51aeeb2a86bb0fde2022403c4d71e091aee40d857d0af6151466e86bb100d206eb2a80fd10020dfc0dc857b0afe1df42be83a905da0b84193881b0a8a37046a68ba31a021e3c0e681232d49206e2bd87ef1aaa2eb468283331dc5202e29e81ab0366061a404d4871e891ae60e686b8900f15ec2bf86c70a123d92400c1b30a7a06ac0c547ef8af615fc2be8dcb096a37423b8c7711a722d941a38cc68ecf1d9cb2a94871e8a1fbc2668f648fdf59547a294cd09963c223f5d6bd17091f9e3ed8c190a8230423b3c53d036606ac0c387668fb7150c2a78d9e8fab3d4c1688e8a8f671ecc73a8e41057a391a3d9d6bf1dbe0aec74d47678afa1d9c3d8c54d0a7e30423d6ccad0d6a32aa3b3c57b2d0e304a3a5c55529f5121e17784868ae7231c41188c310de15ca391c3852e651c86871824d2519191632086450b0905c617c81708e3f07343ca977e8e371764b5d46fb85a2446a37bc7012ead1bb612a921a8d73048cb5345498a921ae208dc11b08bd1b66007896c8da31acc0828fa28a3b156c0ab93ba8793) (ReplayFast.packedGroup 6 0x24d20dbc77f036e13fa319c7730c65258616b837c92bf44cc97084dd257d1886310864c92ab18bc4aa46338c6624124aec70d2e75256e2ef8cbf0c99190e3248643120925660df8957863a08d24aac36d0485254e2d0947692a30df41d8494f8006104248bc731122d2536482823492971dcc1b483269293017411049478762483c1d54945a3a246c415f90e892870ca419582d706b1080e1018abe927f0ccc62c493d855e088249dc31b046924e626c877c926f1df426e9498926b1c1c2c2493398061b7c2c2486b969a21acbdd92149263137486f492f893a34ba496c3af13191afe0e986bf0eb656e247bcceb11ee354a495c1cf153924a63f39732920316d448048db91b64082492d45f1f09248e33f97f89243147cb3644d389a6137486c491f8b42246e0799476923340d482284d12079245e39e8234922b16440ee4913ab3a59b2488c56f19a611b2487c90f09b262c2487d2c509ba4bba486c4d72271241e26e84db2689241637086dd0b09240e3168234920316f437248ff820e050247ec2bd211923eea27823491f31cbc39d8234915f22bc47c8feb082e3fa247cc41b083a4bca47bc33b16d923ce1d08b7291e34b1c20e92de91df3de48498419212923b690797e291d74adc7ea841d256923a67e29261083a497a473d7790a1923965fd83891a1d238681990a309ba42ba46fc0990f3a19543a448dd8bfe362246dc1392301235e7e38139222106260c4856891a347e423b9200919f649412348cb8b9a33d445048bf805e013445f48c9858a43ca463d719072a0e5c5e348bf80fa5ca43da859f2c45217e42f84ac917b2c0c3598b04917704cc0df48afa6063fb420c92f6915b1ccc2c048a3a3aa11dc8e9489f8946332a1c6c38d2d39226e33181be912706bc0da80fa912316cc3a3488f8cfe21d2444c15f0a6d0b26397857a858b0b14164920a9107350c1998cfe90ff0ca42f9860690f718341ac83570be6621243bc5d3006e591a153c495054d215e42b88772186093493e4877849e096c83d48758c5a117a297c52f0a6914e633f853890e70964438c25721b921b630880250992057c22680a890d72d3416882bb255d219e15d82c52521215e82891f904aa468240fd1ab20b6095490b415d82ba05660ac802490172b1424c84a31921201e25180d48883075c220480199de189c23647ef818a09e23d9c26b08110186030805d037d1e1615f9716850300f4140477d8efa1e148be84d722ad1e1626584cd22bd1df68ad91848edf0324a064767869e1bba031d87b1f65000e00180628e7f000c624470b8006648a310c0030c411b2e0018cfa875f000c1d746a5800633da04fc003013d16fe0018bba8b4f000cc8f45a580065b8a2d1c00331e9168600199208b03000cc8a457f800626da2bec0032dd115ee00196f88af3000ca2d450780064ffa24ac0030d49110600195ae81e7000c07943f5800616fa17ec0032a490156001805485f7000c45f42af800651fa149c0030e150a0600193d681d7000c075423580061e120dfc003037d077e3c497b28357106c23b804f0b4212b2071c00300c6103a001c0030af6521c74840598b461102001c00300b20bec07181ab04b6093412b8e6f1c8a0a0472641ab85f6038c02c948704b6095c0d596691de506aea4382fb01c659540ef93852c9a3bca02cd4871c5d000e0ef84d30fde16040d5972b0a0e077c01c82fd00b2510441987a7046a000cb298f1b1e5a5a7475396fb0ef9000e11a81df0072141c02c944110661fbc79c8f5300061b2a11ac0590fde10dc11a8ec504aa38f211ad66f00b2594c75e82551c5101663f782fb01c601643d982af2ca659147a640598fde141c0ef81ab00b23d4cb318edf000620ccb84970d1d35000e07082fd0fde16040d5972b1e5611dc28382350f4e20349e3969d00063acc1fa829280b316040d5972b0a0e0bf4b298f1b1e9a11dc2bc88330f4e4f1c0018059092a3b4a001c5a70b4a000a2bcc2fb01c61cfcb29850703be03f40d597091d1600fc5d7876e892b03842c081ab2e563c6c28382fd046a1e9c406969d05263a9c1fac30b29050abe3d996531e5901669e387a70b0206acb95850705fa0bec071857f0afa0a24a1983f51e3615e424a87672d3a0abc02c8ea68fdf13740ef476785fa15fc2be84952c021d9c23b87ee8007110400183f8855f0abc75e47b385f6038c2be85811ede15e479c477d9eca594c7a246a9869a64322bdd70d0355141e0ef82fd035615fc2c08415082e5904a438f1e85fb3cf417e96891e790ce66c68b03093a368a17ec43303550b062f7888c83bf201c75081aa837b5a7423b9677108506ce06788d68357521c0de81ab01ba0b0417e8f091e7a077c6fd81b31d220bec0718e2f06723cc4b37964523510ce6067823505f6038c2c0825b1ebe119cb288af91eca11dc2e998811d510bf679e81df1bf606cc748823507be175421a83f11d520bf4c4042c19e7a06cc74881bd035603742bd85810d521a3c16042fd819e38ba0efc41503be200478f42b7886a17d430442818c4e3722101c49d18d106e616f8114836706e4a5481b305020bf440f857f0afa06e42ee82b70af6141c101800d098610b4584901f067204e42688e5085fb15fc2be81b90bba0adc2bd850704060034261842d03660bf419c42b7837206cc7b28e6509ba)) (q (ReplayFast.packedGroup 6 0x1834a5289052b920ca44a18359301e5c843fe40bbafa6007c42b80cd11560b541ac82ad0a1e160c0ed80dd01765504017841b0962216c430885d0f4e1fdc41a94411c1e0a4a16ad7d3003e215c20d868912b2076c06e80bb2a820084598409f80c6027a149c04f28120fec8cb859f03f2089c2e142418526250c17d8235301e18b411fc46d13250086344801f045608a40108fc0841b0a5cc0782db131d07d60d58433324a586c031809f077e09ecaa386910d16143caef81f52aa2154c28586e32ef22e4411a8359052e1c3a0fac68b0d22018c06d80d904f6551c04f81ab08665d0cc14850f2bbe142cc36868906b20efc3718131172208d44a181bf052e603c29489930ac6058a0d5c063235105661df8585120a1254096409f91660d5c344406384f6018c72186912782002c12282930b7a0454b86985b2a5e002470f862f035605c4c9285b500861024a2b846d184261b40ac809e83570a5cbc797e106461ddc1bc415993320d5c2758b08813f10d420984f31319018e0ac952f30b60f5c1df827b081230840f686910d1619e4066823f082a180c3028063084e10e4216986d041a076c06e809f0176530449a8e1f0c2618bc367824106b20c5c1bc837f13920b540d5924d03ea2342120c409138e26e420689bd0f56320c4b292d0841b102421c842d30da109c3028603082a0efc11881ed0d221a2c33c884f081a090414d85850c5e07de11a86e30a1107d60fb822720e249140fa924683ef3e24805900f03eb095c23b82d4835707d40fb838d041a414c82881ab209d0836156825d05aa228cb5c82ed041a53148f191b72322480c8f883cf1142079c34b85ef2959083601483d3012e236c23b91b523c2173445091fb21de083441942d59a5e363416a8b8091b7463428d918e871b47948c991b920aa47cc1e785cd1142078c12e85ef1066475c44696b90d2e482a0fbcfab1f5e3ec47b9851b1f5907d60fa81f704b60e34113906d20d2419c0d5906a871b3df47c18f811eea0e347bf440d8812271c4dc89bd1396387c00982450c261eac84f92d125b24b1c23b809708191eae12d9097212a424c0d5c4771195018e13d840918420f5c0ac823f0c0a180c20a985b077e0c2c11881ed0d221a2c33c80cd2bba018c1ac82ad04820a6c2c2862f046a0c5c46d846d11b224043d5895726da4084909935d2ee206aa4abc9a1248661f48fe905923ea00a40d548db86b20cb442787abb1860ab44d088db23fa41648dd919507a6025c12e802903ce01348ec96b905da485487b80e10f565c5a46dc25b044e41ba427cc67190e320ca098c388483181430181ed0d221a2c70f831b002624d412041179f06089c8364063abba09ec2048c2107ae056411f86050c061054a97985b0d221a2c33c80cd133e11bc23688d907c6500c4808063022e40841159212822f268411591fd20b247d4058c4771c22213c2564063a806018c43889a111b60d044d18117002a03b405848db877e07b4bdf88db0b0a18bc4ab823490e34c54438921292af387c190801306f2090246dc9a1077e0c8c5cc809f03ae2554b9189a280c7500c46d94cb00c60d0246dd403077e26144aa895700c7249403188da92af0b840898323002a387a4aacb2f167652e458c4901a40e4dec12d90ce91cf2eac5b64243a03208ac904423faa5e616c20481ed324a090c12297b10026037470f945903b608fc473899b0a1908fec92823f06b20a5c19586cf0ee624141bc85db06fe11b49aa8d651a4a0b545ba423fa8060ca4c3689050bb611b20acc27b08123a8423680d901b60f5c348868b30da26d43018605010602140ac8433280505660f6895506b2255c14b89350ee624141bc823f02b10f5e0f686910d1609ec4db86030c0a270cc2d942507ae570c0ed850301ba027ca60890112690f5e4e189b704f61024459835707ae10e4a0143d788120d5c4dc946f2806109c21689bd1396319c6268c87191653445ea83d69397271c7e0822704b6418a4e4cc6716660b5464549c79ef227167d3825b1fc9270e4db843311660d5ca0149c184ae427a4dfc25904b642424ded04b238647148e0851b239d26ee12d92c69373471c84c825b25bd26de13d99252f6226dc06e81db11660d5c2879402936f09ec4dad9252e8926ce051802491cf0d6447349b18dc604c419482d9172126be4d7825d04a249924d7d2bd04aa49724d6c5690d0215ba4d5c1fd277e16b4005845a9353115c7068458934f498c97482552135256628791a892ab255c1df895506d625624d2cb910c024c424abc3bf0486027c317895686830d0459549a3a8be018e12d806286832cbc1a08b3e93433ecc12d8f84933f61b4a014689af8a267c12a8688933f412c1279074933b0b7c1758326933704c43718297065526662f986e4932f0c8c459499587020e5c5f64993960e2c324c8c39507420e24688498fae422f824c5c79d0e9126262c08495060d261e1c7839b073a2ffa4c2c1d70746027a464c42d08d50b1646482c5058e45da4c1c0a32e6926060e68adc92ff11cc2a9966c92fb2414195497789e608d24b0c3b312c20ec24bac0a3048d0b261648b928c43175c31042c9859250c24b9c57b283d25c6a5295c892df1e44378496d8ba21754a62921a92cf04e48ba496588ee4b62478c8f11fc9258e2fa9928926b0ef411a877f8526) (q (ReplayFast.packedGroup 6 0x190c90788f880af19b401e80870cbe28ac02b4a09834a06120d9c41d03650fde3ca83f68e3f0d3438f45738a8a15ca028c3d100a104f619d813c8ccb02643324a05838628124b2c38f12c923fe1a388fe91db008447643638f2a0d8a45ac34d11691d2e3cf874a940f1e4c5a8471b85ba1c6a322c64500420cfa2d7c51f08c216b422e801b0b5e131a157c205055d03460e580d0940b048c9fe4a03872a376a202c4052621187604c861c94035f2442049ff8ea250ba4fecae3125e34d23c6d705190d0f6669c86b31a75008e01198231b521e346d14023964620c41ec8d2f00462b8a4fdc34f15cd27e688a84dd250d27de9a2934909b6456223cc47908d902768f1918d23c2479404e919e93e34c3497b84dd228910e621c846c91cf239c4f8497192e2183249cc4cf12724d0a4fac34d176927ce1a58349172d239e4738349069e354a4f8cc6f19560d3459d43d9ae660f64ad948319b2634d4bd68b8687b320c4aa4882d0246221c6cb8d9507b2303a2fcc7890bf1197ebef865e89fb168427e48f796ae23da4f7cc872e62319a07ac0f5037d27b628d92d68c230264308495792ae2dca49fc93f168127ae6d297f31825164e3c7859293d3073c5b24937a93224dca57877c93cf03cc1d749e58a96153460c4933926608d24f1c79d0e990b9602182e493c319ac2fd49dd814a1162220c6050b090eb61d984410759276e2c095a693b31c0c4c5489b83ae036404180851135275e086810f0049275636a87952c3a0f124e9c4dd09aa4be24e8cf912202089c87549cf8f2a0f124e6c41b23c127269148fd682bb198c0ae49c3845608947df42b38dc61412157c2b3055d26f60528024841b08345b1834b16f926de0ed80dc936b416c12891aa934f095c125908293474ae46e291ca9337567c2844995835a02a42cc4991930e2f341cb8bd2931f0e245e6498587020e545f1496587020e545e5495da4de42ac12691da92b30efc2cc8025037e03d4195495798ea0cdc67849518f1a538a470d52f277522ee59d8c6f0666314a02ac0551175236e2a6854b178d1ec63d88d990a8e304a46bccb3168231d464f87fd869a194a1a2c3b30762252c3fe43438b021b0a19ec34311ae0cf41a28b7091af054c1a7834b1685234609185b09197435412692829147093493c4873991a319a010c68f004121867fa8fe909ba3e423f9c02d0fe5217e92e91bf049e4af242dc32906560b641ac484f883a232a420c3b107661ff614b837c8f570ca4670832a8eef646463d476385be2542180d80f0602094412b91ac8d27434c90482572615187e12092528b872cd464a834d18d1167e82c8873215105760ae83b08b17415412c90a48ac741d412990908a5316ac2db86c28873117c2938472881b622c1ac440b883a0f5e2ea82272ea50e36940824b26150e2e43b917485ab469412991d685270d3c1a48bfc84f7162c13d428d8b320d5a13dc59913310906b4e847710bd084e1468212841b0d3c1a48d2a813b187c04e420787660ec416b895c813b027423b88412d3907d6932824b257906ae0fb980e831f16844c64081b11e31da031c41711550086348827b0cf2018c0109457022a5c342ee93c130b654bc00480432a8206ac04093af05b20bcc1ba9721065657243b9860d0e9210540fb88e103ea49c47f992ff246a453494c818f263107d612a911124d2137493940ab8156081a040d3c10086009cb86952f30b6177408a945703d2033419483230ee61b8448282e705be0a5c3a4860d0c265c8420a81f503ee4af47f992ff246a453498c82290272174404041f7932226545ef838b17fd07d60fa820d03ee428c11fc25320f107de2e69441107a20dc3de88970c7a07dc4c8838b2c6507de84881f720665884832420d935e095412e921f24d23f1c46b804d0b9a06ca0fac1f504ba094c83e41f79f8e09547bd41f5a14a095493541ab84f600849e080092a82010c013970d284a1774a2b80630d221a2c33c80cd11660d5c04f80bb02b2269c0d58603084e07dc89d909f03ea26ba0fbd70d2782009c021945702b2027c20e83cf0bba07a42e69441106620ec3d381f720ea418c84a81e50c3617bca04969d0fda138c84b86930b0a266448141f7a8ae056412a89af221e07d62f384dd0ef106ae20e83cf0c1a17d428785830962216c430885d0f7a20d4a2098752276427c932807b01fe1d8a0acd2c72126095492f40bba4c2426412a92de813f3f147f282551ef1008604f81ab03ea54bca12985b00c61a44345827b0176180c3028427085a5c2c010815903d6550418d80130afa08d449a86550cfe0ec443a823f301d0566010806303ea007c0d580bb085a22ac01784270c0a180c20a809f2fa61a443458679019a05642c184b110ba20d4a2088a12e1217448d6905d24360944b5c980e82b3616ca1285090dc6379c5c882412f81008603181f5035602ec2138857085a22ac3028603082a027c185952f284a1a44345827b019a1a2401081eb2a82056403081db30da1a4434584390c5a07da010c01f005e013c010807d303a1ed43de87f9107a084cb8491968177027c0d5806303ea007ca97985b2fa609ec05d88d90bea50bc455841d05261b8cbbc8b91128608341ac42938a1a634420540bb876e649404f81ab00c607d400f952f30b65f4c13d867910ae106c05d85db1d4a) (ReplayFast.packedGroup 6 0x20c06d80d9065a01a411b8a6b0bb2507c48295c912b20474053846d04463a14b154223920221c42cf825d141103564bf846c818b177c313968511da291a05cc28701b2008c13f80b90a2a09e205cc02306ae09fc10c941e81531e3463380d5190d008e0118358814727ac5c3402380460d5c051842b27c24c4202bc4dd2415008e051827d01721a2c34886050c0610cc21883570146283401193db0b2a06940d38313053628d45134023817210acace868b0d221814301868f086610c41ab80a30cda0cfc1968069004611cc8d4890104d60c54123862f0e8e088a011c0b90856567434586910c0a180c347843308620d5c0518a0d0cda0cfc196806906260c5418c82ed00ae031405487730dba2414400898b1326008a18cc68f067e0c642bc86dd144d0c6630286030caa223c33f846d0acd0c5614b89350ee6241411d980d07b50c4e19f831b04e20c64a4f8313126a245c0bd83b08447264c11142b5a1ea479a111c9fd0672608c4188223277a2e044688d8484472a7c4688afa818b2834336833f007a527c16d8599018a63b20aecae3093e34ba05fc647050d02e60518286815300f40bf81790e7d028e1ac80b901460dfc042808301b603641968357015204c421480bf037e03cc4de40a986ae028c05c837f0152021404180db01b20084215832d00d209fc132959d011605749ea8223037e047418c82790eda1dd4907954512c23a1c50497d282bb008413f835701460b5c05480850106036c06c82b5085e11cc18a815d2aa2142218ac5610a110ad605480a30172008413f80850106036418a83a5241e519c13c88dd122e0ad218ac02104fe0d5c16b80db01b205741d198b48447057c4ee40b981720d6205fc069001e25a448482230b6102e606c842b014602a404280db00420cb416b82ed06ae0cac13f83a3075209941e2808b1136265411880b90e2e162a05cc89b023a021404180db017e0364246843301710c0636a8b82817314f41bf802100d202e4504855b06020c546eb8dc71752194c6a84315862a354c6a48d4d1a1a355436a857308f90c563cc8314865702a4195843312010cae1ab80a305ae0364042808301b6008413f815d08660d5c05182d701b210ac246837f01520084196806923520eec74284a90a7a11bc62b982517360cac08e85b0895302a401080d906ae028c90791a901b612a40df831d122e199686d921104b64e2a254c23713050576132808b14a60ec40ae8239051a06fa1e2c08300424c4428186e3026210a45c887a3037e629451e4315878a16c44138bad17522d84454847c8603536c1808d4f1a1e2dbcaa794552b6d0c0624d8d4516ce347431d81cf12a103c690690f709aa4852051c3590602026405480850106036c06c802108560cb407880250146029c0df848d062a19941ab81310e2e03f4034858b09522922349c25d1b85162e284890089533a8423644658d26162c12d825d23ad0c5606d80d90602021404189b2860302a4107cfa5060102a618a80a9041e0d6431383a9097d083e18a8021015209fc132808b1136021404180db01b20d5c1ac899505da0ea425480be81530c54042808301b6036401080990cca187444d80eb2ce60094054827f04de08e41ab8359063a24dc515820f0ac25a143d188fa81530214041809901b6036418a866501d6009430e866308ca02a2528d20509a2482a232c4650c4a0084c43431594a20c52529c26501160ec40ae837d037e1dd418c827894a300843264315810a020c06d80d9062a26ce04c835706b226cc0789892862b021406c80db06b203c41ab802102260c4c18a8a510042194218ac08501b2036c1ac80f106ae044c1898a5308660c52529c02114a3483c5504315810a036406d835901e20d5c089831300420c549ed876d15410c5606c80850106026406d835901e200941ab8113060e0c540df80a514a210c42354a4994926094bed87991b4d294604c84650ad6057c05481bf004a16640788350949f008413f40f181d603c41834a4d8ab259b2524d8250eca2e6a523c7330e4e2532521ce230ea12826c1285b1173526ce18a80f1136606fa0c0c1ad141105ee0c0817b037d14ee0af853a8c9b08dc164c5d705921cec32649398e5615ea199c8bb2eb6126c19944f789ee50ba07ac5ab292903c607880f491cb2fac4724429a7d610a46f34937804228ac328477d926e1df426d8938948318a422b4a3fae0616f40d04a3d8a5e279a51dc62908b928665b38b6f09362db2481ca192e1118a63148902947331dc64484a1190d130e28f84c2942f362c50b4341988a310424d8c46867b0cf41a08a39069a5fba51ccbcf18e50e861d0839519a128de246848b2b3a069c0da982a943b28742044a35a91653649d28db8836f06dc499494d877e2532518d30921a205a48b94a2d86920cc45ae4a2ba41e1a92513d47713192896c1d9886927f24fc4ab48d58b6a16b42de8800887f62fc46a843e944716d42d6860a944329acb154a1f973660941a492408dc31b843718905088e104a50ed59d27a9286e488847294334fecb3c4a17b0d23582490c46d124211ca50ac47908e51ac6265938686672cd4627833318d106a60d481848bfb2b2c6498acb0d6217f2509c64b0921284660a8c0d0936304a106c20d16610de614b83790ee61eaa507c1a51285283600694889417)))) (q (q (ReplayFast.packedGroup 6 0x21d6347887507391456426805b0a2a57bc143827d0d361e849ed81a3034a0244b50820f073a09ac459842506f25de4194829b0226091ca33947d0ee617cc02285ad1002608234dd943050d14561438515022a0cf41ce451580b61e84345842f0a2a0c249e0800d0d3661b41848875a8ae0b4a34dc30928ae016c2ca842f0aa624b228ac5d90d8629ac34d851490e3444481982552299085e10b827c8d8b27240a7825b23161b147d3423d847a09e2405d22d044e47223d6c68f050d19d6ace827c8bfb28f40df44538922031caa042d18af616120c8c5db2941063e4598119920a0ca202dc18f0c1e114c0c7811900b6176ca5086090be6064432689a3313a0a1a0c8c18f00b6176c30485f3294223645528a6b046e46a448094c11426500c0c8989d0bf9016e0c7860f059e063c307841500b60ab48d4879305a2064414380cd0cea1eb48109253268e1754c4047ad84b6173c7c2988120dd19d67d991e9242646542e6975285a3472c961922f2a95080e33a8866831f080ca2b8021067e046402d86910d161a3c9e085dd2bde0024005880b0f2617dca5a94a52a8221d444d84350f5a0be4a5f875105a261b4223818f0b090b4696e909b25d2033c168480b8406515caf785dd00b6202c30685f526aa0834169480b8406515c34795ef00b61054169880b10e221d4114804d11360be447d942104aa49fc93c80cf303923ee85c88d1926240fa44dc89b11a24a14128931491a3097412a926c9137420486e8253215121d68108f8504aa3f32438d22324a60954837480b80b6080ca2b95ef05a6180c34785dd0d161a44010833f04fa22ccc3683152e390b4e347909b25d24b0c89b825d25720be426e92ea8407080c3c98dbc8407080c169827d00421a3c46c89012b3a500c106819110150b4e02d820300420464156868f324a0b4c8d4827f1202260c10681911166239cc368b152eaa1a14bbc84a308e617d412d894f152e24940bf81dc90cf032413c4831952e2b341a68abe85a73f848e5922f2586552c20e92dc8407016c169819100420cfc348868b0d1e1814301883111b246a4480827f06fe09f445988e70ede0c54b82820328ce11bc29e94929063180c302868f0d161a4402d82d300420cfc21a827d11665de418a942b04f2519c236986c85a70b4c8e5481584f209f23d6c5dd294a1a3c9fa86e3228e0b7c2bc849f062661b23d1c021067e16f436d8935048d1e4e135827c8e7f01c457f4707aef222ca376c60500420cfc30185850dda195438383b08ddb1a2c3488021067e253445946c5809a06ca058c14f311a3f0412d8fa7238a470c06780b08d73002471d4325920a0c9235ace1f04d65c4a354c27d050e02f413c4671a0be1bb48d742cf859e50c2321c02f00f5171e12982592335158e84992b504ba4b1a2a0d29324b209548444523885e193224fc9af0ac6427a0fac1f5239d0e761ce849f1382473a15bc2b70c1d12d602298fa891f01c40e58d9a88a7515c1cfc5dd056d0e7624f89bf091d0e3e123820e86ef5d7427f434193fe52fa197c26504f90b4696e86030cf211d4ad2884f043e4b0c211959c80b7016c19e82d105a71a3c291405b822a0cf402d9405294248ba168d40503fa472a166c27d017a640202dc33d096a09f402d8153188a2cac61e86e90d520d0474a8c4280b70a1c13e80bd280a07f48e5832f00b632bc59e8c71073a1e4c1c789cf05a220a4166881511621abc1bb839f05a6326c14493f480b70a1c13e80bd00b664044aa405b850e09f41978671017a50140fe854105a20b343578377226e114c02d437784fa0994045940503fa472c165886725721a8439b872b0b8e1e8c4a6405b839e1e5c89b960f00b60242166c2650116472ca028119059a426c126825b24c64ba41378e390c8623e2168d1cb05a20ddc89b93ab320220c21bbc2cb10ce4ae43508741054a4ba41b2837685a3472c97582cd1a7e0b4489b873f276119c63cb80bd18e65e24a68849b105a322c64a88873202548c5e28927194915060b394c325d50cbe13e940503fa472c08c8cab167632a463787ad0f220e3c4e781cd257220a4458832f18a60e7c64c86e32ef20eec139926311f2093c974439f8d720b44ada439d995e073ca028cb1073a0e7c35a946517864bac29e85410d8a19c4651483190ce024489b47ad995231143d68cad25d618ec4ad92e88f4709f414380bd2a62472c3a092e9049e498c11d990107551cfe1b28e2c8e2f09bcc0c469da4c24b7c12791c68323270c0c846939fce19b691991d08b3f192c130458b8b16166605e827c8b17640404844b5867a12d22b9d8bd0eba164a2a4d3eb276613e427d85ff2eb9148e9f992e88a2b1a742bc44b5896a62a497444b5a80a07f49fb419183223eca254c0bd2f610eb613e80bd30b60eb2166d1cb25720b34975449fa12246fc12d92bc88fb192c2454023ae1a008c217c3c104fb293c13e4429a8ce1d42011c023078b023c195c0210c1d0c660988de7037e131c291852d08d50c4e239846d0a4a21d2111d59d053d03166b094db1a4902e625a854880473a84215802301720314111427f90e21a4c2cf422380425ae41ab8cd5023a4c44506961510e2167c12d8cb8823b00849f040b7816e286a062c68f0173008c2158287017210cc750835706b20b741dd827f2b3a5ae404c80c5010a) (q (ReplayFast.packedGroup 6 0x258e00697728bfb13b427585fc92bf1a9c27c43bd81861242151c3bd0545256e0d393da92b31e7ca7d4079805a01e220bc84512b2105c20e8dee92b3211478b8df28447109c11148b595c62c0c45a8afa8cfb1b5433e4957ac0628da4aac16d02de40ea4a7c7270e6625ca2d1c7270e66168a187c121061d153e6598cab0a9e2f1249fc4c1131924662d0891892730b6c2444353812232da01cc02f00723e3214ec29d06a51b9e0bf86b8818f123424580c7314d06160d781a70309030e06186e6926f2c049cc8d6283271dac0c949318dae58e21f7c5d707dd05fe0bf8179037d24b62f986a49233523c29089770f4523ee8f29237044e3fea33ec7910cfa25ba479c2271f91145e28b835691df15eca1847a38b4251f2358c6b11a45125e48284968d631ac426b87a28d631ac49a448eb98a62cec6548c6f02420532081c10306ad23a68f79005044e48fa433c03520a920c6ace93b304051e8e266933e8ec70d2c59346ed82621b8c2fe8de686e327cc6a1834f0dd90b0e3178371058616fa38fc91909a7134c85b90be8ca72614b638bf08ac715445e044799586128c643442592724732071c039005e3e42001c003037e038c061802486e717d48e641f788ba030c24841ab835627347d541ab882e10747d6411181da1692073c0e70f462c6a073c39511e502c60098a148153319c63b8c8b1666140c3298c84804f1a3c013405b8ec620c2013c02700b61e84010833f05a661b419e88b32b3e0efcbbc84250a16180c30284270d1609f44a983152b3a07cc06a8809076207dc07381ab0222243480f90a713e2033c4184027815217740ff800b06e6008421782d300b61e84013860d0a1617d42bd9779016223c4477825504ba23a4a4288ea81632dd4c8d8d251aca1c7c67940278bba07fc013800d085e5a8c16987a1082a180c28185dd00420cfc33c868b12a623ec58488090bce160438885630b0a17341f086131d8d02a61b9802105a6016c05480b104f902a62859779073a26e423c837f015231da23cc8f12eb2272c12d8ac3166601cc7bc40b18cf2105421385032b3a1a241ce837f08f24f5405844799916319c4ea8c8486e70dcc02d85dd2d461e840f9868b085e20240ff800d08e6154c1d78b0886e7016c23982d30b2211b4345842f04fa24b4c92850b08f2219cace80c9080e519cba684ef037e0dcc23f447988e6035423c95d904f124b613e84272b3a035434446cb89d61b2a492c4171f292436c59901e913f227c568488fa8ee2c2242fcd7115ee12746c047a3872e2ca21a2c37106891b165dc80ad158504be09786c48ef301cc5974723882e40322a0c5412fa51c1e5648abf159e1c8c55e46d380164f02362c0c7307d171e487912d121a44f22d3c6f72cd91506455841d003d02a64e48fc10b9a272c3628fa700e201dc56c8ae113022bd202dc0a90a1e016a11dd0a324d2095497f40e79166039c13e40a981520b4c0acc7070a1102a6217868f05a6109c30286030d221a2c20a8021067e02a49e081fd2bde002c00680270a1209f43b7823b06fe179c16f85c704f206d42d385850c261de40ac80bb0a8217441e781e70d2e0f84419888d0f46223c36983388f4711cc23681a11611171e1bf868f0d221a2c010833f10be521423685790d9e223c4af423b84fa5de4347842f0c0a180c348868b093e008419f885f0f4611b42c2823b05560c0c35785c725be4adc484c25d213123ee58892e4911f27f419c84812e9d02a616984270c0a180c20a827d0ede0b4c284842f0d1e1a443458021111e1a24217833f10be11b4054488f8d1e1a2434786910d16008419f86790162217e31880a7111e24ca073c0e70645171e4fe8339090261ba092c1252cf107d60fa85c710bd226e2e68ec7288113f64b185850cde13f243ac5a1098120262c0962a8ec71d8c1a489fa8ec72a741a58aa68ddb27cc5b34377a6220dda17eccef05fa519a319c957145a24fa184c2571f110b4e184863305a51a6e56080ad176d18ce2178808868b18bc38742d380b609f4169828703b602f434d42d380b609f421783090f421a2c9ed81a705a60d149e085dd001652943068279290a15ea1a2c99f00b61e849ed81a50346536413e8309185e0ec43198689068a22ca319c7a127b606941358365064622cca0142d380b61e849ed81a7034a650c345827d04ca022c18486050dda515c08a95ef05f20b4c13c94b5133a18ccbdf86e32c162632169c6ed28ae045418482df2bde016c3d093db034a09f4135832311660b4a376c99f0c06181402d87a127b6068ca6c99430d1609f4132808b085e0c2461783b307620d0c49a877310ea515c9e095ef0ec60354236800d04761bb474a84c3161121d6302805b0f421a2c13e82650116180ca6c8309185e0ec449a877327b6068c43a884111661a2243ac05b0f4209f4a6c8309185e0ec411d86ed28052026347864c8d37167440443098612016c28ac27d071f02f44db430980b60c240cf82868613145402d82870d361a3c2af889b13161bfc38183092bde5a841c7430981321a3c4c586552bea1dcc02d879f27b6069443a833d11660834184885b26aa1774b6e48758d1e0e7443a81149137016c28a879f050e4f6c0d2868f04fa176444d95ef0886083c1ce826b132d226e02d85150d360a1c345879f085e1604ad3855f30da) (ReplayFast.packedGroup 6 0xe82299c5131a6914963b5894084170d64bc78356836300741058508835306c40d444fb8e6a1ca42bd860885a31cd4394858105a113e6bc8893e87fb0ff402780531f75113e80f82b5044e441a226c021294a0fd60478026879301cc56143678e065db2164c36703190a7e2da85ad2b2e22420c5d5e5291e1bf43a34187830e0bb40c541338f3a1764393863f0d0e22b416840db81b604ca140c021011d09ee1a483ca8267140c1ff8a3312b61242089d01b09ba3e62087c1cb00e61e541a6990b2a31036e1ff876d0ef6140cbb540d981b21e5cbcd40d999521e44655408b821e08d200ec01d08560caa01ec03d2381021612d91c6807b26ec849401d810a00f4010801d0b56008c5e4401d80425284bec808b010a00f400e8ea10042008c35492e925ba426c96192cf143a27b2045c01d00422892042c01d30d9020e0108a1e80ab52144cf403d804200f200ec021003a00f6219860e803b3a84010842f0116007423685d7046e1a54bec85f30d4a0f2200ec675022659b402a827b004229ac042801d010608dc22f801b10da10bc06d80d915be06fc099808b007a0a0414f85d90e521cd4bec894c853f3a844c642818cea044cb36805504f600845358085003a020c11b845f003621b401e8ea1050100762e0801d08bd0156010805484f719d4089802114d608dc22f801b098e19d4089966d01b20b2413e41138116044c14f844d0a3e13ec13d84f8853f022c2ac8ea100422e4c23641138226022c2ac842f1d42036c06c8021053e11b425f85bd0b82288c48d8085010614ea13dc0210c1e29ac552827a853f022c28f8559007a3a840108a6b050358ac4c6427b810a09ea089c08b0ab23a84010852508da175cc6d408b9d42008423584730c4a0f2406c8ea1085e11ac2398113089a036c010870104fa099404581790c1e29ac3ed80850eaa246c29941798ed623ba089c6751d4211ac239966d01b200843ed827c8183175cb42403d885e00f202ad7431446117a01ec0db01b203ac0bc803d1d42008413e826501160a042eb88ed0656020c0128113053e520c02a8279018219bc05383f52d090a7e2eb826501160a7c31580a72d0a24141fac6a508d50a7e2eb94a104f1044e13e8265011600f4331811285030a0413e82650116036c06c80eb007a19d4750846d053e113cba1843907e9113e01e827d04ca022c750846d2782020c01280a7041d0b262a4957309f10a0601e80db01b203ac750961105010a7e0108a23089e020c012428180420a7a0bccea101b603640108179085e0a040c1829f88d611cc31282c882f319d475080db01b2026440d842f01d60a041fa815702f20a7a475d02d2086093c81448579bba54ea031d7d300c6215a0eac1d51a6a07345c341d583aa27a245dc8bb11d524e604782d28e1708d418b870a857f0afcb8d47a98d1e1eb4a9a947500165a3c16c85e32d0a54dc0d781a30f5113fe1768938880f101c27f40fb835e03ea472c31b0439103e35c840e88e3519c23846118aca1d3a1c0c8e517d225ac1c0410f8c5e0912086c1d7031604340878610939b30542508c1293970134c994413872a60920aac1d702a9103e207850308250fde905938104b643521c4c6b307ed0e061c48be507022fca1c4c389072a342a1a2c495068a08d24e1ca6b2b4d18460c1861102fd1d263b687750e911d6e3ad86ea93831e7c3a449bf9722572420949af935e354a4b2c965178914d689792d309aa4b32298c0a50a6214d24dec62f0e064eb24dcd34d204e10649b149b59612441c11282b4885310a441849b395fa4fd24b6c96d286926be6a1849b1aad269e12e8fa88a6314c422e42b18b560ac249dc2731275261e20c9160854f261c153498f997a4d5235dc265011503de07b86ba870f0e1c4c746bb814a14b435d4533ab9e519c12387090a6512062cc80dc83a712040e9497f890225fc0e58ae481f706d407d80c2822324d408849a3849e421a4c8c6910c5125fe24081d316d9257e1c0839718c511661df8a4108b2115c18d80c092572b8ca6d8afe8fb301c411787d9028508fe11f90bc874300d47b842a7874226420e9c1d312550a8e15182a691b75b6c58d4893b1062d9a0dbc66f12be06da2b1c8db0ac632b23f3c2ef298508f611e87e71825220e1ab8026814727940518d3490034c5c98784d522911f6e34a93df0be209e2222c27911261fba200c401142502860508a1288431084222462b8b7a2002201c403110506ae0d59736847b1f6c4bf40c1818208f213bc62b04ed265619f8021148925e619f802112f121ee2ec887a8d3f0f4434f48018b6a20022bbc2bf0aed196e20e981c8cb3196432d888c89bf137c8574965994a150c655495da9da1c0466d968e89bf49cc12691de88070d34c1643bd88060ef21cdc34f09bd05be4ca89b512b905b64ce816f02da40c21c3c39b12ca0e1c5ef499f8e2e08d2124c2491461267689592bb02d642424cbd3a12591264e52182028a272b5c571424b9326092c289498f92ca263c660427784ee5ec2141c275050526564d3895c8497095c125907c932741548d2825123ad04b62db86dd025926167f38fd709a23f7a4c0d03f21be135486b497fb03e36924aad42b297e09e20aec15d1a6d031e3a8942f018d0d9e1b38186849325541244977a1e6481426a920a92d345fc9c684d52705))) (q (ReplayFast.packedGroup 6 0x5e62db86da82db17d4c6f413d8eea0b0a08fc66913b5046638098468143117405084568183070c0e281c7153902ae143806d8c4e01b40ed801d0c9901b600e85d72ace12fc08f96850232030431384a9015601b40f686350c12183c53593df0be60b3cc8083ef1456506c591835712ba616ca97978f080a1304ae4838105b6200208fc06d05a5046603680ab0182559c0f682d30bae5a14505835681830304036835105a5030605580c10c92616c13e862703da09ac1ac811880db189cc4385710c925544036827d04d609bc05e83c10f6e12fc0f68635003a182473b860f14d617cc20086a511f2142413498d9023e0d5c1ac829730b6572208fd779116618fc487977d117651eca5c82890f7d02ae313988680db09f403694670ae209bc1e086270bae621c304860f125a2322036c57104fa0f04381806d0f3e23ba036c01d30b654bc3db827d164608e42b8870304d609bc05e83c1097e189c0f686350416063c2eb98870c1239dc0bc860f084e29ac47781b102321a9447c841508021424c178787044651ec25d82890b721efc0b680fd008662340a789c9061e01b4676840b1aa204f46ab406d879620a43eb806d29722ea2036c7652dbe19b40368121023e17444ef80aa861f1f041e598bd10521d8432e881911621bc467f830f172d1f0620589af0f8233ac402c49b19d11f069ee978c8f7f2c8c3e087bf16362f5c5fc813d17f91f0661b8bdd186604f459247bfb0d662f4414865d1032308c590978d17b505b60b6899d213a05a489c47b783ae0074313864da982037225fc627097e559c39387330af61a522f0c79705a5167e3478a2487df1784a0d859e87af3e0c7e5824d1f6100de59b8b3916822c6405c8b2e805b00b401b8f98870703341eb4101a30604042138922820345a48bb838321fa04048c387bf22be1734465887d1f46228441e87bd009e00bc2ee81fd208a033c12a825d00fa44649e987930f6d0e0e3e08101a08a0fbc1c1887d1f461efc8af81011ce245dc06793c10016239489e864d229e094488c8793100a44341328229117d23961c19535065a4f4c3d4825122310fbe43e8fa30f7e457c080841508320fbc8b4438390fa43f47d181010f7e457c8bb88cb0baa246c886804d044e0e0cb9447bf820221f47d18923082a108c8bb9169009e24fc472891b221a411406799330f6a1e9c3df4941885a0b4a49fc87d1f46515c87e822712364432491c1010c1d1f6e04b8029019e0164ba44101924624fc8af87db0d1e461c43e8fa322ee1e4c822910d019e040249fc68f11cb461c822945704b643f23edc68f230e21f47d1893f227a08a488687db11c924fe347918710fa3e8c48d910d044e43f42ee90452c9609748a74923a2321a3c3ed9186923709f41359119208a17dc34a8255230d23ce4c8823691cb1e4c88c48cb883a3e8c43ec87d2e1a43f2456c92127a921f62e087c18f82461a3edc25520891f0612d90448f7f1054a0d842322da5a748b447b7845244323c1c8cb24151b6e36d892280b34f1c3d3804f08ee01641fc4687ad5a009a31fc63f132e4bba31fc63f25c61344962463fa74213349604325a94208dc192462193ea2f122efc28704fa19ac13c45a38bbe04cc2d146078f061db43bd86870c4114d620d8534891b09b413e4277891609dc2464269804209a4597418f8bae00849ef818e88cf23cc910415f82be131a231c49b06e1102e0108a1884d331c4637826918d10abe3b9876b055e23921f6c76b062e0a8a1a5c795069658ea1a0c33913fa0d2c3c641e18bb2181a083c5dd294103fe30794a5004d01fe2e9802d058e08ac0fc4031806201fc9514079819e102a018c341244e0fb47e9804d006246f4113802d00f24aa420d8107254203fc03e87b50f4e5a74952993b0fb503fe1f68fd301fe4aa2083c3ed1fa64aa420d8341244e00c48de80ff07ad01fe1a0922707da3f4c0268031237a089c954807f2542175420e972901ff033c847407f80f2176c2118f6880f318fc89492a90682489c01891bd044e013403f8107006246f403c92b108ce1f6a03cd129020e118c95283d30682489c0268031237a089c01b92a903c2423c067809702d602bc3df87c10f4a1edc07f807888c700c48de84630fb5041e1a09227009a00c48de822722524aa443e807fa54210742ea807f020e552a43ed5f5085a4aba436c68f07dd1f6e847825b25651e5e00e8286865f0cbc1084755809e1064c994643883a31ea31fcfd307db00749f092ae868317dc34a92b30682423a018c1150eaa17741f6908f2e1a3f4c01892b30c7e4a542e686432d4644a2321c13903664aa21f6d70d1fa6423c01892b3009a489c1a0c2550f26496a0f2c01d27c10406026865a812b515c0134031a11e1e5c92d8251253621f434796491fa618fc94a8139006255e404a81e50bc6515c95083cf09b24ac43a28c252552033c20e83ed255e0d0432187b50f721e943e18101015d0d06027804d2546489c27483408ca31d1423386508f2f189c2f1863f2c921e5c94d898328ea1e4ca2b800b004e5a3ca9b96848f2f18fc1bf968d060518fe31f879705d64a6c84782510f52496a3cbd5350c7f18fc08a4755a5424abc39ac42d0ebd18fe175929b211e0974959462b8bba17d4213860c8b8300743d6406180c2242a29dc5d905a258aa1d0c3e11142) (q (ReplayFast.packedGroup 6 0x95428d927305224c1a03dd70d05d6011c03d88af00f6000426e83f1056d01ee1758001006e011c22b84dd00f60b64148823a80f70ab4175800102c605e41c48047073e137403d802b01c2079c97a83d3012e01ac42a8e1102d64bcc23b92f682d7011c17582f305e218ac65b407b8002041417882f305d60004023838902f200ac0b18269196e00dc1cf84dd02d64bf407081e70c564bcc1e8804f25ee033c03d82550f6a49a43d281a9012e4bd21cfc04708ae000417584dd25fd0e2601b949106ea0bac851437589ba000215bc03705d610542f492fb0c564bca0bcc4572e1a05e401b82f305e25244c664179806e5244179970d05d605e4178886082f300dcb86800102f21374a48825d1ef905e6b8682f304ba3e2a0b1c03729220adc0bc82d905d6058c94b42b780020b6417984dd006106a628f8e2282f30b641798031006e115c00092ad0742137494f416384ba422a023c047006e4f12035c7d10f8a042c003806b015d00de01b85dd0bea183401b842305e20bcc175862b196e00dc21182f308ae18ac00082f102c64d24468825d194d058e26e90b904ba4d1a094cfef20461c648104037a8ae1774b86845705d60b640b1839f006e1054c92961b0c1a05e40f987a108e611b420b85530af60dd43874037835204a417882f305d6000422b839f065a09a401b838908e60bc417982eb0002115c134816508da24444c586fd056d0e2609484570a0611cc236961b056f1e040d0403784d2059415b803708e611b4b0d960a856f141446f8a1a84d31c7c0b489d3262500de23988df020a00842a98165006e09a45d88b71173e02e45d24269818209a45b58b6916e653c436a882110f109a61a586d515462e8435998e4835304a422b839f004207c419681792b3e07cc23985530352140c1348bc5006e2ed45df8bc707122ef2134c2b7164e30a455b981104d10ade15b8a9515522ae4558838915650ade15b8bf517fe361c58d42b7adb60d2cc7286d50d6630aa0d4c02103e20cb46048bb718161acc37788b70ffe0adc1174179825207a417882f305b20bac22b85dd073e143c46f86030a1211cc23681790ad606a41ab8de70dc6133c3538578899f17740f488f30b0905e622581790b0904a617882f305b25c342ee8128897f124c4c64129886a586c1ab931112e204a4513439f897e183c2ee94a12e1a0d5c4d88509073d0dd614a8374897f058c2ee970d08ae0bac16c81e9046e29ac30496972942183c21a847330aa163c2a9835712fa25340da9451080203541ba416388ae058c052846c84d3048c3ec4163835e177422b81630b6e16f421c84910cd218220b1d70d0bba115c239846d0a4e06bc0f48a13087216d43068435046e0bacb3682d9279a0d5c3c081af0346058c134899a896325a426d84cf270d12b64fb890709b24e320a8c1510a5a306c9d344a9803a021a23dc6371496223222bc5e30f521eb447680198042006215bcb1d1555001686f862b2189000600080052c921774a2b868f056d109647686a887d70c2ca5a400585e60bc40028001194e515c8ae43a18bba011c21683ea8003000400282f1084a1774bec94a11cee45741d087ac884b0bc400280010d1e1cd48ae40018c5607941788001080f101c20e898680030bc400282f30202174431585dd05d60b6422b8001084a11ec3d6904288f71774a5097d920860e8603686a880030ab400087ad0d1e01b44768019a7be1aa2000c1e5020217441d0883510ba20e444c88330f4e00041ef832d1f42449c8a68e6b22ce45d406781e70d2e013c0d980192942182488585f301ca59e4a04866108f6616cc4a447b824645d47d080cf0ba20e8441a885d08f6053433e8ae688f712c4ae98b1680330cb433c802111be12b425888bd08f6160c0e784730a1214f427183fb0bda59d435e87150e26006222bc62b03ca177430794a5074220cc3d3868f22ce442c7079408884b1a3c8214407924a3e621f7c4150c1d0fb61fd82c189c6582a14ad4670812122448942919c461224a334245883a2282104c0cf228903961e882c081c7515c89f400585e60bc4080863505d60b6415683ed07de44743c99457220244fcb8693c10bba3e4407190330016101c123824506b609948a2869709ae01341e781e70b96033c20e9441036622fc419883d107220343e28899052a0a4400280e5041202bc44681c302e618dc31c87e10eee1af44408a06880f40cc08085b50c1a182401088df228a235406788bc87df0bc412e9457206a097417982f102020b641f78697205d0fbe178825d05b240bc17982f102020fbc26b81e707da1e4c217945704ba172c815904127820134004800b001a1c5c38f8407207e3a7c28f9037207240ec20d85ef084311dc30c869e880f1c7c1d784c7080b1a4453543ef84ba0bc4b868f7087db0bc417583c18c6a21c4129825d20590e361c69208805b00b4879802b1f610c261df83c106124fe21e0c25904b63dea1dfcf73134e3ed21dec3bf0dc60bea1c0c7530eb50c6602787da84f716bc41f800b001a28fa0d8c1cd04f5005e00b81b082f317140bc413d8ed204f218ac5db084104663cf8118861f1dec1f642cf80ba2eca161c6df080d074e4bf858303a501b6010806c84d30efc18c40b7942a02da111c66b062907b63658952838b1cdc21241b180120ef20c7c55912b9) (ReplayFast.packedGroup 6 0x5440e289e28237047c379959702350aee475825504b6439209ed181207e096c87b40bf8576157c05f85db2aa20cfc3cf84cd0c8e1d1c44885950b3617dc75281a706ae515c2ef813d06090af621685948577176c2669551067e157c3cf86470e9e315c448859b0bee283a018c945057a040415d8030857b0af437d44cdaaa20a1a258c14906c102fe2af879f2a2e12c41d587030e8e554405f44b1aaa2157c05f874e885f12c44b48101099a45e208fc42f023d13f621788f289f710bc2d142d1885e0b42269c42f0a7504ce2178132899f10bc27d4061885e018202ac42f00a90436217810c892b10bc3854345885e0d12244c42f12750446217811088f710bc2fe4457885e23ba229c42f129d113621787a2889710bc3734417885e1bb2201c42f123105fe217817e83db10bc0f643f9885e13f21f8c42f10e9071621781c487d710bc4044003885e000a09ec42f02790f56217895287a710bc51d417b885e05ea1e7c42f0c510d0e2178342878310bc4c443b9885e245a1d7c42f12790e8621783ae873f10bc2df4393885e16921c8c42f0b410e26217858086eb10bc2bf435f885e15f2192c42f0af50c662178578862310bc24a40f3885e03ca183c42f11990bee21782fa81d710bc0754235885e08d20dfc42f037d0c0e217891e8467052c11942ff885e1e74380857a85e72afc632849918d10bc6b0d962a831713640c542eb8396556210cc21904f906ee0e681ba85b31dcc3bf42b796ca01c4633427b942e0084273427793424082134c42f12e61cac3f341cf839e070c60941c7838e2d92129c39329ea23fa11fc74307650826183800106050616ace840904ed05ae334959d08a5038e39f8c86800b40cc002914d01c6096c87540e381c645240b581e51f2105ae0c28005229a05ac3c983c082d705ac8759101000e0824114912a841344040268005229a40cc104981c847701a4169408b885e387c1358013055e022a0b5c00502d64532100c8df13b2233a0f5c42f13b5079e213860e8317135c0804185883a45120c0c021064a22ca0bcc5db0bea108c3054169800a45340b490eb02d7096c8194169865600747c88415019a00148a69457227e40cc12a91110f264404026981d0452001c8954005a28a40cc0b4913f0b823e4420e80cf02d200148958f91227e1a3c0bc827d04ca22fc0b541798d1e08a40b5d3df220105a67508f913152108c8a0816928ae40cc8a2868f2836450c18c86950bee27420b4cea1082a3e44436914108364512002d13f02d2001487541698f5a01b4888824d2065058e0b1816923be096c98c416984ae097490d4163a0be438c12c90ae82a310bc3b987750dfe1bf439585d90b0a276ca5285f50a1621ec280844d3092062c3af82fe826f10bc3238c2f0f421c1438086f70896142c360864f126504d6334816d1a2d00160029534825b0e0438e410b8e4a5b7a060c40311262e5a04dc0c13022236a049c46104f501ee0f585bb0cd604b44f04077803a5272028d0ed220607941138f92808f0004100403780024ed2015d91b00ea01dc54f4007822a000601b949101260014023807b000205e4015816301c2079c01b845705d60b6485e805105221e4c998923d07a6025c026800710924d1c31593252d3a4cea049c037082a17a4002804702f25c3422b933b0d0a106c315932480a349ec128823e800b0dd40024047800a000402384dd02c601ec00080050126229c40682bf06be1e142ee80510cf2094c2e584db0d2e079c01b832d013618242f5847a813719e43c88609072217d409a865907aa042a049c2ad0002058c03d80050bba014433c825302f2172c38c802b09b61a5c07081e7006e0cb426a86bd09ba1e44a48860f0c1208dca5084150bd617d408583910136024c30a867b0cba477434f931c8137172c1af86170aed024e08585cb0d2e079c09a96c1101e16a430c809b009e079c09a96c11022211c3d783f92bd6024c23a86d508b63bf4b3e413587721b5cb3e410b87a20f4c04dc09b24e9014603d82530002001402384dd00f605a412e805081374c8c98d81a9263d014615682f105e600040b1807b000a05e42e58719030218ac422802b09b6038419690bb1c36385c858816b009e059438f8151216618640c2810b026e04d402888950c7901461e8869701c2079c40687a500a22234072878501361fa42f68310830b172c34b81e70f9e2034072878507d6419a0c0c25d217105ae03d8005000200dc22b82eb05b20bcc4228719030205ac60c81051719060612e84d282d705ac2b484890ca505ae3a485910b1e15544e089bd13cd05a603d825d20f1054628f85dd006e115c17582d905e60bc40c0818502a206fc1ab859112e214242b389b111be041a035c0211679001603d82f308ae0014871806b04a24a32035c00508ae0bcc01b816b07424d341e7862b26c65c344dc800100f6438c0b481790056058c07081e705d60b64156829126e6025c3c9806b2702495c424969c800b0bac00282d9006e0a441344005808e01ec000817900560bcc13487930476097486a90cb20e61074a20883331460012134c2f300f609a4129807a84d30974843416b806e0bcc0b59491269108ee12e90be82d7115c17982f1194e0bcc03d825d21bd01ee175845705e601ec98c8047260200dc16c82f1215e32dc3159305261a))))) (q (q (q (ReplayFast.packedGroup 6 0x42e03c86790f2d01e68188079221e095489d868f0a460944895407980f23e3c1ef810b21d200c412b912a821701e47c780cf083a0f7c2ee879305a607f487f8027009a0a7c89781850bde09048989467081259b413281610e1a05c43048101064a17443c382450eee06cc41985830f4e1fe41fd8215024e574c08589ae80f30f142199136806300c48878079049e44ea03cc079109a1d142e34031861201e40f8912d0f2643fc113833b064e44ec2eb96851c721d14c6c954b06ca00c219dd12d083a44ca193c25b20610c26034830880f301a403c83098d1e009c89d824f0f26443a03cc5d9225a528489990ff00f240c2174c31914d5059e15686c702ce024408042a98efa333c256429f8bea146201ac035005e00ec7b9424b85521074391422f849601b423242198f2621020f0c42703c1030624e80c0839f0cb445981cf2ef208640f28027085a142a10cc32d039e1a4419e88b32ef2008402d82ad29b209f428682d30a5e10542158ea12b3a239c10c8371093a492c11292068433239c10c849d0b85086699b954b240d085e01086050bb60fd20e7c5f70d220cb419e88b30d16008404c81cf0c1a24e410b86e32f4208d4a278e870a1d085e010850b1271073e3c9868f039e0794b8691a8839f18142fb8691065a22cc3458021067e0b4c21381cf0dc60a7c4d941cf8d22073c0ec859b0ac261b20e7c32d0377142416941b185a610b40134133876e0a1a04cc32d116661b419e856507520264c7c81330362198caeb93a9031a5efc193821905d20a1c32286108267560c09981928363002400982170cbd066e3ce9239026650720cbc2890961028e60b8197033600845568b1f0396028c6078bb900e254f43eb88292c6a2fc20cdcc15032e305c0518c0f0daa25bc45b882f17e2065c2c68b1e832f14dc60b40a3982e2fc4051834d163d028e60b80a31802065c6098bf1318e201c4e680211559065e60b8bf10f2a066c5ec86e30262028c6008b1f039a0d341e58829104a1f5c3fd881d036200843d08aad00e6043ca398499032e303433482350dea2ee4116820517221eac1448be30ca60d820d8c0a30c1d066e0518b1f182e1b5c600833b033630544b788b7105e16345f8419b982e066c3ca8bf08337305c01084bd1559028e60b819b155a06c46098bf1163e0d34374819529b6127460a8c0d07fe345c05181bb17b1028e1ff86690dc6379c3d880a30a561e7411a41bb83362ab40d88c1317e2305c58f8e79105222c41a694db02420d8c26d99088363066c60b8bf12db61e5458f834d079620a43eb81cf03625e4c0dd8bd8836306c406d972a8363066c5f88c17163e0d343ca81cf03625e8c0d296db079620a43fd8bb90d1e2364117822d03e2081401383570dc6250c18441cf83362c7c5568071177106c65f8819b182e2c7c1a68aad01b63034b2e8c148337008460a8b1f0336073c3b68863036228420e7cbb9033600840e28a1110c61dd432b8c17163e304c0e78c150f220d3c2ab85890a7a2fc429c98dd0d5e62f431a87468aaf2c7c60b888b105e39e45f8419b982e008460a8791163e155c609973f111620bc0cd8bb88aaf2c7c0108c150363140c7428c1903622fc229cc1cd069a61ac416888718262794a6941b1839a305c1a6986b105222c435987671771066e0d88bf0825b1e2c0cd88b1025a1bac462876130c1066e3c5889d1186066a29bcb1f069e2ee2297d70d05a512e67c48f7304b23dea24ac2d70aad0e7e87b84dd24290b9e2e987f285c708d433f83d28593608c37841b78b7a06da154d33d264e106c80242a583da0f541d0853909d614ba008c67f0a6e12e4008429f8cfe08d20a8c1510d8d0a0e16e835884eb1a8417195a681971a8417186c8810f021c1d3967f0d420ea43a182c9034e2d6c154801b019609d4a3382a50af60c842ef42758d4207bca6b96f30bca192a065c0870d420ea41d382a9054a005400d87370e560a7cb558317092a01542ef827501960a0a14fc0870d420ea43a19587010e0e9c35083a90e860aa400696830e6e1a84154801b03de0a7c12387710d11021e2ec8086819719a406540878d425bdc36482e7010e0a5c459839c810f1a84143879d0b021b2417381ef0b761ca411a96f70aca0e7c04382ab0f3a1ca411a86e32a2e142413f4087801a00544298087004d0e7e19085ff044200541cf458186ce59fc0c6421984320ca2099c4530e820264099457f80420cfc2dd426f84de600a2bec7270e6604cc22b457b8e6e1cac11a4579aa2e143a2b8c48906ad12b64fb84ad031645fa286c50d127114ee2ec83890b0914b6192860c80ff1fdc03f452787221134a4784eb0a4208d2282c035288113eec92961b013258ac2ec95a70cee0b42198c021319e00841a4833116b109a63f3873704d11336b9c91ee80b3025c02c44bb884e10b40b58433004d0d460008350876f075c182c01d09010af601284bb1111071628195c2823f3b840e2811f0e8609fa0e2c64708a5047e2ed811f08463b8415e82ef13861a2c0e242bd88de5bdc09b41c5938605463ce81ea826f0a54107411f9dc2176c08f99250c1a183c1db86670be61e741688507046a1cac107946708dd047e3a0809909f5046e1b28494817f157c3cf82bd0f3e157c266859b034a068c05f85950c8e176caa8833f2aca11bc005811b026e) (ReplayFast.packedGroup 6 0x2245e2959f191502260b28c8b0112026663980990b06034c2a78cb3017e2f12069c099178a15342c180d301b232bc04c8bc50392035c44594d281af20bcb878c7281a7322c0108acd01322f1405681c90b06035c64a849d01a61f24442813312ca161a099c021159a02645e280ad01ae325406987c91056191c3ce87010ab21d341bf875718e5035e0108acd01322f140568c7304fa08cca918ca4813325ec0998caf00422b3404c84a3093a322c63f8c952b4a04fc65985650c8e1e7413e83670caa0c6430280d6827f04cc6578c8b027e31ca04cc133195e31cc04c8cb3027e322a099c679026504fe2c1854b027e051a04cc583076e0a1c0a48ca518e614fc04c8c8a82930edc639828703360dfcc324089811232aa0a3c1472b3e02220a3d5a9195504fe04c839719650266655813f0292234c04c814682930dfc323879d00422b344bd84a318fe19543a68565028f0e545e2413fa92632aa06bc4290ede1b843a840bf8732524a044cbc5167e041404481470292052c6308ca50e1a154cab481a518e602fc65981672fe6054c19688b32f420a5c1918219027d02fe2a980be81132f1459f80d7194a154c6398089196602fe32380bf08e5035e06b8cb3025b02fc0f940d7978a2cfc06b8c72816702cc6598bc5025a02cc0b9c01d0a2904b659f8caf18e61e3c566953b191604b406b8ca4825b154cb6888591929035e0a58088816732cc6398bc5073232ac2a79492811b06cc5698c3e811354ec1cc9599066900460088089171a1acc5c54011971602245c68011171218ec5b2986d072e04b2044c08916ea2d940088b89011a2e1cabb94b90132028a046d517011a14f44ac8011171202245ba8b6501461e6454f84a50056035a046cb6500222e24a8b80a32e1e20b41ca808916ea023454f84a5015a0662046d517014602340a5874b170902365b280111712545c051970f105a1f941ca81c71b6a05cc5a380fd241e2d940088b892a2e028cb878825103a20a445883950f3e06540598959171602345a986e3046a0ee437a87030412065c5af40b38f3e022428595c2811300445c48b6502ea545c3cf80a32e1e20a4416886f0fca208c11681db003a07143a5859b17062e1429e80b3011223045a38b5316be54bcbc7422d80222e247018a9e82eb00445c4817516c906565b28011171208b40bacb872972028c04c819502ea2a7a116d51701462d940e38b8b0d5e6374599417596ca545c5c5847d170e00445c48b8102ea2cca0efc06d0f59021eabe8021010e2762008c1df16ca2e1c3cd8b3300422a7c5c5986d16f220b444383dd16ea0044bfb8b8080232d945998021153e2e1c5c58b79105222c4c36891d0c061814347822d31ca536c00886af0a7a2242116cb8b0f3a00465c38b65123a0b24a6d86d50a7a56cc3f58b8302ae00420efcb3300422a7c5b281d1171661b43ca81df170a08b4144850306020d2a144c7a13286536429e8241014508b65b2986d03be008454f81d1171658d4291827c83bf008454f81d1171658d441687cb105222c43fd8b330f42077c5ba802b09ca08b45c082050cd22c2c051834b011a1b3c36a8b53046a502c5c18b910e022d7c14488571719077e0108a9f03a22e2cb1a8827115220a44588b0b01460e544ea8b830a06650c356853d171a077c35983808a4720b43e588290ff62ccc0108a9f16ea00ac272822d170208144c9451983b2028a25cc04f2ba912460be95f4877f0634248425789720efc12d82571fe514369f79484871b10cc0d842d5871a0b5412c958489cf174c2e79380807f00fc16944bd9a6e129457144b1a1c2093494444418c061102254c68b0a75030e061803b006642d2061c86723c900d601a86991f5600a482740a58186009405293c8813f009c7eb868f1fca3f7404f87b31d2e3f6c7ec851b1ef1029605281be89230924051414d82460532245c9371a2e139a23ec01d2d95115e00683a0883b50bc2fd8490883708241ac4041808212a2122c44708f9017e7c385b7048a3a7c02f844a87ff13a42138e9f002a586ca3b43fb885a57d48e68529017e143a1e4c5f504890da62ee94ea86c706347f880a286c326cc35b9778864f0084193433b8a1e08ea193c7390e5a115a18ac6c72f56040211dc52f280608ec2e08fe08613005448542bb8cfe0fc2125c5db0eb10916213974c82fb3a844a0417782ee05f40df42418296280a01cc03b007100aec8d802b07922cca11fc24b30890856a28832483fb0aec47590fb049a445a0d9ca991575043e6458b33021e319a0c7c23506d20e4a0b8d01108ee4032093d59d12ad042e4af8c5a815f3d4424540ab8ff22034b1494e0812f0bbc11f4079815a1c7a02cc46d014500c6899903100b23e3c0188ea12259016602c913b00f2096c87440798062515c896405980b2033c0348031225a2504347941b2262025ca2b90e90bb600a43ea90ff009a089cc9987b90f8609340578257221e44ac0368e392d0a063c32880bf15de44e42a18af080b300c4896945721d21a3c20d9137225e0c54126910f00da38dca894031806244ec03c86792062148c89582510156443a018c10b1f1e10742e688a110661e9c03c86350cf20f7c01890e927821774297800920620a7c12a912f221e016470f8185226243fc50e940901aa138c28440319f1e0f7c01882592255)) (q (ReplayFast.packedGroup 6 0x105496f933b000e335490491752e1220f43fb80bf0d161a44b5c800724124c2c165954b05aa022c92640bf800e48242ec94a104d2493498582cb1b61027e9ea926104aa4262031c0bf05a604fc04f806307f611ca031c13f0d221a2c03183eb02fa0c1a04fc491013d04fe535962b017e0b4c73b82c908e61764a508fb90c1e1054a0f85f302ce3f64bec8fdd1fca15ec7bc8363037a09542218fdb05223f1205fc68f010f114c4264063813e0b22001c415000617dc34791cd000617dc0108415059e018c9ec975d307224e2031c79d00061054a5285db0d1664942fb802100c604b4239846d0dee1ecc04383b9017e180422f801327e208841599354817f0a8c0b583151061021e0018415294a176c23687b3010d023e009831280c7023c03181be810f1774107406380061054c92879d294a176c345808f017e22e42ee8021010e08d438080630d6e0f4c9f8854080c71054a5285db0bba018a043c003010e1054345879d011e02fc010827d0ee6315c09f848903ba164449c413f882a52942ed961b324a17dca41890b276610a43729355002613ac2c8845b031102fe3ce87030a0e0c944ec879306fa0c8418480be811f000c20a94a50bb61a2c2ee9925011e27640cc836b2d9e1adc031408f8f3a000c20a94a50bb61a2c2ee992512ea023c151816b0ea220c4a9c86e302e9023e20a860100c5021e00185f7082a6494a5294ab010e22e42ed85dd004210540478540823f08cc7d540af83ca165c01340038006008420a80af025a143c1fa8ea105a502be20a800301430084afa83f48007105408f95f500421054047868f082a000c05093550bea565413f40a1800604fc08f868b0f3a105405083b90e6214b42ed80af0aba063401182ed165a0d543718132831b1e7420a87310a5a176c4c685550d1600843ce84150e6214b42ed83b90be6147c0c683d531be258c58a9170831b105401084f3091645c2057c68b0f3a105408f813f00060284398852d0bb60ee4b0d8865015e1b8c1ab40af804210544c684c9002a258c09940a1abea21942564003823e57dc05784150042023c00188af027e1a3c4ec811f0af2194a001c0a1004210542bc8915082a1a3c010813f015e047c3ce868113b215e431583c90bea023c7ae8003081e264c15c85408007008420a8049067e0d641ab82090532000c0d7836f0bbd02be20a8359092a142a050c13f023e1054c92961b0d1e1e743a38c570e9e1c040c688650d16008420a82a906fe1054047832d067e08fc05085dd040209ec0fb848a81430dfc19684152c960284057827b040327bc18788fa831b166c5078356827f047c20a868b00420cfcc92961b0d1e1e7409f85d90a7614b417f85f50e560284057835905ba0bd40c683e700b2092413d85170b29047e345868f04021e7420a85db0a5a1c043b98047025a63ec25a800d0742143c08f827f077210ba100c021082a023c347846d00421a2c09684730ab20cd42248415060e649419385f51c16205410082471306082a193c415064d0cd620a992508be004c9f89459064f143c9aa4325874a276218ac6e32a710c3e26e8406860f1d0c27d4005820a0012181d0d511fa4152157c2350ae20aba180c4d120250b663478019050d0b460f6852b2d61006600c81090ce502ce059802114710a3e388831484a71a44254421b87265aac00d94850bbd0736228856c80bb086c02e841c838f0b242ec96f7004d0716290831882af2c6c3b18b1880d70a1c638806b05a232a404481c72a2e32c40ab8c4704a601a428a415785b231541688ca9038e055c62f97e10ed25f34644415785b231541688ca90112071ca8b8cb10d6601ac21f81db039a25e437c8385051e17e436a85451936322465181310a3a055c18381c485b30b446548089038e545c65886b300d610fc0e68930838f0b446548089038e554464442d1876e52e45e142c98bb2133c51042a3a85e05aa144d48b05a5057e338825b134503ce0df80f302bd08ce7c684dd1f6d07aec3680a882130a8c1ac810882df104c5084109851208cc19382a30c3a02441448233064e256430e8b2300da0074a97946b05460e1c0108635000a05bc39981eb2db215d4084416f84660a24036801d2a5e51ac15183270c3a0e1c002811509be136c0b74233803a250414482d100da0074a9799130e761cbc1928741054608cc19385d705921df431297c085a30a241518233064e007447083aa859311ac2cf42a38512483c00cc06d00310a260108b92846700742c5419383260c9c292422d838607f426c88aa83e754ecbb2953283df548c13e41e18752237a0e4c8b306ae08ea0e3c02100d631c45e198071961044611b849681db0b6c076830f022107161af89d68387207c258824f04b6420a0d9cd810a7e35ea0cdc5bd13320f3a0cccc570a0d038633587ee8157038418680aa832f1774003945701fd065603982eb1096107a0c7c76905b103960f180e482eb0f3c29840d98b560362043c3a7010d00fe000803e82cf17d40f0414b800e14ba0a4c1c3038d005e00a8016822307bc0884147aa8a116209fc5d905a104360869720826710544c740d98b6e100206bc47b0605030654d80c111ed034e19e88b3052e0c8a05fc2a30642063a059c47918ed026674e9539004d022604c8cab191602241439551076e02ca044c0991956) (q (ReplayFast.packedGroup 6 0x1374c4f90ee81bf47ecb4e9202813b062c06f9219013a47ea06fc4dd21f243bc04ec51f0bde57ac27184c109261a8c174401b81f2105414181e5023e013416c896d056a078c8f791eb23da0ffc00791e1012a17bc04e823714d60a5427195eb1092210c40988510532068428f8a29209e037c00d86232366095422f8c6d233e0d6c0934299a3c6186423b8421087a1a5c2889849236502768f085ef012a0b648f6841503c6081434586910722110404e84eb052b1314b0591b323c60a2e34b8420813b0c6427e862f013903e614181e5023e013416c896d056a078c07c91ef23d647b41ff860f23c2586c04a81ab07a217bc28584e309d657ac18c8849108e14844099849098e188c8d980df18da1a5c1ad87ed0842186c8f19467233d03e614181e5023e0b6415a818b007203e490d921907fe13348fd961b241651042f788330f4e5a74af582c1240503e614181e50072047c02682d912da0ad40f184dd21f243ec1ff860f21de0a2cb0d81ab21e617bc07c944121ce20cc34b87a7084257ac16090f08517062c14a828b24310a5687c828b8d161a440e2c3d5074213ac0e24283873e47a2112c2251f8509a64da860f14d609a414188b3050b08ec21989c8850726d413488b3006213741294269aef21314a07947684a708ec33684331fcd0926018801d139213743494247812a132c26b818b26f23e1c11f4165813e4352016c011004261b40b281052fe600b43fe88e31b2e14f44ac416582920f0c4168887105222c40b282470f365cccbcb89270a7a0924c818d9729fe3642124c53d1b5253fcb4542479b42364c6d18799320508e611c80548487004408280a2846718ec656421babde0822109c70f068a0db41044201813e25b20fbd5172b621c3a0fad8791942096c6e741df896a02520eac5db2949071e2ed860c837b00dc7c14117812a515c04a8ea1012a045c16c846520aa0b6490485db04aa46943c981bd0d22481c21681998a1a14b208bc2d904fa066408b411b86220b5c1b2821b0235045e926825b022d06f673b901483330b640c6c26b2fa506267cc8175a1e6089c882416784864b7a04ac167267602548f2825b2169059e0b381df24ed059e0b382d92675059e04a824f23c902560b38189031a4a740ba80cd02ce001c95f85e7267a025491b830d0f0a20443dd96212e1a3fea04ac095020d06360dc816683135a548aa4175812a0a1a0b3d0b525ee02540b3933b050e01b4128927682cf097497b4095800e1a3c99d90b504aa49dc3c9970d0129053655f877918c900de0a6803728ae00040fd8ffb2a62044a0a8c4dd2035053616c80232dc903fe8cc866c81f718c41ed40d9886a183a04fc0d9000a008434786910d160cfc1c480fb0882027c07f846d0c62052c8d4413f86e231a207fc005010e61b411d409f813e03ee0108087000a24e207ac33100d5036600280870bc1032e7c68f7104b63e8205fc3c505a502be00282d2813f021c0be408b81f65032043c00705b25ae413f800587f6001404582c9010e11ca045c0af01160cfc0028603013e15f4303868d0c8214ea04fc0af0c06022c19f809f0b7a094a04fc0af0c060fec04f81e5000a176467784690d86157c3c981b1038e040a057c1e50bb20fec07f91cd000a027cc92860f01160cfc2f8961b09a60b6405780f505de1c6c1b9829508d102be2f885f30a0e11c204fc0af011602fca0f8a210be6027a05fc0af017e1a2c34883eb01160cfc30182530d1e1bfc00280cb077a04b428440cb83ca009c00283af00123a8c45981f50e8611ca05fc68b0d220fac045833f0c06094c17d868f0dfe176400281512dee0bbcac1855f055e040a057c00505e20b641838472813f0cfc14386550631022e01080051cee183c164810908e50016002860f000a473415885f701160b7428b408b800a47342fb80ae805f259c80c402d9b4e36540a68d38800b61b4017802d084e1764357800500425f64729809f07990016002843300c600bc357801103aa022c03882b730de0222045cb0330de2b8a017c08b005e001421984150a06256405f408b805e00140168433082a1abc29e82c9004212ec0458503017f545c008986d03d6028c031810500e222d2045c02106720d04045402f944219e430189952c5a094a002c02f000a288204fc1d530de6092002c02f04d20b242ec94a119aa0b6400282830205001600895172b02028c3298004805f1b64b3d8cd505b20cb40168433084e10b420a86af0cf2008434586910c0614ec1c48613005e0fac3888655013e11542818011055e028c9c980a9020a014445a889b00e23e8204fc53d00420cb433a8339011724acc7289fc805f0b6434586030db21a4429d959705de17641a1958305f500b6017802d2872179c1df82c92cf612ea016c427005e56742cf85d90db2027c045802d2fb2394c142402d805a12ea04fc6d9005e10cc2ec832d09765284a0f98890be6036404481b50652341a017d86d0b3e10cc213842d082a176404580bf00c64afc965802f0b9a0f8404f8833107a4b543fb861912124adc065928f0bce04fc3c9869c827f471c3fc922b311a03941098db0817f1b640168cd5059209a41df402d885a19e434586910c0614ec309967b005a4794acb82ef04b24bda016c5cd19aa10cc20a802d07c220dc44b828b0e220faa045c433085a) (ReplayFast.packedGroup 6 0x34caf8415787be045c002842d0042176c3ea9457058a04040ab842d28ae00842ed87d5000a0f7c08b80cd02f6493c02687f309ce01b43c1417b819a174c3f9804b009a477426a81759d3e4922080c01d019a3e648799105020201341734165a8ae00840a6815302ea43cc093824d222601b40b241758272055e16c802102ae049a0b8c02f003a008409396e704b65f420b2d0f304b645d20abc01d2dc900be00e802e82a70f7c0be81de829b0cac00e8fdd02fa025416984272596013c04f810925be105497080cd303a0534af784dd006105360a6869c822700841f74093803a044c04994572dcd044e049945700da0f5a049c01d012a054c0898fed02ae406412e809282af01b47e582510125044e156954b1f620be417b811282a7007419e81bd1fb905363c9801d311904760e7811d0475047e6d28d8f2fee2c1208dc68f235211b413f83a328cd043e251803681cb09ec01b40bb8502046cc36811b0176043c010959f29161a3c0f2809f2e1a039406a88d11155046e0f2823a821f10c414040bb897610ac2ce81a7281900ce0918d94805300cc0148fb0815313748794073a4124e04926838a806f09f405d8073006e10b43478900810b4dec12d9206806f1a3c0398415013e00dc46f808508661e74010866b012a5f4c1fb826b04da13741c68865023606248798e132a95021601b868f0f3a01cc3018021067e027c302889111be45c44328183051101a62d3846c806f01cc03484272b3a10cc049868f006e039404a809f082a5f4c23283f7010a5b9413580d509ba0d641768175015101a601b869129b2024c347807301ca1a44302860300420cfcbe98465010a09ac1d983b104460d5a01bc0370d22027c039866b0d1e0084be9846504d609b40d888650236040c8b840378d1e024c034803701ca0212039c69100e60a0434797d308ca09ac01385db033101ce3478073022e027c049826308ca00dc1fb826b10ca13740ba40738042024c039810f0d36567c63b410f8d1e01cc3d08003021e008404986c5013e098c232835707622194c92826d130608e42f9831d038e06fc239859122e1043e010959f021e2b0a039c0890042024c01b8073065a0084c63814c80e72b2463e80731675021604292de8177001c34785dd28ae1a1c3c980930176039601081cf00b602b4061c15705261882049c16502f6054c7c186af01ca4154061809307be137426b87df219e40ec868969b213205c408f417b824e1a3c0728464824f049c8674171883212e2093c1e701ca415406190c10c1e1054002843321aa3e0c02795d502e24262072c165012657bc09340c3a19e0394af780c281cb40ec06181e51f0604e400390988187024c07290550baa0f7c061817b21320d3c1a381f90fea20ecb84809307be05ec84c90cf082a054c7c1813908320014b0d903b21823e1c3ef417b810e05c616c817110ca1192072c0e502a7079486740e59f0603940a9909920aa08ac044415381ca41547c190cf000a05ec0a982ad06060224113939f20d9054e16c815305da11920bdd0cf000a05c686a8093024f137481d40e5800e3e0c84c81392bde40ea049d0cf000a42d4049873520a9024e86a90b50126433475284d52075024e85a90d5022e3a942168ea131f640ec7c1800d10ee1fc43fc8093098a612435584eb03aa071c83685eb0be2538418582ab09b6502c868858f0a1d024e21698fb00123a7c860880d1d4a40ec2e9908d05b21a5c3c290d309b60c2c8688093218e1864072890b20d9047e02f90c081f3154c23740df82d6183a06cd01f019e1c7a04ec39530c901be284823a80cb2aac5708af703e62bba02ed59d00b9014e8b2935f09aa4d62028c6910632181415d4039877205ec2b5401b8046006c92a805100a651bc4858273002a00e43b587730ae100e62fb898d06ee00e4202947680a712b418d9311097e0c6406c405180ca387c14182d92842093c4fc825b20f100e64c684ad072208d429084f88037006c1138039013a01440118ffe80a30b644b6822703c608140f28051089e23a480183ff09b63fdc80080950bde014c037860f14d6105406f84eb04b210347f440df898a582c7e8828b1ff101be11383ff1fee17bc1e880952006078c34586910722037c26284c12c163f442888ff90d2e186423b806e81bf089c345869107220ffc7fb80530bde078c10284e309d60c6429098491fa21a5c06f835b01f2513c10a870f0c1a18b420a84211ff103e639882591fd1037e1e88577057e186c30c881108ce3fe4423966d08ea0ff204ec039040a2c2411d85c704d2092414289c90d161a444b181c48073006c11382050072105404e83c51f3902760f2844f07fe015e187823e807300e400d805705b200ec0c58227040a037c07c81e50c1e113c5358427013903e63cb8f9c81bf089c345869101be008c7ce40df85b200ec0c58227040a0794227839107fe027604e84dd1f423e7c7ca94410bde014c481883308ee1e9c1f68f96813b00ec8069027204a17bc0299441120620cc0b887a707d9015e01c801b040a00c4584823b04d2092426e83ff004e1a2c348825325a6258c0f6890308ee4b6a01cc01b044e45c40f281128037081415a828303ca047c07c8415003600e402b81888073079401c82d901be510441987a707fe027206fd0fb09ba486a04ec09d01be)))) (q (q (ReplayFast.packedGroup 6 0xcb44394031805a006400788c702e62c8c010806b065a08cc6378cad08761d742b18592801f00d400c8021001e00c411b81730d6a0d6402782d7020500d600c8021001e0b6473b8031010e00b4455807d006a13740fe4031800e0062007c019000e003c01885db00320074c2d802106b20d5c08882d7009d00d616c9691041d00c600c8087005a00c401a9691054e0d4a018c031003100d600c82ed009d00c6043832d003500b60168031006a0062016c03d003a54bcc2d817300320b64014802106fe09f44a383ab017a28bc17782d70076519c3c98751009a1cf41ab84950222176c0348059005a6092026c01d30b6006416c8c57312900ee00c827d007a0eac17782ed017a251c010827906ae0c6c1dc803b032212b201dc01904fa02f413c803b05da0b64125822c807b0074a97820b003100d6000805680630d6400c402f8212108cc98818503850066018801d05a60014017803b0bba5a8c0aa832b084e19d40be801902e600a404e8153010611b42398cd301ce2432018c02f0076006424f801d05a600bc2ee827d0656109c33a96a302fa0064018846d08e629340264031805e00ec2ee801d2d460554018402f8656007416984270cea0cac0be8019003a02dc3448793005e02bc4908094805f0cac20a801902fa007401a82d3000a25b401e83e1107a1ef401789c7084e00a4066865b015661da05bc0b7013b05cc04e40b782e602da017c01d05a6001400c832b02fa25b47e0802e816f00a401088e708c610fa057c01d05a6109c0be841502e600a40108035040209f4ace80830d1200f41dd93d507c23f040a7883304b61e9c8c5812523850276010806b00520224473849b013a2cd2055c01d019a02ac12d8fe5139648c2055c01d019a3e9c4e5918a81530dc42e14031848600c204ec34d027d00be00e88f1005d025604a89c909a2027c4058984812b027c04a8fe7044a3eda04ad23301fd024e04a80931f52027c10d8114812b024c7d482e5013e218404994571f51024e16c81f104ad0216010833f0ca901f6338815f0e4101ce38697e080db2bdc0e8820d079620a43eb8d6700da01f40398c0a80fb00dc010959f03de217a039c20d19022dfc0388105028101b60e8820d079620b44438d831af601b46c085891af606cc036cd672b3e302c2a38d672b3e0904605404f809e01cc03680210bae1092039c057009e0e7400e82d30902076c0ac405786ae007424081db30b6013ca97837905b204340148021041e09bca33826100ae11b402c9825173605bc0168b9105b604140b4405785b239dc13f404f809e0084a50404f8bae16b4025c6b5041d00ee02594b500960d4408a830503ae012c01d82d900420bdc90783a528ae1aa4a33846d00b233e400881050061012e003801d00ae00744db8115003a0b7c9fa81ba80770074025985b2a5e00ec16f859901ba075c1d8804f12960864191404f803a166406e81c1136e013c010837f03e201cc29e827d0c6623dc1f994d329262204401807d106208c412f863b01e901f647b802900420ccc2058331066e2012039c04f05b2515c2398cf880af069c240404f8096177416c8029003a00841bf827d2d2a515c1698481071e0a7c0eb959d07620134236856f304a53b4494823d28764bb2026c021003a0b4c2ee829f2b3a4f0400580bd28ae027c07380fb08b602dc584404b800200ee00e83ac805f4b1c00e80cd1fca5d4c9184029805e001c01d802f010e482c0148117045e21940544029805e021c13e82d90076012c904920b0b965f4c1359193022600ec00e804b1f6201341328021024e00a4066804f00fa1ed43fc821102f247ca027c2d90076012c00e8fb1019a0254ba9818d2325012e003802e8077008401d8e77024e0b640f880848077025401d802f003a0b6404384e703e2008408983e1107a1fdc093824d0096013c176825b25021e4c039404f86b200ba025c1f1045d00be0258021009e0eec2fb9897005d013e025802107760424017c02f2fa5012e0558095009e027402b801d05a605340258fbd0126405c057901b058e36c43f887f901a60cbc80340d3803a017c18040af803a02ba049c04b013a024c00e82d3000a007416980ab01a5012e089804a81a7105400e80210906091a025c0ab012a013c2ea809d003a0b4c0a680cd01a6001492782c7280e1344025817523b9034e05580950706013e00e80ab012a00bc1698005241617447d8809d019a29441ff81ab23e6013cb94409d805e007416c988d02ce027470f9520813b0edc35c805780ae61b40a6405780ae00bc04e814d02e2554400e82d30212143a02bc84d029a02740b8802f813a02ac04a814d003a008402b80d30bba0b4caf7829f000a00bc0938505107a1ef4073810102720542080c0ab012a053400e80cd1f32458488282290ea9039e010810681a7039c0a680d302a5015e0558095003a008404f95ef0bba0b4c14f805681cf042401098e1319102760808157076e0274055809f2bde039c4f84157813a05340808153813e064c00e985b0bba008445994a110b5040604e80d383d205342ee81b9030102761db801d004209f41c7809d05b262341dd97d2813b2c64597809d167502ae00e82d302ca176c0a983df022e053400e8021019a10b400287d528ae0b1408081571f62464cb1087b5015646e4c2d887f12ee) (q (ReplayFast.packedGroup 6 0x840e5807f02861f4c40b80a50476140c69283c51a7223d4ade8d37040a03862488026814b008469a80e901c20292074c0eb01d234d2075c15d014903a6010810f1a4903864978017022901ae035809481bb1e4404888a5116e1a0a048c7cd0fba0bac0ce947280d701ac663959f025a0244b6c828f19a101ae66580dd198a00dc035849d094e332400b8ccc81bb041c01b40d3827200da03bc0771155033634780f881930f140cb40c1802e04d205bc68f11bd02b63478324814b00dc04a4063810e018a04ec2d916f5022e16c891081130b644d6407f856e008203bc1fd09ba01f2032c16d26a9017685c88a323d100e69d9805c80331a3c3018019085a10cc013803900820874110800904d64f043444041884e181430180408073006428184270c0a180c00b8039008326cc371807e8073030401b4019802e00dc16980bb08564c44060823a802f01041ac8357002e001c302860300ee019433480193286067c3d0859d034e12ac01c86dd078202dc1d840398d1e055c01c81cc803301041ab80770116451c3028089015e021c30180650cd200644c6408981161a3c03b8041010e0d5c8a3800700ca0d6400b832d0b7a00e4256853d0ade12fc00d81272fc2022408588d70d7e321a00bc6050c0619a400b879d013a034c11a827d11ba1d4406480fa811701dc347804106ae001c1ac808711b250340b58d17035e069c0da829b0b3a055c01c84510116159c0f085688117061c3d88664808301dc045868f0cd208ecc368473002e0104169408b82fa19a403b860505a610ac68b809f0d220334032808b09ea054c0d0408b87aa263203bc68f005e12ea036c68f00d90196348868f0cd201b400b80650cd257bc03686050c06005c03b82d301da022c46c81371a2d022e33486050c0601b400b807705a603b4af784350116002c13e83570ea20294148814f11ba080a052c66901ba02dca33820e811719a4036801700ee0b4c302860304fa1d4404581ad01d256b417e80e0811719a400b827d01921d4430286032bde022c0d182fd041d022e07580a480cb219403b82d2807318140ab8155088e2364236402f800a1814301806d005e0d6401c850900ca13ac104984900ff02ac18c403986b200bc002832d00da140c262820906fe00e43d084b30c061a2c00c83f10d9e3a1c04d801101462814698974f1b29019601c835905ae0dfc0178427065a00dc2848103024a13ac0b580bd01fe1e541e38829105a22c444386ef0d660c640428064807300bc345807f007209f203fc005085a1e84281959f072213040ab81191976081a01cc68b06ae0d6416b802f085a18143018509020613ac0988319015609c401c8472805f0d64002842d03ca01b480f868b06ae01b400081e5085a0124213800531961e8403f82d70116379c3028603082a09f4056801103d601c4017802d0ffa0082056c7a1025a567c06a83b1088a0c6c05b407f800208241e0831702ae08d4317820e80db001475281e5009610543018605084e01b40fd835906ae0bb416d88df0d221a2c08f98cb02c6095c09b846d002207ac038810080db1a4402586030c0a0794752802700da01fc05681cf084e047c089406d80da15fa08fc0ef0a4e0542089cde7043a09acaf78688815b073c20a81e51d4a03f400285090f42567c743801103d6593c0898071130901fe02581e51d4a009c3018415000a047c3d085030d72087c335826b089a57bc4b686890186016c056807d003e22ac45084d1107a01fc82b411f83ca3a94013804b084e180c04186910a121ae410f82210cd609c420b404b80960d6416d83570a16143c28b81310bee0b3c08f817f19c5047e025835905b6145c0fd82ed0d72387c107406d93c219ac03d831f2f7e581c10f404b83ca3a9401385f7324a142c287804b0f42206c04896071d0e567c110845d06c1012e02585f705c24fd4485975d129205dc35c404b8bee18342ee99250095003e007806c80cb003c08f4051801e019200cc01900a1022e00c808a811b003c046415f801e12f20aec00f0a65030600780c081e700640794159801e122a0abc0190881055600c8244814b00640524153803206da0a8c0190549038e00780e2829f0064171414d80320af20a0c00f05e504fe00c818e8137003c04d4139801e0d02093c00f1255049600781d2822f003c3834115801e144a089c00f11690446007815c821b0064337410980320fe2083c00f113d040600788bc81ff003c19c40f5801e1e32015c00f0055016e007805a81cf006411140dd80321b82069c019129903360078a0c817b003c4fe40b7803224d2057c019120902ae00c867e813b00642d94095801e0a1a041c00f03b901ae0078ad0804b00640124057801e2b0a027c00f15c101360078af6807b003c577403b801e2ba201ac00f15d900c60078ada805f003c581402d801e2bea014c00f155500860078ae2803b0a3400cc6bb04f9003e00e82cd02e6006416c801d004254bc016800f00d62c8c4638007006200bc01a863b0052083c4b086f512a100d600c832d29b631d2017c00f005a05cc2b1402980320084007806b0c7600a4018849b005a231c0b98b23065a00bc2b98c68805f007400c800f00420eec01a802900d600c4250832b04fa099400382d9019a56740178427268e408445f9252806b0064007802d02e6) (ReplayFast.packedGroup 6 0x7543d540158a16007c00e8ad50029007ec9280030d1e17cc371801b038e02c4485401d80061a3c025850b025a0bc400783c5006e0c6400a8011026213b41ab85350085006e371810d06ae085a00ac68b324a000c3d0868f0632004428082d108da033422b98fa8023000c34788d9011e5162007c003006e567c096800f041a00445be8d2b2fe63022008c20d0f1200445b1804f17de050435980712f510046106809b00bd003e6c18d2d0f2a003a004c04f0052013401e80b9006900169f585491105000e002801b000600540cf8009000e1a3c00880a3020a04f2004c003000a006c00a859d034e06941ab99430d22008c3018605002e1a2c0048ead01da10d4225840309ee26fa00dc0030d221a2c002832d00121a3c1e2801d00da0fa4a6c93db013601641ac83570042069c008802b05b612ac4d2801a803b57d40158011003a586cc9283c500060014043868f000e0d641ab80cb003e069cab4850b0dc601fc18c81050a4207dc051401f878a0014003802b0d1e032c00e80030d221a2c043801100fe041428c80d6803b0f1400280872bea00acc5d401b876a019401d8d651ab63574b1a812301a1000e0028359000a006c176801d0a7a021c196801f000602dc062401f8036001401182db05da00dc345800906ae007c0ac86b7172205b200fc01b003a3ab403686910d16001404380090c0a180c21a80890ace100c0558e14803b006c7568009003e0394255803702b2007400d806d000a07ec348868b010e1a3c358839109e6523c18c94ed0e124eb4035401f803a006c03686910d16001404380090d620e440ab948f0e120c64a9584f30b9210d200ec01b00da1a443458005010e1134358401b800a001c00d801f0049006e00d9945001a007421686910d160014043842f003e0f52012c53d003a005c01b80ff01ea00141968011017a049c3ca94db3256364a00fc005003a006c21684232f310076afa801b803a00dc3458005010e002400f815901661adc0b6832d003613a4227401f806e0014043832d0d1e005c07a802f003500760118004802b1a3c0174005802a001400b80bb01a610cc11d40058922005407082d330da180c002806d003a1e8458485c70d160b3c2c880d6803b0054070986d05a6010c00882050042005c01b80f501c603fc03894d10f365c44414803111620104c81802c802b00dc00483c50142031c01580210022010c1a480811906126402b4009802a1b4c00a801f135600044d4801d28ae116c2da85ad0b7a1c240ff96a30d0e0024006803f04420014012820906420c62012c00128ae1a3c16f93f5004a2c2c08c8a00804b00dc09c888e803f005c0648014803b0054a2b93d50812005c1e2800704d6009a00ac01506ae00e200ac01d0d1e005401c820f04fa1a440438147003e46a407280870d1e01b42168076803f1a3c5858119040d007634780150122007c00b802a802b00e4043809127aa2874a3384091c46005c24285f5038e586c019801509fe0d6200ace230e1a4f5400b80a70092007400a835d029a00940d493eb053a056a00ac411002a289a019c70d02c2021c196806d07920d641ab81bf052e01cc0e08083041211fc1bf86cf09de00ac01080112e9e00cc2d8403981220b4c0368093014e4f5450e94670812005cafb85f5004e012404c803905424fd2049c68f05a601b400295f700ed024634783c5002e4f5421991a880fb6494b0d808706b20d5c1048297062e0c64387855300fa2c2c329407f8056407a03ec02b012501be02d88e7093a02a2031c33b003201ba02fc6b330dd010e7bc805f0086515c7eb405f85b22712021c04305b23f92021c0431fc6135c03f404380c63f7411d80911ef2010c7ed851b00be3f62031c3df00c62612021c3df00fa0244c3f8793008601f431a9439130a03bc0538025098604bc456409187be018ca79407d80fa3de203fc0631fcd01f612a8fc480eb143c05f406b80fa070c26b88aa8043004405280212a2e01d2010d86d00d634c4091802118ce01c40e58d3b1a721b543c483d92ef501d6c3680a3004201d469780b518ce01c4366802100d634c40918c670f8e1f5c082813a80eb00840358d3118ce01d400b8d37198634e203acd251a7200840358d3118ce330cc958d370f12000c69d406b812a1a3c03f83c5002200846928c6700ea01ac0518d3930da000c0318d3b012204a403686d08123008407486e3026201fc69283c50d1e34e40488d2f12861e4c0b581d506d21502048c01130da02d424c82eb012206543e388b70fae1bbc26e985080ff004469c806b0146008408280db0fc61f5c03f40db81f2037403580a3020a34e405280db1a5e03a4bc981310dc6008407587ab0e06319ca17848f08fe34da07cc0a501ba03a416c806b0146151c699811909e2121c13a98d281d7028c0a48d090ca652c206ecd3900d6028c08280e9014a140c9f584b3004234ec1ec855109c221a43ee807f8736319a035c0a501ba03ac06e80a530da01fc0088d392a2e0f6469d878903b203a437180210f425e8c5858d2509320dec0a28d2f00d603f43348235324a586c0fb40dd814a61b463380111a72545c69d81d90042037469b97a31a4a024445b826681bb0294010848f01ba03e2075c11102be03aa07ccd2501b634ba074cce719f20d5c07440eb81b63492074c0110242))) (q (ReplayFast.packedGroup 5 0x1c216846d0a06005c09680d50c06181400283b1027e00bc1c687a108e61644004884101ee01b404f8b0900170014061807900b50026001868f000211b400b890b00c2066c0098438800f001c00480bb05a5002600086030c0a00140018007025a002c1d8813f076616740d187a106ae258400086030c0a0022003c0070017052c347827e800f000401b801700de001c0118062800f1a44002800707620004169835906ae052c30186050d1e46a4004c27d0f26039a003c001013e1a3c3ce82d306b202b40018085000a5a641ab8037002e020c0a584150cf246a413b83190f2601a42469467063a1b741f1842300ce03cc07880531302096c067861f26d90016000800502fa00147508001084610b4043804700061a3c01b835706b24c4413f91a904ee1a4434582ed0746519c237855b07e2001c0678980800f1a3c0008003000a10b4acf842306ae4c4402386910d160d6413f83a32352519c237855b07e214f43c982ed010e0274750832d022e2604078825b31850016003800100061a3c002802f086a11b4239855b06ae1a4400080172cda1a2c00086030c0a005c13e89550dc604c427e8108800f008c002c00100060474169801913350006003835700061a3c005846d08e60024002850f000246a413f811b28ce025c1d2808b03e9002e00480050a1e000434798fb23520034001800b008a0f94c9280870d2202bc02a841a801b0014004850f00021a3c16b827e80130d64003c075000b0f140079925013e00dc347800700120014025850b002a0362002c009078a1e84001800f013e567cca193db000a069c060940d08c2004465e4009800e0f143d08003001e586cc92809f2da219a401b812d0d1e0fc4a4798490742006c006812b27b60424c7d81a70bba5084c5d940d10d60a0c06784f3011a093c4688235042641e2003c3c50f42000c007961b324a027cb68866908ea00dcacf812d0d1e19e402d8009000e523c1d0800d025663ec236843700a2006c16193550d0a08ecc5d959509e6213c1ac82350426017200dc7a10006003cb68866907420034c7d9849078a0ffc06f8517004d001e00480030b0619e401b800f08ea12bc42e883500b60f143d09925013e04b43478005009600542368473203e1c7c584844906ae001c03e896d056a096c32186e300aa093493d40158cd2092c46c801b096d001627a88d90009002602d83c50006003cb0d809f2da2567c09680c10a161304004994308c204cc008c6b91319003e00a800f078a00dc3d081c900221dcc2f986e306ea071c58a401180061e849ed81a53286154c0e4800f078a586cc928037025a0c64008870f162a) (q (ReplayFast.packedGroup 1 0x1bc031400380061a3c0008007085a11cc036802f071a027c30280170f42154c28180d5000a0024c24807b07e10026347800b093d0016001868f0002) (ReplayFast.packedGroup 0 0x2540008037002e1a3c003802f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37162 : (runProg 6 (evenMask 217) (s37162,get4 s37162 0) p37162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h42 h44 h70 h76 h84 h86 h88 h96 h104 h106 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,Z6844,(R u1 Z3 1)⟩,⟨(R Z914 u84 84),(R Z4508 u124 124),Z7270,(R Z914 u84 84)⟩,⟨Z1797,(R Z5148 u38 38),Z1797,Z1797⟩,⟨(R u113 Z2636 113),Z6023,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z167,Z3759,(R (R Z6941 u44 44) u70 70),Z167⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4710,(R Z7472 u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2002,(R Z5276 u84 84),Z2002,Z2002⟩,⟨(R Z2883 u24 24),Z6195,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4042 u124 124),Z7057,(R u42 Z466 42)⟩,⟨Z1336,(R Z4873 u38 38),Z7696,Z1336⟩,⟨Z2241,Z5643,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6543 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z713,(R Z4252 u84 84),(R Z7165 u44 44),Z713⟩,⟨(R u22 Z1502 22),(R (R Z5021 u38 38) u76 76),(R Z7832 u104 104),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5785,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6723 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z6876 u44 44),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z4550 u96 96),Z7297,(R Z967 u84 84)⟩,⟨Z1846,Z5169,Z1846,Z1846⟩,⟨(R u113 Z2727 113),(R Z6067 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z6981 u70 70),(R u65 Z233 65)⟩,⟨Z1273,(R Z4743 u76 76),Z7596,Z1273⟩,⟨Z2047,(R Z5303 u84 84),Z2047,Z2047⟩,⟨(R u113 Z2947 113),Z6246,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4090 u76 76),(R Z7100 u104 104),(R u15 Z518 15)⟩,⟨Z1382,(R Z4913 u76 76),(R Z7736 u44 44),Z1382⟩,⟨Z2327,Z5698,Z2327,Z2327⟩,⟨Z3201,Z6587,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),Z4354,Z7193,(R u15 Z741 15)⟩,⟨(R u22 Z1520 22),(R Z5046 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2510 49),(R Z5811 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),Z6746,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R Z6897 u70 70),(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),(R Z4606 u38 38),(R Z7363 u104 104),(R Z1070 u86 86)⟩,⟨(R Z1894 u38 38),(R Z5227 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2782,Z6104,Z2782,Z2782⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R (R Z7002 u70 70) u104 104),(R u79 Z340 79)⟩,⟨Z1299,(R Z4774 u84 84),Z7646,Z1299⟩,⟨(R Z2130 u106 106),(R Z5521 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3009,Z6336,Z3009,Z3009⟩⟩,⟨⟨(R Z589 u44 44),(R Z4148 u96 96),Z7119,(R Z589 u44 44)⟩,⟨Z1407,(R (R Z4936 u76 76) u84 84),Z7755,Z1407⟩,⟨Z2351,(R Z5728 u96 96),Z2351,Z2351⟩,⟨Z3221,(R Z6654 u44 44),Z3221,Z3221⟩⟩,⟨⟨Z758,(R Z4414 u124 124),Z7228,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5069 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z5853,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3373,Z6777,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,(R Z6917 u70 70),(R u65 Z128 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4642 u124 124),(R Z7427 u104 104),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1955,(R (R Z5256 u84 84) u124 124),Z1955,Z1955⟩,⟨(R u63 Z2820 63),(R Z6150 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3990,(R Z7032 u70 70),(R u1 Z414 1)⟩,⟨Z1320,(R Z4849 u96 96),(R Z7672 u104 104),Z1320⟩,⟨(R (R u42 Z2159 42) u44 44),(R Z5582 u124 124),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u127 Z3062 127),Z6452,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4196 u84 84),(R Z7138 u104 104),(R u79 Z660 79)⟩,⟨Z1470,(R Z4998 u76 76),Z7793,Z1470⟩,⟨Z2389,(R Z5757 u38 38),Z2389,Z2389⟩,⟨(R u63 Z3241 63),(R Z6686 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4460,Z7248,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1735 u38 38),Z5128,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2573 113),(R Z5935 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z6824 u44 44),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R Z6851 u44 44),(R u65 Z19 65)⟩,⟨Z926,(R (R Z4520 u38 38) u96 96),(R Z7276 u104 104),Z926⟩,⟨Z1809,(R Z5155 u124 124),Z1809,Z1809⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6034 u70 70),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩⟩,⟨⟨(R Z189 u76 76),Z3763,(R Z6959 u70 70),(R Z189 u76 76)⟩,⟨Z1235,Z4718,Z7484,Z1235⟩,⟨Z2022,(R (R Z5282 u38 38) u84 84),Z2022,Z2022⟩,⟨(R u88 Z2889 88),Z6211,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4054 u76 76) u84 84),(R Z7063 u44 44),(R u42 Z478 42)⟩,⟨Z1340,Z4879,(R Z7714 u104 104),Z1340⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5654 u38 38) u96 96),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3164 127),(R Z6552 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z720,Z4322,Z7173,Z720⟩,⟨(R u22 Z1508 22),(R (R Z5026 u38 38) u76 76),Z7839,(R u22 Z1508 22)⟩,⟨(R Z2477 u44 44),(R Z5792 u38 38),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R Z6729 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z6884 u70 70),(R u1 Z36 1)⟩,⟨Z978,Z4560,Z7333,Z978⟩,⟨Z1853,(R Z5181 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2738 113),(R Z6080 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3847,(R (R Z6987 u44 44) u70 70),(R Z244 u70 70)⟩,⟨Z1286,(R Z4757 u96 96),(R Z7617 u104 104),Z1286⟩,⟨(R Z2051 u38 38),(R Z5307 u84 84),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6276 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4104 u76 76),Z7106,(R u79 Z550 79)⟩,⟨Z1392,(R Z4920 u76 76),(R Z7741 u104 104),Z1392⟩,⟨Z2331,(R Z5713 u96 96),Z2331,Z2331⟩,⟨Z3209,Z6599,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z745 79),(R Z4362 u124 124),(R Z7197 u44 44),(R u79 Z745 79)⟩,⟨Z1545,(R Z5051 u76 76),Z1545,Z1545⟩,⟨(R u49 Z2524 49),(R (R Z5816 u38 38) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z6753,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3651,(R Z6902 u70 70),(R Z87 u70 70)⟩,⟨Z1075,(R (R Z4614 u38 38) u124 124),(R Z7377 u104 104),Z1075⟩,⟨Z1901,(R (R Z5233 u84 84) u124 124),Z1901,Z1901⟩,⟨Z2796,Z6124,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R Z7010 u70 70),(R u79 Z346 79)⟩,⟨Z1304,(R Z4780 u84 84),Z7651,Z1304⟩,⟨Z2135,(R Z5534 u96 96),Z2135,Z2135⟩,⟨(R (R Z3015 u106 106) u124 124),Z6408,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4158,(R Z7123 u44 44),(R u15 Z621 15)⟩,⟨Z1411,(R Z4973 u76 76),(R Z7762 u44 44),Z1411⟩,⟨Z2358,(R Z5739 u96 96),Z2358,Z2358⟩,⟨Z3225,Z6660,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z762 15),Z4424,Z7232,(R u15 Z762 15)⟩,⟨(R Z1630 u24 24),Z5090,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,(R Z5858 u124 124),Z2541,Z2541⟩,⟨Z3395,Z6783,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3715,(R Z6923 u70 70),Z141⟩,⟨(R Z1154 u24 24),Z4676,Z7434,(R Z1154 u24 24)⟩,⟨(R Z1971 u104 104),(R (R Z5260 u84 84) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2840 127),Z6156,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,Z7041,(R u65 Z434 65)⟩,⟨Z1324,(R Z4859 u38 38),(R Z7680 u44 44),Z1324⟩,⟨Z2217,(R Z5600 u96 96),Z2217,Z2217⟩,⟨(R (R Z3092 u44 44) u52 52),Z6492,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z688,(R (R Z4210 u84 84) u96 96),Z7144,Z688⟩,⟨Z1480,(R (R Z5006 u76 76) u96 96),Z7804,Z1480⟩,⟨(R Z2396 u106 106),Z5763,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3248 127),Z6699,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4472 u96 96),(R Z7252 u44 44),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1760 u106 106),Z5134,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2577 113),Z5959,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3460,Z6829,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z6862,(R u65 Z23 65)⟩,⟨Z940,(R Z4532 u96 96),(R Z7283 u44 44),Z940⟩,⟨Z1815,(R Z5160 u38 38),Z1815,Z1815⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),(R Z6050 u70 70),(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3773,(R Z6971 u70 70),(R (R Z193 u76 76) u84 84)⟩,⟨Z1257,Z4728,(R Z7573 u44 44),Z1257⟩,⟨(R Z2028 u104 104),(R Z5288 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6216 u44 44),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4070 u76 76),Z7071,(R Z506 u76 76)⟩,⟨Z1366,(R Z4896 u124 124),Z7719,Z1366⟩,⟨Z2295,(R Z5662 u96 96),Z2295,Z2295⟩,⟨Z3177,Z6563,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z726 15),(R Z4334 u38 38),Z7180,(R u15 Z726 15)⟩,⟨Z1512,(R Z5031 u76 76),Z1512,Z1512⟩,⟨Z2493,(R Z5802 u38 38),Z2493,Z2493⟩,⟨(R u63 Z3269 63),Z6737,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z6889 u70 70),(R u1 Z40 1)⟩,⟨Z1023,(R Z4584 u124 124),Z7341,Z1023⟩,⟨(R u116 Z1860 116),Z5186,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2745 113),(R Z6086 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3860,(R Z6992 u70 70),Z300⟩,⟨Z1290,Z4762,Z7629,Z1290⟩,⟨(R Z2056 u38 38),(R Z5311 u84 84),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u42 Z2968 42),Z6291,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4120 u76 76),Z7110,(R u79 Z557 79)⟩,⟨Z1399,(R (R Z4927 u76 76) u84 84),Z7746,Z1399⟩,⟨Z2341,(R (R Z5719 u38 38) u96 96),Z2341,Z2341⟩,⟨Z3213,(R Z6612 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z749 79),Z4370,Z7215,(R u79 Z749 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5056 u76 76) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2528 113),Z5827,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R Z6757 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R Z6908 u70 70),(R u1 Z101 1)⟩,⟨(R u22 Z1084 22),(R Z4620 u38 38),Z7387,(R u22 Z1084 22)⟩,⟨Z1911,(R Z5241 u84 84),Z1911,Z1911⟩,⟨(R Z2803 u86 86),Z6132,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3883,(R (R Z7018 u70 70) u104 104),(R Z374 u24 24)⟩,⟨Z1308,(R Z4815 u96 96),Z7658,Z1308⟩,⟨(R u42 Z2144 42),(R Z5541 u96 96),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3019 63),(R Z6424 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4172,Z7128,(R u79 Z645 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z4980 u76 76) u96 96),Z7775,(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u42 Z2367 42),(R Z5747 u96 96),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3229,Z6671,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z766 15),(R Z4436 u38 38),Z7237,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5113 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z5865,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z6808,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3722,(R Z6930 u70 70),Z158⟩,⟨(R u88 Z1161 88),(R Z4688 u124 124),Z7442,(R u88 Z1161 88)⟩,⟨(R Z1975 u70 70),(R (R Z5265 u84 84) u96 96),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u127 Z2849 127),Z6166,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4014 u38 38),Z7045,(R u65 Z446 65)⟩,⟨Z1328,Z4864,Z7687,Z1328⟩,⟨Z2224,(R Z5607 u96 96),Z2224,Z2224⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6514 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z693,(R Z4230 u84 84),(R (R Z7153 u44 44) u104 104),Z693⟩,⟨Z1491,(R (R (R Z5010 u76 76) u96 96) u124 124),Z7814,Z1491⟩,⟨Z2401,Z5767,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z6713 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z864,Z4484,Z7257,Z864⟩,⟨Z1765,(R (R Z5139 u38 38) u96 96),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5995,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3488,Z6835,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z6867 u104 104),(R u65 Z27 65)⟩,⟨Z961,(R Z4540 u96 96),Z7289,Z961⟩,⟨Z1822,(R Z5164 u38 38),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R Z6062 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3823,(R (R Z6975 u70 70) u104 104),(R u1 Z207 1)⟩,⟨Z1264,(R Z4737 u76 76),Z7586,Z1264⟩,⟨Z2037,(R Z5299 u84 84),Z2037,Z2037⟩,⟨(R u49 Z2932 49),Z6231,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4078 u76 76) u96 96),Z7081,(R Z510 u106 106)⟩,⟨Z1375,(R (R Z4904 u76 76) u84 84),Z7732,Z1375⟩,⟨Z2317,(R (R Z5678 u38 38) u124 124),Z2317,Z2317⟩,⟨Z3195,Z6579,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),Z4346,Z7187,(R u15 Z732 15)⟩,⟨Z1516,(R Z5035 u76 76),Z1516,Z1516⟩,⟨Z2503,(R Z5807 u38 38),Z2503,Z2503⟩,⟨(R u63 Z3273 63),(R Z6741 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z6893 u70 70),(R u1 Z44 1)⟩,⟨Z1063,(R Z4598 u38 38),Z7356,Z1063⟩,⟨Z1885,(R (R Z5213 u38 38) u84 84),Z1885,Z1885⟩,⟨(R u22 Z2762 22),(R Z6098 u70 70),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R (R Z6996 u44 44) u70 70),(R u79 Z328 79)⟩,⟨Z1294,Z4767,(R Z7638 u44 44),Z1294⟩,⟨Z2121,Z5469,Z2121,Z2121⟩,⟨(R u42 Z2981 42),Z6311,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z579,Z4140,Z7114,Z579⟩,⟨Z1403,(R (R Z4932 u76 76) u84 84),(R Z7750 u104 104),Z1403⟩,⟨Z2345,(R (R (R Z5723 u38 38) u96 96) u124 124),Z2345,Z2345⟩,⟨Z3217,Z6628,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z753 79),Z4390,(R Z7220 u104 104),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5064 u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z5832,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,Z6767,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R (R Z6912 u44 44) u70 70),(R u65 Z117 65)⟩,⟨(R u22 Z1094 22),Z4632,Z7411,(R u22 Z1094 22)⟩,⟨Z1919,(R Z5246 u84 84),Z1919,Z1919⟩,⟨(R u63 Z2808 63),(R Z6143 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3959,(R Z7026 u70 70),(R u88 Z385 88)⟩,⟨Z1316,Z4828,Z7665,Z1316⟩,⟨(R u42 Z2154 42),(R Z5564 u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3037 63),(R Z6432 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4180,(R Z7132 u44 44),(R u79 Z656 79)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z4988 u76 76),(R Z7782 u44 44),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2382,(R Z5751 u96 96),Z2382,Z2382⟩,⟨(R u63 Z3235 63),(R Z6676 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4452,(R Z7243 u44 44),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5118 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5883,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3436,Z6820,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z162,Z3737,(R Z6936 u70 70),Z162⟩,⟨Z1181,Z4698,(R Z7448 u44 44),Z1181⟩,⟨Z1980,(R Z5271 u84 84),Z1980,Z1980⟩,⟨Z2859,Z6174,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z4028,Z7049,(R u65 Z452 65)⟩,⟨Z1332,(R Z4868 u38 38),Z7691,Z1332⟩,⟨Z2236,(R (R Z5623 u38 38) u124 124),Z2236,Z2236⟩,⟨(R u63 Z3128 63),Z6532,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z704,(R Z4242 u84 84),(R Z7158 u44 44),Z704⟩,⟨Z1496,(R Z5016 u76 76),(R Z7822 u104 104),Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5781 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6719 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z888,Z4500,Z7263,Z888⟩,⟨Z1788,(R Z5144 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R Z6011 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,Z6840,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z6846,(R u1 Z8 1)⟩,⟨(R Z915 u86 86),Z4510,Z7271,(R Z915 u86 86)⟩,⟨Z1798,Z5149,Z1798,Z1798⟩,⟨(R u116 Z2679 116),Z6027,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z174,Z3760,(R Z6942 u70 70),Z174⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4712,(R Z7473 u104 104),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2015,(R (R Z5277 u38 38) u84 84),Z2015,Z2015⟩,⟨(R (R Z2884 u24 24) u52 52),Z6196,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z471,(R Z4044 u124 124),Z7058,Z471⟩,⟨Z1337,(R (R Z4874 u38 38) u124 124),(R Z7698 u104 104),Z1337⟩,⟨Z2273,(R Z5648 u124 124),Z2273,Z2273⟩,⟨(R u127 Z3154 127),Z6547,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,Z4314,(R Z7166 u44 44),Z716⟩,⟨Z1503,(R (R Z5023 u38 38) u76 76),(R Z7833 u44 44),Z1503⟩,⟨Z2454,(R Z5788 u124 124),Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z6877 u44 44),(R u65 Z32 65)⟩,⟨Z969,(R Z4552 u96 96),(R Z7302 u44 44),Z969⟩,⟨(R u116 Z1847 116),(R Z5170 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2731 113),(R Z6070 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R Z6982 u70 70),(R u65 Z237 65)⟩,⟨Z1282,(R Z4745 u76 76),Z7604,Z1282⟩,⟨Z2048,(R Z5304 u84 84),Z2048,Z2048⟩,⟨(R u113 Z2952 113),Z6250,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4092 u76 76),Z7101,(R u15 Z519 15)⟩,⟨Z1388,(R Z4917 u76 76),Z7737,Z1388⟩,⟨Z2328,Z5702,Z2328,Z2328⟩,⟨Z3202,Z6588,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),Z4356,Z7194,(R u79 Z742 79)⟩,⟨Z1532,(R Z5047 u76 76),Z1532,Z1532⟩,⟨(R u49 Z2514 49),(R (R Z5812 u38 38) u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6747,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R Z6899 u70 70),(R u65 Z69 65)⟩,⟨(R Z1071 u86 86),(R Z4608 u38 38),(R Z7365 u44 44),(R Z1071 u86 86)⟩,⟨Z1897,(R Z5229 u84 84),Z1897,Z1897⟩,⟨Z2787,Z6106,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z341 79),Z3876,(R Z7007 u70 70),(R u79 Z341 79)⟩,⟨Z1301,(R (R Z4775 u38 38) u84 84),(R Z7647 u44 44),Z1301⟩,⟨(R Z2131 u106 106),(R Z5530 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6342,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4152,Z7120,(R Z590 u44 44)⟩,⟨Z1408,(R (R Z4968 u76 76) u96 96),Z7758,Z1408⟩,⟨Z2352,(R (R Z5730 u96 96) u124 124),Z2352,Z2352⟩,⟨Z3222,(R Z6655 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z759 15),(R Z4416 u124 124),Z7229,(R u15 Z759 15)⟩,⟨(R Z1627 u24 24),(R Z5070 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),(R Z5855 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,Z6778,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R Z6920 u70 70),(R u65 Z129 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4644 u124 124),(R Z7429 u44 44),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1956,(R Z5257 u84 84),Z1956,Z1956⟩,⟨(R u63 Z2826 63),(R Z6151 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3992,(R Z7036 u70 70),(R u1 Z415 1)⟩,⟨Z1321,(R (R Z4850 u38 38) u96 96),Z7674,Z1321⟩,⟨Z2189,(R Z5584 u124 124),Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6472,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,(R Z4202 u84 84),Z7139,Z669⟩,⟨Z1471,(R (R Z5002 u76 76) u96 96),Z7796,Z1471⟩,⟨Z2390,(R Z5758 u38 38),Z2390,Z2390⟩,⟨(R u63 Z3242 63),(R Z6687 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4464 u124 124),Z7249,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1751,(R Z5129 u38 38),Z1751,Z1751⟩,⟨(R u113 Z2574 113),Z5939,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3454,Z6825,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z6854,(R u65 Z20 65)⟩,⟨Z935,(R Z4522 u96 96),(R Z7277 u104 104),Z935⟩,⟨Z1812,Z5156,Z1812,Z1812⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6035 u70 70),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3764,(R Z6961 u70 70),(R Z190 u84 84)⟩,⟨Z1236,Z4720,Z7485,Z1236⟩,⟨(R Z2024 u104 104),(R (R (R Z5283 u38 38) u84 84) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6212,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z480,(R (R Z4056 u76 76) u84 84),Z7066,Z480⟩,⟨Z1341,Z4880,(R Z7716 u104 104),Z1341⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5655 u96 96),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3165 127),Z6555,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4326 u96 96),Z7176,(R Z721 u70 70)⟩,⟨(R u22 Z1509 22),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z7844 u44 44),(R u22 Z1509 22)⟩,⟨Z2478,(R Z5793 u38 38),Z2478,Z2478⟩,⟨(R u63 Z3266 63),(R Z6730 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R Z6885 u70 70),(R u1 Z37 1)⟩,⟨Z984,Z4570,(R Z7336 u104 104),Z984⟩,⟨(R u116 Z1854 116),Z5182,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2739 113),(R (R Z6082 u44 44) u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3854,(R Z6988 u70 70),(R u22 Z255 22)⟩,⟨Z1287,Z4758,Z7622,Z1287⟩,⟨(R Z2052 u38 38),(R (R Z5308 u84 84) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2958 113),Z6280,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4106 u76 76),Z7107,(R u79 Z551 79)⟩,⟨Z1393,(R (R Z4923 u76 76) u84 84),Z7742,Z1393⟩,⟨Z2338,(R (R Z5715 u96 96) u124 124),Z2338,Z2338⟩,⟨Z3210,Z6600,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z746 79),(R Z4364 u124 124),Z7198,(R u79 Z746 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5052 u76 76) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),Z5824,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,Z6754,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3660,(R Z6905 u70 70),Z88⟩,⟨(R u22 Z1081 22),(R (R Z4615 u38 38) u124 124),(R (R Z7378 u44 44) u104 104),(R u22 Z1081 22)⟩,⟨Z1905,(R (R Z5236 u84 84) u96 96),Z1905,Z1905⟩,⟨Z2800,Z6127,Z2800,Z2800⟩⟩,⟨⟨Z349,Z3880,(R Z7015 u70 70),Z349⟩,⟨Z1305,(R Z4781 u84 84),(R Z7653 u104 104),Z1305⟩,⟨(R u42 Z2141 42),(R Z5538 u96 96),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3016 u106 106),Z6411,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4160,Z7124,(R u15 Z622 15)⟩,⟨Z1412,(R Z4974 u76 76),Z7765,Z1412⟩,⟨(R u42 Z2360 42),(R Z5742 u96 96),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3226,Z6667,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z763 15),(R Z4426 u96 96),(R Z7233 u44 44),(R u15 Z763 15)⟩,⟨(R Z1631 u24 24),Z5103,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z5859,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z6786 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z146,Z3716,(R Z6924 u70 70),Z146⟩,⟨(R u88 Z1156 88),Z4678,(R Z7437 u104 104),(R u88 Z1156 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5262 u84 84) u96 96),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2841 127),Z6161,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4004,Z7042,(R u65 Z437 65)⟩,⟨Z1325,Z4860,(R Z7681 u44 44),Z1325⟩,⟨Z2218,(R Z5604 u96 96),Z2218,Z2218⟩,⟨(R Z3093 u52 52),Z6495,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z689,(R (R Z4212 u84 84) u96 96),Z7146,Z689⟩,⟨Z1481,(R (R Z5007 u76 76) u96 96),Z7807,Z1481⟩,⟨(R Z2397 u106 106),Z5764,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),Z6700,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4478 u38 38),Z7253,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1761,Z5135,Z1761,Z1761⟩,⟨Z2594,Z5963,Z2594,Z2594⟩,⟨Z3463,Z6830,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R Z6863 u104 104),(R u65 Z24 65)⟩,⟨Z941,(R Z4534 u96 96),(R Z7285 u44 44),Z941⟩,⟨Z1817,(R Z5161 u38 38),Z1817,Z1817⟩,⟨Z2700,(R Z6054 u70 70),Z2700,Z2700⟩⟩,⟨⟨Z194,Z3774,(R Z6972 u70 70),Z194⟩,⟨Z1259,(R Z4732 u124 124),Z7576,Z1259⟩,⟨Z2029,(R Z5289 u84 84),Z2029,Z2029⟩,⟨Z2912,Z6220,Z2912,Z2912⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4072 u76 76),(R Z7075 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1369,Z4897,Z7722,Z1369⟩,⟨Z2300,(R Z5663 u38 38),Z2300,Z2300⟩,⟨Z3184,Z6567,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z727 15),(R Z4336 u38 38),(R Z7181 u104 104),(R u15 Z727 15)⟩,⟨Z1513,(R Z5032 u76 76),Z1513,Z1513⟩,⟨Z2496,(R Z5803 u38 38),Z2496,Z2496⟩,⟨(R u63 Z3270 63),Z6738,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z6890 u70 70),(R u1 Z41 1)⟩,⟨(R u22 Z1025 22),Z4586,Z7342,(R u22 Z1025 22)⟩,⟨(R u116 Z1864 116),Z5187,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2750,(R Z6087 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R Z6993 u70 70),(R u15 Z308 15)⟩,⟨Z1291,Z4763,Z7632,Z1291⟩,⟨Z2083,(R (R Z5312 u84 84) u124 124),Z2083,Z2083⟩,⟨(R u42 Z2977 42),Z6292,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4122 u84 84),(R Z7111 u104 104),(R Z562 u76 76)⟩,⟨Z1400,(R (R (R Z4928 u38 38) u76 76) u84 84),Z7747,Z1400⟩,⟨Z2342,(R (R Z5720 u38 38) u96 96),Z2342,Z2342⟩,⟨Z3214,Z6616,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),Z4376,Z7217,(R u79 Z750 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5061 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2529 113),Z5828,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z6759 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R Z6909 u70 70),(R u1 Z104 1)⟩,⟨(R u22 Z1085 22),Z4626,(R Z7390 u44 44),(R u22 Z1085 22)⟩,⟨Z1912,(R Z5243 u84 84),Z1912,Z1912⟩,⟨(R Z2804 u86 86),Z6135,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z377 u24 24),Z3884,(R (R Z7020 u70 70) u104 104),(R Z377 u24 24)⟩,⟨Z1311,Z4816,Z7659,Z1311⟩,⟨(R u42 Z2145 42),(R Z5549 u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3023 63),Z6428,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4174,Z7129,(R u79 Z646 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z4982 u38 38) u76 76),(R Z7776 u104 104),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2376,(R (R Z5748 u96 96) u124 124),Z2376,Z2376⟩,⟨(R u63 Z3232 63),Z6672,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4438,Z7239,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z5866 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,Z6817,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3724,(R Z6931 u70 70),Z159⟩,⟨(R u88 Z1162 88),Z4692,Z7443,(R u88 Z1162 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R (R Z5266 u84 84) u96 96) u124 124),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u127 Z2850 127),Z6167,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4016 u38 38),(R Z7046 u104 104),(R u65 Z447 65)⟩,⟨Z1329,Z4865,Z7688,Z1329⟩,⟨Z2229,(R Z5608 u38 38),Z2229,Z2229⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6516 u44 44),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z694,(R Z4234 u84 84),(R Z7154 u104 104),Z694⟩,⟨Z1493,(R (R Z5011 u76 76) u96 96),Z7817,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5774,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6714 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u22 Z875 22),Z4492,(R Z7258 u104 104),(R u22 Z875 22)⟩,⟨Z1782,(R Z5140 u96 96),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6002 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3489,Z6837,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z6868 u104 104),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4542 u96 96),Z7292,(R Z964 u84 84)⟩,⟨Z1825,Z5166,Z1825,Z1825⟩,⟨(R u49 Z2707 49),(R Z6063 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3826,(R (R Z6977 u44 44) u70 70),(R u1 Z212 1)⟩,⟨Z1265,(R Z4738 u76 76),Z7587,Z1265⟩,⟨Z2038,(R Z5300 u84 84),Z2038,Z2038⟩,⟨(R u113 Z2940 113),Z6232,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4080 u76 76) u96 96),Z7095,(R (R Z511 u76 76) u106 106)⟩,⟨Z1376,(R (R Z4910 u76 76) u96 96),Z7733,Z1376⟩,⟨Z2318,(R Z5679 u38 38),Z2318,Z2318⟩,⟨Z3198,Z6580,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z734 15),Z4348,Z7190,(R u15 Z734 15)⟩,⟨(R u22 Z1517 22),(R Z5042 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2504 u104 104),(R Z5808 u38 38),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),Z6742,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z6894 u70 70) u104 104),(R u1 Z45 1)⟩,⟨Z1064,(R Z4600 u38 38),(R Z7357 u44 44),Z1064⟩,⟨Z1886,(R Z5216 u84 84),Z1886,Z1886⟩,⟨(R u22 Z2768 22),(R Z6099 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R Z6997 u70 70),(R u79 Z331 79)⟩,⟨Z1296,(R Z4770 u84 84),Z7639,Z1296⟩,⟨Z2122,Z5499,Z2122,Z2122⟩,⟨(R u42 Z2984 42),Z6312,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z586,Z4142,Z7116,Z586⟩,⟨Z1404,(R (R Z4933 u76 76) u84 84),(R Z7752 u104 104),Z1404⟩,⟨Z2347,(R (R Z5724 u38 38) u96 96),Z2347,Z2347⟩,⟨Z3218,(R Z6632 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z754 79),Z4406,(R Z7222 u44 44),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5065 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5833 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,Z6769,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R Z6913 u70 70),(R u65 Z118 65)⟩,⟨(R u22 Z1095 22),Z4634,Z7422,(R u22 Z1095 22)⟩,⟨Z1920,(R (R Z5247 u84 84) u96 96),Z1920,Z1920⟩,⟨(R u63 Z2811 63),(R Z6144 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z3976 u76 76),(R (R Z7027 u44 44) u70 70),(R u88 Z396 88)⟩,⟨Z1317,(R Z4829 u38 38),Z7666,Z1317⟩,⟨(R u42 Z2155 42),(R Z5575 u124 124),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3056 127),Z6436,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4184 u124 124),Z7133,(R u79 Z657 79)⟩,⟨Z1447,(R (R Z4989 u76 76) u124 124),Z7786,Z1447⟩,⟨Z2383,(R Z5753 u38 38),Z2383,Z2383⟩,⟨(R u63 Z3237 63),(R Z6682 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4454,Z7244,(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5119,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5911,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3437,Z6821,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z163,Z3739,(R Z6937 u70 70),Z163⟩,⟨(R u88 Z1218 88),Z4700,Z7451,(R u88 Z1218 88)⟩,⟨Z1983,(R Z5272 u84 84),Z1983,Z1983⟩,⟨Z2862,Z6184,Z2862,Z2862⟩⟩,⟨⟨Z455,Z4032,Z7051,Z455⟩,⟨Z1333,(R Z4870 u38 38),(R Z7692 u44 44),Z1333⟩,⟨Z2237,Z5627,Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z6535,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,(R (R Z4246 u84 84) u124 124),Z7159,Z707⟩,⟨Z1497,(R Z5017 u76 76),(R (R Z7825 u44 44) u104 104),Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5782,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6720 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4502,Z7264,(R (R Z911 u84 84) u86 86)⟩,⟨Z1789,(R Z5145 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2633 113),(R Z6012 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R Z6841 u104 104),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z6847,(R u1 Z12 1)⟩,⟨Z917,Z4512,(R Z7272 u104 104),Z917⟩,⟨Z1799,Z5152,Z1799,Z1799⟩,⟨(R u116 Z2685 116),Z6028,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z180,Z3761,(R Z6944 u70 70),Z180⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4714 u124 124),(R Z7481 u44 44),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2016,(R (R Z5279 u38 38) u84 84),Z2016,Z2016⟩,⟨(R (R Z2885 u24 24) u52 52),Z6199,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u42 Z472 42),Z4048,(R Z7061 u104 104),(R u42 Z472 42)⟩,⟨Z1338,(R Z4875 u38 38),Z7704,Z1338⟩,⟨(R (R Z2289 u106 106) u124 124),Z5649,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3162 127),Z6548,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4318,Z7169,(R Z718 u70 70)⟩,⟨Z1504,(R (R Z5024 u38 38) u76 76),(R Z7835 u44 44),Z1504⟩,⟨(R Z2475 u44 44),(R Z5790 u38 38),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z6726 u44 44) u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z6880,(R u65 Z34 65)⟩,⟨Z972,(R Z4554 u38 38),Z7305,Z972⟩,⟨Z1848,Z5178,Z1848,Z1848⟩,⟨(R u113 Z2732 113),(R Z6078 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R (R Z6985 u70 70) u104 104),(R u65 Z238 65)⟩,⟨Z1283,(R Z4747 u76 76),Z7611,Z1283⟩,⟨Z2049,(R (R Z5305 u84 84) u124 124),Z2049,Z2049⟩,⟨(R u113 Z2953 113),Z6254,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4098 u76 76),(R Z7102 u44 44),(R u15 Z525 15)⟩,⟨Z1389,(R Z4918 u76 76),Z7739,Z1389⟩,⟨Z2329,(R (R Z5708 u38 38) u96 96),Z2329,Z2329⟩,⟨Z3203,Z6595,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),Z4358,(R Z7195 u104 104),(R u79 Z743 79)⟩,⟨Z1533,(R (R Z5049 u76 76) u124 124),Z1533,Z1533⟩,⟨(R u49 Z2515 49),(R Z5813 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z6749,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R Z6900 u70 70),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R Z4610 u38 38),Z7368,(R Z1072 u86 86)⟩,⟨Z1899,(R Z5231 u84 84),Z1899,Z1899⟩,⟨Z2791,Z6112,Z2791,Z2791⟩⟩,⟨⟨(R u79 Z343 79),Z3877,(R Z7008 u70 70),(R u79 Z343 79)⟩,⟨Z1302,(R Z4776 u84 84),Z7648,Z1302⟩,⟨(R Z2133 u106 106),(R Z5532 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u124 124),Z6348,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4154 u38 38),(R Z7121 u104 104),(R Z591 u44 44)⟩,⟨Z1409,(R Z4969 u76 76),(R Z7759 u44 44),Z1409⟩,⟨(R u42 Z2354 42),(R Z5731 u96 96),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3223,(R Z6656 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z760 15),Z4420,Z7230,(R u15 Z760 15)⟩,⟨(R Z1628 u24 24),(R (R Z5071 u84 84) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),Z5856,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z6781,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z6921 u70 70),(R u65 Z130 65)⟩,⟨Z1129,Z4646,Z7432,Z1129⟩,⟨Z1958,(R (R Z5258 u84 84) u96 96),Z1958,Z1958⟩,⟨(R u127 Z2834 127),(R Z6152 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3998,Z7038,(R u1 Z423 1)⟩,⟨Z1322,(R Z4855 u96 96),Z7676,Z1322⟩,⟨(R Z2210 u44 44),(R Z5586 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3068 u124 124),(R Z6474 u44 44),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z671,(R Z4206 u84 84),(R Z7140 u44 44),Z671⟩,⟨Z1478,(R (R (R Z5003 u38 38) u76 76) u96 96),(R Z7797 u104 104),Z1478⟩,⟨Z2394,(R (R Z5759 u38 38) u124 124),Z2394,Z2394⟩,⟨(R u63 Z3244 63),(R Z6688 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4468,(R Z7250 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1757,Z5130,Z1757,Z1757⟩,⟨(R u113 Z2575 113),Z5951,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z6827,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z6855,(R u65 Z21 65)⟩,⟨Z937,(R Z4524 u96 96),(R Z7278 u44 44),Z937⟩,⟨Z1813,(R Z5157 u38 38),Z1813,Z1813⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6038 u70 70),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3765,(R (R Z6964 u70 70) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1239,(R Z4724 u124 124),Z7488,Z1239⟩,⟨(R Z2025 u104 104),(R (R Z5284 u38 38) u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u116 Z2896 116),(R Z6214 u44 44),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z491,(R Z4062 u76 76),Z7067,Z491⟩,⟨Z1343,Z4890,(R Z7717 u104 104),Z1343⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5659 u96 96),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3166 127),Z6556,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4328 u96 96),Z7178,(R Z722 u70 70)⟩,⟨Z1510,(R (R Z5028 u38 38) u76 76),(R Z7845 u44 44),Z1510⟩,⟨(R Z2479 u44 44),(R (R Z5794 u38 38) u124 124),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),Z6731,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z6886 u70 70),(R u1 Z38 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z4574,Z7337,(R (R Z995 u24 24) u52 52)⟩,⟨(R u116 Z1858 116),Z5183,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2743 113),(R (R Z6083 u44 44) u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3858,(R Z6990 u70 70),(R u22 Z261 22)⟩,⟨Z1288,(R Z4759 u38 38),(R Z7625 u44 44),Z1288⟩,⟨(R Z2053 u38 38),(R Z5309 u84 84),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2961,Z6286,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),(R Z4108 u76 76),Z7108,(R u79 Z555 79)⟩,⟨Z1394,(R (R Z4924 u76 76) u84 84),(R Z7743 u44 44),Z1394⟩,⟨Z2339,(R Z5716 u96 96),Z2339,Z2339⟩,⟨Z3211,Z6608,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),Z4366,Z7200,(R u79 Z747 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5053 u76 76),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2526 113),Z5825,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z6755,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R Z6906 u70 70),(R u1 Z91 1)⟩,⟨(R u22 Z1082 22),(R (R Z4616 u38 38) u124 124),(R Z7381 u104 104),(R u22 Z1082 22)⟩,⟨Z1906,(R (R Z5238 u38 38) u84 84),Z1906,Z1906⟩,⟨(R Z2801 u86 86),Z6128,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3881,(R (R Z7016 u70 70) u104 104),Z353⟩,⟨Z1306,(R (R Z4782 u84 84) u124 124),Z7654,Z1306⟩,⟨(R u42 Z2142 42),(R Z5539 u96 96),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6416,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z631 15),Z4168,Z7126,(R u15 Z631 15)⟩,⟨Z1413,(R Z4976 u76 76),Z7768,Z1413⟩,⟨(R u42 Z2361 42),(R Z5743 u96 96),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3227,Z6668,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z764 15),(R Z4428 u96 96),Z7234,(R u15 Z764 15)⟩,⟨Z1659,(R Z5104 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z5863,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,(R Z6788 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z149,Z3718,(R (R Z6925 u70 70) u104 104),Z149⟩,⟨(R u88 Z1158 88),Z4680,(R Z7439 u44 44),(R u88 Z1158 88)⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5263 u84 84) u96 96),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u127 Z2846 127),Z6163,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4006 u96 96),Z7043,(R u65 Z440 65)⟩,⟨Z1326,Z4862,Z7683,Z1326⟩,⟨Z2219,(R Z5605 u96 96),Z2219,Z2219⟩,⟨(R Z3094 u44 44),Z6496,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z690,(R (R Z4218 u38 38) u84 84),Z7151,Z690⟩,⟨Z1482,(R (R Z5008 u76 76) u96 96),(R Z7810 u44 44),Z1482⟩,⟨(R Z2399 u106 106),Z5765,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3250 127),Z6711,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4480 u38 38),Z7255,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u106 106),Z5137,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2608 49),Z5991,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z6832 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R (R Z6864 u44 44) u104 104),(R u65 Z25 65)⟩,⟨Z943,(R Z4536 u96 96),(R Z7286 u44 44),Z943⟩,⟨Z1818,(R Z5162 u38 38),Z1818,Z1818⟩,⟨(R u49 Z2701 49),(R Z6058 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R Z6973 u70 70),(R u1 Z200 1)⟩,⟨Z1260,(R Z4733 u76 76),Z7577,Z1260⟩,⟨Z2035,(R (R Z5290 u84 84) u124 124),Z2035,Z2035⟩,⟨(R u49 Z2920 49),Z6226,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4074 u76 76),(R Z7077 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨Z1370,Z4898,(R Z7725 u44 44),Z1370⟩,⟨Z2312,Z5668,Z2312,Z2312⟩,⟨Z3190,Z6568,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z730 15),Z4338,(R Z7183 u44 44),(R u15 Z730 15)⟩,⟨(R u22 Z1514 22),(R Z5033 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2501 u104 104),(R (R Z5805 u38 38) u124 124),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3271 63),Z6739,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z6891 u70 70),(R u1 Z42 1)⟩,⟨Z1037,(R Z4590 u38 38),Z7351,Z1037⟩,⟨(R Z1866 u104 104),Z5189,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2753,(R Z6088 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3863,(R (R Z6994 u70 70) u104 104),(R u15 Z309 15)⟩,⟨Z1292,Z4764,Z7633,Z1292⟩,⟨(R u42 Z2084 42),Z5418,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2978,Z6300,Z2978,Z2978⟩⟩,⟨⟨Z567,Z4130,Z7112,Z567⟩,⟨Z1401,(R (R Z4929 u76 76) u84 84),(R Z7748 u104 104),Z1401⟩,⟨Z2343,(R (R Z5721 u38 38) u96 96),Z2343,Z2343⟩,⟨Z3215,Z6625,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),(R Z4378 u96 96),Z7218,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5062 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5830 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6762,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R (R Z6910 u70 70) u104 104),(R u65 Z115 65)⟩,⟨(R u22 Z1086 22),Z4628,(R Z7391 u44 44),(R u22 Z1086 22)⟩,⟨Z1917,(R Z5244 u84 84),Z1917,Z1917⟩,⟨(R Z2805 u86 86),Z6136,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z378 u24 24),Z3885,(R (R Z7021 u70 70) u104 104),(R Z378 u24 24)⟩,⟨Z1314,(R Z4824 u124 124),(R Z7660 u104 104),Z1314⟩,⟨(R u42 Z2146 42),Z5550,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3024 63),(R Z6430 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4176,(R Z7130 u104 104),(R u79 Z647 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z4983 u76 76),(R (R Z7777 u44 44) u104 104),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2377,(R Z5749 u96 96),Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R Z6674 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4440,Z7240,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5115,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z5867,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,Z6818,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3733,(R Z6934 u70 70),Z160⟩,⟨(R u88 Z1165 88),Z4694,Z7444,(R u88 Z1165 88)⟩,⟨Z1977,(R (R Z5267 u84 84) u96 96),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6168,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4020,Z7047,(R u65 Z449 65)⟩,⟨Z1330,(R Z4866 u124 124),Z7689,Z1330⟩,⟨Z2230,Z5609,Z2230,Z2230⟩,⟨Z3124,Z6519,Z3124,Z3124⟩⟩,⟨⟨Z695,(R Z4236 u84 84),(R Z7156 u104 104),Z695⟩,⟨Z1494,(R (R Z5012 u38 38) u76 76),(R (R Z7818 u44 44) u104 104),Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5775,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6715 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u22 Z876 22),Z4496,(R Z7260 u44 44),(R u22 Z876 22)⟩,⟨Z1786,(R Z5142 u96 96),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6007,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3495,Z6838,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z6870,(R u65 Z29 65)⟩,⟨(R Z965 u84 84),(R Z4544 u96 96),Z7295,(R Z965 u84 84)⟩,⟨Z1831,Z5167,Z1831,Z1831⟩,⟨(R u49 Z2717 49),(R Z6064 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R Z6978 u70 70),(R u1 Z213 1)⟩,⟨Z1267,(R (R Z4740 u76 76) u96 96),(R Z7590 u104 104),Z1267⟩,⟨Z2039,(R (R Z5301 u84 84) u124 124),Z2039,Z2039⟩,⟨(R u113 Z2943 113),Z6234,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,(R (R Z4086 u38 38) u76 76),Z7096,Z512⟩,⟨Z1377,(R Z4911 u76 76),(R Z7734 u104 104),Z1377⟩,⟨Z2319,Z5682,Z2319,Z2319⟩,⟨Z3199,(R Z6583 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z735 15),Z4350,Z7191,(R u15 Z735 15)⟩,⟨(R u22 Z1518 22),(R Z5043 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2505 u104 104),(R (R Z5809 u38 38) u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3292 127),(R Z6743 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z6895 u70 70),(R u65 Z63 65)⟩,⟨Z1065,(R Z4602 u38 38),Z7360,Z1065⟩,⟨(R Z1892 u38 38),(R (R Z5224 u84 84) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6100 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,(R Z6999 u70 70),(R u79 Z334 79)⟩,⟨Z1297,(R Z4772 u84 84),Z7641,Z1297⟩,⟨Z2125,Z5509,Z2125,Z2125⟩,⟨Z2987,Z6328,Z2987,Z2987⟩⟩,⟨⟨(R Z587 u44 44),Z4144,Z7117,(R Z587 u44 44)⟩,⟨Z1405,(R (R Z4934 u76 76) u84 84),(R Z7753 u104 104),Z1405⟩,⟨Z2348,(R Z5726 u96 96),Z2348,Z2348⟩,⟨Z3219,(R (R Z6636 u44 44) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z755 79),Z4408,Z7226,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5067 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z5834,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R Z6772 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R Z6915 u70 70),(R u65 Z126 65)⟩,⟨(R u22 Z1096 22),Z4636,Z7423,(R u22 Z1096 22)⟩,⟨Z1922,(R Z5252 u84 84),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6147,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3980,(R (R Z7029 u44 44) u70 70),(R (R Z401 u70 70) u104 104)⟩,⟨Z1318,(R Z4836 u124 124),(R (R Z7668 u44 44) u104 104),Z1318⟩,⟨(R u42 Z2156 42),Z5577,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3057 127),Z6444,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,Z7135,(R u79 Z658 79)⟩,⟨Z1452,(R Z4990 u76 76),(R Z7789 u44 44),Z1452⟩,⟨Z2384,(R Z5755 u38 38),Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z6683 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4456,Z7246,(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5124,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5915,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3439,(R Z6822 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z164,Z3756,(R (R Z6939 u70 70) u104 104),Z164⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4704 u124 124),Z7459,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1989,(R Z5273 u84 84),Z1989,Z1989⟩,⟨(R (R Z2881 u24 24) u52 52),Z6192,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z459,Z4034,Z7052,Z459⟩,⟨Z1334,(R Z4871 u38 38),Z7693,Z1334⟩,⟨Z2238,Z5628,Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z6537,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z709,(R (R Z4248 u84 84) u124 124),Z7162,Z709⟩,⟨Z1499,(R (R Z5019 u76 76) u124 124),(R (R Z7826 u44 44) u104 104),Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5783,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6721 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4504,(R Z7267 u44 44),(R (R Z912 u84 84) u86 86)⟩,⟨Z1791,(R (R Z5146 u96 96) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z6015,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3512,Z6842,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z6849 u104 104),(R u1 Z18 1)⟩,⟨Z922,(R (R Z4518 u38 38) u96 96),(R (R Z7273 u44 44) u104 104),Z922⟩,⟨Z1808,Z5153,Z1808,Z1808⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6030 u70 70),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3762,(R Z6945 u70 70),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4716 u124 124),(R Z7482 u44 44),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2019,(R (R Z5281 u38 38) u84 84),Z2019,Z2019⟩,⟨(R u116 Z2886 116),(R Z6208 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4052 u76 76),Z7062,(R u42 Z475 42)⟩,⟨Z1339,Z4878,Z7711,Z1339⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5653 u96 96),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),(R Z6551 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4320,Z7172,(R Z719 u70 70)⟩,⟨(R u22 Z1505 22),(R (R Z5025 u38 38) u76 76),(R Z7836 u44 44),(R u22 Z1505 22)⟩,⟨(R Z2476 u44 44),(R Z5791 u38 38),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3264,(R Z6727 u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z6883,Z35⟩,⟨Z973,(R Z4556 u38 38),Z7331,Z973⟩,⟨(R u116 Z1852 116),Z5179,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2733 113),(R Z6079 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z6986 u70 70),(R u65 Z239 65)⟩,⟨Z1285,(R (R Z4749 u76 76) u124 124),(R Z7612 u104 104),Z1285⟩,⟨Z2050,(R Z5306 u84 84),Z2050,Z2050⟩,⟨(R u113 Z2955 113),Z6272,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4100 u76 76),Z7105,(R u15 Z531 15)⟩,⟨Z1390,(R (R Z4919 u76 76) u124 124),Z7740,Z1390⟩,⟨Z2330,(R Z5712 u96 96),Z2330,Z2330⟩,⟨Z3208,Z6597,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),Z4360,Z7196,(R u79 Z744 79)⟩,⟨Z1536,(R Z5050 u76 76),Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R (R Z5814 u38 38) u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,Z6752,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R Z6901 u70 70),(R u65 Z71 65)⟩,⟨(R Z1074 u86 86),(R Z4612 u38 38),Z7375,(R Z1074 u86 86)⟩,⟨Z1900,(R Z5232 u84 84),Z1900,Z1900⟩,⟨Z2793,Z6120,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R (R Z7009 u70 70) u104 104),(R u79 Z344 79)⟩,⟨Z1303,(R Z4778 u84 84),Z7650,Z1303⟩,⟨(R Z2134 u106 106),(R (R Z5533 u38 38) u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6404,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z618,(R Z4156 u38 38),Z7122,Z618⟩,⟨Z1410,(R (R Z4970 u38 38) u76 76),(R Z7761 u44 44),Z1410⟩,⟨(R u42 Z2355 42),(R Z5738 u96 96),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3224,Z6659,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z761 15),Z4422,(R Z7231 u104 104),(R u15 Z761 15)⟩,⟨Z1629,(R Z5072 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2540 113),Z5857,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,Z6782,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3710,(R Z6922 u70 70),Z139⟩,⟨(R Z1153 u24 24),Z4648,Z7433,(R Z1153 u24 24)⟩,⟨Z1967,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1967,Z1967⟩,⟨(R u127 Z2837 127),Z6155,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4000,Z7040,(R u1 Z426 1)⟩,⟨Z1323,(R (R Z4857 u96 96) u124 124),Z7677,Z1323⟩,⟨(R Z2212 u44 44),(R (R Z5599 u38 38) u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3075,(R Z6476 u44 44),Z3075,Z3075⟩⟩,⟨⟨Z676,(R Z4208 u84 84),Z7143,Z676⟩,⟨Z1479,(R (R Z5004 u76 76) u96 96),(R Z7803 u44 44),Z1479⟩,⟨(R Z2395 u106 106),(R Z5760 u38 38),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3247 63),Z6696,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4470 u96 96),Z7251,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1759 u106 106),Z5133,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2576 113),(R Z5954 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,Z6828,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z6861,(R u65 Z22 65)⟩,⟨Z939,(R Z4530 u96 96),Z7282,Z939⟩,⟨Z1814,(R Z5159 u38 38),Z1814,Z1814⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6042 u70 70),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3771,(R Z6970 u70 70),(R (R Z192 u76 76) u84 84)⟩,⟨Z1256,Z4726,(R Z7571 u104 104),Z1256⟩,⟨(R Z2027 u104 104),(R Z5286 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6215 u44 44),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z502,(R Z4068 u76 76),Z7070,Z502⟩,⟨Z1364,Z4894,(R Z7718 u44 44),Z1364⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5660 u96 96),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3175,Z6562,Z3175,Z3175⟩⟩,⟨⟨(R Z723 u70 70),Z4330,Z7179,(R Z723 u70 70)⟩,⟨(R u22 Z1511 22),(R Z5030 u76 76),(R Z7848 u44 44),(R u22 Z1511 22)⟩,⟨Z2492,(R Z5795 u38 38),Z2492,Z2492⟩,⟨(R u63 Z3268 63),Z6736,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z6888 u70 70),(R u1 Z39 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4582 u124 124),(R Z7338 u44 44),(R (R Z996 u24 24) u52 52)⟩,⟨Z1859,(R Z5185 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2744 113),(R (R Z6084 u44 44) u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3859,(R Z6991 u70 70),(R Z269 u38 38)⟩,⟨Z1289,Z4760,(R Z7626 u44 44),Z1289⟩,⟨(R Z2054 u38 38),(R (R Z5310 u84 84) u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2965,Z6290,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4116 u76 76) u124 124),Z7109,(R u79 Z556 79)⟩,⟨Z1398,(R (R (R Z4926 u76 76) u84 84) u96 96),Z7744,Z1398⟩,⟨Z2340,(R (R Z5717 u38 38) u96 96),Z2340,Z2340⟩,⟨Z3212,(R Z6611 u44 44),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z748 79),Z4368,Z7201,(R u79 Z748 79)⟩,⟨(R Z1549 u96 96),(R (R Z5054 u76 76) u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2527 113),(R Z5826 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z6756,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R Z6907 u70 70),(R u1 Z92 1)⟩,⟨(R u22 Z1083 22),(R Z4618 u38 38),(R Z7382 u104 104),(R u22 Z1083 22)⟩,⟨Z1907,(R Z5239 u84 84),Z1907,Z1907⟩,⟨(R Z2802 u86 86),Z6131,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z366,Z3882,(R (R (R Z7017 u44 44) u70 70) u104 104),Z366⟩,⟨Z1307,(R Z4783 u84 84),(R Z7655 u44 44),Z1307⟩,⟨(R u42 Z2143 42),(R (R Z5540 u96 96) u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3018,Z6420,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4170,Z7127,(R u15 Z634 15)⟩,⟨Z1414,(R (R Z4977 u76 76) u124 124),Z7770,Z1414⟩,⟨Z2364,(R Z5744 u96 96),Z2364,Z2364⟩,⟨Z3228,Z6669,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z765 15),(R Z4434 u38 38),Z7236,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z5864 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,Z6791,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z156,Z3719,(R (R Z6927 u44 44) u70 70),Z156⟩,⟨(R u88 Z1159 88),Z4684,Z7440,(R u88 Z1159 88)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5264 u84 84) u96 96),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2847 127),Z6164,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4008 u96 96),Z7044,(R u65 Z441 65)⟩,⟨Z1327,Z4863,Z7684,Z1327⟩,⟨Z2223,(R (R Z5606 u96 96) u124 124),Z2223,Z2223⟩,⟨(R (R Z3095 u44 44) u52 52),Z6512,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z691,(R Z4222 u84 84),(R Z7152 u104 104),Z691⟩,⟨Z1490,(R (R Z5009 u76 76) u96 96),(R Z7811 u44 44),Z1490⟩,⟨(R Z2400 u106 106),(R Z5766 u124 124),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3251 127),Z6712,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4482,Z7256,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5138 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2610 49),Z5994,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z6834 u44 44),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z6865 u104 104),(R u65 Z26 65)⟩,⟨Z960,(R Z4538 u96 96),Z7288,Z960⟩,⟨Z1819,(R (R Z5163 u38 38) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2705 49),(R Z6061 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R Z6974 u70 70),(R u1 Z201 1)⟩,⟨Z1262,(R (R Z4734 u76 76) u84 84),Z7578,Z1262⟩,⟨Z2036,(R Z5298 u84 84),Z2036,Z2036⟩,⟨(R u49 Z2921 49),Z6227,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4076 u76 76),Z7080,(R (R Z509 u76 76) u106 106)⟩,⟨Z1371,(R Z4901 u124 124),(R Z7726 u44 44),Z1371⟩,⟨Z2313,(R Z5672 u38 38),Z2313,Z2313⟩,⟨Z3194,(R Z6574 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z731 15),Z4340,Z7186,(R u15 Z731 15)⟩,⟨(R u22 Z1515 22),(R (R Z5034 u76 76) u124 124),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2502 u104 104),(R Z5806 u38 38),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3272 63),Z6740,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z6892 u70 70),(R u1 Z43 1)⟩,⟨Z1038,(R Z4592 u38 38),(R Z7355 u104 104),Z1038⟩,⟨Z1871,(R Z5190 u124 124),Z1871,Z1871⟩,⟨(R u22 Z2757 22),(R Z6094 u70 70),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R Z6995 u70 70),(R u15 Z320 15)⟩,⟨Z1293,(R Z4766 u124 124),(R Z7636 u104 104),Z1293⟩,⟨Z2109,(R Z5429 u124 124),Z2109,Z2109⟩,⟨(R u42 Z2979 42),Z6310,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z576,Z4132,(R Z7113 u44 44),Z576⟩,⟨Z1402,(R (R Z4931 u76 76) u84 84),(R (R Z7749 u44 44) u104 104),Z1402⟩,⟨Z2344,(R (R Z5722 u38 38) u96 96),Z2344,Z2344⟩,⟨Z3216,Z6627,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z752 79),(R Z4380 u96 96),Z7219,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5063 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z5831,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z6763,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z6911 u70 70),(R u65 Z116 65)⟩,⟨(R u22 Z1093 22),Z4630,Z7397,(R u22 Z1093 22)⟩,⟨Z1918,(R (R Z5245 u84 84) u124 124),Z1918,Z1918⟩,⟨Z2806,Z6140,Z2806,Z2806⟩⟩,⟨⟨(R Z379 u24 24),Z3886,(R (R Z7022 u44 44) u70 70),(R Z379 u24 24)⟩,⟨Z1315,(R Z4827 u96 96),(R Z7662 u44 44),Z1315⟩,⟨(R u42 Z2153 42),(R (R Z5557 u38 38) u124 124),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3025 63),(R Z6431 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4178,Z7131,(R u79 Z648 79)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z4987 u76 76),(R Z7781 u104 104),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2378,(R (R Z5750 u96 96) u124 124),Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R Z6675 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4448,(R Z7241 u104 104),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5116 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5869 u124 124),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3434,Z6819,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3735,(R Z6935 u70 70),Z161⟩,⟨Z1171,Z4696,(R Z7446 u104 104),Z1171⟩,⟨Z1978,(R (R Z5268 u38 38) u84 84),Z1978,Z1978⟩,⟨Z2855,Z6170,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z4026,(R Z7048 u44 44),(R u65 Z450 65)⟩,⟨Z1331,Z4867,(R Z7690 u104 104),Z1331⟩,⟨Z2235,(R Z5621 u38 38),Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z6520,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z703,(R Z4238 u84 84),(R Z7157 u104 104),Z703⟩,⟨Z1495,(R Z5013 u76 76),(R Z7819 u104 104),Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5779,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6716 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u22 Z877 22),Z4498,Z7261,(R u22 Z877 22)⟩,⟨Z1787,(R Z5143 u96 96),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6008,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3496,Z6839,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,Z6873,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z4548 u96 96) u124 124),Z7296,(R Z966 u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5168,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u49 Z2719 49),(R Z6066 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z6980 u70 70),(R u65 Z232 65)⟩,⟨Z1268,(R (R Z4742 u38 38) u76 76),Z7595,Z1268⟩,⟨Z2040,(R Z5302 u84 84),Z2040,Z2040⟩,⟨(R u113 Z2946 113),Z6242,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4088 u38 38) u76 76),Z7097,(R u15 Z513 15)⟩,⟨Z1381,(R (R Z4912 u38 38) u76 76),Z7735,Z1381⟩,⟨Z2326,Z5694,Z2326,Z2326⟩,⟨Z3200,(R Z6584 u44 44),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z737 15),Z4352,Z7192,(R u15 Z737 15)⟩,⟨Z1519,(R (R Z5045 u76 76) u124 124),Z1519,Z1519⟩,⟨(R u49 Z2509 49),(R Z5810 u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z6744,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R (R Z6896 u44 44) u70 70),(R u65 Z64 65)⟩,⟨Z1069,(R Z4604 u38 38),Z7361,Z1069⟩,⟨(R Z1893 u38 38),(R Z5225 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,Z6103,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R Z7000 u70 70),(R u79 Z335 79)⟩,⟨Z1298,(R (R Z4773 u84 84) u96 96),(R Z7645 u104 104),Z1298⟩,⟨Z2128,(R Z5519 u124 124),Z2128,Z2128⟩,⟨Z2998,(R Z6330 u44 44),Z2998,Z2998⟩⟩,⟨⟨(R Z588 u44 44),(R Z4146 u96 96),Z7118,(R Z588 u44 44)⟩,⟨Z1406,(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z7754 u44 44),Z1406⟩,⟨(R u42 Z2349 42),(R Z5727 u96 96),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3220,(R Z6652 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z757 79),Z4410,Z7227,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5068 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z5837 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z6774 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R Z6916 u70 70),(R u65 Z127 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4640,Z7424,(R (R u22 Z1098 22) u24 24)⟩,⟨Z1923,(R Z5255 u84 84),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6148,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,(R Z3982 u84 84),(R (R Z7030 u44 44) u70 70),Z406⟩,⟨Z1319,Z4845,(R Z7671 u104 104),Z1319⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z5579 u124 124),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u127 Z3061 127),Z6448,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4188,Z7136,(R u79 Z659 79)⟩,⟨Z1454,(R (R Z4993 u38 38) u76 76),(R Z7790 u44 44),Z1454⟩,⟨Z2388,(R Z5756 u38 38),Z2388,Z2388⟩,⟨(R u63 Z3239 63),(R Z6684 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z811,Z4457,Z7247,Z811⟩,⟨Z1712,(R Z5127 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z5931,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z6823,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z165,Z3758,(R Z6940 u70 70),Z165⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4708,(R (R Z7469 u44 44) u104 104),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2001,(R (R Z5275 u84 84) u124 124),Z2001,Z2001⟩,⟨(R (R Z2882 u24 24) u52 52),Z6194,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u42 Z463 42),Z4036,Z7056,(R u42 Z463 42)⟩,⟨Z1335,(R Z4872 u38 38),Z7695,Z1335⟩,⟨Z2240,(R Z5630 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3152 127),Z6539,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z710,(R Z4250 u84 84),(R Z7163 u44 44),Z710⟩,⟨Z1500,(R Z5020 u76 76),(R Z7829 u104 104),Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5784 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6722 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4506 u124 124),Z7268,(R (R Z913 u84 84) u86 86)⟩,⟨Z1796,(R Z5147 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2635 113),Z6016,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3515,(R Z6843 u44 44),Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37162 ok37162)
