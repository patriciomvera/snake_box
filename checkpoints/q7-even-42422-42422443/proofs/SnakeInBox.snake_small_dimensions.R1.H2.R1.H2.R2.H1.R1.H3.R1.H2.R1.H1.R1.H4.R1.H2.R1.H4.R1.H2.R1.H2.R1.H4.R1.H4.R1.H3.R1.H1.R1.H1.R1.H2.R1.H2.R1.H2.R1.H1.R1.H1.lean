import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s39394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549845) (lf 6493992585651732906004) (lf 57349)) (node (lf 103914386186389) (lf 107212988088350) (lf 103914386186389) (lf 103914386186389)) (node (lf 132504104607913) (lf 86871083253790) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933395) (lf 8855247897879028072492) (lf 5704933395) (lf 5704933395))) (node (node (lf 9740205143286557491204) (lf 16980517057) (lf 90170691190816) (lf 9740205143286557491204)) (node (lf 88521357631641) (lf 954870333855924252) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026805) (lf 6346382606463792283672) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232909938719) (lf 9372080998813587701818) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 114908697043081) (lf 3457325) (lf 1605700) (lf 114908697043081)) (node (lf 3154452519) (lf 1080971124496269356) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 9297933718055750565916) (lf 17114325179) (lf 17114325179)) (node (lf 7449927779) (lf 122054918258696) (lf 7449927779) (lf 7449927779))) (node (node (lf 10268893319) (lf 3490135) (lf 10268893319) (lf 10268893319)) (node (lf 103915460010125) (lf 1135023667417153620) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 8855211861385427648542) (lf 14027399305) (lf 14027399305)) (node (lf 110620845065368920025317422) (lf 107761535320076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1597575) (lf 8255266875) (lf 7674638249566820237332) (lf 1597575)) (node (lf 52229017165847) (lf 123154967126112) (lf 52229017165847) (lf 52229017165847)) (node (lf 101716973625493) (lf 94567664648236) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295802005) (lf 9371900847131911159852) (lf 14295802005) (lf 14295802005))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 8191237162221244547104) (lf 7379454317793767399558)) (node (lf 123708011454609) (lf 878294296917508126) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570810925) (lf 7379481339386699038744) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556818464) (lf 9372081013107238862932) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1812111379) (lf 3473719) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 22542605918217) (lf 900827139937992756) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691323553) (lf 7822257242551085383708) (lf 106115691323553) (lf 106115691323553)) (node (lf 131956832239816) (lf 129751499767816) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 10330428900450345598996) (lf 3457383) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 61027123585039) (lf 1080989264223535204) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925339) (lf 1080950780041494558) (lf 1925339) (lf 1925339)) (node (lf 62129856716849) (lf 84671925010446) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483200005) (lf 1711436586065756220) (lf 87971265249306) (lf 2483200005)) (node (lf 105014166282383) (lf 878288798956634136) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564839) (lf 102264246042682) (lf 1564839) (lf 1564839)) (node (lf 15101255833) (lf 9297996778346138517550) (lf 15101255833) (lf 15101255833))) (node (node (lf 6346382602072256233604) (lf 3326223) (lf 7231916400593078714404) (lf 6346382602072256233604)) (node (lf 24741763391523) (lf 1135014319085289502) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138605) (lf 7084261378811794538524) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 78074452492296) (lf 7181492323) (lf 7181492323))) (node (node (lf 46732801187861) (lf 3547567) (lf 130854501072956) (lf 46732801187861)) (node (lf 11879653543) (lf 1026927929907249210) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 8855392004271011168284) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 8707529812508821061644) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416458905) (lf 3391859) (lf 12416458905) (lf 12416458905)) (node (lf 1071961176664227982) (lf 1144052856904466556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 8855220874082240544808) (lf 778319) (lf 778319)) (node (lf 16175177937) (lf 114358739402766) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2617319431) (lf 17114816751) (lf 96767358402586) (lf 2617319431)) (node (lf 1318945) (lf 1144021517937393688) (lf 1318945) (lf 1318945)) (node (lf 12953526441) (lf 1026938372449140822) (lf 12953526441) (lf 12953526441)) (node (lf 6107586587) (lf 8855337974269622157364) (lf 6107586587) (lf 6107586587))) (node (node (lf 7600770206283894702214) (lf 3490079) (lf 8707863092075386617892) (lf 7600770206283894702214)) (node (lf 99517413499043) (lf 1135014319756378152) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592315) (lf 7895963154052764991516) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426148) (lf 6936696422425988169736) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 130857722298476) (lf 6641530511650192507012)) (node (lf 59926672416805) (lf 1135014321366990912) (lf 59926672416805) (lf 59926672416805)) (node (lf 1468229558850879494) (lf 9298185919634883772444) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 139104127590605) (lf 8707601870102859120652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (node (lf 11216124835161333661736) (lf 1008892088102420508) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1513271052884099144) (lf 9371900844932887904296) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007267) (lf 8707800029585975410702) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 155655) (lf 16443416757) (lf 90169885884436) (lf 155655)) (node (lf 103914654638221) (lf 107214061830190) (lf 103914654638221) (lf 103914654638221)) (node (lf 8855301943827497320616) (lf 837761899331797032) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134419) (lf 837764096744439852) (lf 14430134419) (lf 14430134419))) (node (node (lf 84122371432583) (lf 139654890127552) (lf 114359947362336) (lf 84122371432583)) (node (lf 88521357598865) (lf 1026906486276390940) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064504365) (lf 6641539518842936737816) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 8486403099391829803072) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 97317584773257) (lf 3522863) (lf 1704016) (lf 97317584773257)) (node (lf 6912598055) (lf 1144021519279570988) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 7084333436405832597532) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 96766150443016) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671546503) (lf 3318163) (lf 10671546503) (lf 10671546503)) (node (lf 846773498580074636) (lf 1080981571400237142) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486246157188972554) (lf 8855247890182446678046) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203773485231) (lf 8707800028486463782924) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1335443) (lf 16980599003) (lf 103364025614356) (lf 1335443)) (node (lf 34636696870927) (lf 126456924602470) (lf 34636696870927) (lf 34636696870927)) (node (lf 846777897163456660) (lf 864786795630952494) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 9298185928430976794668) (lf 1761367) (lf 1761367))) (node (node (lf 221195) (lf 3293449) (lf 129753110380576) (lf 221195)) (node (lf 8265006124671624773776) (lf 878300893987373086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899919622172) (lf 8855247886883911794712) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843423) (lf 9372081023002843512934) (lf 1843423) (lf 1843423))) (node (node (lf 10403094675) (lf 3391803) (lf 8781532981377116962864) (lf 10403094675)) (node (lf 31338833158153) (lf 1026919680415924276) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171361) (lf 837755300651417628) (lf 106115557171361) (lf 106115557171361)) (node (lf 131956832010408) (lf 5460875833932270125068) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 10268893333) (lf 3195245) (lf 10268893333) (lf 10268893333)) (node (lf 97318524477583) (lf 1135032459752079460) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432133) (lf 6862963506918730334248) (lf 14027432133) (lf 14027432133)) (node (lf 1657386792661942320) (lf 87970459942926) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 10000343173) (lf 16980598973) (lf 6493992588950267789338) (lf 10000343173)) (node (lf 122606218076311) (lf 864774700667502616) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543157) (lf 1008916277358231624) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 900815591039369262) (lf 14295834777) (lf 14295834777))) (node (node (lf 7527046286980775231620) (lf 3227925) (lf 8781442902787499622436) (lf 7527046286980775231620)) (node (lf 55528894275619) (lf 783718703467708456) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472877) (lf 8264852999531353325596) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 8781289765007005958152) (lf 15772459235) (lf 15772459235))) (node (node (lf 83418980840616371454885892) (lf 3260741) (lf 122058944790596) (lf 83418980840616371454885892)) (node (lf 11879653541) (lf 1135014320964337722) (lf 11879653541) (lf 11879653541)) (node (lf 1459221259681832964) (lf 8265105201110486532124) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 59930565189677) (lf 6051252709085342334988) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 17044376608787) (lf 3375481) (lf 17044376608787) (lf 17044376608787)) (node (lf 62125695688749) (lf 1080947483117223960) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989263) (lf 8412553059507934543912) (lf 6375989263) (lf 6375989263)) (node (lf 132507057660081) (lf 96766553096206) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 122887) (lf 17114587327) (lf 103364428267546) (lf 122887)) (node (lf 35736342749209) (lf 878294296783290396) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371881811994) (lf 1080987065535823968) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16846151899) (lf 9298059835337991585850) (lf 16846151899) (lf 16846151899))) (node (node (lf 79724190736521) (lf 3359011) (lf 114361021104176) (lf 79724190736521)) (node (lf 125906229469349) (lf 810742500255236140) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341807) (lf 8855193845887406506012) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 90169080578056) (lf 15369789605) (lf 15369789605))) (node (node (lf 7822230220957683957892) (lf 3293521) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538124849165) (lf 1008916280780783688) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 1080949680529866780) (lf 5436416069) (lf 5436416069)) (node (lf 8855504637150434525356) (lf 107761535320076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944730714125) (lf 3383707) (lf 15944730714125) (lf 15944730714125)) (node (lf 106114751783081) (lf 85771571626012) (lf 106114751783081) (lf 106114751783081)) (node (lf 132505178579089) (lf 1144006672785539112) (lf 132505178579089) (lf 132505178579089)) (node (lf 137455329886418) (lf 8781713106670514438158) (lf 137455329886418) (lf 137455329886418))))) (node (node (node (node (lf 1106053) (lf 25233924152) (lf 103364025614356) (lf 1106053)) (node (lf 846764701413228692) (lf 107214867136570) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8855301943827363070096) (lf 783720902826508332) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 64327135043605) (lf 8855301941074556616748) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 92919001391241) (lf 138554573062336) (lf 7674638256163890004000) (lf 92919001391241)) (node (lf 123708011454623) (lf 1080949681804935196) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860077) (lf 8855148807692109463576) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 8855446071655795523656) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 6493974569610265067656) (lf 3326257) (lf 1818718) (lf 6493974569610265067656)) (node (lf 15503532199) (lf 1026916381881040942) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 8264925057125391384604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504023721) (lf 103363220307976) (lf 15504023721) (lf 15504023721))) (node (node (lf 1253401) (lf 3342691) (lf 1253401) (lf 1253401)) (node (lf 1062952877763625100) (lf 1026943869671735392) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925325) (lf 8855337962174994251806) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017710) (lf 8781650055176219508748) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1089541) (lf 17114816699) (lf 8781532965983954173972) (lf 1089541)) (node (lf 52231030431759) (lf 13087408248) (lf 52231030431759) (lf 52231030431759)) (node (lf 1098981675319459988) (lf 1008905282241953844) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967038163) (lf 1135001672419835948) (lf 14967038163) (lf 14967038163))) (node (node (lf 1155085) (lf 3244301) (lf 103365099356196) (lf 1155085)) (node (lf 2617548835) (lf 900827138461597726) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 8855337958876459368472) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321377) (lf 1144052852273938552) (lf 15101321377) (lf 15101321377))) (node (node (lf 945840594210685075) (lf 3178813) (lf 8781587024572645507120) (lf 945840594210685075)) (node (lf 10920688686960707141640) (lf 1135014320561684532) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953559201) (lf 8265006121918684200988) (lf 12953559201) (lf 12953559201)) (node (lf 7315742819) (lf 78074720927756) (lf 7315742819) (lf 7315742819))) (node (node (lf 88520954912905) (lf 3162479) (lf 88520954912905) (lf 88520954912905)) (node (lf 131403519221903) (lf 1080990367493259366) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 7895981175048344272936) (lf 13758931085) (lf 13758931085)) (node (lf 132507192107185) (lf 6936714440123032567822) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11074117765) (lf 16980484285) (lf 96767358402586) (lf 11074117765)) (node (lf 122606218043535) (lf 1008889888743620632) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543129) (lf 109960827437128) (lf 4362543129) (lf 4362543129)) (node (lf 123159665344664) (lf 1008901982096457774) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 9961593105863866925062) (lf 3408153) (lf 8707745998485074772004) (lf 9961593105863866925062)) (node (lf 55528088969221) (lf 878307491728326696) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100905971869) (lf 9297870667660967264284) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 6936642379230459625480) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 3211591) (lf 8781713136357328388164) (lf 117108257235091)) (node (lf 101716705222793) (lf 963877535526600768) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 8486511165991677591580) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792429613) (lf 87970325725196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957989897477251082) (lf 3473785) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35737416605737) (lf 774704907478728732) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448463) (lf 7379562412976084877352) (lf 14027448463) (lf 14027448463)) (node (lf 16174948529) (lf 103363622961166) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 10134560903) (lf 1148555359906676926) (lf 114359544709146) (lf 10134560903)) (node (lf 53328528777241) (lf 878297595318222876) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 1080989264559079524) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 1026922977675739194) (lf 1826911) (lf 1826911))) (node (node (lf 88520417992841) (lf 3309861) (lf 130853695766576) (lf 88520417992841)) (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 6420241642551826022428) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 8191093033839028895752) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (node (lf 11068532865974057410596) (lf 109964249989192) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027399365) (lf 1144000075715772444) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477269) (lf 3506559) (lf 33537319477269) (lf 33537319477269)) (node (lf 132503030849681) (lf 774706006990356510) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906966728) (lf 7379481350381815316524) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121131093) (lf 8781343814799604269076) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1597573) (lf 8389615707) (lf 122055723565076) (lf 1597573)) (node (lf 1302559) (lf 109964250185800) (lf 1302559) (lf 1302559)) (node (lf 11363716799950966136852) (lf 963864887921655852) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14295916741) (lf 8412670155297269645356) (lf 14295916741) (lf 14295916741))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 103364830920736) (lf 6198790635083801870468)) (node (lf 123705863938193) (lf 1134992877333479452) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311925) (lf 6420241640352802766872) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 9298185950421209350228) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7674638256168252850312) (lf 3522869) (lf 130856782774366) (lf 7674638256168252850312)) (node (lf 15503581351) (lf 107214061633582) (lf 15503581351) (lf 15503581351)) (node (lf 11806208974138999439392) (lf 9297942725255005323292) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16175112393) (lf 8781532959386884407304) (lf 16175112393) (lf 16175112393))) (node (node (lf 18143619751945) (lf 3457381) (lf 18143619751945) (lf 18143619751945)) (node (lf 34637904994319) (lf 1135030260728823904) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925327) (lf 1008893186003435550) (lf 1925327) (lf 1925327)) (node (lf 9372022478413690945710) (lf 81373390077966) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 4630585349) (lf 68727732019261) (lf 129752305074196) (lf 4630585349)) (node (lf 105014166282395) (lf 139651064135806) (lf 105014166282395) (lf 105014166282395)) (node (lf 1396149973103722518) (lf 1008908580776837178) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15101255893) (lf 8264952088618760306734) (lf 15101255893) (lf 15101255893))) (node (node (lf 9887652997285959254020) (lf 3162383) (lf 122056797306916) (lf 9887652997285959254020)) (node (lf 15235063971) (lf 1026907585788018718) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 6198817663272125448220) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101206689) (lf 76974940848136) (lf 15101206689) (lf 15101206689))) (node (node (lf 46731190509587) (lf 3375425) (lf 8781650074967428808752) (lf 46731190509587)) (node (lf 97318121824421) (lf 954870335869190202) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953460897) (lf 900805695434719260) (lf 12953460897) (lf 12953460897)) (node (lf 16040960235) (lf 81373255860236) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876937) (lf 3441009) (lf 10268876937) (lf 10268876937)) (node (lf 1071961176731410598) (lf 1135039060579942512) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 663631) (lf 9371720700947792756776) (lf 663631) (lf 663631)) (node (lf 16175194321) (lf 8781388847497343172622) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13221798021) (lf 1720444884832075870) (lf 129752707727386) (lf 13221798021)) (node (lf 8191210140627843104918) (lf 1080971123154092056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120639513) (lf 1026937272937513044) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9372080992216517935150) (lf 1794139) (lf 1794139))) (node (node (lf 96216999387271) (lf 3195163) (lf 8781587017975575740452) (lf 96216999387271)) (node (lf 88255274378863047984037892) (lf 1026927928699289640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697948) (lf 6862945485923151052828) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328745918533) (lf 84671522357256) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 99516071190661) (lf 3195211) (lf 8781650092559614853200) (lf 99516071190661)) (node (lf 6789194545579406164104) (lf 1035935129564659776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 9371954881531346681884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639781) (lf 7231862344203410636812) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8043492070650799079562) (lf 3219847) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11215908654132681343016) (lf 864776900026302492) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1712209) (lf 8486457129393218813992) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 8191237152325639897102) (lf 1007699) (lf 1007699)))) (node (node (node (lf 747680011046158471) (lf 17114734817) (lf 130852219371546) (lf 747680011046158471)) (node (lf 87046201075363972919820312) (lf 878307490923020316) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1126004373065261210) (lf 1080990364070707302) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 69825498701911) (lf 9298239979323086733370) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 114909770817679) (lf 3457321) (lf 122058407919676) (lf 114909770817679)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 8264916049926136627228) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 103363220307976) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5838725143) (lf 3359063) (lf 5838725143) (lf 5838725143)) (node (lf 130304007577765) (lf 1026937272601968724) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 8264898036627138740254) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574767) (lf 96766418878476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88521223397525) (lf 107212585435160) (lf 88521223397525) (lf 88521223397525)) (node (lf 106114751766673) (lf 963857191340261406) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906933904) (lf 8855220876281263800364) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389566517) (lf 87970862596116) (lf 8389566517) (lf 8389566517)))))) (node (node (node (node (node (lf 155653) (lf 16980549813) (lf 6936714443421567451156) (lf 155653)) (node (lf 103914386186381) (lf 107213659177000) (lf 103914386186381) (lf 103914386186381)) (node (lf 132503030800529) (lf 1134993977180651550) (lf 132503030800529) (lf 132503030800529)) (node (lf 6107619411) (lf 7822257251347178405932) (lf 6107619411) (lf 6107619411))) (node (node (lf 9740205152082650513412) (lf 16980385985) (lf 96767761055776) (lf 9740205152082650513412)) (node (lf 88521357631633) (lf 963877533110681628) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738222026797) (lf 7084252369413516525592) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451359) (lf 7822320312737077985344) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 97317584773261) (lf 3359023) (lf 122058944790596) (lf 97317584773261)) (node (lf 6912548903) (lf 107213927415852) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 9371720694350722990108) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 129751499767816) (lf 7449927719) (lf 7449927719))) (node (node (lf 14429659287) (lf 3539287) (lf 14429659287) (lf 14429659287)) (node (lf 130304812884133) (lf 1008923977362178134) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646729) (lf 783713204634501150) (lf 1646729) (lf 1646729)) (node (lf 110621361578709332567638062) (lf 8707745985290935238668) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1204363) (lf 8255135803) (lf 96766955749396) (lf 1204363)) (node (lf 34636831121423) (lf 123158389719136) (lf 34636831121423) (lf 34636831121423)) (node (lf 103915996881045) (lf 1135001673762045996) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416725) (lf 8855401020266358947884) (lf 16443416725) (lf 16443416725))) (node (node (lf 7379454317793767399556) (lf 3178761) (lf 114359947362336) (lf 7379454317793767399556)) (node (lf 7084274890716363292816) (lf 774706006654812190) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810909) (lf 8855220865286147522584) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457250336) (lf 1080987063925211232) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5570207763) (lf 3506487) (lf 107763951239216) (lf 5570207763)) (node (lf 26940786663433) (lf 954870335466537012) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575601) (lf 8264979100320919928860) (lf 12953575601) (lf 12953575601)) (node (lf 131956832239784) (lf 130851011411976) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10330428896601853558792) (lf 3506535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11142112670088899641358) (lf 1080989267981631588) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794187) (lf 9298239963929923944478) (lf 1794187) (lf 1794187)) (node (lf 62129722499121) (lf 87970459942926) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630683653) (lf 1711436586065690684) (lf 7231844337501482516506) (lf 4630683653)) (node (lf 122606352326799) (lf 878296495538143256) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564823) (lf 1135009370343440442) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 7379562416274619760686) (lf 14430052505) (lf 14430052505))) (node (node (lf 7526974222789667537028) (lf 3358995) (lf 96768029491236) (lf 7526974222789667537028)) (node (lf 29139809902627) (lf 1144021518340046878) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 7379409283991684235292) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913024035) (lf 6493893499862860808200) (lf 6913024035) (lf 6913024035))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 114362363281476) (lf 83417800140907063963435012)) (node (lf 11342766217) (lf 1080971125435793466) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 954848890963263516) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 6051225687487578062860) (lf 1941613) (lf 1941613))) (node (node (lf 12416393353) (lf 3473779) (lf 12416393353) (lf 12416393353)) (node (lf 1450033) (lf 756688309945958424) (lf 1450033) (lf 1450033)) (node (lf 909391) (lf 7084360464600666636328) (lf 909391) (lf 909391)) (node (lf 16175177905) (lf 1163278) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 73735) (lf 17114816735) (lf 8191147086930162090010) (lf 73735)) (node (lf 18144022470681) (lf 711654512359882780) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526425) (lf 1080981567977685078) (lf 12953526425) (lf 12953526425)) (node (lf 8255135771) (lf 8855446060660679245876) (lf 8255135771) (lf 8255135771))) (node (node (lf 7600842263877932630150) (lf 3211553) (lf 8781650068370359042084) (lf 7600842263877932630150)) (node (lf 125906229436579) (lf 1144021519011135528) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 8264898035527627112476) (lf 4362592303) (lf 4362592303)) (node (lf 13134604253569890156580) (lf 7231844327605877866504) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 8781713150650979549278) (lf 7822122132367603810436)) (node (lf 33538393350157) (lf 1144021520621748288) (lf 33538393350157) (lf 33538393350157)) (node (lf 1468229559387750406) (lf 9371972895929856196636) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 139104127590573) (lf 8781388846397831544844) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143888236565) (lf 3473789) (lf 18143888236565) (lf 18143888236565)) (node (lf 97318524526761) (lf 1026906486611935260) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513271053890756686) (lf 8855446054063609479208) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007251) (lf 122055320911886) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 286727) (lf 25233924212) (lf 8707601874500905631764) (lf 286727)) (node (lf 103914386137229) (lf 98965711314996) (lf 103914386137229) (lf 103914386137229)) (node (lf 8855234388183685070992) (lf 900812294115098664) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8043744303020015894674) (lf 9297996777246626889772) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 110511187370119) (lf 139654889996480) (lf 1310752) (lf 110511187370119)) (node (lf 106113677910169) (lf 1026927927893983260) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 7084261376612771282968) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 8855337980866691924032) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 114909770817673) (lf 3178801) (lf 122059750096976) (lf 114909770817673)) (node (lf 11342766243) (lf 878307492130979886) (lf 11342766243) (lf 11342766243)) (node (lf 35738356162593) (lf 7379481341585722294300) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857387704486) (lf 8191147077034557440008) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 14429708439) (lf 3440993) (lf 14429708439) (lf 14429708439)) (node (lf 1062952877965025444) (lf 117660831383638) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695949) (lf 7379562407478526738462) (lf 1695949) (lf 1695949)) (node (lf 140203773452463) (lf 122055186694156) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1597587) (lf 16980598971) (lf 8781496937186935144468) (lf 1597587)) (node (lf 52228882915343) (lf 131951060148336) (lf 52228882915343) (lf 52228882915343)) (node (lf 1098981675520925860) (lf 900815592649981998) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376054867) (lf 1080958476622889004) (lf 6376054867) (lf 6376054867))) (node (node (lf 1155211) (lf 3326217) (lf 130852622024736) (lf 1155211)) (node (lf 8265006124671624741008) (lf 878304192522305566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714816837451367415836) (lf 7379562404179991855128) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101321377) (lf 1135039055815180400) (lf 15101321377) (lf 15101321377))) (node (node (lf 14161191059) (lf 3440955) (lf 114361021104176) (lf 14161191059)) (node (lf 31339370061833) (lf 1026927929504596020) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559225) (lf 9297996768450533867548) (lf 12953559225) (lf 12953559225)) (node (lf 131956697792680) (lf 78074720927756) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 88520954929289) (lf 3244397) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403519221927) (lf 1135032463510175844) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513101) (lf 7084324435803647606824) (lf 15906513101) (lf 15906513101)) (node (lf 1657386792527724592) (lf 8707583856803861233678) (lf 1657386792527724592) (lf 1657386792527724592)))) (node (node (node (lf 11074084997) (lf 139105067180221) (lf 6936714446720102334490) (lf 11074084997)) (node (lf 105014032031887) (lf 878307490654584856) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825639449) (lf 1026930675867746376) (lf 3825639449) (lf 3825639449)) (node (lf 15101141145) (lf 9298059828740921819182) (lf 15101141145) (lf 15101141145))) (node (node (lf 1171471) (lf 3277077) (lf 103365099356196) (lf 1171471)) (node (lf 29140078370853) (lf 878297596123529256) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 8412426952121298173980) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789603) (lf 5903624711100845686792) (lf 15369789603) (lf 15369789603))) (node (node (lf 83418980840616371656237060) (lf 3293509) (lf 129755526299716) (lf 83418980840616371656237060)) (node (lf 101716168319113) (lf 1144021520219095098) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910847266820) (lf 963856090218020892) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 68727060930661) (lf 87970325725196) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 32437673631771) (lf 3408249) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622121) (lf 83572548370456) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 8855274917277769089064) (lf 7449731087) (lf 7449731087)) (node (lf 1974481) (lf 8191147080333092323342) (lf 1974481) (lf 1974481)))) (node (node (node (lf 188423) (lf 140204578824415) (lf 107762474844186) (lf 188423)) (node (lf 53328528793625) (lf 774704907143184412) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414197357364871227) (lf 123154966970464) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14967070875) (lf 954865383637680186) (lf 14967070875) (lf 14967070875))) (node (node (lf 88520417992845) (lf 3522851) (lf 1441840) (lf 88520417992845)) (node (lf 125905424130181) (lf 878300894926897196) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228341791) (lf 756690507358601244) (lf 4228341791) (lf 4228341791)) (node (lf 125909316706469) (lf 6936714436824497684488) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 59927477723173) (lf 1026930679290298440) (lf 59927477723173) (lf 59927477723173)) (node (lf 4899512329) (lf 9298239962830412316700) (lf 4899512329) (lf 4899512329)) (node (lf 9298240007368015970476) (lf 114358605185036) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 33537051025429) (lf 3408255) (lf 33537051025429) (lf 33537051025429)) (node (lf 97318524493969) (lf 1134992877669023772) (lf 97318524493969) (lf 97318524493969)) (node (lf 123709085524113) (lf 9372080988917983051816) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1138821) (lf 2056315) (lf 107762072190996) (lf 1138821)) (node (lf 846764701413228684) (lf 105562781081664) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1482805) (lf 837764098355052588) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304900) (lf 8412616112101741101100) (lf 1531287650685304900) (lf 1531287650685304900))) (node (node (lf 110511187435657) (lf 3162371) (lf 96767761055776) (lf 110511187435657)) (node (lf 88521223381137) (lf 1080971123422527516) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723570860061) (lf 711652312061558808) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 1080973869785677896) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7674566190327676371080) (lf 3375413) (lf 1933420) (lf 7674566190327676371080)) (node (lf 11745419427) (lf 1026927929101942830) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238779568160) (lf 8412499009715336232988) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175128777) (lf 8707709954294892953608) (lf 16175128777) (lf 16175128777))) (node (node (lf 18143619768341) (lf 3375461) (lf 18143619768341) (lf 18143619768341)) (node (lf 8707709976289488437388) (lf 1026943873429831776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679499) (lf 954849990474891294) (lf 1679499) (lf 1679499)) (node (lf 8855513644349823500462) (lf 8781713105571002810380) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 872488965) (lf 16846250171) (lf 114359142055956) (lf 872488965)) (node (lf 86441664369572614550798358) (lf 138548129915004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 1080962876280012852) (lf 516153) (lf 516153)) (node (lf 14430134423) (lf 1144008871808794668) (lf 14430134423) (lf 14430134423))) (node (node (lf 1206980094170578948) (lf 3260685) (lf 107763145932836) (lf 1206980094170578948)) (node (lf 6644080675) (lf 963877533244899358) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472891) (lf 8855446045267516456984) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843409) (lf 6051162634893771505672) (lf 1843409) (lf 1843409))) (node (node (lf 1220629) (lf 3195197) (lf 122057602613296) (lf 1220629)) (node (lf 10920724715757726105608) (lf 1144021519816441908) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115288670369) (lf 8855301932278463594524) (lf 106115288670369) (lf 106115288670369)) (node (lf 8255283307) (lf 8707502790911056789516) (lf 8255283307) (lf 8255283307))) (node (node (lf 101715631349909) (lf 3211631) (lf 101715631349909) (lf 101715631349909)) (node (lf 131403384938639) (lf 126456924405862) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 8412490009113151242280) (lf 15906480269) (lf 15906480269)) (node (lf 1974511) (lf 7674584203072756809742) (lf 1974511) (lf 1974511)))) (node (node (node (lf 13221601413) (lf 139104664527037) (lf 103364428267546) (lf 13221601413)) (node (lf 122608365592719) (lf 1008913529116033048) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120705081) (lf 1135017066924834888) (lf 8120705081) (lf 8120705081)) (node (lf 117661972889752) (lf 9298185929530488422446) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 9961593105864873598986) (lf 3490073) (lf 114360215797796) (lf 9961593105864873598986)) (node (lf 55528894341157) (lf 900827139132686376) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905906333) (lf 9371657643955939688476) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162520133) (lf 81372987424776) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 86321931657349) (lf 3227975) (lf 122059750096976) (lf 86321931657349)) (node (lf 12416589993) (lf 1008911878976176192) (lf 12416589993) (lf 12416589993)) (node (lf 7822338331541218279556) (lf 8855446047466539712540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429734148749317144620) (lf 8781370831999322030092) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 102815008792731) (lf 3506553) (lf 102815008792731) (lf 102815008792731)) (node (lf 62125695672361) (lf 783712106733486108) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040845519) (lf 8265042157312772997160) (lf 16040845519) (lf 16040845519)) (node (lf 1007733) (lf 8191201123528620867598) (lf 1007733) (lf 1007733)))) (node (node (node (lf 11208302727) (lf 17114833137) (lf 8781587012478017601562) (lf 11208302727)) (node (lf 53330676293661) (lf 878300893853155356) (lf 53330676293661) (lf 53330676293661)) (node (lf 138001394393243) (lf 125353990226020) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690034775) (lf 1035930176930496570) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 97316511015049) (lf 3375401) (lf 107764756545596) (lf 97316511015049)) (node (lf 8412526040113757855906) (lf 900827139401121836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 6641602571436743295004) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845))) (node (node (lf 5838675991) (lf 3473749) (lf 5838675991) (lf 5838675991)) (node (lf 90673421238059478307602444) (lf 1135017070347386952) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 9372080982320913285148) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 130851279847436) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 33537319477261) (lf 3539327) (lf 33537319477261) (lf 33537319477261)) (node (lf 106114751766697) (lf 783713206245113886) (lf 106114751766697) (lf 106114751766697)) (node (lf 8265082710607389065360) (lf 7822203208151649861676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121131061) (lf 87970862596116) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1138823) (lf 8389615675) (lf 129752305074196) (lf 1138823)) (node (lf 18144022454287) (lf 116557897359444) (lf 18144022454287) (lf 18144022454287)) (node (lf 11363716797751741415444) (lf 1008900884195442732) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14295916693) (lf 8855392013067104190508) (lf 14295916693) (lf 14295916693))) (node (node (lf 7379382255801213173892) (lf 3326211) (lf 8191201133424225517600) (lf 7379382255801213173892)) (node (lf 123708011454621) (lf 1135014318951071772) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221912093) (lf 7084324427007554584600) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 1080980466855444564) (lf 1843297) (lf 1843297))) (node (node (lf 7674638256168252833928) (lf 3359031) (lf 130857722298476) (lf 7674638256168252833928)) (node (lf 15503515783) (lf 1135014320159031342) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 9371729701549977747484) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175112361) (lf 114358336749576) (lf 16175112361) (lf 16175112361))) (node (node (lf 31338296188949) (lf 3359079) (lf 31338296188949) (lf 31338296188949)) (node (lf 61027123601455) (lf 1135030264486920288) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695883) (lf 8855464062964560855070) (lf 1695883) (lf 1695883)) (node (lf 1974385) (lf 8707529813608332689422) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409392645) (lf 68727329366077) (lf 130851816718356) (lf 1409392645)) (node (lf 122606352326811) (lf 702645114081869848) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564857) (lf 1026922979286351930) (lf 1564857) (lf 1564857)) (node (lf 14430150857) (lf 8855247898978539700270) (lf 14430150857) (lf 14430150857))) (node (node (lf 95118293082253) (lf 3211535) (lf 129753378816036) (lf 95118293082253)) (node (lf 15235080355) (lf 1026927928028200990) (lf 15235080355) (lf 15235080355)) (node (lf 103916399599773) (lf 6346391615862070296604) (lf 103916399599773) (lf 103916399599773)) (node (lf 1859683) (lf 8707493781512778776584) (lf 1859683) (lf 1859683))) (node (node (lf 29139004497941) (lf 3408193) (lf 107764756545596) (lf 29139004497941)) (node (lf 92919941079177) (lf 963877535123947578) (lf 92919941079177) (lf 92919941079177)) (node (lf 7121298999747529801888) (lf 9371846795140289593372) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906726115) (lf 6493920523659648335884) (lf 15906726115) (lf 15906726115))) (node (node (lf 12416393365) (lf 3457393) (lf 12416393365) (lf 12416393365)) (node (lf 1071953480082833550) (lf 1144046259834699888) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376005711) (lf 7379481348182792060968) (lf 6376005711) (lf 6376005711)) (node (lf 16175194289) (lf 96766553096206) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1105927) (lf 1720444884832075838) (lf 130852219371546) (lf 1105927)) (node (lf 8191210140627843104910) (lf 107212585238552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526453) (lf 1135023663994601556) (lf 12953526453) (lf 12953526453)) (node (lf 6376087635) (lf 8855274923874838855732) (lf 6376087635) (lf 6376087635))) (node (node (lf 96217938927759) (lf 3277083) (lf 122056797306916) (lf 96217938927759)) (node (lf 88255274414894044026257412) (lf 1080956278874701864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401632412) (lf 7084306414808068325404) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 64328745918501) (lf 8707556831907562078216) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 117108257235077) (lf 3260747) (lf 8781713142954398154832) (lf 117108257235077)) (node (lf 1417261) (lf 1080971125838446656) (lf 1417261) (lf 1417261)) (node (lf 6912925769) (lf 8486529180390187106332) (lf 6912925769) (lf 6912925769)) (node (lf 139104396091621) (lf 7674584201973245181964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8043618172539944263818) (lf 3375485) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11216124826914795126824) (lf 900805697045331996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192777) (lf 8855392010868080934952) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 8707745986390446866446) (lf 811091) (lf 811091)))) (node (node (node (lf 1122313) (lf 17114734785) (lf 8781713113267584204826) (lf 1122313)) (node (lf 10625756967207516225564) (lf 900805696709787676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 137451571470490) (lf 138548129792120) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332690001951) (lf 9372026955618059157562) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 114910844559503) (lf 3506473) (lf 129754989428796) (lf 114910844559503)) (node (lf 8412526040113757855876) (lf 1026915282369413164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114341567) (lf 8412490002516081475612) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 107761266884616) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 84023517438318590189256710) (lf 3408215) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915728511117) (lf 1026937276360065108) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 756691606870229022) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 8707655913298387664908) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88521223397517) (lf 85771571781660) (lf 88521223397517) (lf 88521223397517)) (node (lf 132504104607917) (lf 1008893187614048286) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609772716176) (lf 783720901215895596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852564565) (lf 8707583860102396117012) (lf 7852564565) (lf 7852564565)))))) (node (node (node (node (node (lf 286725) (lf 16443547861) (lf 7231862348601457147924) (lf 286725)) (node (lf 88521223348365) (lf 94567664803884) (lf 88521223348365) (lf 88521223348365)) (node (lf 132504104607889) (lf 1144001176435408926) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 8412553061706957799468) (lf 14430150867) (lf 14430150867))) (node (node (lf 9740205152083657170950) (lf 16175079617) (lf 103364830920736) (lf 9740205152083657170950)) (node (lf 106113677910173) (lf 1008892087766876188) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026781) (lf 8264843990133075312664) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 8265042170506912530496) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 114909770817677) (lf 3440943) (lf 129755526299716) (lf 114909770817677)) (node (lf 3154436131) (lf 1135001673426501676) (lf 3154436131) (lf 3154436131)) (node (lf 17114325167) (lf 6641611578635998052380) (lf 17114325167) (lf 17114325167)) (node (lf 1612349146651181094) (lf 130851011411976) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 10671546515) (lf 3490139) (lf 10671546515) (lf 10671546515)) (node (lf 130303739076749) (lf 1026938372113596502) (lf 130303739076749) (lf 130303739076749)) (node (lf 745551) (lf 9297942726354516951070) (lf 745551) (lf 745551)) (node (lf 132507192058031) (lf 8781532961585907662860) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1335435) (lf 17114833147) (lf 8781442893991406600212) (lf 1335435)) (node (lf 52229017165839) (lf 125353990381668) (lf 52229017165839) (lf 52229017165839)) (node (lf 134702859460757) (lf 1144008873016803372) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 8855446056262632734764) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 106507) (lf 3211529) (lf 8707800039481580060704) (lf 106507)) (node (lf 8264866511433774596240) (lf 878296495940796446) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570745373) (lf 783709906099617816) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556703776) (lf 1135032458745413732) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 10109185061857406386195) (lf 3522871) (lf 8191237171017337569328) (lf 10109185061857406386195)) (node (lf 31339370061861) (lf 963877534721294388) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575585) (lf 8412553052910864777244) (lf 12953575585) (lf 12953575585)) (node (lf 1080990369708572840) (lf 8707863076682223829000) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10330428900450345598984) (lf 3539303) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11142328850567662002214) (lf 125353654681700) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925259) (lf 9372080983420424912926) (lf 1925259) (lf 1925259)) (node (lf 1657386792662171728) (lf 6936696425724523053070) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 4630814725) (lf 1711436585663037500) (lf 87971265249306) (lf 4630814725)) (node (lf 122608365609119) (lf 878300893584719896) (lf 122608365609119) (lf 122608365609119)) (node (lf 1368215) (lf 1144016569598197818) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 8412616113201252728878) (lf 15101239497) (lf 15101239497))) (node (node (lf 7527046280383705464964) (lf 3178773) (lf 8191147092427720228900) (lf 7527046280383705464964)) (node (lf 55528088969251) (lf 774711504212951080) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472885) (lf 7822131141761518780444) (lf 139101174472885) (lf 139101174472885)) (node (lf 13060772241828668530722) (lf 78074452492296) (lf 13060772241828668530722) (lf 13060772241828668530722))) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 8707800059272789360708) (lf 83418980732527781374738436)) (node (lf 101716705222821) (lf 107214866939962) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 9298113862040845713436) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129722712165) (lf 84671790792716) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 6789122479188201341064) (lf 3506547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 26941189365801) (lf 810731505474502680) (lf 26941189365801) (lf 26941189365801)) (node (lf 647183) (lf 7379535391378320605224) (lf 647183) (lf 647183)) (node (lf 16175177937) (lf 129751902421006) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1543626759) (lf 17114718431) (lf 8707655920994969059354) (lf 1543626759)) (node (lf 35736342749213) (lf 878288799225069596) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416524441) (lf 1144031962760986710) (lf 12416524441) (lf 12416524441)) (node (lf 12765696389844703002650) (lf 7379562422871689527354) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 7600842271574581174410) (lf 3277089) (lf 103365904662576) (lf 7600842271574581174410)) (node (lf 99517413531813) (lf 783720902490964012) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 8412471988117571960860) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 87970057289736) (lf 15906676963) (lf 15906676963))) (node (node (lf 7822230220957885309074) (lf 3244369) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 59927477755949) (lf 954873085252239432) (lf 59927477755949) (lf 59927477755949)) (node (lf 1468229559387799558) (lf 1035913684256079900) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 9298240007368016167116) (lf 96766418878476) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18143888236557) (lf 3539325) (lf 18143888236557) (lf 18143888236557)) (node (lf 106114751783085) (lf 1035913685866692636) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 9298185926231953539112) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056419) (lf 129751902421006) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 286739) (lf 206716307144760) (lf 8781388850795878055956) (lf 286739)) (node (lf 6936696433977169445004) (lf 107214464483380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8855301943827497320592) (lf 1008898685172187176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 9371783753541599313964) (lf 1744981) (lf 1744981))) (node (node (lf 84122371432581) (lf 1144052859925168320) (lf 129753110380576) (lf 84122371432581)) (node (lf 106113677910161) (lf 1035913685531148316) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860085) (lf 7379409281792660979736) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 900825486644019264) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 114910844559497) (lf 3211569) (lf 129756331606096) (lf 114910844559497)) (node (lf 11745435815) (lf 900827139535339566) (lf 11745435815) (lf 11745435815)) (node (lf 35738221944865) (lf 7822203199355556839452) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175128805) (lf 8707655911099364409352) (lf 16175128805) (lf 16175128805))) (node (node (lf 14429642887) (lf 3490145) (lf 14429642887) (lf 14429642887)) (node (lf 1062946280693858444) (lf 1135024766928781398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679555) (lf 8265006123018195828766) (lf 1679555) (lf 1679555)) (node (lf 140203773255855) (lf 129751768203276) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1597603) (lf 17114816747) (lf 107762072190996) (lf 1597603)) (node (lf 52231030431771) (lf 131954482741360) (lf 52231030431771) (lf 52231030431771)) (node (lf 1098981675520925844) (lf 1135002773273673774) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6376054807) (lf 9298239971626505338924) (lf 6376054807) (lf 6376054807))) (node (node (lf 1171595) (lf 3178765) (lf 8781713116566119088160) (lf 1171595)) (node (lf 8265006124671490523280) (lf 864777999202385950) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714830349899516968988) (lf 8265006119719660945432) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321425) (lf 1144046255204139120) (lf 15101321425) (lf 15101321425))) (node (node (lf 10403111059) (lf 3506491) (lf 8191291214212866113584) (lf 10403111059)) (node (lf 89462576903014139050622984) (lf 1080971125033140276) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115557105825) (lf 9371783744745506291740) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 6936615359831718608908) (lf 1925227) (lf 1925227))) (node (node (lf 10805780631) (lf 3309933) (lf 10805780631) (lf 10805780631)) (node (lf 105015240155279) (lf 1144039659006836836) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 7379472340983537303592) (lf 14027432077) (lf 14027432077)) (node (lf 16175194349) (lf 8781370833098833657870) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 13221568645) (lf 16980549869) (lf 7674584209669826576410) (lf 13221568645)) (node (lf 122606218076303) (lf 900827138058944536) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639541) (lf 1035937875122503752) (lf 8120639541) (lf 8120639541)) (node (lf 123159665344712) (lf 9298113871936450363438) (lf 123159665344712) (lf 123159665344712))) (node (node (lf 9961448981879698046982) (lf 3227927) (lf 8707709969688055742500) (lf 9961448981879698046982)) (node (lf 55528357437477) (lf 878300894658461736) (lf 55528357437477) (lf 55528357437477)) (node (lf 103915996946589) (lf 8855148809891132719132) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007331) (lf 6051198663690790535176) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321931657363) (lf 3342661) (lf 130855037943876) (lf 86321931657363)) (node (lf 12416524453) (lf 900827140743299136) (lf 12416524453) (lf 12416524453)) (node (lf 1459221260487139332) (lf 9371909845535072895004) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 62129722662957) (lf 6936696424625011425292) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 50029859659795) (lf 3424633) (lf 50029859659795) (lf 50029859659795)) (node (lf 62125695688745) (lf 711654512695427100) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966989007) (lf 837761897721184296) (lf 14966989007) (lf 14966989007)) (node (lf 1974449) (lf 8707655914397899292686) (lf 1974449) (lf 1974449)))) (node (node (node (lf 319495) (lf 140204578824383) (lf 8191237158922709663770) (lf 319495)) (node (lf 53330676293663) (lf 878296495806578716) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104751533025091610) (lf 1135030261064368224) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14698569883) (lf 9298113878533520130106) (lf 14698569883) (lf 14698569883))) (node (node (lf 97316511015053) (lf 3195173) (lf 122057602613296) (lf 97316511015053)) (node (lf 125906229502117) (lf 837764098019508268) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341883) (lf 9297915703657241051164) (lf 8523341883) (lf 8523341883)) (node (lf 16443613413) (lf 7674584199774221926408) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 59926403915789) (lf 1035937878545055816) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416009) (lf 9372026939125384740892) (lf 5436416009) (lf 5436416009)) (node (lf 9298226494919463764140) (lf 1146892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 33537051025421) (lf 3441023) (lf 33537051025421) (lf 33537051025421)) (node (lf 106114751783057) (lf 1144000076923781148) (lf 106114751783057) (lf 106114751783057)) (node (lf 132505178546321) (lf 6641611587432091074604) (lf 132505178546321) (lf 132505178546321)) (node (lf 8389599349) (lf 7231817312605183361044) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1204357) (lf 8523849851) (lf 114359142055956) (lf 1204357)) (node (lf 846763051944411276) (lf 107215269789760) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33538661720085) (lf 900814493138354220) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531287650685304852) (lf 8855337969871575646252) (lf 1531287650685304852) (lf 1531287650685304852))) (node (node (lf 110512261177481) (lf 3195139) (lf 8707655924293503942688) (lf 110512261177481)) (node (lf 106113677893785) (lf 85771236081692) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977645) (lf 6346436649659320827928) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 1135017065582624840) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7674638247921714299016) (lf 3391797) (lf 1949806) (lf 7674638247921714299016)) (node (lf 15503515811) (lf 1080959577409585198) (lf 15503515811) (lf 15503515811)) (node (lf 11806208975238779502624) (lf 8855220867485170778140) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16175128745) (lf 107761266884616) (lf 16175128745) (lf 16175128745))) (node (node (lf 13745439023113) (lf 3391845) (lf 13745439023113) (lf 13745439023113)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 9298113863140357341214) (lf 1695939) (lf 1695939)) (node (lf 9372026984762365821102) (lf 6051198666989325418510) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1409359877) (lf 9372081034554964132026) (lf 8707800032884510294036) (lf 1409359877)) (node (lf 88521357615255) (lf 138551552508028) (lf 88521357615255) (lf 88521357615255)) (node (lf 466983) (lf 98965711159348) (lf 466983) (lf 466983)) (node (lf 14967038103) (lf 9372080991117006307372) (lf 14967038103) (lf 14967038103))) (node (node (lf 1206988890263601156) (lf 3293453) (lf 114360215797796) (lf 1206988890263601156)) (node (lf 1306097770557636643) (lf 1008893187278503966) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 103916399665325) (lf 1008889887468552216) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101206689) (lf 76974940848136) (lf 15101206689) (lf 15101206689))) (node (node (lf 15944596496403) (lf 3309885) (lf 129754184122416) (lf 15944596496403)) (node (lf 10920724719606218145800) (lf 878307492936286266) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953526449) (lf 8265042150715703230492) (lf 12953526449) (lf 12953526449)) (node (lf 7449960547) (lf 8781289767206029213708) (lf 7449960547) (lf 7449960547))) (node (node (lf 10805780629) (lf 3285391) (lf 10805780629) (lf 10805780629)) (node (lf 131404458745999) (lf 1135033563021803622) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062963875027648652) (lf 8855211866882985787432) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194321) (lf 90169483231246) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 11074183301) (lf 1139548161054703804) (lf 114359544709146) (lf 11074183301)) (node (lf 7010483411371519295630) (lf 1026904287253135384) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 3825541145) (lf 1144024266179592264) (lf 3825541145) (lf 3825541145)) (node (lf 123159665246360) (lf 1080959576134516782) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 81605370723245044522893318) (lf 3522841) (lf 8191291207615796346916) (lf 81605370723245044522893318)) (node (lf 88253503491431971867082756) (lf 954870334661230632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084401006900703232156) (lf 6346436651858344083484) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930162520101) (lf 8707529810309797806088) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 99516339658901) (lf 3342663) (lf 129756331606096) (lf 99516339658901)) (node (lf 11879653513) (lf 1026926277485690944) (lf 11879653513) (lf 11879653513)) (node (lf 8412634141899923931268) (lf 1008892086491807772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788193594314407980) (lf 90169349013516) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (node (lf 62126769446957) (lf 810733704497758236) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972559) (lf 8855337967672552390696) (lf 14966972559) (lf 14966972559)) (node (lf 958547) (lf 8781496933888400261134) (lf 958547) (lf 958547)))) (node (node (node (lf 10134610055) (lf 17114833121) (lf 122056126218266) (lf 10134610055)) (node (lf 53330676293657) (lf 837755301926486044) (lf 53330676293657) (lf 53330676293657)) (node (lf 104466222637210) (lf 1135032460087623780) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825498701915) (lf 9298194943326812946490) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 114908697059465) (lf 3408169) (lf 114361826410556) (lf 114908697059465)) (node (lf 8412490009117514285188) (lf 954870334929666092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 6862963500321660567580) (lf 12953575611) (lf 12953575611)) (node (lf 16443547813) (lf 8781388844198808289288) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080563219) (lf 3490133) (lf 2080563219) (lf 2080563219)) (node (lf 103915728511141) (lf 1144024269602144328) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 7379454321087469649950) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574823) (lf 7231916387398939181068) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537050976269) (lf 109964249595915) (lf 33537050976269) (lf 33537050976269)) (node (lf 97318390276241) (lf 837756401773658142) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855378520966094717072) (lf 7895990184446622285868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566565) (lf 7231844334202947633172) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1204359) (lf 8523833435) (lf 130851816718356) (lf 1204359)) (node (lf 52229017165851) (lf 116561319952468) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916265447589) (lf 1026915282704957484) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 954857687056285740) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 7379454313395251101828) (lf 3514795) (lf 8707709967489032486944) (lf 7379454313395251101828)) (node (lf 106113677861009) (lf 1144000076588236828) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311917) (lf 8855211858086892765208) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332689952801) (lf 1135023662652391508) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1204243) (lf 3408183) (lf 103365904662576) (lf 1204243)) (node (lf 8486285992611741450374) (lf 878304193998700596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421857) (lf 7379508363183486566428) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369576617) (lf 8707800026287440527368) (lf 15369576617) (lf 15369576617))) (node (node (lf 31337759285257) (lf 3408231) (lf 31337759285257) (lf 31337759285257)) (node (lf 61026184060943) (lf 1144037463741677664) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 9298185920734395400222) (lf 1794243) (lf 1794243)) (node (lf 62129856946257) (lf 6493947546356924235790) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483134469) (lf 1711436586065756268) (lf 8707863083279293595668) (lf 2483134469)) (node (lf 88521357582479) (lf 878287699444989976) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515687) (lf 1035930178541109306) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 8412553062806469427246) (lf 14430150809) (lf 14430150809))) (node (node (lf 112711552868493) (lf 3244303) (lf 130852890460196) (lf 112711552868493)) (node (lf 124255955353763) (lf 1080971123556745246) (lf 124255955353763) (lf 124255955353763)) (node (lf 139100906021037) (lf 6420178592157042720796) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 8781280757807751200776) (lf 6913040483) (lf 6913040483))) (node (node (lf 46731190542357) (lf 3440961) (lf 122058407919676) (lf 46731190542357)) (node (lf 11342766245) (lf 1008913531397734458) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 8265096193911231774748) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 7231790286609372577804) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715631349897) (lf 3482023) (lf 101715631349897) (lf 101715631349897)) (node (lf 1071961176731410574) (lf 138551552344184) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449747535) (lf 7822203205952626606120) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 103363622961166) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1006706695) (lf 1720444884831944766) (lf 6936768489915630878746) (lf 1006706695)) (node (lf 8191210140627843072142) (lf 1134990678310223896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416622761) (lf 1144030863249358932) (lf 12416622761) (lf 12416622761)) (node (lf 8255168603) (lf 7379562419573154644020) (lf 8255168603) (lf 8255168603))) (node (node (lf 96217938911367) (lf 3375389) (lf 129753378816036) (lf 96217938911367)) (node (lf 88255274414894044227608580) (lf 1080971124227833896) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808193998979228) (lf 7379454319987958022172) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162274341) (lf 6051252706886319079432) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 117110136316053) (lf 3293515) (lf 129757271130206) (lf 117110136316053)) (node (lf 33538393350181) (lf 107215269593152) (lf 33538393350181) (lf 33538393350181)) (node (lf 1468229559387799624) (lf 8855464061865049227292) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 132507057823917) (lf 90169349013516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8043618171440365453450) (lf 3391869) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11216124835161333678124) (lf 954848892573876252) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396716473473078771784) (lf 954855488033030184) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1666398940121808978) (lf 8781532962685419290638) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 40134926082057) (lf 17114603713) (lf 90170691190816) (lf 40134926082057)) (node (lf 10625756967207516225560) (lf 900827138327379996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 137451705688218) (lf 5829873772398985314328) (lf 137451705688218) (lf 137451705688218)) (node (lf 69825498701855) (lf 1135009369001230394) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 88520417976457) (lf 3522857) (lf 130854501072956) (lf 88520417976457)) (node (lf 1368103) (lf 1026927928967725100) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 8855211860285916020764) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 114358336749576) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10268893331) (lf 3424599) (lf 10268893331) (lf 10268893331)) (node (lf 130304812916909) (lf 1080980471888609364) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712329) (lf 9297915704756752678942) (lf 1712329) (lf 1712329)) (node (lf 69826438291503) (lf 103363488743436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914654638235) (lf 107212853870620) (lf 103914654638235) (lf 103914654638235)) (node (lf 132503030833297) (lf 1026907586123563038) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 9297942734051098345516) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 8781370836397368541204) (lf 7852433461) (lf 7852433461)))))) (node (node (node (node (node (lf 90119) (lf 16443547829) (lf 7674584206371291693076) (lf 90119)) (node (lf 103914654638229) (lf 107213927612460) (lf 103914654638229) (lf 103914654638229)) (node (lf 7084346957107568115856) (lf 774711504548495400) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916691) (lf 8855274919476792344620) (lf 14295916691) (lf 14295916691))) (node (node (lf 9740205152083657170948) (lf 139654890127584) (lf 107762877497376) (lf 9740205152083657170948)) (node (lf 123705863954589) (lf 1008913529384468508) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311931) (lf 6198817661073102192664) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 8412616123096857378880) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 114910844559501) (lf 3457327) (lf 130855037943876) (lf 114910844559501)) (node (lf 3154436103) (lf 1135014320024813612) (lf 3154436103) (lf 3154436103)) (node (lf 17114325151) (lf 6862972507520915324956) (lf 17114325151) (lf 17114325151)) (node (lf 16040911075) (lf 7231916385199915925512) (lf 16040911075) (lf 16040911075))) (node (node (lf 14429642899) (lf 3539291) (lf 14429642899) (lf 14429642899)) (node (lf 130304812884109) (lf 1026938375871692886) (lf 130304812884109) (lf 130304812884109)) (node (lf 876623) (lf 8264952079822667284510) (lf 876623) (lf 876623)) (node (lf 140203907735727) (lf 114358605185036) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1597579) (lf 16980599019) (lf 7231970434992514236436) (lf 1597579)) (node (lf 52228882915351) (lf 125357412974692) (lf 52228882915351) (lf 52228882915351)) (node (lf 134702322458773) (lf 837765197866680366) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 1026915281094344748) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 122891) (lf 3227913) (lf 122056528871456) (lf 122891)) (node (lf 8265006124671624773784) (lf 878297595452440606) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95507501207548606221221916) (lf 8264952076524132401176) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101321425) (lf 1144039658134372452) (lf 15101321425) (lf 15101321425))) (node (node (lf 10134659219) (lf 3359035) (lf 8707746005082144538672) (lf 10134659219)) (node (lf 26940786647049) (lf 1008913530995081268) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 8855274910680699322396) (lf 106115557171377) (lf 106115557171377)) (node (lf 126459139653800) (lf 8781713103371979554824) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 88520954929301) (lf 3178861) (lf 88520954929301) (lf 88520954929301)) (node (lf 91277957943850287122137102) (lf 125357412778084) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8634058124478226382986) (lf 6420241649148895789096) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1657386792662171696) (lf 7231844330904412749838) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 9463472261) (lf 16980599021) (lf 90170288537626) (lf 9463472261)) (node (lf 87421577519247) (lf 878304192119652376) (lf 87421577519247) (lf 87421577519247)) (node (lf 104465954029718) (lf 1080969473349779520) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101239449) (lf 8855337970971087274030) (lf 15101239449) (lf 15101239449))) (node (node (lf 7527046286980976582794) (lf 3195157) (lf 8707655926492527198244) (lf 7527046286980976582794)) (node (lf 55528357404707) (lf 878296496611885096) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557073053) (lf 7895918118056491204636) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 8707502788712033533960) (lf 15504023779) (lf 15504023779))) (node (node (lf 83418980840616371656237074) (lf 3227973) (lf 8781587035567761784900) (lf 83418980840616371656237074)) (node (lf 97318121808009) (lf 1135009370007896122) (lf 97318121808009) (lf 97318121808009)) (node (lf 1459212463588810756) (lf 9371900838335818137628) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129722712109) (lf 84671790792716) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 35737416622125) (lf 864774701003046936) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 7822257249148155150376) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 130851414065166) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 2617368583) (lf 17114718399) (lf 8781442897289941483546) (lf 2617368583)) (node (lf 53328528793629) (lf 756690508633669660) (lf 53328528793629) (lf 53328528793629)) (node (lf 864792845361676440) (lf 1026943870007279712) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967070931) (lf 8855337977568157040698) (lf 14967070931) (lf 14967070931))) (node (node (lf 7600842271574514024582) (lf 3326241) (lf 107763951239216) (lf 7600842271574514024582)) (node (lf 125905692598437) (lf 878297596391964716) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 8486258964412544385052) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 8707583853505326350344) (lf 15369789637) (lf 15369789637))) (node (node (lf 7822230218758660702340) (lf 3260753) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 59926672416781) (lf 963880284506996808) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 9298194926834138529820) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 103363488743436) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 33537319477275) (lf 3359103) (lf 33537319477275) (lf 33537319477275)) (node (lf 97318524526737) (lf 1080949682140479516) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556881) (lf 1134999473396580392) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 130851414065166) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 9518673074317735018500) (lf 206716307144760) (lf 96766955749396) (lf 9518673074317735018500)) (node (lf 720662262378037388) (lf 102264246198330) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8855301943827497287824) (lf 1134999474738790440) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 46734814781461) (lf 7379562415175108132908) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 110511187370117) (lf 139654084690112) (lf 130852622024736) (lf 110511187370117)) (node (lf 123705863954577) (lf 1035935127148740636) (lf 123705863954577) (lf 123705863954577)) (node (lf 33539064438813) (lf 8264852997332330070040) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 9298059838636526469184) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 114910844690577) (lf 3309873) (lf 130855843250256) (lf 114910844690577)) (node (lf 11342766215) (lf 954870335063883822) (lf 11342766215) (lf 11342766215)) (node (lf 35737953509409) (lf 7895990175650529263644) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504023753) (lf 8781442887394336833544) (lf 15504023753) (lf 15504023753))) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1062952877965025420) (lf 1144031966183538774) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794253) (lf 8265042151815214858270) (lf 1794253) (lf 1794253)) (node (lf 9372026984762366017742) (lf 130851279847436) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 7158066364012550996100) (lf 17114816731) (lf 8191237155624174780436) (lf 7158066364012550996100)) (node (lf 52228882882575) (lf 9664815224) (lf 52228882882575) (lf 52228882882575)) (node (lf 1098979476296204436) (lf 900818891184865332) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1540282755446358038) (lf 9372026947921477763116) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 1269899) (lf 3195149) (lf 96768029491236) (lf 1269899)) (node (lf 1335331) (lf 878307491057238046) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 8265042148516679974936) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025113761) (lf 9372081028500401651824) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14161240211) (lf 3522875) (lf 8707800048277673082928) (lf 14161240211)) (node (lf 10920724719606218145828) (lf 107214464286772) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559217) (lf 7379562406379015110684) (lf 12953559217) (lf 12953559217)) (node (lf 7449976939) (lf 7231763265011608305676) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893321) (lf 3342701) (lf 10268893321) (lf 10268893321)) (node (lf 131404458762415) (lf 1144039662764933220) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480325) (lf 7822194198753371848744) (lf 15906480325) (lf 15906480325)) (node (lf 16175194349) (lf 90169483231246) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 10000375941) (lf 16980549821) (lf 90170288537626) (lf 10000375941)) (node (lf 122608365592731) (lf 954870333587488792) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362543145) (lf 1080973871396290632) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 8855446057362144362542) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 9961593097067773902854) (lf 3375385) (lf 107763145932836) (lf 9961593097067773902854)) (node (lf 55528894308389) (lf 878304193193394216) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 711654511084814364) (lf 139100905971885) (lf 139100905971885)) (node (lf 8634112179769926238370) (lf 81372987424776) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 99516071190675) (lf 3162439) (lf 8707863109667572662340) (lf 99516071190675)) (node (lf 11342749833) (lf 954870336271843392) (lf 11342749833) (lf 11342749833)) (node (lf 125908377182341) (lf 8412724189696705167388) (lf 125908377182341) (lf 125908377182341)) (node (lf 68727060930605) (lf 7231844329804901122060) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85232590831888008332066826) (lf 3449251) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 62126769446959) (lf 756690508969213980) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 9297996775047603634216) (lf 16040730831) (lf 16040730831)) (node (lf 16174948529) (lf 8781442890692871716878) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 9597689991) (lf 140203773386943) (lf 8707745992987516633114) (lf 9597689991)) (node (lf 35736342732825) (lf 783712106397941788) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414197357364863002) (lf 1144037460319125600) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 16846119067) (lf 9371900854828492554298) (lf 16846119067) (lf 16846119067))) (node (node (lf 114908697059469) (lf 3227941) (lf 129754184122416) (lf 114908697059469)) (node (lf 125906229436549) (lf 878304193461829676) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 9371702679952213475356) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 90169080578056) (lf 15906676933) (lf 15906676933))) (node (node (lf 1677910035) (lf 3391829) (lf 1677910035) (lf 1677910035)) (node (lf 59927477723149) (lf 1080973874818842696) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 1134992876326813724) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007367613317292) (lf 122055186694156) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143888187405) (lf 3473791) (lf 18143888187405) (lf 18143888187405)) (node (lf 132504104607919) (lf 756691608480841758) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 7084333445201925619756) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131109) (lf 84672327663636) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1335429) (lf 8389615723) (lf 1212436) (lf 1335429)) (node (lf 846764701413179532) (lf 109960827592776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11363716799950966136868) (lf 954857688666898476) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1531287650685190164) (lf 9298059827641410191404) (lf 1531287650685190164) (lf 1531287650685190164))) (node (node (lf 110512261243017) (lf 3227907) (lf 8781442900588476366880) (lf 110512261243017)) (node (lf 106113677893777) (lf 107212853674012) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221977629) (lf 8264898033328603856920) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 1026937271326900308) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7674638256168252850316) (lf 3424565) (lf 129757271130206) (lf 7674638256168252850316)) (node (lf 11745419399) (lf 1080971124630487086) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238511067168) (lf 783712105122873372) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15503794345) (lf 8707745983091911983112) (lf 15503794345) (lf 15503794345))) (node (node (lf 18143619768329) (lf 3424613) (lf 18143619768329) (lf 18143619768329)) (node (lf 26941189316623) (lf 123158389522528) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794255) (lf 8855446048566051340318) (lf 1794255) (lf 1794255)) (node (lf 9372026984762097385646) (lf 81373390077966) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 2483101701) (lf 2072701) (lf 122055723565076) (lf 2483101701)) (node (lf 88521357615247) (lf 139647641542782) (lf 88521357615247) (lf 88521357615247)) (node (lf 516135) (lf 954865385248292922) (lf 516135) (lf 516135)) (node (lf 122060220809366) (lf 7379508373079091216430) (lf 122060220809366) (lf 122060220809366))) (node (node (lf 1206988891270258698) (lf 3326221) (lf 1343524) (lf 1206988891270258698)) (node (lf 11208532131) (lf 1008913529518686238) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 1080947481506611224) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843361) (lf 7231754255613330292744) (lf 1843361) (lf 1843361))) (node (node (lf 46730922074131) (lf 3350935) (lf 130853695766576) (lf 46730922074131)) (node (lf 10920724719606218129416) (lf 900827140340645946) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12953526433) (lf 8855337961075482624028) (lf 12953526433) (lf 12953526433)) (node (lf 8255299691) (lf 6051198665889813790732) (lf 8255299691) (lf 8255299691))) (node (node (lf 101715094446217) (lf 3309935) (lf 101715094446217) (lf 101715094446217)) (node (lf 855780697969049742) (lf 131954482544752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 9297933724652820332584) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 8707601871202370748430) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 13221666949) (lf 2089087) (lf 1261594) (lf 13221666949)) (node (lf 8191075032088930599054) (lf 1026927927625547800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8120639529) (lf 1008922874427998292) (lf 8120639529) (lf 8120639529)) (node (lf 123159531028632) (lf 1135002771931463726) (lf 123159531028632) (lf 123159531028632))) (node (node (lf 87420906365063) (lf 3162395) (lf 8707800041680603316260) (lf 87420906365063)) (node (lf 88255274414894044227608610) (lf 1026913083346157608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697964) (lf 6420223628153316507676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 55531981545509) (lf 5903651732698609958920) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 117108525703317) (lf 3162443) (lf 130855843250256) (lf 117108525703317)) (node (lf 12416524425) (lf 1026927930309902400) (lf 12416524425) (lf 12416524425)) (node (lf 8412670170696942895236) (lf 9298167905236374257692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 6936714439023520940044) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6862900449933387776138) (lf 3187075) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 62126769446953) (lf 837755302262030364) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040714383) (lf 9298059825442386935848) (lf 16040714383) (lf 16040714383)) (node (lf 1007715) (lf 107761669537806) (lf 1007715) (lf 1007715)))) (node (node (node (lf 11208351879) (lf 17114833089) (lf 129752707727386) (lf 11208351879)) (node (lf 10625612834976808796184) (lf 878304192388087836) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 137451705696443) (lf 1144039659342381156) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332690034719) (lf 1080966173204283450) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 97317584773263) (lf 3424553) (lf 1540156) (lf 97317584773263)) (node (lf 8412526037914533249156) (lf 963877534184423468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 7822194192156302082076) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 96766150443016) (lf 15369543845) (lf 15369543845))) (node (node (lf 5838659603) (lf 3539285) (lf 5838659603) (lf 5838659603)) (node (lf 97318390243469) (lf 1008922877850550356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 7822176178857304195102) (lf 1646789) (lf 1646789)) (node (lf 62129856897071) (lf 7674638245168773726220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10478020867438799962132) (lf 83572548526104) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 132503030833321) (lf 864777999537930270) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966672) (lf 8264925065921484406828) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389566549) (lf 7674566191972782178324) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1335431) (lf 8523833403) (lf 7231916391796985692180) (lf 1335431)) (node (lf 18144022421519) (lf 117660831580246) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916265447573) (lf 1080958478233501740) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416773) (lf 9298113870836938735660) (lf 16443416773) (lf 16443416773))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 107762877497376) (lf 7379454317793297612932)) (node (lf 123708011454617) (lf 1144021518205829148) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 6641611576436974796824) (lf 68723839311901) (lf 68723839311901)) (node (lf 193520556818512) (lf 1144030862041350228) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1543675923) (lf 3424567) (lf 8707709976285125509168) (lf 1543675923)) (node (lf 1384489) (lf 878307492533633076) (lf 1384489) (lf 1384489)) (node (lf 12953575613) (lf 8855247889082935050268) (lf 12953575613) (lf 12953575613)) (node (lf 16174882985) (lf 122054918258696) (lf 16174882985) (lf 16174882985))) (node (node (lf 31338296188937) (lf 3424615) (lf 31338296188937) (lf 31338296188937)) (node (lf 61026049777679) (lf 1035953267949748324) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925315) (lf 9298194927933650157598) (lf 1925315) (lf 1925315)) (node (lf 62129856946225) (lf 7231817309306648477710) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630618117) (lf 14020088513050675347516) (lf 8781713109969049321492) (lf 4630618117)) (node (lf 122606352326807) (lf 711652313336627224) (lf 122606352326807) (lf 122606352326807)) (node (lf 1515671) (lf 1080966174814896186) (lf 1515671) (lf 1515671)) (node (lf 15101255881) (lf 8855274920576303972398) (lf 15101255881) (lf 15101255881))) (node (node (lf 112711552966797) (lf 3293455) (lf 6936768495413189017636) (lf 112711552966797)) (node (lf 1351717) (lf 1134993976845107230) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 6862900449926877265948) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778806307) (lf 6051171642093026263048) (lf 6778806307) (lf 6778806307))) (node (node (lf 46732801155093) (lf 3522881) (lf 129754989428796) (lf 46732801155093)) (node (lf 97318121824393) (lf 1026922978950807610) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 8412670146501176623132) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 81373255860236) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805780617) (lf 3359091) (lf 10805780617) (lf 10805780617)) (node (lf 8781505959783715618958) (lf 139651063988344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 8264925063722461151272) (lf 5436465167) (lf 5436465167)) (node (lf 1974509) (lf 107761669537806) (lf 1974509) (lf 1974509)))) (node (node (node (lf 1543577607) (lf 1720444884026638398) (lf 7674638252865355120666) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 1135014318682636312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416622745) (lf 1008923973939626070) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 8412580087702768582708) (lf 6376087579) (lf 6376087579))) (node (node (lf 6420178585566483398790) (lf 3440927) (lf 130852890460196) (lf 6420178585566483398790)) (node (lf 125905424130211) (lf 107213658980392) (lf 125905424130211) (lf 125905424130211)) (node (lf 1564735) (lf 7822176177757792567324) (lf 1564735) (lf 1564735)) (node (lf 64328208785445) (lf 87970057289736) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 117110136348821) (lf 3342667) (lf 130856782774366) (lf 117110136348821)) (node (lf 26941055082509) (lf 1135012668542779456) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468220762757857286) (lf 1026906485001322524) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 139104396091565) (lf 8191093036038052151308) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8043618172539877081226) (lf 3416479) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11216124835161333678120) (lf 963856091828633628) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1513262256791076936) (lf 9298113868637915480104) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056437) (lf 114358739402766) (lf 2056437) (lf 2056437)))) (node (node (node (lf 9740061028098481635332) (lf 16980517089) (lf 7674584212968361459744) (lf 9740061028098481635332)) (node (lf 10625756967207516209176) (lf 954848892238331932) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1548349) (lf 6198808653873847435288) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1144016568390189114) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 97316510998665) (lf 3440941) (lf 114362363281476) (lf 97316510998665)) (node (lf 2751782947) (lf 1080958477897957420) (lf 2751782947) (lf 2751782947)) (node (lf 12819325087) (lf 774704905868115996) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1114120) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 3473751) (lf 10671562903) (lf 10671562903)) (node (lf 130304007577741) (lf 116561319755860) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 6420241643651337650206) (lf 14027399305) (lf 14027399305)) (node (lf 110621361578709332567834702) (lf 7674728317161321299980) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 86322065875085) (lf 86871083409438) (lf 86322065875085) (lf 86322065875085)) (node (lf 106114751733905) (lf 1080950781652107294) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107603027) (lf 9371729710346070769708) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 90169885884436) (lf 16980549861) (lf 16980549861)))))))
set_option maxRecDepth 524288 in
private def p39394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c0884aa3815e02b427c818b04a929465518261242a29263e59274947f28fc5a98ab514a128fe9188a3f149148c613a92308037006c509527990f6096e2d180af0b3602b434a868f0c6a096a93ac5930156166c05685f10bee15fc0885215954620dc13085a50b46164c05780ab0b3602b408b8a2124ea49e4940921513ee09ac938927f09f214ec12a84c70c6a2814347887b14561dac931c74f21dd4856940927924ea2a8c05680ab04c2045c05792070c86485450b820f24c644ac891856f1e11481e2d1859b240e13ec347528184c202bc056825720c649c293cc0ad0156098408b927913f549d655180ad0156098408b88371426006c4455273859642ba551d28124ea098405580ad15462ab65098aad022e1ab48314aa3a502098405780ab015a221493986ad20c627fc088927914c6084c41b85a50b26009400984c709862a8c3b591f5069e0bc293cc0af015649e4830527390fa4a0413080af015602b408b9271146e28bc93984f3102a1fb442e89e713d627a44ef89db12524a0c109921313f6283c2499285839611b2941c47f10814a0613080af015a49ea93fc0af015a10fc21d8254a4eb1acc93a527d8122044293ad27504c202bc056927124f71aa412b527983ca3de293bc9e913cd49d62848261015e02ac056821909ca418c356811724ca491c109820f08fe04cc0aa81571416286c22487fd083224ec288527184c202ac0569270a0c702bc056927320c6086c7e55273815e02b410e82251f3949c608b89fea4df197c11581cea4db471405a526b917625164ec8944a4d31ed42f852678166151c8e2c8b7126e253249fc953138e22f2493c93913d2249c2354027927e25044f2401b84c202bc01380250026006c2cd80ad24ce095c346850704aa4714510827513ed499e4ff826d144149964ff826913ed498e009801b0372026a48bc9cf122d498609f8418a4bf27a44934a3f84da28fa55ac26904ea2ad292ecb9904ea2972923c9fb248e27fa92dc0af0972477a92bc4f724ad496637287e8a437486c20c5257861a0fa41db52558b36164c929c57d0be149460df809aa43b1fcc226921ca49f06d40b0524d8a0a1e4a925c0ab244125e63f88153101e49044bc519b865e10e48cd88f2a493200c2175239804a004c911842f09820bd290ac593004e004c31e86430aa5480690a92009233140491c489f913e2462923c265142549164ef896ea42b04cc90a80af015649120d1d22d034549160f781e31e8d48be262922ea487200c216489d91a622744e9880ea48327a44e4523f84c209a491d8abea453115c914523da44a0cd247cc9bd11f148ee05780ad0d16095a91cc0af106211f291bc14103963fba91ac93d2467273c4e6523184d62ab2917c803244548b68fd89d2a4571e1c1dd5213815e484a914c335244f203c912c8f9137a2742911c45b085948863af838ea43f115c3f982cb243b203c20b921b922a272a90cc17f0a0e095212dc4f904a9095e12b844304b5238e45789d911c5485e44f893ea40302bc05592011fdd485605780ab1ea23fe40f49044a42713d423a497f92fe26864de89a0937f277c46848a1914226fc3ee5211922a234249dc93b122b277c48a520f9142246c21c48f7939e23da4cdc9e9133548360d0920b8872466c46749bb937a26ea904c8250fd1481e2d1859b015e02b401380250036004c34891c505160952902c709088d480e403842ea4033cfc8ffc1e51ff147f619788f31142240c1d251fb913a234a8fcc8310fd12ba657482cd05962ca2574cafb059e2ba28fbc1b9013d47d605591f3a15e43bc1b68f64a3e30dbc87251ef89d2206c23551ed8b0602728f5c0ad015604540df8116a3d30b3419751e7933627a447951e591e60ef64f4897887770eec22083bca3c70adc18e48cb936a232a8f0c239046a111a8efc82b08f5370e229844d1b8547764008854a3b7145c8ecc439233624e28ebc0512309475610291d0a3a7055c8e8c0ab009e030a8e7c5350a46111a8e6c0ab070a16cc02880c4935726ac4a3c9c7128d45ee029917aa39702ac02985b1018947261bb80c4874f13c442f83a7238f27bc483c9bd120d47160bf817d0d22168c01751c3815a038a8e0c03d06be02d48dfc3db121b22bc4ec890ca37b11948bf5185815646128ddc0b5237322c444cc899128e15228dbc6dd0a9146d636e80450a9146ce39c85a68f931f242fb51b1929623c64c488f0a35f0e748d251ad8cd6169a8c1c03d230602d28d5c5cf0f6a17d205ac0a5016946a602283270ad6469e0318082a34b029c06851a3803e005c8d0c3550139467e4ef89c0929f275c4a7519d8f3e1d4a8cdc9e9123546661ca879b0815465e1a3809ca32b01a40685193869e02728c8c5cf0be9463e456918d93ae22e20d5c1ab088d462e4eb88d6a31323644ec88baa30f26b44c488b4a30b16b4062518385b223be45889c711dd17ee2e880e28bf317e42c585faa3031fdc420498d931e26320a9c5fd0c5d05360a68153005d45fe1888446a2fb1404418847885d7175c07342df85be0bac017517b8b6215528bcc4e504da145a8bbc78b22eb0c6438551738eee0c241d24e5f889a114c72f51718c6e060c32b516f8d7a1b828b6c0bb0526085a8b5c3f501760e4a8b4c3530682111a8b3c449090214428b2c6bd0e0939561ea83c71ca9) (ReplayFast.packedGroup 6 0x4c52984c1090b064c22068c069014e229445d89510102020c06780d10abe05cc277830123354c8601f836d0dba46ea98fc0a7114a22ec04080cf03220864152531980e24c6298ec6d1063e4c6e37f8724a6270294989531980e6111a98ad31502c54c5e3978782a3374974040845523354c5600e8098a3cf479c19749ab93561d4a987c569007e4c3c2f0531380664c4a455c93711554c4e987930ca62318a40c8864ea61f258c45780b2a61b15b42f0530b86da42c2984c1bf01470d54050c0a10022028a983c06324b94c162be8654a60718d482e519f8d52223a48ec4390fba467c48e42fb869a111a179c2fb002e0bca071c0ad00ee0ecc07153018ffe215297fc45b08c6058297ec45d02c14bee1238446a2b317042e19158a5f3160c04d52f786ae111a97ac68f0ca219a48ee49258872250449248d993b22362961d2c321454bce4f692f1a466202a977c61b0c461fa28dec6570e5646f439052ed8e561ca4363870aa5d7012c1a782faa5d314f42d48552a5cf3df4972d09903ca41a2971c3671ecd4b8645288af93b222ba96fc36721f54b7635385f0a5b7183432b52d98a7a01642aa5271815e49c296bc28d111d4b562c085f8a5a701bc0248098a5a3219c1da8794a59313e4964825ca59f13fc23c52cda59a07cc0f38f46a59b3d440f69044a5972b1c57883cb15cd4b2621f853aa58f14341ee499f939e267a488c93712214af600892bca51b219494649c193821f72962c17f0a060952961c1e720e14b062dc9108a57f007c17a52bd803e0bc24d4c88519f923864c788e0918f26a44ec8962810f27644634085810e000404252bb8afa17e295bc7cb0b524ada95cc4430a754ade2b885f0a4a71f2c92948c9938e232295ad2331315235e46b89d7128525f64e7897ca5670c341dc52b1815a01bc07a80e0a55f219435492ad8f66221a955c06f01d2470a944c86525114aa6037804701d20272473c93711cd4a9e3a0873f0fd14a1e056928684f7143413d52a588b614ea4dfc53d009a15e42aa496f937e25ba951c12102854a860c88162a48f1ac4923529f8fc21f9442a529d8f724a6e432879494cb29941468a78a53320ac23b52978a821fa2499c9d912654a56231853aa52710840b352918362026a947c0ef23ad22de49b88b6936b1ecc430879491cb26d4472528d8f66223a945c99f139e27b2944c6a90d294a1e07280e7250301bc08d527f815601bc07480e0a4f714f42d880530dee155293cc0ad00de03c40705271825219ac0ec5267806602d2932c7b70f2549760198082a4af058c261816691b726d446d47bb8f761e52923c8650d294906026809ea47f212442787e8a4772e6405a52158c42058a88ec375080d418e3d98890a0bb149429b84469733461c3aa4b5f832209d404f831f07c12d4e44887871115243e4c4890e95db00fc9334abf86ae06dc04f4a9d814a00ec0f780b2951b08f41208446950b0c0c8b249ad931226b253ac5b101911a5e02c85568d271a5c2cb869294c712d4216842b08ea01541708129005d294602685790aad292640a877910b528fe0aa8a3b88be10b2519c1b5054d28be35b88909427020445cc8b913ae228a4afc95f0b1127364a28962923700fc469c0b50bbe203645b893712d5069627f8474803702ac517801b034a3de40f6911c834b02bc830401b945e484c50989cd051a0a7414b82a10036164c055859b015a2a6451d8a6314ea05c42758525146621ec54a87ed08b220344e489d313d2263c48d88d30872069417e807b076e045453785f106020c245338717151928ce5318a850b46166c34a8a9d0cfa43b2517c5311425282e056925693ff02d44588083114f271c45349f793ee29d42488a6a93ef124c2528aec939b284c29892131466283c4fb828513fe28bc4e68a0a93ef28cc4fd8493223927363f68531147e28849098a0f003602b40e589fb052a27dc22c880d139a273c4c586a104563eea505ca330b4a164c05780ab20ba12342488a0b140a0e241c782ed0f7e1d9251fd213141e02bc14d829113f627fc24981cb20b928de1db83190f1d284e841801b94a2284c5198a371426006c13085930b3621dc440825b0bee4a0251bca1314a228cc441801a9427006c50988831426006c4408261143702b40559275022d284e50980ad0156098408b86ad015a284c0558261022e006c93c92749427294413080af015a095c55f401b9426292400d8261143628fc05780ad0b46095c2cd868f0316095427f84df0ce228dc5078a2f103e114c42e881113cf49044f34a139426292613080ad147e02ac5248116955b22ec52ec9d9135128fe0578261015a49ec50dc01b04c2168c2cd8a1b147e1a5494087cb16a5286e13080ab015a2ab413080ab015a286c93286b3022d286e5288261015e02ac05686b3022e49c49238a3309ca083c10984bf0266055c0aa847f141e28bc50d8a0b08a61fc48b3893b9276106200dca5120c6006c51f887514ba2d7a00dc01b1732098491d927494bb48fc52e401ba0c6098405580ad022e006c509923b24c9418e5288261015602b490a9063022e21d4519506384c2485491d8a5110ea1ab455fd063157d48c60ab820ea42b2e6413080ab015a2d4c08b801a9733294413080af015a21cc43c8b5f173209b492e9219157d2d4e2c9859b0be217dc55ac0ab015a)) (q (ReplayFast.packedGroup 6 0xecc1da8446a84306e403780f325a1507e1288253088d5076314855ca64b140c992541b809601bc0799196a83304a40ee54178b4e0774a0ac83308ed504e45288af24dd50462a985550dcf1b9c0de540f85c600baa06c21d2817197c0e742c38586224a9d1c1ef27464f82949c1bb25254a1e1da9286a813175c07046eb80ea01dc223466d80b2163c337866d0dd6156297dc24b25f5501e4ba87dca80b17f435e86150dc226144b954038606479c542497b8bfa18bc30a924512f550063108552a7ff06dc98c53fd803e0bda9fdd20f11e60cd29fcc7950e1a1e629fbc1bb0352111a8fbc04923ed4fce2e493f2a7eb04840a253f3844a033a9f8c6310c154fbe03485c5043607949f6c0cf231e02ca9f5c72f0eee1d4a8d6c739015e46b29f4c1dd27cf13fc94c53e580ba02029f1d1b901654f860cc8080a7bf011c07e80c2a7bb16cc1c2805101914f6e2d9810306fe031a9ecc8cb11654f5e1af80b485930b240a453978b5e4e5a9ead3c923294f4e08480a2a6b3012c9ac53d182c220240b153cf90564b3a93cc2430baa49e29e6c0f10bae038c5469278a7971a6c15253c9917622bc05a473d8e7a4f1e39d87e8a78b05840b193c3901210aa9e0c561072a1bfc3c953bf8da215229dec31f0105485602b9214a76f16bc9db53bba68a22e403f539f8b924e7a9dcc02905e94ede37c92d8a7430d7c193893fa7424c1a0b5c561127e46520b2c16b002a05929dac35f064e4ece93392e124b94ec61ad80b4a75f19b43f453ad81ee47241d880e3048208f454691690a66103a9d5c6bd06061c143fd899d12b21b8299cc23726714ea61bc8349274f015417a802902c54e9627e9298a7474b8405953738e720de49b953a1a5c2499a9b4d36924cd4e7e11580cea73b463c8ca539b81e201bc2bd9250a73321343f453978dde4caa9cac8bb115e02da9c9c6ef272315dc8bd538f86fe472a9c6c8ad01714e2e35b93899122223c9c3c82510e14e1641487e8a70714044188870a4b31bb492c53818dc2248e4c28922a6ff162c4d0c5990ed123364d088cca6fb015c3779376a6f703849bcc075088d4dde3108558a6eb1ce49b9c7b10ed14d162e593448b13236c2c453718e721eb43b4535da6ba1cf439d81bd8c32187c3f441ab837a06aa9b7c94d116e02ca9b6c54726d7253c4a15369807e15ac98382cd0a914d9e3e186f10ed14d96026862126994d8e4a89361915e02ca9afc94f11454d762d787c30dde1da29adc05106ee03029acc34f01314d0e3d9899510ca4d0a9abc8650d1d4d5635b8656a6a746340675351803a026a9a7c509054d46b62e991aca69b15e42a95329a65215229a5c58b01854d2698c8098a68f16c402980c2a68b01748d753438b421e3a8ffc2b923fd4d0635b8654a67f160c32b533d92ba267299dc30107494ce60fc929ca66f1e6434986ff266b18a42b2461d8c3a1fa28cdc92f13e51bee0fc919a8dd71bac37d87e8a66708bc49253318dfe1c82989c6ff0ac94c362bd80a0a5a3012c1a38098a53b04a40ec526f806602ca929d169081d491e02e80cea4730d9c93341b3834e06cc22351ff8dd21c1c36751c981ee0ec42eb80e485930b2444951bb80ba4692013c0271081466e0948162a2cf02d400091a4a2b30d3c04f4aed8d2a2afe418850108ed27a61ce919493bf08ac4c88009019d0d46397839d0f050cfe19f8351088d277602e88ad231a46924ecc0332335275e0528aec939f00fc8dd49c78b724c4a4e2c5b92619270e1b292e29383116c91c49bd8bae4b424dac6b324a526c63a089b49333012455f49978ba64a724cac5d3248d2646054926e931f07a48ff4989815647220e8c0a903a1073e05481ce81a7029c06940cd814e033206ac0a701a9033e05380ce930f13848b340b3814a02ca05bc0a5016d02e605280b8928316e48ac489592822252497c941125d24264a0890891fb250447e48d592822352461c9cf118525c64e78996926f273c4b8489b926e226a460c9371181247e4ec891e801f276400748ed93b223b2490c98f124126064c7898092eb263c4ba4985937a2662480c9bd120125764ef89c092b7277c4ee495993be2652494c9df12510ad64f482b4824b27a4092490393d2240a49ac989126905ee4e3817a912f271c44b4953938e254a474c9d711d1224e4eb889292af275c4d847dd938a1f72491c9c30fb91b164c886c48ccb261c3324921930a19922c4c95b0b11247e4ac858891d725742c448e992ae162221cc9230871233649084389187247c21c42b591d20ad244ac8eb056905ee466817a824b230c092400f912a003a44dc89b001d225e44b800e9127224c007532f815e02b412b532d83f6030c2c781d8a32b17140539194a65701342aa4a518a7a294253ac0ab14e929262788a488d2f14f434b4dc388ae370a0edc0af03b5075e05781d683bb02bc0ee41df815e077a06fc0ad01bd0bae05682ea81cf02b407341d9815e0762305c53f0c15031e05580c6819302ac06440c1815603022a9c53d0aa51b3e2a086ce8aa314f42a845598a7a15622abc53d0aad155629e855481cb02b407240e1815a03822fdc0ad0bf5031605580c4818702ac06140e38bae038a958c5d1256145ee29e917aa653251445253278f9a223a992c3a9088d26de4c489b6a6471b9c37987e885870b0c0a153158362) (q (ReplayFast.packedGroup 6 0x1cce35e8733267a4592a87c94f231a01a4a8280cf0c52543aad4c05d29fa0b3492e55a780c61582ad2c3670169568e35985f8ab431bc43b3559f8b561ab43e285f0ab3b21443b3559b8a4e0d1420854cd88965332accc17902a5185e3fb8616ab2f205442c55958b5a55aaac9c5b10aa5564601d80b32b1f2034a8f558d812211940e2558b8c52064432851bd8cae19340c191bd0e5610ec04881c491c709fc4718a9cab1315bc02e85bf115a22c48c688a7234a033c041954902e213bc180958788aa48322acc0530ab1561602e85bf2927524c04055838afe06e432b5581a2e21932abfc0630ad60202030c061241d55f62e1855eaaf70d241795579a44e0cbaabbc0bb071d55d63e785f0a9c3106c48a94e0aae717f430a54e1939653829d8c8af276155c60f294f4aadf05e44bd556d92b2272aab5c047018555a62b785deaacf00449fe45f38b9a17caab2c7cf0e55558e2de87a10bc1558602a816700520bdaaafc69d29c955762709452aab71714a824c678b7e177a62bcbdb17ba15145f14c499892315c2a28c66aab31fc440755579836176c60a554f86de553aaaac05d2922020aaa9c36323e243baaa8d11f1ef5553e1b490baaa9b0d941b090b0aa9700e49949548aa730574a9c490992122692aa4c56f00720202aa3c03f016955162df91a4aa8716fc509c05d142646924efc7b30e55259e8c5918d0b92277a46dc8db12cd550645789630bc11ebe3d794beaa7f116409f889ca7c700fc9f1553d830e00baa9dc7070f2554e6404842ea17f0dbc1b690bea23f54e488f8369218d54e61b1835f219954de1ae8f60aa6b01740665533902a536c420953192b627aaa97c5bf0bc154b64e685e0aa57010c2a34f5786ce0d841b28f56aa5316842c787af0ec950fe3f9943eaa4f48cc4dc5525a4be276aa91c5830ca9548601f926d0a8d547e2dc85e0aa3b0174041551b80aa0582a3ac06329814b061ee92c1121e51d2a8cc1eb21e9545e8c69194a31346244c85515a632027a934c5cf24d1544e39785bd11d14d4e3d185e28f7701749a988ac895721943dd44a9895612a4224841aaa230d9c3cf8754aa1f0864348550d808e03f404d550b80d21582a84c1e506ce02daa83c09b013a0c34a135415849a505401080e0a86f011ca1b4b99973202e2a82c0690abd540e29882acaa0316cc8e854ff901a178aa7ec03300ba46ec067925d010213bc0b883c50602276220fc1b7083e0582a7dc8b5117e02d400080cea9f3018c2af54f7939a151aa7ac03f01654d2e023934b255553ce2eb91c2a86f16cca1b476f8fde202a3b3c7670b221dba03ec07d245153c633581daa9df00bc18984469053209c41485a6a9db0a2406d825ca9d713c442d54e98022007c17c54e7876a090407254e58ad2177aa71c56f139d53863f9880ea9bf207c23654dd89ea11e2a6dc81510b553663fb84510932498244ec7f1113a0682a6bc4e70a2553562728512a65716a499554d389a228faa68c7f12935533e4018a3ea99b04fc0d052cf83a64b3aa65c4e52993114c40794c7a46a144aa62c6b70ca1161e2c389650bc1530e3d189c4a98316fc2f09481234952fe39c876aa97b1f04a54c5ab0be15196053822b0cbe519406751b7916222bc4a391b729521522a5dc03d29730db405a54b7a8ee2712a5ac377019152ce2838870a963182c9e3498980a22622a57c7a7137252b64cf897d0e0a1f6c31754aba91e0bd2a54c063114a254404080830ac21154a01543ba8764a72a53c32f11ea1b82a52c063274600e4452895112c602042af85df032e1a7413880b313ae22c44bd89470ff61522a51c6290d361942a50c0f704860aaa9d6c7b72759527e2d0876891eb256447a549d80ea473aa4dc80f246a14429f0c03527c15266312861ca92f19aca4ac1ff2539524ea3d85de835b07040d68446a6af174c9ab5491a6a6228a9d4c6f12751523e157800ea78f1dbc3b48827278d52361a483790821522e3779370a913175412180e0a82b1754a0a54878a720ab2a42c5390821520e9a98960a90323044b5547f91d22582a3ec10323a951ee455896aa8f3018c9d1c033274551de4a98964a8eb25a42f05473901a02d28e4c0f723920ec45468533068a101aa38c03b016951be1ed80d328db4634485546ba31a513aa34c01d013d519e335825ca8cb23044af5463807217142b5924724d749ac2a45271849a49c2a22c807288951860058082a8bf03b49ad52f983724be28d8c82b08f123ae1b0872f11d650a216cd1b105b1517618f840aa8b722ac0415459a64a094612880e0a8af1b1c3f45455809e16c4a0048eb935a23aaa29c92513a919a633485a6a8a3011436e854ca89f01a42e280cea54300e42a380810c1a4a82a26c69b0cad512e18f94498b060282a23c44504b95116176842aa72f15ec9cb54018aee500293fd27f0a064aaaa21c5d504a649faa20c39d01a54f9e0ee93e703b124760c9891ca35f172c8d7543f889a203aa1ec44507715036090940ca87713fc0ee543992b620faa1bc0ff286b0dfc06254338b6214f405580ed282b093433580e101ca169c00e83ad282a077aa18c781285f26dc45f542d8436491aa15c3150d9a0af2a14c6dd23390b5618f82d4a33b1cbc8ce52f786864bdaa13c1c3035e111a992c0e1264a470aa12c029023a0bdc2098142a847) (ReplayFast.packedGroup 6 0x21dc5c88bad173e2cfc2769275265e14e49628aa304b627ac55c89290cfa537c7e9821b21354cbe12f8ba910ee2eb45cf8b3f09da220c4408b85144a27ac49494df14360a3414b963f157149d612f8ba91106220405580ad0a5e14c493a9624973f02bc25991de970b097c5d48877175a22045d092c509da207c292885b120e1de45884a0b94162e441e38b11170a2e7a8fac4e114162e4499791f5173f2e7c28951f584be2ea41398b8515122c4426983c715f5009612f8ba9015e0094009963324b6477c415847d15f60be442884fd23ea0f1c588532f84be2ea42708987141614545948b9109a209cc54452f1815e097c5d491df167e13845cf8510a58b097c5d4888310ee2a8c5c88bad1572230e27688c284bf2e943f6825f258a28de97889e084bf169441b859304be28dc5aa887b0eca246459f80ab08fe12442498afb15120e3c29c962ca58b097c5d287ed12322cfc90cc81b108128de12f8919167e121c2708a371722486452a827529922e9290cca371722097c48c8b3f09c2121c05780ad174a5324130826d24322ae25c2c26104ea09b452a92c5157128de12f8919167e13842438b9f2676282a42cd233101d097e12f8b5510b22c4451b847f090e586a51bc25f106e222c42c8b11175a097c5aa84e7102a02b435b86a9173e4cbc55c8a0b127249dc42d96370ee21a141dd8b85078618e45bc94d11749282e35b8b9f0d6602ac056963090b32eb412f8b5509ce02ac0568859141628dc35986b7173e4cecb18c5110786589608b8a24a67724f4919965f17492e7e2298ba4941712745058afa946f097c41b888a941711fc24c83f71651216642c87ed1749216656b825f16aa0f2c2278ba5175a097c5aa84e7106e02bc055880f1116275435b92170a2211fc24f82131511097e42c825f162121665d68815015e02b450584f715ae28dc1f78ba507760edc3f684570ee2111440789c924ee216c42c84f30ce258c251bc4f7120e0fb451249078b4a166c0568a370775097e5d68815106e16942c980ab0b360e54278825f17421e543b28779149227ac4f7895b120e2e7c99d801b0792289457d9625071e2ca423f87f910814cee1f98afb0e9e446a5cfcad7079a4cea12fc4f1102a02bc056888517222e943f68b9f15ae115c40789c924ee2174338867d0cf22ae45c284f90316097a5cfcba5173e4bcca754b9f8efa1c545cf561bac362cfab33d43f165159961fe8a24acc705cc0d05661889e59263f9949a95d30f0c5aa8919175a139c59484490a2224f448b8ad715d22e92b12c0ab07f25892b22cafb2c8a5922b2fc7ed101d5976180832eacb709842248512acb31fe420c565789a65952b1ec81f09c202b4b1e885b16221dc41f383baacab02bc0558213151212149735653a42e144ab28c93924ee58f442d8b110ee20eea574c45716522ba4b27c7f3082d593622d964b900610aab24c02500260be483e564782aa0832b22d64506da4232b22c0ab1e954b1605780ad2589590e1b690b4ac830d1c17a563f83962a22b1ec779103e53aab0dc0af2c3558ee14f8410ac73206c2365637902a2172b1ac4fd08f91eee3dd926eac6702bc25e91deac63097c55c562f901e57ae42094b992b6272aa28c5cb2bd5471601f94b9238a5142477c8ef05b553263f694c8954702bc05682570b46166c551888310ee1a3ab16c0af0156084ab15c81f10b9504e019805d2826020ab14c45d100e0ba4217562589820e3a461c81f0cfa2172033d625039d019603280671185589e0908148a78317149e04905918624141d256258b0a033a1fbc5a50b2602ac22e82e507120e4421583f7100e200c3b256239012057c91156218f8e21443b5561f91ee0cbab0ed27711e5586e27e8474ac3302bc0558214ac2f288c510802eac2b08dc0fd932d018600742c580e0aa0f140ca8355e182025782122c869048a1a52b09c465088d51b6069946d07b9584634d8694ac1f0f6c22783dcac1b0d74963560b81361c7c04c53d7807a4f5a030c32706be0f8202fc05f00c158260ff91d0ac0f0d74adb5605a68a0e74b01d46d07b557f602895fcac0316b408291d4abff01441c080c4abfb0e0406455fb88ca0d62af2c0630ada5792afcc44506b15796af289c4abef117c21455ebabd64692ac3d1bb060201740678033010205c42779586abeb167c01755f3a8fe1772af8c065043e033aaf7c1b901415246a488080abdb08640c882a6a9e70ec4a7951c981c6472295fc011257d57ae45f89b70f0557a61209168abcf16fc02e85e12bcb51ec04155e38ada2714a3d93068bf701bc2fd55e1808e4612aefc20906f6030211ac12d046a0762aeec45d0851576e10480c0abb3108c17855d7840249c2aeac34702121042ae9c5d501c157462dd85e2a94b16e4a52549f8b1e527aae7c04d0aad57362758924ab9713cc42f55c9844a5552932c5d707624992ae3c223248d57162de879d0bc5543e2e2950eab871f042d585f4a62322c445388ad129e018c2e180812622157a96cc5a925b157062de85e0ab7f1cbc39b9380ab7b27b442e55bb8de216cc1c29370a78301a48c6894f27824692adcc5b3070e031aadbc50d07c156d62d68107131117ce35385f2a69b011c2d8934cab6707cc05c55b1918e1d4aad7c0390ade151aad6c06f01d24aae95595aba4fe541a99ec03f0a8d)))) (q (q (ReplayFast.packedGroup 6 0x3fbaa07c2ef281d5b16179922f08214ee600a93b8acff0d1421082f2a77b016c9de92bea5cb01bcb3f52cd81624b3497256c3842e5a4c109425180ea0942af4c077264949c61bc87c30de257a289ec1e103e607bc972913d24e240a2b60d09903ea3fe2b5fc0f7075a090406f55e981ee4dfcaf483a9075a4decb5ec53306a61042af4c0f72386039420580752bd14b4e0d892d2ad7700fcb5cd4730bc15ade345868d0ca15ad62e194f8ad671f1c2ea83b10e724a6a4e6c9cd17495ac62dd96af8cbe23a2b56c191063e0212b55c19927c200240a155a18f865682a2cc5d500de03cca2c51a180de03cc02491a0ad531a7488856a781c2091c99256a58ad21782b51c5692a3d5a8635985f0ad3f1a9c34a569d8252080402a842302d14a4603780f12521574634e95d0ad3706d4a8d54ffa9fe02cab4cc5d504860392b4bc019005a0bc2b4ac5d501cd5a4e09481dead2313d494c568f900e10aa9bdca8d26f55a360c58446ad1721dc20456899126228ab43c03f0ad22734a8f568582fe4c92b41c52f08215a0621182f2acff03cc8e142d9808a0b62a32c5c928c9534622994d0a82315dca08566187ae59828b3c5bf22cd57262e495c8aa9715bcaa5489d88b22272a65c7ed29954d0e2e99342a8671754a1943518f3e0d42b2dc5812cb54f4e08593d2974317145d042458d620912b3ec7ef101d56ce01995b2aaa711fcaa950bf86ce42fa8f8c36723e1107e024841ea6170dbc985548d8f865232a76c50329d94d9e1bc9366ac7b16ccb1e564f889a593ab0ac0eb2c2959362739636abbf040caef550b8b8a542ab15c4ed2c55567e2e6959ea803015ca0054df89da537aa73c5d729cd4fc633393f0935726ac2a445fb81ea17eab11c4c32c45564e262964caa73014cac945598b621562a69c45f2a7147fe40194d28e7f1cfc8ff567b939a1782b3cc1092cef14b420856759126228c04149cd939a1522b39c3550f8659c6378966f8b061caab36c6d10e55570e2d587c306aa04342c095c3082217e42cc88830ed559ae0bf825c8f93043c3e4566989ee0efab33c79f0f0159961a780a0814706e405152f980924be2b2dc10d2341465e0259196ac8307e411c8ad709ea0a9a926d24d0f1d58ee0259640a7a716049e987cf06aa58ec2fc565792861522b2ac03b0165576602a95d8aca716c44c44a7580a629d2995c575265559460319548ac8b16e42b695a6a8530d84a14563f83fa11c411c81d6ac7b0e1c0625197821a465a948c049252158ce37f93350d2158c6a13809ea4a301bc0789250ab5701342bd91a0a69701bc02380c32696162cad548db974a236ca06562da46624aab12c569236956560809594ac3707642cb80e0ac330e548dd47c98b561f22a82c943129a463445594fca63f017498f54cf829e00ba5d2c5bb1749517602e93f2a8b722844ed8840a52f14fc94b540d83c650329fac0ed29e54dde2bb927aa677078c9fa532f80c64f82978d5b113894b9e01b83272bc94b662b8917aa58b4f04451525b8b7a1e742f045738ae6496a93ac39528b9496e37b92d8a3231ef48c8524b80ae4dda8fac6ff2b4d466e0298fd38b5e15cc3778554975b1bbc2a84ba9928625344a3918d115625948d28083079a178216cc2d90a912e9634e85de974315aca824b918b92033a5c2c04f01912de6a2d894c96ab17342fb4b3f8d6a17e2594c06f01e653ca588c35f01712bee25e93a48f2f13b440f846b2336216a3c8c7970b321e42574c5b301912b5e09481d69573040c8e6478d8c6a1a423c4c7890f1a169a12fc7f504bd2a8e05780ab15134b349734a558cf65662512c80902ba28ea50dc1552c31282e184877722c92706404815d1381249e3f783f788ae203a12fc7511036124441f4025815e097c5d4802508fe477c59f83f715f6120c244848f16aa2ca454489272c46533c5d289ed16f22954919891988b255621fbc02508fe24645aa8ba5124e27b4919893915ae0fdcb33493988ae2042493c0af04be2ea4012847f23be2cfc96285391709246612f8ba9004a11fc48c96652495246612f8ba9004a11fc05791df167e120459484851512533c52a8927172209d422883f715ae24645d684ed17420f5c28b893924ee58f45124927815e097c5d4802508fe477c59f848515121adcb2b4919815e097c5d4802508fe477c59f887710ea21cc5aa8b91174a2e84242848309c212047e9845315122bec59489d5299e0fdc90b8a5515ae09d41eb8516804b2a8c5aa8a0b004a2eb448c8a1a880724f49198810804b009412f8ba9141621444248aa316aa02bc42b8927167e58cc92d84bf08fa2ba454484ff15720994b2286b70552100c4474927903e2a8c5aa84e71416249c8fa402594162a8c5aa802514372cfc93a91f494172a8c5aa825f175202bc8ef8b3f09c24cbc5058bad10ea21cc7e98a2514362e944ea826108a6594a505d32f15462d54057825f1752477c59f84e1015a207c5058ba1162259449784b1194162e845518b55015e097c5d491df167e13841ea83d715f6289456b963d07ee27cc5949655242e596a505c0af04be2ea48ef8b3f103e4cbc5518b5509c202b49258afb2676282c1e38939162249dc1dd877110b54cee872932f95462d541e192f124eb24f49198fd2a137207c2354fd3974a2e7e22988109547097c5d480ad1106) (q (ReplayFast.packedGroup 6 0x53e4b28862903225312adfc063217300e485c8082ab17229cac550adaae642b4542558b929e562a85cd4f90ac259440b990b8a2c718a4a62512d82c63d5e89694c48e6b1cd4adf4e139d6a5be41cd81bf1f1a1e8c078916307263d5c2c180a11c2a1c6c70996fb8dba3d728b1d6f9073606fc7c687a301e249e42c180a106ae0d0c9e68a8d22c616ec29882ab0d3617744b18945236a3d728b1cf5f22c63e42b7cc39b26b303c403781bf26b10e6e1cd9108a547079c0cc841525455bde33d94f8adeb00a4a8d55618e5e170c47450218e5e170c48f49c39302566246bc0810106064418f95608257186c095439b91ae40841cd89c2ade754b48da56f18c5253e2490c9210fb95bae01c8963128a15244b288a712c2253c03195a72ca2020c8f3ca850606067c8f356e7872a1e429b5d36b29f10e6e1cd90eaadab1ecc3c756c9a8f655a29d5c0630b7200e44b1896112ca25144a788a72b5e1524ad393ab01050e6e1cd908a825704ac9f8439b8736444c2c390b6a2b31ecc39150b982a625fc5425047a17242f482385bb2dcd0e6e77f911322b20e6cab191148737258c4b4896112ca251448788a7222a5b5401c85490da256bc306894f2d9200e42a495af0ff616f43d1803921ee5794a7c9651258e0cac1919573032e0e6c907896cad935b2480b56d583325942ac5d4f92b1659428acd1131dfe1dc43d185b900c645627a2c0631e895b4e90e8e2aa80f17f4a039572ad9301441c0820b08465ac60b4802905f1506609b8892a77b07fca0c4f458b7200e44b1896112ca25144a788a72b5e1524ad394f901061fec18185fd0e65270e7b289c31ee240847aa85878f46161a4e1cf4b13863dc481096b11e8a0e5401c87a31ee6558c4b1896912ca251448788a72b5e1524963860d0da23d9c01c96d29e8b3dc481096b10072270c46b811b2986258c4a285490da225944538a5d1e8a037c008801f00b64f8404193bd063e0e3cb648f389e8b00e44b18965128a229c2a486d11e8a004400f805b27c2020c18f96eb1e713d1601c8963128a152436895af0c1a25944538961129e1e8c8e185b70baa3dcc3978f6f00c65794ad396512d5e4f8418f86ff03223d1479c91e32ac2108497d56b191ae3ad2ad6c0a92d61270e7a588d71ee24084ad683951d6a530c01c8963128a152436895af0c1a259445387a313865b4e03195e52ca24f8418f81911e72108cab055ad91ae046c2eb8f712042470c02d8eb50ee21e8c2dc9158a887264c370515980722714af2896312c225941918945129e229c2a385492b4e53e49f087fb22ca55cc856c975134523ae3fd88dba2de45944cd899291af235c87488d7204223ac8ac88db215a443c3cf872f135642d2a1ec72f221d4d2e074915b80de4be28acc8d71ed54126025858322b123ae46b8f89008e03a485688db22b6170c2c192a925564d2c824858b11d5236e2eb96f091af40847b688d711b5458e39789aaa273110ca1e48d791ae422a862c4f9098e14ea856c583069e4aa283dc4992439419e096802ea09303a42ea944304a24bda4d5c0450dba0d844d54c4da44a0cca46bc04701d201bc2c192f92552026c1a781af189a4bdcad6934b288616dc2c585d7018a0d6cb6990490f3a44e4864902520ce46d446b940ca09341248da80450dba251c4d589650e5e5b9489c5049a18a432482496e50e5e5b52626d2a9008e03a403787a3255616dc2c580c525ee0d6c626503f85ca1174266842891b73db481088db0b72425402380e900de160c954809b25560d0ca13858b0bae0314856835b0f42313246dc8db226931462c192a891b740847b696f3008e03a4037858325f24aa404d92ab06860d3c2db858b0bae509cab580c506b65b4c62687a122c641ec46d903e989b0c7c2f08c4f12d21c6c38a890f1896314462683db0ede1af41ca83091392037c4cd85070e0a1df462a56f38baa5bc62c192aaa83b1e84516519f90ca467a316c2d324390d2e2c18c148327194c37f941c82f71bfc393411f86960cec223406b823e01ac0c9862d02f55bbe2c191f6addb08040ee56eb85ea0bdc211838eadd326040a956c98846576417b96c91ee5270e3d189c31ece143496056e78e5e5abab18c17f088d4b1e1b292c683ab160cb184185830a07522c3d1b5008a1b741b089470b0e26aab72c5bb0d3a1772b6ec68d11155b3e025834b2d9d5b5e01482f0a123141427b888aa04315a48109090a2631a643208694a25b049c0958636a12315ac77e505fa5f61c24b6e50218ad2159cb7080e9008e4aa49a592ab069e16dc2c585d50bae23ae06280e900de4be4b6991552dca23ac848912d22624084b6b905e91d7442c82a910f0152197c47556e5a1b24354826907f2dae401ab71c98d0d3d5b862b48f6aadbf0d0c3848728adbb4bec06d91e2adb710542565611aa26258217dc33d05f526ce397896313665714b088782adb304b40ef561190ae5842b6bc72f0b115b56b578960ada7080c1c5528780de012c04f834f00de4a1c1d996d18e12478a943c1c3284e4bec94356cf88420bc22c4c0a90cbe1624a0656cd825207fc0b156cb82520804a8d56af81525abab49c66b2d255b26368835b2339075627f81d504b14aae03780e9008e4aaaad8d5b12ba13fde0f981f51fed5b1e1d680e509f210324c7c98f2d8e07bc82256c7931e) (ReplayFast.packedGroup 6 0x3be2b8bd70b1f7946de2e291b6a87b499c97093e48eab26b4a1e8754ae2b510c933570b86ea5a02b5dc52d2e1553de2df96b8a887172c02e88ad1162463445380cf234a5aec040456392ca496a036d30900da158ca7b87cd2886159cb8b8efca8871f34b8a94432e2f043c59f5715a64215f477654f78ad253dab89c72f0f3a1d52b88c72f0f3a1d4aa7bc06d0ac653daaeac395081153de9908ee880db4c2403685632baa043ca7b55d58ace1f3459f94f78ad23bf235cd4f70bc101b62b187cd0a7201b41ad95d51dfd01b6b8885630f9a1ae4036528d84320aa2036d30900da3c6c01f944b1e4501b629c8efd007e16fc48d96b90d364a340368f1eae23158c9848ec0ae170dd420845638ad6158ab83d7010ffe1caa2b1d2bb0f9a14e42b1970b26425c1c02e803f24ce548445688b1129e229c04081910c1a5314b87c6292ab55c361b68faeae17158c9908fb48ac74aec3e685390ac63f0cb85970522115c2e1a49267139e22b4368894f22b249ae37f950a8ac70d2495d87cd0a723f0c2b1835b2e0a10241ca86b7111e215c887805d007e1cbc2e5926b28a1158e7e1805d0f9a00fc93389cf2a4222c4368860d114e02042b18082ae131bd440182f2ae0f42d4b82c05d06b600fcb81839508120c7caf380830e9a4ca2b81c05d007e16fca60926ba3761d3493557018e561ca436386fcadff08641ca9534ad9708641534563863e064402e88ad129e531439186290dfe158ab5dc17109de27661cf89d88bbb00fc2ee52bb8f9a1ae635c810f257503361ca821901995ab62ca858d0bed586e37487e8ac2b1f2cad155db8f961caaac7c6b30cad562e284827eaaaf108cb65552d8a3e51ce434888ea04b1f2c3599024a89b1e742de952ca8971e742de96b8a8874c847765419a14a1b7483f5403863e104c17949738b06418a0cfc973033e23e419753cd837241229e5c6b7111d4eae27a84b389664a629a1c5fd02e623460d088d1248a1852949c56b260d4796a0c8080a37f015494942b5856a510a8cfc541057200ba546c1ef206508f611e91088e6f1aa431a95228cbb1cdc32e88e8847b15a411e49218ffe1bf23a3c9e710b50d2e8df95a48247048c090892084871ecc8cf423d848608f41a590ef151a1d1c77b50258cae5ab43954747a64200fc05285b9204a1d343a38549128625344a3894f11d222ac4b29645260e5944a7c9569060611540b986730c060cbc8f2862ea04b00fc05a879d236d01b63ce803f014a273c05a952112361b643698745115a23a44a785ff0cba19cc4ae855f0aba267403687048e934c8405285b9138e5a1ca8f86d9204a1d244b1896112ca4cf448f894f114e25d2864d4732a3d411e01f80b52a4222b4458860d2b1540964a1894d129e22acb2293072ca211541669402951b090c11e834b21de4c8401f80a51e1216e42f096bb12c625844b288af128a253c45380b3267a152436c8749123e25d62ff95e32c8a594422a8303027a0cbc30a897511f517762dc91b68697090c88987a3007e4eaa152c45b088d08f6864834b204a06fc0788243016216e4823858301420d0c1ab9193047a1adc5469557054a0aac2638392847b06fc078858301421774120823d25ed177601f90c3236a25344a388b712ca02e42ee81e127954a1e0df80f10b0602841ab93cca3270db485750c9a1de0d2e81281bf01e201bc121803f06961e8c1b395a5116a22bc48789630bc216dc8e1839528960f6a1a5c24306964092823d35920490d2e07880b126b2411c1c6834aa12f2a74807502580de090c8c99135250e4c849a1944d0f3a1d3484b90c927c607bc82481b92049513699090af2d0e1b442c1804b069e1c9c8de82b705721c2a9a1c583264200fc05a89cf115e1b444b1951f0f361e74864834f0e554a1e0589321268642bc2c185d7069e4a1c8285343a686420a9d8c6d1139d4d0e99081e527c61b449a190c2a327090c01f91930f464eaeac795a4a687160c1a789dea32716e48c98242a37b00fcb43951f0da2258c9d882f4a32700fc058858323260e348238c15016a548448d88b1115e183434d894712c61524a8f86d10f3651340dc91bca327160c037803f20920d3c0dc9193116222bc4a389630a92547c368879b0e55464e8468a9d2035418e0259192a08f0d7c85d4f458d3a246a1c0c0510701384e02592508f0f418cb0a4243848644221cdc7870f161c8a121c5690736384caed90eb2226161c3d18f45048619c42dd85e112c24d0c0289063208d4d0e3d185bb0bc22584b0a91150e5e5abc82b4243a2263d143d1911101d6090c35594892d3216e402d80770bc20ee44b284f7114e0aac0c89548a1731e8488d506380220054075823703f6586a7a2d0eb20c6175c07590b90022522407082371e8942e6831961521723d163b891110f4616ec2f0896120ae3d14ad650b981d61dc4338948900b61e8c01c85b9138a258c4b08965128a253c45395af21721522831d0ef27561e6c07580e329ce175c0d6937b0d6e14dc9a1843f111e418c1568861041221548ee87e30c6e53129d5c771007257944e283272755576e1cd96fd1c250e061c095daadfb3bfc023858324a1384e2b48e12adf34bdc0d580a0a6871adc121886526861a4c44787092605384e7b285b91c260e6c7b887a30bc2258c4a295af0c1a25944538961129e))) (q (ReplayFast.packedGroup 6 0x4bb2254d61106aa17fcb0884a9021a44223a2c4472e52103c33bc4fb0f2917fe2c195ee89535d04b08973306aa149c7cb9421007e02d445688b5126a273c36986d92a4204cc15f80a50cee07cc2dc90c90e8a1d2c47485ff0c2a25b44bb889f0952208c4504677807e02d44578963115a253c8c689cf0db21b44a259521014a16e486494e50e8a23a433b97151fa93e5eb089733284258447cb974106aa273c368973513bd19dea27955b0cee55ba7cbd7412c220d54036803f139e512c3688f971f595d0e6338267289d5d061b7852721ed4e9e2a485470da218349d3573f80da4212b9ed66d0a915cee1c8840a9fef3fdc87a5739821a52cab99d7332e6f273cb97c6d12e5e5842b9ac5832c215ca61d59728ae67149c985515b81e6456a293d6110a4e273cb98c6d12e5f0d543e6966eae2b160c4ef570d84024a727cbd4f70f3659ba77ad195072a3bd2293c5272c223e5cb42c5832835566e2ea824d01c14ac629797268a4f58447cb835b2b361744958806f01e61f3c2c08355082202842939684ab370db4b088f97165242f4036907d01e642d43ce95c112c622bc54e915b1ffd1f463e895a2a96715fcaf74f9786b658447cb94b3068e012c08687cf2cb61044acd807300e2146c22354b3ac223e5c08687430a861f3c2c083552e0e52ca051c10d0b02028aa59cc4f0e9e314a7cbd70d29663e5c88497152b2307bc80b4f979f2e3f040f793e30e9a5642b86d70d2c220d1c1ad95d9abb2007c9e65729875e111ab8bc1ef2e2b00fc05993e3115e1d344b1952eae1b0db485b4ed183de07cc7685705ad0a0382b75d1950eee542ab68c1ef1da55aae0f98f10ad4f1b44b0ac57d2bb558460428efea9c745a4205542d8afa58529bcc57d23fb1a9c2fc49d980ba172cae389d9234946de3e7857d0e5540960b9897a8bbb07bc80440858bba02147f5c03f016a22c4453857d2a4218344e786d1204902162ee91fd29660dbc1ad806d01621f3c1a4808501f61744205841107523fac9f186d10e9a4afc1798be701c2116c26192fb04253fae1a487cf01f6102c1d485d12d8e07840f281ef236e40447f5959b26f25a9a8dbd0f700aa0d243e780fb08161744b6380ad08465764acd96970052007ca8d80e102fe53ba042c34929660dbc1ad83c3007e50b405993e311621b4445388c9010a538c8db8f96a9c74f8c368803f01660dbc1e19717236f538c8db542d86b607bc80b81e106923f0c87b803f2e16108caec86d100521524a8d894d032222ac9f251fda64242da2c2d42d043616140e89535060213a48fe54e3a642510e01f9442a96701b4845408583320212a01c6a926ad4efe05a88af12c622b48c685bf287a491c1358c66810b0214a0196aaa4d75c64a9745dd8bba442282ac94f11593bd63e68edc985b1f3439145dd8bba3bfa4bad27710b917761e1803f0bba5ca247dc0772da11d263e6872a8bbb23ec1e1874912ea30b42ee497586920dbc1ad806d12ea30b4842908f0f6e3b72616c3c31de925d6990806d078600fc1d88975211d1d261e18c2d1dea177699085b900c65bac2ee87492ad249bc3a682712a953bd6990803f12eb1e74b08925b12c625844b288af128a253c453926f0a92151c36c89749dbb14bc2044c2da64201b483e48fb91f63bf447d9055016201b40898fc1185a00fc933932107865c548db4c2da64201b41ad836f21ea590c1a4840b0f6e017401f9089221e4e8c2e590152e3e27feb858945277d23ee82a80b100da044c01f80a511f64c844ff85bf185a512c4e780b529ee246c36888ad116e1e6c3a2894f12be196476e834924d61c8a76ec69b1dba3bd434e8ef10ba6543a616d321078600fc1ad8ee90692102c203879b2a5e258c4a285490da21b643a894b305e648bc6168c0f060248a463d49ff91f63b024eec63526ad23ee1e1803f014a4c84b8685bf00ba2774b8294e3287a499ca7b891b13fe115445688b70e8a0c04197918d12be23ec067898d0cee09ac350570586b65c342df932120aa02c403681132e0a0d24205879b2a5e5cb64b08965231a229ca7e570586de5c3499087cd2e0a14bc85857198b7e258c4b08965115e4634453926f248e098c9f2570da0aa02c40368113078600fcb94835b2e1a0d24b81c7cd08154156b818efd072a3f0482a939d24cd41567e08395007e0dbc87a96432e3201749d1901527de171482a8a130322555ab8cc06d21115c0e1ca80b100da044c01f97031d825c649ea5703816201b408983c3007e5c0cb94d44b0bba02d2b81c39513ba0d6c1b797032e195c669908ee906b60dbcb93852f1df15c0eb93852f1f795a660bf81c493bb00fc2df970313ba02d2a59c36f2e3101b603680f72e521d0c05885390f9a1adc2078349275a14e44478891104a03dc206969929660aa42698390ae5301b41d683b12e515cae3e6840eae5314e43e694a127155c9e1a487cd0821528607b9699075a1aaca4480770baa5282abcc4572af152860d6937b0a66528288ec52d223925261ba840891972524465814a9477201c51d5725a6123ba2a21d44301655c8e27e83c0adff01749f2925d03220c7c15196ff080d524602e9490ac230294b08925aadeb108cb7a572189720772b8fc8a5117653f2b74d6e913455c762df952f2902034ab7ad6f52bb146de01f91b6ae3715f459f5719ae16) (q (ReplayFast.packedGroup 6 0x49aa946c5bf2b5105d60ba90f6a36f1c2c3914fbd8b9252420bacfbd014605d27decfbd02ea46dc18f834106a642747e18eff0b561f3c1ad803f2a3a504c45281e103ca25142a485470da21834a4f876710a6415c09496ed253a11c4b468fa4a36f42747e18eff1f7a3be41ad81750b561f3c01f83c300ba46dc9f180b328261b4445682cd26ea1d9c8c6944310a64fcc9e3812b21c546de01f805d0afa46dc3688549128625348c688ab27e64f9413192470b6e52f43539110a4eb079483b4fbd82ea4aec8454fa5a93e52c225cc10f2ced05d60ba8fc31f4a04cc036803f097243d42df913f1f7a07844eb93e301661fec45688af231a253c4b1926babe22e94866c97b2ab53ef63e1835b007e433405988b1128e3ef49f79068a19b098401f92cd1f7a250c4a3918d12ca5d0a7dec1290a921b44a4f876727d24a7225cc35500920d6c84e87c3097207844eb93e30c1a1b443b384d103723ef40b344b9897244227dec01d2ddd12e63e1835b251a00fc1ad85bf06aa1f0c02481e520ae12e44a18947231a259463382671f7a033a25cc1290a92151c368860d293e1d9c0ee84b902d1427603691129f4b3f0c7d28174a10b5bac7d64fa586b60d547d290f50b7e42743e19085214b012401f81090362102c04c839500b6469445d88af128a02cc2a381e10c1a4c5284ec06d261242727d2c35506b601b47d290a50f8659e484450a5809242941038109036214b420380990546007403980710a06107c2234fa586aa0d6c7d287c32cf2422a7dec05b2ddd3e967d2835500da0d6c01f80b3115e258ca97879b2cf242327d2c35b06aa07847d2806d21193e9608481b10a5a59e415184070f3608641ca971c9e271bc495f93cc9df31bc4b854633a19a4f8a0bac0b102ea0984089835b00da49ac87a8ef9057e01541a48fd11e261bc4ad0948d05ea5c2415b82b9239e211c44187e90c6606a430d86509e2716fc01f8f1325624d84b8f4ef982ea49ac87a80b104c2044c1ad803f1f7a16fc7d287c31df202cc45688b1231a229c93a8f109df33be4958c5bf007e5c640e495689f4b43d40368fa51e2549ae058826102260d6c95880b104c2044c7e1910924d628cc77f528da7c61b44ace4a3386b61f0c2df803f2e3228cc6338549039202cca0988af059a5592935c06d1e063e962df835b00da00fc93597190f36319c5198549039202cca0988af059a57ba0e4c26704e252420bac1c921ea0d6c036803f016205d415f8349251a3e94089909d1dc216fc3e1971f081628cc45783950a8e02ccaa1860d03c206449d4528d9fa23c441a4805506b643d494686f105ea0adc3e185bf007e53f49d381e1016622b4458918d114e46ec93a8395052e10229d3c35b057e43d401f9505274d53f60d994fd0a421042a82c5bf2a0953f60c8829d2baa550a946c06d21f5447642387e882eb07240ba90849467250c4a6918d115649d20bac1c921ea3ef45198ef906b61f0c2df803f02ea15244a1894d231a22ac8dd951d072a0c7c88e50cd8166504c45782cd2e3d05d62df8133007e02940ba90ca946716fc1ad806d007e43347898a330a92250c4a68947231a22ac4b291bb2a3a54bc1ca831f0f36447629c8408946716fc099803f014a05d616382cd02ea504a0e4c1c908460afc1ad806d007e0d2417986d10de215244a1894d128e4634455896514664a3488e8ee7214a16fca7e511d884601541a482f1056e081cb5d911d0a5a13543db9722a51b0d240368fab1fc23fa4b5d4a3388460d2402a82f1005202c408982072d3507de9f285bf18ce033c0c8869b2d9507260fb8a331f860724946803f0a92251c4b290890f86319c34d95ed8a5e21444485275aa3a49d48dd528d94660d6c3e1852d081a0e5401f82070a9225344558943231a5bfc4a389651dfa16fc63380d30d364a320e4c03f0a92251c4b2894d1156250c8c6835b00da072477390a523330174a8e85bf2a5e469418f9198839300fc2a4894d1156250c8c6835b00da081c29696ff03923c72519c03f0a9202c408982070a5a3f0caf687c322122534455835b007e28cc1ca8409063e547477f4a33928e2594633869b0b7e250c8c680d3043228caaf6c35b00da44340e4c52d040e251c4b2894d1156250c8c6806d007e319ca97869b0f363c0c9f295ed0391596e0d982a6abdf435c2df97149fd31e6c3db95c11fd107de1ad86d12cb65a24af7806d007e5b9c2df80b3115e07dcb8a5689acb61b441ad95ef2d120b34163813300da00fc052910d1e0616fc0ba5715ae3e3bcab73d0d71e3a0b34a09417580ba05d404188a5128a003c3008546ad1301b485d55358f864dfa46ec06d1f8907de16694131e05072602e953501060e5418f840882eb017404188a5001e55540e4817503ee049446e565b8da20d6c0368fc52bdf1f0cace5565ae3e3bba0e4c05d2aaa020c0e49688a7ff0894a2753b1809202749ff80a080db58441aa9733009601b408687cf0b02596c03980712ade0d6c9d89564aadf473c208406dac225cccb42806c9f2f542c37f85278b061c92036cf9700d912a60bd950a80db00fc036852709523fdc87a836f017222c44a3972f0a915086368966e9fab1bfcb734fadaa16556ca279195061245944bf8a549f2f5cdc254852700da0dbc8088fbd2e2e4212450d1651386268a411d65b00e6) (ReplayFast.packedGroup 6 0xd6c20583a925d909e62b391a101624c2410b87c301e601bc1aa809d002a02840c8803f038606bc76b91c301be102c20785970baa086427c850904b259bc0ee8763157e221c34d85691fee02e445988e504f2428a76bc3a9075a111a768c1df04293b2e7688ed71d9518ce21186329dcf3b940f28ed88c6701543194ee1a27e07b483b4ed580ba4f8246ed46703b9226e26681669133553c87d434585e64ee4b904339868a0ce422347c9a27e07cc85446338a92151c368860d2d610b069dc92a0856b0da487d41258826589a087c10f056a0494160901706aa1f0c84581ef1f3517e605a88b1128e12e6a10854888e30de476a440d8b725392160d309021d07dea778317088d043e0fb8fc311ba3bfc15a87c300da00fc05283c300ba4e8c206835b0bf2043c0fa86d10de215244a688ab2a3a4f9418f813511360b0486584b92101103601f80b52a4222c43198898821f01749d182b5024a01b41e1835b0bf254d40f4810f1dc21ad43e4410f83c216ac1ad93750f861d9c845835b0972043cb5e852d06920d04924840d09aa415c23883c0946740441b48ffe83ef28cc77e8ee7146600fc0fb80b51162251c2a49521024a01b41e1863320293b9e7e08a3383ee01b41e18a331dfe00fc05a88b1128e1524a90863323c128ce0fb8ec51fd21a6c354891b0b763f8a319c7fb016a22c445388ad014a18ca0fbd10911ba3f0c0fb8a329dc301742fc93a32d813b5e76881f51dc128ce77f806d078617e40fa90f68bf300fc7f041f791ba049415a8fc3016207dc0898eff06b63b540fb8a33211507de2968eff06b61f0c01f80a500ba17e40f081f70a92151c09e813927ca550c4528395001e10241638349216d3b563e183490de25b14ad048dd824a405a2fcc5bf282649bc18f88ad08124634b0c42b5824a0ad41aa88dd0f9e17e42c0803f016a22c44a3973c8bf31f3c1aa810d06b6102c20884f70b02028423185090bf21a6c0c8806d18163b5476b88e383de238a76bd3d321513b560869319232e402c16682cb1896480c61748dd80da443409282b511ba3b5476b83551dce3c747cdd42127c53c7676b806d03de4232773c06d0f3654bc4b188af153a423276ad309056b049403682b51f363eac76a8ee703de2a749f189d7115a22bc8c6894f12c6429478e87cf2199429663390852a5d3eae09282b51f3601740368ed7274642327cdc06d1f363b1ca3c8faa856b4aec09282b511ba01b401f80a5078602d4a9088ad1162229c4a385490ff625dc78e90350c6750f402e951d08aa479417fc2c505fd0ad609288dd00da3c848aa803f0b7e18cc03682b50a5a1afe81c81f5227d0ad60f085bf007e029402e81f70a92151c3fd9039027a04e49f28a13114a003c35f82c7060a0ad27f0d3e313ae02cc45888a7115a1fec052805d28264f948f282cd1fc1427629c93889fc3067417f4ed780da406a0fbc05d128625344a3918d115625940fb4439827a151a0bad6e922c9049621c812502ea427221cc4391dfd270e780896700d24fcc76b44399fc205d4099803f287a499c45688b12a4246344a788a7007e547422a805d0b8a2e84ad3944f232a05cc18184ef214a10e49f989c2a14b115402e91bb019e0c04852520d8f8612a27f0c12502ea3f8484ec03f016a22c44a385490da20d543e1966e9fd70df43b38853278d3f860ba8fe11fd63b02823c57d2b3d3f860ba81331f82548401f80b51162251c2a487fb115e229c456894f1d8a52947f04fe98b72411a7f0cec50b724c1cb2894f908aa4d0a2c2c3f50e5512a61be959c824b05d409284a90b092766368931a89530d5401f80b5115a22c44a789470a921b442c184a892ef00fc05a88b1128e15244578963115a253c8c6952129ee4214633496da31a253c8424585824a05d41aa973900da3f842dc8355007e02d445688b1115e253c4a389630a923fa436885832dde1c9402d86ff0ac1049684e817511ba04940368f02824b01b41e18055007e50f40c895210c1a029493388ad00ba0afc45888a72a3a251c2a484550ff60bfc449811d02c60784300918b231a04cc30a816f08aa25b44bb812511aa06844ec858485ff0bfc35f94a6a3c3499c01f93bf2b1142760ba88dd213a3fac3e7806d007e02d4456918d25763b9c866d0cd27fe3c92866c57d0b9a1a9c2f8858f2a1d42960b884ef2419427646e8175026601b401f909d214a3c7477380b50b7e246c45688b12a421a748c6894f128e57c42a487fb21994296099803f287a499c02e88ad116254848c6894f128e15243fd90a527e6065c86650a5ab12506284ec06d1e4204cc036803f24ce4554130958892df25bc0d04175a13a05d41ad91e106aa570c7898369026600fc7d790a503e6275c9f180b30ff622b4457918d129e258c93590d2a14b0d6c1b487c320fa0d542e290a4a3c342743e1835b02ea00fc7e1931500aa0d2437895a105ea4ee4b8482b723c216ac958908b03e6275c059860d115a3e944a7970ea3c34c541a4835b213a05d47e187c3007e02c48f0826103e6044c059840b115a0e54a8b51e186b605d484e931523c23f0c77f803f016622c445388ad231a4f8c9469108a3c30d24378967f0f8607840f6908b00aa1bc417a82b7293e415c8f0929ca62b05d41b490b6a5631bc42d5937306921f0c087948d081614841e0526b8b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e942ef860d0dfe18a41a98f609a3b037c8408eef1fee40225ead1091a3a2f54161907d0ad244fe8088f8ca0fb037c75c907d1e7d4336031856912c625844b28945129e229c2a4964501061b4485ac6ff063e1c8a83ec0630ad2170c0cc93e12a96229445188a70da2153e4a2894f12ca56bcb2296b5174a177c30686ff0c520d4e34d87c301be1c8c3288353038a01d40bf854f0baa3e2a68ecbd51e9509e6254885104f214bcb1484d711222224354938297ab0b0c845858512fb037c77f4585814a15a4022806328f252944578945016a4da4ad785491146229c36f82c7129e259444996b5174a05de0bb897a8587433416190b501be3bbc2b680630b0a3cdc7a48563833200d404088a70ac62f522c2c56d20fa51e47ff42c3a19a16141618d1d12fa3d2c1b6835b211a44369ae8bac92fb34744be8f509fd31054730497d8ada00dc03185c3014a02d4b5c88ad116222bc45b894f114e258cb2296b50102177c3b9817312be180c339862f12fa262c3504f9b8aee1c9268ec0371e8234747a0856d00c6496c4b288a727c23ce27a0c56d28f2405a68ec56d00c615dc5ea93e101063d0418f87c30dde1caa5eac5771146253cb2286ff1f1a1f0c377872096531f343924a8da8f6496a161d08905863daa2a7c0e707d6038216dd2330edd0b0e80a90cd0b0a0b6c7f58f9b03322a34052803700c6170c3b880b9115a22c44a788a711924f8403f8567063e0b0c08e853d01be02b43e6872b0e524bb437f8445087a01dc18a8565038a00bc314854f0ca50b6e0cc8a8d006e018c87a821706d2105459495b31fd222d4458856711e22324079814b001a183416d86d10aa216bc1c84b9990c61fa22c2d0cd19e6161406f8ee48b0b161406f8eb91fd600f406f96d1016622bc4b18771042e2f54a8f8ed31e221e6c20a85770dde2e6468e4bd581be159cb6885af0ee21bbc3e18bad1732186430f8ed30f861cac9e383f517aa10547884b99886210a422e87230fc210f4385458581be3ad406f8585221a00f41b68b991dc93b2e354889097331e7439796d1016e2e64457883712c6571434d852f0f9a22422c2c5c301be085c7658585221b037c7814585807a1e741b680b9116a26b4b8886d12d72159c3e68be70b0a33f27f5c5af0dde1f0c5d686191fd52eb62d785771759433676b91091f02421c2b69479202542962b69478a00b1e741b690c89eff018ca3c8f7f0f3a4f84a3d95c09fef15aca3c4fe9ab664b849f04fe18b6650d27d5c56b28f240527a1c1292dd91b1615986c49e3b1bfc18f87289daf037c77d4cf381be3bf2640c57d0f9e17d2628c0fb28592ca664095f719e528ce3e6966c91df115c19748c79d6a037eb4280de8f8f01349cd477f8b2e077a06fd15b01bd094657582cf15f9037e62880de81e701040f884150285037e984806f01e60d542c180a1013a005412887cd00de03cc0e181af264a165ca2c8f1d284e0ea406f840b081e096426384b103b9094612887cd01e60d542c180a10e863c74a1383a91dad094698482508b1343cc1b490b284a303cc03795ab00120944882427d882a0b6a128c3550f863c74079806f2b561f1c00482510b0602840c894270752037c205840f04320df428490ff1ed2421c2c488b311ca09f413b869d2279162605a8a9d146509461288f3d00823d62128c03d00764012125c1f5082a23bc05c4031918e5c42004d15b2d0a2ca47fb824b006200246288f628497092c2b383552551092e3e38567283600247f44031a6121f1c6288ff7001200c4b428f5a80633f8401880f300de0d548f640319fee00240798031002e012c7a48f3704960eb42c48f5f0baa0944a2c833f1f5516263ce96e512c62514b988548849700247a4879d0b7a1cbc03780f32386037c2ea8f5f0b125b947a1896912c2092c12389b7129e0cfc2c180a1284e0c7437f877f0ac2157433f8007800e544a81ac5d504a13fde7fb8c5186aa31427fbcff7165200247b94ff7a6121f1c1aa8ff6a02351348da4ff79fee03cc80885d504a24b941d483ad0b0602840e18446a02300247b580091fc21e748da894712ca3d2cb728f6e9fc300247f08f70a017251c2a64ff780125b827f4c5691eb53f8600494371ed93eae0e194489e8b0d54a244f1d80de03cc1d680df09f2103a605c1e920d1002600487c78b023c722fcd02903da3fba2dbd68f2c961d9a13cc37d04f100262c1800884f31f1cb414009a61203cc1aa800907520eb4a1380a0801303cc1aa8279007e00243e1840b06b617e2004c27900da03cc03791c30b6e0d548d0941b014a00241ad8f9b211a102c3cd8c0b2d0e4c3c16681ef2015002613c806d01e601bc8e185d50b6e46840048f44897b12f40ee4f45a06a3fec7a2903c8013506c1aa827900da03cc03791c30baa16dc0508191234600fc84681ef017222bc4b18fab0012435caaf90e09f5703cc03791c30b6e037ca1384f9081e1e6cb5c910c801300fc0f780b91162251c2a488c9115a253c18e86ff0ac200240a182cf181509e62b382791e3b17ec1d48b2906aa1f3c976427981e6159c1aa80a104f20ea41d6942684f309e42978f1c9f37590c8864f1d81e60d54b954ed786aa5cea13cc27901e6159ca0d8ed70f9a0d54058973a9daf159c1aa8b2907521f349764899a616226213cc3550ace1f0c0798b2904f2) (q (ReplayFast.packedGroup 6 0xa8aa36c7b90775447e00a801d013942fe85f911ea8d70d7c1b390dca8cf4c541dc54618a060efaa2cc5032d19153e27394d0817300fc2a780b8a1830db41b390c0a6df00fc9b7854ca89b580c8d2544b8b6650d2a21c5710c424ba275bc66f1d6d50d60fd93dea3cb00d48f2541b873a0f72a0cc23d022950563359288a7fb22ec4a889632dd654ba9f4c79f28d94f4e3cf92c6a753279ca1f53a7849a1a523d7c38710a21eba9d1c0472c794e6e3569268a723041c8c84b558d4e2d529c7c7a10b7a178a9c4c03301714df60379694a6e7086ca275361840a4d7607e9346a68709a4a6a533f889604fc20d532586d243920c0c17f0302038298dc73b0d9d4c568e1850301c14c4e02593fd013d0b660228549129a22ac1939461064e15bc16c5311840a4f7a5aac5ad16a94a262e99288830f18240c38130a6170144a5a4b9180ba2e42978d4b72c894bae2d891d480130024087529b8ba64a6a972c5b301d64752958c2092b714a8e30888daa51b18dc9a05281837e4cfa935c60d249706fc2c19354a493037c11e51e18b6207ecab551a38aee4eda8d0c5af2915465e18f91678dde3e6a8adc96312c222bc8c69166a27f175c175928101c943368bb8728a17715a49f1507f8072433283ec5af0dde1d9281ac3830de24baa80ac56f23c134c62b4858697e732f405d8bf2918f15b44634c838f465792131cc8304d6098c6984c83995a099c641500b8c4254e2803c569021d09f6020827c9fdf51ac4564fab915e251445593689f070ec42eb87390f621e4a7bfc7f9243111ae219846a9ec30e1c5744f5b8de21caa79cd1872e213be62b7806c9d9f14249c44eb7825211ccb764cf3900e1fa2546d713135a25a44e249ff810a422a332c9250cc90216042897c8c67251431949378de21cec2c2c2f5056e46da13cc56900d9067e3978936810b067c13c94550109067e13c8085095244247b6808504f216140cf856d006642dc80291128b0b00cc2b686210aee23fc37b858513fe258c457926f016a0db43e449ff806615b42e1925b0bbe1f2434d931124dd1616865858521b925c637b88fe926f1e7497848ff80ae18842bb8556810b021488048cb83ca41aa2c2c36f2895158e9898728895316bc9be43718df216bc925419f86921bdcb85408584f204cc1e1808501da013c7f09109033e444a042c0390ad609e409983c313fe11fc88480850e863db42c282c3294a0dc44a288ff2b5e15244b889370ff61b843ed8614810b12a42b580df0ac6161404290ba8ac7232c254c563095127fe01c856b04f244244ff8f6d0b0a529445780b303e642c2465c56b1195067e2b59011033d27fe02a89ff06f21dc41a486f105ea0ae415b870b185927fe01c856b01be27fc04294a5115e02cc0f990fa93ff0afc09983c31ee2067e01c856b0f3a496caf2896312c225944a2894f114e56bc2a49645033e5ad2465d13f1eb912a61ba84a9007215ac46544a98ad6018ca5289450951232e7c6925b069227fc4b1456386923be2254c423007215242a386330da218340f088d725c253d2161c0390ad602d445794a484f3422c16180ed119609e4889938f220109e64be91090ad2232c2b182c301da00e42548fff04f22714af28963128a1524166901b06fe1f0c60f4279858644242b188cb09521dc43cd80390ad203b481c85b306fe031406390cd04f200441088ba52b3640da254c03900c615a42e1819927c2552c45288a3114e1b44043894f12ca5914b528ba50dfe1e6c5469113222216cc25485d501da02b487b92a3282a415a546c0ed21ba436c1bf85d5206a30b4b63916891974424465856d12f9232e06f82c32212158c0768a8d1d9e232c3ce872f2026472c1ad92f116531b449c84a8d8f3a231c4be48cb919615a48088ffe919715a43ce8eff118f018c4e2947b27c1158e84580df0ac63b3c2b182c301da473480d91090ada0d242b182c301da594c92d896312c2253cb2286ff202625142b680390a921b446164563858603b488491cd06ee25f4031856d27c2229c4b2925b174a457481a83490ac50bce465854685870bcc1618f6a8e071a5431c869885870bcc1618cf28a9f402c45842c385860bcc7d5908885870bcc67982f3202a153c0f781990e060bcc1618a9d1162232446386f72285231e2b3803321fe0d243b880590aae18340a5841305ee0ae415b870b16511c0e179901528f2153e84482f385e6153c46345638f9a5c9c20583a9239d153e17985630586153c75b419faca21fec381819f2ae5153e03185690a9e3ce49f08a8d1f19153e3788f3900c615a42e193e1114a228c453854e9d6f3d44179c563058625f401f856901be5844031908b27465294457894524de02d42a481e103ca0d6c368901b06924ee417984710f865684a4f922f0812036c0ec8fee9d67258c4b288af128a229c93795af027a59422b1ceb30586158c06f8d1d1d6d3d2e91988de9e930d2479ec5770e91158e7a58eb3058615b47a485631f063dfc79e45639e7215b403185629e933d247c04f4b9d663d2a7a0c96513893ace161908b1e823aca7a4c37922193ace06f8f151a3b0d245eac7cd06a71bdc2bb872a8587037c1618bd506a6401c83f8eed1fee3d6a1a9c5c301be15a468e8eb31e6e3d24031819927c2552c45288a3114e1b444a2894f12ca56bcb2296b524b6) (ReplayFast.packedGroup 6 0x473cb9c973b05da1d22b9dc2b708160bd418b89fd2dc15ce651f845f085a10ac3948ee30b2a16344da930b02255cce22f842b239e0adc291842d029e056451f81852e6a0fe4ada82f52e665cdc985858d1dc61ca2b99c0df01fe5ccab9bc113151201dc0ee859d2dc15cd69ad8a8903ba2374af4c5972bd119b653a866d151156d6ada80fb2e3a5cce46e8a88ae63552c84f4b4789f25c7a582c693198e43e24fbc9f7160a2d1c2478a988cdb19b40ee460b8c1620d43f4572f89f60a92913c7792a650cb622b922706595c8e27b831905495c7e46e8254ae3b13e42908ad715115c6614a815503895aae52881c4a87b055410b541786de43ca94ed29d1e7e07ac7a3529d83ea17e294cc42d0fc604c246ec8dd03ad484e6b08d25092233ea771c3151dc5061622f84f5030a5c742154ee38636533a571d6ab1dc50ce6019943c830b13d4909845f282e14ecb8f929d25322afc22383390042061435487cd110d2b2e47787ed15c520ce3be88da86735c8c909845f09ea11dc22394170a765c7c3ef842d05fa20cc55f92992e32533c3e6845f0a76165419c83c3057e28943ca972f15962e045708bbd244b1fc4abc4ae3a44a202a565cacb2e622a5a565c7ed101627244e8927711f223bc5658add14922b8ab98cbbf16062edc58c8779094a4502b97c88706720bb4b95c64b0e555c9e22b96d0ae47117c27a8447282e14ec55f92992e3e4a741f783a904ba1aa444357218e9e43eab8fd71d147d505e1458295253b5c7c27a9417253a11d2a0bc5971a931674a0b4cc7998e5c846a486851ab15c8633e867b1a99331e6648cc70cf2334aa6ec82b29b95c7e22f84f5085a5c763ef8476a2435c74894879d22415c763d1879f228d061627a9719051609740c2853b00ee037c017805503895c6615b8446adc3503cb4754cf82b2533a187c30f2dc1518618680db28c15c5e232958d012257e2b8ac0eb25d5561e45888a7115a4634ac3530d837e4c32a24c1bf28915c3e05595c4a78b4e5c1c552fd81424d4497e93c4a3a716c48e956ffa5ee541295bc6ad256d505e2c794169f7b08947de56f1a31e4fca9e4c03f27924fca3b9c7732b4d46e601c91b924cd05ae03485c502d55bbe02380e90189584e1128b3e8303175c03780e30136027498a81812c255bb629c8242a6071ecc12193412dbe4c0ab74c5bf1286251c8c6894f12ca513caad867b0bbd5b9e1729386adcb11fc41f56e1861600bab68c77909e2203c4f3885ead971efcb3740b98dba02e2a1cc30d077d46ce05685d723653ce679c80b6a23b21a428186948e7b1fcca1f86e5a872272a16ec2dd0e7a2134376876685bb1da43b586ed0dca447216bc03700fd001616e800505ad5b1e2bf95a2a3a7474ca9c56c5820e50b2b5ec21d17f918963128558ad771b2c15e47e58fbe1f9437e4d859b4636143bc8da4a8570af4a1586cb0e415ac640f885aad37200c61a56958ee245d2b44c77910b61ea44dd89ee970b082c5c2541788ea11dc094866f282d5a16220843b06b159fe348894f2de125b64eb93e3261e22bc4b6967ead07513ca40840cacff258c206536380664d8ca85567980d25842b3bd25f25a559d62d485710be5571602983b50b62174c334403180625712a49c063292559b62d093c0acbf17342f840b986da02e2b21c7c12e3525b64b688acaa0b028404e8073284d19a629e866928210ed62c8950485d70ed41754b858b660e1c5c256278bb624e4a9387a8a8b3549423651e986020f148f4538788ba592a90dc30d28b1210e42187d310893d2e0bc82331e96203a8edc44f0606476a148c4f90522097258ac505270d145628c84330a2924ee224893b29ad2bfe150853a95cb346c1e68d6c95b71fcc564d21b287d2b165628ae515920f2456d4ae587a60f1458a4ac595fe2b141e68ae4913322647b3561980d24fcc8c689610ace2e92b08cba529024fca8ebc23d2a9e475ab01c0630ada59d2af7d3f3290257428d3c037064e469aac4c1ef2051554eaa995889eff12347bf534388a24d0a992c35f26490216130808491f70cf447d558f8afa563a862c285218901ae110806a86a3172c1a8554f81de553a8f0c0fd23c14e462d69390a87704a4a1d533f8ffa4cfa969c4ed21351ebe2d987ae81e303c496955d588ae597aa76c17f29d903462e280d0a583176496042c980820b2299bc5d3266d1cce36c8732a82f02bca0b5425802a5092ae1c7cf021a4de2ae0c6b324d156e645d88af27ad55d62e686a72ae956ce430878eab5346344a78facab4304a40ff866b043207629b6c6290c1a4db4aad559b80d221942e9816b8f2a1e3c1ca86ff02d54f160509351278a0b940b054e78bae03ac07194e726f512ae2e984aaab1347c487d49778ad225da864c03f0ad24322ab5c0fd2acb06fc2c19664aabf492407491ccaa9f03b411e547b8bc251ec9f255358dfe54be18f95118aee1ca2a82c741282153f641b85390f9a28baa79c20526b5538ea79807507621edcb6394e29df33be411e53bf80664efaa7bd4f301c652727cdd25d0dfe0c7c7cd4c83864e320aa49c5b90ada524aa72c3850ed153468ce8aad13d152de2c091aaa96b1cbca8847c58f8a1acca5454b18ad64f02a21c6292a45510602b9442967f172ca20410b821616043e58b3ea6a300549a8548d8a8a305aa45c1b1040e))) (q (ReplayFast.packedGroup 6 0xd24ac98886968f5cbc07d85910b161e545108a1b0b1a164c22f85b52dc20a942908a950d9a1c8a54ac45f299e00bcafb804b03892a3e07d858d0b26117c5108a1b0b6a5b84009829d07fe10140498a8e94ff03ec2c6859308be288450d85b52dc2162c06f8a7f23860a741ff8405151f0714a6791cf062a1c8a53fc0fb0b1a164c22f8a21143616d4b7083ef87de0fa4b9187228b6f0a2c27c82588b6b0c5c55185b714fe0afc2da83a907862894ba14a7f81f6163c0098643091e162c0c28aa31442286c53f8a170d22022c14e8a2507860ea42da85b7057e117c0e2807905fa2a548888cc710ee302c3f8957919c6338433d8cb894ff28941e183a91546004c2da85b7057e0fe41f688dd01f64afc2f2829d0b22190c247858f0b16159ca2f807701ae5cbc3488cc7160a4fe47c848dda3c633fa2dbc5b508be5a3c8e7831b18590c5e27b8317054916d600980fb1546117c20083ff07e623741a485b70aee15f42da4a1b88be053c94c4a1785162d1a07dc7cd01f51a4e2488cf88beb29c41808a6881f703ecac980130c96221c321845f0856473c29187df2d1e286c55185f507520f0c5129169185a1c2443892071dc6167c5458a97151e29a43b282cd072229b207dc2bf15460ea41e18a251a9603ec1a48a8e81f71a4c50d81b5030a053c5518b47015a03eca6782b7239d1a4e07d8a1b0026190c3258d4b084e0afc0a78aa30bea0ea41e18a2508be0d2454790f7142e29fca6796e105c20adc8f1972f198e1a4c7b7836f222e1f0c7d24a1787da0fbcb91872313f6503a07dc349057e2a8c1d483c3144a03ec95f83f9142d03ee22f944501f60fb41f783172add03ee22f9445143606e40da80130c86192c6a582bf154617d41d483c3144a478c7b3844109f213ec5828cc70d265d0c2b3840500f203ec38787911f231b4437b86f120a627fc7c84f67944a0ea455182bf143606e40da80130bea3d9c2be811300ee0a927b3c3c32e852a3e5348a811ece1fc4b91957906062a3a8f1ccd519ee48946784f6794e229a49128a809a97286c55185f50752004c2b38a2508be192c3218d43152a5cbc7b387fb1abe511467f8d4b054942664cf87049a97357c6aa8d4b1ae219e427c8b050d263dbc37b86f120a74f8cb9c4f678752061455180131a522a54b978d710c9635543218d4b0cf228946a181332c5627ac9229572952b0ea40c28aa3002634a454b8a95144a350c3218d4b0c9635540da814f02660adca678077168e333c0bc8a550cf626044f8962b1ae221dc6b787f712f5302e6a18cdf1596351253fca7f152a299c9128a6e9547288414a8a9982aa0842515c45f2e3117d62fa930b07f257dc0ac80c8944302bc0c2845f1436053c0aa8ad703ba0a2c27c8b470b3a473c8b480771dc65b846164a1b8026117c29c859a942f0f94ba143a98f9a0ea2507cad703ae4ee4afb48dda6b603040ac95f68aa70adc17a43a988be285c5078807085a053cb4782ef0aa60ea40f08013030a286c04988dd08825c7406480ed0b1a01e4a0748dd8026285c22f8a0f2d1e201c21686f71436024c14e86430c9606142a983ed029e0784ada870f05de1b441d4856703220a94b9b91e3019203b402d858b0b1e2d1c46e8691144243d487c90992c323f42510d2c31442079cb988ee4944341148358ed920ea41fc5d24a1b829e154c0f0818508be102c27b82a5036a5cd250bc55303c206141ff83492bee0564060971d22d1283e391855307520784009818508be5c8c205829d012607142be8159141e0324076858b0b1a1644771972f00f21e54a6786cd8d9a1c2a507c14f03c2117c544811315ae077497d859d1dc5154e29c855293ef06d42fcd29d13ee302c2fc49f7a53a3df22a9c3f903c2004c0c28a2508be154c2c789f703ba053cafb81c526b60bb41bc857f14a216d24fbc5530b2216342c583fb07e60fe41d481e108be2a249ad95f72d1e10ac3f087231dc61d14385455387f207842a98a890beb4d6c8e895f68aa7004c22f85530b37160c0e2455383c2061422f814f23a25c74af482a4891f192c00943a9815e02ac29c8a8880270ea4009829d1546004c20283ed07f20ffc1d48a1b07860614512845f14fe299c537848f2c960afc9128a94891f2a4453585a50b2627dc3b597211531004e1d48013144a164c2a98a1b015e02ac2cd8185142e27ec507848f0bea28ac7b38a210bb641c487a81ed1f0d3d9e1d48a1b13f60a7c551448f815e02ac1fd8a05091e1f0c82990f31ece43ec0f2973e980f5d0c60397472e92489460b848f186d5d26610848f18815d1e613848f1821301e603848f18115d161809578ae872f3c5ee8bd317d2489618092249ea727fc7a957418e161c9a1d4c7cd075157a656b81dd051657a45a34d2199ee34842488d4498df31bc621848f184531be25284931825317e342959887530ea4403872b0a4645a21d4c45f085a06d41d44bfb98de317c3428bfaae7b115c4bcc1790d0a25e2b9dd73d092234a4683973b19b15cf666a8cf119fe5cee1808acaae730dbc88257338f2a4bb2b13cf1f0ad645221d4c45f08560d24291845f085a053c51f842b078606148e782b72e665ce41d48077299e16542ce9297152629f45388a6901ce077412c86a910c62a5c5438a9f0ef2589ab9cc45f085a06e422f842d029e28fcb99842b02b2) (q (ReplayFast.packedGroup 6 0x28941f796e7012203242d683fb0232475c31b8cc722910af665f8d2d1a5219f442e89ed24661dbc49c8d2505d2336205ec45f2c9647fc02880c12dce2fa43f88bd317da2d1c5f39727179d022e04581b90116056422f8a25017e417454c83ef002602f41ac93dd05ca032406085ad0232475c88040bd854a41740458159017e2a6403c84f909be0ea4b978013030a02f415e82e1110e1efc22f8a9907f6030c51283ef2c2a301a170c45f144a2a641f78b05110e1eccb0a8693198e190c51f8d5905c2209a51fca3f1aaa34f46648d4f1a2234d4671876f08ae151418089c9241e08841139042947f19f46628cc31996151441347e19aae334433e8d728d271e6c34987e0943720cc3b747e19e3e45248a9823d0ade04645ed46938322159c4a08f1f2292454c01c823d28f63f8a170cd471a7615146b142bd910a5caa05ec45f144a0fbcb47944527ba0324060858b0b2216b408c91d7017a22143259732817b16b41fd914921e6209c69186931aad022e22f80bf20ba2a6450d80790752004c0c295f7038a0af42c680bd00a202ac0458093005e0b8406040bdabee286c15e845f038a01ec21688070fc21fac9ee8051057e28941f780bd01820b94515c9df2e8102f605e958d0eda336466f8ce519ba33b466a84910a8a43ca3b6c76d1a72350c6af8d6f1a2e33fc2a28751078a449a3b6c80b08ae27444e588f912b60ccc1808d131a0e346412f8cf0857b117c0e2807b085a1facafb8051057e02ac5fd80c901860b840448a9514e22a5c53483011016115c62640bf854a13e40c280bf0b2216840ed81df052a28fc0aa8a2b002a201cafb943d17f64ee48b68583223d02fe15284f9030a0af42c781db03be0a5451f81551456201cafb8217017e0d3c9dc42bd854a13e40c28a25057a0a5451f815514561f8c40395f70096302ca1e8bfb0b0619343b6916d2772077c335863698170af45158155052a57dc51f880700962214325943d0e562fee172958d01891db6326911f03be19ac8b842bd857a22143b64be58c6e331a5a3cbe1179a19f45f64827a13e1a748a1476d8eda061415284f903ae04bca788637104d2a3e6aa8d231ab2283e405883393ce58aa413ca250c991db61d48185054a13e40ed845f15ae10b440387e10fd657dc15f922f038e01e4b978643104e1d0c3b682e5141e0714a9480930e162f8c5e98bed179e2f941808832941f13e426f8261053e0a746638be917be2f345e784571e95209e0c282a509f2117c56b8013104e14940e2482788be2b5c216880703ae0054049809701860e3c50742bd8752061415284f903b6165c22f8ad7085a201c3f0922f2e5e1e54443864b104d01e615284f907525cbc0c2845f03c201e444282bd15ae076c21685970b421f84403864b0f2a209e3858720857b01e414f81e114362a2405582bd0b3e164441380c90022005c54a482780f2004c14f81e1057a16442cf845f151202ac1529445151e57dc8e88c0b110a192c04496850e550af622f8013075201e414f888511062a2415284f9104e0af4a22866d154716cc3b242bd94360af42d9876a904f004c1d48079053e22145448a1b054a13e43a18827057b117c51281e107de02ac88082bd00a2475c06480c10b1a16b408c809101125b842c58bfa857b02ac22f95f7085605643f080c901820af42c685ad2a9e533c0448118904f004c4138a8f88be511403c888505ca5caa413c743071501e60f082a509f206145518a8f15ae01e4544466da1f642a40f3907687df1564a228a7480f32a3c0dc882703c2289433680ab054a13e4547815915465cbc009845f168e16342d985b107f6440411e811900f20304a6782e108561f8c31b83ef21b6589c89991530b0e45725a3c1e123a2032408c94450ab2440411e8b058f7e221a413c66d2e5e1f2c443466d83c2117cb2593dd00262a8c4408185054a13e4547814f02b20ea45128b05104e0244172866d019216b4603482787520a9427c8aa3151e06140f0801311022c1422f964b10064f7442a8827253e02ac0a78159144a2d1c33680c90b1616342d68bfb281e0224603c119180b08f48804bfb8e564afc0498bf981ce04625a3c0131546220422f82a5288a1cac049857d0e4604644de870a960b078422f964b015605648e880c10b161634a2296e705c2039439594cf011601e2547c01315460a9427c972f030a48bc22f842d2bee071402592010fc628945478093011219348b881e12bee53c41fd8a1b0bf20324170802f0b2a167434a4a8fabee117c0e2804b03c22a3ca7883fb018617e2547d5f708be071402581e1240210b43f18a25151e030c060858d0b1e0b840ed8a1b152a022cac04a8f910e1efc5474aa38a4a0a92547c38f18de43da53fd51920e12886872902303d641822dad0e503ea408a247cf9903ea3f42200d0e5204607d47bc43fb8b16163c34a43ef97f60fbc602867917f10fbe33d867d18c90ea627b82a481f70edca0483b88027117c51080fb0b26163450d85b52dc20fbc07d8a21143616342c9845f0b6a5b8400983a92bee0564771830f18590ea600980fb1442286c2da858d0b260adc29c8a9480272a3c07d80130c86123c0c28aa31442286c53f8a170b6a16342c983a907862894b978b05168e0fec2008c0b057e301a605c45f2bee10aca6787e105792d1e247972f168e) (ReplayFast.packedGroup 6 0x483c117848f1e6110068308ad703ae076c20080150b1e030a1f7c45f002601e4220853b053a289462d83a708be004c03c84410a760a541458185144a0fbc6c98e6b09d6072c249881b08da41a44978ad713ca10b43f586a287df0e9c22f801300f2110429d828b030a28943f6879707dd216642c89e08f2f0a743cb47e78cfa13ccb1b47978fda0fdc4e5895b186e1a8e249921887df35dc6e384eb0396124c40d945924310e9e22f801300f2110429d8295053a28945ee845f002601e4220853b052a0a7c1d3883705160a741308185152a0fbc43d8be10d462fa440589d3131a1a945f38bcd0bb619ec5ed864317bd1a8e41b8a9504c22fa430bc80b256a1a821f7cbe9106e2a543cb43a7802601e40c283a6875329dc5408a9f152e1fc450743a788be110429d829d05160a5414f8a2517d621dc3f38c06857b4ad435142219516009401740bf94f629f4017408b81260a742f6811a80f302fc04583ef00f20a9427c84df07525cbc0098185144a117c110964b057e220c30b87d3044e41744408a3f057a1f9c5478ccf1ae2357c33e82e9074d2a3e5128a3f0fa60af411387f1198a351c69f88c305d227b466f9233127128fe69e87f11aa91f9e5ee87f117d1185e0098221110648bc40180bf01160fbc03c82a509f25cbc0c2861720ba22043cb8a3f0ce2331c0dc811b0222190c2e894a90fcd28fe0dc811b0bb2202c54796e313a51f9e31b87e710a927be1fd965e8fc31de4a754797968e2fb45eb461780f202fc04583ef1aaa01e415284f9017e022c1f78ccf2e5e35c433e81851a52207c1d48d1708be0884b2582bf09be004c30b905d110235a4b4485d915322fa418f83a68c2f34a46b88d17199e230c4f5892925a6185c67f836506c60f247b887bf1ad1185e6678d710cfa207c22f964b057e5b9c5fd829d11020e9a110c0bf01160fbc03c82a509f25cbc0c28a2508be1e5ca2289ef044234946658d631a7e357c6a7867d152a283a110ca2500f202fc04583ef0442089e3f787fb1a850886512818500265cbc15284df09f201e405f808b07de1e5c4f783a908be511451f8bd31816221c11082e50f7e0e4a110c2210c2e089c3f08cce844f1f846948d6f1036230c11389ea8fc3202c50789c91a5649dcb1b46179ae234b46b9880b1036272c113c95b107a1d0c1c742218fc2331c3218c4d0602185c33e8d711016115c4e4920f0442089c8224617944a33146678cc3101615144e889cb130a491430b861302661f6cafb82bf0dc53136677867d1971302e0c2972f054a13e403c80bf01160fbc4f7829d180f2f5c5a38bfb97d22fb65078bec97a734f46aa8d231aae35643fd880b139249dc52494db1aa61df46a8871519923554671846f1ab128fe6868cbd1a0e346c6898d110ff619f45078d1693df117c3cb9445017e022c1f78079054a13e426f83a92e5e004c0c28a25053e221451f89ef1a1a32f468d8d171a261fec5e98cd707ee272493b96370d0a19046874bd385ca5a140488bd293df117c51284df288a28fc4f78d631a7e35746af8a49152a4bca4f7c45f09be511451f87f513de35a46938ccd1ada11bc67482e52d0a02445f3446f90360c0422b83f71392497c93b920f2c6e089c23749ef88be137ca228a3f0fea137c4f78d7119a62fec677830108ae0fdc4e4920f02f219046a64bfb85ca5a140488bec93df1d2c3bc8a4913da27bc91989bb0f4a1e9c2ec83cd0ede2a665f48ceb0122046a51fcd2b1ae634646b08d6b1ade207c3bc8c0710b51e5e009879721d526a6aa98f7a8f2f061403c80bf01160fbc009972f0f2e26a451f83631ed928fe3cb8a25030a01e405f808b07de004cb9783a9135234843fd8a99054a13e426f8d011976340c51f8bfb19f2221467e8a49180f0b6c4f64bfb9a061a4e33e869293531b4451289a91a0233dc6818cf517cb206cb3b89db230126a64d48b058f7e1d9a4d4d0e525c643ea3cbc0bf01160fbc03c83a92e5e004c0c289a921ca289422f8b051a4a344c6b18cfb07920f143cb8d5d19ca1df438a8d5a960b5a3c1748ae525c61bc487d4ae59a0233dc6818cf519fe33543fb967713920fda4d4c0bf01160fbc03c81852426117cb4782e9057e28940c28079017e022c1f78d21054a13e426f83a92e5e2a544d44a3f9a5235bc2488cfe93532a6451f89a91ade33b41708d0093535cec5728cbb1a06335433e83cd135233e2572c491078a336254ccd071a3212446784a3f8d2628fc68384911a312a563f887f71add28fe3498a3f1a5212446b74a3f90160b844e48cd919de209e93b962a8d2734046818cff25e658da1f7c2952c8d0b861e29744817b115caac408b80f20a9427c84df07525cbc0098185144a117c045880323fe592c15f93dd10aa4174441888110260b841f782bd017a33146868d471a86350466f88c30602115c1e6961f13d90fbe6ac8d111a7a35546a98ce30fe21de43a383f685c3117cb25805123fe5b9c17080c0817b022c40191ff08be592c9ee885510261f9c4408883054a417415f807909f2137c1d4972f0026061405e82bd05c21a4c1f783a7999e35c468b8d6919d6230c3bc8301079a27b4b4483a711ee1764065833100f604621f7c7f107dd1a4e3388be487df202c4e489d124ee23e4b158d1b19de2b9418088ee85c3200c8ff845f2c964f7442a87e700a2)))) (q (q (ReplayFast.packedGroup 6 0x2ff41338be28577154400984c30982089c22f80c7038a1db4235808b080213e419f8f7905762f822a8c0c70026130c260822708be071423596ab0c16022c60e876d1f02147636e8a7b1eb90cfe00984c3095e0cfc06f8015142d0e065ef91f2818f004c296860b044e11ac0638f6d0702184a063c0130516089c235808b0982130c25780c70a3a3e042ab8551002a163c6098bd117e207740e58f468a3b3054a468c1c818f4d1c06080c7002a163c0ee851c8edb011c0604227844e182a309d0eb085f0d8485b422788be0a740e28089011a01ecb55958d0116100400984c1098612bc262847f0e4e1cacb91840510f6221421782270c261db44138e971ce22f9475348278fda209c6e4880b14fb52e490c48278fda115c40789cb12b6209c3518e3c8edb3a647528de51ca61fc441346138ea2184c74a8de71cae3a741e285452245184e3f786131b9e37ac40596771391184e3f782cd08ae0b844078e4d1c961514309422794fa089c3a88ced059a1db253ecce51abe358468987ed104f0c041e29228885f1934395887b0982130c25784c508fe147c0ea8553085e1f8c3f591710ce2209c67f8cf5141e340a413c82715ca38247188e3310361a8c2768a7c95cb1fbc40589cb12b61fbc5728e1f0d46380a572c9c924be1fbc5728e171c1638d42a294df205a078c84f4ae59396256c483c6a32302205470648279c5238647028e271b661a5e3fb881b08ae58ba235c08b0802004c26084c3095e131423f845f08d60a7441386972b1a0714b55872b080a241a562d02d03de427a483c5090e5621ec572879b0162241c84f8ff921262ad4a3887b501ea22d48558fa9121e506a483c0b103de241c816469788d60a74058808b0802004c22f8159029e108c2ab81850d2e1cac2028ac4968f49d48544ac581621cac88289078f962ad20c2c29d01220ffc0c283590236174403c89b48d2f022c009846b08be1a5c04581590aae004c0a7882708d60a7420084c1098612bc262847f08be241caed84250162130c257811b022e2ad405688cb15ae2b1427c8b46956b046c9248116920f33fc67d8d0119ea33543f7874b08ae33f4407887b139259dc6814827811611ac200801308be444c1b390eb0d2f146c2028a98867f146c19f950488d7004c26084af098a11fc2358c008b372f84861446b811611ac2cd85572201166e0098401011611ac889836d06ce117c0ac86970a5e166a34bc6972d5614b4861461393a2272c4c292450dc61f6c309446b8116004c26184af098a11fc62b8bdb0c161d446398c5918761fb440d86a313c2276c919925f08d65562305c4012225166e8a583672245147660a8c1d18262f4460b8bf10a8a072c83542bb823e28fa04bc45f037229ec217408f89da1dd4a99408b802614bc0098097053a117c04981c5084a023c321864b0982130c25784c50a3a022c43d82bb0afa046a15dc14f156a03242c680791dc61c8a045c29d029e2ad40498887011617b406481190b1a163c2c880770c160aeca67451d8a3e0a9204bc013012e166c28e82a48b37004c23f84c5095e130432586430986025cb97882721d6100422f808f0182166c5f048279832304c60d8907184a276c33c8826812f004c26284c321d6100426084af08fe2fd404780c1012e2f84600cc1d1846308448387f5146d025e04780130982117c2118553012e07122cdc4230b35023e22f8159011e07125fdc5ad01912fd6298801297db16fca3d4beb847a449a5f4c36d22252f86a358f8d17bf0d847ae4ac59e863adc9d749079846304c61087ed2431169600d89071589168e0098425029e056426084af098a5c8c15283150b46169441a92971dc62b1400d45a58b4a57d22d1c5a30b3a00ba54cca990e552f7663b8c5d0a8a31525edcc5b18ea15146294bd780de039a5e9cbd3182213a46094bd39822307c6118c21184a1de43f69532979b51ac8f94b478a820a9498c82bb005d2a668bf8720951f14c40e2433b8676154a53ed53110b9181e08b808901cd04c60c381310c0e193253dc34f147f4afc83148cb9196427a510c07708671104219448fa14e3e2c0f29074886702b4a7791c28803004c26284c116090fbe3038626830b0a7493e40798b26163418740138026117c03c84410a7606140da833d2bed061622f801300f2110429d8185036a48ba1d3ca2d14120f34501418588be004c03c84410a760a740c283ef0866310c22f801300f2110429d829d030a31041d3845f002601e4220853b053a0614604845f002601e4220853b053a0a7c0c28c39030a004c22f8079088214ec130829d05162fd43fb8295017a27244e589d31336256c4c686a50d4219f42478401038e06d4510448f88be004c03c84410a760a7417e8185188a21ec61f87a3079a1e8441e8c270fae5c8c3828c3c88670fbc22f801300f2110429d83a705160a7424787f70926206c35189e113b648cc92f87970866004c22f8079088214ec145829d18011e5e2759284886702f4aac843308da072c5f7448f88be004c03c84410a760a7414f8c6d08be004c03c84410a760a2c14e8c03074e117c0098079088214ec14e84eb0396303c009845f00f2110429d81b5030a004c22f8079088214ec14e828b052a098417e842d0fd6201c82b81d703b6005400e85970b1e03840618c7518f6249c30b84571392) (q (ReplayFast.packedGroup 6 0x4b4c677408f829e01e443e86470026130c262847f052233ac6738cdf19de33b43f8808e8523053c43e86470026130c262847f05222a546a186131a890a4614883f71392272c93b895b2432359c6b9877509da5ac2148cd651ade023c6b8414f830a004c29784c1098611fc187846f029e1fdc17e881b243227844ed89e32466497c93b89010f2e0a4443e8885002611fc1fb8da10c163ab2148c3d30e9e0a440ac8423226a2ba42ab4291830a004c297829f0d36009423f850908be064490182bf06e602c414842fd88de053c3fb830f00f2061443e88850026147c297829f0d36009426184af08fe142422f8191062e5c8c15282fd0636168c90181c5057e01ec19a832d052239dc9ee9262866b0f4c1e28e3e862f1fdc18b8e7f1cf60fdc3a785f2862f1fdc40a918113c2278c91989bb07ee39cc73b877507a61d3c3d3414f88de0c3c0c2887d110a004c25784c5029e39e473e8e8107a6115c05e89c913a2240c47c89bb062e3904b918e7506061dd419a87a90ada192c734431787a61de418084f10749053e237830f030a21f444280130a3e0a7c262847f0d8e497c93b89030b6e3ac475780bd07a6274447c814f1cb20c0427483a308d2032c0e381cb04aa36920a7c013098a21f475888851d5e06141e98bc10982147c29780790b4a009422f97231d520c0c47782bf240605640a783168b6f004c262847f09da207c3cb94df2c56216c0e386710b6e36146d197230eea367a363c46f061e06144428013098a272405e8eab07a6004c29790ea88df0c3c43e80130c8e12bc262847f0d8e39b47508e9d08de272449c446f903e497c93b879729be58ac2378d948d8f0c3c43e8647002612bc23f86c71cd639bc413c7ed2baa2054af546c7861e061443e88850c8e004c23f881b0c263a6c74f874f1086276c92f92770f2e537cb15846f1b25184e009847f08ae1fb442c9218861f01e443e88850c8e004c25784c508fe0c3c6ee8de11bb6371c6ef84ed0fda54cc3ba87791bb25c8c6de4079830a004c29780250982130c22f82e92c5205640a780790122184a03cc35900f203242ab430f830a004c25784c508fe0c3a309c76d0aad182ea6f962b08df071c33885b6861f21f444286a90c160c3c0e381cb0b6e35ec2378d7c8c17373c6e68dcb0e9e1fdc40585f3a972210a187c30f1bd237ac237c7f1103628dc8c0430fa9be207c495892f246627948c08de703c71fc4405418590fa2214009852f053e191c34d80250982130c25784c508fe14240c881852c52192c0f18291061e025c0e3846f1b5e36dc6d485f31b7111be04b81c708de38747108e03127258b4a6f446f812e071c2378e071c5a38bc2f9c60b2a4a537a237c097038e0f342f9860b13c211bc91989391c1117ce2f98dfc8c171fdc483446f93c2276c919925f1272537c719430f99fe33dc6808cf50d2e3352148d0231ef2238c84941e388be0a7c0c286a90c96004c26284c1110a21f429780252c52480c17782bf038a190432384c3095e11fc06492a90b1e0a440ed87292e460c3c811909320c2078c46e430f861e11bc70d8daf079a37ca237c46f1b6e36a46d38db91b6a1fdc276922688df11bc6fd8d7f2e7a37fa237c3cd1c56381c7168e2f1b021fc4276846e861f388c6fa83cd1b61061644280130a5e009440384c10986117c0ac814f0846061406080c90a3a022c363864b0e5106160098423029e056429784c108be192c305818503720d645028a07061d182e009887d110a14bc14f84c1095e131423f81b90d66046c5e985f3ae461ca22abcf6d0aa743ac2a8c35f216d14765c28a750df911ae4ff91568867232c7c0431789ee0c5ca77440182322fec088433f8ada3bfa19dcac51f01025e4c78f6c811b0d9c8754025804a0574009845f151e004c2608025011a20243248096844f012c19d40c7a31a2312046c01309820a74012815d2b1a534c22f81c5011a154c95f89c12772467c0498a2a8117024403c8358804b022c06381590aae004c0a7846b0982130c257845f044e00940608f81036a3d44200833f15ae3d0c50b92fb0b2e1674510433f8182155c7c08f47067e16dc50b941f0be6173403b858d08650cfe19f8c490d4e5af47c544019f0e06e475c856f1895009606381b9004a089c00980c70846053c0ac846b0802130422f851d2a9e06147ae8eb90a5e3de45f083271b6514762358f6d053a004c06381590982130c06485ad0a5e0462012c227004a022c06381590aae004c211814f08d6100426084c308be3e048a580c90b1a06e42a88f15219e00948918361064e36cc1878358844f022c06381590aae004c211846b0802130426184af044e02ac06080c90b1a163c2d68f430a3a452c867914303723c5401b85511906448a2a8c0c70116004c28d83ff080a0a9477187248a3b03242d680c1053a0644aa7851d21ba42a48aa90771fca011410d82bb03723c8215dc5bf0575147614e81910dba4204869904f1f6a16fc10d81b91dde00e415dc56f2921089e7c696fb1f01031e235808b00261304261845f044e182c06381c52d561db47c0851d0576154400984c30982089c22f80c7038a1db42358f3f2d563e047a8808b0c1612bc262833f1892190430988271ac21d3c4428d5c904f0cfc62481e318c23d1ca78887d1f161a145ee46139b3a1d3c4428d9a867f) (ReplayFast.packedGroup 6 0x4a5423f921c9813114c28b92352cf9301e1e2965c980715e492048cfaa8202da3eac45902e6598c46788d5077a275431787d5101d238607e8efe8d2f206c34b41cb83962382600d2f70b065452375c6eb01cd2ff622596588a3b28f45328a7315362a04225851d027e4844b2c4bfb828204f45224bf58396099c8204bf18612025a5f3c1712b992b2602286b8834f1fcc09d8ac880f3069c03c43198f1e0c643ca46f98b5e1be43b44be5807a0da405a49dd89c60c0422793fa89571edc43282430d5212ac3c885230a6a168438489dd088d2f8e39c87ad0f1d2f7e9a2839d0b9650c25eec8b92a392f361ce910687030e045e68f7087032f341c04bdb809a4ba2305c30d0c152f6601f95a485fb06d431082fc97a75b4c700480dab4a20349a94bd18e5e23a25e7c1e920ad2f06ad2918f235d2ea62988851145d2e661e49542960b1ec4a5f4ae990a22c12572c43f087609723b0c14108311d663ac87610b4d0a1e21d843f050e074c12c489b9136058a105c20b2bf9212e2cf858d070e212c3b54ad7889a2b6a37ac59f0a8214fc2ca86f50e1e56cc3f44853908e213494b484b9096214c94b4a95864e00dc4824a9184060dec53a4a8f86020f344774a7d86121df48b24a7b82e61164180892513aa50fa537c1552bed24b60c1863691c313ac236823311c224b2535c4f904b9299e18083cb065d28de27194c89457251c4b2894d1156250c8c6919894430d542ff4a1786fe2ba2502c001290527ee08194f293e319ac0ec49af8ad240424c7c5d3128659b44c749a786ce46744d389af231a22dc8d780012b4924061b08327120127ae2b693a08adf01742df80390ade2ea23cbc81b0f2d278e230830d06b1278614680db0221276e2e685e90b4d270606d922a931f15a44a189472a1e259434d840c92bf15c49db493980724ca4a8e492f8baa4aaa494d56311b65912488c5830e4d241e1738720830f1e840c3490580ba547445c91ae92031e7cb0248e38f46001a46ec581020216b48d548cbabce53042f08bed06420ca44b0918d019e23162778171120921662eb94e28fb3115448242558c6a09523e9c063258a020a386c42320691ba6a8380e08d972f3c5f383d717b11b1e09d81a1245a50fa34bc4590fda58ba349c4530d1b0994a6a461584de5322303c6070235009e139802729ad184e2298273298e5562305c5032c6117ee3e987d90c2917ce26685bd853216de05d82168b4b1a142798c5f2c6e26044f841b38026130422295f703664a522d1c1d301b6095a0d2c1d3034906360c6953c8a3b05c413594cc897f12fc8d8451382c6059c2118212835706ac03980712df106ae04d809d068606aa237c56b021d11a62b595a687df055c0e243a38e5e172c4af437380ba5192196c10d23210c3e2e692dc85fb15dc9aa42ef8c8a2242171c0ed2395019601980650169034e9339187233901969709292800f16f44d38957135e24448c6839d06a246bc06983dd2c1e139c003868300ca2074ade42a58806144a0c3c06902b317141ce944c826308249a3412f8ade00e402e85bf0e9a1784a608bed2bce25841808455231a47a406788f3012f13bc0b8920e811301742df80b5277e561c9d940258ade2fb200dc05d2a95004e22f8013098a130c2608025100e01e400d829d038a108c0448159080202b428f8185054a01dca6786cb0a3a046ca2085d10dfa16ac4da40898a5e004a03cc0130a5e004c26084c30036117c5fa81c502b20304211815d095e13142ab8c1717a2308c6098c210fe228dc351401b837e009400984c1098612bc262852f01120c3c21182e9012e01e4056801b2402299c53583d3078a27ec5488a6f28da47aa04bc2e90846201c23f802b0b3a0c5c0ee809715022a5c54d8a7714d22a5453e80bc80f3061c22f8013061e108c01282ef05c6022428f852f00f2130426184af098a00bc17182e9100e1bc437b86e912e6160c1b982fd110e1ca4b978709065a04c409785fb249244141d1912119f904be09787e90cde218c12e81da865b221c403832d07de03d412a825d025e2e621f7cab506750bf638682fc86e75c8c394887b0f96045c55a80db220a0e8c19d83728747439c1b38f6886e733e467f8d0119ea32ec68187ed09d61a4a0c3c45f0026147c98c41858a7a15042cf86fd0f7e053a044c025100e004c26084c308be02ac3b68047019202242c681872406061428e4187802613042618047019216343b6808914ea02ac01288070846503c1f7801308461304261804701921644257876d01120094055858d281e163c04980e90a3e01e440384c50c9a061c30481db04ba1a3441a961a866b00fc936854c865b025c09781db0cde201ca2b82fc862f14fc29e8626861f009422f81b924050bf6152931906390a4641a9296830b1b2ca67414f8a7a16343b586fc811f575422b923c80f3221400984c3095e131423f818500f2053c0478d271a5634a466c874f0be65752047c14f00f2061443e8885002614bc32384c3098a11fc1488929125e27ac4f2808f2e460c3c17e8cef19da292466b430f9ad235046b587f12431023e148892b2466053c03c88850c8e004c261808f1ad2350405e8ce88523053c03c88850c8e004c26184c508fe0a446b48d411ad61a5c6744291829e01e40c2887d002614bc261847f05220bf61e990ea8523))) (q (ReplayFast.packedGroup 6 0x28243b88cd907c60fa4503889104be1aa49c18a10999f150421b8301060634ec5048a29147245d43b894da990328d450183c30a821f345168a312baa27244e892771376320466788891472292450483e5140e1d3c3d3877122ea336269cc2bf05960b34506968f144d333e50187cd145a28c4aea89d5242e272c48a85410a7e21f450a840f184245dc50887290e4647e43258645100e27e450e94d91419320651a8a030f9a28b451895d50fda0f0c44888870a5e14d464089f91a72286469d9579057e333c3878a27059e283421588090bf62872667ca350f9a22444438a310fda0f0c5018d3b2af2333c50485950042470c15f8c8113f2148c29c8535145a57544e889bb1392115c29e859f005a28a43918793063a1ddc8e787a7012e1d0c50087e51ab209244384ccf857e1f34501859f0b1a150429e83e522ee281c3b587230596333c37e4d3b8a820c041818a0922ee28a269cca3114060f0c2b3807d1a720c045044c81946a1f3444388910a7214d4016802b00320084b0b8a03145a28c4aea89cb248a27241de87ed0b1a16546408d571a76357c50c8d390bb6282418095d513a226ec1e189d3131a1fb46ae92289abf19243218a1d143e2954ab98a0102665a626aec53d0f561d2c7ef90a322861a7c11294629ab7150429e87eb0fea1fb437e8ba69ab3221c2a0853f2d1a095c32892af10c61c2c3f488050e45355e00c802123d92e3e33d8b8e9aab12642438b1c9843113c27084871841354627084870a21346e35996ac84970afc68d40418082092a6a7c261227935362b594a49633029458c429189f60a42005c1e50015352e01c957e8ec31ff43b045a38506168a533c44f14cd27861f689e086fb0df4b1049c187e227026a3c44b24c12aa622c96629523176455446ab952250ca11fc6ab047d35162e692b69a8700fc2a44079853a01e23cbc4930f2d350624891ee8d9b0c543664d3f809e5b325edc3eb28c123ee1d988fa8aeb15d45ed40d18066034206bc0d720bd26ce3ce89b29a4f15a48de4c378b8a566a399c72f0e650bce02182f284970da41254b198b724c3a554c7431df1197601e90048b8f171c32e4aa79a4e2c62550c02d00320bc45508aa5154e30dc5544d3d847a046269dc0210b2a118cb824d398a824332566c47f141a281c5fe84c7027627f2128c25115b22b341698ac69a6b08ac8204d2d805616740ee8b2d16862a4c5be9237157908fe2ce8595047e1e32695cd2b14da124c5774d2b894a124453b4d298612282214dcd2905360a844fe4d29805a0064010802b150e0a5cb0b4d2796062cbc016801915be0bc461bc3c524e50a462cf859d09ea0a425f8c451186e2fc41808a290e2a280a692cb6d0e2a2b4a691c4bb157d2fee29e853f1012189a5bbcb2702822dda527cbfb164604ec5274d2187965d1268dc5410a7a0b2c1668b311756346640386fc9a272af452c8bb716fa2cb40b8953e99a700b400c87ff19a534461a496968cef167c2ca84f70ced343e2be830e9a1b1d2c57e4d078b1a006406183f901911e162c680190f09340e061838e9a033da4b9c90f297732e8c3a88bb88f0b032414b80c4866f15043c2917486630cdc21a833084a3094416582cd165533ee01680190de20bda67cc4592cf92f367df8bcd21cd33de412929699eb08649f642818b3a00ac1408ed099df14f48804ced836a059a61fc59d187d33ae2ce85952261339e3d096b899cb46344a796ea99c301a49e44a138066284a66fc3110e15336651487751471334e40182f699a3160c08d4ccf900e2832665cb1f091a2cd2663ccc70906121c5834cc795e212445b04cc5997a2bc42448b1e997b120c2408aea94df12445738ac715d62a941808a6f160632f45214cc3997e2bac5988491163932fe65f8aef09422d2265fc489091a2c1a65ec4572baa2f9c4ea4cbb94de283263dc58d0032031426380c298eb167c2c686f129c931ce5068481142131be50a8a35093228321ccc323065600e42b785470a9201a42df87a329864bc4a60896112ca2a141cc918d129e229cadf89a52666491a636c7a12d490cbe04b88f3065d31962b485c5007e151ca9086b912860f24a8b496d8ad21714052896d29e931860d6846698b306fc2c1950c80cf2d8459884811691002e006800b23164634033408b88ca022a0d1c17308b2068c4074c45928e25942064c3f8056076425d81de930b218441a484593d25204ab140678436019a1a5cc45187e07cc0f88f3e82b31e7c1b38159073a00041a54307ade22a72182c307060a225a305c4650c1517ee4e5895b248a27444c2879b0e962244422883d08b611fc3eb85fb0dc204cc62c4c5d979e3de262dc7ed102a210262cc2bf08510efe21d843d01b62b941df86710ee2565a62bc4f9050a14ea62ac8152301314e91a8c10989b13dc1f68c4898970f5c19784370a2d069e22c81a698930a7494a40078f3e001cb894c45ad823d42621c82b10a9310624284971cb530fe61f95891ef930feb608f4c987b02bc0389066987719ac2ea93a69873060c0bf8698986f05c4272920e984f1154b3e49e387d2278a611c133083530861eb851083a7074c23e4c1d8ec64c0227fc1d309fe12fa60dc4cf2dcd069625d81a498330b94aee4c1780924bf260ac2952529304e23083f30a7530462718510981f116c260853a9817) (q (ReplayFast.packedGroup 6 0x33ce0d98cbb940628341678a2692b3343451a47158cfa280214fca03145a0f5c50a41b38e2a28d40d9829f12b206cc51a87150869278e575921d160525661738d0c85cb00842ca8cba853f0a7c0d98743146a1c5412f82e5072610d2172c29f03661d0c12f858d00320e2c062429f85ca0a7c4f1825f09ee006401089590e3a356404d4959946a1c5468681b285cb33cc21f8d1b05ca135c14f87151112141444881b30e860c3412f80210b2a0edc070868b12b1346e38a8a3503661d0c12f8d5d086b10d45164cf3853e0c3412f8d7706b110d63a78a0685cb1c540d98cf3086a13343a182e504be163400c8d54844300b400c8021005608843a58a929a33150429e8d1899e7167c2a08bb905d2201c0a7443588ba0a7c186825f00420b9460c92f906b10b4e430925883670a7c38a81b30b3e163416987651112141412f92b310c210d2461c5410a7e33ca21ac53f24b10b4e0d98435053e0c3438a825f0b1a006401088c31af610fc21d845d1112224407d868b12b2031416984dc92b3097c6ae838d09b2080c104825885a7078438a8a35036635ec22e8d1b04be0b4c50a42878d160a1a169c53d145a281c4ac8a0d07aa0b4c8938f7b217644ba6bdc29f061a097c21a8359036635de38a829f061a097c00c88890a0a0edc9598583030135762c6801909763556061838c918710d412f838b1185332e6aa8cca9187163400c80c519f2281a0d9c29f04be10d44f184f7146a1c542cf858d003200846ae87650ed61c74518809b03662834461847f09621cf440d8a10918713dc00c80210136230c1c44d5d88c2278c27b80211aba31ec62c853a9abb0e346b04cf9a1f642fca9b9550886b28d415f843505ce0ba45188a071aba28324acca15146241ec5064435946a0a7c38a85411aee10d44ac91771111256615f89f9142a289c51484510fea45bc4ac89cb2cfa28c221ac59f0e2a16343b28d1b053e0c3412f853d086a59a411e912722a250748a24435853e13dc2308d77057e28d438a825f0a8227e451387f5086a45dc4438a311472205467c86b7139614ec4ad96e49aef0a7c12f8d7709ee356221ac7f50ee228a48b78a3111b6256421a89cb1021356618680211ab135de38a829f061a097c01088890a0a356268dc7151a35356630580fa9a1b289c3a58a2c84af095c0c7499f89da1d1e40f869f8e8e50fa14fc7150b2a167c34f879519be097c51a8a39141228b45148a4913da267c9198a0b144e22244438a310fda203ca1f8459141a27e41748807053e06141488c0e8d3f1c5434f84fb10d228d46868a148d3f1c5451a8d5910fa1a7a3d2d0e9073a3f0234fc021005a00640158a09145a585c51887ed0f4a337c6bb8a290ce2202c4e489d3133626345058a270d3e176c38e8a188f4b1fb4516859f0b2a1dc43c987170e22202c50c8a2713a2176c3a589bb0f4935de3f685410a7a21c49c187df1422337c5148777101627244e8899b24be26ec5058a271a82281c17386fd0e3a1d0c50c85db0f49337e2a08cde9ab328d438a8a151aee34365048a2d079e138c2cf859514621fb42298d0d0f260c4438b8711101e549c6ac4d0d88a61fb49c18d0d142135de35487151121147e28f838e9ae71134a704d718a7e062c31b4d6f8b3a00ac0ef8c5703b935b62ce859504761a525dfcbbf0cf22e5a6b5c459101d359e3fc87ed165d1ba637491c29187163400c80c318f630523bec77d29d51d460168019004200ac50a961704ea27e238ac7510e2a21ec51c47158ea228d43d988c309ea1c6c38a825f102a359ca1c8a29144e282453e877d251653aa6b3c25f1acd230e3a884610e361c54442887b147235ac5da8bbd17562d245cd876f1392266c93b8a7d2c56230c58d86791582486c5c64d6b8e361d44230888510f628e440a8715005a0064010802b145228c45138a112c2e13b43b789c9133649dc53e885d0fce282433c8a012436287a6b3c0210b2a470c98a87b3256535861c08a069977519c1dd47518f66097c01085950ea2470c98a92b28ea328543a887b30f7e1c6c38f871504be00b400c80210056358451a8a29143228c45138d5b08a6203c4e4899b0776282418484e314fa459451c839d0ab621e450f96171ac6280413694c91f4611fc24c82a919760aaa6b0c71f1432285438a8a2904be1d443d987bf0e36156c51a8a31144e287c6ad84531ac2358c4079685140227244ea94391336485c5048a7d22f228e443c8a229acb114c28b893d2466203c3f687ef1755358e29f818b0c6e1aa4b6e4d61803214fc010960b068624b4a13864110d2222a3a8c75105ca285451a8a0d057e41ec5184751857e1c6c38a8a35145228c45138a15140e1fb422987510d7a203cab686e09a1b121ca4d4bb997722c1c6868b0097732ee43a7874d17553576250921c990314e4517425f99020f0c2a0853d146a1f345168349068228c43f6880b13a227544dd921704be35646ae87430e9e1bf4503880707e60f8c5068a151412112424c8c109abb32041e18a350f9a0d0451887ed101627444dd825f1ab21c445148a19069228b42cf85410f561e9c2ed877119b21ddc5118a090d520f8c28288710fbe053a6acca2d0a82289c390874b0e161dc43d3425f990228d451887ed1016272c4ad89d1137627244cd87cd145a0f0c38e8717144e28a43a58a0b0f4e) (ReplayFast.packedGroup 6 0x588c22c96d10fe6283212fc07909960a1416583f307de150429f842b181e214c1c98cd30fd220ac12f43f389960fcc609842b90a6147a1f7c07910ee28e2165c07909961634165960905ca588c43b94dd07d328e412fca0d01f62844419825e85cb026450e42cb813201e450e828b90020c5a142c285052a098403c8099143a27e4500962310020c5c0b88a0d0266112c0d088d513aa097ea1f8a3083672ddc54341a5877a054a04cc09900f200b400c80210056220443b8883145a28e4b0b8a3108ae1fc407d96d1141e282450884f7096503ee16587148133183403c802d003200840158a0308c2026443b8cdf01f628b466c88832d5a585c51887f1101627244e8899b24ee26ec0d28a270ffe1c7403c802d0056006401088832c2e21dc66c85410a7a14fc50c85db0f52451c3268657247e214c3f483c3125a33ac0c1823d105613e41458c572e3d069666f8a2900f221dc51c80210b2a29f48b28a09086e0fa427b943910be0b2c07040fb910201e204cc0791102280c230860d00f2167c2ce853f0b2a19dc04c878f0e2e220c8bf864d0cae30e48b8409990ee01e203ecb93172e2c9c3f78d7280f306cc6ab807d00f206cc5018a350856282404c802d003200840158a3108ae1fb440789cb13a627544ad898d242e03ec50a81a513fa127c3498a010a06097cb0b8b53111609cc42086a1102619c4438425f893e1fb440789cb12b621e451c84e718aa185450e864713f106960d98a0300f2026403e8a350856282407d8a1507a2281c51887ed08ae203c4e4927704be00842ca82e5144621e451c881509ce216c3b883ef090e28440d280e107750fbe5118879104e28e2172c1b3140601e404c807d146a10ac50480fb142a0f445038a310fda115c40789cb12b6097c34d8b5311161284691869b142a28c4508881b09c24604a6482e5227228741308751087a0fba250c47f090e2afc50840fb946228d43f681b31406115c40789c924ee01f412f802d00320084015887b110a28e4b0b87e714020b2cb158a1101f6281c41384a508fe12844fe8c5708b6283207dc58d003203ea215c02d0032008401583cb142a21ec4428a392c2e28c427884570fda203c4e492770fce58dc1658a0081f712c40d28d0281331efc03e4079946a06cc501807d005a0064010802b0f7e28c422b88111392272c4ea927712b6485c6678acb0132585c07d887b14721f9c5008079142258ac165c6710cf235c450f4079946a01f443d8a3918b60afc0d9825f0a7a11fc03c8cbb19961f94967407989f20064015845b085610a429d8c57101201e40b140fb805a00ac00c80212c2e0afc0d98a031462115c51a825f142a222c8bc8a011aa228441658c6f093a03ec50342cb857e439428a827313fa357425b8a070596283207dc58d003220c425a92cf01860e4a04cc2bf146a01f412f888510f2285451c84e70a2211fc24e838b140d01f60d985410a7e01f404c80fb140628d45168a15089e22244488a310d5220444e889d51376485c6108a1123f24e0c403877112b21e9a23acb810e962df2176c2ed1a3110d61108a9a81f716342cf807d01f613043b584af0056167426181dd18f6026412f8531146a10d44fe90951ef6079483240fb81f611d2248c491168511d603e845b0366097c2a0853b08820a4433b8807236d03ee03e845b09ea03ec04c825f0b1a00640628a35086a26a450340fb836601f423a845b09ea026412f80fb0726280c51a8a09057e0c045658a3081f701f423a845b013216348ea8429085a03ec15f87eb14125d14518447580fa116c12f84f708ea14ea27ac59f0b1a1d94a22876a88eb026403e81b30a82280c51a86b7110e28c469d917715961c8c15f968e874f1d2c1108493168103ee0d98a02813306cc5018a3500fa06cc14f845b04be167c2c68019004228b41d383d309ee281c60784c1288a1d946868a2701f643ec3fa8a110926206c4fe90c5182a280404c89f908aa3c8441e832317ce279207dc58d003211d41c781fb018501f603e8a351ace06cc14f8a03145a28c450683f707a6272c503895b01f612c47bf8a1081f706cc5018a3108ae01f451a8d67141a0fdc4e5891501f6105c15f8a2d07a6281c14f825f09ea284440d873d0f3e1e8c4cf90f5147221f4b5644f5957e28e41c588150e861cf207dc07d0366280c51683d3140e0a7c1d384f7141a28d412f859f0042165423f8ccb091a284455f81a501c203ec18c83ba80fb06cc12f8cf31ab20afc5018a35145a28c45068d67059601f44fc851908fe332c637848d182a13d4508451999e6356415f8a2d146228d46b381b314062834165807d13f257544ea9217140e355c22b825f0a82439456b85190e5214ac4448a1522ee3044504452b8b3a00ac63d84c7096227f40ee8c5c8a3306cc5018a35146257544e5924513920ef40168019004200ac32588912c2e14ac2988d5e80fb06cc5018a352baa272493b8ccf011e275490b89cb122a27444dd8a0708ae283412f807d14321c3c6bb90e515ae2b340cc8519142935de5068a3504be150429f847f091a28441c587430dda1e9c8fc8cd89ab306cc5018a3514622834a1f89c924ee333c56548ef860623ba6aac7f31ae5332e51a8a0d094627f2033cccb00cd33ce0d9802d00320bdc2cf858d0eca097c6798959218d346e570874b15b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfdc24c873d20f627244d592770e5e216a04cc511093a12645798b210eba0bb203cc0c300f2150429f887f10ea0fbc14f86ff1462114c1a58803013228b451c8cd909ce10ac28888530fd2204c415885b142227b42419233140e59f4172442b927a48cc1f78b9f146102661a583ef00f2030c43f809908550d2e061807910ea28e4518829f0dfe0fbc061807910ea21fc273843708960d2c40f8a2d141a336434f4437946210dc50693a907de139c5188453053e1bfc061807910ea21fc5168cd91422216ca1f96490fae272424a899b140e1c1457d8d28886f0fbc2738a31141a0fce22984812c910a7e14f8a3087c7200c3f4429f853e01e4061887f14590a7e51483f3053e0fbc061807910ea150429f8a39141a280c273943f2cc2274424a8c7311f2281c4158afb0fd228243ff8cbb151d0a7e1f9829f07de030c03c887510fe167c2a0853f0b2a337c3888795247e0f8c5068a27140e125431643e387de01e457d83e318e6439214fc3ef018601e443a887f01320a7c2258cdf069628e4506877109c21d1a215c29f1836112a1f9c0c300f221d41f788030a8214fc3f4882b08ee204c1f989c924ee28e43f0885b2d2a28221f9cb9f07dd0fa640f84ed0a821f8442d842b16150a063d190f483bf125457740fb966619e459240c380f200642c680fb018a030c26980990b3a00b429f80210b2a00ac50a961703be1d7c5188873050228341f4943f105613fc57d89c923ba280434a8a09077a287452a8bf1143e27e43219170850303ec0ef80790b1a006406180c510e628e404c8a1509a628c43af802d00560084b0b880323fe057c42a89f9143a204c250891883bf00b401580190042585c04c80792d5a077c506880319ee223a0efc099142a28b40ef80790032163406280c309a60d2c24083f321e903ee14080fa85cb0bb45134281805a00ac00c80212c2e02641e1807903be28344018cf7264d077e04c8a151462114c03c943f13aa485c8bc89871402284427f89fd04e6125c28a40fb813228540ef96ad05ca01e414084d301f6439487a8a2d07e71e8c42990fa81f70b9414081df07e6098407d834b00f2134c508882b09fe30745008a2709ca3024518434b80f228445168afb079e282207dc07909020d2c42981df00f20b9414084d310aa2094516807905ca0a042698393057e12041f98261005a0064010802b2c2e28e407d8a0d2c5647fc60d89ed13e627e450188f7242e1144625428183be01e42a0853f089648fc42982811006310c21b428183be0fcc13082e5089614fc04c80790a8248fc8728cbd10a600b400c888f19ee1ffc17c828109862bf425984e51811130e24a8cf9165a1d3459544b395de13fc5524281965e125458141df87e60b9403c887307de077c14084b2896f0a14a1f880f0fe22c8a259c09900f2167429f859507d213fc1558695050a24b45188a391402287427e8a1e87d300b400c802100560fa4b0b4281813201e426891ff270e0aac17484ff050112965a58483161111de27384e116950a060168019004200acb0b8a311472284407d8a1b144d077e25283ef00f20fcc172802d0032077c40191ff02be0a0417a871926a90a0603c880310e6150429f84c310a61fa41c0881316062b1c5848af915fa128449341df894a01e42a0853d005a006417881df04a21ffc25b41df85ca0fcc25284b3098a00b400c82f100f221cc04c84f9042a0a046b687df109a11dc0ef451f96062c2457a8aa515ee13f6229897888ef11dc1c084fd16062b1c57a92cb0a33489457344f9805a0064178847f10a20e044f1428185ca0fcc25284b3098a01e443982151ada077c3df8c4283bf0b9410a83f30b3a00ac14081df1ae21942262c3f3003200ac67644b380f202644008317050a04cc10384670965130e2a0853d096f1d6c37e44b39462281c5068a031a723552252c07905ca134c910415f82be0c5a250c4e7139249dc07d885c89132e9c5d78e5f15762dec4bc8b8687e70fcc518444b940e0f545164437a1ca281c2418a1088571dc43ba917516b10fce845807905ca02643a8828523fe288c50a807908a609b450e8a0d2ab228043f889cb09fe245450884810832593c09982bf042e134c4288d60869701e44018a0c85cb026403c853d003200ac1728751055a0fcc3f58801109e1ffc40193d1109a0d2c51e8a8115162a5c539813f1fea3fec36e8d7287e7026417282ad00f227f4165c5410a7e48fc16543ef81322852172c2e500f20f962a0853f247d0b9603c859d00564f9c17289f713f90b9654489fc857b00640158a8102c617e212fc01900564bfa04cc09900f200b400c802100562874172826107de097c512922f10ee27e40998a39146222044418459145a585c07d87d5143e18ec50c85db057a204212fc0790132287412f880107ca0b921f7c2e500f2026450e880104be13141f2c53d003214fc015924f0c4d0b9603c8099143a200412f89fd0b1a006406182e5098a283423f853d0a7e28c4313844d02662b6a172c5410a7e0b2e3f4859d005620ac0ee8a8884bf097c03c88831445097e165825f00f20b94b118801062e0f94518813313f228345088a0708b2122456d43e580f2132cb4842cb80f20264165425f80f2026412f82cb943a0a160ab828a84bf01e444083ef0132097c1f28a1d13f228b407d8a311412) (ReplayFast.packedGroup 6 0x27c29b8118853f15043b8877522ea2db2143c4610a8214fc91f818589ee2dc403c8c4d0a762934146845910222ac44e4867d24ee572a04bc08f16ea02645b785950b1a17c40c1859f0a8214f429f8b0d0f2a1de4429923f047a3f3c04b831f19be1c8436887ff12721bf41a78f0e812f2dc45b780790a7a2b4c97697070602115c21e8441057e14ec6248a8f051a293447980971561060e0478079078610141f683ff16de2c34569830127562cdc274887716ea1de4061c81f29d6471c1d2408f80f22dcc0618b71011e0fb41ff833715a624ac91995d4811f0614061809910f6150429f808f161a45dc0c1886510c245c43f488050e41060e061887b011e2c342a0917709f60ee41868728811f06145b980c316e21fb443d84fb00f2023c6248a4d1ad6272492f82870a7611840c18728850f01e42ce802d00320084015828d052e2ac405f81d90f2e45f459b41838a8214fc21f843d0c6e2194385408f96e6030c5b887ed10f62dbc27d847f0a62023c5268d6b053e272c579895b0e9e210a047c18516e6030c5b8887b16de165404c858d0be213ec0c88183050e004c5698b21079a0c048958c0b059e023c031954a830b2dcc0618b7110f62dbc2ca80990b1a17c427d80790a8206145b69177161a195414e828715a657541e683011392023c92f807b066e046c08c9295109608f219bcb0d00f20fe42978af31a820b9655f8b36830b030c04c887b0b2a16342f884fb030a0a1c32a429f88fe00b400c80210056303c2638b21034e02fa143c07907fe167c2c68091053a4a5408c811b047a0e1c3b541858dfe030c43d872881872dcc04c8b6900f2167400c80210b2a2dd440a80c315a606143478b670cf20a1c5b68b71110e1fb4202880b139249dc3be82e52c6e58ac5868ab109be2cdc14694ed077e168c06d853b013e12c42004287830a2dd45b48b670cf22dcc40a8b71110e115c19b8811161a27242788974830b2dcc5ba881516d206145b68b71110e115c19b8811161a2724278927710ba1f9c3388d71156106165b98b75102a2da403c8b71110e1fb4202880b1392272c93b895b0efa1f9c5868ab121220a341df853b08fe316a061cb7316ea205404c8b69063e11840618b6f1a4a2dc43f68185050e272493b877d0fce2c3490d8ab0850f50fc6b58b21149a060c009418596e21fb45b3867925e6205403c877d05ca565c5868ab10ee22f6a061c0990f36221a04cc09901862dc40c28b75050e114c22c844d169a293459088830c8e004c5b98b65030605fc5b385a515610a1e5b88b6f16ea01e41438b4d07fe0a84441846116e61fb440a880f1392272c93b895b14922c3427b92830a750a1e5b88b6f16ea150429f8509111220444e489d51336497c90b8287053e2cdc415834b07c62c821a5c29f166e20ac23f8b750b3e165424a8af315f630743ca8b0d16d6337c53e8b6c853f12042418b2118362bca143c4e70a220f3c1ea8b0d15e62bec84d8b36830b030c5b8802d00320084015887510fa2dcc5a687ed08a6203c4e489cb13aa497c48a9217053e0d2c0c2843f087611742328b21149a12645fe934302762ac405f868b050e096459b81c710361384236434b80f200b400c802100560a6414780bf1562127c346429f80f20f0c1fa83eb15e62c3424e8c10830b030c03c818501222dc404c8b6f10fa2d34229887516e61fb42a0853f101e275490b829f06961bc4376835923f20c3459b8b0d079e35421a5c09916de030c5b8887516e621f45a687ed08a6203c4e58915053e0fbc4ad834b15e61274421434b869601e21f7c0790e861d3c579834b85ce0bb4b8b8b210266126420c429f96e21fb4229880f13a226ec14f8b6e830b2dc404c8b6f018621f45a6845310ea2dcc3f6818516ca203c4e889bb053e2dc443a8b730fda21f45a68453101e272c4ad85410a7e20148fc8b37090e48620c2ca4d169a2dcc5b88b6f0c1a24644e889cb13762454a6c8b21030a0a7e5b5874b16de1504390917719be2c343b883cf0f4d061600c802b100e0ba4b14968f11360612061cb7101321cac04c8b6f15a6030c5a6888310fa2dcc5ba87ed2baa20544e489cb24ee256c5248b0d0d660a7a172c4f30d0a58da14fc4f700f20fb45b98099053e20fc3a1823d0e520edc38483ba853f2dcc03c82a10132167c2c6802d00320084015847f18922bfc04f845b0232046c590823d09461dac05d80be81872b4c22b809916de0f5c0618b7310ea2dd4273881113aa485c288885308fe1ffc14f8b2105da310c5798483166d0a7e23f87ff0902125459b8af30ec6310a061c50908ae2dbc2a0802d003214fc010802b106e575444489cb13aa245490b8c21166e20c48fc88c3100a2c845b284992cc2487c3b084e515e602fc55884bb259d026614f8ad316e2115c442887f10f22d345b98b7509ce1fb440789d113aa23e490b82e516d6030c04c42e596e22b4c22b86d105ca1c9c19b8b0d0f7e299c1e586dd22690b9603c83f107fa2c348f48af2853f2dc418f8d2500f214fc442887f10f21aa45a68b7316ea114c3f6881509ce203c4e489cb13aa49dc48a92172c9a216c3be8771161a2f6c558868516ce190431c8637149a2d940b6934304d2536423f849d113a2c8457981331831030e3cd887f16e61fb44428879169a2dd41e8881509ce2bcc3ae82ed1642)) (q (ReplayFast.packedGroup 6 0x1b7477790d320fe55a212cd1551e42095e83f85de83cf14f42a083e52d2e1004b4b80790b3e163412887691a7a42c420493a503bd0506047864b110605040f3882b0c8a2a045398a79147a1ff42288d47122a272ca1f8a9683cf0504415849b11061a6c140808f0ace01e42cf858d0032165401581610c8a293c12c887f1092211c81982570bf20324aa790230d6e03fc1f3866d07fa43dc3ca879d03ce3fc212cc08f005600640b08645149e40cc047802b003205843228a4f028220ac441828110fe095c3d188472071095e5278bbb165a2d6c2258a5916fa1ff4137893a8283126c4418281011e167c2ca887f02821e543c788530e2e160c03c802100561adc325863f0d5234f423397290762095a0a0c47b0936220c140808f00f2150429f8141088a110494b8853247e200421b86b70c7e1aa469e825906820fc423690f682831adc2a0870b10fe11ec441808f0b3e1634016801909421914258871d096603240ef876905f2050426a8898896701e41fa834a896312c439144a18a821c2c0478079012a1284258c7ff252d128643f872288f7126c2a0853f247e11ea245c08f091601e224dc59d0056150429f923f27cd126607384818b06044a1fecfa318ce41fc76f428190e612044298825050e023c03c858d005a00641fe80950e3a0be41f28499078608f4a0c81192d0a032413081fb05260a0c3c284bf23ba344c0ef828121f512661f2801909022094143802d011e0ff438e82f900f20254429858d093208f4872941902325a1406481fb0f0a12fc0ef449980f20ffc55f90f703bf331459a81df1639125603c858d003208f4a0c8119041203221fec3e507f9122e2c1941887fb1204412828710a65a5c242825110e615043919177157e122c87d88770812331455390c707fa2cd2245c4810a8221cc4298825050e5a5c242872322ee094443b8409030a42ba242c5410a7a2482240c853104a01e41f28481017610dca0c83f5252e334c1c8448187ca21dc4128287157e43dc2368b1f166a122c53c446d88a229cc2428b1c88a3125c2408a76889b14fc32882a703165adc31b444b98822d6a21bc583011d0a6e03c8a65053619f454f442b8a8214fc429923f0721106654d8a6d0e9e2a4a201ca6914f20f5c54944018ffe214c37e43fd87fa487424081de87fb2cb41ea8aea87e32d745a78b5116c62abc6e1897887df10f42208afe83a7074c5de43e394ee486454d414195ea2c0c5758a6d02822b5a1dfc39d077b00fc9ea408f811e1f2c2ca808f0b1a5a821a5c11910a608f2172c7cd05c90cde19b8b9d171e2b0a19bc337156e19e455943378cfa1a145c1408f811e15a488442e580f20a9608d81190f7e553a14fd2f70e550a1e2a0853f07c50a1604895fa83a72edc3a78b02830b553496541838fda114c372880e817f1fb42298c53101d02664028316812f05fc32a408f81322da40478b4d012e0a145b88453030621cc5b98185080600b400c80210056354428a9179166e11fc24f8ab110624b3c05f418596e62d345b88453005a0064010802b04e609b405f8ab10a0e20444ea92171aa22cdc41881d283072d345b48b7108a600b400c80210056222c0c1827304da09d405f8ab1149a47fc27f8b21096e2cdc91a898683072dd42738b7108a6150429f8517127a48ccaac8b65030648fc3e690e4830706140c142858132023c04b8285169a2da45b8845310e62dcc14f82a51022275490b82e5050e2ac4a6a847f09322894590428781322da40478b4d012e0a145b8887316e60a7c152845310220b944e9898d1396256c3f6879b13ea00b400c802100560a1c05f849f10821a943508817103216eca3f96a2850f05fc03c828902ae0a1a172c079005a0064010802b04c209cc13680bf1562055c0bf8287ab1a2b4c1e58286854b2dc45a6845316d22d94aac89d3131a0a941368ab11ac61932152cb690a7e1a843389580853f195c5a6887316e6150429f829f0932121c5908b37101247e214fcb6916e22d344398b73149a09d403c94cb146e2ac4143c9c116190a165a68b6916ea139c5b8888b08a60a141438a4d04ea0a92143cb6916ea16742a0853f0b2a0a1c5b2863d0d1e2d9c33c923f21f10a1e22984e7005a0064010802b2ab2184c4e489d5017e485ca6b826d156213fcb3b8b36850b2dd45b884530b3a14fc2ca8183030a2d94aac89c9077a0a148ff8b2109022cdc27f8695156245c462f8b66850b11fc0168019004200ac05f8497093612145908af3166e200c3af8c42830b11fc0168019004200ac1428a25017e125c59041838a8200b400c853f004200ac32b88010fd220ac59b8481090a2c840af80be812f023c04c888f012e023c04c8890812f023c5a6809916e216542c685f10a8214fc67b8853247e200c59082e5287e275490b8481130e43ec87a85872439023e0478877011e22040478b7516de2dc42cf8595012e060c58687950ef20f341e48ad315e6337c60d8b6d16420c24a1f89c9133649dc38287d70fc1060e04781830b2a02642c685f116d22dbc19b829f050e11840c2433780f2163400c84cb0992214429880c915690a1e5b7829f011e02645b485950b1a17c40c180790a82006429f8021066d025e0478b7501322da45b785950b1a17c40c180790a82006429f8021012e0a7c143833790a648fc11e8c4d030a) (q (ReplayFast.packedGroup 6 0x221c3cd83c10d7204f40618a5282db14fc2ce859500f2057c1468695000203ec0158019052e058c328863702da221c38c87bf04c2101438f8567005a0bdc0ef8a4f204640e481985872011077e54b8a3d150254fc539415f80f2000407d8887080a160c1524141887e4ae207dc00100f217b444340cf803200ac92b407d852e058a003c79f16010006000857d011d00060a0828100fa223c2a0853f247e023c38c871f00fa00040a0828100f2167401680190a7e16543df8437050e001c05d820505260a0c0fd82f50516531434a863723be10fc92181df04a2432a061ca610cfa290203ec0c3110201f2061c00100f20a5c047809507fe0d2a03ec00100f20a5c04782f910a614d4291859f00f20fe41f6859505021e5400082970282023c2b385410a7a030c03e954f01fe03ec4a080cf0da21ffc37e969723fe588c32886292212057c76f8ec52cf23c7a0afc03926d61522067c59f0b2a01e41f6879507f2150401680190a7e0bd4616870b088a18dc535833721aa438477880cf21c503ee2cf802d0b2a1e542b3859d0032008434a868f2d1a0c7438782f521a63bbc86e90df019f41fc92d407d8a6a148c2ca828100f20fb41fc800109960a5c0a0808f0b3a00b400c8021005601f434a868f2d1a062c321831d0c761c3c17a8c012b26044c0b38c3b041901f603c83f901860fb40008297011e00842ca807d1ae21262061c2bf090a564c128407d80fa01e41fc8001052e023c24080010282037c067865123fe34447af90d521c22a44778407d8b2a0a0403c83ed0a6a0fe400082970282008406180df01ce35c4067865102be05fc8ff81c51a2204cc242825100fa355407d415f977e2e2a067c08f000207842b3860d1002057c4eb8d11090a09447ae40c380f2000414b8481011d00060a0828100f216740158001019e223c1f283c31a0e0ffc1f6852f27ce4eac5448a9f152629c42fa8a770ef213c406143e58002023c03c82f990a6079e2c18d3c819f214c0008437000f01e43e68d3c8003214c015808f00f2079c0008643003218ec0b181030b1a03240a082810b3a165406782f9000e1a540ec82a7099248bca6e88811a5a0ea489987a3149e40f2003c2f9050205042c6801903ce032403c81030002023c321863b019e00ac0b1835b01d609842b388370a8214fc1468d71111e35b43cd871f0e321c4c8ac923f279e0ea42dc83c12072408c7cc800720750f062f08963128a010ca95967b0ff604f452d861714a50be614081410b1a00640f380c900f2040c000808f0c8618ec067802b02c616742a0853f0b2a0be46b68695247e4f3c87a83a9206607ac83842f9850205042c6801903ce032403c81030002023c321863b2216033e015801902c616743388d7103b20a9c284829b099248bc527902329ba220469690390f4640ca000c08f00f2079c07e858d003203241ad80eb02820a042b3883705f2214c1f283370b76086414483c10f361784328896312c2183452e8945231a1ecc35c95af0002033c76497131d8d0f9642982f90282167414085950d1e023c03c81e701fa040c075858d003203242b3883707ca1e6c899858d003203241ad807901d603f4780803922ba3f8c5468399873257921f2c1410b3a0a042ca868f22663c7c0a0859d05021654347835b011e159c41b859f22ba3f8c3d1816b151a457a17cc1410b3a0a042ca868f03ce163400c80c905f21d7c1e0833722150f0696b807885f3455403c81e701fa3bf401c8079050205042ce85950d1e442c19b8289051a023c0f3858d003203241ad8567106e5314447860d0f361ecc2a3875512950b2e9608f0b28ea3f2a143c28700f1079e0f3808f0f7e0af603c8583050f1f34a0c41e782820a040f388530915079e29c888e82831adc01582f90282023c0f384cf10061914325801902c610c442980790b1a0084143954f2616412408c42878b3a00ac17c8141011e079c26788030c8a192c00c8163050e20ac0ee8c1b10fe10c442982bf110601e41658ab5057a2a5c534840307ce1fc42fa957885f305040f380790be602ec17c842108550be603c808f0282079c05d84cf053221fc60d835b10061a6c14085670b3e16742a08595288a214c6218ab52d860f9c3ca87230e16111422086a91282097417c891b1ea602147c742f980f211ac55a41e7811e0a040a081e705f221fc015864b003219140b1922f0b1a0324401859d07ca10b422e82871056077415e85f9153e29b42018a9714ee120c2a742f98282079c04780190b1a0324015864b003219140b1922f10062d7417c863f16a10be6525817314f22d3c09e889d04c20b2a0f3c1411006023c325828102be21fc44181e716c62d3c5ae8a4b16b624644e4927707d22cd4415828683cf0504268880300f20a6443f885310aa204c621888302be023c32582810c7e1aa421b8d3d21ee0be420481e71a321bd41f8850301b6511c1e043f1894a147c2418b4516722aac59d973d159d0be61a4938683cf129423b8541005a0064616840905ea45d41d8964b0ee22b9442d851f13da120c9198b45167224645234141811e192c03c801900560504322816703ce134c2de41e7811e10dc354888310fe0064322863f028201e414c869b0502159c2cf858d0a8200b429f859503ce1c5c38e878f05f21da44a0923f21ee077c27f848904b2) (ReplayFast.packedGroup 6 0x1f44438541003214fc01580cf100a02648fc816104be03eca228d2b21ed03ee2cf85410982108c0a740cf802600042c68007011e192431d807d110e167c3b280cf01f614c429780bc81f713ec03c90fb01f62a0c54b8a3d0fda35ac4e991fb02da45f46958a7707f212345398bfb181e04cc1308aa882db16740158abf03b903ee87d80790b3a150429f802b094603ec0ee81d923f20a344048b27148a09c485440fba1f6124c03c859d0b2a45f43368b3b167a0a343488aab0cf64572067c0070026023c324863b000201f444380790b3a00ac1068221019e0984146853103b245f407d874b172a2e245a18abd02e6206c249867b039503ee5d18ba716820e9c34b40cf80f200045dc83f9011e16342cf87650179030e1ff83ed1dba43ec55f8cc2812701e41fc84c72aed01f60008bbd0002004c5cd80070c1a01e4047807d0f3617b438f864915c2297c38c8bab184e27244e589d3133624548fd8713176a2a142e180932c462fec54d863b026609c45548b8c812700045708bab0fde115c0478567005a006459882f7059e106c02186b921a501f604780070002192452f845910220004003808f0c92297c31d8b8d00262e6c4e889d323f601f4598962317f62a6c0998271155101f647c8001011e001c31d8b8d0c92297c0b984590026159c5cd860d00f21fcc03e8a9b13ae0a5c0498ae101860fe40f380bb026635540d183271ef1030e0008ae100f2167c2c6876b160e092c60380bd07da2c6a049c0790002004c5cd8007011e192452f863b171a05cc03e8a9b052e221c27d859f0b1a0ffc230853b098e05b203ec45904e21b1a009c0070c8a023a003c0c310fa030c00080cf000e004c5c08b7f15021fb440589cb12b61a8c59c84af157d004e06182810026000404984fb00fa033c00380fb0a8214fc30881b315362a5c54981e3139617ec4ad8a8b100e47e4911847f07c506ce09e8a5b14b2078c52f89cb12b6150429f87f70bf6295c351880723f2291a07dc08f0ace00042cf858d0a7e165481189b50b0640cc769907f2986558c1484007819e030c27d801301261504003917700020a040d9847f01f614ec21f84610e46023c29f8651017a18dc431925881f711fc27d807d0b3a163403c859f0a7e16540158261051a344c0ec917d01f6077c81189b520661e8c3d08291a07240ec169876483bf293c51e813f14e506ce06780c309f6004c049807d0002142403c81df0a6240a4527851d0365077e067800105021634009808f0ace01e42cf80190b2a077c1ad89b50b0602f408d876518ea3d8436890cb21ca43d416c8f1083bf023c000859f0b1a05b2067c0c309f6004c049807d00020a042c6808f00f2167c14b81e702d901f603c8019005601f406740078126001a0b6c76b0179024e04780790126004c06184fb18920a74140858d0a7e16544da80bd02360e1c16e400780020a042c68013011e142403c859f00321654015800703be1d9438786f10f260a441308297051a14dc298816309ea0e24689810502da293c81d90230f4240ca148c0c30b1a023c0098079004216544da858305162fe20efc00700020a04009808f2226077c05e41e7898e16da0efc50900f200640158261052e0a3429b853102c6079c1488a65147a08840b882ed03bd0a4680b8a4f288a083409e847516f5083652c874b14ad079e5c08bbd1582297c54d8171027a227207dcb811502124c59c40bd80f216342ca89b503cd001e00082810b1a004c047859f0ed6001c2c68595136a160c24a400780020a042c680c30026167c05e80fb0ed6023c27d859521ca43ec29d8bb908b6118438796970f265534003914081f7167c2c6876b00f2167400c802b052e0a343c2853102c6076487d85f9083102f627d8079003200ac23f8abf1986116c29d8d6f052e1e140b18d2b0bf22a6a009c2810186000403c83ff07da0fe407d801310fa14bc87b8abf000208341e18cc3017a346415f911303a620ec148829b0e9e124214dc519158d0a465bf8af515aa0b8458740bd800208340168abf1a56006417a8d5b017a0a2e32896b71ae108361068bbc817b006401682f5198632fc5378b4316722d045a28acf0bf602f2009c07907f200b41ff80c300020064231852f157e43dc6618013035210a451d82f4850321ec061416d94ca28f40b881de81f701e42cf858d080a0fe43b540c3818601e404785eb054203ec0b681e6819f00640158167019e4a920b6c0fb018601e4000808f0c96221415083ff07da0fe40b68bb903a61c3c1068281162e1d3c573428185161d3c5848af51486205414087e085172eec5be8a59176220543be828193ce2462106cae117022c6c583824b0fe20b820b6c08f0b3e16543ca916102da160c03c85eb13fe044a0b6c079011e17ac2cf85950f2a159c34d80ff0d52057e4a0825881f7023c2c1802b018601e4000808f0bd6192c00c859f0b1a22143b583f905421d943768291181e059c2ca870f0f1e1c7434d811b0c7e02ec1c383ef077203ec52790331da641fc20640fb952e29a451e8a9f14e629c454184f114f5030e047800100f203ec0618093053a0b9444340c381f6159c000859d00f200642ca802b02be098429882970a6e0a3429281630d2a0764956894102da10b43ef8479041a030c80b420d80f20a5c284829b0751030e53f80430002)))) (q (q (ReplayFast.packedGroup 6 0x25943fd86bd0606253c45386e111b65ad46a5899302e606920b6c00100a60ed42d880ab0762175c0b685a682e301742df8037119505b62d880530aee50448bd882f27f1057e333886502be1c1c5f1415fa55e211c9cc414f8f162c520a5c4ef02e2476a0a3c26304da09a41328c8481f700e42a640cf800204a402793bd03b250ec12e8ae502fe06249e88a6302c1030e397879f17bd02fe0a58003028d02f608b8bd7023500be0008315063600ba04cc56d234d02562d485712b81024e0f2808fa72a4dca03cd09303ca4182033c4b5144900b643387948057591482a9266804b05a43248160804300cc3e940198ada3bea009c1f306de02da003c72f11c61d4a000ccef00f200940008095011d000604780190002001c44880250e2e159c2c6859f0026000400c876500f2165434d85eb0d5200841fa83eb17721e4c0af40258032004c00080070a82023c44888890e46192c8bb802d16ae2eac5d38a5715b22c4c27183cb0fda02fc1808d65245211fc24f848704d2019c0158b41004a2aea016c54100320004003888900261c8c8bb802d0fea024c68d86dd0e962d6c58b8d21176d024e00c8013011e00042c6859f0eca019c2c18f2080fb16e420694770ac1019e00c8001000e2244047807d0d36159c2c6859f00261d948aa80318b72095a016c54100320004003888900261c8c8bb808f112218fc3258b6115c22ef452f8b8d1636113cb3e817309c60c04a29402b8032004c0008434804f127c013402590624b3a00cc08f0f9a1efc00c80218d6e02f200cc001000e1ecc03c808f0bda019c4a080210f9a1efc11e871f0ace1e6c009802d0032222c42b9383017a160c143802b0bc225a44b289b7114e009422680bb04120eec17a8031012500960c880251a963b12012c0990072009204ccf231e420d44784402b800e0004445808f0ace0264226802b1fbd026603c80bb041200c487a402b8b3a01e40158191052607748a98f1b20e200e4115949080cf0004003808f00ce1aa444580070f9a01e42f687bf047a1ecc38f8013005a006405e8583050e02ec0fd820905ea45f401883bb012743940c290fa80cf00843e6808f0f7e02f4000808f000e01e4358888b00ce0a2414540678b3a16543488643054d00860038001011e191444580790bda1efc2c182870e2618ec3e680bd0c92183411e87b30e3e159c3cd859d0b1a1504016853f004200ac1dd831d00ce0a9c10c80990c4647e494b81dd10c6250406795fd01261ae406180391d81024e11e83bb21ea443c3d2809314e1033e4a0823d019e2b2488440cf9282436c0678fb31d7e00e435c40cf8186435c8268eed21b21cbc1b940c38bc2281435c4099800e0004047864511160a9c283831717f61f7c2338871047e111a033c01300f2167401680190b2a0a0c05d81fb0412081434882f522fa2fec0338aa104a23ec4825822b21f1024e00380011636127c585401380261c6404740138026000400382ef011d004e2c68595136a004a03ec001000e01e404785eb1121004e00080070a8214fc047871d0e1e2244444864b0c7e004c40388c323f2204c03e809301322d7456f8bb714b62e2c5a28bb3089e05cc61084e10606476204cc2ed0e86023c38e800701322b445678487030502663f682ed0e860fdc4e5895b1079024e000800716c22e0452f8ae1177a2e345da8b4908a61fc46b581730606557203ec001000e023c44480131186218c43089410a8214fc40391f911221a6c387871d0ace01e42cf858d0ed6053c15f807d09b60a642c180bd04b20f0c0e9809303c627444ea88f9242e02640618ae111de2ed2061c74f15e22bbc6108ac681332b744778bb081272e045be874f15e901f62a08001000e222429f8013100e47e487b8031800e00046638b351692127457740138002023c00388911112192c387871d0a8214fc233801323f21bb403e8031157d01f600080071d9500c628088310002023c31f800700f2167c2ca88710f2600c414785a301b6097426e844507ce0eda018c001011e192c0038079004200ac0c780312e52137423e829904062ad2018cc3f2c69004e0158001011e001c448864b0032059c2b386d100f2019c009803121ea135c26c81e101764f8c7b5403180ce0004003808f11221a6c38785670da201e42cf859500fa135c26c835b03c202ec14c93e3156a0dd41f387931ee200c47b18c45236901f6000800711221a6c38e85670da243ec2068963128a152403e80432d2e0d6c37a8031205501f62a491b50086400a009c0670056000404780071122192c00c81670d36222438e85670da214fc67d801321ea496443188611282177c4b189450a92010c022900280cf001c0008066802700042cf858d0ed6023c003889100f20e1c1be84d90532033a003c00700fa023c03c85ed0c921c7c2b3887b080a1e6c00985090b3a163401680190042165401587130f7e08f4049809901920d6c31d8583017a1a3c14685250a6e0cdc0c78447063a0e541659152813301f43df8079011e17b415e409380f201f4202808f0f7e0a5c05e407d8026001c00080790b3e1634047888700fa0a5cb1180990eca024c5dc80c301790266003808f00f201f4b118297000202641fc80bb019f01e42c68595136a334204cc8050b3e15040168019029e1c74178407d800e004c04786490002) (q (ReplayFast.packedGroup 6 0x258417984031dfd0bce2b490df1dde339401c823e83e315a47628fb500c60b743f1812b0c623e6420081f103321054452954b05e6021c368860d01e604747d244038072018c2b485b912c625844b28945129e229cad7854929f259449f086df20490fde3e185690b660dfc1fb96a3081a1a6c20284028823339445144058f8657b2201cf1122823f440318ce505ba228c09593e120510fde2b48965114e0fdc87b8b85080201a41fc93e11dfd1006762932f1f310fde8588b8507510fa62ec83e793fe44521dcc415017d068e383931a8237068c1dc811a87c70f346f743b9a1160ee41f143b78b6602ac39c869d076e45221f1c7ad07c60f967c08eb91eba3de42bb86ef0132228c4a793312c890f8e3d693930e723c5489190cf0ada026445488a3121e253cb2286ff07c61ebc89d43e3806e0c9c286835d07b20e543c9929b0bae4524ae48fd68237068c08d83b9a72e440208dc1a30bb2083408d8f811d720ee42bb856d07cd08369c991008347422c10681a307c63db20c9c583137a5b7c390942703250f8e1fb858304f615a41f18fc900d2584414b913287c7160c13d856907ca0f8c1f4840c87ff1ce41db8fe287c701142d987ad0e7215a44b18961126625142a486d115464dc441b835b070e0f8c03496112782174c88843e39f320f8c7e843e58b0609ec0228569026606e47e183f9081a1a6c1ff8943129e0f921ffc1b90b060ff696d854687f315a40349611008a16e44b18961128a46344a785490a8e57c4aad86df12f50fde2c1856904f63ed40349611052e436a13dc04701d206020d1c20d211609ec2b485b91d720e9c45188a7129e2594a7c8ba5081a18a47c5869b03450fc6314818887df16cc05587391e3e0ede2e9815f062909ee84590eb216e15a413d840d076e0fa67e182972d510ede2d985d7063a057cb54427b92ca229c8d48efe841b083413d804500863d542c18569076e400480682930f420fa47ca43b7a6960c9685790bd05263eba13dd08b041a0edc88a8f6d21160c9413d90ea87d303a41f3c7bf189d09ee2b485b905261e8463686b92cf6258c4b4896b0ff61b5c499890f11ce405c30790170b0609ec7e1892f2d5109ee7e1804701d258f413d90f6864b15a4192956321d50c960dc856912c625844a2918d0a8e183469f832520c24d2c9b98fc8864b0a4c9a58fc284f70d7428681f1082a581cb06827b094e09fc2568325060213bc40d891c87cb510caad43c18432086ca4b9078876f160c2dc8f5d21be430c1db85b3052631b47da89692dde4aa4487835b070e0c7cadb90ca841b083401c80451dd1083684583c104190f8e28681f12db50f6e79187a11e110f0687587a1222905de0bb889287733de43d08f8e876f437c3d090c2841b5a8c4b288a70ad208341d48eff0757018c8d493e120450836b518965114e0e9c85b8eff02665a8c4b288a70b7215a435c860d1a9608340c88d3e841b15a42dc967b0dae5a8c4b288a712c2253c35c87fb00c646a4af294f91a9644dc83082c502e602a4106897a87533bbc80481991a950e9e7bc8f5d23523ae219bc6d1134d0a7e3d685832dbe509c957815f0e6e0cdc14f40bd8baa01bc2ec831f06ae0d0c1ed941f072a02f40704391875e102c207851b07210e6e3db872a872708641ca933687131bdc4ef437d8f2a036c1fd43738af201bc02685d7015a4d940dc862111fe26648fb859106861c6c388924d0ca6111cb5d818c8697307c957824309920e4a000c00118790cde0008758865f00044ed41f7800207da0c6c00103190c7600091b2863700048d64317800220a216fc00105bd0c5600085a6829b00040a640678af61bdc39f834f05f259944df95cf147e559c2c78591144a019c22f84cf263206f4436883485f315ec83142f793660e549be42ef8af24eda176c7a32d710b962c1872885c325146a142d38bb20d3c16981170bfd0b6600f96ce85a701bc9e642cb86aa15ec8e980a0857b10c4617429d8f420a72153d189273d0a461488c2e854b1f34a8842a1a55e160cb8342938b7e0a4a14ec39d29810a6e2b485b92c4a1b74022898f0f3659ea14cc3b5282211cc4248984852f1ce43d68c36852727a4a408c6c8523187c218402b86da00aca9a93b2851f148c29a85a10d2a1a3c1d5968c851703b442c4289a31a3bd2108d4010d560842143c9511f562552141c86504a10a069d98263863e3cf212fc03700c615b43b3825f19ca228c041831f081610441ca88772a8a22f44a996450eea30941668c7684bf00dcaf28c1f059a31c212ec03712c625844b28945114e15242a38083058a479212cc00100c615b44b089652782094445385970f12020c18f968a84af168495386310d1d0946031918d129e55147ea964483074bc4184856d2bca2fb422a832e8227044c23880550305092e1a492af048630dcb84852f0e8221520c1c349030508fe2dc856d2cf61ae4b5192f12bca1af43fd89650606229ca5384551a95088602885b306fe1f0c9b383492b7624da106d1e503cf171ca0341e583ea49ba0efc0630b7215b44e295e52cf6258c18f86d12955074eb3d88eb0d71072e3789158836700cc01c8f4e834b0c8c49441a38ba6057c9ab41898f5a1ce42eb8be30f260ecc1cd95fb0ca106162a48ce51285060e17a86cd0e4505fe2dc856d2d4659ec35c92f112c2) (ReplayFast.packedGroup 6 0xa3e01b80630ada16e4a49807d081a06644b1896112ca100c4a2894f114e2734ad794f901061b7c856427d80c615b42dc8039081a01f4a49896312c206644a2894f2b5e15242af87fb2809063e3d9834a800f3d743ce81971f021cbc03480a717c246bc1ce88e3000e061cb8988bb28a21b4436a86db05a20b1440a902111fe003c0918f3e825b06f452885d30f264fe4384886f284e194c3438656823701bc06f85d9049a04b489f40c78236031c7b6412d85d60ecc0ea942725ee18d4096818e81db03fc51040e39f6e492486840c781c6422c076911304fa42dc2d889bf0da20a3c150879b0af654e430690eb01fe0d54ad582cb268e472c050807100e6405c0f0837b0322473c87b840f082a0e5405f80c723290a862d889bf0da20a3c2d889bf0af643ac07f83550596472c050901706f628ec87b84150f9a30ca147c06901561e8c1b095ef2222001cae2911484fb444c85b827d0f3a01a488091150ad20a6cb08911084fb44040cbc5b90ad25bca0b6d101135e4452076c0e3211603b40cb816d051d09ee006827c82db15eca9c85b1137e0a847e180df02da1e7413d9136854316c44df857b2a721e8c7e1816d808e03a4037816c851f03b488085d90ad2492402282590dba40447f38355139a1edc1508fe2832f011c2ec8fb501d2037c03792492186433c3d185b10af626fca9c816da552026c388871b0c7a31e4627855b18c503b602385d91fca03a406f806f249244d48a585b10af626fc13d95390dd24aa404d91610baa1c6c32387a122ba1a7463440e3832e422c07190b701da3bfc03485b90ada05b4b0883a9138a496c633879b0d360edc14785b100a65c3ca009411206e21849f0825111450a3e8a482110486219461b85d3051d0ede34d8037229a457c2d880530aee5004a0895392076218c30693e10332221c45294911092021c13383b922810ea62b680692c2200dc05385b912c225948c6894f114e4654af895c72c8a53e4a8e8309065224944d289830c5e1f6c30195610e0905b601b856d229616c4029816d22c25c3c8ae8fbd0332500481c416d806e15b4a00816d20724574167c1991f7905b63e680690aee5004a0886a920721f7c431888f27c214bc91188a321f633947f440ed9dfe01a42b691132c220edc45188a7231a25949b9944f2986496c83082192266505489b40e3832e422c2ec83a907b6038c7628f1513fe05b479140e3815600dc1fb80e31fae15dc8058f990332231ca49879d0d3a3f9cae28fe281c715b42ec80e3174a03b41d8816d042312ac8a440ed81da27fc167914d22be0dec2d88211268d038e07685d913fe00dc031856d12ca229c041831f222a1edc1d893f501c6527420743f78bb23f941e0816d22950f6e84583db1dfd0fbe2ac86250c390f6e055856d22260edc45389652986496c5d291372246571489943b780c615b49f080992046515489143a98bb23bbc8678fb521ba0ea44ff816d21bd0ea62d890c30f46231ca00900885bb15a403180392926591404191e70a91065e84582dd078615a41ed80692c2242dc1db96a3081a1e6c0cb86dd2022589400d8f23131e3c7a00dd46304d6006a0cbc56900d258441db840d2d4601142dc8f210752228c4a193e12ca2151c2a4819704d61b7ca27897b117a254c5d043e980d2496c3ce8961298246340c1944e87b715a42dc908b216e01141ed83e91fca3b1436e962500c6552c4e6894303223f8c4a785d30486157c43292af0d5214bc31492f487d31edc2b485b901da0ec49fa805b00ea0fa45d283ef2c4a250c4a785610dfe1e4443394f724a50fbe255915c87d3258c4a2962522250f6e2b485d90782404488a43c1a2c227fc7f242dd8ad20b743b8839904b201a4b0883b70782457489994c31e3d0f06b51879b081a096402287710ad20a6c4c78f21226a0eaead78549013256a445143998bb208f42b48eef21863ed486e82e380721e8c1cc42dd8bb208f4192856904b201a4b0885b905ba0edcb51840d07b60eac17188a5114609ac4a2918d129e3394aa58fad2b5d0ede4b18403128a589479042dd8ad2096403496110b7204cc1fc96a3081a0f6c171826b05ba552c36e915c85c70114a3195550dba0c9c89a42dd84d60f042088d4a84b3176411e8fe51a623f220f8c01528d1046e08d908b03e250dc06f8f5d1e621f0c9cb80691f0215a402282591f1e15a406f8f3100d20d542dc85d90b060b8cb5182dd128612e2171c96312c225144a7854913b2158216ec9ff19ca3cc20f8c11b03e23db212cc2591e62584414b8f8a84b33e0c37f807d0d3a5acc7c541f18786422c1bf85b303e21ec49ba86d1041a0b7410685b306fe2c143d8873901564e4c1db90cf1e2a3f5c01b856d04b2319a16ec5690e7216cc05587430b720b74034961105c65a8c1f783a90072595a171c96312c225149e085490ba6011486d42dd8ad23b1401c89cd07fd08361bf828a83e307c410642cf93fe0b8c8a641f1a1160fa42b483c30f8607c41678ba522210b3e8458961231a0b3c03493f308010b3e83f8ec483e31f0c2b485b306fe0f0c3a185b90ce20fdc0f884012d46103416e80450752228c49889430a921b443b388371dfe01142b4951d2ca20b3c166827504e212b21d4d18d129e33948ca95f12a16556c18494ae85bb1d0c17988a305ba04ac1d444018e86))) (q (ReplayFast.packedGroup 6 0x89c06080b1003608140c393db26123c0a0c3c2270162006c102945507b64c440d880fd0eda16cc1ad82b90ace15a494880a1224e061c7ed42b98162006c1ed93110b66515411382b907ee0ffc14990ee87ff4c442d98fc487ef449c4228fda857316cc15c43dba8aa089c06085d9075e3c5c786823d05263b1a1dcc3b726223c52113c3b9044e1d0c06080b1003608142dc85d928aa0fdc1ed85691e3244848948fdd01fa1db4034944906b60c7c5e6944c87ef03ac11e91d51e32162c078927f06ae0d0c9bd43db844e3f1c87880b10036081411380c10b721e8c2f0896912c2243c8c6944f04323c140d880fd0eda0a8c1ad850907c20c7ca244227844e0ee6058801b13f651540b6422781825154058801b040a058c2b385691e2a448c94880fd0eda51247eb835b030f0c7c0c341638e5e1d0c2dc85d924b625841dc81630f0e08f41138f152d5e49e48a443b9a4b625848c689e921d5058e1ed8fc8818302c400d8205009e0ee40b1810301820d6c1fb911487f31a6c98f43f78162006c3ce94fd151905b60b690b687d33f5c8088fb482c751541dc81630bb20fa41fb823d220d0fde0b183b928aa0fa417141838072018c2b685b90bc25304b3d86b903062584ad4968285c715b489b8fe705c645321f4c0b10036081402785d90f3a0fa4065878701d608f4060835b033e2a343fa879d25e21c042b6925b12c61764113912301520b4481086e30cc2198c49143e98162006c13081330ada16e492d8961129e53e44b288a712c625143ce83e71f923f5c01c85470a925944af287fb2ae605cc195896e87cf15b492d8961231a4d14175912287b7496c4b0918d13d23f0a1dcc16322250ebe02780b10036081497285b3142e058ca008f051dee3b041498efa82c7013c058801b040a285c9ee92e5036a4e4c0b186d1075e0f6c8578fbb030a439a1d7c0b100364b9410293dd009e285c0da91370ada441c01c83af0a9202642b78fb882c7013c058801b040a285c9ee92e5036a0ee41ed90e70162006c0da804f040a285c9ee92e5075e42bc031856d0072020c18f81b502c61e6c39186ff2c8a25444a292a10a92047409482c507ce003a0b1c03900c615b42dc96a32cf61ae44b282c50c1a1bec0b1811d112e0f9e05480a71f390f6e2b683db21662a547df43db875e026419243b98162006c0da804f040a285c9ee90f1220e0ebc04c90bc875f15b42dc88a51146229c4a2894f12ca56bca7c840d0c1a528a145c03925e2579419382ca84af0e0cb40424b8f5a0d3cb3840ab872a44fa00dc0c70156006c7b640ff84860fb4255401ba116006c145937701fe05d62b4910081ff0144125834f02ea03fc12b83af0b0654120bac3b907b601a4b0887710b7253042f0896312c225148c6894f21d6440480b95f12ab6542c1cb80432a5605d4b3d43b987720f6e3d190ea877301a4b0885b90bc225848c6911126e6513cad0905684970ecc1bb87b700d258443a1824b22210ece3b8910121d60b8c77f428ba6ee006c1bd828b1f850dee880834d8e861764150c23d1f85089e7d0823d20d5006e845801b044d095e1a783770f6e03fc205412b8ad215b478b401ba6ee56ec0348771057e452c2b4961122ba174c00d8f21069e04ac34d87b310ca4abc61b966f0ffe095a095c069229615a4b08915d18ce5a0c03e896312c2086410d8945231a41dc8ca866b0612525481c80432a564a8c2a4401b80d2452c2b4961122ba1dc415f827d00720a840bf801b20721e6c368812b131e219461b95af04a24a9c30688a3084e235a145c37705150ae62ec80e8844f089cadd8fe4844f4ddc2ec95bb229603a4aa7837710b103a611e914a8157031c07480ab1eda4ddc7e191152202089c1a780690f3a15a414994c1072a43ac1bb80ff2e05089e88082eb1dfd044e1a792bf12e502ae07480c701560d3406380e901563dc406380e901561bc47c78f311f020a4c7bc83790f860d24089963b0233089c15c870b0a4d044e3e183790bb2044a055d1130bb204641c286f1044e0144055834f257e4ee48cf870b1221088681182931f3104668e6822102310d368d18f70867b3e4c1bd8ebc81d3031c19e80e91ed90b761c18ae8859700e42b685b92bca0c0c0e940e9a6ee03a43a1908b0bb20b74165910085bb0afc2ec915f229a1a74aaf823d081a3c8c1e1896312c20b744b240e98766422c1dc93770bb20d348e680e91dfd0ee69bb85d913fe0afc1ed9123077244ca1edc7a107b61a740bf914887b709f4880434d869a452a1dcc69d04f90ece15f908b22c2457c8e6869d01d23c8c13e937722990b764a2894f114e0b7219ec0c71eda0ecc19e85b10bb20f9c3a185d918090ece19e93770bb21d0c880823d2a9e262219ec33d07650ede2d985b122950ece9bb9100875345343d09122867b176419e85b306990cf62ec955f07521a6c1a68eff0ad219c415f85b9007205fc3cd833c869b032c1e0823c867b018c02885d5070a1bc43b4949f0e76161418f834d067a020ca0f967f11450ea62ec955f057e422c13e8efe85ef175417b437ba72e3e121a5ced71f7d05fe01c817f2bc90bae1498569202200e41f442d1806e320a150c04300d215a49f08199114a228caa59585128a56a4a954185808a15a40c282a082a70c240a9897f0e090b2e4ff823c854316e42b480452cf5) (q (ReplayFast.packedGroup 6 0x18c02181210152098436e9625128625344a3918b129e22ac4b2840d0d36552cb228083112606440ce819506060acc38289a3134a263449286a1045a502c0f09486855b08a412fc0df1f8508a679193ad1d89083606280c10442083417590112e49083606280c1044209640218121078608a4151820d032e060a106c3c30f3603ac86f90db0a720832114c0c50182088411481972e4908a606280c104420964021812107865c94075c069015258944a1918d129e224ca2791952a160acc158822901d5096680490112c4a40ec9d68f992dd20a6c81b42218e86176411e8221055a097c12c8fb4855b1d0c2ec823d0ee24044192425f80d216e402181210152089c3d18d3104675a8ca60967b0d72258c4b083970da656a4007918d129e5a0c44a939f2ab6260cacc4227a186089c89b4221a01234c4811420d90ca4f2a0f5d44f232a542caad84ef061205e411994ad11bd062605485b92c4a065c4a1918d129e23a4a2791952a161cc4114830901d745cc4848704818b03140758ab9222503ae88980c5031207ac8e680eb041a41847d082932b7641e2106c38500a202a401c812103be43ac3d095bb222907ae0609039239a03ac11095bb2075062688980c511c2473209fc943129e591401c8063129a22ac04183032a9216e4a7c81730ade3394a5740c5a0ae444c0c48103018a09840e7813f216e018c0e780a904ba5a8c206879b02063f8400881eb1f86522488841eb8d36040c7f080110ce23f0c10696bf213904fe0318fe1002a0dfc2d980a9078600e403d82a3145656bc2a4860d0c221b449ba81eb05e608fc86d88a312c21e6c9f89549081a1d9c9e38617027e5a6a0f5c5b306fe00e451585490da24dd4031825d2d461e6c12f91148313031401c806300f616e40f5906120ee413c8d48327114a228c45395e5128a46344a789650f4256bc2a485610abe103483c860d0da2421437f86290d3606247d041eb818a018c15082610bb202a409081eb047a44d47f290dd0546097415641eb818a0a8485b81210152018c130825d03d643ac156c40d0072018c2dc91a9064e558c45196030d42253c15982b1131642642b041eba1d6197c054806304ba5a8c3cd840d0b66048401c85b92352229445188d9128a247c4a785490e5a157c36887690cf60e1ca0581eb21ed0a9e01c80632b5e1524102800f058a43ac482811c8547048401c81ab2dd208acad7813d05750a8601c806300f603042dc90392012408c8d48327114a228c45395e5128a253c4b287a12b5e15242b0855f081a40ecad4860d0da21bfc314869b03123e62102c8bb12a2258c84296a2818b03140e8d3091dfd06ae03482a6818b43acb7e80c1035603148898293052e44520e7c0c1202d06ae0d580c1018b3b1402380fd1f323f947da85b325624f7c0628fd1082a160ca24903f185d06ae888829300d2415c115939f03565a0c45e85b30d36254c790955b037e510a0d5d6e900d20304115939f28ca197c45d88bd11b2254ca85955b0d8206ac9ef81e11322074400181211042151c2a487fb280d06ae7908ed31e4604843d781cf03d63c420b5c11d081904ae2ec823d0a863c247628f2105260ecc791411d807215bc1d540c18162006c15c811d26c24c442d980c10ad24412060c0b10036047498885b326c20ae488280b10036047498885b30b22162c07e82b90182081402785d924923f940d882a312c25a8c206879b0d3605ac15684fb0b0606aa08ec2b90162006c10282a127b6040c975812b0162006c15c82a128fa0edc058801b05720a8406087b728fa16442c593ad040a040c9ed83c3009e0c2c7e2803900c616e405393c11146250c4b095492a3a56bc9508549081a11543fd811d0d360bfc007931e861702c400d82b9054208149ed8f2085430a8415c85690ada0e642b685690b66500477d42a19dfe013c058801b040a0ebc06087ad06160a843b883b920fe10341ed91332dd256bc0da860d22590f6e01c80690ade56bc2a4860d2b52228caa492a103223d5a1dcc29701810ebe15c91128733515478b430b85420ae4058801b076e0e64185940107710c2e058801b01820ae418588a32b760edca0091230132433a185c2050f5a1ce48c6894f289e4654a858219072a440437f86ef20fa1e4441283ef0e464c6c433887710ea0c2cb2d439985720edca00914a854302c400d82050bb20e641d7950105410ebe058801b01d63f0a1ccc2b90162006c1cc971525ca44121ccd4551fad0ae6058801b05724c241cc42a383620a8a1ccc3990162006c10282b901fa1db498880c1009e0ebc0d885b90ace305c9a88161099e1304a4582ad04321a6ca27918d12c2178c3cd8a2e875f16442c581b10b720f6c1fb8961054746344a793c1289e4654a85960b04320e5437f801d00e201cc15187992e5e05821ccc3990162006c1d782b887ef177c34d950287b706c42c18c16875f1d0c2ec823d01fa3eec69895651f5d0e66058801b057203049b08fbf29ce0d5c07842b98162006c10280c10572040c975947d0b1616441cc87b70b7200649e088a312c2177c34d8eff00d24404aa48191290d0e669d68fc286f73b0c11e8f0685735154060837b00320eca113d62505365ba489940198ad200620c3c399219d0306058801b044e061c06093110b66446a060c187044e03041d78f26830f) (ReplayFast.packedGroup 6 0x181c43796fe81534634a2782190ba601341da8103030621bc4358619015206f4991878d030d05ee88880690b7242dc9eb88ad231a253c8d293ff072a05e60bd908a82bf160c2e9815f0d52090c432817904b606520cbc5d30f6621944d8879101521bfc99a8698825b1e543c9886b0e0e04b20bdc57b037e05ea0cac7ad0e72174c354929b223a0a7a0c3c7070d9e4bdc00f8c02830715ec32b417b8f664d049aa86290c0a159437f87910e4221849914179837e4c0a0b6c0311ec9058e0188f6c825705ec2b2411593e208d497b81f0820701a48c6894f234a0e4ca2740a98b1e199c99189be80373bfc03487710b7215b4054803300360784937941326c6271c9f688ad11620c0c8c6894f114e4694a7c808109de0f340bc87d8803702a4019856d0036176401880cb022a16e40959135224646841ad8102825715b403489eb0182437486791a106b64ecc93383cd273904864b18965115e229c93383d324b90306019856d0b72578c4e296b912c20f14a8b40a9803600c47c687ad07c9006e00d8eff03c201a42dc856d015200cc937941326c6271c08e93ed115a22bc18f86ff0f36253c12889632ab6177c432867b2a22449200dc5d90062032c08a801b1df616e42b680c1218200cc081d267277e234c45783f9211503060188f5905a23dd200dc5d90062032c08a801b1dfd02260188eb4803716e42b6808904c2006c9df8033023a464a044c08905fa422a044d08b0ada16e4044803501520474861836d018252ea054c031020502262b685b9015200cc08e900106da022208ec36705d9040e07482d11ef103a60188f5c8183234c45783f8815300c479d82d11e6d014e08e96c880a303a47f240318152014c01880510162006c0fd93dd222502a602880b1003655ac2b3927b0031014e02880b10062014c00d810303f64d6a029c0b10036014c1a680512ad6014c3a185d9047a150c09583e707660b8a029c0b1003600c43c3805100a64ddc7eb40538062014c8f0910080a7014c78a83e70766453203ec135001d014e028927b0ace02a2028c05102ea014a028c0b100a6006c2b6805101824c2402980b1003615b4028807d01834e4c79040518162006c028930901810146058801b00a2030619f805281534ddc029c053006202c400d87871f85014e058801b006207ec02993db222602a4029803103f6040c9a3816c815300c40fd805302064d1c06090b701521dc41308031038e048401881fb02064d1c098d3091df50486b1280fd92865ba409840a980d2029c2dc80370152440412e96250bbe25141fc40a984b240b2029c0a901fa058c029812107ce44da029c16301fa02a401881fb14ea0d6c02991371652067a0b1c0fd015201a4168829d02c642f4a6187a325e21bfc4b288a705a203047ff80350f6654bca8e416380d20a74168807b0e86061a07ec03101fa058c8f08ef682c702a40c18163226d060e05481218ee2089c89140fd806201a414e80fd02424784782412181fa01a4054829d229a34c486f40fd81fa014e054803103f629d402985b10e860e2ca08866f053103f62dc80a90f4617844b0918d289e086401883b3008e03f4996801d18b102a609080a903064e4c8774183a72601a40c14131a31a253c0f540a9a1d604c40548293152a433a054c0a9026300c40988f09289644d2098c12100d204c40c1c29d22c104c6034803128960a7479141218262060c3b880a9226a060c3b88069014e00c406085b90b660c6c89991232186408c01c825d2dd2177cad7854902420a9a054d101054242dc03480a70151060e0c185b32225060e01894351dfd0486ad481371146352a089c6c3022503ae0758196818b2fac7e640a984ba05aa018c0b1003600c40628121015242da028c74300a102a60e78031018a03f49ae82090b62030487b82bf0151031601880530306040caef9653039e42dc01880c1018a43da0c1c031030643ac77f82d126ee42da0c1c03102634e4c889403180624402062c4150189048607e91cb0af24c34173917a822722544d2870480a303f402840c58aee0a44a9c40a9937e15ec20a86f3057901f607e91cb02624f12028d1cb02620e2a018c0b1003603140ca803100fa415c081935b03c201441bb80c10b7202a4089879d0e5e496c4b18961010e56b40c18043024259ec0ef86d1069255ec95f8413028606449688ec529423c7a0c1cf99294240da089c0a902060ddc02880c10b7206740218121030659ec0ef86d1022608a20c1c10306ee060a0cecf99239240ea03ec1950062040c9ad8377018a03040ce807d20ad0676034810326b60ddc028879d29820bac1a48395080e1484299829526923bfa03ec069014e07842dc9017008604840d581832d465304b3d86b912c2259418295a9129e5a0c03e88a12ab5060e3cd8349290900c60ca80c520ae0d34018829321d500c60e782bf0e86067401881832ad604aa018c2bf039e067489b826101821e6c35b956b1e120a8c01891330d42174c4c7828304864abc61b8865131656bc451922f0b421a5448b86110c2e5944146933f186906762dc8043024201a405487a3046506560628195209e34c4808962520c241e49d68fa12dd20a6c83a4195818a150c0608221041a0654397925b20220fa44b095ad2942436a0cac0c10442096408182ad032a3ed49d690de832b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4456894f29f25ae446980a5220e005c339910329423efa04cd3091e2a15b48a5865d220e4eb47df40538bae3f5a022c7e32b01006e034803d0b7202d4b5c8339276622b46728329064246348ca88c5289d001e1b682b48003001c0b680072186006c0228007000200c48458f090aae0b0a00dc001000e006c022809906d24394029879b1751026602985690b721e6c7848091aa8e22c44a38d430da222b44a78065216a569a029d0c92d0e0b34af18ef6808b0004022879b0b0600c42ab85690b72246ca9095470d36183445688b10c9a253c4a386291a8615743689330808b00c42ab90c8803700042b49321000e150c01885d9018a0e044bb40078036001c074401b8002001c0a2811b0f36052404880c70062006c75c85690b72014c04c401b82be15a4022816b0a921b442a3860d0d6e1ce401885b9074e3cc475c88a3137a006c4a780e307e105ae018894d11560e9a0afc0311f1d02462b485870062176475d809120fe05aa0a4c1450002001c0638045029215a40df86b724964db4a91414980623e3c01892871e61046e003811b006200040a285690b0e0a2c75a411b8002001c08d80c6828b00c400387a125ce3ad40008007018e1e8408dc0450b7215a493586b8817b00c47954091847a3cca003c001000e02f40488eef022b551c45789631162229c456894f0ad254844e787fb0b7200fc08e81a5252502f600380bc81c71bfc384855d035a458a003c0310aae000408a811b0b7215a401f811d0a861764a9095472d7225dc4e7860d116a22b4457879b01c61b44487894f12c6001a08dc03f0b7215a408e835f12ee4f5c45789632a421834b5c8145139e1b443cd88ad129e22d448780078236422c5d285b9000e1ce40c9815f1fc5001e7f3915f000e59ba08dc5692a4216e448d860d023505162a185d900a1048e2b485b92d4625848c6894f232a542c1cb81d282371a6c94041158b7200042b4803f0aa2339a048c0310aad022662e902280030004875401791d2253c3b9400180024402003c6a900de0c7c1ab8343283e4df4ae9839501220f6439b850928e64bda000c0070112000405e939722260d7c2dc803d19ce159c9eb88b5135a5c4436895cf0c1a26fc2c9858b0db61b54b8988ad014a544c40c87a1009a22bc4b1938f231a27a445888c911e2243c47f8619002e422cae8901706be00f405281ef02460b240a2805b16bd005e34d835f24a23e6492881bf1032196401e9523022a19c439b824502464bdc6008017029214dc2098466822b20647f186370cb610fc221818d28b65454157841505a902f64f58efe8003000488a4089a166001c00090bd011202f484581150f4200c42dc856d0066271c67385dd0952166a05ec0bd0f8e05e477780310b7215b42ab8ce6817b1e8405e811583063bba05ec0c11f69022639781030f4216e405e8115211615dc777811b21b605ec09993650c4206e4044858f0ca6195c457868905ed05ee037804d06ce1e8405290090bba00eca388f3929fe22d445688b1115e1b4448795131192573c5af86590c1a0bdc99d824d209d046e1b3869d2b622034368803b11fe402208ac0bd0f8e040c77740bd9f6a009e39783670f4202942dc806913d20e74a6888bb117e51448ad88af14ba40844879353016e5c4c40e83dd2c1e1fd40134007800e02ae0188f68800f001c07480c7000202f401881150f424b9c0554115806216e419e8f930ada0c9c04c80370dde15dc45195e5129e1e6c99895a6817b0b44063803101571f1c75a400781d2000401880071f1e3e3479889e9272e22f475c88a70131001e01887430f463e3c798872f13d20e740538069000e22ec8c694512042258433a938e8113004ca8490cb21b64024aeb904e803716e404c935f29f1005e0f08bcf04760452000d1010112006c05580010aee3f2400b91348003006c04480ab0aee00c40bd9397009a060c9eb835f116a22b445988af121e462c4728963030e422c7f280ad0bae0dcc1da8181207207bc000915d023619a4107858f017a1e6c94d80db2511000603795d1281a1e6c83b89bd2dbe075497b942b0001061e9cb87c71fc9060e9cb90dc82f7006c04480ab0aee05ec4f58f21002e3b120bdc57721ba3ed400bc7390f5a2eb42d786ef20fa02b42eb801682f300cc01d8ef309523b32055d0eb0e8600c42dc85d906ce1e8c0bc817b007a20340c1908b0d3a02ac0c340bd80de176405e809f0322070c0d79423227e086413b838d19aa0f2c67840ab80de1a6c02685770bb20ed43d989bd2dbe509c0ea9523063e0d5cb4680ab2381061e08b818f1fc5060e3e38fc282f701343d18367006216e40bd908b1f6a175c0378373076a177480480b7007622d4406890f0d3a436c43280bd0f6626f418c81d482f71f1c7da41799dfe040e2dc856d00660472044c01b00623e04044816c802f0c5c2aa8017037902260448102802f005c0d141038aee00c405487390f5a2eb42d786ef20fa187c30c8555002e068c7989385063902a60188f8c8113031c01880e905a202243e38f2a8037058c00d9101272e02a489a90c3297622b48c6944f043216e403491a5072a253c08181972265040e03485b927fe05e2054d397222642dc9eb88ad231a16e403491a5072a513c10c803d0af6013401885d9101a1a6c0bd85d3076a02a408181af037e) (q (ReplayFast.packedGroup 6 0x3963d18367119d038e3a185b90bb200fc11e811d1f91031e4b8800081534c24845404da22600040268379068e3c4c063404d8152031c026817522020004378834f04ae43ac0b1803f0b7200f467340c7800201343b880e300020bbc06381630002405c0fa81ef179e422c072913b069e1bc407440e5809a00041a786f101ca4394074c383277258fc04c40e580020a4c9ac8fc281c70de41a3804b0de21f0c08c82f4818f00041778001069e44040b1856916324f8c3cd9420817b07bc81c404d809a02f48b080c7009a00041a386f70af60e6a063c04d02c6037c05e9007220903160f7903a817b59cc000404d809a02a488d804d00020d3c2bd8388816718840dc816481573adca4c969c81530bbc0004099869e012c2c181bf209254540398529083a3182026c099220a026402691068133026489a8163007e15a400082bf015625dc09183c9232a22ec4a28d430da202a2055c5d901320142054c16312ee00fc2b48001069e0afc091879b0792465445e89531f2d026600086f1069e5b2a02bc36321f901361258000807b0d8c87b401b82c600fc2b480a5000216e4a8f86b91a4e258c09c948e801f1bc400040098af6384a000c031000200247aa4001803600240638001007a013404c800f00ae15b401882971f1d003e04c867104c202a403181850ada00dc0428083058a0c8419486d10ada018c0428083063e594405387c30e8616e483f8c2d2d461bfc09f95a72b5e25444aa800f118205bc09b919503420e8490540a980625284798409984c20f0c018809900ae02ccb768f9280af00c402b404d809a00f400480c7000200c4b768f72809b013401e801b0002002406380ab006e018c2b680850f9a14e49e58863015102162b688a3114e33947a0404d807a000400480c70062013402bd4a12dda3cd2026c03d003615b40008009018e00c402694a11e5e15dc5d684a9221a3fac377861f1e523cb42188415185e0fd43a4404d806200dca508f2f1e661e7497895e50dfe0c7c152403d8012031c130801b009a015c042803c8167021401b856d236a250c8c6894f289e07ac0c481cd01d50216053803700c615b42dc96e90a9202cc8c6894f010a4654a2795a729f21034118822f06121a044b18965123e229c3bd808322ca0ca446640b38ada00dcb7485492b5e1fec053806311462584b288083081a0ca41628205001e05bc09b860111a1015e02680090062015c7c540a98aee020405e808280af006c0008009018e015c05583c301521e6c2bb803700c615b42dc80b30bbe0214451853919024f2c0408083104a02f60c8831f26aa1b9c79e40b3806e018c2b68261078616e44b08965231a253c04288a7232a513cad39585010614e435b814b1d09015e055803700ae02cc37780630ada33944518263010502ce02b80310f3a3e32054c56d02e102168c6894f2dee513a02bc0a70ada16e497889c512c246344a79195289e53e43bd867b0d0257ca026c01b0012031c0008031009a02f402b8085013315b480880a8809b00240638001009a02f40188057010b1dc401880f70f8614e435b8c81279602645d49383162a5afc120801d05560aa407281b50efe0852026c00900623dc40008009018e013405e803100af4eb47c7404d803600dc031856d0012031c1308001078600c42dc879d24b64bc4af2896912c2259437f831f136e253c45394f9010205cc3e68539009a03dc2078c47072a476c2739316809b5444797403d80623dba00dc0010012031c01893091d69002600490b6802f15a42dc88ad1162253c45389472b4e4a4cb28933d1a860c0c22a86bd0ff6529a004c001002e15a4087803f014a16e42ec801b010a002403182c3050e353414790a50abe22bc4a2869d267a350c9b486df058e05dc451401b802e422c004801b17ca000400b803d0f862ea487b403d84f2444a00dc2870ad216e4031855f014a22b445888a7128e4a4cb28933d1a860ca416281730bfa1b7c8f288d08013000400b856900123bfa00bd0b700020f0c8808017007a15b400d836d06b64434889403da20200f41b68eff272e444a01ed1010002005c02b803d272e3bfa01eceff007a02d4456918d232a0e5405980c50f6e0132062c3550f9a445401e80b5116a26b488994212e2102ce01e80b5115a46349ff911080af0314000402bac661e4a00bc001002e038c074856d0b7200ac3e1811b24ce0d6c886402b80c615b401e85b9025a00ac9d6908b214a40e402b83b501664992015c7b7005504b62ec812d0f3604c41e080f7294214e4640809927965afc120882500220eb4072858b282104c63cd802a825b15b401e85b917d25ae208dc063115a22c44a788a72b4e497437f919681d3018c2b6803d0b7203a47f387b700563f94886835b016a4ecc456831f129e47d48b3402b80c615b401540e98cba3f94377910d06b60a02071cfc312fa0002026c5d3009a0ed42bb812c818b074484540998a724e2a00bc03d000216e42ec801704c202641a5856d00c63f5c4ff914d1f0602ce37f95a712a225544a988af11562594059808104e2177a04cc261007a16e41a5856d22963f5c1b6809911a6453434e83b1042102662ec89ff1fad005e000908b0132005c3e18ba90b11005e84581310b7215b401e80b5115a253cad386ff002e3e0c7df4017a11604c42b685b9007a) (ReplayFast.packedGroup 6 0xb74872401782c625b4019856d052631944bb903b027a2e62009c1630e860134007879b12da07842b68069000200c439c80130266015480a835b26fe00849e0831f1146250c1604013802e25b400985b4802f1ce43cd856d12ee0d6c1e9937f0041004e39c879b12da07842b6838326fe527c3b38021063e25dc1a283d30111002688080090786058c00082bf0ad200fc036802f047e1e6c00c8013200e006c07b80172a8e0d241ad9484803707842b4806d007e422c3e480bd1a9a0dd43194013801215a40b1802f021e000400983c30ad2058c03680191a9a25146a186d100362e949068d4e8037000415f8965114e09f413896508033058c00082bf002e53d2009d2712115002600481630b72023c009801b03c2448c7eb913b1e2a00641b181f503e607b401988d319ce40b4845906b0d3645340948237267206d4b2080531a92075a00dc0130012058c04f801b02c615b4031926f1162229c92e831f0b7222b44a795a70dfe271c00980012296072c1d4401b8026002478a401382c616e42b4803f005e004c08e8a911f91004e0178013011e1764028816300020afc026879b001e006c8728fc903ea07cc0f690232116418499c949f06b6005c933401b82c6000415f803d0229004e0b1803f0ad200242dc85d927c62c643cd80130e8604743a6809106f5004e0b194f50012000415f8eff0026006a047c00902c6023c04c809fa246040c78a4099869a023e88080010bb201441c1802f009a1e6c007959c809b018c0b1803f0ad2029400082bf0b72178435c968725e2258475987fb05961af44a7817f03ce55f2017c0091dfd006e08a80168027058ca7a88b1114e2c642b48001057e018c92e83d3002d0026000801312e20024054801302c601340048279000200c4130801b001200041a385830e92058c026800904f200bc06f8fd70da2505c05b8f39115a46348ca93ff072a027a017c013001200041a383752bb1004e000800900260d1c5ea4013801202a40008009068e160c51980010012058c02682790132098400981ef005e01a418385b900764fb41118a9d115a46348ca8031042e023c1ad83951e72027e1089106811f0d1c03d941707860afc66a833111e623f448189d5011e1dbc67f408f99aa0c041e18f390749004e017809902c60134004827900020d1c813836f03e6004c04788ad1fda4634a2793ff043240bc33592890f9a59bc074903081330004004834702c60dd404f809901560424ac8908a8133002404c80a8813f002404f80a8815715ec37b8a3e813f00040048375068e058c04c857b0dee573c95f957b0c1a49042098191202e2a749ec80be813300bc000800906ea058c0268279068e404c54e8289115900be12f8008804f4e7454e4009800200244b8802700020d3c04c8009009a058c01781b101d6078404f89772245027e1ad836f2dea4392013c001069e02640048163013e02ac37b89bf0b26009c0788fc8804f422c0f9802721c902ae04c804d0e8617647e492492245027e000800912e2038a013c04b00f2009c7e44099801201343a18001009600c41a7802f036202642bd86f7013e07c495f8067071d026602681630f460d9c864910080cf108c103951a805f0004004803105a5006e0f9801a804f01bc094919f0155006e0f081b9003644ec0dc95570865006e2bc8621242a02cc52882e903e1002600081630036009c004857b202e2f3c0fa81ef21ca422c1a781bf013207c4b1f4009804e078400d804d02c600041b3857b0dee26fc2c79017179e07d40f79471211622b4004918d069e06fc82481f126264afc0ec81dd043212d4a278fd0804f009c00d80010dee15ec1a781630b7206fc82492bf06b6035c05b402780ce032c00d857b00021bdcae7860d069e009c0b180310bb2422c08b9097005e0be4b3288b12ace06444648413017d019e00d8001004e019c0048fc881af22b44a7834f037e41249a0805b01ad019e00d80010dee0d3c013804d02c616e48459097116222bc464802f0076258c2bd95cf0c1a26fc2c789df2cde1e6cae88fc9226e44cc03782f7248209340c8933b20c100be8118027803601340008163006216e43d1836701ca02dc2b388ad115e46344a7896326a61a6c0178069004e513c10c834f0dee26fc2c5858f01ae1a4403381bf0ca9019e06585d92116045caf7806722bd00be00d802f0b72058c02680e506ce02dc45688af12c6000437b8567069e4d4c34d894f037e412402d952301af18a4095402f8b72058c02680e50ace006c00086f72b9e18341a78367016e22bc4b193531162232445a890f0f4600c484595d1202e00ec06b802f00de559c0928fa0805f1bdc4df8593069e012c5af942506a61c9c8cf802f0f661c2a06bd08b0bb21bdc4df858f0b26162c1a795cf0096035c08b8fe32a0a21a4127870281af0d3c025806f0dd241245af81af0386509406b8727233e00bc38540e98da23ce200dd10101d201a4075804d0002012c0b185b90ad200fc4bb811d023209841a7811b03d2006c3ce874d01fa350a08dc5b90ad201340b1803f023a403a08cd08b03de403a074c1192246046407480ea81af508c06b913e81d30004018833b0236159c074411b809a058c2dc811d007640b208cc34d009903ae071816312da4402074ce131fad038e0ba804d0b72058c07280e32245))) (q (ReplayFast.packedGroup 6 0x15aca5888a3128654742a481af863e5a9a0c7c07b0afa063c0d541ad8afa063a0d5c0cb022250b20d2d2bb0afa4e4401c8f51034315ac167402b8f6a15f401541978f6a343a072c0e51dfd06563da937883271ed4b8d40e5832644140ca819301ca03dc085908681cb065c07b857f04c22b1403480e522460d9c066c0b7115a463406640e580d2098456281a106ce0394112910283470c1c88141a1a03e0c1c892419781ee23747b441958326065407b4193832e005c0d0819302163fca0c9c193203615fc0d281a320450696811836719c240620d0c017032e06840d2810b2119068e5ec81a3115906960c9810b21262f64456894f06ce0ef41ca857f00d217142e787b50d6657042c896df0f2a1e4c43386ff0aca18a4a1395228343065c0d0801683471ed4015c6a70b9e00ac18741a1953a22b42e787b5033e1a9c687802b8b1e1644015419f80d20c1c88841938196043c3de810d0ace0cb42c885cf03250676050840f0322562a04cc6dd082a12b404c8004832f005c46e8f6c805701a42e2918d129e513c8ca8219072a00aa0cac7bd021a173c2bf832d0b22064e1aa8f45038606bcb6f8744831f16b4ae0418daa1e1684a584189a7de41e20c3c10d25a906060a38c7d030233020c2c3672235060e7c780e522c20d9c7c74181832209d40bc405390de16442c785930b9e0cbc2f3805307f505fe1b3810282f72ffc5f783d717ed05e66478d8d04de3322066d39b0b221ee43568865132e03344f7407182f21ef41a3810d0b9e16048319665296e01cc03881b70b221d120bcc7bd021a16041aa8391276100663e0801882ef3c24080802082eb255c052412b8b9a04aa0b8d14b27a644ea08bc7cb23f9001e003811682df19ac576969282db0d1c02585810f9e208a0b5c363271105963979666814b172c05240df8bae0df2067c20101bd023e0ff80ce8047008c04740cf815e033a0b1c36701ad057e2c785f0829756e49a24117822e3bca0a4c5cf002d0516286835d07b1050e01b805d064e4eea054ce471b760f5c7214087810e23b4054413fa68a22fc4db80910cfe0d42000c0011f1104f600087aa827300048194137800241ca09ac001211104c6000910e825f000478d412d8002434a08ec0011fbd02fe3fd811c80832fcc6bf400d83ea105401f80bf028615140068040814b4634052412b8cd60c5208cc5d30231049636891b881e355c410d80f082470c34375412187920f4c5ee91ba823b1cd448f87830f02207435e9380823750bc98b411990ca5b5203cc07929e9045e1b78eea822b00bc5c84113a8522ab459f40df81be5c3205dcdef1a1202ec614410980023dda081c0011f0d03f61b192de81ef000487f40f386ce038c05a40f1a31e2cfa075c39d2229038e07188ac80b3109402c40e9a27607b483540e59fde02da071d18d13d1037ea1d966b2aad035e000915481a301941e683bc8113195c0448654812302449a240c78122584a044c6050111029605283510d062cfa060cdf90796384205ec43f03824a32059c79300a64812055c811287e078c22c80be811f00a404740a984f603ca048c8c10121023e00a808e814b029c5e8409f80aa144a04cc3cb13b9024605383a2811f1824044c18d0c6d02160428fd92142086c8364085805e3e9c10e8f9e80fb0054b6b406d80da34cc67483cb1a2901b603683cf079a336a036ccd707ae342202cc62302c9014e28385030f2901464009208809b4c948618363219500c6368854a800706ac4b38003271900be1128d3480430004874401b8ace51e200cc34f1eb5005e0009108801f00e45bc854880030144000400986de43da000c0210002002437b8163005e003c081902300321e6c0268013811a499a007c0010012003c1b89112801f006c2dc802f0ada058c018801324de00cc00785df0392422c93385e1002e1e6c1ad80630002002402c80a5057e40e489a86bf0a5a1bdc1a480d112920bd41ca82af00fa550a018c0510002002437b801b00623d2489a40318062002400086f70036406c85c8018806300bc0048163000200c437b801b2072429484580190f3601b4937926703ea0d6c87d91350a5a0d2420483b11fc900660b1802f0066018c2b680010012016405285b92bc6271c2f096b9063e258c4b2835b05ea229c1578018806300bc0b180530062006c87d903900da0792029c001001200c43cd8053222501b63cd804d8002002437b8163005e018c2b685b9009900c6004877102c600bc019856d0b72271cb5c803102c600bc01980630ada029400082bf0b72578c2f092f1064625844b288a7010204d4089889280a71ce41c186f880a3031c004404d915a22c44a788a71f36569a018c35b2342406a010c0091a3a000200dc0012346002200cc07d0101005e1e983c9260e22e48ca401382c6018c2b68001057e16e445688b1115e46344538963232a49742f083cd01a1003e0b192670ada000415f85b92e590026004802f2202003c1498012801f058c065800f200e15b400082bf226a25dc068812f05c1004e2b6806902c603042b78c65024225dc6a1840d07a656a44519292801f15b40658163021e058c4b681e10ada01a4000800f0026005c0998055003244dc80a93fd010a0d6c4a2929325420c7c9dc40198526445200bc01302c61d0c026800f12da000400b902303ea) (q (ReplayFast.packedGroup 6 0x1c6006900e80cf003480e404da1b6584c861403b9aea374c1368dd0804f584c87540158a86009a006c00d002a422a013c003211d007e2bf8026801b003400b8571033e005c00685a92aea007a013c10d0fa1006e0019106801b01a400681a3002e007cae1800d1df6007c00680690346005c3e7801b033201a42e281ef00761734353830f0b1e2a743dd88ad116208644a788a70d2201fc314831f0ac5007e00f8059001a0134891401f80b2172c00f81ef002e005401d80b1019601a40338cf5004d019e02c8069009a0c1c89940278b5202bc2e686a72cea04ac33581110d2a4cac2ba882d0d9206f200fc0250076062400681ef002e00ec00f906120d603cc4f4857120ee22ec9db88af1622413a00fc03b27dd003654e88b1128e2324456918d116a24d447889ad116e150c001803b014e007c2e280691fee4fbc8ca944f2be20c1c111802700ce01c47778f23001a3c82038c0cb021e159c54e88ad231a46541ca81ef116623940388016801b0e7c006956080e304343e78355030e1a6c0ce4067804e3fdc2a18003002e05b477f4027804e43aa00fc01f002e411c8884027804e150c00180ea809b038c54e400d8e5e0db48e286dd236a183c308875727d6003440c86c528b500361b781ef0172003404c860f033620e43324015802e013400a8059804a445202ac5ab297a1f0437889a0809b4aec875402d863e585200ac02d002a01748d788bb115e2f3cb2a4015807600b402e8bc1222601340fe802d073a172c35a857d002a015488040158b5652f43e086ef1fa6165c2cc937f0eca005425e404d805a01748d788bb115e016445f890f073a00ec5e085cb07861ad401290fb00aa44ec4af90cb009a019c193823b047258141ec879b1d9d01562b5805480cf01748d788bf121e22ec457839d0786432c026832702864e241ec819103c24d3a02cc1f502d5015601d91bb142622ec4578945087253d2029c025026100b60038efe80570d7c09640298f3e0f74b269316804b000c04a80168047080caca401f80d20c1a009c7b92b4500262e2803f014e0d9cad29521139e0ef445687fb0da60e5c4a7955b2a1617f48b28733133a48ec474881912b9000e3d98002800f042c00b4003805603fc05880170006057c00b8003032a065c02985910b1e1a9c2be80ff0162004c06582432512265c08c815304920fb44f09723025202cc62480492b0614ec0b0862308c226640f09701023e016c1ad80cc8007005c2be85cf01fe004c0038025003e06d408586b524d2163c2c893552682186c31b80cf000603fc00991f1004603a400480b680470024aa340039dc2008c893914f20de03f40014023a9ea0154456401f800e005c2be80ff0162032c01680ff0162005c01280290426032c0038013037201242be86b300a2563c92a80890046007c0b093cd13324f0a014c007002e15f407f80b1019600b400980ff002e001c01285cf0162032c0dc86b3136a0144ac7858f0c36188c31b814103165b646218890804b005c2be8025002606d410380590216001c014935526825c0430d80bc80ab4634a58944f1db608ac79240298afa1ad492a81b500aa019c014808880a31acca16811103724c12012c007002e03fc00991010afa02c40658025005b0444ad140258b9e06e435989b52a46563c2c7861b0c6e062cb868025168e027a012c009007e569403c4007802e03fc05880132576001c0518025005a22b4680926715c602da012c0172576173c00980cb00e200940284071802e001c95d80ff0026028c06580850162171478a84330f75001e00b80ff0162004c038807d2576001c3e4809fa9ea002601688ac800f032c08792bb000e00240948114800f032c08792bb0ad6001c04f402d929e46342e789b50b221acc2e28069232a0e543c987950dfe1c24433856527ee18a498240098afa0d244ef86d1005a18340048334805b15f41a487290e12173c4da85912b1e46fc0d493f72e5200b208ac56b259a53d408a88ac80fb03fc0588013002e01c403e80518afa173c359852f136a223c448859110ce5c1c1a093f72b1e186c028942d07d654ea0c6c56b1ddd04568c68ee71385027e78f8ce11dc901f601f92bb0b9e02c40658349004a5c2c368807d0c1a15349b789431dce463408a848e80fb0dd4211805505e20adc03e91bf013e06a49fb97290a3625220afc1970b22163c0c9810b132e090c4f08994817b18dc05e95f8819f07e411a40258252015410084232aae5a7406780250c8e057a0a9d40304aa4a2208fc1b900aa047c8fb82d92a2902ce024866b025202bc2e982012e1a107c0fb80b2826b15f4a2e88bd12a608942e480390ad6518c234931d2b9103fe00b81ad1ed9004e009802b802e15f4015801681cb411c00b402b8b9e1f12009d1012226004c07f80e50d4e00aa07fc139002e004c07f86af01ca00ae2be87b5007215ac015818d128606441fe40ff802e03fc00980e500f6032c0ca81970b5a044207fc013026a03fc0ca413580260394b7686710ee204d42b585c50072066476a9491114a228c10f8945231a253c2a48547232a2e8423486d302a506362e9856b1a9606344514013a02e44440728017031e017418381a52116173c3da857d0d6a17c42c894b1115a004a0d2c0cb08dd063e0728017034a063c3da85cf00721ad42be92690b22) (ReplayFast.packedGroup 6 0x5cb6290eb00b2005c80b85c900061e7cb09839d117e22f448789b7114e4b1c0b286ff004e0034011805d006a066403882ce801b01640068225202e172489d8043006d009e00b803d0081003602c8041002e000c3a18027001a57841c59377008100360138041002e4b643688225202e172401b9377001900de0018f091e220d9401b400da8ba22fc487806921860034872406980061e7c1ce8901258e432a013c04100464ddc00190eb120242da011ceff002e010480b8023004e22ec46c940d20ad00de286803680ab000c2868054801b000c1b5819928ba021c45d4007800600940028f8f1ef21e7c1ce85c900d2001c7a882252c26003445f88570d661f2c02b890f136e06ac284816507be1bfc18f82e4800f000c01280051f1e3de400386b51d724d144808f5d0ae615f47c087cb0061015e3e5888e80ab0d94001879f283605d4485403780060e749f44003a226005c3e080031dfe010403980168007009400180298082005cb6290ea800700a402b945d117e243c01b91130082005c001839d02862a5402a819900fa2e1480b407d8ad6025202bc0370052444c02080170006014c03e839d02864d140cc88bf121e0154acf8057206d01f68898017208e014c02080172266041c3e840538afa005a01bc029000600dc8898041002e014c89b83272336411c8a6915f0ad65722029c0412d8a005a026c025215500a68898041002e014c8454003802e000c0208029222500c645e895300d217142b5856117421bfc3148039117622f44a288a727ca020c0c88030808300147b64003800604b482390dc800704b40028f5d2d8a43748cd80cb0006433c86190db21be0e74026807d1dde5784085959527460d6c84081e121960eec112850d00824b2405d407da1be430c1ce80cb00f615f41dd818d1855013686d85c90006437c867810502024204777804d007222f44a9857d0f8206342348f1d2b9100c6327831f0c1a00c4392404380860682039c1012d8d013e02781ff011e0322038c07f0ace0c7c033c7cb0e51015e5c290f880ab0c9c0a24053820a590a028c105285900fe2e689b480530e143598028807b0404a16402b8c6a025c3c640298afa015200fc0051ec900664a280fa802b0014081400d8b96046c06a400980ba0e74a28400580120014072807c8013003400a911300120d9c1df400d800a003477b8015007e444c006800900ba2f048754015800a01f400a8d45000a3bec0049113001a01740198bc121cd0056889800d0012005402e80331782008200ac005025d00360068005002e027ca209016801300940028f2301120694029800500fa411c89b91610ad600241b380d0800b005c00f8005005200540108543000604c401583be800b005400380050052411c00c803d115a4634a2790ed044a420a01ec5532a8d00662a18003003222ec45793d7216d0066a2789e9223208948474015801a005409c80050afe006200ac017002a001c014806700a20e7401e83bc80a3150c00180572a8e22b48c685430006423c6708093289e4464028905a80cf005c00a80290a86000c03390f080a308640284067a1ca001c014803f0b96420c9f781f300d241449f68219044a43b4028c5cd0d4e05ba00ac70d000b43ac00a8007000a019c0dc802901620d9c07e908b01e24164aab8380802b001401480150afe001c2e580670372551c456894f0162032c3e580512b1e18a430683350da21c8437f80690ac90056002802900160efc010400b82c60082002c00700520014005854300060612005c0290a86000c8784005805200540148543000633848af80290a86000c0028017217a00a4aa388ad231a513c10c803f27de019c2a1800320b606e435385cd2aae05ba002c029000a1b742a180032235001603381b9009200a42a1800300e201ccaa38335230622d4456860d001623c4002841302ce04a4ac7813680e700540144071863e019c0dc80290a86000c0589547066a22c430689471a86159c0508ab523ee01cc0dc80a12b0617bc9764067805200348078067007e00340348bc12035019e2a1800300cd00a60068017005251048078029002e4cac3689441013200344d3901b272e00a6006901321ce005c2bf80a523ee016c04c807100f646bc45d88bf115e297448789b7015e00a4823910480530e742e5815906ce1e7ca5d94b502ca0c0cb0783332c3a00a2057c0712205029600b80a5220a1f0400b85ab0afe01c41879102814b0c7c04c815921cd02660128089826200948838025001a510480e4071802e19c4085807d00e202240069039272e40b2038c5c900fa01ec038836701320894a7d89ad121e26dc05780b3073a1e7c0ac89a7296a02940b2960f0fea22b418186bd29760ccc47a86e28167510400d40af801a404c1128743004a01f4058932b0da2269c06281828133009400680991fea3ff419b932a81335104843407180e25104891407d802e0264a20807c8133027c04c90ea813f3bfc0d291008133005c04c80890132027c0069012813f016477f80170132027c0a5895f001a402204fc05d00662f04006901b2882441204cc0591dfe44449a288bb115e4f5c93388bd12a622fc4db894500ba00cc5e0839d0b96029c2b58ba10c56350c99e8121017d025689d944120510226a209100810b4aec00b407d801a405a03cd42d002d)))) (q (q (ReplayFast.packedGroup 6 0x17c00a80731ba2362c1e98e0f01462bec6978e6503b62fd2039c3d707aa36b46ba80a315f633740ed8bf51b89017e6e983d71d09005602e85ab0bca00ec0338015005a017c020804d004601cc1eb8e8f213e42a47a8874b237101ce2f285ab00ba375c03990a8807717942f4804100ce00b401480510bce163c026805d1d223a2c6ea83d1112238546c880a315f634dc0ed8bf51ccd005602085e70bca17a400a8e911d1609b413a82731b2232c469b80510052391c2718e93112213fc8ff8e6707e6398200ac05d009a019c2c785e90bca179c0208015005a019a00ac02900a200ec00a832b07ae0c9c1e98e851b16383c1338d2f01463a3c4468d232d86399423f84cd103613ac72e87f9082e244c44f925f13ca58e48c081c724623a0a051cafb09a65b0a020c05d0082422a005c5050016049c05180350f161c82020c0410bd2179c44780a9061a023c02885e50b1e019c02e8015014a02e4232807b000605f40a780350e4102e6186850527ed005605c8015191a09b465740b98322005413a82691b1d02a62f385e9112101ce033874b127e019c026805d0046003c7a7405f87aa42343a78e8e8083179c2f285e90b56019c026805d004601047488e8b1c8e224402f83c70059017e70a805f04e602e469b405f9c2a306c73084491c8e138c18f81b31d263d4493388b1114e020c02f89c9287d01062f385e911221794020802300ce16ac7468e4301523a243888e8700e6383c1e4874d027a0b6c4dc407380821794011804d00ce16ac7468e4301523a241888c1b1cba01cc23f84d3243a2b5c69782bf0276029465540a98eee0c2401683c91c1e306c72e943f1392266c50587051d0e1aec1738920808317942f485ab00ce013405480bb005a0f546f88907008237c205dc0a90bca019c72484530622179c2f485ab009a0174448802d07aa37c460d8e370fe61c44722967d1396245405d8d0b09a645ac10b82bf184502ee24b921d034e0afc0528ca08173134c03940a980ce0f3c0164029815202e40148e8a81730f341e78dd0816f327464d83d71929024e021802b00ce024a027c04f0c16022203dc07b038901be03d806e8113022477f404f809e3bfa059c1b91dfd01a62c08efe808f011c77f404980923bfa033c0691dfd012e0258efe8057019c77f4003800600aa00dc7b90035015e3598056815b01345aa409d80ba5c6a04dc1490f2502360a487948113019c04d404f80ce027201ec04d230900b6056804f007a0084038856b011202cc368808d005a0192059c071011a273a01ec03d0041013e010804d009d02c602e942c815f0134a1640ada85a0082038c0710046008201ec5ab003f010c4da4009803e0022005c00b0011006e00d8008804f009c004401380260022002c0050011000601e8000814f4a3c00440a5807a0a12051c03d2565028601e8380813f1bac004408b807a022a046c03d0119026647d8008812f002401e823c812b26f40044093a386002201ac03505bd02460738008811f0364004407780ee002203ac0750011022601e9134810f00d40a6408581ba002203ec03d0a7501ce01e838e80e300f48734021807a0082037c03d06b101a607a800880cf01bc004405d81f2002202cc0e100110156123800880a3036c004404f807a3d92026c0ef0011010e2e88008804700242d48022808300f41c6403f8ad6453201ec00918a2005a01bcbc9178e0f5c5e14035815a0022018c36701a500be0c0814702f209c41398c8a80530f2c6ea40138f72006c00940278b9a094c434969e804b10f423092ec80371ab400d939a8017048c22340018016000200dc5910035008e2e889b4803f1ed44de886127ee4bbcac7401b90ca037a001c5d50b9a000a00accab1d0a09ac6c5400f8ad6018c007400da6ee03da000c10902fe0002001c003023900260018fc2800b174407785ad0bed000e0138eff004a44540148017000a000c4808009001a436c6a290ce801b002400b80410b5a00142b9803f22910026001872f00521e7c0048091103a00e49a288bd12a6229c45d8945018600146a58ba10ad61c0430181730c5e15244c086d90fb9001e2be8066800b009488a801b000a000c9a288bd12a6001c09f8ba0800f001400d9345117e243c0018901073a003400b9441000e58042d68743213e433c1058170800f00141e1800700290016002802302060034011801f000a51047b4401f805e007c011801b000a00c47a887cf026900c60118014805f008c00281032576007e00f8023801a005cb6296010b5a006c02e85c90ce2000c01280a7019644dc849872f28ba22eca32891f20c21964027401b803600bc011800d025e03b4010402f80465b1400d81772859008e00d800d000a00547bc80a31d71006e006800500365104081862128824d34097401b8786006c00380150037005c011801b007a0034b0080251dca00c4791401b801a006c1ce80030f3e5804011802f0b923c54af0810129660d6c18f946e8063000c0069601005e16b406380550226197c76c904f20d20404aff4023801a58042d68671000600940659609009e040432c8ee5018e3c8a006c023001a010400b86b3006a010c01b942d020a424c2be93450ae61f2c018909e808701440264037806a000ca16810521262404840403580a200f47724023801a0214845400d8082) (q (ReplayFast.packedGroup 5 0x142400680370016012c0228021005a14343598005026620940148507005601041ea83cf007a39446fb8ad7183638e201ec00d0266011413a803d1bf6326456b81551bd901060068133005601142868005007609d401e8041078e39546518ad702aa38ea020c1331c56327456b81551c0100f613084d3183a084c02a857d153100ee022850d1d46393c56b83c71cc6306c712402b808a00ac60d803b007a09cc72783c71c4900f668a83c719f900ee02283d5079e33c41398df680570114286802b079e00ec56b8e5104e6345a01dc047008900ae022802b15ae398c1398d1e80570164022402980962094284800d006e002c0228021005a1434359813300860984048809f00ea21a4015801f0afa0afc2d58041000200a401d84d3007a0f3c0278d5500b335a41398ea2809f01146c482651a3d00f6022803d15ae011e71c82731a0900f60228d8304ca345a01dc0450a1a2f4c1e78dfb15ae37b2005c02100860c34a1680570afa01bc0478051001500de025800d004200b428486b3008a223c41280330a0a0074139826d04ea00ec0238051010a00f401b4047808a09cc136803b001a14240bd8047011e00f6043831327ed00ee28486cb00a233341eb8cb8806701140068021005a1acc284803d04e601b4019803b009b134c60e961480670f440194047808a09d4136804680971acc2848890808f32441eb8c868043019c010401d803a011c1eb804998d201446cb40479af20144606401d801a0114284826904ca00749fb80770626021c67183d71aa500f601e83d7079e36fa01ece4f0796378a019c3c707aa3702006c03d001a1424a16801f0ad60052006c00d0046007c2d5914a801b01c40238367008a00f401980b50092008c45888a7001a0c7c03180810ace012c816806b2292045c00d9615229a1b44018404b804640b4038804706ce011401e8033016a22c445380490046098400c833b0a1e143428588c9001a0c8c1eb87cb0a1244ec90789c901561acc4488e2b09a635a2024c023008a00f40cc902c808f008c00c8f68808b005c058908a808321548ee8044807b019ca16403b807603041eb83e2807736d46d383cf1b5500be03380168057110421d806e804301a40598049011100766568cb307ae325a00cc0af002d0036031807e8003000400c809701ae00841b0800d02590066000835b007a029c023802d085e444a000cf6d000202848898367005a010c0158067012601a4025804f00b100460c88039003a004402d8075257a53a4ac6831f0da205a403f860d00322292014c4d1083a108c03d802e802b179c2f285e90b1e019c026805d008200b401480510076) (ReplayFast.packedGroup 4 0x2c8834025800a0f62011c00507c1008600590ce80371f2c00b40158d5a005a008c6b3002d003600b800d004215ac0588015215245747fb85c1002240e200ac00d004215ac000c0170d4e15f405887cb285a007c009801b0b1e0054a968003004a2a6400081248043002c8824011802e018c35987cb285a007c2be801d29f211a431486ff0caa1934003872102b6055c0a8815d0116005c05882e7002200d200ec017007225444aa8945115615240d780828037005c3e5942d003e15f400d858f002a0094013807c801b005c0578f708017008c00b4005802e1f2c359800d004204cc0228509005a143400281bb111e2244412800b079e0074019845d005209d47288ad71c7100a66528ad7193d00760068021005a002c1eb83d50d6614240028891111e20940dd80450a1a04cc014801d04e609b401b802b18fe013405b402b88ba2b5c0154037992601445e5402b991201445e2401d805200340dd843b008a1434099801d196a117456b8ca6805310ec022850d001a04cc13a8269003a117401480511b322b5c6c3402998d62b5c618400b801a00140dd80450d66002c014827504d20122014c04519662f2413680511921002e3598509000a22444478825001a06ec0228021005a143409980330076117413a8ca915ae32da002c50900ae))) (q (ReplayFast.packedGroup 3 0x1b4418f80408013007c2c8801b0086014c00885c10132025400485650dfe001c00b809a801318a432a819127ee011c019867b0069001600d80430072007c2c8802d001a48e445888a7116a243c0318327004a4ed400282d7072a1e7c0cc800b006e026c04687090e0e002200bc395002d0036006803d003d0096193835f27ae24340124017863e0092005c00b007d00260048016804f009c00b40138026005a003c007002d011e005833a808b02b400b4043813a005a020d615002d00160028060803f007c00b403d8b56005a01dc00b229100e6005909e806f002c8164035800a09da019c00504fd00ae0058f688053) (q (ReplayFast.packedGroup 2 0x34004856b005a00640008f8b06ce273c00580648003006c00687430ad6006402980070002004c2e18f8e801300242e0801b000f15ac0318053003a11a437f80070e420c7c368800e801300b4031800d00360064015923906ce22d445688b3121e253c472804300720014010800900521e7c01880230017) (ReplayFast.packedGroup 1 0xf200bc006802d0012000401d801b002a01140158053000a007c00980210b1e00a4001802700620bec36880408003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39394 : (runProg 6 (evenMask 217) (s39394,get4 s39394 0) p39394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h85 h99 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6425 u21 21) u46 46) u85 85) u110 110)
  have u89 := (R (R (R (R Z6426 u21 21) u46 46) u85 85) u110 110)
  have u59 := (R (R (R (R Z6427 u21 21) u46 46) u85 85) u110 110)
  have u123 := (R (R (R (R Z6428 u21 21) u46 46) u85 85) u110 110)
  have u35 := (R (R (R (R (R Z7599 u21 21) u46 46) u85 85) u99 99) u110 110)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s39394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2978 121),Z7203,(R u1 Z3 1)⟩,⟨Z703,(R Z3984 u8 8),Z703,Z703⟩,⟨Z1245,(R (R Z4781 u8 8) u124 124),Z1245,Z1245⟩,⟨(R u57 Z2074 57),Z5439,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R Z163 u8 8),(R u128 Z3305 128),(R (R Z7405 u46 46) u110 110),(R Z163 u8 8)⟩,⟨Z804,Z4156,Z804,Z804⟩,⟨Z1501,Z4906,Z1501,Z1501⟩,⟨Z2395,Z5707,Z2395,Z2395⟩⟩,⟨⟨Z392,Z3531,(R (R (R (R Z7591 u21 21) u46 46) u85 85) u110 110),Z392⟩,⟨(R u27 Z941 27),Z4356,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),Z5100,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u35 Z2606 35),(R (R Z6813 u21 21) u85 85),(R u35 Z2606 35),(R u35 Z2606 35)⟩⟩,⟨⟨(R u91 Z546 91),Z3722,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1138,Z4616,Z1138,Z1138⟩,⟨(R u116 Z1863 116),Z5218,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2829,(R (R Z6995 u46 46) u110 110),Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3123 57),Z7230,(R u65 Z27 65)⟩,⟨Z731,(R Z4022 u8 8),Z731,Z731⟩,⟨Z1347,(R (R Z4810 u8 8) u124 124),Z1347,Z1347⟩,⟨(R u108 Z2158 108),Z5480,(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨Z192,Z3341,Z7448,Z192⟩,⟨Z823,Z4192,Z823,Z823⟩,⟨Z1518,Z4969,Z1518,Z1518⟩,⟨(R (R (R Z2458 u44 44) u46 46) u64 64),Z5816,(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z411 1),Z3577,Z7644,(R u1 Z411 1)⟩,⟨Z992,Z4432,Z992,Z992⟩,⟨Z1640,Z5129,Z1640,Z1640⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z6871 u46 46) u110 110),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R Z588 u44 44),Z3789,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1168,Z4678,Z1168,Z1168⟩,⟨(R u101 Z1901 101),(R Z5307 u124 124),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2869,(R (R Z7062 u46 46) u110 110),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3181 u46 46) u64 64),(R (R Z7294 u21 21) u85 85),(R u1 Z43 1)⟩,⟨Z758,Z4056,Z758,Z758⟩,⟨(R u91 Z1387 91),(R (R Z4846 u8 8) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2256 108),Z5530,(R u108 Z2256 108),(R u108 Z2256 108)⟩⟩,⟨⟨Z294,Z3390,Z7502,Z294⟩,⟨Z884,Z4248,Z884,Z884⟩,⟨Z1537,Z5062,Z1537,Z1537⟩,⟨(R u57 Z2499 57),(R (R Z6735 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z478,Z3620,(R (R Z7721 u46 46) u110 110),Z478⟩,⟨(R u116 Z1022 116),Z4492,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5161,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),Z6914,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3835,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1200 u85 85),Z4732,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5336,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u116 Z2897 116),(R (R Z7099 u21 21) u85 85),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3239 128),(R (R Z7337 u46 46) u110 110),(R u1 Z91 1)⟩,⟨Z777,Z4120,Z777,Z777⟩,⟨(R u91 Z1425 91),(R Z4877 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2294 37),Z5613,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨Z348,Z3465,Z7558,Z348⟩,⟨Z914,Z4308,Z914,Z914⟩,⟨(R u27 Z1554 27),Z5080,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2563 u52 52),Z6782,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z506,Z3689,(R (R Z7840 u46 46) u110 110),Z506⟩,⟨Z1108,Z4548,Z1108,Z1108⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5181,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨Z2796,Z6956,Z2796,Z2796⟩⟩,⟨⟨Z671,Z3876,Z671,Z671⟩,⟨(R Z1227 u8 8),(R Z4761 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5389,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),Z7149,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2982 121),(R (R Z7209 u46 46) u110 110),(R u1 Z9 1)⟩,⟨Z711,(R Z3996 u8 8),Z711,Z711⟩,⟨Z1249,(R Z4787 u8 8),Z1249,Z1249⟩,⟨(R u121 Z2106 121),(R Z5451 u124 124),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z172,(R u128 (R Z3312 u124 124) 128),(R (R Z7415 u21 21) u85 85),Z172⟩,⟨Z808,Z4166,Z808,Z808⟩,⟨Z1505,Z4924,Z1505,Z1505⟩,⟨Z2415,Z5712,Z2415,Z2415⟩⟩,⟨⟨Z396,Z3543,(R (R (R (R Z7606 u21 21) u46 46) u85 85) u110 110),Z396⟩,⟨(R u27 Z954 27),Z4368,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z5104,Z1606,Z1606⟩,⟨(R u116 Z2627 116),(R (R Z6823 u46 46) u110 110),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3756,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1142 u85 85),Z4636,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5243,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2847,Z7013,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3137 121),(R (R Z7242 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z738,(R Z4032 u8 8),Z738,Z738⟩,⟨(R Z1354 u89 89),(R Z4815 u8 8),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2170,Z5497,Z2170,Z2170⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3357,(R (R Z7476 u46 46) u110 110),(R u37 (R u1 Z212 1) 37)⟩,⟨Z827,Z4204,Z827,Z827⟩,⟨Z1524,Z4987,Z1524,Z1524⟩,⟨(R u128 (R u108 Z2467 108) 128),Z5868,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨(R u65 Z437 65),Z3591,Z7650,(R u65 Z437 65)⟩,⟨Z1003,Z4446,Z1003,Z1003⟩,⟨Z1644,(R Z5135 u124 124),Z1644,Z1644⟩,⟨(R (R u116 Z2698 116) u124 124),Z6884,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u108 Z595 108),Z3811,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1180,Z4686,Z1180,Z1180⟩,⟨(R u101 Z1932 101),Z5315,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7076 u46 46) u110 110),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3188 128),Z7308,(R u65 Z63 65)⟩,⟨Z763,Z4078,Z763,Z763⟩,⟨(R u27 Z1395 27),(R Z4861 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),(R Z5548 u124 124),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨Z298,Z3415,Z7510,Z298⟩,⟨Z892,Z4258,Z892,Z892⟩,⟨Z1541,Z5066,Z1541,Z1541⟩,⟨(R u121 Z2519 121),Z6746,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z484,Z3637,(R (R Z7754 u46 46) u110 110),Z484⟩,⟨(R u116 Z1028 116),Z4508,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5165,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2760,Z6932,Z2760,Z2760⟩⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,⟨Z1205,(R Z4747 u8 8),Z1205,Z1205⟩,⟨(R u37 Z1973 37),Z5357,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2901,(R (R Z7112 u46 46) u110 110),Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R u128 Z3247 128),(R (R Z7347 u46 46) u110 110),(R u35 (R u1 Z101 1) 35)⟩,⟨Z783,Z4128,Z783,Z783⟩,⟨(R (R Z1468 u21 21) u25 25),(R Z4885 u8 8),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u101 Z2316 101),Z5670,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z380,Z3477,(R (R Z7570 u21 21) u85 85),Z380⟩,⟨Z924,Z4318,Z924,Z924⟩,⟨(R u27 Z1564 27),Z5084,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2571 116),(R (R Z6793 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z510,Z3694,Z510,Z510⟩,⟨Z1112,Z4564,Z1112,Z1112⟩,⟨(R u35 Z1819 35),(R Z5187 u124 124),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2802,(R (R Z6961 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z676,Z3881,Z676,Z676⟩,⟨Z1232,(R (R Z4765 u8 8) u124 124),Z1232,Z1232⟩,⟨Z2053,(R Z5416 u124 124),Z2053,Z2053⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7170,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R Z7216 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R Z720 u110 110),(R Z4004 u8 8),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1253,(R Z4799 u8 8),Z1253,Z1253⟩,⟨Z2137,Z5460,Z2137,Z2137⟩⟩,⟨⟨Z184,(R u128 (R Z3316 u124 124) 128),Z7426,Z184⟩,⟨Z813,Z4174,Z813,Z813⟩,⟨Z1509,Z4933,Z1509,Z1509⟩,⟨Z2430,Z5770,Z2430,Z2430⟩⟩,⟨⟨Z400,Z3551,(R (R (R (R Z7618 u21 21) u46 46) u85 85) u110 110),Z400⟩,⟨(R u91 Z971 91),Z4398,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1628 u64 64),Z5108,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2677 116),(R (R Z6833 u46 46) u110 110),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z565,Z3774,Z565,Z565⟩,⟨(R Z1146 u85 85),Z4650,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1892 101),Z5273,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2854,Z7029,Z2854,Z2854⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3144 121),Z7255,Z35⟩,⟨Z744,(R (R Z4040 u8 8) u124 124),Z744,Z744⟩,⟨(R Z1358 u89 89),(R Z4831 u8 8),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2197 108),(R Z5506 u124 124),(R u108 Z2197 108),(R u108 Z2197 108)⟩⟩,⟨⟨Z247,Z3375,(R (R Z7490 u21 21) u85 85),Z247⟩,⟨(R u1 Z833 1),Z4216,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1528,Z5017,Z1528,Z1528⟩,⟨(R u128 Z2471 128),(R Z5872 u124 124),(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨(R Z455 u89 89),Z3598,Z7665,(R Z455 u89 89)⟩,⟨(R Z1012 u52 52),Z4464,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u128 Z1648 128),Z5141,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u37 Z2706 37),(R (R Z6895 u46 46) u110 110),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z602,Z3818,Z602,Z602⟩,⟨Z1184,Z4696,Z1184,Z1184⟩,⟨(R u101 Z1938 101),Z5319,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2889,Z7084,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3199 128),(R (R Z7320 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z768,Z4094,Z768,Z768⟩,⟨(R u27 Z1400 27),(R (R Z4865 u8 8) u124 124),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2272 108) u124 124),(R Z5569 u124 124),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩⟩,⟨⟨(R Z323 u8 8),Z3433,Z7528,(R Z323 u8 8)⟩,⟨Z899,Z4272,Z899,Z899⟩,⟨Z1545,Z5071,Z1545,Z1545⟩,⟨Z2541,Z6753,Z2541,Z2541⟩⟩,⟨⟨Z489,Z3644,Z7766,Z489⟩,⟨Z1032,Z4524,Z1032,Z1032⟩,⟨Z1759,Z5173,Z1759,Z1759⟩,⟨Z2771,(R (R Z6940 u46 46) u110 110),Z2771,Z2771⟩⟩,⟨⟨Z642,Z3862,Z642,Z642⟩,⟨Z1212,(R Z4753 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1988 101),Z5363,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u128 Z2905 128),(R (R Z7122 u46 46) u110 110),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3263 u123 123),(R (R Z7371 u46 46) u110 110),(R u65 Z116 65)⟩,⟨Z790,Z4136,Z790,Z790⟩,⟨Z1476,(R Z4890 u8 8),Z1476,Z1476⟩,⟨Z2382,(R Z5695 u124 124),Z2382,Z2382⟩⟩,⟨⟨Z384,Z3495,(R (R Z7576 u21 21) u85 85),Z384⟩,⟨Z930,Z4328,Z930,Z930⟩,⟨(R u27 Z1571 27),Z5088,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2580 116),Z6801,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3710,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1117 u21 21),(R Z4580 u124 124),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u108 Z1855 108),(R Z5191 u124 124),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2806,(R (R Z6968 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z683,Z3885,Z683,Z683⟩,⟨Z1237,(R Z4769 u8 8),Z1237,Z1237⟩,⟨Z2058,Z5421,Z2058,Z2058⟩,⟨(R u57 Z2949 57),Z7186,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3111 57),(R (R Z7222 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z724,(R Z4012 u8 8),Z724,Z724⟩,⟨(R Z1330 u25 25),(R Z4805 u8 8),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2145 108),Z5475,(R u108 Z2145 108),(R u108 Z2145 108)⟩⟩,⟨⟨Z188,Z3322,(R (R Z7438 u46 46) u110 110),Z188⟩,⟨Z818,Z4182,Z818,Z818⟩,⟨Z1513,Z4952,Z1513,Z1513⟩,⟨Z2434,Z5805,Z2434,Z2434⟩⟩,⟨⟨Z404,Z3570,(R (R Z7625 u21 21) u85 85),Z404⟩,⟨(R u91 Z980 91),(R Z4412 u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1632 u64 64),Z5113,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2685 116),Z6846,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z576,Z3780,Z576,Z576⟩,⟨Z1156,Z4666,Z1156,Z1156⟩,⟨(R u101 Z1896 101),(R Z5295 u124 124),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2858,(R (R Z7047 u46 46) u110 110),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3167,(R (R Z7280 u46 46) u110 110),(R u1 Z39 1)⟩,⟨Z753,(R Z4048 u8 8),Z753,Z753⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4842 u8 8),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2250 108),Z5514,(R u108 Z2250 108),(R u108 Z2250 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3382,(R (R Z7496 u21 21) u85 85),(R Z272 u38 38)⟩,⟨(R u65 Z866 65),Z4230,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5057,Z1533,Z1533⟩,⟨(R u128 Z2481 128),(R (R Z6725 u46 46) u110 110),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z466,Z3614,Z7680,Z466⟩,⟨Z1016,Z4480,Z1016,Z1016⟩,⟨(R u128 Z1652 128),(R Z5154 u124 124),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u101 Z2729 101),(R (R Z6904 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z606 108),Z3828,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1196 u85 85),Z4716,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 (R u35 Z1959 35) 37),Z5326,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u128 Z2893 128),Z7093,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3232 u59 59) u64 64),(R (R Z7329 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z773,Z4108,Z773,Z773⟩,⟨(R u27 Z1404 27),(R Z4870 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z5586,Z2276,Z2276⟩⟩,⟨⟨Z332,Z3443,Z7544,Z332⟩,⟨Z906,Z4292,Z906,Z906⟩,⟨Z1549,Z5076,Z1549,Z1549⟩,⟨Z2558,(R (R Z6773 u46 46) u110 110),Z2558,Z2558⟩⟩,⟨⟨Z499,Z3663,Z7810,Z499⟩,⟨Z1036,Z4536,Z1036,Z1036⟩,⟨Z1763,Z5177,Z1763,Z1763⟩,⟨Z2784,Z6949,Z2784,Z2784⟩⟩,⟨⟨Z666,Z3868,Z666,Z666⟩,⟨(R Z1222 u8 8),(R Z4757 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2011,Z5385,Z2011,Z2011⟩,⟨(R u57 Z2924 57),Z7132,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R u128 Z3298 128),(R (R Z7386 u46 46) u110 110),(R Z139 u99 99)⟩,⟨Z800,Z4148,Z800,Z800⟩,⟨(R Z1496 u89 89),(R Z4894 u8 8),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2388,Z5703,Z2388,Z2388⟩⟩,⟨⟨Z388,Z3512,(R (R Z7583 u21 21) u85 85),Z388⟩,⟨Z934,Z4344,Z934,Z934⟩,⟨(R u91 Z1585 91),Z5095,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,(R (R Z6807 u21 21) u85 85),Z2586,Z2586⟩⟩,⟨⟨(R u27 Z531 27),Z3716,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1134,Z4598,Z1134,Z1134⟩,⟨(R u108 Z1859 108),Z5201,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2815,(R (R Z6976 u46 46) u110 110),Z2815,Z2815⟩⟩,⟨⟨Z698,(R Z3976 u8 8),Z698,Z698⟩,⟨Z1241,(R Z4776 u8 8),Z1241,Z1241⟩,⟨Z2062,Z5427,Z2062,Z2062⟩,⟨(R u57 Z2953 57),(R (R Z7196 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2979 121),Z7204,(R u1 Z5 1)⟩,⟨Z705,(R Z3988 u8 8),Z705,Z705⟩,⟨Z1246,(R Z4782 u8 8),Z1246,Z1246⟩,⟨(R u57 Z2076 57),Z5445,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R Z164 u8 8),(R u128 Z3306 128),(R (R Z7411 u21 21) u85 85),(R Z164 u8 8)⟩,⟨Z805,Z4160,Z805,Z805⟩,⟨Z1502,Z4910,Z1502,Z1502⟩,⟨Z2398,Z5708,Z2398,Z2398⟩⟩,⟨⟨Z393,Z3536,(R (R Z7592 u21 21) u85 85),Z393⟩,⟨(R u27 Z945 27),(R Z4360 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),Z5101,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u35 Z2613 35),(R (R Z6815 u21 21) u85 85),(R u35 Z2613 35),(R u35 Z2613 35)⟩⟩,⟨⟨(R u91 Z548 91),Z3724,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1139,Z4624,Z1139,Z1139⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5232 u124 124),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2830,Z6998,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3124 57),(R (R Z7232 u46 46) u110 110),(R u65 Z28 65)⟩,⟨Z732,(R Z4024 u8 8),Z732,Z732⟩,⟨Z1350,(R Z4811 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2159 108),Z5484,(R u108 Z2159 108),(R u108 Z2159 108)⟩⟩,⟨⟨Z193,Z3351,(R (R Z7462 u46 46) u110 110),Z193⟩,⟨Z824,Z4194,Z824,Z824⟩,⟨Z1519,Z4975,Z1519,Z1519⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z5847 u124 124),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z3578,(R (R Z7646 u46 46) u110 110),(R u1 Z415 1)⟩,⟨Z995,Z4436,Z995,Z995⟩,⟨(R u128 Z1641 128),Z5131,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z6872 u46 46) u110 110),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z589 u44 44),Z3791,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1169 u21 21),Z4680,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1902 101),Z5308,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2875,(R (R Z7069 u21 21) u85 85),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3182 u46 46) u64 64),Z7297,(R u1 Z44 1)⟩,⟨Z759,Z4064,Z759,Z759⟩,⟨(R u91 Z1388 91),(R Z4847 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),Z5532,(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩,⟨⟨Z295,Z3401,(R (R Z7506 u46 46) u110 110),Z295⟩,⟨Z885,Z4252,Z885,Z885⟩,⟨Z1538,Z5063,Z1538,Z1538⟩,⟨(R u57 Z2503 57),Z6736,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z480,Z3632,(R (R Z7742 u46 46) u110 110),Z480⟩,⟨(R u116 Z1025 116),Z4500,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1712,(R Z5162 u124 124),Z1712,Z1712⟩,⟨Z2753,Z6918,Z2753,Z2753⟩⟩,⟨⟨(R u108 Z611 108),Z3839,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1201,(R Z4735 u8 8),Z1201,Z1201⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5341,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u116 Z2898 116),(R (R (R (R Z7101 u21 21) u46 46) u85 85) u110 110),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R u128 Z3240 128),Z7338,(R u35 (R u1 Z92 1) 35)⟩,⟨Z778,Z4122,Z778,Z778⟩,⟨(R u91 Z1426 91),(R Z4879 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2296 37),Z5634,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨Z349,Z3470,Z7559,Z349⟩,⟨Z918,Z4312,Z918,Z918⟩,⟨(R u27 Z1558 27),Z5081,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2565 u52 52),Z6783,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z507,Z3690,Z7846,Z507⟩,⟨Z1109,Z4552,Z1109,Z1109⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5182,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨Z2797,Z6957,Z2797,Z2797⟩⟩,⟨⟨Z672,Z3877,Z672,Z672⟩,⟨Z1228,(R Z4762 u8 8),Z1228,Z1228⟩,⟨(R (R Z2035 u8 8) u38 38),Z5399,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7158 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z7212,(R u1 Z10 1)⟩,⟨Z714,(R Z3998 u8 8),Z714,Z714⟩,⟨Z1250,(R Z4789 u8 8),Z1250,Z1250⟩,⟨Z2112,Z5452,Z2112,Z2112⟩⟩,⟨⟨Z176,(R u128 (R Z3313 u124 124) 128),(R (R (R (R Z7417 u21 21) u46 46) u85 85) u110 110),Z176⟩,⟨Z809,Z4168,Z809,Z809⟩,⟨Z1506,Z4926,Z1506,Z1506⟩,⟨Z2418,Z5713,Z2418,Z2418⟩⟩,⟨⟨Z397,Z3545,(R (R Z7607 u21 21) u85 85),Z397⟩,⟨(R u91 Z964 91),Z4380,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1614,Z5105,Z1614,Z1614⟩,⟨(R (R Z2646 u99 99) u123 123),Z6824,(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩⟩,⟨⟨(R u91 Z557 91),Z3760,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1143 u85 85),(R Z4640 u124 124),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1889 101),Z5258,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2850,(R (R Z7022 u46 46) u110 110),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3138 121),Z7246,(R u65 Z32 65)⟩,⟨Z739,(R Z4034 u8 8),Z739,Z739⟩,⟨(R Z1355 u89 89),(R Z4816 u8 8),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u35 Z2181 35),(R Z5503 u124 124),(R u35 Z2181 35),(R u35 Z2181 35)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3359,(R (R Z7477 u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨Z828,Z4208,Z828,Z828⟩,⟨Z1525,Z5002,Z1525,Z1525⟩,⟨(R u108 Z2468 108),(R Z5869 u124 124),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3593,(R (R Z7661 u46 46) u110 110),(R u65 Z441 65)⟩,⟨Z1006,Z4448,Z1006,Z1006⟩,⟨(R u128 Z1645 128),Z5136,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z6888 u21 21) u85 85),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z596,Z3813,Z596,Z596⟩,⟨Z1181,Z4688,Z1181,Z1181⟩,⟨(R u101 Z1934 101),Z5316,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7079,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3193,Z7309,(R u65 Z64 65)⟩,⟨Z764,Z4080,Z764,Z764⟩,⟨(R u27 Z1397 27),(R Z4862 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2267 108),Z5549,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨Z300,Z3417,(R (R Z7516 u46 46) u110 110),Z300⟩,⟨Z894,Z4260,Z894,Z894⟩,⟨Z1542,Z5067,Z1542,Z1542⟩,⟨(R u121 Z2523 121),Z6749,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z485,Z3639,(R (R Z7756 u46 46) u110 110),Z485⟩,⟨Z1029,Z4512,Z1029,Z1029⟩,⟨(R Z1736 u33 33),(R Z5169 u124 124),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2764,(R (R Z6933 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z621,Z3859,Z621,Z621⟩,⟨Z1206,(R (R Z4748 u8 8) u124 124),Z1206,Z1206⟩,⟨(R u37 Z1974 37),Z5359,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7113,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3251,(R (R Z7356 u46 46) u110 110),(R u35 (R u1 Z103 1) 35)⟩,⟨Z784,Z4130,Z784,Z784⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4886 u8 8) u124 124),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u101 Z2317 101),(R Z5677 u124 124),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z381,Z3486,(R (R (R (R Z7572 u21 21) u46 46) u85 85) u110 110),Z381⟩,⟨Z925,Z4320,Z925,Z925⟩,⟨(R u27 Z1565 27),(R Z5085 u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2577,Z6795,Z2577,Z2577⟩⟩,⟨⟨Z511,Z3696,Z511,Z511⟩,⟨Z1113,Z4568,Z1113,Z1113⟩,⟨(R u35 Z1822 35),Z5188,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2803,(R (R Z6963 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z677,Z3882,Z677,Z677⟩,⟨Z1233,(R Z4766 u8 8),Z1233,Z1233⟩,⟨Z2055,Z5417,Z2055,Z2055⟩,⟨Z2946,(R (R Z7175 u21 21) u85 85),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3105,(R (R Z7217 u21 21) u85 85),(R u65 Z20 65)⟩,⟨(R Z721 u110 110),(R Z4006 u8 8),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1307,(R Z4801 u8 8),Z1307,Z1307⟩,⟨(R (R Z2138 u44 44) u46 46),Z5467,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩⟩,⟨⟨Z185,Z3317,(R (R Z7428 u46 46) u110 110),Z185⟩,⟨Z814,Z4176,Z814,Z814⟩,⟨Z1510,(R Z4934 u124 124),Z1510,Z1510⟩,⟨Z2431,(R Z5783 u124 124),Z2431,Z2431⟩⟩,⟨⟨Z401,Z3563,(R (R (R (R Z7620 u21 21) u46 46) u85 85) u110 110),Z401⟩,⟨(R u91 Z973 91),Z4400,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1629 u64 64),Z5109,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2679 116),Z6836,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z566,Z3775,Z566,Z566⟩,⟨Z1147,Z4652,Z1147,Z1147⟩,⟨(R u101 Z1893 101),(R Z5282 u124 124),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2855,Z7034,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z3149 121),(R (R Z7266 u46 46) u110 110),(R u1 Z36 1)⟩,⟨Z747,(R Z4042 u8 8),Z747,Z747⟩,⟨(R u27 Z1363 27),(R Z4834 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2200 108),(R Z5507 u124 124),(R u108 Z2200 108),(R u108 Z2200 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3376,(R (R Z7491 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨(R u1 Z840 1),Z4224,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1530,Z5038,Z1530,Z1530⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6717,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨Z459,Z3599,(R (R Z7673 u46 46) u110 110),Z459⟩,⟨(R Z1013 u52 52),Z4468,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1649,Z5144,Z1649,Z1649⟩,⟨(R u37 Z2708 37),Z6898,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z603,Z3820,Z603,Z603⟩,⟨Z1193,(R Z4700 u124 124),Z1193,Z1193⟩,⟨(R u101 Z1941 101),Z5321,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7087,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3202,(R (R Z7321 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z770,Z4096,Z770,Z770⟩,⟨(R u27 Z1401 27),(R Z4866 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z5575,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨(R Z324 u8 8),Z3437,(R (R Z7540 u46 46) u110 110),(R Z324 u8 8)⟩,⟨Z901,Z4276,Z901,Z901⟩,⟨Z1546,Z5072,Z1546,Z1546⟩,⟨Z2547,(R (R Z6758 u46 46) u110 110),Z2547,Z2547⟩⟩,⟨⟨Z496,Z3645,(R (R Z7803 u46 46) u110 110),Z496⟩,⟨(R u116 Z1033 116),Z4526,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1760,Z5174,Z1760,Z1760⟩,⟨(R Z2776 u38 38),Z6944,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z647,Z3863,Z647,Z647⟩,⟨Z1214,(R Z4754 u8 8),Z1214,Z1214⟩,⟨(R u101 Z1998 101),Z5375,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2915 57),Z7123,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3292 128),Z7375,(R u65 Z117 65)⟩,⟨Z793,Z4140,Z793,Z793⟩,⟨Z1483,(R (R Z4891 u8 8) u124 124),Z1483,Z1483⟩,⟨Z2383,(R Z5699 u124 124),Z2383,Z2383⟩⟩,⟨⟨Z385,Z3508,(R (R Z7578 u21 21) u85 85),Z385⟩,⟨Z931,Z4332,Z931,Z931⟩,⟨(R u27 Z1572 27),Z5089,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2581 116),Z6803,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3712,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1121,Z4584,Z1121,Z1121⟩,⟨(R u116 Z1856 116),Z5192,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2807,(R (R Z6969 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z685,Z3886,Z685,Z685⟩,⟨Z1238,(R Z4770 u8 8),Z1238,Z1238⟩,⟨Z2059,Z5422,Z2059,Z2059⟩,⟨(R u57 Z2950 57),(R (R Z7189 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z3112 57),(R (R Z7224 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z726,(R Z4014 u8 8),Z726,Z726⟩,⟨(R Z1331 u25 25),(R Z4806 u8 8),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2147 108),Z5477,(R u108 Z2147 108),(R u108 Z2147 108)⟩⟩,⟨⟨Z189,Z3327,Z7439,Z189⟩,⟨Z819,Z4184,Z819,Z819⟩,⟨Z1514,Z4955,Z1514,Z1514⟩,⟨Z2435,(R Z5811 u124 124),Z2435,Z2435⟩⟩,⟨⟨Z405,Z3572,(R (R Z7630 u21 21) u85 85),Z405⟩,⟨(R u91 Z982 91),Z4416,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z5114,Z1634,Z1634⟩,⟨(R u116 Z2686 116),(R (R Z6857 u46 46) u110 110),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z577,Z3784,Z577,Z577⟩,⟨Z1157,Z4668,Z1157,Z1157⟩,⟨(R u101 Z1897 101),Z5299,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2859,Z7050,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3176,(R (R Z7281 u46 46) u110 110),(R u1 Z40 1)⟩,⟨Z754,Z4050,Z754,Z754⟩,⟨(R u91 Z1379 91),(R Z4843 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2251 108),Z5517,(R u108 Z2251 108),(R u108 Z2251 108)⟩⟩,⟨⟨Z287,Z3384,(R (R Z7498 u21 21) u85 85),Z287⟩,⟨(R u65 Z872 65),Z4232,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1534,Z5058,Z1534,Z1534⟩,⟨Z2488,Z6728,Z2488,Z2488⟩⟩,⟨⟨Z471,Z3615,(R (R Z7691 u46 46) u110 110),Z471⟩,⟨Z1018,Z4484,Z1018,Z1018⟩,⟨Z1653,Z5156,Z1653,Z1653⟩,⟨(R u101 Z2732 101),Z6905,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z607 108),Z3829,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1197 u85 85),Z4720,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1960 37),Z5330,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u128 Z2894 128),(R (R Z7095 u21 21) u85 85),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3233 u59 59) u64 64),(R (R Z7330 u21 21) u85 85),Z88⟩,⟨Z774,(R Z4112 u124 124),Z774,Z774⟩,⟨(R u91 Z1421 91),(R Z4874 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2287 37),Z5594,(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨Z334,Z3446,(R (R Z7552 u46 46) u110 110),Z334⟩,⟨Z908,Z4298,Z908,Z908⟩,⟨Z1550,Z5077,Z1550,Z1550⟩,⟨Z2559,Z6776,Z2559,Z2559⟩⟩,⟨⟨Z500,Z3666,Z7815,Z500⟩,⟨Z1095,Z4540,Z1095,Z1095⟩,⟨(R u35 Z1773 35),Z5178,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2790,Z6951,Z2790,Z2790⟩⟩,⟨⟨Z668,Z3873,Z668,Z668⟩,⟨(R Z1224 u8 8),(R Z4758 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2028,Z5386,Z2028,Z2028⟩,⟨(R u57 Z2926 57),Z7134,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3299 128),Z7395,Z141⟩,⟨(R Z801 u8 8),Z4150,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4901 u8 8) u124 124),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2389,Z5704,Z2389,Z2389⟩⟩,⟨⟨Z389,Z3514,(R (R Z7585 u21 21) u85 85),Z389⟩,⟨Z935,Z4346,Z935,Z935⟩,⟨(R u91 Z1586 91),Z5096,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,(R (R Z6808 u21 21) u85 85),Z2587,Z2587⟩⟩,⟨⟨Z534,Z3718,Z534,Z534⟩,⟨Z1135,Z4600,Z1135,Z1135⟩,⟨(R u116 Z1860 116),(R Z5205 u124 124),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2819,Z6979,Z2819,Z2819⟩⟩,⟨⟨Z699,(R Z3978 u8 8),Z699,Z699⟩,⟨Z1242,(R Z4777 u8 8),Z1242,Z1242⟩,⟨Z2063,(R Z5428 u124 124),Z2063,Z2063⟩,⟨(R u57 Z2954 57),Z7199,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2980 121),Z7205,(R u1 Z6 1)⟩,⟨Z708,(R Z3990 u8 8),Z708,Z708⟩,⟨Z1247,(R Z4783 u8 8),Z1247,Z1247⟩,⟨(R u121 Z2093 121),Z5448,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R Z166 u8 8),(R u128 Z3310 128),(R (R Z7412 u21 21) u85 85),(R Z166 u8 8)⟩,⟨Z806,Z4162,Z806,Z806⟩,⟨Z1503,Z4914,Z1503,Z1503⟩,⟨Z2401,Z5710,Z2401,Z2401⟩⟩,⟨⟨Z394,Z3539,(R (R Z7594 u21 21) u85 85),Z394⟩,⟨(R u27 Z947 27),Z4362,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1597 91),Z5102,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z6816 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z550 91),Z3739,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1140,Z4626,Z1140,Z1140⟩,⟨(R u37 Z1879 37),Z5233,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2839,Z6999,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z3132 121),Z7236,(R u65 Z29 65)⟩,⟨Z733,(R Z4026 u8 8),Z733,Z733⟩,⟨Z1352,(R Z4812 u8 8),Z1352,Z1352⟩,⟨Z2163,Z5490,Z2163,Z2163⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3352,Z7465,(R u37 (R u1 Z201 1) 37)⟩,⟨Z825,Z4196,Z825,Z825⟩,⟨Z1520,(R Z4976 u124 124),Z1520,Z1520⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z5860 u124 124),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z429 u25 25),Z3579,Z7647,(R Z429 u25 25)⟩,⟨Z1000,Z4440,Z1000,Z1000⟩,⟨(R u128 Z1642 128),Z5132,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2696 116),Z6875,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z590 u44 44),Z3792,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1170 u21 21),(R Z4682 u124 124),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1903 101),Z5312,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7071,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3184 u46 46) u64 64),(R (R Z7301 u46 46) u110 110),(R u1 Z45 1)⟩,⟨Z760,Z4072,Z760,Z760⟩,⟨(R u91 Z1390 91),(R Z4848 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),Z5545,(R u108 Z2260 108),(R u108 Z2260 108)⟩⟩,⟨⟨Z296,Z3412,Z7507,Z296⟩,⟨Z887,Z4254,Z887,Z887⟩,⟨Z1539,Z5064,Z1539,Z1539⟩,⟨(R Z2511 u33 33),(R (R Z6742 u46 46) u110 110),(R Z2511 u33 33),(R Z2511 u33 33)⟩⟩,⟨⟨Z481,Z3633,Z7745,Z481⟩,⟨Z1026,(R Z4504 u124 124),Z1026,Z1026⟩,⟨Z1726,Z5163,Z1726,Z1726⟩,⟨Z2754,(R (R Z6919 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z612,Z3840,Z612,Z612⟩,⟨Z1202,(R Z4738 u8 8),Z1202,Z1202⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5353,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u128 Z2899 128),(R (R Z7104 u21 21) u85 85),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3245 128),Z7340,(R u1 Z99 1)⟩,⟨Z780,Z4124,Z780,Z780⟩,⟨(R u91 Z1428 91),(R Z4882 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2299 u46 46),Z5653,(R Z2299 u46 46),(R Z2299 u46 46)⟩⟩,⟨⟨Z350,Z3472,(R (R Z7567 u21 21) u85 85),Z350⟩,⟨Z920,Z4314,Z920,Z920⟩,⟨(R u27 Z1559 27),Z5082,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2568 116),(R (R Z6787 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z508,Z3691,Z508,Z508⟩,⟨Z1110,Z4556,Z1110,Z1110⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5184 u124 124),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2800,(R (R Z6959 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨Z673,Z3879,Z673,Z673⟩,⟨Z1229,(R Z4763 u8 8),Z1229,Z1229⟩,⟨Z2050,Z5406,Z2050,Z2050⟩,⟨(R u121 Z2939 121),(R (R Z7160 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3075 u44 44) u59 59) u64 64),Z7213,(R u1 Z15 1)⟩,⟨Z718,(R Z4000 u8 8),Z718,Z718⟩,⟨Z1251,(R Z4792 u8 8),Z1251,Z1251⟩,⟨Z2117,Z5453,Z2117,Z2117⟩⟩,⟨⟨Z178,(R u128 Z3314 128),(R (R Z7420 u21 21) u85 85),Z178⟩,⟨Z811,Z4170,Z811,Z811⟩,⟨Z1507,Z4927,Z1507,Z1507⟩,⟨Z2427,(R Z5714 u124 124),Z2427,Z2427⟩⟩,⟨⟨Z398,Z3546,(R (R Z7609 u21 21) u85 85),Z398⟩,⟨(R u91 Z967 91),Z4384,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1620,Z5106,Z1620,Z1620⟩,⟨(R u116 Z2674 116),Z6826,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3762,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1144 u85 85),Z4644,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1890 101),Z5261,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2852,(R (R Z7024 u46 46) u110 110),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3142 121),(R (R Z7251 u46 46) u110 110),(R u65 Z33 65)⟩,⟨Z740,(R Z4036 u8 8),Z740,Z740⟩,⟨(R Z1356 u89 89),(R Z4824 u8 8),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u35 Z2188 35),Z5504,(R u35 Z2188 35),(R u35 Z2188 35)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3372,Z7486,(R u101 (R u65 Z233 65) 101)⟩,⟨Z829,Z4210,Z829,Z829⟩,⟨Z1526,Z5005,Z1526,Z1526⟩,⟨(R u128 Z2469 128),(R Z5870 u124 124),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u65 Z443 65),Z3595,Z7662,(R u65 Z443 65)⟩,⟨Z1010,Z4456,Z1010,Z1010⟩,⟨Z1646,Z5137,Z1646,Z1646⟩,⟨Z2700,Z6890,Z2700,Z2700⟩⟩,⟨⟨(R u108 Z598 108),Z3816,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1182,Z4690,Z1182,Z1182⟩,⟨(R u101 Z1935 101),Z5317,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u116 Z2886 116),Z7080,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3195 128),Z7312,(R u65 Z65 65)⟩,⟨Z765,Z4084,Z765,Z765⟩,⟨(R u27 Z1398 27),(R Z4863 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z5557,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z3425,Z7519,(R Z321 u8 8)⟩,⟨Z896,Z4264,Z896,Z896⟩,⟨Z1543,Z5069,Z1543,Z1543⟩,⟨(R u121 Z2529 121),Z6750,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z486,Z3641,(R (R Z7757 u46 46) u110 110),Z486⟩,⟨(R u116 Z1030 116),Z4516,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5171,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2766,Z6935,Z2766,Z2766⟩⟩,⟨⟨Z631,Z3860,Z631,Z631⟩,⟨Z1208,(R Z4751 u8 8),Z1208,Z1208⟩,⟨(R u101 Z1986 101),(R Z5360 u124 124),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7115,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3252,Z7357,(R u35 (R u1 Z104 1) 35)⟩,⟨Z787,Z4132,Z787,Z787⟩,⟨(R Z1470 u25 25),(R Z4887 u8 8),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2320 101),Z5678,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z382,Z3489,(R (R Z7573 u21 21) u85 85),Z382⟩,⟨Z927,Z4322,Z927,Z927⟩,⟨(R u27 Z1566 27),Z5086,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2578 116),Z6798,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z512,Z3707,Z512,Z512⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨(R u35 Z1825 35),Z5189,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2804,(R (R (R (R Z6965 u21 21) u46 46) u85 85) u110 110),Z2804,Z2804⟩⟩,⟨⟨Z679,Z3883,Z679,Z679⟩,⟨Z1235,(R Z4767 u8 8),Z1235,Z1235⟩,⟨Z2056,Z5418,Z2056,Z2056⟩,⟨(R u57 Z2947 57),Z7178,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3106 57),(R (R Z7219 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R Z722 u110 110),(R Z4008 u8 8),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1324,(R Z4803 u8 8),Z1324,Z1324⟩,⟨(R (R Z2140 u44 44) u46 46),Z5469,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩⟩,⟨⟨Z186,Z3319,Z7431,Z186⟩,⟨Z815,(R Z4178 u124 124),Z815,Z815⟩,⟨Z1511,Z4937,Z1511,Z1511⟩,⟨Z2432,(R Z5786 u124 124),Z2432,Z2432⟩⟩,⟨⟨Z402,Z3564,(R (R (R (R Z7621 u21 21) u46 46) u85 85) u110 110),Z402⟩,⟨(R u91 Z977 91),Z4406,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1630 u64 64),Z5111,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2680 116),(R (R Z6842 u46 46) u110 110),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z567,Z3776,Z567,Z567⟩,⟨Z1148,Z4660,Z1148,Z1148⟩,⟨(R u101 Z1894 101),Z5283,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2856,Z7039,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3155,Z7269,(R u1 Z37 1)⟩,⟨Z751,(R Z4044 u8 8),Z751,Z751⟩,⟨(R u27 Z1364 27),(R (R Z4835 u8 8) u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2203 108),Z5508,(R u108 Z2203 108),(R u108 Z2203 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3378,(R (R Z7493 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z852 u21 21) u25 25),Z4226,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1531,(R Z5039 u124 124),Z1531,Z1531⟩,⟨(R u108 Z2479 108),(R (R Z6718 u21 21) u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z460,Z3603,(R (R Z7675 u46 46) u110 110),Z460⟩,⟨(R Z1014 u52 52),Z4472,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1650 128),Z5150,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u37 Z2712 37),Z6899,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u108 Z604 108),Z3823,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1194,Z4704,Z1194,Z1194⟩,⟨(R Z1957 u110 110),Z5323,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u116 Z2891 116),(R (R Z7089 u46 46) u110 110),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3209 u110 110),(R (R Z7324 u21 21) u85 85),(R u65 Z69 65)⟩,⟨Z771,Z4098,Z771,Z771⟩,⟨(R u27 Z1402 27),(R Z4867 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2274 108) u124 124),(R Z5581 u124 124),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩⟩,⟨⟨Z326,Z3439,Z7541,Z326⟩,⟨Z904,Z4280,Z904,Z904⟩,⟨Z1547,Z5073,Z1547,Z1547⟩,⟨Z2548,Z6761,Z2548,Z2548⟩⟩,⟨⟨Z497,Z3651,(R (R Z7805 u46 46) u110 110),Z497⟩,⟨(R u116 Z1034 116),Z4530,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1761,(R Z5175 u124 124),Z1761,Z1761⟩,⟨(R Z2777 u38 38),(R (R Z6946 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,⟨Z1216,(R Z4755 u8 8),Z1216,Z1216⟩,⟨(R u101 Z1999 101),Z5378,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2917 57),Z7126,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3293 128),(R (R Z7383 u46 46) u110 110),(R u65 Z125 65)⟩,⟨Z796,Z4142,Z796,Z796⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z4892 u8 8),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2385,Z5700,Z2385,Z2385⟩⟩,⟨⟨Z386,Z3509,(R (R Z7580 u21 21) u85 85),Z386⟩,⟨Z932,Z4336,Z932,Z932⟩,⟨(R u91 Z1580 91),Z5090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2582 116),Z6804,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3713,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1132,Z4588,Z1132,Z1132⟩,⟨Z1857,Z5198,Z1857,Z1857⟩,⟨Z2811,Z6972,Z2811,Z2811⟩⟩,⟨⟨Z688,Z3934,Z688,Z688⟩,⟨Z1239,(R Z4772 u8 8),Z1239,Z1239⟩,⟨Z2060,Z5423,Z2060,Z2060⟩,⟨(R u57 Z2951 57),Z7192,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3117 57),(R (R Z7225 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z728,(R Z4016 u8 8),Z728,Z728⟩,⟨Z1344,(R Z4807 u8 8),Z1344,Z1344⟩,⟨Z2152,(R Z5478 u124 124),Z2152,Z2152⟩⟩,⟨⟨Z190,Z3337,Z7441,Z190⟩,⟨Z820,Z4186,Z820,Z820⟩,⟨Z1515,Z4962,Z1515,Z1515⟩,⟨Z2444,(R Z5814 u124 124),Z2444,Z2444⟩⟩,⟨⟨Z406,Z3574,(R (R Z7637 u46 46) u110 110),Z406⟩,⟨Z985,Z4424,Z985,Z985⟩,⟨Z1635,Z5117,Z1635,Z1635⟩,⟨(R u116 Z2689 116),Z6860,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,⟨Z1158,Z4672,Z1158,Z1158⟩,⟨(R u101 Z1898 101),Z5301,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2862,Z7056,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3179 u46 46) u64 64),Z7284,(R u1 Z41 1)⟩,⟨Z755,Z4052,Z755,Z755⟩,⟨(R u91 Z1380 91),(R Z4844 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),Z5526,(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨Z289,Z3385,(R (R Z7499 u21 21) u85 85),Z289⟩,⟨(R (R Z878 u85 85) u89 89),Z4240,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1535,Z5059,Z1535,Z1535⟩,⟨(R u57 Z2490 57),Z6729,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z472,Z3616,(R (R Z7718 u46 46) u110 110),Z472⟩,⟨(R u116 Z1019 116),Z4488,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5158,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),Z6907,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z608,Z3830,Z608,Z608⟩,⟨(R Z1198 u85 85),(R Z4724 u124 124),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1961 37),Z5331,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2895,(R (R Z7096 u21 21) u85 85),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3234 u59 59) u64 64),Z7332,(R u1 Z89 1)⟩,⟨Z775,Z4114,Z775,Z775⟩,⟨(R u91 Z1422 91),(R Z4875 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2290 37),Z5598,(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨Z343,Z3451,(R (R Z7554 u46 46) u110 110),Z343⟩,⟨Z909,Z4300,Z909,Z909⟩,⟨Z1552,Z5078,Z1552,Z1552⟩,⟨Z2560,Z6779,Z2560,Z2560⟩⟩,⟨⟨Z501,Z3668,(R (R Z7834 u46 46) u110 110),Z501⟩,⟨Z1106,(R Z4544 u124 124),Z1106,Z1106⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5179,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨Z2792,(R (R Z6953 u46 46) u110 110),Z2792,Z2792⟩⟩,⟨⟨Z669,Z3874,Z669,Z669⟩,⟨(R Z1225 u8 8),(R Z4759 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2032 u38 38),(R Z5387 u124 124),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7135,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨Z161,(R u128 Z3300 128),(R (R Z7398 u21 21) u85 85),Z161⟩,⟨(R Z802 u8 8),Z4152,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1499 u85 85) u89 89),Z4904,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2392,(R Z5705 u124 124),Z2392,Z2392⟩⟩,⟨⟨Z390,Z3515,(R (R Z7586 u21 21) u85 85),Z390⟩,⟨Z936,Z4348,Z936,Z936⟩,⟨(R u91 Z1590 91),Z5098,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,(R (R Z6810 u21 21) u85 85),Z2592,Z2592⟩⟩,⟨⟨(R u91 Z541 91),Z3719,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1136,Z4608,Z1136,Z1136⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5206,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2824,(R (R Z6986 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨Z700,(R Z3980 u8 8),Z700,Z700⟩,⟨Z1243,(R Z4778 u8 8),Z1243,Z1243⟩,⟨(R u57 Z2067 57),Z5429,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2956 57),Z7200,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2981 121),Z7207,(R u1 Z8 1)⟩,⟨Z709,(R Z3992 u8 8),Z709,Z709⟩,⟨Z1248,(R Z4784 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2100 121),Z5450,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R Z167 u8 8),(R u128 (R Z3311 u124 124) 128),(R (R Z7413 u21 21) u85 85),(R Z167 u8 8)⟩,⟨Z807,Z4164,Z807,Z807⟩,⟨Z1504,Z4921,Z1504,Z1504⟩,⟨Z2414,Z5711,Z2414,Z2414⟩⟩,⟨⟨Z395,Z3540,(R (R Z7595 u21 21) u85 85),Z395⟩,⟨(R u27 Z953 27),Z4364,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u91 Z1598 91),Z5103,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2621 116),Z6819,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3741,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1141,Z4628,Z1141,Z1141⟩,⟨(R u37 Z1880 37),Z5240,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2841,(R (R Z7010 u46 46) u110 110),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3136 121),Z7238,(R u65 Z30 65)⟩,⟨Z737,(R Z4028 u8 8),Z737,Z737⟩,⟨Z1353,(R Z4814 u8 8),Z1353,Z1353⟩,⟨(R Z2168 u110 110),(R Z5496 u124 124),(R Z2168 u110 110),(R Z2168 u110 110)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3353,(R (R Z7474 u46 46) u110 110),(R u37 (R u1 Z207 1) 37)⟩,⟨Z826,Z4200,Z826,Z826⟩,⟨Z1521,Z4984,Z1521,Z1521⟩,⟨(R u108 Z2466 108),(R Z5861 u124 124),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3589,Z7649,(R u65 Z434 65)⟩,⟨Z1001,Z4444,Z1001,Z1001⟩,⟨Z1643,Z5134,Z1643,Z1643⟩,⟨(R (R u116 Z2697 116) u124 124),Z6881,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z592,Z3810,Z592,Z592⟩,⟨Z1173,(R Z4684 u124 124),Z1173,Z1173⟩,⟨(R u101 Z1904 101),Z5313,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7072,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3186 128),(R (R Z7307 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z761,Z4076,Z761,Z761⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z4855 u8 8),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2262 108),Z5547,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨Z297,Z3413,Z7509,Z297⟩,⟨Z890,Z4256,Z890,Z890⟩,⟨Z1540,Z5065,Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z6745,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z482,Z3635,Z7746,Z482⟩,⟨Z1027,Z4506,Z1027,Z1027⟩,⟨(R (R Z1734 u33 33) u38 38),Z5164,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2757,(R (R Z6926 u46 46) u110 110),Z2757,Z2757⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨Z1203,(R Z4740 u8 8),Z1203,Z1203⟩,⟨(R u37 Z1972 37),Z5354,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u128 Z2900 128),(R (R Z7105 u21 21) u85 85),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3246 128),Z7341,(R u1 Z100 1)⟩,⟨Z781,Z4126,Z781,Z781⟩,⟨(R Z1446 u124 124),(R Z4883 u8 8),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u101 Z2313 101),Z5668,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z352,Z3475,(R (R Z7568 u21 21) u85 85),Z352⟩,⟨Z922,Z4316,Z922,Z922⟩,⟨(R u27 Z1560 27),Z5083,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2570 116),Z6790,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z509,Z3692,Z509,Z509⟩,⟨Z1111,Z4560,Z1111,Z1111⟩,⟨Z1818,Z5185,Z1818,Z1818⟩,⟨Z2801,(R (R Z6960 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z674,Z3880,Z674,Z674⟩,⟨Z1230,(R Z4764 u8 8),Z1230,Z1230⟩,⟨Z2052,(R Z5415 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2940 121),(R (R Z7161 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7215 u21 21) u85 85),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z719 u110 110),(R Z4002 u8 8),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1252,(R Z4797 u8 8),Z1252,Z1252⟩,⟨Z2126,Z5454,Z2126,Z2126⟩⟩,⟨⟨Z182,(R u128 (R Z3315 u124 124) 128),(R (R Z7421 u21 21) u85 85),Z182⟩,⟨Z812,Z4172,Z812,Z812⟩,⟨Z1508,Z4930,Z1508,Z1508⟩,⟨Z2429,Z5715,Z2429,Z2429⟩⟩,⟨⟨Z399,Z3550,(R (R Z7610 u21 21) u85 85),Z399⟩,⟨(R u91 Z970 91),Z4388,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1623,Z5107,Z1623,Z1623⟩,⟨(R u116 Z2676 116),Z6827,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z560,Z3763,Z560,Z560⟩,⟨(R Z1145 u85 85),Z4648,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1891 101),Z5270,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2853,(R (R Z7025 u46 46) u110 110),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3143 121),Z7252,(R u65 Z34 65)⟩,⟨Z742,(R (R Z4038 u8 8) u124 124),Z742,Z742⟩,⟨(R Z1357 u89 89),(R Z4828 u8 8),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5505,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3373,(R (R Z7489 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z830,Z4212,Z830,Z830⟩,⟨Z1527,Z5014,Z1527,Z1527⟩,⟨Z2470,Z5871,Z2470,Z2470⟩⟩,⟨⟨(R u65 Z450 65),Z3596,Z7664,(R u65 Z450 65)⟩,⟨(R Z1011 u52 52),(R Z4460 u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1647 128),Z5138,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u37 Z2703 37),Z6891,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 Z600 108),Z3817,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1183,Z4692,Z1183,Z1183⟩,⟨(R u101 Z1937 101),Z5318,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u128 Z2887 128),(R (R Z7082 u21 21) u85 85),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3197 128),(R (R Z7314 u46 46) u110 110),(R u65 Z66 65)⟩,⟨Z766,Z4088,Z766,Z766⟩,⟨(R u27 Z1399 27),(R Z4864 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),Z5568,(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3432,(R (R Z7525 u46 46) u110 110),(R Z322 u8 8)⟩,⟨Z898,Z4268,Z898,Z898⟩,⟨Z1544,(R Z5070 u124 124),Z1544,Z1544⟩,⟨Z2537,(R (R Z6751 u21 21) u85 85),Z2537,Z2537⟩⟩,⟨⟨Z488,Z3642,Z7760,Z488⟩,⟨(R u116 Z1031 116),Z4520,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1758,Z5172,Z1758,Z1758⟩,⟨Z2768,Z6936,Z2768,Z2768⟩⟩,⟨⟨Z640,Z3861,Z640,Z640⟩,⟨Z1210,(R Z4752 u8 8),Z1210,Z1210⟩,⟨(R u101 Z1987 101),Z5361,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u116 Z2904 116),Z7116,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3257,Z7359,(R u65 Z115 65)⟩,⟨Z789,Z4134,Z789,Z789⟩,⟨(R (R Z1473 u21 21) u25 25),(R Z4888 u8 8),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u101 Z2322 101),Z5679,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z383,Z3491,(R (R Z7575 u21 21) u85 85),Z383⟩,⟨Z929,Z4324,Z929,Z929⟩,⟨(R u27 Z1570 27),Z5087,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2579 116),(R (R Z6800 u46 46) u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3708,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1115,Z4576,Z1115,Z1115⟩,⟨Z1831,(R Z5190 u124 124),Z1831,Z1831⟩,⟨Z2805,(R (R Z6966 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,⟨Z1236,(R Z4768 u8 8),Z1236,Z1236⟩,⟨Z2057,Z5420,Z2057,Z2057⟩,⟨(R u57 Z2948 57),(R (R Z7182 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3110 57),(R (R (R (R Z7221 u21 21) u46 46) u85 85) u110 110),(R u65 Z22 65)⟩,⟨(R Z723 u110 110),(R Z4010 u8 8),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1329 u25 25),(R Z4804 u8 8),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5471,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩⟩,⟨⟨Z187,Z3321,Z7432,Z187⟩,⟨Z817,(R Z4180 u124 124),Z817,Z817⟩,⟨Z1512,Z4945,Z1512,Z1512⟩,⟨Z2433,(R Z5804 u124 124),Z2433,Z2433⟩⟩,⟨⟨Z403,Z3566,(R (R Z7624 u21 21) u85 85),Z403⟩,⟨(R u91 Z979 91),Z4408,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1631 u64 64),(R Z5112 u124 124),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2683 116),Z6845,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z570,Z3778,Z570,Z570⟩,⟨Z1154,(R Z4664 u124 124),Z1154,Z1154⟩,⟨(R u101 Z1895 101),Z5294,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2857,(R (R Z7040 u21 21) u85 85),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3158,(R (R Z7278 u46 46) u110 110),(R u1 Z38 1)⟩,⟨Z752,(R Z4046 u8 8),Z752,Z752⟩,⟨(R u27 Z1371 27),(R Z4840 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2222 u99 99) u123 123),Z5511,(R (R Z2222 u99 99) u123 123),(R (R Z2222 u99 99) u123 123)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3380,(R (R (R (R Z7495 u21 21) u46 46) u85 85) u110 110),(R (R Z271 u8 8) u38 38)⟩,⟨(R u65 Z859 65),Z4228,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1532,(R Z5051 u124 124),Z1532,Z1532⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6721,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z463,Z3613,(R (R Z7676 u46 46) u110 110),Z463⟩,⟨(R Z1015 u52 52),Z4476,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u128 Z1651 128),Z5153,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u37 Z2714 37),Z6903,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z605,Z3824,Z605,Z605⟩,⟨(R Z1195 u85 85),(R Z4712 u124 124),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1958,Z5325,Z1958,Z1958⟩,⟨(R u116 Z2892 116),Z7092,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3211,(R (R (R (R Z7326 u21 21) u46 46) u85 85) u110 110),(R u65 Z70 65)⟩,⟨Z772,Z4100,Z772,Z772⟩,⟨(R u27 Z1403 27),(R Z4869 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2275 108) u124 124),(R Z5584 u124 124),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩⟩,⟨⟨Z331,Z3441,Z7543,Z331⟩,⟨Z905,Z4290,Z905,Z905⟩,⟨Z1548,Z5074,Z1548,Z1548⟩,⟨Z2551,Z6764,Z2551,Z2551⟩⟩,⟨⟨Z498,Z3661,(R (R Z7806 u46 46) u110 110),Z498⟩,⟨(R u116 Z1035 116),Z4532,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1762,Z5176,Z1762,Z1762⟩,⟨(R Z2778 u38 38),Z6948,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z665,Z3866,Z665,Z665⟩,⟨Z1219,(R Z4756 u8 8),Z1219,Z1219⟩,⟨(R u101 Z2000 101),Z5380,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2923 57),(R (R Z7131 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3294 128),(R (R Z7385 u46 46) u110 110),(R u65 Z126 65)⟩,⟨(R Z798 u8 8),Z4144,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z4893 u8 8),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2386,(R Z5702 u124 124),Z2386,Z2386⟩⟩,⟨⟨Z387,Z3510,(R (R (R (R Z7582 u21 21) u46 46) u85 85) u110 110),Z387⟩,⟨Z933,Z4340,Z933,Z933⟩,⟨(R u91 Z1584 91),Z5093,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2583 116),(R (R Z6806 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3715,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1133,Z4596,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5199,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2813,Z6974,Z2813,Z2813⟩⟩,⟨⟨(R Z694 u46 46),(R Z3974 u8 8),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1240,(R Z4773 u8 8),Z1240,Z1240⟩,⟨Z2061,Z5424,Z2061,Z2061⟩,⟨(R u57 Z2952 57),Z7194,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3118 57),Z7228,(R u65 Z26 65)⟩,⟨Z729,(R Z4020 u8 8),Z729,Z729⟩,⟨Z1345,(R Z4809 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2157 108),Z5479,(R u108 Z2157 108),(R u108 Z2157 108)⟩⟩,⟨⟨Z191,Z3339,(R (R Z7447 u46 46) u110 110),Z191⟩,⟨Z822,Z4188,Z822,Z822⟩,⟨Z1516,Z4966,Z1516,Z1516⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5815 u124 124),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3575,Z7640,(R u1 Z408 1)⟩,⟨Z989,Z4428,Z989,Z989⟩,⟨(R u128 Z1636 128),Z5123,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2692 116),(R (R Z6869 u46 46) u110 110),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z582,Z3787,Z582,Z582⟩,⟨Z1167,Z4674,Z1167,Z1167⟩,⟨(R u101 Z1899 101),Z5305,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2863,Z7058,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3180 u64 64),Z7290,(R u1 Z42 1)⟩,⟨Z757,Z4054,Z757,Z757⟩,⟨(R u91 Z1381 91),(R Z4845 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2254 108),Z5528,(R u108 Z2254 108),(R u108 Z2254 108)⟩⟩,⟨⟨Z293,Z3388,Z7501,Z293⟩,⟨Z883,Z4246,Z883,Z883⟩,⟨Z1536,Z5061,Z1536,Z1536⟩,⟨(R u57 Z2497 57),Z6734,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z475,Z3619,(R (R Z7720 u46 46) u110 110),Z475⟩,⟨Z1021,Z4490,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5159,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),(R (R Z6911 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z609 108),Z3833,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1199,(R Z4728 u124 124),Z1199,Z1199⟩,⟨(R u37 Z1962 37),Z5333,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z7097 u21 21) u85 85),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3236 u59 59) u64 64),Z7335,(R u1 Z90 1)⟩,⟨Z776,Z4116,Z776,Z776⟩,⟨(R u91 Z1423 91),(R Z4876 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z5602,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z347,Z3463,(R (R Z7555 u46 46) u110 110),Z347⟩,⟨Z913,(R Z4304 u124 124),Z913,Z913⟩,⟨Z1553,Z5079,Z1553,Z1553⟩,⟨Z2561,(R (R Z6780 u21 21) u85 85),Z2561,Z2561⟩⟩,⟨⟨Z504,Z3670,(R (R Z7835 u46 46) u110 110),Z504⟩,⟨Z1107,Z4546,Z1107,Z1107⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5180 u124 124),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨Z2794,Z6954,Z2794,Z2794⟩⟩,⟨⟨Z670,Z3875,Z670,Z670⟩,⟨(R Z1226 u8 8),(R Z4760 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5388,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7146 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u128 Z3304 128),Z7403,(R Z162 u8 8)⟩,⟨(R Z803 u8 8),Z4154,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1500,Z4905,Z1500,Z1500⟩,⟨Z2394,(R Z5706 u124 124),Z2394,Z2394⟩⟩,⟨⟨Z391,Z3530,(R (R Z7589 u21 21) u85 85),Z391⟩,⟨(R u27 Z938 27),Z4354,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1591 91),(R Z5099 u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,(R (R (R (R Z6812 u21 21) u46 46) u85 85) u110 110),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z544 91),Z3721,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1137,(R Z4612 u124 124),Z1137,Z1137⟩,⟨(R u108 Z1862 108),Z5208,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2827,Z6993,Z2827,Z2827⟩⟩,⟨⟨Z702,(R Z3982 u8 8),Z702,Z702⟩,⟨Z1244,(R Z4780 u8 8),Z1244,Z1244⟩,⟨(R u57 Z2070 57),Z5430,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2977 121),(R (R Z7202 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39394 ok39394)
