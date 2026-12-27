import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s42258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 7305649331493499338784) (lf 57349)) (node (lf 1318945) (lf 1135039057157390448) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 8855446067257749012544) (lf 16711622825) (lf 16711622825)) (node (lf 17248821471) (lf 891787497707765768) (lf 17248821471) (lf 17248821471))) (node (node (lf 110512261111943) (lf 3359035) (lf 8781541995173441486908) (lf 110512261111943)) (node (lf 8412526040113757855906) (lf 9150341751067296202780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 74774776741896) (lf 4228243487) (lf 4228243487)) (node (lf 13282196226605524254760) (lf 8191246156226359771144) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 117108525670533) (lf 3285391) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685025453) (lf 9371846796239801221150) (lf 12685025453) (lf 12685025453)) (node (lf 126458200121478) (lf 846754803257671694) (lf 126458200121478) (lf 126458200121478)) (node (lf 2056403) (lf 130849266237452) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 756691608480841758) (lf 1286173) (lf 1286173)) (node (lf 8855301943827497320592) (lf 7084387488397454164012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711868629) (lf 1112492473059868708) (lf 16711868629) (lf 16711868629)) (node (lf 70927023595583) (lf 6936696429023057936404) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1204357) (lf 3326223) (lf 999887084515262496) (lf 1204357)) (node (lf 88521357631633) (lf 8264898033328603856920) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738222026805) (lf 8855446071655795523656) (lf 35738222026805) (lf 35738222026805)) (node (lf 958565) (lf 5903624711100845686792) (lf 958565) (lf 958565))) (node (node (lf 9961448981879698046982) (lf 3260741) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11745419427) (lf 8265006121918684200988) (lf 11745419427) (lf 11745419427)) (node (lf 35738221944865) (lf 891811141637423112) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441198141484) (lf 1152999578522468364) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 10268893319) (lf 3539321) (lf 10268893319) (lf 10268893319)) (node (lf 16040468655) (lf 8855301938875533361192) (lf 16040468655) (lf 16040468655)) (node (lf 12175328519692063621130) (lf 792714906264010772) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16712114357) (lf 9445399576558056931342) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946329101) (lf 1144006673993547816) (lf 1946329101) (lf 1946329101)) (node (lf 93091568025198314593337380) (lf 8855464070661142249516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008923978503880856) (lf 1153018270220443696) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2105473) (lf 8781442893991406600212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8191201135623248773156) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 9371810764144247308312) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714830349899516968988) (lf 8412724220483030745172) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407143526599) (lf 8781343808202534502408) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 97317584773263) (lf 3375445) (lf 97317584773263) (lf 97317584773263)) (node (lf 3825541129) (lf 8855446047466539712540) (lf 3825541129) (lf 3825541129)) (node (lf 106115557105825) (lf 87968916439052) (lf 106115557105825) (lf 106115557105825)) (node (lf 139654084813030) (lf 891797393312530444) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 10330428900450345598984) (lf 900825483422728203) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737416622125) (lf 8855446054063609479208) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079569) (lf 806232304564568090) (lf 16175079569) (lf 16175079569)) (node (lf 13872528070710259515448) (lf 738668408778031118) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 34636831121423) (lf 864793392700719162) (lf 34636831121423) (lf 34636831121423)) (node (lf 93696104730989123072213014) (lf 8486511175887282241582) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8389402653) (lf 135802974158916) (lf 8389402653) (lf 8389402653)) (node (lf 70926889394241) (lf 9445804903823055896596) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 8781496952580097933360) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 7822131141761518780444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 9372063005305799114848) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121016361) (lf 9445471630853560107016) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161191059) (lf 3342687) (lf 14161191059) (lf 14161191059)) (node (lf 11678351522) (lf 7084306415907579953182) (lf 11678351522) (lf 11678351522)) (node (lf 811075) (lf 135804584968204) (lf 811075) (lf 811075)) (node (lf 141303419363505) (lf 999889283538255884) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393353) (lf 864774701003046936) (lf 12416393353) (lf 12416393353)) (node (lf 97318524493969) (lf 9298275998224501112872) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916693) (lf 87965494042656) (lf 14295916693) (lf 14295916693)) (node (lf 1024123) (lf 1071934784022282254) (lf 1024123) (lf 1024123))) (node (node (lf 105014166282383) (lf 1135024763506229334) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543157) (lf 9371846811632964010042) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 1153030368271532102) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303956250817) (lf 9445525683944693301274) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548869) (lf 3326217) (lf 6936768493214165762080) (lf 548869)) (node (lf 35736342749209) (lf 1144052853481914492) (lf 35736342749209) (lf 35736342749209)) (node (lf 11584834534455804051482) (lf 9298185939426093072448) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1843361) (lf 5460875831733246869512) (lf 1843361) (lf 1843361))) (node (node (lf 7379454313395251101828) (lf 3277117) (lf 9445804925813288452156) (lf 7379454313395251101828)) (node (lf 8412526040113757855876) (lf 8855211860285916020764) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575583) (lf 806232303356608520) (lf 12953575583) (lf 12953575583)) (node (lf 7449960547) (lf 9445732839631948070920) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230220957885309074) (lf 3359091) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1433647) (lf 8855464062964560855070) (lf 1433647) (lf 1433647)) (node (lf 4899528713) (lf 135799216046094) (lf 4899528713) (lf 4899528713)) (node (lf 1728691) (lf 1153030364848504844) (lf 1728691) (lf 1728691))) (node (node (lf 2214830107) (lf 1026907586123563038) (lf 2214830107) (lf 2214830107)) (node (lf 434227) (lf 8265006130714777223212) (lf 434227) (lf 434227)) (node (lf 16711868617) (lf 846773490995847216) (lf 16711868617) (lf 16711868617)) (node (lf 141304358985967) (lf 8781370836397368541204) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335443) (lf 3277077) (lf 8781541979780278698016) (lf 1335443)) (node (lf 106113677910161) (lf 7084324427007554584600) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860085) (lf 8486529204579442917448) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 666607516205088776) (lf 7852564549) (lf 7852564549))) (node (node (lf 81605370723245044522893318) (lf 3211591) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15503515783) (lf 9298023790048298139676) (lf 15503515783) (lf 15503515783)) (node (lf 70922862469153) (lf 999873892053663752) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129856897071) (lf 792714901499052044) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546503) (lf 3359103) (lf 10671546503) (lf 10671546503)) (node (lf 131404458762415) (lf 8412616109902717845544) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 81371846967316) (lf 7449862223) (lf 7449862223)) (node (lf 16443547861) (lf 8191048001141289992206) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638235) (lf 1008900884195442732) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916265447573) (lf 9150620983040286703660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867118911640) (lf 103366106054716) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70927023841345) (lf 8191201126827155750932) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1105927) (lf 3277089) (lf 999889283538518052) (lf 1105927)) (node (lf 10699552943005363372067) (lf 9150593950447406153752) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472891) (lf 9298239993616737894484) (lf 139101174472891) (lf 139101174472891)) (node (lf 1108016365720846502) (lf 6936696422425988169736) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715081) (lf 3424599) (lf 10805715081) (lf 10805715081)) (node (lf 101716705222821) (lf 8486529180390187106332) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 96760446189580) (lf 141300197695665) (lf 141300197695665)) (node (lf 1974385) (lf 738678302235164684) (lf 1974385) (lf 1974385))) (node (node (lf 88520954929289) (lf 1135017065582231563) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446959) (lf 8486529186987256873000) (lf 62126769446959) (lf 62126769446959)) (node (lf 102157552558725185994768402) (lf 84666959159322) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315284664) (lf 9445471634152094990350) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 1080969473349779520) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515671) (lf 9371954891426951331886) (lf 1515671) (lf 1515671)) (node (lf 1567320846489042972) (lf 135804584968260) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70926084087873) (lf 720660607338283034) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355901063) (lf 3326257) (lf 1071953475719954480) (lf 13355901063)) (node (lf 99517145063587) (lf 8855148809891132719132) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 9150666049822886068324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7584129065) (lf 8191147077034557440008) (lf 7584129065) (lf 7584129065))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 11953940559313576148996) (lf 140749501890572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 958547) (lf 96761587040268) (lf 958547) (lf 958547))) (node (node (lf 85232590831888008332066826) (lf 756690508969213980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751766697) (lf 7084333445201925619756) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 891811143248035872) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024117) (lf 9445624756539425865742) (lf 1024117) (lf 1024117))) (node (node (lf 122606218076311) (lf 1117015862554853472) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543145) (lf 8265042170506912530496) (lf 4362543145) (lf 4362543145)) (node (lf 123160269340830) (lf 1153043562411065438) (lf 123160269340830) (lf 123160269340830)) (node (lf 9482770506746634698944) (lf 999883785980379162) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 8781442900588476366880) (lf 548871)) (node (lf 53328528777241) (lf 8264843990133075312664) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 9372026958916594040896) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 6493893499862860808200) (lf 7181492323) (lf 7181492323))) (node (node (lf 106507) (lf 3375425) (lf 1071978764487606340) (lf 106507)) (node (lf 3154436131) (lf 8855220867485170778140) (lf 3154436131) (lf 3154436131)) (node (lf 17114325179) (lf 806241099449761800) (lf 17114325179) (lf 17114325179)) (node (lf 7181475885) (lf 720654007852449804) (lf 7181475885) (lf 7181475885))) (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (node (lf 61027123601455) (lf 8412490009113151242280) (lf 61027123601455) (lf 61027123601455)) (node (lf 13490512009) (lf 999877190588547086) (lf 13490512009) (lf 13490512009)) (node (lf 8389566565) (lf 5682263785514463297550) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378253) (lf 864783497096069160) (lf 1946378253) (lf 1946378253)) (node (lf 1482931) (lf 8412616112101741101100) (lf 1482931) (lf 1482931)) (node (lf 16711852233) (lf 96761587064880) (lf 16711852233) (lf 16711852233)) (node (lf 141304358756543) (lf 7305649324896429572116) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 6936768495413189017636) (lf 1409359877)) (node (lf 106113677893777) (lf 8855220865286147522584) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311925) (lf 8855473093253559795784) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369781412) (lf 9445399573259522048008) (lf 15369781412) (lf 15369781412))) (node (node (lf 96217938911367) (lf 3457353) (lf 96217938911367) (lf 96217938911367)) (node (lf 2751782921) (lf 9150485866255372320796) (lf 2751782921) (lf 2751782921)) (node (lf 106115691421857) (lf 1112519958971924488) (lf 106115691421857) (lf 106115691421857)) (node (lf 110621361578709332567834702) (lf 999880487445102604) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 12819226767) (lf 9298059825442386935848) (lf 12819226767) (lf 12819226767)) (node (lf 1974473) (lf 999897533499818004) (lf 1974473) (lf 1974473)) (node (lf 1040503) (lf 6493974567954688507918) (lf 1040503) (lf 1040503))) (node (node (lf 103364831715482) (lf 1135001673762045996) (lf 103364831715482) (lf 103364831715482)) (node (lf 134702859460757) (lf 7379562416274619760686) (lf 134702859460757) (lf 134702859460757)) (node (lf 745499) (lf 1071960072789655603) (lf 745499) (lf 745499)) (node (lf 70927023743073) (lf 999880487445495828) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 8781541981979301953572) (lf 4764803079)) (node (lf 1368227) (lf 9150666008041444212760) (lf 1368227) (lf 1368227)) (node (lf 103916399599773) (lf 9298185957018279116896) (lf 103916399599773) (lf 103916399599773)) (node (lf 7584145509) (lf 8781370829800298774536) (lf 7584145509) (lf 7584145509))) (node (node (lf 1204243) (lf 3244381) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 9150620974244193681436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545776) (lf 103358119960588) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8657969263) (lf 891800691847462924) (lf 8657969263) (lf 8657969263))) (node (node (lf 101715631349909) (lf 1080987063388209219) (lf 101715631349909) (lf 101715631349909)) (node (lf 11215908654132681343016) (lf 9371972902526925963304) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 117661972979858) (lf 1071955127940530202) (lf 117661972979858) (lf 117661972979858)) (node (lf 8523833451) (lf 8191147080333092323342) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572614550765582) (lf 1008916277358231624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1466519) (lf 8412580087702768582708) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 135805658841156) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002361) (lf 6493992588950267789338) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 40134926082057) (lf 3506485) (lf 9445624775231123537968) (lf 40134926082057)) (node (lf 99517413531813) (lf 6420223628153316507676) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 9298276037806919712880) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121098313) (lf 7305757404690416893960) (lf 8121098313) (lf 8121098313))) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538393350157) (lf 7379562407478526738462) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768226848834) (lf 720654013691068430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2007267) (lf 1153018270220419084) (lf 2007267) (lf 2007267))) (node (node (lf 87421711769747) (lf 900805697045331996) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607917) (lf 8855220876281263800364) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038163) (lf 1071944679626792992) (lf 14967038163) (lf 14967038163)) (node (lf 140754468946164) (lf 5903651739295679725588) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 122606218043535) (lf 1080989264559079524) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526453) (lf 9150485886046581620800) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 639585914816921608) (lf 8657838175) (lf 8657838175)) (node (lf 3227907) (lf 8781541976481743814682) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 8191201133424225517600) (lf 548883)) (node (lf 10625756950164884652056) (lf 8264852997332330070040) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325083) (lf 8412670170690432434248) (lf 12819325083) (lf 12819325083)) (node (lf 126459139874978) (lf 8190993954647226564616) (lf 126459139874978) (lf 126459139874978))) (node (node (lf 1206988890263601156) (lf 3547567) (lf 9445732873716808532038) (lf 1206988890263601156)) (node (lf 11342766243) (lf 8855247889082935050268) (lf 11342766243) (lf 11342766243)) (node (lf 9371810785588751483038) (lf 74771354509320) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8389435437) (lf 78069889089548) (lf 8389435437) (lf 8389435437))) (node (node (lf 5838659603) (lf 3408249) (lf 5838659603) (lf 5838659603)) (node (lf 11142328850567594819598) (lf 8264925063722461151272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876623) (lf 720657307662549012) (lf 876623) (lf 876623)) (node (lf 7852433461) (lf 666610814739972110) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477261) (lf 1035920282936459304) (lf 33537319477261) (lf 33537319477261)) (node (lf 1482805) (lf 8486511174787770613804) (lf 1482805) (lf 1482805)) (node (lf 15101141145) (lf 891811144321777712) (lf 15101141145) (lf 15101141145)) (node (lf 9445881521099734106302) (lf 6936768486617095995412) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483134469) (lf 3293467) (lf 8781442902787499622436) (lf 2483134469)) (node (lf 8264866511433774596240) (lf 8855247886883911794712) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810909) (lf 9298239987019668127816) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 6936669400828223897608) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988614) (lf 3260747) (lf 95668115988614) (lf 95668115988614)) (node (lf 2751766537) (lf 9298113862040845713436) (lf 2751766537) (lf 2751766537)) (node (lf 141300197744801) (lf 98416222961676) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203907735783) (lf 738675003700232204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31337759285257) (lf 85771571191836) (lf 31337759285257) (lf 31337759285257)) (node (lf 131404458745999) (lf 9298113868637915480104) (lf 131404458745999) (lf 131404458745999)) (node (lf 1974417) (lf 1112519959777230868) (lf 1974417) (lf 1974417)) (node (lf 2089207) (lf 8781370833098833657870) (lf 2089207) (lf 2089207))) (node (node (lf 18144022454287) (lf 1026916382216585262) (lf 18144022454287) (lf 18144022454287)) (node (lf 9002857885867424759956) (lf 8486403089496225153070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389353557) (lf 1153057306910392380) (lf 8389353557) (lf 8389353557)) (node (lf 70926889590881) (lf 8781541973183208931348) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 9445804912619148918820) (lf 4765048839)) (node (lf 29140078370853) (lf 9372080980121890029592) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138589) (lf 9150666047623862812768) (lf 106115557138589) (lf 106115557138589)) (node (lf 8121098343) (lf 738665110243147784) (lf 8121098343) (lf 8121098343))) (node (node (lf 5570256915) (lf 3162463) (lf 5570256915) (lf 5570256915)) (node (lf 828759099802173576) (lf 9298275991627431346204) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602263833815416992) (lf 16576446476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 925745) (lf 792723697592205324) (lf 925745) (lf 925745))) (node (node (lf 12416393365) (lf 702645114417414168) (lf 12416393365) (lf 12416393365)) (node (lf 11216124835161333661736) (lf 9371981909726180720680) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7852433477) (lf 806241101060374560) (lf 7852433477) (lf 7852433477)) (node (lf 16980598971) (lf 8781496933888400261134) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014166282395) (lf 1135017066924834888) (lf 105014166282395) (lf 105014166282395)) (node (lf 1368215) (lf 8855446060660679245876) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 140754065293380) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224751857) (lf 792718201376342042) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 999902477678051388) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 8264898035527627112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 12013461572) (lf 4362592287) (lf 4362592287)) (node (lf 13282196226605658701896) (lf 891787497708224520) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 99516339626131) (lf 3162479) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 8265042151815214858270) (lf 4094009381) (lf 4094009381)) (node (lf 127008023060679) (lf 806241099852414990) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023651) (lf 1071960072789655564) (lf 2023651) (lf 2023651))) (node (node (lf 86871888846994) (lf 1080949682140479516) (lf 86871888846994) (lf 86871888846994)) (node (lf 132503030800529) (lf 8264952087519248678956) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430036119) (lf 1153019921635999776) (lf 14430036119) (lf 14430036119)) (node (lf 139105000128700) (lf 8191048004439824875540) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 8191210140627843104918) (lf 1080990364070707302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526441) (lf 9298113881832055013440) (lf 12953526441) (lf 12953526441)) (node (lf 1585337444088922144) (lf 738665108095467528) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3514795) (lf 9445804907121590779930) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 8191093047033168429088) (lf 90117)) (node (lf 18144022470681) (lf 1144046256412147824) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622809) (lf 9150593972437638709312) (lf 16711622809) (lf 16711622809)) (node (lf 15101321377) (lf 999873890375270408) (lf 15101321377) (lf 15101321377))) (node (node (lf 92919001391241) (lf 3391803) (lf 9445624781828193304636) (lf 92919001391241)) (node (lf 8412490009117514285188) (lf 9297915703657241051164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 135798812934152) (lf 8523341871) (lf 8523341871)) (node (lf 909419) (lf 8781541966586139164680) (lf 909419) (lf 909419))) (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 8412724190796216795166) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 78069889392654) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 140746078846988) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 864777999537930270) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855301943827497287824) (lf 8412553061706957799468) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150809) (lf 98417297096740) (lf 14430150809) (lf 14430150809)) (node (lf 115457138711704186634747966) (lf 720657308803399700) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335429) (lf 3490067) (lf 1071944679626932256) (lf 1335429)) (node (lf 106113677910173) (lf 8412471985918548705304) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026797) (lf 9150593976835685220424) (lf 35738222026797) (lf 35738222026797)) (node (lf 827461) (lf 6051198663690790535176) (lf 827461) (lf 827461))) (node (node (lf 9961593097067773902854) (lf 3293509) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15503515811) (lf 8412580074508629049372) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567473) (lf 1112497968739041288) (lf 70922862567473) (lf 70922862567473)) (node (lf 1639378441600794668) (lf 693635708220506124) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 14429659287) (lf 3187075) (lf 14429659287) (lf 14429659287)) (node (lf 97318524477583) (lf 9298023796645367906344) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1112485874916261908) (lf 6375989319) (lf 6375989319)) (node (lf 16980549861) (lf 5903651735997144842254) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878293) (lf 837764098355052588) (lf 4093878293) (lf 4093878293)) (node (lf 93091568025198314593337364) (lf 9150611975841031946284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867253227672) (lf 1153019922709741616) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023841401) (lf 9445525680646158417940) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8781496945983028166692) (lf 10000343173)) (node (lf 1335331) (lf 8855337958876459368472) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 8855446078252865290324) (lf 106115557187765) (lf 106115557187765)) (node (lf 127008828350631) (lf 9445426594857286320136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715087) (lf 3391829) (lf 10805715087) (lf 10805715087)) (node (lf 97318121824421) (lf 9150593952646429409308) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728433) (lf 135800423710732) (lf 141300197728433) (lf 141300197728433)) (node (lf 131957436235950) (lf 999883785980035084) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 88520954929301) (lf 1008916274136809483) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688749) (lf 9150593959243499175976) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429357200) (lf 1112477079225761818) (lf 131956429357200) (lf 131956429357200)) (node (lf 17249018101) (lf 7305649321597894688782) (lf 17249018101) (lf 17249018101))) (node (node (lf 52229017165839) (lf 900825488254632000) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515699) (lf 8855446057362144362542) (lf 1515699) (lf 1515699)) (node (lf 8389304349) (lf 122052099473459) (lf 8389304349) (lf 8389304349)) (node (lf 70926621089889) (lf 6051252716781923729434) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 9445579739234849751088) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 7895918118056491204636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103915996946589) (lf 9372081019704308629600) (lf 103915996946589) (lf 103915996946589)) (node (lf 6912811049) (lf 6936768480020026228744) (lf 6912811049) (lf 6912811049))) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 12483674284) (lf 8264898036627138740254) (lf 12483674284) (lf 12483674284)) (node (lf 55531042054213) (lf 130849266098188) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194289) (lf 1071946878649925644) (lf 16175194289) (lf 16175194289))) (node (node (lf 6789122479188201341064) (lf 1080947483117223960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 9372062974519473537064) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416725) (lf 98417028661280) (lf 16443416725) (lf 16443416725)) (node (lf 1056893) (lf 1152999578522910734) (lf 1056893) (lf 1056893))) (node (node (lf 122606352326799) (lf 1026943870007279712) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825639465) (lf 8412724206189379584058) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 1153030364848906310) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956119745) (lf 846761396904886298) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 792721499911225376) (lf 90119)) (node (lf 53328528793625) (lf 5829873772398985314328) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751533025091634) (lf 8855473088855513284672) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248821409) (lf 5682236760618164142088) (lf 17248821409) (lf 17248821409))) (node (node (lf 7379454317793297612932) (lf 3309885) (lf 999907975236206660) (lf 7379454317793297612932)) (node (lf 1368103) (lf 6641611578635998052380) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 1112477078017802248) (lf 17114341567) (lf 17114341567)) (node (lf 8389533803) (lf 9445804897225986129928) (lf 8389533803) (lf 8389533803))) (node (node (lf 7822230218758660702340) (lf 3391859) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941189316623) (lf 6420241649148895789096) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899512329) (lf 891811142040076302) (lf 4899512329) (lf 4899512329)) (node (lf 9224480056518695862450) (lf 1071978764487606284) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944730714125) (lf 1080950781652107294) (lf 15944730714125) (lf 15944730714125)) (node (lf 483379) (lf 8412580083304722071596) (lf 483379) (lf 483379)) (node (lf 16711868569) (lf 846775148047990832) (lf 16711868569) (lf 16711868569)) (node (lf 141304358985951) (lf 9445453623052120358932) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 89070240841860) (lf 3375385) (lf 9445624766435030515744) (lf 89070240841860)) (node (lf 123708011454623) (lf 8412490000317058220056) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064438813) (lf 8855464086054305038408) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 7305577260705321746440) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3227975) (lf 87420906365063) (lf 87420906365063)) (node (lf 8486285992611741450374) (lf 9371810766343270563868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96716463925156082222497824) (lf 1112511162878771208) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 69826438324271) (lf 846758097832804364) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 131403519221903) (lf 8486403086197690269736) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989263) (lf 135799618699284) (lf 6375989263) (lf 6375989263)) (node (lf 16443547829) (lf 8781343811501069385742) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186389) (lf 1026915282704957484) (lf 103914386186389) (lf 103914386186389)) (node (lf 101716973625493) (lf 9150666019036560490540) (lf 101716973625493) (lf 101716973625493)) (node (lf 778331) (lf 891816092325429308) (lf 778331) (lf 778331)) (node (lf 70927023808625) (lf 8781496937186935144468) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1006706695) (lf 3391779) (lf 1071946878650187812) (lf 1006706695)) (node (lf 11208532131) (lf 9298167903037351002136) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 9372026969911710318676) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108012517094375590) (lf 720650711733633032) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456905) (lf 3490135) (lf 11879456905) (lf 11879456905)) (node (lf 97318121808009) (lf 8855464061865049227292) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695649) (lf 98418102239244) (lf 141300197695649) (lf 141300197695649)) (node (lf 925807) (lf 792721498568917004) (lf 925807) (lf 925807))) (node (node (lf 10805780631) (lf 1144024264971190283) (lf 10805780631) (lf 10805780631)) (node (lf 35737416605737) (lf 8855464068462118993960) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 98416626008090) (lf 14430150867) (lf 14430150867)) (node (lf 8523849851) (lf 6936768483318561112078) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882882575) (lf 1116998270368809024) (lf 52228882882575) (lf 52228882882575)) (node (lf 2023609) (lf 9150666020136072118318) (lf 2023609) (lf 2023609)) (node (lf 1567320846086340636) (lf 130849266237491) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 116061638510497148659695712) (lf 7305631313796454940698) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 1153018270220582960) (lf 13356032135)) (node (lf 125905424130211) (lf 9297870667660967264284) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 9298240002412830916708) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121000009) (lf 8781442887394336833544) (lf 8121000009) (lf 8121000009))) (node (node (lf 29139004497941) (lf 3309929) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538393350181) (lf 7084333437505344225310) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953940565910645915652) (lf 140754065293324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111830139851395718072385586) (lf 891809487940616204) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 774704907478728732) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97318390276241) (lf 7379481350381815316524) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856248672278) (lf 1112497970349654048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024061) (lf 8781650056275731136526) (lf 1024061) (lf 1024061))) (node (node (lf 105014032031887) (lf 1135030261064368224) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543129) (lf 8412616123096857378880) (lf 4362543129) (lf 4362543129)) (node (lf 139653010940062) (lf 1153057309192093790) (lf 139653010940062) (lf 139653010940062)) (node (lf 9482770504547611443392) (lf 1071941381092048922) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 9445525687243228184608) (lf 155659)) (node (lf 53330676293661) (lf 8855139800492854706200) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685107355) (lf 9298276011418640646208) (lf 12685107355) (lf 12685107355)) (node (lf 6913024035) (lf 6936615357632695353352) (lf 6913024035) (lf 6913024035))) (node (node (lf 122891) (lf 3408193) (lf 1153043558988234820) (lf 122891)) (node (lf 6912532515) (lf 9150368772665060474908) (lf 6912532515) (lf 6912532515)) (node (lf 12819226783) (lf 1112485874110955528) (lf 12819226783) (lf 12819226783)) (node (lf 8389484589) (lf 738668406630367244) (lf 8389484589) (lf 8389484589))) (node (node (lf 2080579607) (lf 3539315) (lf 2080579607) (lf 2080579607)) (node (lf 61026184060943) (lf 8855211866882985787432) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 1071955127135223822) (lf 13490512009) (lf 13490512009)) (node (lf 8389566549) (lf 5903624714399380570126) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093878299) (lf 900812294115098664) (lf 4093878299) (lf 4093878299)) (node (lf 1532083) (lf 8855337969871575646252) (lf 1532083) (lf 1532083)) (node (lf 14295834777) (lf 98418102403120) (lf 14295834777) (lf 14295834777)) (node (lf 140204578824415) (lf 8191093040436098662420) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483101701) (lf 3162395) (lf 792723698934480932) (lf 2483101701)) (node (lf 123708011454621) (lf 9150368770466037219352) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311917) (lf 9150620998433449492552) (lf 68723839311917) (lf 68723839311917)) (node (lf 134155788370084) (lf 5903651732698609958920) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 86871083442310) (lf 3162443) (lf 86871083442310) (lf 86871083442310)) (node (lf 26940786647049) (lf 9371846795140289593372) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 1153019920025387016) (lf 141300197744829) (lf 141300197744829)) (node (lf 110621361578709332567834670) (lf 1071938082556772364) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13745439023113) (lf 3178881) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 9371846801737359360040) (lf 16040583343) (lf 16040583343)) (node (lf 1646737) (lf 1071938082557026324) (lf 1646737) (lf 1646737)) (node (lf 974951) (lf 6936696425724523053070) (lf 974951) (lf 974951))) (node (node (lf 103364630364308) (lf 1144008873016803372) (lf 103364630364308) (lf 103364630364308)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 1071960077420576828) (lf 6376087579) (lf 6376087579)) (node (lf 70927023743041) (lf 1071938082557165588) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 9445624768634053771300) (lf 1543626759)) (node (lf 15235080355) (lf 9298239960631389061144) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021037) (lf 9371972933313251541088) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121016421) (lf 9445453616455050592264) (lf 8121016421) (lf 8121016421))) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (node (lf 828759099802173604) (lf 9298194926834138529820) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9445602264933595545760) (lf 103366105989132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584210993) (lf 999887084514967564) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805780629) (lf 1135030259721961539) (lf 10805780629) (lf 10805780629)) (node (lf 11216124826914795126824) (lf 8855473075661373751336) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1744981) (lf 1112519960179884058) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 8781442890692871716878) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572064459407374) (lf 1026930675867746376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564839) (lf 9298023803242437673012) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 140746078847027) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002305) (lf 738675005847797786) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740061028098481635332) (lf 3522869) (lf 8781650074967428808752) (lf 9740061028098481635332)) (node (lf 95119098552453) (lf 7084306414808068325404) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808193998979228) (lf 9372063014101892137072) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121098281) (lf 8191201120230085984264) (lf 8121098281) (lf 8121098281))) (node (node (lf 83418980840616371454885892) (lf 3260781) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094042157) (lf 8265006123018195828766) (lf 4094042157) (lf 4094042157)) (node (lf 98530627489893313900199942) (lf 1112477078420455438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007251) (lf 103358656905228) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 1008892088102420508) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030833297) (lf 9150368781461153497132) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134471) (lf 1071955128343183392) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609606975676) (lf 6493947549655459119124) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122608365592719) (lf 1117018061578109028) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622761) (lf 9298059838636526469184) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 666607512983797768) (lf 6510338081) (lf 6510338081)) (node (lf 3252619) (lf 9445624763136495632410) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 8781496943784004911136) (lf 548899)) (node (lf 10625756967207516225564) (lf 8855148807692109463576) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845856923) (lf 9371900862525073948744) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 8781289765007005958152) (lf 1876069) (lf 1876069))) (node (node (lf 1206988891270258698) (lf 3178821) (lf 9445804931310846591046) (lf 1206988891270258698)) (node (lf 11745435815) (lf 7822257242551085383708) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 98415418048520) (lf 1581121) (lf 1581121)) (node (lf 1639378441600843876) (lf 891790796242665484) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 5838725143) (lf 3424633) (lf 5838725143) (lf 5838725143)) (node (lf 11879702695) (lf 8855220874082240544808) (lf 11879702695) (lf 11879702695)) (node (lf 745539) (lf 720657312225951764) (lf 745539) (lf 745539)) (node (lf 16980582645) (lf 7305577264003856629774) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830093) (lf 1080956279210246184) (lf 2214830093) (lf 2214830093)) (node (lf 33538930286629) (lf 8855446056262632734764) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950489) (lf 1112511165563125808) (lf 16711950489) (lf 16711950489)) (node (lf 9445881521099733975230) (lf 792714902841458708) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630618117) (lf 3326235) (lf 9445525689442251440164) (lf 4630618117)) (node (lf 8265006124671624773784) (lf 8265006119719660945432) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570745373) (lf 9372026963314640552008) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913024071) (lf 693629113969360904) (lf 6913024071) (lf 6913024071))) (node (node (lf 88520417992841) (lf 3293515) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339370061833) (lf 8265105201110486532124) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171377) (lf 98416625664012) (lf 106115557171377) (lf 106115557171377)) (node (lf 132507192058031) (lf 792718200033984524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31338296188937) (lf 123154966773827) (lf 31338296188937) (lf 31338296188937)) (node (lf 8781505959783715618958) (lf 8855401018067335692328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079625) (lf 1153002877057654804) (lf 16175079625) (lf 16175079625)) (node (lf 2023655) (lf 9445453619753585475598) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 1080959577745129518) (lf 52229017165851) (lf 52229017165851)) (node (lf 9002839869819446395028) (lf 8855337970971087274030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389353501) (lf 108856349327411) (lf 8389353501) (lf 8389353501)) (node (lf 70926889590849) (lf 9445624759837960749076) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3440943) (lf 846773491532791856) (lf 9597689991)) (node (lf 55528357437477) (lf 6198817663272125448220) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472885) (lf 9298240000213807661152) (lf 139101174472885) (lf 139101174472885)) (node (lf 7584145481) (lf 7305649318299359805448) (lf 7584145481) (lf 7584145481))) (node (node (lf 82814444134824463330082835) (lf 3211615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 828759099802157192) (lf 9372062967922403770396) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 565315) (lf 108863664209932) (lf 565315) (lf 565315)) (node (lf 8657969201) (lf 846766893925957644) (lf 8657969201) (lf 8657969201))) (node (node (lf 101715631349897) (lf 756688309945958424) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526737) (lf 9150666016837537234984) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704818709) (lf 1112485875721568288) (lf 5704818709) (lf 5704818709)) (node (lf 17114816699) (lf 9445579720543152078862) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326811) (lf 1144024266179592264) (lf 122606352326811) (lf 122606352326811)) (node (lf 2023591) (lf 9298185932829023305780) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664186958) (lf 999907980940656710) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224751809) (lf 7305703371390492999706) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9740205152083657170950) (lf 3473719) (lf 1071960072789721148) (lf 9740205152083657170950)) (node (lf 125905692565637) (lf 8412471988117571960860) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523358271) (lf 135805658841139) (lf 8523358271) (lf 8523358271)) (node (lf 13282196226605658701864) (lf 999873890375729160) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 117108525670547) (lf 3211631) (lf 117108525670547) (lf 117108525670547)) (node (lf 3020201997) (lf 8412616104405159706654) (lf 3020201997) (lf 3020201997)) (node (lf 126458200129735) (lf 1112485874513608718) (lf 126458200129735) (lf 126458200129735)) (node (lf 2023635) (lf 1153024867290284044) (lf 2023635) (lf 2023635))) (node (node (lf 102265185861787) (lf 1116978479159509020) (lf 102265185861787) (lf 102265185861787)) (node (lf 7084346957107568115856) (lf 8412526040109193527340) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9076798001593970114710) (lf 1153057305031344160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754468896956) (lf 8781343814799604269076) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 8191210140627843104910) (lf 1117019161089736806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526425) (lf 9371900858127027437632) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 792708304429219848) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 6493992592248802672672) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 8781388857392947822624) (lf 155653)) (node (lf 35736342749213) (lf 1135043455203901560) (lf 35736342749213) (lf 35736342749213)) (node (lf 9150449853405299277976) (lf 9298167925027583557696) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490593) (lf 1071931485486940168) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 6198790635083801870468) (lf 3440955) (lf 8781650081564498575420) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 6420241642551826022428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575611) (lf 806222407751811080) (lf 12953575611) (lf 12953575611)) (node (lf 876643) (lf 9445624753240890982408) (lf 876643) (lf 876643))) (node (node (lf 6641530511650192507012) (lf 3342703) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915728511141) (lf 8855446048566051340318) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899528773) (lf 98415820701710) (lf 4899528773) (lf 4899528773)) (node (lf 1859795) (lf 999907975236206604) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 900806796556959774) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827363070096) (lf 9297996777246626889772) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711950551) (lf 135800692441124) (lf 16711950551) (lf 16711950551)) (node (lf 115457138711704186634616894) (lf 7305631310497920057364) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1204359) (lf 3178773) (lf 1153009474127560736) (lf 1204359)) (node (lf 88521357598865) (lf 9150341748868272947224) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311931) (lf 9298167929425630068808) (lf 68723839311931) (lf 68723839311931)) (node (lf 827429) (lf 6493920521460625080328) (lf 827429) (lf 827429))) (node (node (lf 9961593105863866925062) (lf 3342661) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745419399) (lf 8855301932278463594524) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567457) (lf 999873890375589896) (lf 70922862567457) (lf 70922862567457)) (node (lf 1957999) (lf 720657306387382284) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (node (lf 131403519221927) (lf 9371810772940340330536) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 81368424275988) (lf 7449731143) (lf 7449731143)) (node (lf 16980549845) (lf 6493947546356924235790) (lf 16980549845) (lf 16980549845))) (node (node (lf 4093878285) (lf 864785696119324716) (lf 4093878285) (lf 4093878285)) (node (lf 93091568007182266614972436) (lf 9298185928430976794668) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117010369560772760) (lf 1153018270221000752) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023841393) (lf 846758098370002964) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 9445579732637779984420) (lf 11074084997)) (node (lf 2617548835) (lf 9371846792941266337816) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 9298167936022699835476) (lf 106115557187757) (lf 106115557187757)) (node (lf 131407143297191) (lf 6051252706886319079432) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456911) (lf 3359063) (lf 11879456911) (lf 11879456911)) (node (lf 92919941079177) (lf 9298167905236374257692) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728417) (lf 98417296834572) (lf 141300197728417) (lf 141300197728417)) (node (lf 139654084812974) (lf 1071941381091704844) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 84122774184073) (lf 1008916274136809539) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 9298167911833444024360) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 806241100657721370) (lf 5839167571) (lf 5839167571)) (node (lf 16712114361) (lf 8191093037137563779086) (lf 16712114361) (lf 16712114361))) (node (node (lf 52231030448159) (lf 1008911879311720512) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564857) (lf 9150593962542034059310) (lf 1564857) (lf 1564857)) (node (lf 1567320846489043028) (lf 122057803939908) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 70926621089857) (lf 6493974574551758274586) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208351879) (lf 3260721) (lf 891809487940780080) (lf 11208351879)) (node (lf 88255274414894044227608580) (lf 8264852999531353325596) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971885) (lf 8855473108646722584676) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121098341) (lf 792708305771692040) (lf 8121098341) (lf 8121098341))) (node (node (lf 14161240211) (lf 3440993) (lf 14161240211) (lf 14161240211)) (node (lf 12483657890) (lf 8855193846986918133790) (lf 12483657890) (lf 12483657890)) (node (lf 11953940565910847266882) (lf 130853897093132) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 17248952497) (lf 1153011673150554124) (lf 17248952497) (lf 17248952497))) (node (node (lf 1269787) (lf 1116976280136253464) (lf 1269787) (lf 1269787)) (node (lf 106114751783057) (lf 9372080988917983051816) (lf 106114751783057) (lf 106114751783057)) (node (lf 134154714497172) (lf 87968916733984) (lf 134154714497172) (lf 134154714497172)) (node (lf 8658067517) (lf 8191246159524894654478) (lf 8658067517) (lf 8658067517))) (node (node (lf 122608365609119) (lf 1035951069262037088) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825639449) (lf 8855446063959214129210) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 1071978764487606323) (lf 140202699579551) (lf 140202699579551)) (node (lf 9482770506747171700960) (lf 9445579727140221845530) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 155655) (lf 3195149) (lf 7305703374689027883040) (lf 155655)) (node (lf 53330676293663) (lf 6198808653873847435288) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104750433446281242) (lf 9150666030031676768320) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248821409) (lf 5903597689503081414664) (lf 17248821409) (lf 17248821409))) (node (node (lf 7379454317793767399558) (lf 3326269) (lf 1071965570347876420) (lf 7379454317793767399558)) (node (lf 3154452519) (lf 7084333436405832597532) (lf 3154452519) (lf 3154452519)) (node (lf 12819325103) (lf 806234502379896840) (lf 12819325103) (lf 12819325103)) (node (lf 7584178221) (lf 666610811518697484) (lf 7584178221) (lf 7584178221))) (node (node (lf 7822230220957683957892) (lf 3424627) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61026184060967) (lf 7084324435803647606824) (lf 61026184060967) (lf 61026184060967)) (node (lf 1477220814650114056) (lf 999877188910473230) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8389599349) (lf 1153043558988234764) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378261) (lf 774711504548495400) (lf 1946378261) (lf 1946378261)) (node (lf 417827) (lf 8855301941074556616748) (lf 417827) (lf 417827)) (node (lf 15101239497) (lf 846773494955343920) (lf 15101239497) (lf 15101239497)) (node (lf 141304358887647) (lf 6493992585651732906004) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3408153) (lf 8781650066171335786528) (lf 1089541)) (node (lf 88521223381137) (lf 8855211858086892765208) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723570860077) (lf 9150611991234194735176) (lf 68723570860077) (lf 68723570860077)) (node (lf 16376439010) (lf 8191020976244990836744) (lf 16376439010) (lf 16376439010))) (node (node (lf 96216999387271) (lf 3293511) (lf 96216999387271) (lf 96216999387271)) (node (lf 1384489) (lf 8412616103305648078876) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 1071931485487259656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826438291503) (lf 81368424022028) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642887) (lf 3408255) (lf 14429642887) (lf 14429642887)) (node (lf 11745419407) (lf 8855337967672552390696) (lf 11745419407) (lf 11745419407)) (node (lf 7449731087) (lf 891811142442729492) (lf 7449731087) (lf 7449731087)) (node (lf 16443416757) (lf 9445426598155821203470) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914654638229) (lf 1080958478233501740) (lf 103914654638229) (lf 103914654638229)) (node (lf 103915996881045) (lf 8264952088618760306734) (lf 103915996881045) (lf 103915996881045)) (node (lf 745555) (lf 999902483382517820) (lf 745555) (lf 745555)) (node (lf 70927023808609) (lf 9445579723841686962196) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1543577607) (lf 3457315) (lf 1153011673150816292) (lf 1543577607)) (node (lf 1351843) (lf 9371954879332323426328) (lf 1351843) (lf 1351843)) (node (lf 103916399665309) (lf 9372081013107238862932) (lf 103916399665309) (lf 103916399665309)) (node (lf 1108016365720617126) (lf 7305631303900850290696) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879587985) (lf 3178845) (lf 11879587985) (lf 11879587985)) (node (lf 101716168319113) (lf 9150611967044938924060) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197630113) (lf 96765009592332) (lf 141300197630113) (lf 141300197630113)) (node (lf 8657969263) (lf 846764694902669324) (lf 8657969263) (lf 8657969263))) (node (node (lf 10268893321) (lf 1144024264971190339) (lf 10268893321) (lf 10268893321)) (node (lf 62126769446957) (lf 9150611973642008690728) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 84670381850650) (lf 14295916691) (lf 14295916691)) (node (lf 8389615723) (lf 792711604306575374) (lf 8389615723) (lf 8389615723))) (node (node (lf 52231030431759) (lf 1135012668878323776) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564851) (lf 7084387492795500675124) (lf 1564851) (lf 1564851)) (node (lf 1567320846488993820) (lf 130853897093188) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 116061638510497148122693696) (lf 8781370839695903424538) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1122313) (lf 3391797) (lf 8191246178216592326704) (lf 1122313)) (node (lf 125905692565667) (lf 9371657643955939688476) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697948) (lf 9298276031209849946212) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8120999977) (lf 9445525674049088651272) (lf 8120999977) (lf 8120999977))) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941055082509) (lf 8855220868584682405918) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 693632411363393550) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 999895880608120844) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957988797898440714) (lf 783712106733486108) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132503030833321) (lf 8264925065921484406828) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419007622332438) (lf 999897534305124384) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224768189) (lf 9445732842930482954254) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606218076303) (lf 1144037460319125600) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120705081) (lf 8486403099391829803072) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621446814) (lf 1153052358504087662) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9482761497348356702400) (lf 1153006175592677402) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286731) (lf 3326221) (lf 846764695439769632) (lf 286731)) (node (lf 53330676293657) (lf 6198817661073102192664) (lf 53330676293657) (lf 53330676293657)) (node (lf 16845873339) (lf 9372062987713613070400) (lf 16845873339) (lf 16845873339)) (node (lf 15504023779) (lf 639585918440816648) (lf 15504023779) (lf 15504023779))) (node (node (lf 221195) (lf 3440961) (lf 1153052355081388100) (lf 221195)) (node (lf 3154436103) (lf 9371729701549977747484) (lf 3154436103) (lf 3154436103)) (node (lf 17114325167) (lf 846775145363636232) (lf 17114325167) (lf 17114325167)) (node (lf 8389533797) (lf 792711602964119564) (lf 8389533797) (lf 8389533797))) (node (node (lf 1677910023) (lf 3252619) (lf 1677910023) (lf 1677910023)) (node (lf 11142112670088899641358) (lf 9150359772062875484200) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1646729) (lf 1112519959374577678) (lf 1646729) (lf 1646729)) (node (lf 8389566517) (lf 6493920524759159963662) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888187405) (lf 1008898685172187176) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466531) (lf 9371846803936382615596) (lf 1466531) (lf 1466531)) (node (lf 16711852185) (lf 96765009756208) (lf 16711852185) (lf 16711852185)) (node (lf 140203773386943) (lf 8781388850795878055956) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630585349) (lf 3195163) (lf 7305703376888051138596) (lf 4630585349)) (node (lf 106113677861009) (lf 9371729699350954491928) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311901) (lf 9371981927318366765128) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155788370084) (lf 6051225685288554807304) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 95667176464518) (lf 3195211) (lf 95667176464518) (lf 95667176464518)) (node (lf 3288670245) (lf 8412670146501176623132) (lf 3288670245) (lf 3288670245)) (node (lf 106115691323553) (lf 98415820259340) (lf 106115691323553) (lf 106115691323553)) (node (lf 110620845065368920025317422) (lf 1153002877057400844) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768329) (lf 3277185) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452239) (lf 8265096200508301541416) (lf 16040452239) (lf 16040452239)) (node (lf 1974497) (lf 1071955127537877012) (lf 1974497) (lf 1974497)) (node (lf 974935) (lf 720654010268516366) (lf 974935) (lf 974935))) (node (node (lf 103364831715476) (lf 864786795630952494) (lf 103364831715476) (lf 103364831715476)) (node (lf 6936804533563976614036) (lf 8265042160611307880494) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389402715) (lf 1112519962461585468) (lf 8389402715) (lf 8389402715)) (node (lf 70927023611969) (lf 1153002877057794068) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 8781650068370359042084) (lf 4764852231)) (node (lf 1859747) (lf 9372026936926361485336) (lf 1859747) (lf 1859747)) (node (lf 139100906021021) (lf 8855473106447699329120) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040457) (lf 6493992579054663139336) (lf 6913040457) (lf 6913040457))) (node (node (lf 1812111379) (lf 3293533) (lf 1812111379) (lf 1812111379)) (node (lf 792726454291169416) (lf 9150666010240467468316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9445602264933595480224) (lf 103362079457292) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70926084202545) (lf 1071944679626637324) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715094446217) (lf 1144037459110920203) (lf 101715094446217) (lf 101715094446217)) (node (lf 11216124835161333678124) (lf 9150620980841263448104) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5704933445) (lf 1153057304628690970) (lf 5704933445) (lf 5704933445)) (node (lf 8255266875) (lf 9445525677347623534606) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357615255) (lf 1035937875122503752) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564823) (lf 8855337974269622157364) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 140749501890628) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358969585) (lf 9445471640749164757018) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740205143286557491204) (lf 3359031) (lf 9445732861622180626480) (lf 9740205143286557491204)) (node (lf 125905692598437) (lf 7379454319987958022172) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 9372081028500401651824) (lf 4362592315) (lf 4362592315)) (node (lf 7583899689) (lf 8781496930589865377800) (lf 7583899689) (lf 7583899689))) (node (node (lf 83418980840616371656237060) (lf 3309933) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288702989) (lf 8855301933377975222302) (lf 3288702989) (lf 3288702989)) (node (lf 98531217785703672605851654) (lf 738668407637180430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 891816085010481164) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 1026906486611935260) (lf 102815008776339) (lf 102815008776339)) (node (lf 106114751733905) (lf 6862999537914772619308) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038151) (lf 1071944680231256096) (lf 14967038151) (lf 14967038151)) (node (lf 1153060609606975676) (lf 693635711039127572) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7010483411371519295630) (lf 1135032460087623780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622745) (lf 9371846814931498893376) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329633) (lf 693629111150673928) (lf 70925010329633) (lf 70925010329633)) (node (lf 3318163) (lf 8781650062872800903194) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 9445579730438756728864) (lf 77978150488493595035746308)) (node (lf 10625756967207516209176) (lf 9150296712871999160344) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9224227824150620029082) (lf 9371909869724328706120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 9445372551661757775880) (lf 827491) (lf 827491))) (node (node (lf 9887652997285959254020) (lf 3195205) (lf 9445804944504986124382) (lf 9887652997285959254020)) (node (lf 11342766215) (lf 7379562406379015110684) (lf 11342766215) (lf 11342766215)) (node (lf 35738356162593) (lf 74774777200648) (lf 35738356162593) (lf 35738356162593)) (node (lf 1639371844128374828) (lf 999877188910170124) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 10268893331) (lf 3449251) (lf 10268893331) (lf 10268893331)) (node (lf 12819243183) (lf 8265006128515753967656) (lf 12819243183) (lf 12819243183)) (node (lf 876611) (lf 792714901700608020) (lf 876611) (lf 876611)) (node (lf 16712114405) (lf 8191020979543525720078) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093911069) (lf 1116985076229275688) (lf 4093911069) (lf 4093911069)) (node (lf 33538661720085) (lf 9150593961442522431532) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711753881) (lf 1071955129416925232) (lf 16711753881) (lf 16711753881)) (node (lf 9445881518900173848766) (lf 7305703368091958116372) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 846766894463025188) (lf 2483200005)) (node (lf 8265006124671624773776) (lf 8855301930079440338968) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899919622172) (lf 9298276015816687157320) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449927751) (lf 7305604282303086018568) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015049) (lf 3342667) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825606697) (lf 9371909845535072895004) (lf 3825606697) (lf 3825606697)) (node (lf 106115557171361) (lf 135800021008396) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203907735727) (lf 846761396367736844) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330428900450345598996) (lf 900805692213133323) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1450033) (lf 8412724196293774934056) (lf 1450033) (lf 1450033)) (node (lf 15101141137) (lf 1153002877058211860) (lf 15101141137) (lf 15101141137)) (node (lf 2023639) (lf 6493992582353198022670) (lf 2023639) (lf 2023639))) (node (node (lf 18144022421519) (lf 864790094165835828) (lf 18144022421519) (lf 18144022421519)) (node (lf 466967) (lf 9150485876150976970798) (lf 466967) (lf 466967)) (node (lf 8389402709) (lf 108863664209988) (lf 8389402709) (lf 8389402709)) (node (lf 70926889525345) (lf 8781650059574266019860) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 7305757426680649449520) (lf 10134560903)) (node (lf 55528894308389) (lf 7084261378811794538524) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 9372026976508780085344) (lf 106115557073053) (lf 106115557073053)) (node (lf 7584145449) (lf 8191093033839028895752) (lf 7584145449) (lf 7584145449))) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (node (lf 12550791341) (lf 9372080982320913285148) (lf 12550791341) (lf 12550791341)) (node (lf 581699) (lf 135802974158860) (lf 581699) (lf 581699)) (node (lf 8657969201) (lf 90164517175308) (lf 8657969201) (lf 8657969201))) (node (node (lf 10805780617) (lf 774702708455473176) (lf 10805780617) (lf 10805780617)) (node (lf 132503030849709) (lf 9298239969427482083368) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852433429) (lf 846775146974248992) (lf 7852433429) (lf 7852433429)) (node (lf 139654890217658) (lf 891790796243107854) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 88521357582479) (lf 1008922874427998292) (lf 88521357582479) (lf 88521357582479)) (node (lf 9076653869361316282518) (lf 9298023806540972556346) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105784551419033653416149022) (lf 1071965570347876403) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224686305) (lf 8191147086930162090010) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9740205152083657170948) (lf 3506487) (lf 1153024867290349628) (lf 9740205152083657170948)) (node (lf 125906229436549) (lf 8486258964412544385052) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341791) (lf 74770213339144) (lf 4228341791) (lf 4228341791)) (node (lf 13282160192310947151912) (lf 1071931485487398920) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 86321931657349) (lf 3244399) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094009357) (lf 8855337962174994251806) (lf 4094009357) (lf 4094009357)) (node (lf 117661167575174) (lf 846754799298174990) (lf 117661167575174) (lf 117661167575174)) (node (lf 2023603) (lf 108856349327372) (lf 2023603) (lf 2023603))) (node (node (lf 102265051635858) (lf 1134992877669023772) (lf 102265051635858) (lf 102265051635858)) (node (lf 8855301943827497320616) (lf 8855247897879028072492) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255893) (lf 806241101328810020) (lf 15101255893) (lf 15101255893)) (node (lf 2089087) (lf 6051252713483388846100) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 1135033559599251558) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711688377) (lf 8855401031261475225664) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 846751500762972168) (lf 17248821471) (lf 17248821471)) (node (lf 3383707) (lf 6936714450018637217824) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 9445471644047699640352) (lf 286725)) (node (lf 53328528793629) (lf 1144050654458658936) (lf 53328528793629) (lf 53328528793629)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 2105569) (lf 1152996279987568648) (lf 2105569) (lf 2105569))) (node (node (lf 7379382255801213173892) (lf 3522875) (lf 9445732868219250393148) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 8412490002516081475612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 806229004821676040) (lf 12953575599) (lf 12953575599)) (node (lf 1007723) (lf 8781650052977196253192) (lf 1007723) (lf 1007723))) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103365905588388) (lf 9150593953745941037086) (lf 103365905588388) (lf 103365905588388)) (node (lf 40136939708425) (lf 78073312083982) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 1071965570347876364) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 1008893187614048286) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 1153019921904435236) (lf 15101255833) (lf 15101255833)) (node (lf 115457138711701987074490430) (lf 8191075026037589147668) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1335431) (lf 3227925) (lf 8191246169420499304480) (lf 1335431)) (node (lf 106113677910169) (lf 6420241640352802766872) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 9371954905720602493000) (lf 33539064504365) (lf 33539064504365)) (node (lf 6778560549) (lf 6936642379230459625480) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593105864873598986) (lf 3162439) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15503581351) (lf 9150449837458353291292) (lf 15503581351) (lf 15503581351)) (node (lf 35737953509409) (lf 999897532694511624) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826572574823) (lf 738671705165299724) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 105015240155279) (lf 8265042157312772997160) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 98416223354900) (lf 5302181903) (lf 5302181903)) (node (lf 16980549813) (lf 693632412504244238) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223397525) (lf 900814493138354220) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916265447589) (lf 9371972904725949218860) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867253129368) (lf 1153057306105086000) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70927023841377) (lf 7305757411287486660628) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074183301) (lf 3211553) (lf 891802890871013412) (lf 11074183301)) (node (lf 6644080675) (lf 8855446045267516456984) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187741) (lf 9298185950421209350228) (lf 106115557187741) (lf 106115557187741)) (node (lf 1108016365720846534) (lf 6493974564656153624584) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 97317584773257) (lf 3408215) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318121824393) (lf 9371954881531346681884) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115288670369) (lf 135800692178956) (lf 106115288670369) (lf 106115288670369)) (node (lf 139654017630382) (lf 1153006175592333324) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893333) (lf 1080973869248479243) (lf 10268893333) (lf 10268893333)) (node (lf 62125695688745) (lf 9371954888128416448552) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 1112485875318915098) (lf 5704933395) (lf 5704933395)) (node (lf 17249018041) (lf 8781388847497343172622) (lf 17249018041) (lf 17249018041))) (node (node (lf 17044242358287) (lf 1026926277821235264) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515687) (lf 9298167915131978907694) (lf 1515687) (lf 1515687)) (node (lf 1567305452923551772) (lf 122053777408068) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 70926620958785) (lf 6936696432321592819738) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 999895880608284720) (lf 13355835527)) (node (lf 95119098552483) (lf 8412426952121298173980) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905906333) (lf 9150621013826612281444) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584129097) (lf 7305703361494888349704) (lf 7584129097) (lf 7584129097))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12483674274) (lf 8412490003615593103390) (lf 12483674274) (lf 12483674274)) (node (lf 11953868501719538221060) (lf 135805658841100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140753663541424) (lf 846773490995822604) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 85231410240267290920763402) (lf 1134990678645768216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132504104607919) (lf 6641611587432091074604) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 135800424005664) (lf 1761367) (lf 1761367)) (node (lf 8658067517) (lf 8781541969884674048014) (lf 8658067517) (lf 8658067517))) (node (node (lf 87421577519247) (lf 1080987065535823968) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639541) (lf 9298185936127558189114) (lf 8120639541) (lf 8120639541)) (node (lf 139653010940118) (lf 1071978769118249054) (lf 139653010940118) (lf 139653010940118)) (node (lf 9482770506747171569856) (lf 891797393312874522) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286727) (lf 3244301) (lf 8191147090228696973344) (lf 286727)) (node (lf 35736342732825) (lf 7084252369413516525592) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819341499) (lf 9298239982621621616704) (lf 12819341499) (lf 12819341499)) (node (lf 7181475939) (lf 6051171642093026263048) (lf 7181475939) (lf 7181475939))) (node (node (lf 7379454317793767399556) (lf 3350935) (lf 1153030364848504900) (lf 7379454317793767399556)) (node (lf 6912548903) (lf 8264925057125391384604) (lf 6912548903) (lf 6912548903)) (node (lf 12819325087) (lf 1112479277041090568) (lf 12819325087) (lf 12819325087)) (node (lf 8389484645) (lf 693632409685573644) (lf 8389484645) (lf 8389484645))) (node (node (lf 7822230220957885309060) (lf 3473779) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34637904994319) (lf 8264916056523206393896) (lf 34637904994319) (lf 34637904994319)) (node (lf 1646791) (lf 999897533097164814) (lf 1646791) (lf 1646791)) (node (lf 8121131061) (lf 1153052355081388044) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 783718703803252776) (lf 33537051025421) (lf 33537051025421)) (node (lf 417811) (lf 9298023798844391161900) (lf 417811) (lf 417811)) (node (lf 16711950549) (lf 1112492473865175088) (lf 16711950549) (lf 16711950549)) (node (lf 141304358887615) (lf 738671707312914452) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3424537) (lf 9445732852826087604256) (lf 872488965)) (node (lf 106113677893785) (lf 6641611576436974796824) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977645) (lf 9371972920119112007752) (lf 35738221977645) (lf 35738221977645)) (node (lf 134155788370084) (lf 8781316786604770230280) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 96217938927759) (lf 3375433) (lf 96217938927759) (lf 96217938927759)) (node (lf 26940786663433) (lf 8855337961075482624028) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421873) (lf 1071955126732570632) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808201775) (lf 891794094777597964) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 9150485872852442087464) (lf 16040452263) (lf 16040452263)) (node (lf 1843401) (lf 1112497969544347668) (lf 1843401) (lf 1843401)) (node (lf 991351) (lf 6051252710184853962766) (lf 991351) (lf 991351))) (node (node (lf 87971467575444) (lf 1116987275252531244) (lf 87971467575444) (lf 87971467575444)) (node (lf 134702859460773) (lf 8855247898978539700270) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007707) (lf 1112511166368432188) (lf 1007707) (lf 1007707)) (node (lf 70927023808577) (lf 891794094777991188) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 8191246171619522560036) (lf 2617319431)) (node (lf 15235063971) (lf 9150611964845915668504) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 8855464099248444571744) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870067985174806694) (lf 8191075019440519381000) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 792721505079378056) (lf 3195229) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 101716705222793) (lf 9298185919634883772444) (lf 101716705222793) (lf 101716705222793)) (node (lf 7121298999747529801888) (lf 135801497583628) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584210993) (lf 87965493886988) (lf 7584210993) (lf 7584210993))) (node (node (lf 88520954912905) (lf 1026943867054456899) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446953) (lf 9298185926231953539112) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 1071941381091909658) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 7305703364793423233038) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550798358) (lf 1144019868133081152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1466535) (lf 9297996781644673400884) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 130849870561348) (lf 1826911) (lf 1826911)) (node (lf 116061638501487749844697152) (lf 9445453626350655242266) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 40133852209159) (lf 3424565) (lf 8781541988576371720240) (lf 40133852209159)) (node (lf 125906229436579) (lf 6346436651858344083484) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 9150666050922397696102) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778593321) (lf 846751501300236296) (lf 6778593321) (lf 6778593321))) (node (node (lf 83417800140907063963435012) (lf 3195245) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 8264952079822667284510) (lf 3288703013) (lf 3288703013)) (node (lf 56630687899719) (lf 806232303759261710) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056437) (lf 1071953475719790604) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897410068490) (lf 864776900026302492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751766673) (lf 8412499018511429255212) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248573974) (lf 1112511164489383968) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719037) (lf 9445804900524521013262) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592731) (lf 1035953268285292644) (lf 122608365592731) (lf 122608365592731)) (node (lf 3825541145) (lf 8855337980866691924032) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 1153057310265835630) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8191246166121964421146) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7305757417884556427296) (lf 286739)) (node (lf 10625612834976808796184) (lf 6641539518842936737816) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 138001394393243) (lf 9372081002112122585152) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504007331) (lf 7305550239107557474312) (lf 15504007331) (lf 15504007331))) (node (node (lf 1206980094170578948) (lf 3506497) (lf 8781650087062056714310) (lf 1206980094170578948)) (node (lf 6912598055) (lf 8264952078723155656732) (lf 6912598055) (lf 6912598055)) (node (lf 17114325151) (lf 1112492471180820488) (lf 17114325151) (lf 17114325151)) (node (lf 8389533741) (lf 846754799297871884) (lf 8389533741) (lf 8389533741))) (node (node (lf 5838675991) (lf 3375481) (lf 5838675991) (lf 5838675991)) (node (lf 11142328850567662002214) (lf 9371720700947792756776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 745551) (lf 1153019920428040206) (lf 745551) (lf 745551)) (node (lf 7852564533) (lf 6936642382528994508814) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830101) (lf 1026913083681701928) (lf 2214830101) (lf 2214830101)) (node (lf 1466515) (lf 8412724198492798189612) (lf 1466515) (lf 1466515)) (node (lf 16711950537) (lf 135801497747504) (lf 16711950537) (lf 16711950537)) (node (lf 9445881521099734106334) (lf 9445471637450629873684) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 8191147092427720228900) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 8264952076524132401176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810925) (lf 9150666034429723279432) (lf 68723570810925) (lf 68723570810925)) (node (lf 16376438948) (lf 6493947543058389352456) (lf 16376438948) (lf 16376438948))) (node (node (lf 95668115996815) (lf 3244363) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825541157) (lf 8855392004271011168284) (lf 3825541157) (lf 3825541157)) (node (lf 141300197744817) (lf 135799215603724) (lf 141300197744817) (lf 141300197744817)) (node (lf 110621361578709332567638062) (lf 720660604922314764) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18143619751945) (lf 3309953) (lf 18143619751945) (lf 18143619751945)) (node (lf 131403384938639) (lf 8412670153098246389800) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843345) (lf 1071938083161489428) (lf 1843345) (lf 1843345)) (node (lf 2040055) (lf 7305631307199385174030) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 1008901983707070510) (lf 1302559) (lf 1302559)) (node (lf 9002857885867424759972) (lf 8412616113201252728878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510305309) (lf 1153024870713393212) (lf 6510305309) (lf 6510305309)) (node (lf 70926889590897) (lf 8191246162823429537812) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 9445732855025110859812) (lf 4764917767)) (node (lf 1351717) (lf 9298275989428408090648) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 9298194964217533874272) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040425) (lf 6936714436824497684488) (lf 6913040425) (lf 6913040425))) (node (node (lf 1812127763) (lf 3342685) (lf 1812127763) (lf 1812127763)) (node (lf 828755251310133384) (lf 9298239962830412316700) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9445602264933327044768) (lf 12013043724) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1056881) (lf 1153009474127265804) (lf 1056881) (lf 1056881))) (node (node (lf 10268876937) (lf 1144037459110920259) (lf 10268876937) (lf 10268876937)) (node (lf 11216124835161333678120) (lf 9298194933431208296488) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704933397) (lf 1112479278651703328) (lf 5704933397) (lf 5704933397)) (node (lf 17114833147) (lf 846754799835119630) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 1117002668415320136) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023615) (lf 9371846808334429126708) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 140746079264836) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358969537) (lf 6936768489915630878746) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740205152082650513412) (lf 3408183) (lf 891816085010546748) (lf 9740205152082650513412)) (node (lf 125905424130181) (lf 7822176177757792567324) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 9372081032898448162936) (lf 4362592303) (lf 4362592303)) (node (lf 8120770601) (lf 9445579717244617195528) (lf 8120770601) (lf 8120770601))) (node (node (lf 86321931657363) (lf 3342701) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538124849165) (lf 9150449838557864919070) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768159698950) (lf 738668412200583182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 999902477677985804) (lf 2056439) (lf 2056439))) (node (node (lf 837756402579759250) (lf 1035913685866692636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132504104607913) (lf 7084360466799689891884) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038103) (lf 1112519960582537248) (lf 14967038103) (lf 14967038103)) (node (lf 140754468946108) (lf 7305604288900155785236) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 8191075032088930599054) (lf 1144039659342381156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622837) (lf 8855392024062220468288) (lf 16711622837) (lf 16711622837)) (node (lf 8657838113) (lf 720650709317550088) (lf 8657838113) (lf 8657838113)) (node (lf 3326211) (lf 9445732849527552720922) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 891800691847757856) (lf 1106053)) (node (lf 88521357631641) (lf 6346436649659320827928) (lf 88521357631641) (lf 88521357631641)) (node (lf 1548349) (lf 8412724213885960978504) (lf 1548349) (lf 1548349)) (node (lf 6778806341) (lf 5682263782215928414216) (lf 6778806341) (lf 6778806341))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 15503532199) (lf 7822284264148849655836) (lf 15503532199) (lf 15503532199)) (node (lf 35738222010417) (lf 135798813392904) (lf 35738222010417) (lf 35738222010417)) (node (lf 1639378441600843820) (lf 1071934784021839884) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 10671562903) (lf 3473785) (lf 10671562903) (lf 10671562903)) (node (lf 11879702671) (lf 8412580081105698816040) (lf 11879702671) (lf 11879702671)) (node (lf 876635) (lf 806241100255068180) (lf 876635) (lf 876635)) (node (lf 16712114389) (lf 8781316789903305113614) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537050976269) (lf 1134999474738790440) (lf 33537050976269) (lf 33537050976269)) (node (lf 93089501971846011145191444) (lf 8486529189186280128556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1117015867253227720) (lf 1071953476324278320) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9408965512754617893054) (lf 8191147083631627206676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 7305757420083579682852) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 9298023787849274884120) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714816837451367415836) (lf 9372081006510169096264) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 61029808136231) (lf 8191047997842755108872) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731956873) (lf 3342675) (lf 9731956873) (lf 9731956873)) (node (lf 3288670217) (lf 8412724189696705167388) (lf 3288670217) (lf 3288670217)) (node (lf 141300197728441) (lf 98417028366348) (lf 141300197728441) (lf 141300197728441)) (node (lf 140203773452463) (lf 84666958954508) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428896601853558792) (lf 900814488306286603) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 26941189365801) (lf 8486511172588747358248) (lf 26941189365801) (lf 26941189365801)) (node (lf 16174882961) (lf 1153057304226037780) (lf 16174882961) (lf 16174882961)) (node (lf 2039929) (lf 6936714440123032567822) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165847) (lf 1008905282241953844) (lf 52229017165847) (lf 52229017165847)) (node (lf 516119) (lf 9371846805035894243374) (lf 516119) (lf 516119)) (node (lf 6510256157) (lf 108859637678148) (lf 6510256157) (lf 6510256157)) (node (lf 70926889525313) (lf 9445732846229017837588) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 8191201142220318539824) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 7379409283991684235292) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472877) (lf 9298276029010826690656) (lf 139101174472877) (lf 139101174472877)) (node (lf 8121016393) (lf 8781388844198808289288) (lf 8121016393) (lf 8121016393))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 102266259734690) (lf 6420223629252828135454) (lf 102266259734690) (lf 102266259734690)) (node (lf 680003) (lf 122057803939852) (lf 680003) (lf 680003)) (node (lf 17248952559) (lf 891802890870751244) (lf 17248952559) (lf 17248952559))) (node (node (lf 12416458905) (lf 810731505474502680) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783081) (lf 9372026945722454507560) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308434414017740820) (lf 1112492472791433248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072701) (lf 999877188910612494) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326807) (lf 1135023663994601556) (lf 122606352326807) (lf 122606352326807)) (node (lf 1515577) (lf 8855337977568157040698) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186910) (lf 1071965574978715718) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304224686273) (lf 8781442897289941483546) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 8191246184813662093372) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 8855193845887406506012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341883) (lf 98415417589768) (lf 8523341883) (lf 8523341883)) (node (lf 13282196226605658472488) (lf 1152996279988027400) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 99516339658901) (lf 3260783) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 9298059819944828796958) (lf 11879686309) (lf 11879686309)) (node (lf 126457260597382) (lf 846775145766289422) (lf 126457260597382) (lf 126457260597382)) (node (lf 2056419) (lf 122052099473420) (lf 2056419) (lf 2056419))) (node (node (lf 102265185853586) (lf 1144000076923781148) (lf 102265185853586) (lf 102265185853586)) (node (lf 8855234388183685070992) (lf 9297969755648862617644) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150857) (lf 846775147242684452) (lf 14430150857) (lf 14430150857)) (node (lf 70927023726687) (lf 6493974571253223391252) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140077751713934) (lf 1117024658647875696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416524441) (lf 8486511185782886891584) (lf 12416524441) (lf 12416524441)) (node (lf 15101321377) (lf 74771354189832) (lf 15101321377) (lf 15101321377)) (node (lf 3178761) (lf 738678304382681120) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p42258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd52917c15d047d48b612682e490d3223c43451ed803e47b2915c2bf21a1242e48586eaa453009c14151ed804e09fa89cc3352271210e474884291df23bc49291eca44f00ec31187f28f271e4c3855225a44a150429d89c2a44b272429e8beea3eb07b488b407d8fd247d4362407b80fa000403d522387aa133a910c8111092087290fc0f3104f245441348339066248c44d48c9923a232290ec57f0bd1486e1268284a433016c05f80b2a42f0cd436251e78f1a479a90ac4a1043544e61738027017123d601d80991026237c47a90ea918744e4461521384aa0b9a8dbc605236d48463ca85eaa41f01140ad82cd011d483636286c1065e1cec325920b8de21bfc3bc52098dbe440a903c71b0ef1481612682dea407093413f520187f6133a8ffc5f10b9147f61cc8264a3f70eac08551f9897208fa8fbc14f010d47d6184849b06a947ce01382e6a3e3154c2e551ef80b602fc05a48899202222240ac88f102921264808848a3db21841aa51bf85ce46fc17151eb924a233a8f4c335016d479e2fe85eaa3cb0cd489051e3833a17228f0c05b017602ca8efc02f23b1477620382e6a3b700bc04c51d98a3246ba8ebc73d0e72179a8eac1f3092a02e28e9c24d005547461e787070c91473e39c87472269473601a8627057223ae47584e8a39703048e4c32b0169471e263823ea38b00bc03b51c3882605ea8e0c185233203548b84837920220da8dfc24d060d46f637086c4a377093417351b98aea179a8dbc78d0bd51db63b6876f0e1546d615a90fe8ebb1c2c20a875ca3671d1c2d351b18606093414151afa34602628d6c30506f546ae3b582fd034a1a7c856809aa3531a7c8d3d19311a912e625c84cb07b946961cb83950055468e856869ea3430bd48cfc02f057e43f28cec7470fd9466e19a80b490cf237c433516d807645b28ccc091006e065404b519783ba07841ee5195806e0274856869ca327237c47a50bf8e72124485f479b8e721e6a8c8c4530ee71d643b9518f88020b621fac39101fe0fd41dc518d8c1a1fb240bc81712461ffa8c5c153048146260c88ecaa30f0f241e281fe917b22f4290518589161342401c9151005460e49288eea303169c2d087d522ff1c7c3a4517d87920f140fa517b912224a649589288e931cdc2008748a2f316cc0e48168a2ef0f5426b4233846613528bad16b01312276492889ca2e7229c476517182d245be858880aa2db025c273916b902a223c45251699156245440d516782ae021a437c91d10dd459607683a2910324ac440516383223dd28b0c1911c65457e14f864aa2bb046c2a2856ca2b7119c0d8513ba2760e8a8acc7370e91455e0ae8086a25b1cdc89651558aea17a28a9c7230ee1454624484d6a29f1cdc200912ca20f12543614873839e0f0488388408ff71fec43943a387120e8a899c7390eae1e5a48dc73b2265246644a891d123507ee436891883ef07dc1ea81faa29b3f242828fcaa297063475b51498432451e4069145924a211a8a1c7230c5a450637f8770a27f1854316512fa25e0502417c91d105d44f639b872107ee1d2289dd137027944e6493882c921320ac09e47fd8ffa2424375513790da20b289ac3c7078a1e6437f8648a2671854325486d924e21b285fc75b0f350f8e1f1838905720ac485f83a490eb1ff443a83c0a17b04f41e090bd105544c615386bb0c9944be417891d112944b638d8748a257066c7b851298e060f72418c7570e151fe63fc8830876f0e441db43bb87220eea893c157011544963a7840b8716102a462c92b1189448e3ab8798a2430934170482981e222843bdc90110510ed61c883b48eef1dec37787768c6f1c943bc46318e760a8c30b864889b318c4378863689ab13641e284d4a23f301c62e87c518c144761e283d305ad446e6068c710f5231ca88cc1db222f037c0bc51158e5218b2889c3ff05b1444626484b707b9443e2ba84fca21b43b431188eb914619f43fac7f511d5442e478889f922a227a884c3f905b20f4c268456f8e6a15ba883c91d10f144161fc83ff047d2176483885ca2071e3436242db853e193216ac2d5078e0b6a880c2a70c2a192287fc03905da43f604c90fb86a643e6406892510c143de05980b50112021c095849307fe42a2868c50921a143d636c90eaa1e71b8c878c3210d8543be15f8352a1db136c311803509d11fce04c880f0fe6227c27450eb8c461a72874c3f109a5439e40890e59202234a871c4db0c56010427450e18c4a0ae413050df85460a8436150dd80660ae403b50db9146215646f8854a1b310440ec8176a1af0c4c05250ab807242ac04c50d58ed61a8204cc0910131434e02082b30a0e43460288076814b024c05250cf80820ad43138260a19b0c7c05a50cb8b721a82864c089010e0ffc16950c787f6135a862c56b0dd6231c861c9271215229e49188a6a1831b3c34e50bf878221ac85ec92b10e942ee1658088a17304dc10c50b780aa029285ac80b2167248c40b414982920f72858c923106542be41a8925103142b647a88df102542ae1308853901e0efe48a8852877b0ef41df84ac91cf23a447340fd8a8a15aa07bc0f701fa00aa854c73b053e0f72853c4910eb61072852d0a518de19a45aa50a58ca2195c5ad50a38ca2195461b50a1853e192284fc36b060d2f2e1a68341179509ce13382730055) (q (ReplayFast.packedGroup 6 0x4ca6369919ea64f185432453258fa21dd2991c0b300c60f72990c25505c94b2e29692ca803b136c0288507003a2294273531f81a205b2933d267012d4c762d9931b917a20ec0b453198b6205b20adc5ab0b8d05260ad8148a62f229498ac815012d4c4e279931109cd4c2e313850526154c46453889aa61f15e4097530d8c4e142c274425b84b613a2985c4e90c7a226c45384f4a613123491d53079152203404b52eda5da4bf2966c03f259915362a680e6a60b00fc31192aca607018404353018f1a179a97fc41d214e248a97ec0d5031a05a297dc3dd25f30494094802aa5ef42cc05152f585aa25a2979c837103a028a978c0d502d14bbe3b186db0d451a4e34785ca8d23156c01f86930d22172c46992aca5db20cc95652eb804a021a974c89b25cf16c443b52e584860b9a971c6d90d394b862e984f6838f071c0b452df80c200aa96ec7630db61a7a96dc57509f54b6612191dca5af4a3427452d58a0e139a969c15d01194b4646685c6a59f49ec04250ef90ce43ba966c69d22164ab2965c04b21ad4b2619086c4a58f199c3348076a58b069c88b52c38bfe17a2960c63d0d694afe36385ed0c724af62b384f6a5770c7c05b52b98b5622f295bc24b00554ad61849294a56716c40b54931899a1b841c14887910e24c2958c1a1006e0272957c51f0b9121360d3884ca55b156c27552ab8c7213da947c047251d4aa648186b4a54b42c42d892a502d14a9e85885b102da4a9600c8876a54716c406a816ca54318f427a529f89ea4a7635a929b920622b2942c6390efa1ac2941c4b5250949060178096a44f16cc48751df86360f728e9c04b0145473617a91daa383050c0a883dca32b030419580b6a2f3012c052517180ce466a8b6c0670171213606f810684930924426515d862642da89ac1c911d2443600680a2a1ef1a0c18986b6a1470b1c16783dc926f019c05949358096202c85980a4925701848e94927849222ca475c4db11d5249602d90f692471bdc920491d812245b248ac0952381244e28591cc922302448ca47f380761fca487c03722e1243626d922692170bd48ef49078a164432480c4db250523e639a915c91d302548bc48b58e7244d2273c4db09cd13ae26d84ea89cb136c27244e989b613a2204c38b081115ae39a856a81fb1cd407e47418e5e1d022b6c7350ad91e1639887848f0f1cc43c347838e621e0a27bc4dd09ed10361c5840c82df02540b74167812a059a0b6c09502d905ae04a816a89e3137427844f589ba13d244cc653214505a604a8168814f024c053439f87120e7a1d0c38907410e961c483a48143024c05040a9812602a2051c093014513ce26e84f2812f024404b409b8122026a04ec0910139221e44c8886911f247445a484b923a212a00ec88f00392236447888c90af223c42b483b911e20ea410c88f104121ee492887a90a3249442840db91d2036a465c8e91195092648382489163241c45848df924e242a3fbc9270fed220e4938882907b24ac41e48d991be24da445c8df111522fe48089348fe324543f848ab922a22aa43bc92310ed1fbe49187ee9177248c47c48b992462362375c9130dd522de48886ea916b243437548b3921e1baa2a4c8bf0a91148645c852090fb22dc290487b916a148243cc8bb0a4121de4598520878321f41e0484d90f60f02425c8790781208e43b83c08493213412447f79096092206dc82301b500763fb801c8fe31fc400e47ef8fde007293bc4db0a16188c01a9276a16f149c04990b6a2bf1cec8af51238e72448a898c73b2261440639d910085b71cec16d50ed8a1643b23cbc7390f2d1e7e39c879e8f331ce43cc479d8e721e72073c39701cd0ee61c883b88c971cec325464f8e76193a323c73b0c8d428639d90a08c931cec324464d8e7619322bdc73d0af5474637e91d0a29f1f648a7529981824a5e03390cc91ff1adc2f088ff11bb240446e51718122062c06a917101394a5617f9120a52701840a780432523144c043528f87ba05441d58104a51b2274400528b85fe0a0a8e9c04523a50c8e19183dc9207237c481528985fe0c7c890528786561b0a942c4c724f54a0e01d82fb0c561fca940c75905c949fe0498801103201d4051927d826206dc11c527b80ba017c1ee5279878221e448e885b062d49de2749275a2161a72047c553011d20264478808811f159c09885a0811b023400f808ea4e70c8417052718ed61722861c05123890a261e086eb218621da140c28900460a0219bc065066e02d2937c1e707b949b646f8407111610f243fc3c1113221fa903c7e9240e1faa41ac925106945161ee8065065a02e2467d145119d47a60eb91e8a4b307b492c4ebda4da3b340c48ebca4db066c0c88fc6a4d70afc03d526990022036492880ca4cf2034492880124b9499625487631399498e2fd89c4a4c3154c2d4525f8ec641f292ec02f2455429e1c990a691a7234c48088a0a4b70fe4120525982f2495e01280b2a4ab1dac34f5253805e0afc04c90f906b149465b08b450f5a2d92927c33107b949363c783390d89492e26a896e883b0e4c247841ca48f06749235249866a02e2923c1a503263ada922c5890bcd490e3b589cca4831bfc32586c6a47f273c4e287ad139548f62fb85c8a4770e4c20e5239866a0b8291bc5f7180948d61cc810aa46700d478052318942) (ReplayFast.packedGroup 6 0x19a43398c2ca9e72cb45978665165153c6010801f025d53be2bd84f90b5153b6a04910f00ce033a97bc04b25ee202a8dec78d237953ae0d494b4a9d30bd4367869ea9cf06dc2f454e580ce443aa71c1ad098a08eaa70c1910b6205a2a6fc1a12962537687385c6a9b7227499c54d98b0213f2a6bc05509e94f8e18993e2a9ab061417a809a825304a408f8086a9a700eca3454d1810e022414d814ca99f43942e654cd8efe1782482c8151209532e1ff82d6a347468c04e44f380aa13caa64c1db0bd1531e3b585caa5fb16c497e54c591a6172a446c88d11ad530e30584c50481530641d88d6a6db139c46985c6a67b053c02184b50982131c9b6927b01ba4cf2a5fc1d7016552f60eb9218a9770554a5cc3a902094cf6063933ca96f204c40f80990002028aa5ac41302fa52ce01482e4a96300dca57c1a1012d52b602884f2a9570644a54c03b012d529e26d803b0ab6068404b880b101e204443b889f21ca1a4e34984eaa94b037c209817ca94744f413f54a18d76527e1538648a93b0a6c169482b822e0f9409e882b105a2314436856b0dd20e8aa4dc02b234a0a841ee41418226082c0a05499803e009c1435497867252560f080b6a89b00e4312944ca927121491d549180ce02d2a47c74b0f05523638983eb08624592a45c06109fa161c04354898f5211ec256548788f212b2a42c0ed0279520e0b9841ca90352045978b2b0ca62ca2a40d4810cda198461454819866195c61649198f760fb43a08919095951fe3ab879aa8fb007c27f51ff8b5647faa1dc093039216cca1d80a2a8f700e4a3cc2fb013151de0008096a8eb1894855545589ba5152a39c63d0cfb19f43fa88aca8e3125c3cf546f90ee23b434f53f1a7e2445aa36c06322214e36018938ca8d700bca34c19b012d052e0af814b07b9519e97b87fea8cb1484a31d0e50b8944660d39118a8c303040eb8238a8bf078c059545d899a0902a2dc4cd070951660db85eaa8af06e4051485790ae23daa2ad2a10d06504aa29c78d0bd951460289347805e4d1aa27d1830d39513634e944ba15a0262a24c5b110f54c7606a931ca88f078c2f55445a166217aa21c52b0386029aa20d0b3282950fe012808aa87b1584385543b904222f29fbc52d27ed50e606e83dca86f0efc130543582b2041aa19d2a910f150c627488a3114a21544048261285f003c03b50d38a0e00d4869542da6be1772a15c6d924ed50a63ac923aa84f0bbca1350cf8082433aa13c683283a4f62a12d0db04c1508e15f86d9120d4b5e404807683e307c405950d3a1a618ac96b5421913a13a2a0fc00d00e550768c98878a8370104a0cc62b09d5505e4968782a82b015429380a2a82722ac43e54118af213f2a07c5dd281b159c27e540b8626029aa02d40509cd249603084ff124a13f2a04c0610a26443a86bc52d21ad501e2ad9339280b234c0ad54038ec617dc2e650cfa676436c8675401917223329ffc8a1114a1dec40493ff01e14fce01f80510a0e4fca9ffc00d00e94ff606a93bea7f71d6c2488798a7f3239c45b53f7836e474a9fac04b007e4fce9c6928d26714fc6247817ca67300fc99c53ef80d6192427d53ad838617cc9d653eb80a200c428493eaa7db439429053eba71a4fa63ff93e7914e4a829f2c15b274a208446b53e3837214b405393e18d6a4f7e481881ea7bb06e48e953db80e60e64156827ea7b318ac86053d7902a0272860c683218102f602d80bc829b05840a683dca7ab20348cc53d38a5221da191c0b3064602d29e8d37301394f3e0b982e6a49f0cb492753cd83e207cc1ee432389260c8a0adc5f302b54f2e1a28b0e817b02f486653c99002203492053c7901e4f1644f90ec84df09bc01553c390d60e829e0c3c503f14efe0dd93bd8b6605a29a3c195268e4e328fdc15923f54eee031806507b949be0f5926ea77316c40dc92f302d14ede0aa927aa76b009c14253b382b2051c1ee53b1808e0eda9d7c1b701454eb69d2821910922072893c043224d4eae342868705114ea603583dca74b14ac9d253a781aa03c29d2c1c3014515462b88550a74706549d0c50527214e7e02a8527037206149cec0a3273742d404b5399860e26aa945c24d25154e5e20d817ea72b0ae48685393809601d29c8c03b0c464e3e9b98096a71b04dc03a516989ea45a4051448d85c20b9414d848d06754e2e2f885c4a71345ac95653878ef620429c2c2ed01314e0e0e4890ea7030fe4169537f86360b829bec52b0392029a9bdc1050e5a041a9bcc759083947860f191e0a6ef0fcc1db53758a4a18f42785373a2d613a29b8c81926df203404c536d820a041c39683b6a6d703540c588e8a6d313d49b3c30926cb18e436151fd8aa6138c8fe8108a6c719ac5405361866a0b9a9afc87b11b54c2e292930aa6bb1c2c2a985730aa14d6e20d817ca6b314ac8bc5357855a01da9aac50b269d4d062959340a6a713d48b490b6821f0e64084c10f004204229a8c15f04814d3e01782b9261a4a348e2534d83ae4b129a5c047050600a40835345a68a49729a4c18b25e14d1e9348096a68b49a48ed53438342156c48e53418392028a99fc55b01e14cee282933aa67b428c042533b8c4e13a299cc55b09cd4cde40c9335901a026a999c80b01394cc63f687eb265f1d5c3cf532d89221d6c3cf532b80a2141c950c5252541))) (q (ReplayFast.packedGroup 6 0xa0a3c2c4950f391d2e3d4874b0f09565e2328776a5ef4bdc9205479807651e48b5941a92331c3448c516f892a51fa374c5b12b2e45bc04d456b8dd215aa9e4c02f00964f2403b56018a1255faaffd5fb02d1552e1fb83b8822b0454aa555fd87ee1c841db53698a4e4da2aa5c1132a9657ee28b80a2abf3200c039518587fa1f5c8c255f78a1e150aa68c49329a157d61aa90f9013957ce0028168a2cf010c8b355f18efa159c2f355ef86b243e404d55ed8f2207942f555eb8e3a1d22ad7d5af0bb957a641088e0abcf117426a55e58336026aaf1c045074e0b3413f43e986a60fa41aa538580724e12af0c2e923c915fe280857f09fd577e1ee924f081e0b7aaeec6b90bcd576e2098176aa97035c0898168a94b06aca52404d809a552aaecc04d00e5575e033802aabab15e432283dcaba74b2c18995ceaba356ac173553b8a5654eaae7d44506a54c7e203931ea173065c85c55a38946568aae6c3ff05a1572e033893709fa06dc2b385dcab931f7c12055c78a762652969c0c725a5571620c82deab8701549504599846e166411e5551a2f20a3402580a3005e01d408984812aa106f6195949080a7014c0de80a2ab83055c0465467a8ce01d2adfc2e906f556f6201912ca453007c91455bb804e18c427f539580664e525ffc7ad0f5e2ffaadcc5252af14a76292929d2af156de28a808ca517011494555b58a2256ce03084feab63185432355af91c2208405155ad8c120902ad5d0bf0d8d56a609885ef047d569e2d881b902d5569602d80b4a7d3014428493e921a143ee87d809aab471d9c21e55a181c607540bc43b587e60ed2acfc3ad04fd56761819120ab3706ac8fa5599835a1314239424b858a092c13f5597832205a2acad0e70135564e16580c7070923fe05980b5036e0c2447f55918ed61a0c8d1558f808e0eb41428029072a092c947558d88be1ddaac5c1c123a55626033864109fd561e20982e2aaff149cabf522f81921824917536980aa42cc4539369014956162d8818902d1560e0ce85f30b5649c2ac0c03b09cd503e2d588b9216617cc9d281c30092503aabfc8a72166015427980a32afb159ca73534f8a16012c9a7557b849a104c172557980a213d2933c75f0d35476617a80989f2b0bd48ec4d399f2a3ee42938f1f1a7202fc06180c51c5e3acc7c48fa1005e066c93345c589ce234c2e25577816608fc0318065097155a60a5823ea62b228c8c9869a9a733e547dc85231f7a149c78f8d351a723acc7d985fb262a3e249cbc19b27414c560f185e9016602dc2f58577004a019424a814b07ba08e411f84cb097a1e649cb81b29f2b146469a95691f7a14ac78f93150a2202fc492802d008a3ecc7598f952aee0bec315809d1026464c350869d0ec61b247e0956b8c0e150a98aceb32af238bcab48fbd0a563c7c0179577262a154cab48fbd0a563c7c033815b1f12143c06184ff09fa02d42b982a72ad61922abcce2f2ad23ef42958f1f2af2030c7598f8928d6203c44f90ed1f6555e67d98d352ad23ef42958f1f126e019c05a84930a1e13f42bc8d3909fe0a9c1ee81b70ae63accabb95790b0a1d1c7e091010be2188c2858c1eaaf3159c7de8d351a7255e47c48609029653baabcc5170be6534c40588111172212487285df043608642e487a902623f0430385a8aaef066c0c88f891ef6030c0eb8936aaeb066cab9c5c9262b4c5446b5571819a150aab4cd351a7215d4287910f09f601acab4956f8c9255b6382956b8de21592ab4c50f221e01a42ba85fb2812550c2d084032752058c0f285e8aacf078c49b5565913e1392ab1c4bb05920e12ab0c19b2abf537404d548587ca5212aaec3e70e81556ea8b81fca75301a49d453b18212037c39083f72762041aaacc3d905b1555e04183ff02c5555689a880aaaa707b40bf555187de42f20c7c18f2269553e28a81570b51550e2879542aa9b01442838074aa97013c43a55498052008c0855547849a0a1aaa2d21b060d550e2ba859e95470614a544a9f80ce13f254eca9d153e138c5515541916a179a9dac01f276907ee0fd83a4a61b0104986553f80520a12a9ec52709e554ee0e491d2aa730bdc04e411d823a039aa8fc7250ee1544e24b879c970b18943118f409703544c597865916552dfe025946700ed2dde06a80372a3e05b25bacb75171e2dfc2108b8496eb2dd45c0842916ed2dd6212843116e954de85386c4aa6b048408e802aaa6749ec015553180760262a97c32f06660f72a96c2b5169544d685890b30a5644d2a49d483292608faa95d16b013954a61ce82b504c9549e39e87370b45549602580551c01548e94690d0a71f00ec9c75521824e00aa489c4db1225547e41b88110139547639d87390d8d5416a828ee6aa370bf417d9030aa33012c05055178926123c173427b84f61362a7bc0550a4e02a2a79d4f729e5545617a82ef05e63b6aa89c6730cba30caa88c65b0ce219d45aa550f807645d4273550d8e761ce4360550b80aa012c7335509809601daa83c18f0135541617c8ed8aa0701a427f5501808e0412a7fc0dd02091fce26d87f2a9fb188c3128d82a9f70d54a2290b6a6fb4df4a7cd0af11d150e60238109020e0e44a1c54f7a9ee53e433a8667169953e6a7b8b5b0cde31a2a7bc6710cee19ac5a554f5a4f6022aa79d4f329ea30ac3368c36a9eb) (q (ReplayFast.packedGroup 6 0xe441ca8286a6af01249ab9228ad0f00ec0c896832d0b439c04e41f180c607c2b41c5b103221722b40c4c108e50c8e0328322acff0c9c05b45018e761cf40338500acfb075c0bd567b834a06847c05679834a406ab3bc5b10b5638fab3ad33910664bf2b27d64f267159ce39d8500ace3066c0ad566f8a4a52b2b36c5b310ed59ae140949906f20d8c05a5639901e200c40588a70a4658e4861565585925952b34c5b3037605aab33c397072605f2b32c1911f85598e2fd85eaacc3037c0d58047075a0432b2fc05b017702ec844530985ca4c24170565d805205daaa3c047075a551ab2dc1e3016d596631e929cacab0e9c140564981be05fa991d1972645247e39e812b07b9217642e891eac5711ac0b98472ac4b0dfc1c0960387f20b5a0b3c18b02cd57b61d68280ab4f0104b12559185fa5642a94c03d2a5150ee295943a803b00d400e53b983124ee2976c03f25d94a9e04a92a6a54b0254952512f841244ba374c1910dd14e0e2d9938296ef062c5bb548b8a26522aa26c2fb28994c2e020930a8d23147c34850f78d9e43da8d5c0912355420e018908289e7149c27955a58312569aaa1c6052bd9546e2fd9542aa0f0bf4a83551185ea546a5c0d511170152ee02194baa677010499d40db871e036a3fbc38d0fed152626f8548a55b00fc956424b808a092a3a5c47b0e95535e29394d6aaf70c0cabd51b783b646da951c18d254549d693a84e88d6f23ec35b559f940e273c3dd8a08a9bf13041c254d18a0a4a82a5ec0610a2235c298cc11f03f9441e2548354a1b30fc426b4de58d9e1ad26eec5ab0bb91aae35585e09b9718240a980cd047136e62f894cc99c706446714db182b252e26b8c0451b7107660d381d92c2a121411d4d4f81924222699c3212b0d338e1c7838b263132b688386c098f70114b01438799c60e3c1c58dcb070e52a440590b118f64c646a74c7b9b96136c671803b01260e3c1c683872952202c3f7804900aa37740258cad0a224364a038d32870f338c6e5803b09b6024c1c7838d18f634cc1c387ef0fe2202c40d94bd1a9e36c40db80a30a5637940ed94d31ae136c663d8d33297a353c67181812c2a06942098db0a97b338c6e5803b09b6024c1c7838d18f634cc1c387ef101652aa1c3cce300aa012c6ee8cad0a22010c1c354078086037cadd802a98f70684671438798f60e1c0c08191034a066c6a78db11ae2037c80e80c9029e52ec93d8086a7ef185485053d9a38252e29c4c513224d436601d838f071252c42ad90d8a43f011cacf51f780764e24a5850d98342487c407491d89b6247285dc3092241421e2ad941aa1070e3c1c4907d826e03ba831c2ef27b141160cb9406a03b06a486c4fad8602103c18e82de9eb7103c1714db79b6e41f23a9c0bf0ea53bee2f985ab29bd36de77d8fe5203a534c77d803b101e227c6db90831cef1414b1f4db9819642ea6dbc80b1fca40746db8f5b2c924fdc73b94092c4e421a6dbd6491df600ec9fb8e771b7236dc05f805b24325694a688045008641147d6862727123bec7f2901d27ee39dc02d96491b6e36e490c80bf2b4a534402191991f593f969fb8e770a2a4fdc73b90631eb6016c064945f210e52f47f285b3243206dc77d803b21123eb431192eca0c74fdc73b80c91df600ec83180610a2242247d6855b034205740438045208a506c17d952aa113010c8fb5063a7ee39dc28a90831df600ec844965520c54226b15850527ee39dc0648efb00764224454889d26764114b2bc0452175422602a93f71cee032495090892c3b1b8cb0e562b80aa149c2828efb00760094b2b90632c56596c44d88a5114e2054b2c809cacb7141477d803b2c7d59660c093f71cee032477d84f5254218e484486e30a861b043018191217e05f47f2562b8a0a3bec01d862305f613a4822889b248e229cb1556579df600ecb2ad1d91df6594e282803b101e227cb1f52bd8c724af42f45651836a25aab27d16b256159360a6808aa2af016c05d9156ac9718f44755649a7ee145473b53f7a7ee3beab1fc62309d1518623f85e0a7ef41f428593f680f749a403d53f7ac9a592c0c0907d12024114b248fad008e58fc80e81911fca037c0a981070aa65604a87889b05ea42cc83180cd28c2491c11c8f5b27ee422293fc04b24fd5936b1f86092039592e9c8907cac9341f49a1c4db2685591e02593a4ac8b16ac2e45643818a4a5ab20c50b2c7558fe83e8efb2c7b4f1ca69563b85ea2432b1bc50b2c6d58e632b9578ac6f0afc96b90eca7fb060c9fe53a783064e9ab1ad3690ffd58ce039800f04c14a162ba92db250a17b2b18c02f24ba49a48ec562f89ba16ac2918876ac5b1424a2a562ba5424222b14c5ab0b95589e295940eac4b5094274413da67204f2279c50709e556be0e1852b0be616acad7562382f605fc06f81b4ac4315d42d0561f8a56028a96bd2d7114958763048542a7a716ac9e9561b8a124a82b0cc6830d961a72b0bc0c5292148ee176809c910f248c91d475380b64864a6895a488ff11fc3a9840b110e1e0ab0ac0df02ed07560d3814303aa182411c52b780d64adab09c5770bd1491e19092949d7b491c75e5611825607fa897c11307d644bca43560fa15a026ab06c8812249582e7b981911d51582638a83a2876f1c9c1db5607823e07d2b02c7c72abb1c3caae56038596) (ReplayFast.packedGroup 6 0xab416482c32f4a491c6588caf1cea0c741ee81232f4e3a1c0d481ad1c824dac71757a7af4e0902bd5d797019a183401d84e9114a205426691db013a4ac40c08191034a0904bd59705248e1a0cbd6ce2f1cea529472057ab8ebe16743f657a98c4600ec27488a51012226c859804b00ea4e4403b813103020ab411d978b06f95e369d4910eaf0b012c9e491c503021ffc11e90b32f09499e1cc846a9ed700ec8ed804b1016203c859880300ea01dc09882ad2f191a3637297a100761a345c284e91146464c2668f6b05d20bec066860d070a0e0414d832105ae3d1c20086830d96499c3f6578f86425e3abd1c75f0b8617043f6859518813daebd0890c8d1b1b9406692472f4200ec31184e911461fd448682e9099a0e141c082ad05920b0c3068f6b0d061a346898d150d02093418e873f05ca0f743f5812326593dae26697a10c4600ec274889b1146464c3fa9247121a0ba41c282ad2f2e183416182c92f460ba41c080911a26345418e83dd02463dacb17850f1ecd5e9e08f823caf4b1a0cbd1c6cb0d021a6c39f875f0fd9048e0ef823f024617a2bd0c5032f2f1b94bcb4f2b8d063d64abd8f2aaf3f1a0c3659276af3b06dcab4579bad7a3d62bccc0911146226c452919310ee205435085bb01395e5e06697958c1a150abc9c181036e08f20a4c149259d56460d29590af2316e443b578f86020e02bc6c23f07065e2e0db83092a315e2631586a0af0f0c24bc2c1b701414b360ac85630b511a4e01d81a10ab64b3434992b0af07066c91e56ab830a06ecb5546938a3e2044872880f113e1a4a91ec76324795e0639887330d615dfe282909aaefb1414741577b8ab638babbcc0430ea55dde2808067008646943a95697875a5a5abbac7910fd554ae0c8952aab1f06b4ac7407b856601ec9c257738cae1d2c3595771833659162f99644aedf186caa3576d8536463abb5c78d00f943ae34186cb21d55da631197689cef00ec73b576980761b2c282964aaecf1a0c17a90f4a98f156c2d594c68aa303742a84927871a249abb2c1a10ec6468abb1c507218547ee02391faaec3148cb36575f857e4fa2baec8f7102a4762badc43112315d6617a97578c4614143f9575589520872ba9c3910215441e36d9106a8a717f4a2957518cda2b2aba7c2a70c9953c62bb94f0ae9b152c2bd574ba3ca3952ba4c3f107b95d1e1c9839505cd4bb62d892ecae8b5d0c44d5157808a455aba1c5292cd95d06294868309b659b4b9fc89b21d9548e01a90ed057e548ab9ec5630766042ab9dc68328655306b9894c125f95ce68d386a2ae6f12e411e57358ace06dc6ee5727a1c618ac17c9726ae6702cc012810507e208dab98c5b10ab606342e351f98c1647e2b97c3ab02115bde17980950b625bdab96c5bd09cd221e8538886ae571cf439c85ecae530bcc3b586a2ae4f1dacb6e5725866a596ab91c153035a0eb408457218ed6064c2e4571f897208ea8eec24d23b95c7685391bea6f34de4173571b8b6237d2b8cc2e705c20c1cb8bc44508a20902b8ac7d322455c4e0ee924eae2311cc16e846cae1f121c268570d8c4626aab85c91f2e131cdc2d357078b665152b82c4e922161a82b81c0dd00555c0634193d2adff101c0b656fd80525402b7dc6830a4a21daad3c6830a4a21eaa17c03521c618ac17782b3114a569c404942ea18b15642aa90c4a7ff00d409b93390ab6065c9ff56f985e65bde3b5946eadeb0ab4b5e4865909221922b0c48b0f3903862b080e0a99f533c45056f3837616cc2f0455181be07e2070c0e10aa15b7eb6f8800ade3119408456ef83124efab76c63909fd5bae2b89300add312a43bf87ccadcf101c21e56e58d061a7ab71c10d00520a1ab70c13510455b7e44e930c874f093418183a7050d1b1e39c873b066a1b1ab6cc6830d9e5b62954c525255105be01480d102dd5a7604a969cad870554b61569d8b664d7cb4e52a98c7a188c367868309d249d447588a3067e4aa2b6ec8a32db7464c351531d812a4c72071c0e300555b66020862b05de49d2b6bc391072a0a12b6ac0052b095b4e31186a2ad9f1e34b6756d193fe19844fc56cf8bfa1faab66c391072a1bd4383862d05090516021814501ba041ab65c0dd2a010b1616682c507b95b260d5817cad8f0d2c1a08b18ad8b047c1ee56c387565402918c2f324615af612696bcad8300ac06e924ead7f051406e812e82eb04940ba56bd8606487ab5dc30323c95ae63419274ad43011416696a0aa8f0c0caa356b7867245b2b5ac78d242d5ace1799254ad6307b492bd25702fd4bc620392b28307060c978416fa3ba05bab56c5b12d595a6e36d84a92d364bbaa37c6830d9e51bab19c855100658cab57d69b0d455ab60c485c6a84f136ca1356ab895217d410d56a981be06ac08356a7919a560ab51c24d2d454b462d585f3032e156c96856a5808218ac831885704c15a8e209830305bd5a861d5827ead3f464c350569d837616cc2ee569bad360d628d4d5830ed646a2b4dd18310c1056e0cb815aad331dfc608569781be06aca80415b8ab6056aa16c5ab0be650b2b36c0952cd95a56209846ead27123c0fc56918c560bbc34e568f8912133a0bac48f02ea07e290ac19d0be6560c4679214ad1b17dc252821aad17016c02291a4a2570c9c05b8489070109f60d08191225509be13e826ead13)))) (q (q (ReplayFast.packedGroup 6 0x150c1ae970c9cb70524944814925320bec9d8850b0a0a396ab2ac6c30d8a192cadec6ff0f35564e1c0837f098e0b5aa3ec1a72f5551969448148a8970c7c0a453b18dae4ec401d862309d2228c8c987630d454ec6174814901820c7c8d6c0b51f57009c1704e618eca5b92349c3052ca91a3626091ac83ab030418f965a8293075428180cd2c3a03340ea85030c12150c3648e6102921a3431186931f565dfc7e0850b25263a2a7d5c0cd03aa140c30485430d9205243118faaa2d74ac48b592aca67b076c8aa4e61819a075428186090a861b240a487631cc1483ea2586a298db314463687c718113eae341944b0d393986a2596d29aa735446a983dc9c6b14ac43b4db58a5236d2651c7632dc9325e1809272889b22843bd80f487735b6c409431ba76216a20a4c1d50a060334b0e8e35019a0ba40ea8503049a0c6c02282cb1ae208dc907827f011a017c395814f07723eb40a4431b9c6a093406681d50a0a142c31182fd05d2140c34686090a864a54bd28367063a0c6c1c9844d194639c40a596812af608fc7158e3d036e4bb2226c24d019a1824bd2840707264a5418d831d0a860d9c2268db71cea325c70987630d0614b47d5814b2086060411f88ed254e05cc71c4e35819a0754282850b0c460bf417d82e90a061a3404884db1c6a18240ae8543011a0d8c1708e57804e4cf271ace571cbe383c7308e5b0d0614b436595bb2b7a0b94476841310ee16c471a533d8046021a226c0cd0c120934bd283930a864a541b18fad2af6130468a933d089a0a0413f932728f94cf67d597a7047a4ba68eb81fea51f1484945d0e50b953eae68a814b04813cae18496a29b6b1d8c341809109b617c42d593d328ca23b4271933c9b031c043b841d583aa243211bc2cb251507560ea8d810d1a08dc92382fd0076188c27488a3232636dc36b91c11e563eaa11bd78b1b020ba41268fad0d1a07546da80cd098234540a4803b0c4613a44528809113642cc4519193046e4a3a0a4c045059631ec13f8391075e3dac0a4528fa48e188c174809109b64a3c7458e2f0dae3caa947c4c10d0614b482188770ebe11bc20987630b62390a0a4c04505960522933d2e9267136d617e81d50d1a00ec6da8f171b6e188c36b84e91146464c7954db585d207546c0868d0076130431184e91146226c450919321621dec6da8f21248e3dbc821875f251e06040d48f2d0ab6035495180f3080e499a947c4c108de101c20992a31e593cae3b181a12f6936d636b803b0c4613a444d90b11146464c17e81d51b021d8c923824d0d36410c28f8f2b1e3e5e940c580d52dfd3456161831b06f507560ea890c876718248c541d59b021a3417482fd1a2a5b2c9238fe52b265e2c26384b50076188c27480cd1146464c02381d5238236cc6da8e75029e0b2c96741d5896a00ec31184e9019a229440488a32326011c02591c5055a47046d98db5049a09fc14183b30c5a1bfc984929501be075418d928eab2700ec31184e9114a202444d88a323263f94bc580cd216608dc8e08e752b26053c16582410a760232b65cd810d1a0ba4b40c3ad035a5a0426084690eb2519e8a99546a67b1a0c366869a9a2b0bf46c0868d0076188c27488a3232634547f292471eb247063b190429a2b00ec6c082fd0c4613a4451919305d213040d683ad2d0211a43af9043248e3452821c6830d961a6a68ac393075a06b4bcd8d1505920b0c20791c12d960f726c0c68d1b02243426c82e905f60bf4311933d0982131c7f280cd0dae519c821832124e61b8c361825504a230ac1bf915f0a220b5aa33c6d7007613a4451919328cd5e2e0c09390a67b033431182fb267956f672f94678d061d8c34d533da71e060426c89d3267a4d0c7cb533d938e1b5c4f8853b13c609043e087c713ea56f44f9423780964e4c8e28131055a08dcbc5837a9e93012ca334d818d1a3d2448684d905f60bf4bd98fe50c461b5c01d84e9113a03346bf8d81271e274c4f881810a761b8c8c59043267a14b493f8e56af67033431181ad09820bec17484d913a6271c8c597b30d920e042cb89f30f8a0c843659058af6713644e9853b13e13d265c287f32f66130401d8b8509d2228c8c984d90d1a3d22bdac6910d355ece5c297b29e930bec7a486d7019a274c4e389f10a761b8c4f18f470f821a0c34d4f3f85f63cfabd9c9010fe63cfe17e8f3eadfb0eb4b7e57b18052008c08657af86020deabd6c2ff06fd5eae06f928eadfb5bf490f57a98d9a5642bd2c2ff05c9048e3018122af47180c2a156dd8c565b74871419f8eca067c8d156e58d9a5b92b5cc62b0d9a5ae2bd0c19f01395e16260830522f20c241bd55ed860a57b2b82c7370e721faa346c68d0a2a5e5a7b5c6f90c590526af181488d1b1a34bd497a11ed523d634186cb11e93dae266803b019a1b943068f6b2e0a0ba417d838507020ab419086231cbe13a445191930fea5e92b82c6e5019a183426c84cd0076593c31184e9114a205404e81810322069412097a72f465c1434197ad0dca03342668321070224c43618301223a0ffc64a90a89ed73dac174838507020ab41849784af531b94bd451c383b606a48e157a9af425ea2a25c03b289557563f687e90e8e1e3c9d484fd2baa13fabd4c68d0c46133401d84e91146226c8c987f52162033430697ab05d20bf41c283812f52) (q (ReplayFast.packedGroup 6 0x22c645888b2b02b08646ee88b91089604e285811ca7cf414c875800127ce23b2c08c2db2b6218c414157cbaf9622b2be3c2552f8d132626487ecb01f07b405b57d1afa2203ac06c1ed0bd1602e453961b80a2586ac04c31f0602104c16f580783422442c02c50728a1600e0f69648b003012498557ff81be5b22bfec5b1031248f2b16c0510a4a58b2bfdcca321254f5e9eb88f6aff307b495d57f780a25344988d31121d95fd6028930aafe759d46fa57f18602561a33ec63d0d96142415c86250cfa56e2bf7c099101e200c9ca57ed882606d2bf5c0c52199587601b961cafd3215c34e57e78a2a1d4aa9cc0392a715f9628a9778afc7240c41c57e18ba21ac2470c83b11c15f7e31297ce9223189448857dd85fa0bec81e57dbafb23ab401e8edcafb300e401b8f8eafaf16e427248fd91f623f444e88ab09d25f5600092a0afa732f465d83dcab830114ae0564b8c4e592abe8c89f09d55f3e5cf8b110cc22e8abd7c31f2f5d5f360d7896aaf97240c35857c9823e07e20b3c0d502cd5f1e319872b0e525522488c2fb0d061b2c48857c586020b82894c6f722515f0e313916aadc70eb4b71516183364582be0cb81186e30c43308b2caf7f25e44b787b312fd5b8e02396e2a71301849c4538d80964e32bdecaaf0cd229d2bddc50f2e1a443c0f793a8af73118c08542c98c7243c2161c2c905860f72bdbc1b72e19571618e95c4a21b06e48869584adc713a4273861b0aa65b8abdac1ad07655a0626081ad2d0156a699c88a121ca1dec2ad967501aa5cc40db95a901e15ece030851109f95eb628a8542af5703940be549ba9360a941ee4d4f80c214446a757a78c121454ab8579b832244d2bc5c5af0b914c263a485a8a5034a0498450bd87de012c8bc80a3051a42f20a2c043028a04341cb83dcaeff066c0d28f32ad0b00ec0d296852ea55df60d684c104815d4e3b391feac4317fcb105749abfa16a2ba2c36d06c60b82b86c5fb22a942f6089848121795c1e12882e6ae0730843df8be8adff037c0d38104ad971304b40c0cd0765537e06694deaa6706e4ac254cd8a5a16cc0e494cc823b0474486424f85fe54ca08ec24f017a093c08e803b02920bec17e89c72d0154ce16580452b8208dc126827f2d421cac31686f90dfe4c2417080df063a54cab40cf331ffa188cb40924709d2015480d93e711354ede0218089276e02329b7c03b26dd5a06a5e9016a4e757f40854325864a49cab32c3972ea558fe28a8d70ac3b065404e56038356445a08ec11d121957061c8839504fd0ebe0f680b2823b0ba412780cb075e0b2cb5e811ca6af06dca0a532b8dca55aa257c31d095e0dea1d7c4d9049e188c1d752cf8a2a57021d7c0cb0a2a274a08ec2cb008a08dc1268fad2bc609fc1c883af0c5a1be438292cf24f600acabd811ca4e70ca41ee424f938e093a8d6c1a51c91093e127890c93c70c7cbd649c78076188c27488a5102a534a127c2fd049e052472489c7268638824e3c149049e271c9238e511912322cb5e961d055a5da472649c7a722093c0a4890103363912127c03b21da2294404824f018a271c48682e9063e02dc05a801f004e0124032806326ae4714156837b04fe1224a25872b1ed5271e12780c521da22944048623007613648d69391121a0ba44e3831f016a0e041bf80652c05271e06289d30a76278c108821300ea271c0248367016946b612780c521da22944048815114621543118149007649cc04e831f235a02d4012801f009206940c08ffd0572099403c839902620414b3d51ad818a0c7c18091aca4e70314876889b114e052417482fb063e4a5c05a9001004e4cac9399004ac3b09347d696bd0586093402396bd05920f749d49702849f093c876889b114a20549c8890d05d20bf494a961c849f43b4452881528d60c2431190ed1136229440a88092722243417482fd2c3a060485988a323260524127963f22f214b492393431f1158fe0a493431e25093e184963f009645e48e2852d055a093c923901aac7f3ccc12783ad248e0d7c79c84730ebe410ab0ec90121660524b0e946b1ffa561cb32561d920205240cd83091e5e45e4190852d200957b66d8926eab2717ec2a154658216512e1c89748a4eb0c841734e5b8bfa4c026f7c78d2591093e02383ad2bda487c014824f222a04323adc8a710150df6261837c8d1b1df491f87af0f6a27a20a4c149289647bc0a480c12896524434685031cb65e5c28585051d091a360a4868d289647ba346c14901821a34195919523960cdca4b94912cb6075c01386e30d861b1432586ff0f364ec419582e7242e0c043ad841c8d1b396c0a480c100761a3493a944b2cb602d405b806503ae0784b1f80c1114a205404e81811bde133430697970dca4cc42ce82409bdf06040608ded1bde3fe4991818b098e0ecc7e052758d1a416601d90538d06188c36592748d1b052417482fb0d1a512c94481490182396c9d890588d1b0bf417d82e91cb60524060803b0122136c341944b2922596c05a80b7009201940eb9053276236dc34682ad0c465da42748ff32e8a42629d8c4cd0dca0e02829d5930dca415c8298fd50a525c1a72dc14901824ec4281961d029202f4a328e5b2762052406096cb2d025244285977cad97396c0a480c127625a04a48965b0a1614146da8e80ad03136428180c10c12) (ReplayFast.packedGroup 6 0x542280cd1c9066e51b27d4c683283a430277bc2ef04c139ce2548db69b5f1a0ca744dada0320cf46d78dad1dee41e401d82f50c461b648b58fa920824bbc86086a31b6e42143af86df23b22434409880f0a06142c2828867113e39cc83f84eb0c0e57542a9807d230a553a820d0191dee41e401d975ca033417c80c80cb1dee39ccc099078a03341e477b811d2032141483f5019a032410477b811d297a142c7395019a0321b9477b9079310b0474bebc5032ad5406677b8db70ec65f5c80c819b05f600e404e88131022464c872923d0a3e1a843159078afaf5f5c77b584785f61b343419846a5d74bac44d57d7829241e2a05c52d281549ae285926aab53031405a52eb914e5342699c3011a653f96311868309b6460c44e887b2fae410a626c7630ed63f92625c03f2b51312601092ea97f731246258bfb0f7e3132625c7a50f662fe2624cc4917ee1ea4625522d860648b2a6ec55b0342537495855c38db21b5c8355539834a54e2abec03901314a6eae1929b310553dea7b957d2a79620e365863d0d06149435a552baa5639dac40cfd920ce07247a6587d892a1e62c3cc723228218d2c3bc02700460222c38c487092608fabedd15722365c3e8ab970ea84b5f6c88d915728495f6e3d587b30f4a304ab87c7bf18ed455e3e287af22ad50963d587a3181d455e3dd8c74921f1e8c3d68c0485ef0d7c1fc970e817703240ae85150c1202342a19157079210042d485a70a960bdc8f0805b017615ec27f85650de2528217bc6090a2a03240ae808d22ae10042d383c90b52152c2a983f90482060488281b707e60b342a183630d920a6c1568e5730e20c2419d86df0d7656d42bd81db05ee0ba418381ad2fb6003c0009877121e5f44275942530f1243e000800f30f60274409919310aa1a74130851f1f1e243c7e9587b9dfa015474c5877afb6032428a860902ba150c046836322ae0b3414d987106761aecada8b8500aa188c3129046afb70c240ae80c90a2a023415686090a861b248ab83f90482060420085a7079216a42a58e5706c60b341f99105036e154c14d987106761b7c35d95b50af6076c17b82e9060e119c0d698772fb643ec311862520655f6e36497db2fa300ecbe857dbafb60274409880b232642cc858869d0a3202a478c92fd1e4d61de26c86c9302e61dcc3d8f02b0ef61e402084eb1146226c8c98855216642c413080170d3a146428f80a902d23a3a17bc4d903020b94c3b877705ee61f431192e931025454773588197a230242178bda97a310cc21b8bd0b0fb1364c3a981725d10bde26c86c930fa0bdcc40587d8076544431197d1afa20272c3bc181035a1154c3b84d90d9261f4c3f9881a5d2189487d9032b0ff0bec17a9032b0fb188c97482fb05ea40ecc3dc76318d94c5e01d931709d561de26c981725d261d4c3b98799d724bb4753587785de01047758ea91d761414ad458759dd20bbc76e570b8c4a3b72974cb9f1722197c5d1515782ba032428a808d0c12150c1b1829b1cae61c4b85949d008a455c043833b00ba1b7cb8783032af60b94103844707ba4ba411c570b82ba032428a808d0c12150c1b1829b2e16021cc39c04505a55c2e064815d0c1209040c0922f0a2a02342a183630d920a6cc38830900b6017419d91290dbe5274c39970b07b961ce15686f50e0e081c3b8862d0e920ba4181987519ae33a4c398cd2b0eb61d487d8da2b0eb43ec6c98d8b30e7188c3b58c6cb0e3121c249922eab9f573c052549d86c65272c37c197275961b60e492fd215e5052c35c07730d342f49c953d5a7aa2062c33c5f50efe261ca8989ecb0cb12f41205863ace2066c9f288d70002618640a9468a98f068ca63585f8076136c04885b110ee202cbaa585d85ba02dac2dc6830d9e5acac2cc1ed0bd5615e2a9985582a65882c29c2f52bca204c408919321ca4b7428f9782b0a342b4af255678186559ac27c02f0139185e15186170c9561360dc9414a55f026c40988112326439495786a0ad830934b60584b8412521a1d2c3e501da0e9281ec3c70c910bde17b82f105da40f217bd05b05ee40cac24d8493096300c3d98c60b0971ec43e48c14b0931f143e187ab180d048602383ad050d047e08f8121016553663d189cc8a9b1a344f641718b225362092c12502e203ec2a658478ec646bac22c0b5092602cac21cc2115fa175461d57558322025a093c5f72ea9039e2a7812701cd587e025961e931f266c4c88349131d61061ca839305fe0b7ac1fc06709fd60f641a8168b0630e4c1cb9830b0773674c168cf8b0730e541c88047050960ce15c9832abaf0e541cb95d6b06f0e4c1c884c1060a11a2c1ac04d112160ce15a8c90b063076c0bf582f86125d1ac16c39507264d82c11ccb50372608a507c86f125d27063cf87e4840f0e541c982e48407081c10582031541081e51d8207141d26f61c98391137a270421489ccb057511491858298a3e172ac13d2751a2560962618778a4eb0e541c99274b04706dc1c9839702fe32eaa20d441101560861c98397036e06e40bf8d4ab03f0bfcae0581d86120b9aae0c2cb2b814b7e1ca839725bd606e1ca839700864b7ab32c04302ae5992c0cc0d52771605e31286231db94efe0c293bead9300ec04e8813232643aa9dfd0b12e8600649df441781be105cb644e61a7a6202a459c2fd1cc1))) (q (ReplayFast.packedGroup 6 0x5bee82d907f20ba523e282948e938f3b9cb7d98a720ba032405f89c72011629eb7d98a7017e3d2ac53d05b2df60154064900929a6202c85993a51eaa36b2c4dc19727c95beeb7d905ab0e31d8c8ff56fb9cc63b9cc53900901863d2cc348fd7313652c4a5491db1f32060417480df02a661c482e85073096011c08385532b02226c85996fab0e3037c304815303b261c2c53cee72c7a398ac4ec9c720b961c66c78d8b30e161a60178f4b1b1a3624baa81911016203c89a90b3100636b4bae905d0a0e149cbb1934330d1626e40590b31e9651dc283905d2eba36b4b0f94a7036e4b147cc5477901e200c40590b3040200bc6c68d8926864e4ca848f99217a4464a3b5871b0960934a80804707564ea4015575d938e4024304857529923f5ca048e6320b63b9cb53c03b278e5d524e3cf4b0a1e416c77394d3138e202cb138dad2812142c731565fa1da416aa73d0b329ce028ab1cd05b0a06271c77356379042591aa95d0b527494dc601d9371274953c62828ee729e2271c80454f18a0a3b9c174964f1f3200ec9a6952b1fad52fea549639271d523ea478ee6a6a7149c9a9548f938e416a9a5d34b206124966d68925291e4022492c5ab0122136c28880c91a9e3e642ad81a1250640c402289250c4652fc7a5916b113614ac3488876a97f188c73b92ad20ba353c7cc548f8c4600ec6c78d8b0a2a51a4405880f113e39dc956905d1f325d74b138f4aa8cb226c73b8ee6a6e700d49b991daa44351ac0cd9220a81f070ca05530786420b8a1dbc271076d4b4e14c802a84df0aa413752838c56627283ac39d000d41c601d81a527a112d60c68c4a818f057496982cf058e031c0f281df123e5c2485140c7a5a60574063972b047e4a0c25a808729e2428a132c791092617aa12fc03300e5001e132800704bd41ae2d880952c5940ee94588f2a02719745a64fe19fc2404c5a5865316a5404e336866118c93f8633986590cca2d227d1c6230c4a3ffa736c04b1b4f00d4b1b4da58a16247209dcda720e204ec83a94091cda36949e3906a9eab17ec282957e9b4f41ac77896531b4b3bc46d294a920d5369609d907531363e8c0cd9013032244647f04da3a792202c40790b3100642f403a4da185724f223aac02f260e535a2b4c6c50d820a9c325413bb1363e8c835813b20e215a48098d4f1cda00d47788153278e5d548ed8fe105fa0bec6db9697207515a609d90710a1e626c7d18da31b4e15a473680612eba13f47aa8ef10c7f159c308c52b0336503a2b4d06b2c7a3bc21efc0c3297d0a3eb13880b28d50a260c2913510162a8a0e2c1bb030a4524551413b82763bc209ec5ab210a5a9a09dd89b1f4641ac09d901302a604f4405889b295252ac0d28fe11b6e5a5c99d903a827b04ec80985ab012242cc858962f038a3d54342813c838b626c7d19415036e07249628fe0827b404c304989b1f46054c83580c3027a071448e8181032208e40eb8fe0838b626c7d185030a0e597c736413da0261824061989b1f46054c835803b1b4a36846d385530ab215540df81b703ae3f84a55819102d205ac407800d01ae101c3aa8803113e22dc3fc901303ba030c8358da31b4e071405a80bb249e39b41ef8507027a01d20e2c02701620b9a0dfc23f016602dc012801f054a018cc389464827741ac01d80910a4636946d0819b29a6202c4078811114e22e4b17880310924394b2296710e261d342aa8569036e070c0e281bf1eaa486473680510a0e55e4bb180750276184414782888ad31d342f985ab0a46626c6d28da11bba178410c821b0ad211ec1f58685116e223c46f87f9125e208c09f948f0a0e18fcabc58a589121342857d36b215e54ea99ec5ff2679626ec4d906ab1471424a28418b81aa00fc0c588292b01628628593feb1373bc49a185033142626c73658a1b1123bc2a53c0910b5614aca53589b9de206842ad989b268603240ae850520e2018404380450c4640ecc4ec2fb2fa1626e77893433142626c83a9409313962868098ef1313f156c77d589d8a0a41c2c4dc50b1cd96266014817eb12f188cbe84339867202e2c4ad75503225552c49d6df2a116246285890cb11f42fc173588d8e5215943829114876f0fcc1db532f87220fcc1ee5125892a4cba23ec47d2249455e3d98c62979b10dc2168bcc979f106c1734423884610cc2178bcea237509488d91571821612ea8a95111dcd4d463059350a84b1df4a12490f8f5e243abbbc3eb30954f9e28293e6895f0c042574d1585fe34529d8c0cd27614b363a292ccaec31374bb0573d808e5cf2aebc5112eed558e1829562924b575c49250f78a5a43da9f8c0df27e10e9638c83a4afb300ecbec57a5849a5e92b5fc05d2d7d23fe29488fea3fb01048fe54558a4a5152c45c0bb23dd5c0eb818c24a227463c88985a8b113142c9a155ddabba57dac43c50502394df606a818d26f957e6159802f270a42ac407800f2bf15d762889778a8ef14ac6d6540fa81e56bc4059476adf742ec85b56498a26459a9a9c0550f1a1b1436083090c724d4aa74d0b528d553962958093216621dc00893a4a8db0cdca4b9322a6a3132c9a851858d0614a46f2508589ba5bea83fc50f29c941e60c8852d03724a944059469000200149dc505f83de1064b245041a2323f8a439c48107de0a34099887284b700d4401889f04b6) (q (ReplayFast.packedGroup 6 0x2d568ec957d0076360a4ded4fd25dd053e15a8d86810303240a78081137a204c8ec92b10076349a4dec3950726219cc0e83528103032467483c30dea456438183cf072e1dc43b1899f13620b4c13a827301022d520a7c7030dea0f341e18391072e010c0a78105030206b43b884d1196633a44de8cd299670e541c9981d21f5325602296cc833f1b7c371982d0d9241841e183cf05b2067c8a58c7f196660bc8da88ef191a32541818206a2970e541c99175229632d28bac04b072a0e4c15f981d2b9e0d4c28c944f10c1067e8ba819f20bb188c64d419f80960e541c982bf033e146482e51758c4634120cfc61b07221894311917505025b5cc1c802d1a4e335c6ea819f060636a28bac395072633148a5d81d233d41863718ccb20c2476c407889f21da364a4ccc99d1332194c4cb50a5857e0ad464650618dc6324282ed81d2b9d23be3b284a311de1a8a4dec4a3137940c62f2849702561e6c380857aa02712040898874a01327a44f587a313d92ac66fd81a11c492a068048a81156219d456a5009a01229d43388a7ea01319dc3398aae93fb00ec8ba84ea93c327644fe84ef13c126863d189a09fc3122c3cd47d789161f5c26b444d807e4ab42ad844c956f2adc56085bd15ad3f5e02a94d095a32a0c5684b3584fa2cd2778cebf031a3ab2622c7631de12ce62718c44966b2cd48a58ea4966b065c0c48ea2956b063475d4a83833606847c140f5806e03d253bc2cb1f3127764ee8ab48b7f16fc59a85c10b7a29da2dfcb39168a16fc5414b35966a29e27ccc04524520222191c3db06453d2e6fd82b91db13b9e3dc897a95a33b3c0cb8eac81eb0684a58938701e92ad65678ab50b7a2afa564cac915a22b32564cac914f6194c53e4ac98cc219b45644e6392fa25fc3d1897a962f2c5c3368ba69b1f29ec540866514fd363656a86691599362e36286489b131ee43d38ada98df29ec55686751595311e333866f14fd226644c8c470cde4d8a623cacd0cee29ea620c02905cd2d564fa8a050cd6276244ccb551559196e44c865a93bb27742df85c1188d277662085c318a1271e0c089dd138d31a60c581a503263aea59acb350b862d12152c487054a512a56ec7ad15b92b165618ac50f462b1a633c1a11f4930ce85193b6985b1cdc39c87e497231d9c92f4b8197225f045c0865f0cee2d4a4fdc65d13f52e46be08b8118de198c5ad489991322e446198665186130a63d18b4696ab29d43368ab0969b52045a4cb490caa19bc3358b5496932d2432f866316992d265a4867718cd196e614865b18ca19c4633465b8cbe196c6344c29985a30a432c8c2a9723199c3358c6e961f2c3c3368b9c95a32b4432b8a8096ff3f848528c692026319a595c06501692af60cd8e4a93bb170c2e089dc95772aec5a9865516592aee32b866f186129b65368abb0cba19d46144abb94da2ca432d8b4894db194433486671655298e17e876b255d175653185d51576176456345d58baa174c55e4a6394ca298c2e88a6c93bf019405949c792fa277c2df89ea924b515473c425b85e60bd477941bf853a4b4a0c5d05b124a398c2859419201218244928e63006a3b9c12d818b2062438c4528815309602720c5cd891b1a50644928e63037e36b477390090c12096c5bf8f4b03162e447cc81a71fae271c6db81bf1b5a249473190ed11a661c24e3d419201218244928e63138e362cafb905d29e25fdc8f290609b1706fc6d689251cc61b7cba090609723062c6c48d8d2832249473181bf1b5a3b9c804860904b62dfc7a5809101d2593c99c81b311360f7c033905d0d2258ba0c5cd891b1a50644928e63037e36b477390090c12096c5bf8f4b0b5600d44e38d8f1b162e447cc855b26da062c2f88fd71b6e0f7c0eb806500c65cda5c8cd891b1a50644928e63037e36b4804860904b62dfc7a585ab006a271c6c78d8b02a60ecc0238239036e075c0ee8fd71722154cac0936d113617c485888a71b6e05a425c80d1066e4adc830961b20b92e4602389c71b1e362c08481070756009492780b496ff00d429593c9268649f404b425b924a398c01a81bf1b5a506480489c7030206440d08fd71f32054c11c81b703ae3d2c295947716fe49fcb0f8099055a227440d82e92b0213a412d85530c364d2a0dfc1bf230250648048ee720b644647eb892530d2398a0dfd4192012271ca2f965b054a07c40f1905b23023b9c5c88603124a398c01a91191fae363c6c585b10322054c0df91f90aa636dc27388a121ca1d8c2e5527d901e200c40590b32aa146067cc905b17224d0c7734b91924a398c283905d20fe5d720c5c03b09ce226c85881650b62062c9a481b324f92496492940920ba506480485ff02ba271c82d85150a8602345c885670a0a5064804892523c23d2ca9e88a728c92e468c085e6924b2494a0c9009138e0574adb49258a2a2e440228dad283240244e38925291e36dc3bb85f10ec650648048609184a141482d49258a2a0ab477394192012271cbca86df20c2249482e976920b52496773892520b5523e82e929180c205749484b91a0b614547738b91124a41725c8d03120b6189c2828307309613645c85419a8326274a47905aa8333b9ca0c8e6328d6203c44f965ea8335becb1c8dad1b1e362c3a9977920b600b40228f992062156c0ad88d1113e5062c30d86111ad) (ReplayFast.packedGroup 6 0x188c4519193028a5a240238cb916f61304c1b81810352312cbe94b7b87220a046698b7b24ea6104672835f17a2410a5bdc08107260e445c18ba116f61b5c2108ce9099a2e2a0a2c6f50e0e18b43198c7f040e02041e783c305ae3314a6f82b9028a2c421adc2070e0e1bd41ad82ff0c690d6e1748633040e0d6c0a48c7f006a332a1adc2e9040e0d6c01a98131997142c8298998974f1bd41e192db0aea17eca8d91d1260245621adc633079e0f0c5d382d705d2081c04086f518fe322408e85050a063284a799159199603141ad94d30336321440596c92c4e32bc8de8ca6974f0bfc10348bd8d0614b445e4b6f966a25e2319cb6f040e1c1c37a80cb174e18cca7e80810d9627c2665c0810dea0f0cab59158992b49d46e64c91a6d2202a5b7cb6f040e02045d4c0cb17471454ac94b6f8102081cbd3820716de2e8c4cc8206974f607c1034ba3974e2e8c1e88207017a0f340fe80810e0e1bd40658ba91a0a36f40e194bd0a22262c4c286330cce26225d4c3d1017a0f340fe8393072e05fc93a8d13051235425d3cba7040d2e8e1038ba3174f49d46b94ba3840e2dbc1038999040e02f4c138055274a20644068ba32cca154cc314ba3a9a652c46934b9f87260e5caa94b6fa4ea379a5a4d0b52c3d2c7e0db9284962f17f48dc4b158b2216343f64b0fac2e32824ccd27519c9081e4cc8c91040e35f40228b0f1ab24b7c6cc8d93234a5a2c665804919f2066c01d939b16292c3e30489991922032404097ac9333081c6be8999008e347c66598891b25266603682071afa0d761e783c305b25b32103cb0f06ba081c8e895b4840f2c3c10382e913312c562938393072e028cc268d45036e05fa587cd9307260e5410382e706121a94c1d862b19960d74174947b101642cc85b8d99303645ac68f462fa84a5f6c60b435d84ae1c1c37a862f06ba189c6c946fd8c962dfa1aec3cf04ae0f0c168983301022d2c3658c913076332c9a78d92810302041748206829f1c1c37a83910c5a0a020a2c14505f60bf46bf4145998a0be46694081828a053c587837306ba524405e808119b63284c098dbc81030514587835d029e56a402483c30dea1b948ac836d0102474437e86830d921c1c58a862f16924a84454918329fa1a7258ac14505fe2c3e38386f50c5a0f0c37a81450dca45640a7808123a202f41e783912cd60b5c58a8b0f2fbe361a58acba3162a195c5d44b0f828a053c05e83cf07860e44b3582d7079a1c0c04086e50f322c5c0a2814f017a0f3c1e183912cd60b5c37a86e522b202048e887ad163e2d3429d8b0e963f0f0c37a91592f9d053e37e814501021c1c38186f5079a0f0c0a786e523a21e648ac95b5192a57043178b1f29fa2e7c5d38ba30d5a1ebc5b78367171532560a2839507260d741734b1f9bc24f9c6ea4935926a476a0a7c6fd0d06053c0a286e50d920e541c98b1f24ee335c6828dd5005e476c296804b101646bc8598765014a36a4184830505bd2c7e37a81450e0e18b41e186e522b202048e88c9b18fe188c08e850316920db4974414f879e05141e182d70102474437a86e522b21c1c3178b4d0a7e053a4dec5b521091bf6040814523a21bf4ada8ddf19ca621c6e646fd810232bc040814519ca604c6e64661805e5d7a0a2c9bd0102360c58f8c9519fe05144de80811ad2622c37e83c3079e2c7c4de8081028a325467f8d6931160b6437a8707018618b48e886c90e060f346ce83092cb602d43cf801f2d9a53f43304d9da33e32849f38c9a9ad335cc6b493e71ac533fe04089bd19ca360c67f8cda9b0747445aa4c95810247440a28c9519ca1a0c67f8cdb2b6a31fca158cd699ff4f9c66b4c958c0e051404091d1137a57944099193192a02fc29f983f0dfa430482e90eb196758c46de4c95abca204c8c9880b192a140c659963b1b991bf637e8cae996747446d7850f012243ac6de863d210a16d44f24c95abca204c0cd91d1072a0e4cc1f82e706123254481919321d6620c6de4c959bbe4e846e64b1f81021b9a4fbc5f31bb91bf6b188dde828b020437e814519951bf63418d9c828b1b244fb8b1f0d3a364c01d83cf079a0f0c37e839111e223dc44f881509d602742a98181028a068468f4b1f99221b2458f4b558a1e60fa58fd2771b25067e017819f013127de3118d92937b0f3c1e6808106765d1a4dcd1db215a43024cccd9d1b264f9c6cc48ef862614b4ae7466193de26e435689f6833f49a4bb1414fa9fa27bc4d589f306da19844cc4081872a0e4c371819f0102332c0a795b50d760b9a0a7cd99029e0264407889f1cee364a0a7c03b1b2502060cf86df0dc660b436483cf078602040a782ad05a623bc1e183cf05a60ab41ca839305ce081c181830921f606940cd8d5c91df0e541c9839719d232d465f84a906b2217c173892b21660c2485b8cda829f1b24c1686e30dbe067c04083950722053c022827f050a186c4de839507260e5c173892b06060c244778d791bc236dcc1590b691df23bc6d58d5d216e511488349bd872a0e4c68b82e706060c244778cfe829f1b7c1e186f522b21c1c317814f198a32cc5a486bb2e8d053e36486df033e0f0c37183cd0102135c0a78395072660748da414f8dea1c1c3178ce9302e32fc15a84a9163d020604082ad192a053c4de82b5198926f65aa8813232626f2659c90d1b05))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc33486571876528461a448f82e6123c5f343b788ca0eda1dac27107690da61fc836909a14e1e26a83fd0fc2133c61d8487068e2efa949c36f13b51f8e3f187e10fb6309c61d8c3f25261a5e34b8b94a52711742e08ab286eb0dd44ed51f9a3f24a4a9b1c71f1a89232e39a83c1119615ba984d3bb01714a4e1f29608a5231ccc14b9012a18f08d4863522f8a7e16a28fcd60d10d542261f8845709a1248e39d82a707b91f668be968e8ebb1b0415386c48ae3065c0ce8eaa883b1e3437093010b121faa0aed5e90bc104a696583130a5a4f82063c4a1033257ba05dc15d0192182428a934b011a031c8828543010204a48fc927b010e011411f83771cae02ecb8c41298c121454064854302ba0234063823f06ee4414ada9291053e61ca063c515019205740468609018e3f342a1917f2f2e04a40408e57269602ec3ae841c82530f64c398128883b395c04682c52e31031e30485150192150c040815d1cae02349a580bb0256107437986f10ae25c6430485150192150c040815d011a031c371857b214256d22b8c12b008a0b1494881e50af5107628a86090192107449185430ae21f8409580c902ba182412085151cae02ec9e785150192057472b80bb311607fc3aed22f05cd15c6064815d0c12107428a854312461f8412087d50fb21d1c36f812b0102395c046934b2812076caa1857105b60b1493d84d9211218643ae81b29247145420e86090192150c095808102ba395c0468c49269602ec2d4854b252615942bd804322ce076caa185e5037e49ec25c93510fce2f9c173441d8256182428a80c90a8602040ae8e57011a31249a580bb0e9216a42a59293206215ec2b280c703b6079402181bf0dce4cbc4918105035a1074173529381924a4c2b251f98c120f4c1e683d707aa08fc8fc848b22fe4d8c379854b26114d8e2f5857aa2ff16848bf85a6a45f1214247922ea6971cf4b84488785ce5f1444352fb8a064ba63049570a51b06840c08e1f22c2069471c96cb1c6e45849468e3b0db2188c01d91d913fa204c2e196da99f30a6c67c52d38076476293fc75f24fd4a3617a8e37029238ea93fc3ad0606566293ecc5918b61eec60052758a261904ad9525f99223f9a8dec9eb13d21eec4e251b9a1661a0c43b801121ad46d615a964aa263193489882a901694606991814b30c945d63bf8529229b18f4be5961aa297142ca8751378a0e0472895c73d0e7613ea883c75f1b5d42d6946926aa0c3476485a90d6a0bb0bb4afc4c6198c2318c3dd8c069f9f0f241e281fc9f9b0ffc20085a69f975ee40834fc987e20fe41424fc791424394451919303461dac2e58fc58a3e1a6a7e1c5ab0ec64e2a7b8c03528613c8e1e983c505b13ade89083612d791d3624481fc8e2311dc48c460f8e221d3430786ea94ef16ac6a8472b8ec65ce4c3840c78bfe031a1fac2cb14ee61dc046827f0e560fd26bec6831af938d617a90c111da23dc859881521ae00048ec4e338b5655ca6b5c5e106121df43624d69aa7607242d980d51a8760f440c4833a54620cc9564d41ad7a03741624cf3882a48b256dccf30a0235aa563c8cd23e12a9e5638aa715561eb45504ac7958e2b6c3da8ac2958f1ebc3e38ac68fe735a47e287f305ea3ada3f9cfc90fe645342858e331d6e00ecbd985790a0656cc31c94090c4635a47e286d91c6a3c8c8ec88132326219c42a87f50d4635047e182b5236a001c33d8359061e5d6a6a0cd411f92188c6b48fc50db23adc01d91d91026464c8758fcd0d4646ec89083031f8e429c3b286c50dbe3f3a6a0cfc91ad23f143f9914d0a1638cc75b803b2f6615e48ec8813232643ac7e6886700c2140c36c8d431a820c24a978353236a05841568fc3008a022a71ad1ef24320cc40fc47f39f92188c3f98eb69bc31b4c15f95d29b5761140fc4d9d80d6191427f4d99a10a16d46d748178096542440b90d69b2716ac97787630be2518c479444d873211326c3c57703e9360e01c97ee9ad33f2475b8d69310e3f2a6bfc2fb23b535f6365944c9ad335a47e18fc90c5635f471980cb0a22018475b82fb22d6459c7b84d7db0263ada6b4ceb71ad23f2ca5e8e3330263f226b4ceb7310e3f226acc76b2ae50dfe05a806306fe44ac1614d51812638d26a5c96912f20d3c4b74751808e5b02344c9290ea21ff434487829a8b0ff48ac4d1f998a011cafe4cff89264bea67cc4932d89332e38a843107410e961d2913729093316390954a99431c841fb83ba825b04b4a904c9588b61f6c2684c4b8226082ca42413f822e04fa5f3c45528512f46083810b075a06c25d3c145174a066c6b14ba5828a335c0a28ba71b8a60c46a585b10102081c066860317492e9e3048207019a02042d58ba5812205143198c9b2bee36f4b168c9497071494c2f4b7b8a0e55e2587c19b297d2666b13880a86b7143c27f4145828a0d6c103811d0a0600ec319850b0c4614146448ca113323214a69880b101e589c44f8ca709d6154c5d349998c6632841038b0f307e0cac8e8435b8dea1c1c316835b0c46266466987030dea0e4c1c887790ed62e945ed842717cd266631186f50e0e18b41ad820701020e4c1c8899908d6130c67486d70ec631aa4ccc63318fe43b445191930c46081c3af9043133105161ad8633040e1c1c37a83cf079a0f0c1e88149019a31fc316850b21da) (q (ReplayFast.packedGroup 6 0x50fe010943e9ce712847394b69868e2da2a24c09528915206858800d02d951de69987f286fb0c141be54658eee2b5a20ac41505c5518e0db8309257d513e0c887f2a88b4da444d5431804e5a829a0d4c509c937bea7c934084c31b846f7401b80361474bf48260a5e718dc2d445c78ab6171a8dad2f325652bb631282b515d921be02091b4806700cc437542b8f1a1f82a14d3cd261150662518358a7c300bc01a8ecea4e306949385125836e07b497e87f295db1a8c003843106b12bae3dc8b3095cb1afc892438f871a0e3c3f74ae1853e246a56fc1c90a5606449ce4a1194222b84575834715e928465088adf06922b92508c345069e2bb2101c203041a08241028a10922b16c448a53d1806a13aa9e7d3c511a14eee3d487af14094ede2e781c330cd04a634186cf02514e9e02a8527277200149cf42a385460aa4015539b87a636743cf490987d6045c484538ba9e6246c5c053878c0e1b7c627536d83f24c2299bc185266e61328c4c19b23121fca15bc2b710954d7e20981a92cba0b9a992c0510a1216aca2a529f8a1e2a7a225c2e708960b823adc75b29ad4a4636c9252846308c49484593821a164c0825293aaf641da47cc19b11f11c5639e871486c30d84bb6529188ba06d2911c29b0d8546461e49222a2ef0f0c0a2833d099d1f6605787d8a25f0f0c1e6912ea2cb020cae65163a836442cb48513b841a521a1b7c36506dd44be0a2833d09ad2efe3ab871b26491f7e23387768e9f1f7c5df470f8b6a21da212c03b27a107ee38781fa87cf0f24aac41fb87ce07ecaae440b8e9e11d4212840aa1fb1dac77950e98ed63b323fcc1850ff141f601a954c96570cb45954bcd88662f32665c7b31995416e01d84e88faf0ff43eb425d8e360972809c48b2e293bc6b8295d49b1717ccc0a415182a25cca67cc0372ec9332e364970e992b00c483e4c6589ba569a625c2ef2d4930d60ce968c85d70baca944c2f82fa2cd21b7c36f05c130760e487f283bf077cb094c1b84ea1362221c48507e2110c26845e38bc607e25f0c71b0eae1dc25ebc45b21d12efe1b884d4972b61fcc3a4b3b86be3bc2599c7250ac92c06580905b09524052580c4a3094a402a55dc3e119952ad607680fc95673bf4522c63d1e0127461e186f522b125360db939c929706447f148f983864e7207cc3f901f12316b9893a704164bf2461c2bf102d2256066977c910f0bf43b5809d21ce172a438c7230c591fe600b800f216242cc3fc486f8572142cc49482d879245da415c321110d1feec4c82e48ff306e4aff47e38b5617c42e2435f8342458a071c35f033a038a3f0c75d12361b023b9c55b299e4ab23a2c63d0ea91c86a6292ac8ba32d7c2e88b3a8e2b1cdc2cf4697842a274234ac10b1f9657f2334cabb18562d2c3318c648c1f31040be4571866a4c222b5c6cf05ea23bc189800121f9134e19982e705c2103c18344abaa564662243d2450a8510f6018855b0a164db214ac29505221fc221dc525253d10e61ff8cf8886f068455a442d8912088c267442b974a05146b143a589361b241a7898e86eb093418195e286bf59ec07181a31d490a2e3ac877884f3065c75440e381c6066c2b840e3acf63b3202ec05d01c509be445843c84b3559443e413f8912121c05b4117822611e443a40fd8a8a04fc461855e81d703f40758d4481f3121c1af84d681d71f6c3f08c3f18761a5c3f080f90fc6276c61d87db187e03ac1fe836f04b2133c59983d305a609d434a8c2e81f3107c07583fd05161f6c61f80f917ae10a421b8be1172a121494984ce81f30a2c3f08c3b0fb630fc20f80eb07fa57f407c84cf090a2f84216827881f30dd41458b3313b60d945df841f2bfa33143f08c3b0fb630fc18486690cba276c6178c3506de18545ca843b156603e41378d8a81d703f46a28117148a276c1148b01022608c455982010fb61f8426284cd187e30ec0758bd72bfa10ac1d28279972a09e41388c2f0cd22cca215c6d9031503ae1f280eb0e2a10e489d43a587fa10ec2158c3f17c2121464a428b81fa351208bc59501fa045c12ec7db1a89045e08b8c3e84b34e1c0c541178b36309c2de8c1a81fb1c74617872117ae1c7c60d871b187e1bbc3a18745022e291407e8bf50516107c21b842908722e545f08ab3090a520c269836916020804599939b04ba0e9207ec72117ae045c522871f18361d0c1c4871d185e1c6c61f8259291a21ac3fd88c501f9045e38f8c1b0e3630fc2cd811685174e2c5df872117ae0e2438e8c2f187e1c4c52280ed07ca0e8c43588710ff623143fc828b01fb03f42c281178b7a309a07eca450aa6252c4a68c1d0b421cd42a2811701fa15b42f7860f0a4616ac217d35f0bc10a2e462872117ae0f941c486f12522312c61a8c270b0a307439a88f9202613b4145864a84b344f45eb83e507124e6c0db8479041210bc60d871f0b1e16043a48c27183a17b459987350ba6096461f84310f825ddc89788950562212a12cc3e50ee620ac6d680eb1566119c5ca8259069612ac44a886f119215ac1d04773883e10843b98be0885f44f45eb83e50e325214416886d22ca52342178421187e2e545f0871b23214e6e089811b148a162c60e538ba27a2f5c39b848707fa351437a86f10e3e1c7460d938b16660d7c14d84d707ba0b4c0a582010222095c1d28a44a717) (ReplayFast.packedGroup 6 0x59eeaf48ddcacf354bc362454f8052153ab39c55b1f8e4ce2b26c6250c464122259c4bf09662d8aa3ac2f5056a51d242bd72910ae001aafcc6cf0d060c4c2968e350ad6195c35a559f910a102aaccc6830db246aaa9fc8211179455e01d82f507724762227c727089d2f765ee915718094f7629693dc95475aac8a38aa2aa0300ecaba54d989aa1294600547da87e05fa5a4cb4923b531ce3b3947c931f29040388b248eeb272c89989fe8ce7612433987750f8e1ed463947758ce6612460887ad18191d660d497aa889f1d642278774874b2fbc61b87af18750d1e4c794d9074a0d1aa6cc9c9068a26ea218cbef08622f52a67cbef0f8230e29b9c79d0f2e0f143779158a61f17f4b75529985e257e28dac189236945360d09598a24b14948a647d983c644921b2c3650fb147e604a91f8a4cf066cb3c454f8042153a3d8c7bd0f612f763df8bdc90631ce441851b980d24c3a8cad299232915c6c16857086470f3c191474f88be1d3a462c03f1189431604991b897a3011c5e847358e6a431220ec5fd0839031e17880c687eb01141fa46898e621a228fcc4db24cd2e463d08b90890f17ec24345718d8e15c275bc42923f126d61808eb6822f0fac08b48bd812622f2191c3d906450d1e1a389b498df4dcc0c881a11eed311e6378c472f7951f60d29572a84b0f2c1ed82d8867f5b1c19f8b1ca587078c9615411890a0da29ddd53f2a014dce757818d1d81153e2a7812ca56f0fc4140527d857e3baa91fc2bf20c9275e4eb89d8825b04b42bd522398be3d7c81081b91fd1317e60e8f3503763c9a502c0610e7a144c6ce964c9397317c4e587bf0f8a28124e5c9cb0f6e2732603c7bd180d447e01a803f007637ca5b1cd9d140f44ac6c6468da4a21e9c3dc8b628a9b48fc346854d0f8e281a88dc97d12e61f044b750a9a27a1d241404ee79dce25f2791d57b035d363e62e8c5b0f5230026c6d3a928220f726c4d67b13d5332e4e494cf14010f9e79183f907cd318615f85be96eb142c9b94a0392de25ec3d7897e93ff2dd44ff87c50f66281a4ffc9ff0f5e280a62fca0113fe1eec4e44c3d9b3a5b5a614c0e70055301e3e187c918252a3661e87c3187129ce24996b694e329c45528a7f068a2a42538ca7106920d1c5394a7194e20d3c5464c03a4fa300c62f87c51809300e3df87bd0f6e300a3d8c7c90f62305a5eec7a50f7a301a56ed59f277653644e54ad98472629412049a1933e26844ce4ac5a4a230a45a149db958a362456e8ad893af275c3d189da97a7158c0844bcd808e037c95b947c867307ac19c490f98c2243c62f87a918051cf639e967296eb27244e587ab139d0f9e1f38b7505b1124e24b84930d892dd6854922290631c944184673b092447c62c87af1801109e6c78d8d0ce65d42211c42316ea2f345e9842717b918bea12862f2236332c3db8c14984730943db8c228847126c2118b74adaf247c9d484fcada3101c41942eb8c4e0baab65c6270b8d5b162859338ad83065c2e356a5826e012cc3745ed83ca1e542f65691ad222c72484c20912115a8624b947ead232d143d48b46a7b306b49ec568f8dba266ab46c15329855a2e88c8e28ad133884a528e4893332664a34567b93ce1edc4f4566b83465d4ab2fc193226959761568072ac97012c47c4dab9b5602cab24c0d1005558e67f3908b244e3eba175c2eb2559585e006939cac1b126c778555580c25922a7fc04314d948d601c97d104c6154c91a45c7a55a234c2e347218ab61c82a55c1912aaa52aa8fec10723fa0ab4a1f4143808e0eb40d6814329fd10c62188c38ac1306fc16948e9832623a2ad1c335242e466c85391f2a36b149c02a91b4a1b737bc89a800526652236ba9888d2b450bae86d82eaa2ef0f348bb4c1d83863072affc0372f4157e60d295a2a423079490855f1895217dc10d55efaeaa51a43f9542190320014a1051b5837246d2af1c5052685575625485f71801574e38086ef0ac95736adb82b51bf129b606f802a8cd329b433454198dba50624fdd6d10ce627eaae0c55b0a0a531499c55b7857e3d2aad3c2b925ad568628392d7806a4b5c2744cad87a6246c6565599834a389aac0c2fd05ea062aabec1912519559611e843904815576a4d9308aa6b054cb4b5041875a06b4a804d41834a06840c88dad20823e92125c24d25f104be1d68047049a0c0c91683752b3a092c207952f19fe49ec6a09535025a04ba310c7690c421a6a15ec2bd094e0d62aacd57f0ffe48aaaa9d0a7237555462d89720aa9b37d4abd8dfcaa7f0084a9f54dba9b622a2a5fc7630f961f343298205297e1a6aa2ecf8f1fa64464824543d8c1651728e5d37b287a041a8cac0c12329350e6a19414a32b46548e59497066e075c013882aaa971cd427b52bda57a1b0a25bc4b72ee95386a7081b70bd9518e8e1818aa58b06dc9624613834a5d4a2ecc0552166229c0529463282916963b185671f8617642a987cb0e7e1692124c613049154ae3128e58aa53182c19b94972a43052cabb4def80aa37baa87c625209553f69238e1aa8735cbca1c54f9ab4251f25d9c76b1b6d0cfe19f8bb2849f0b2cb5e824ea9e3104cb5854df89ee57c435844a59ce604ec252818aa99f1ea450154bf8a3e48f2620cc4102fd523e28f869ea91b053472b51e38ed6478a278c7330e6a13c2a42d5830315))) (q (ReplayFast.packedGroup 6 0x23f62fa96e886cb141447e422984520d929bfc25126fd0c8e1e38322a97f1b5ca5f45a58ba616929dbc6a5276d096626d8258add31b54b7454f9834e53e2462c55b118921be369886eb1cf5dd47d758e5ab02476aa70c6cb29c15076bd592550012507292ac6830d960bf492a545b819a1834372945ab1c7607c723579989b600e434182fb0c565e62b5cc03905f636d4b5c58e1a69e39a2c6fd1c31c6d63761778d928037002400d58dbaf2e39fac6cc7631f69635ebd59076b00f0524c038fb4a9ef206445494f6b1ab380c33e8f04b1a7607c73358d1b03e3992c67d81f20153d2609881b7005e3d22c41d81f2065540e17e809ca7bf1b4c34182f324ed23be1ec86492a0521460a28cd6856f0c4c8ae93df31050a360e181b91d85016615a86d305de016400088ee80b30ad418986d305de214202bc627008218f429286830d9623f402c9883261623ac358885b09060a3402b82b6a2c71b3c8b158cd984e44cc61258cb9e063ba42518ef290a323bc1a9800f10a2218202cc8fd31061494365863d0d061ac4241930b00aa016418a48fd8c4623f2c64c67d1ffd4c7e2808cdc97130b9498f802a867f0cfc5c456bf8aee07a4b5f545b899a516ac63c66f018d63168fb8fbcb187062c3b3813ab18306ec57c58bf85f2156c0d194c4b17b61c46db485190a23bda414c55b105162ee2d88ebeab933a541798e96aa2b57247755505aa2a5412c5cc4cd083962de82f82c4b16b003c77b58b38602103c98351dfad460dd48ef58af82424fdc90f561583220684c57928c8baf42cc2eb55ab9c260c4c73a4b8997122db2595d5ab2c290e9e1268b2b06060e9caef555380e225629e5d59d2aa52e269e58b88902f0afc40b44f989f24c0240bc031102d5bae19e82bf2dd562c60a9823e82a302cc00f81509b1b443c035801f004a44acbff81ab082236c46c658afa23238aa415d517105552ce8878575296562b69d99234b157052470158a9829237f28c5c1a72315516ea2d943d2e0a0e0421c823cb14f06440c98dfcb14b06dc9de589da31252a248ec191123952561939494b1330ec43855893830206248fa8ec0b11706dc8aa5877808e29b2affd2471cb1533617e95fe91c303540e4816911c25332c3ad2471a665f72b05d247208d40fe1bb8adc8f970bec17e903e8ca71ac432987ca886f10dcb05587380e22d02c37c2b91ff561a601797aaa2831bc48a0586784c23a12a70c4dd0b6202443418521106e319447d88a90c7a51549ba86b1001a159c3be94e0adab203441a96d528d15a560cd81a11c4152ce02494e688d306a4260830108265a54234872729661dc29d7c049275d61960dc8914b097038c0da897c84ab0954170569583525a52c24c5a50bb52ece3b18bb2b083491c770583d85fa60bac1dcd331de960e63be92c8b06f0c7cbf84b8d85fa2e322fec5750bfa167ac19c0670af215d46d554e58b565392b4fd2471e814c666be9046a5db15d472d482981aa00fc2d881890b8e4ab4976820b105148c698c960290d31b3cc2d831311ee21a491854c58ed618aca0d94c51146147cb4f54c5a98a506ab57c2b50c4a5abac18c1c92c2d60be8d5851f171960a63b588131022464c87298292d655dd621a977481cf24ac20c80e6af335e64a0d582b85d248a2a59d4b326b5609e17a89fcb03f0bd421a8098b03b3674169581ba2165ca2ae4c2f305ea3bd225cc4b90fcd1f763ee95c890af0bcc1ce82b50c4a215ac0ac4e32e51549e37686fb0aca549abf7c62723ed21be282886eafd31894977541984b65062befd52f2b394c5698a92aca51706843b192b119f2204428f928a905f1ddc20b87708e4b2ccc3928d80828316c406a92fd2546172c07880f308fa0f94442882f02815f6e25e84b107b9585e0c886e9000a585a614c4fd2b7630a2390c6230e415f4e318802aaf9f076cbe5c1a904795f063118424ae5f1b643119156886b5e8440942f186261b3c1788819103e460c4338daf086a0d52a9bc6d90d45176629385d897a754dc8df43b187622f4a91dc0392475319e0d28c66929706944a549c1ae5e2702a20d44101354b1e96386a0af7b2334b3857b982a606b412057ab8d965642bd3c50929594316abd90c4af43240cafc571d866a5c7490b57778a023702bbac2f5256128161628a0483ff545c0ff576d85de0bd476e50c5a94a4312a83c18f1016541abb4cc1d0145431665090c4a6334fc498c9696aecb0bbc9b8800f28e9458e3419162aebb1b645844aed8db22bb2badc62313f95d46068839919295d060cb96ca8a9716a42a585a6ae73531c4699338aa7f136ca9f92caae6f1414b6e573389b65ccab9ac33316c55ccea9f940e814f2064053572f8fda122c3f25721a3c6469cb94454b8a9604b2b8cc89b26754316209846c8baf175c862552d8db254b2b8ac52b28155c3e0d382389aa3202c4088d5121ca1a3cb14564b88c205daa05c02f2c952dbe0d78b6e95db0bcc57645d7a1ee175ca0557099f72037c7f84ef7856a189477b56fb8c4a5862b75c2d513355b6e54f973522d953e69f894f895cb1fb457287eaadaf1db47785173a2e6616aacaca9f2b1215cc3b64b8d834a56549384b7196e20d145c6552d8c4a54b2b63c1c3242939863418e60ad6f090ca3a555f8b56066c2f9955e9e473c8c0da56ab8d0e237aabac02f2ae9) (q (ReplayFast.packedGroup 6 0x43942ad819702b6500c70192ed1c0d0bae04f851109b236741758edd0c4a502405d8eff1d9e14ac0e18c491dd20bbc15a8c9d0dbe5a6c7814c4981763b3ca048eff2f66159c28880cb26562b4478189f7280261c2175c6230a22367426c809f05d63a9ca0480bb1d623a940e18c491d520bbc15a8c9d0dbe5a6c75a4c49a8123ac405d8ea503865ecc2bc8511013e032c371932b0a863ad42c386d71cae556c58442eb8c4656d432097b300c21cf426c85111892502405d8573193265841778e271da6337c95682eb056a1b644518dad2d36219c78683590c0e1b7c24d96d69c4f326417786231b3a4b4465f855b05d6364c7668ed70eda181c36f8ef1270254b264ec6d92a5a2c247e782d299333b249688ee09893188c030873d09b25ecc288833d01961b8c3198543281202ec2bc932b0b0e023462482cf21460c9424986c5217e05fc0d78b3512e922be0e1942c86eb325cc59948c81cf491c1ba80e71c4e38a47328c9f1936143c01b82f523b2367440590b3115e15d42fd910f00921b64bc38e7f30a64a2c72585530bda052cb1048af9c5200dc8ec881121ca143c17a8c9d193213b473d93831c7655ec7378c672d8e1dacb358e4b2c5239fc30485530aae157436f97950db21dac8d586850d0e1ff4457850d18722abc110822d30861f442d44e278a1e659c969880b2166389c88780492f0e6574718996d8ec65cbacb5c6db2515389ecb392d310166574716979b1c3e55ec71399698ed65cbacb3d95d1c496596805861120cd039e07397b2a5bf003c25540e78af2018439e804501ce4b7c50259639f3e18447bf595f8c464c5a1bad24706ea657c6ff5305a806234444f9304b2bf37cc2ad86232da24ab2aeec50f013e033c6fb92d11c0615d42fd8cb9abba4b6a1bac04500c25ecc39e83750af2335ccaf437580c21cf4bd98511281202ec2bc996132c66594b6392d11d5632e41ba59658af25024030873d008a337ccaf59638af2018439e8045197e657acb0ceed1d963aa413c86230b5617cc2e348d391a6500a968d62725a1657e50280e78666039c8dd595d8c4647dacadc4db14ee226c9825959ac7639aacabce6d1ddd53e602394f900d629b2caac6ff0eae15a2ca9c40507b96546b4b8225222d4f6600f802527b24ea2ca7c51923a536063798d80b29b1dac17e95032346204428f90e524e1652e2d58b8cb2934394c3857e985de5fa2ca3c6d70e555a2e04d94b12d1655f2ca2ce652afa39e417a809b0bb2202aca1d8e5238653de0179755239a3f629b3c80b114e2034a7b936729ad54e6a9c95feb2830cf45d285cf012e5d546a0812328b94b6601b80d516ee4b643f7593f89825e3a7a4cf49048164f66ff8ee9057e3b74b8584d905aa54b4c9dc9970a7e2ca2b7ec0350096205440491db31ca52a49c9807705d2060409882ad2dfa55ec21b59378a4e64dac9cc527113622744539937a9ee4d9c5bd42c985922dea194c723227d048e30186e323ae0334260830502460ca2c9ad52d0dbe381ab68d2471bf6188c36c8fc71bfa55ec91696d11be964ce0d694b8b26300bc8e682bf24d25422c97c6df1dad436e86d87f2a58f359ca58809b1f060694c8a9014a0e32e3480a4c4180663fea1bac3752fbd2bde66199152af648b475296d10fe52bd6ac0907103151a6e3b186d70d352bc6017876b258e46aa50cc4131881282e36b8cf88bbb30742ee438595e22bdc3388af48407080c5058a1914b90ca61c0838506520b0a656c7e1195a51fac96c76b2dcd64ae77c96c71e1564a61a28994a607144498151498312066c7624aa183364522547ca710a822a84547834514f1286609882151431649e0dc81c31fe913e636f860109f2150ac92c7950a7214dc24985eab24706c475e896eb243380cb638dfcb23f0cf4ac082f31bf964766fa8e07323706e4c8844f98dbe1e3430084f90d81646665d8cbd1d8e1b6409784a90ec65abc75c5917a74e3fb2c8ad22d072604bac89c2b514f564460c497fd119e57c257cc6df1e0526164c28af90a822bf2507c09f244651047f3498b8db25aba4c1c39f141e1e1a4c0c98b13020d3c4c15609a4f658240454a1994322bcc1078a64a6a71b7c9a9590fb0a63eeabc3c6010f1a4824bc385eab21b0c84be2861721e145268a4809aa6af4d5c846590ba1ce5792c84ce471c96641e21a92d2b20b3e0c7678037319d5dd66fb97751c41501e2888061280d640e0cd8278b20318c4c5758ff9cc615044ed57338b565ccac7ed4a5031559ee71a8435303e0bd42b5861b005a5f6404d82ad033246c47d2540f8a5a070cb3d940eb1f716ac77f58f98d9627e2c7bc31305ea24d2c7ac145193563cea6994b11c513cae7959178b1e30c24bf8441586021052c77c09b31db42b4b0c58eb83320bf43b291a2b1d3070ca204b89a1622e22bd4c1c110fd515ea24881928ad4bae02a92eaa913607c833517b9b5a5ea484948b39cfe39bc30991a7116543dec6880371c5140eec2d876b20751d2e18986830d9e43dc34f83e906aa52248bd874a9bcb1a0c6f25847b0be38da0a0c18d02815b5eb8296d6a97f17dca5f45d78a5a175aacac5012b295bae03696eaa46306ac91856af85de5abaa6cc20129b14ede3d093b69213044c484558f8286563abb4c039308d5ba62959768a553141495454c585f2531242bc6d910ad) (ReplayFast.packedGroup 6 0x2bde01b946914be202a3adc0e7011e0bac73c80550a4e38a43ad8e650b5637fc01b91d909560684c36880b1022392c9ce8e3b2166229c87281b7216e61c41848e7f26be1b7c73786c324e218e4970475b80aa1b8c6ff84ab1c961824ab885032bfe0bec87892b10c721d6a370c8ed0d350bae04780e705d61b8450cd75914311b86175808f01ce1b8450cd95d1c551b8637082eb011e2864c438e249433149c9d198871c8e2ac428286232c9e2bd434891f931bd1b86175803b09b6023c07386e123b25d647158d511d01249ec298e888dc30bac04780e70dc238ac7338e8102922bdc72646e189b6621c7128e6915623f1a175c2eb011e039c7008df31bf6156c282933911465b448c98df909b20b54bf4993485d7023c88f8df30ab6491c6fc98bf283637f444d88a11a6642c43bd90e505d637d2123c78d0dc21b143ae832522221d1cb67408f9a36039c1238eab011e024c04f80bb203e402c7c18d611aca2a0c26e852700aa0bd401b94412562204c405880f1022464c85988a721ca42dc184830f061628642e78a5f2f0e1b24812928b19f25fa42ab855d0a3e1a1434388df124e4b6441f87f101a6073a50cc1b72042488c2d59871204a1b7c3618639143213dc80a85d324e13aae07382471a36023c05d8ece811f023c28a8a0f1b7a37048328faf2962614c405908f216622e430386df2ad635ac987908a941f08045418055141e3aac17a93370136510440581b72166297c85b97870612614c7f68539143206d4925c4a524953aae2fd80550a4e08045418f9b296200dc409880b10224e748c988d92166229c87281b72f0e17a42f5813b0ace1df4a5f84f6941f01541008a831a5e0bd499b809b2882283c409880b036e070c44590b3216e0c2450c8dad237e1284c964d2f9f3612ac833408f9d5a1454100809f1dfa61ec568852730323afc69786070dbe023c77f97871cb61e3440d85670d8222ac9554d2f9dd21b641008ad11e0612a43b196af1dba55ec0da8d2d89aa1ddc554408fab5e4eb404793e49a37039c68d424781ce091c75592df1a5a34bc05d8f849a5f02ecbac8f7e9a5b4b7c9cb8d2f1f3a34b428a92d3101642cc45c990f0c0e1b7cab58d6b1f6e4c3ec92878d261e479c72d875d123e05343a387e5260b2ccc2d44d6b8a56070c2f985ab1ad6510a976c0550a4e23e47cf52dfa5be02ecc438f84a5bf047428186e30196621ca69819b26562e8c4088fbb32923eda6a8c1a10ab635448fb4fc78ab647dca588d518b563542755d95d048d2bde2ad986294bf17ec713424781ce091a48cc6230e55091e68d82471d523abc48c85150c461b642828a5f0dbe3ad42fb84a90ec65abc7538af71d6217ec751cc1f2286309257bc1c32d8e6444755957b1d45297e29386d90c46141402a8c2b26d21364476889b2e5213a475580052af64ee475142478176145468d82470b0e3b4431186d90a0a4ab4b3988a31d9a464c57b84d91d9230acbf4992e848f156c0cb8a5f0bf6091c36f8fc7260a3c227e3c6230a0a4ab4414d57f1135091e68d803f14be065c2ad82471dd6188c36c8829255a3b04451889b11423f1c42a90b321ca3bd4a018f092af65e1cc5a8ede848f297c2fd8e271136091a95ec7470b51297e2ad8a5f00aa4af4c4d86df1e1a188c2fb90fe94bf297c2f98f04a57b188c2829445255943fe0cb855b255a5b0445085ab21ca500c7864e2780aa149c85988a7282a42dc0db83092579346e37180cb0a2a2e8c68cd32b19330c8487892c90c2e623a52fcf05032e16ac31185c6923302ec752458781763b2a175c1412e61091e282933882b717cc31196c081cf039c0ad824705d638a472c82fb03424ac4409880b1022464c872858710af399472c84d905aa5fa4a9686df1cfd161e859850f0dc6161c73d85fb221e55c40248e4b2f0e455473f81b72bf65e0a2c3c50f2c4e61c4c6d8e4a85d7056c12380e705d6188c2c38e231c4a0bec969881323264bbc71886df1c4a388c26c82d52a59161e3118e2719323952175c0e702b6091c287814905d6388c71098f328f2202c2a996271c5a15d42fd910f2a361684034840302c50baecae815a848f056c07382472b6a18e4bd9856709b21444bec858730fe502405d8a8332ca0274409919310ce1fd41758f830c223ec2175c2eb1f463ffc42b82b50db243ec1ac867b12321a8a175c66705d63714b2682b50db24bbc1ac86a32126126c3af86070dbe3bc2333c6112091161ebd980610e7a144404f833d01961b8c3198543281202ec2bc932b2916161c5418021011a0b3c851832509261b1485f817f244606bc52f8a670cce29a2624cfa322d5091e073815b18925ecc2b384d90a221a9431194090176657496f8f7f1efa346468d8f8725a6609cb9782b528ea1b6429585ab0aaa156440587630ec216f487f82471172237c2ed830f282d4b7e31192df28f24bb4bb298532e5e1b647df85bd270d4bb63088f9ea5bf18447c94e2785f645aa48cc30f1231327681b82891fa132662ad98269893018439e97b30a220cf406586e30c66150ca0485792656522c2c38023011a0b3c192988f0d890bae96f947482b7039c1758dff01ce0bac6fc8c7f1be618ac287815b1bf60bbcaee92ad317e18244518dfd23264bbc70386df098a3bc43af953682b7143c371815b25d237da0add2ad1142)))) (q (q (ReplayFast.packedGroup 6 0x45c09380311506025c407880306d6407cb18900a86d7023c08b80310592012c09b8073141e48fa093c117011e00c416480ed1506025c40890e5101e200c40590b31026464c2fd804b013e1b8c52f81270a1e57dc8879787324a01a4b8681b703ea4bdc28b8519248e0dac69997dd247a2bc46db41278062025c4078803203e04dc03982b92c15045e08b808f00620b2404780ed02463ba436c82bf19ae33642ff9211024e3bf42878575267a443c96d978d0bce2cec01386bf1f9a1ae417382e117a6114453f41278a125562091ccd70bfe012c06686e32f4657dc28198b91dfa389c78187ff0ec61b5c86e8a011dba048c3bb4117873a023c01880ed0592012c7678ee9026e0afc03987ff100a2124568812707823c0c36f8116873b03b4164808f00963b3c66c8cd70dc617ec56883c130320e7475f851f03d2045c12388cd247a3c0a1e0c2c91d9e03b404785170a4e3bf42ba970d1cb606dc78185f7247a233c85c439d8dc604dc2fd8cd719b200c402598191d7e07a408b88ed0ffe4e34039866f0d36091c78141178bf642cc52f91d331163bf2076c2c9011e012c0768d291a4a3ec4756802f022e3e6c8e682f5057e1b64929880b101e467c85988030616587c0e7c90900e5045e07682c91f623ab408b808f005e012c56f888c822f023c1648ead0a56502c7c140ed886e080404780310592012c04980ed1b86371c77f811720ce473417a82bf0db2494c409880b101e467c23b91932166200c184830b00e604cc09c882310ea0f04441889110860e740e780a30a322bc467c84ac873b16c45bb92d9081614748d741178c12033437195f72ae252c48458503192103b621b8201011e00c4164804b0a5618241ce90af111a24c4b1891cd05ea0afc36c880b101e204449a92532166200c87283090616126cb0f8073036e04c409c823f047606040768d491a9a06ccc388117083e2244a4340ed83025474ba3881311164d7c8df84070832106c29c86c50f361d6c83b876b305203b421f4931a15e14ac0258d97174a3f642d594b10342202c40892f72166229c87281b726b261c4184813b26be1b7c0c591bf0d8649c420c841b0c72174c3ad84f720c92236304852b0592023c06686e32bee55c4281888d18ce24c457cd2472fb924c69e482ad0a56476c49a880b10220c249b490e5126261c4847488d898222340c081a924be025a446cf4904790e761ce84370c120b24047806d1dd20afc36c83b5111a2cec6b48ebe911b3ba415f8cd719b214ac018804b2af63bcc12d81a32b9e0c248df84070832106c4468f030dbe1d6c77e85092c6a48aa1dacee91dba5c2c16a84d9167a54b42f88af8873b10dc30482c9019a1b8cafb9247064243c464c8edd2e1613649d8893122be643477990fd073a0ed49058bda886f023c1648031009610dc65c9021026e4664407880300e60ae415f9049248e419a65cc08f00620b24025806d013e42bc25587f31506025c40890e530e2409436f860706d6033c80595f72c62407a1b5ca83248e34cc26c8fa31ffe5f740da8975150e0ae41b58a7a886f023c164843698df61c47f644379dfe5a9476742c9859231bc21b808f197205247e34cb99d56180c06686e32bee150c7578503327243b2637c4370592023c036809f0bf631bcc0980cf197218a47368f9c9973142c30f4c6f811e10dc73680331d52491c75348d391a6139a21bd95d086d18a62878575197110de164808f0bf618a421b850f0aea4b6c8878d9d225617b431c8e6d21da188c285814511464ea40a587f51f9a16842d3988d0e7e1d1c1fb8b290cf24ed415c86d71dc910de876889b114e142c73685fb18de3bac279856729923aec21b85b12cea57040db9453188931be876889b114e228c8c9889d0a16188c2fd80cd0dc6150cc9b98b91e121d8c36b869b0d4659cc3488ef51a6631ba439c6e32ae118a616485fb011e18a42ba970d1cb606dc87686230a16228c44d93f5232642cc76b994f0d3518a628593f510e63b4230fd57f2e7d07a60f496128b5f18a430f85ae90e7141c41493388eb3505485b939310e65422164c08f0eb20b247368f9f30263ac2164c759011e0b24c098fc79cda43b49a7850b114a5bf47c642c985923aae7368ea8859314ac75580cd0dc61824afb8eaf059243b2755c6e30b5614ac75285f32c8e070c40e88dd1aa360e42f04759b2ba1d622d7c5cd0b9617e42d785ad27f12bde17a996a8eb31d640478af71a3739b47764b379cda403a57bc08f0eb22bdc06686e30c1255c4afb85031e0a4ce429382c99136229c1644af7b1423b4a3acd4a70eb11d6e36f86090a1e36743ad4759811e346c57b86df0eb12bde2ad8e6d0fc700d409d8c450a161f8a3acc08f15ee346c73687588eb7052c5b184cb0e8e4bcc77847598ab601b487686230a162284b9c875b21ca062c75d8fc32af6104c09d8f4b05aa13643ac84c516522cdc5998b149a372bdc06686e30a561824ab895f70a064ce4b9c875b1136229c87886392af260ec7604af7ad4a39b42858ecb2e721d6ca3b8ecc8eb70724b3a42eb8a164e42073c04b0a164d1a047c0e7011e0bac7148e790eb639ec2fd8dff006e2bdc73291d91026202c8c9888b2166176442b90b70f1a09341848e7f05ce567420392991cdd2bde6ff85fb0dc62bdc72595710a064d9c95882fb2bfd) (q (ReplayFast.packedGroup 6 0xb145c046e1a2fa33fa27cc09f1bee37ec067991d0db2188c36f84f9285627c22d2c42f011d10b672d8d8723cd0efe1e88633197607d48f38ce9197e608cc884211811e106c0bc8211197e37dc6618ecb087e52947688ecd0c461b6428297272e523b24476842314bd0846047817908360efc31184d9294a541418382110dbe13542528b8a842317ec5cb809f1356033ca0481571456082c108821515ce2a1c5c584d5085a0ff43c6920d0fc90efe0bc809f011e106ca5283bf0dbe1ddc26a84231bf6033c9328e06884702042fd91d703d214e4c5b92ce877f023c0bc841b013e17eca5285a5077e033cafb8e00877f011c2fd91d703d2037ca04851502ae2e8c66d83bf2e7a6494162878d084653d43f083ab2a8916960bc841b011e529452f88ed0b4a37ec6fe86230c6b1b64b9445a59136011c2fd91d701be14540ab8ba3324a0934a7f807f2d9a53d48fd83ab0aa6486c30d850509c9108e2d283910726108a2d2c157008e0b14893943129e9108e3818cd322ee1de4211454b8bee1b5c610441b82f2027c20d86e30a961a2c2d2809f0dc61a2c371851d04c218d21bec30906f91a2e2fd850f2bee443cc92806903ea5c3231acec11e124f3cbfe454b82f217ec37191d708360cf40a2808f087e152c2d2c51d1da1152e047833d028a17ec37191d7087e07a42a58247077d10fe2fd80e10a1e10fa1dfcf090c460efa2a5c6e30a3b297cb9f443f8aea5eec96d85e7259a19043c9441b82f217ec3718ba91bee188c20d8e070bee1b5c3b18c4f2286316a20dc6e317521e3458b8e010a0a4d4a1dfc5f70dae1d8c6278c5b0e4620ba0bcc179077e39b4765924700663b221dfc179077e346c20d8178877f0efc20dd647103222748764415a5920c84c5984150f350f067368eca877f00ccc20438f89b64ae2146ce6d1dd508cea52808e82f3023c04f838f02f2033c7018df71bf6070cc9085f3294a07dcc8e8607130d05e6047809f02ae08cc2c38cc31da616ac0bc81f70fe6307414699151d7a06c48748a6b0eee1b7c5e98333065e44d45639438851b023c0ab85151d9218ac1468ed70dbe106a146c2ef0c56010c3b186db25de364c39596dd11e2154c0c083bf23f905e61198ed30b0e023c0ab804301be5294766828d036e10fc1838ec90782181c0bc8181298a154c939954e887f529476680df02ae14544958ed10c461b64282972911da23c447988a7113e439445f953d09ca16942b385531dae181c2d0428d8466161c04f808f294a3b3417990e9198632fc28a828d060e3b2431583c10dbe10fc5738ae90e46482c31a443f81be055c0218fcf092658221e0cecd05e643a43bb84d51dae128c5c7428da94a43a406f80430a2a0934495805d1da2556c36c850515fa2bfc36f8776846708cc146809f03ee023c0ab80430a2a0f047618eed19c2337c0c499111e1a1b7c303843f322a09340d88dad17a6080c3b58333232229ac50287db0a9510fe36f8ee10c56106e26c975c878308cc146809f03ee106c75e81b10be629941e086071ce6135452e441b84660a3404f81f7011e17cc20d842f0c4613644c48b030a825d7221bceb932223b92217d9152a8e1bb47b5441b8be6023c0a28ccf1d7606240978ed9226a18ac46697fd0276181c26c8b028467023c06f815700861454a52841b1dda36b40ce84a105e61dac21783071dc253142a98107021657f42d4860704661ddc5c7442f9b5a1dac77682f301be24ac78286230db25ca4a7d88f306122224b7391be8837023ca52809f038617cc1e096c708360c1ca828edb0c5613644d58b970db215045d0441b81be010c28a824d1256017477a955b0db214144c243c1838614ac0c59583119a42cc45c89f70ace5ecca0a8eea871f136c0478093013e1b8c1c78e031bee14ac0e185f30b560f0446695831bfa52940fb8df503125ff4b228e070ebe181c2618b050fd21a2c3be842e878314ac1cec8b91aa10e3e371808f0a2a010c0ab80cb2ad64c0c64c42c994ee1b82142c5f509522bca0aec5051c7904ce02a85271cf623e472541278a1e39e208bc5f302b903b62849368811f0b2404780ed022e34ac69385fb1d5a00bc09381331f5e143c2ba933d221e36742f68b3b1eea4ea40a580970b6258842d388110aa61d1c87298d90b9504ce1648117024e023c756802f01da17ecb1885091f361b8c9b38d7f3281049e047811705923ab401780ed1f0651a440581271f5e58c452f86e31f35049e047811705923ab40178f8301da51a440890e5101642cc54185fb00965e1c7da91552f0606dc28b92f6822f049c100808f022e00c407682c9009601b42ff839d2962204c405880f10221fd4859880321ca0e3c099850f0aea4cf4895910f1b3a4b6cbc385ed1676007c01386392b860f0415f8073026258842d38553311a1cfc89e918f0cf60a143128af720990f0699e820702763f640a587630b6247c4b1041398aa65882099c0312962203c401880b2166204c4339193009641946df8dbb05ea0afc36c807306a65e1c0998139061e0c2c847882315ee4b742ab855d0d0a5aaa1c7c0312962203c401880b216242cc2e7804b0126137485b838f061258c428493951b2a1d6481991dd25450e762ff80cd0dc6150cafb8503296206849b3836b9b42582a093c0ed011e01b404f85fb024e033c314808f0592) (ReplayFast.packedGroup 6 0x48c311803509d2228c44d889d2326229cc9b8edf1e123bd43b186d705f25b4a101cdff1bf262a41148e068227007404781790c1202ec0a981ad112a080c26c8113049264f42848efc849313fc16a8623051a141cc9d4203811e05e40a98609112a06b400e80bb05aa136408982031dd254b476e4203817613fca92862309f1044e26c84231bfd00760ff81790c12023c0a983b50dbe007428785752c424b6c88785a722fe158c89f913d276900761da86df0d92491c047817903fe44642e786090176549400e811304063ba477e98cb04b60afc29395cf06b20c2442f81c7849a0b9c85385d88227024c6ff8dfb18fa647c6fe8e011bea136c62686230d46064c29385050b6223b447893412162229c43b889f2a7a1a1434384e90e6a00140e3401d876a1b7c0409247011e05e405d8153035a0ec41d6814307ce007466c83be803b054c82080d12e46154ca928257012600d414685270a0e0074273889b114a229c4048b7b0526149c45384f121660e3485b941500ea5424240811307de09221f3c08f02860eb40d68c83077f33ccbef83030ee212f423943b5a48e023c02381ff02f2182405d815323ae0ed428785752c42367496d910f0bda169c2b1913f06ba4f64bc683f70802551491443b5a48e023c023817903fe02ec1ae83bf1bfe3ba477e8a5f057e142442f93531e060ed4a0c8ef2877f0efc1f3851d05190f9e05d8dfb1bfa380431186d92e52297c47643bf81760ed60a981ad07620eb4b5e95472b3a33cc1f3942b073b1dc4b8841ff873a05e405d81ff076a3bcc6ff8ee905e60efc1838edd0566136416a970b16210efe0478179076a3bfc29580bb1bfe012c1ce8ee903fe3bcc179860902a643f436c82bf2b9e0c241df86df0eee632c78185f1168a442460243bfa242011c5e981a701be4d6c42696ff0c6e09c45ae43b583fe0e740bc80bb076a0c1ca8284d905aa188c27f8b10876b07fc1ce81790176023c0a9804706ba0ed468d83bf1cda143c895824d21da062c44d965f29f23aea1dfce6d011e0a34283804721da226c45090e526d21b7c3f1813b0aa661c44268c68876b02ec02381531c0637ec6fe86230db25ca447688f12162227c12683b50a0a380405d8c832cbe53e46fa43b589d21394002855311d221346fa41ff873a05e430480bb077e37fc77f8ee903fe3b7415983b4877f05e404781ad073a182405d81ff09b20b5431183bf0a1e13fc59e8b290a160b547018dfb1bf217c4c9a44ffab9a3d2a1dfc6232a4a108c1df84f9ab420a32211c62305aa37ec6fc8e0105de0ad436c850514f62cf42e096dc83ff05e404781ad073a182405d8153013e5a5c0a1904100520e5cace96bd03fe0cbca1297db04750f060a99041072e00940a183ad2d2e06b41d886090176143c89584ff1b3a44fcbed93bb0476461c16c439d82f2182404780cd0dc657dc119c1532efa0c8496490f11932185ca1e878905ce069ca4942298dae5c9a0c3c2b3000d05e61e0839d02f23b3c77482331de612842118ebf0372061c36c90fd036234b436f920912f229a41148aa4884705e4767839d1dd208cc77984a104b6335c66c83c10bf6023c21f8efd084637fc15f85090db20d64abf885e8847023c82f8cd719b210fc77e90fd0bf607a406f8ee904b6010c0ab86d92d5e53ec76e8309049a108c0fa973d058a1b0c53683ab227e4ed2119c1791d9e0e7477483c1013e08cc75f81b90b620624c888f030dbe1a2c77e91b51a86297c2038017000a213c9168ef71db910de250876b13150f061ce81791d9e3ba477f81c307824854779441b8bea3c0a1e0c1791d9e3bfc0e1839d1dd2027c11981f71d7e17ccc888f030dbe181c36c8b04873b05e404f86e31d9e0e741e08ef308363afc34581b91dfa297c4228261186a3c0a20dc179011e491c76e839d0dc62ea46ff8cd719b210fc77e8a5f0ffe4e521e0c179073a1b8c767809f04663afc3458efd14be2334bfe82611e050e760bc8ecf1dfe0f0477981c30a561b8c2f985ab2b060e7446643c182f2491c7678eff038614ac352809f083e08cc0fb8ebf0b660f046ff9647103220748f5883511ba17ccbfe94612b490f063718515019655acb8584d91e061b5c58442a380663f42108c77709aa04ec252923683eb543416283dd24f6526c15190df055505e620d8179011e027c0fa806d019e10dc10883c1013e01b4067854b051a141c9a984f903623af4925454b8bf618a227cc04b0a0e551cb5e861b055a4b5a21bc06d0c46136416a8997077f01b4adb421182f217ec8eb841b03ea01b4047804706ba10fc101c50b0c3e0a320fac1790836084404781f50c46136410181b11d7a54141838a86840717ec31184f92812080c36486df077e3b2c7688ed71d921d8c1779736877f14541df8ec11e12646c77543bf8a4e01541df991903724ee421b801705de433a1dfc13b0bee141460f420389f2502404f8ba3324a10b41018ed11d92297cb8c42038a2a50242fd8203077e3b04c8d8f08877f297c44d88cd32325ff499d8ee4840704ec77585050a9507d60bc841b0422023c2fd809f008e13e40ab85a503623af41df86df0eee135412681f504063b2c76b8ecd21d2128c55441f5aa2e4be40fa43bf836217ec27c81570a2a4d2c023809f174664941268bd3077e0cbca1c86e10bd617a4b0986bf0b02))) (q (ReplayFast.packedGroup 6 0x13e673f98531c9507d68058e6502761424a35819b0bee00bc3b188130eaa4f24ab991930cae3f120e3c01d072e03b436f86e3011e0a4c28a81570d9213e417a81f50bf64d2c28e84110136204c4059193038e645c81241c7a16642dc18482f5011e614c9778fa3322a071a28ec08f01da0e5c37186df0a3a4094a5285390eee13542528569a48636da28ec08f01da0e5c37186df0ec6529429c877709aa2c044e641f585ea0a4c2b498530a3a07d48104569a04a424c0cd98e88a3b614c81094a50b5617c483844f9a01604ec21185f7307a63f2278c19100aa2b7c1f3c0051bdd0e5e076801d072e1b8c36f83e7017600ec2d282f523b2204c8c986231cda4bbc74243e781da1b7c3718397003a023c1f385a51cda3934273d8531d090f9e36f85150dc614d427843bfa47a147c34d439781da0e5c047801d0dc61b7c30481530a0a39dc48693a1113656040c090b3114e0ec4a0a953d036e159c11c823b0a7e35142d3439781da00741cb85fb0a0a20a473b4397803a1b8c36f808f0a0a39dc9d083971136060485988a7216e5054a6b8309036e18e4595439780aa58ec4808e77121a226c17490b3216e5ba41849121206d07fe28283bf272252948c441f58822436a076c01d01da07d40ff8dbd1936149cb18842b174e608497b41ff83ea03b400e808f028a0cf427c41f5803a03b41c88397011e010c0ab86332cca04142a9818132be36f405d82f5288260846b140ed803a023c07481ff03ea139c0768e791b7e36ec36c804b005e473415f82f5233e494c409880b101e0c2418591932166200c039890923a6587c28c908b25ba440c84740ed89ce0f9c00e81ff03ea0bd40768a5f10164734b4540ed803a139c17a808f01da0f9c0ff81f50c1258c473d851d0a064da4476880b10ae026cabe81a52a6a39ba28ec08f0a861474859979b282a4b1471d451d91da202c42b809b030255f40d299511cdd139e07683e7003a07fc0fa950b20ca399428484e720ce297c405994289cf0074017808f15be4da47ec880b23b66394a9a987e87cf07fc07681f507ce027c00e80cf09ce39e414997d73261139e00e82f52c62392caf2880b14be11cc73d43e7803a41948058e650a4e51aca05880b14be419a0fac0bb013e0074076851503fe023c0fa9065203e0a4c36c82f52bca181cab588131016219c85988b91ad6422cc92878d09ce09262b4920b00f907d600e808f008607fc28e82f504922e8c52f99251016026c1f381810822093406f805d2d8607d2124c51d03fe007407682f50db2145412485c317260c1c9b4880b2bca4b1a2e1c6d905ea015429385c3202a40840d2983d2882026c2e988131016464c45397290caa13da2e1c6d905ea066caf294411026070c8c98dad318e5ca2124c01d013e03b40ff808f06d6488c124451d803a03b40ff808f2016108c28e8a5f10160ed4af2451d803a402c04f819b0846023c1b590672b0263a20ffc0ed003a023c0ff84f98a3a13e430486230b4a5cbc36c8e6d304e1d7c2a985c30ed62adc0d68e708b4b399c28590ed269e2294b7e90348a3b007404f80cf09f2188c28e85fb0a86140c9c7963b0336403228ec51d1cda4b4c7408e4d08e6202a28ed00d1cce5c5483644f98a0a511473b43b5a94a56020ffc0bb011e007407681ff0a2a027c1da85fb17466494278878d23ce4c0427385690eba1bfc905891f240e0ff43f244f18c4613c4806996d205513c60ab804329a6066c40593172162154c2d4913d0216034406f95331fb6614c7f944e7a94a10b21dac09f076a0dacac095311026464c31184e7201a18d480b44e7ab0254c440584731b5a65a48364473917242cc6b543b58452204c4059193216642c445c83b505ea43d428c84730fe65e6c81344739ad644347f741ff83fe0efeac0975683ff027c1df836b03fd0efe52f880b294a08a21b5c51502ae010c06f9231035652ec0bc950d2c1107feb29822881db007404780ed02a607fc1df86092ae2225428184731cf241dc0d2836a88e703b41df8609019a55c4281808f02a6225400e81ff15f211cc737823326ce54e2239cc9123b50efe05d80ec83ff4bec08e40ed803a03b423981ff077e204c405880f1022464c52f880321ca39e480f804b321a2be483b8af10a3e5e0c130908e877f491cc8697dd077d12062848e4a88e703b400e811d03fe621cc8684730a163932239c19b0a16188c7388a630bee619a110c7630bee4aba0ffcba901db0074239848103fe643457c8221101642cca0a84e7038603b472544e7a6d2142473d4481823a64342828481248e1f2a240d5311016203c85988b9113e12046b590ed1c9912068768e8088e714540658d18885f149c02a91688847402c9d38fd88823066ca2743ef85ea0bec81a43e7a8f6026c0cd8ffe877f51ec8ed8e58876b3f6cbcd906c871b06acb334293a03e4194c29908e8493023ca0a8819101a51ec217987f1ffe4cdc7e9422980764764c4e4221a3b62af404d42039ac663d4a058dc483ff407c84597151cf105e6208849302ed048e2a99316803b023c0bc81ff003a044e287910f003e00940a986090aea169c2a5970d1cb6088489e8104803b00740bc80bb0226048c37182028247044c00e81790176048c101c30705aa13fc26c9505302e2c42091c113003a05e40ff8609017655c428198b90406) (q (ReplayFast.packedGroup 6 0x544418d85532295031e047801d01da0284063850f0c1221cc6a7817925a6202c1018ca72f36321a101c08f003a03b405080c71a9e143c3048873013e55f40bc8203041665a46d6420b8a1e18244398d4f035a0f0431182d509b2644c72e4203818e353c287860910e6027cabe817925a62044872880b02a65e6cc388e430dbe080ca7199691c71080e8c3849316c505e673494ab1c6d03f6304815303b2143c0d3966722562d8c1e48bcd10e636746a793d9097a0ea408482d502e21012063c1a72cce03f4304815303b2069c2878b630c46031cc1340fd8c12054c0ec81a70a1e21cc8958d4f040e2d8c1e48bcd1caa51e4063c553109a04242d483a91a3d0286076809f018e03f405080cf0a95028607680fd003a031c050808f01d2027c0bc850f0dc644ac345843f18f2358c1c6820b1b5105e664f8c9b0dc608a207ec01d014203f407680c7013e033c0bc850f048a00bc0258269051e2b7c10187f284d3408483398532125080e00e80a101fa03b4063809f019e05e42878245051e402c17a90252b8647349298813160255ec8c98fa325dd05e67328e4b0a1e0914c298e7e81fb007407e80ed01421b8c0bc8411013e488c97b852b011e37147f48517005e57bc40590b102d203448599519061240846e3881121ca143c89580e9041648f46d690930c0e130c77886c30d8a1d7c3b787570c824d742e54179803a028407e86e301da023c074809f040637146e3902102f236b4105d46b102243944078803101642cc409888b2326066c017804b05fa1dac57885190a3e4bdcac58053171a172c106820b088201cc38c83e28407007407680a1018e03f4371850f067a023c04f852b040605e400e80ed051e028480a81a50b563674895808f06d6202c40890b321ca4d64184876b2ea62e34b1490250bde09a20bcc50f02f10daec3a91da81fb007406380a101da023c0748e4b1cf6143c0e1819b0be6618c3089627108a233410d82192c8a0fac38980fc814303b4047809f01420a4e287912b0a9653b419e86e3028a08a621f868a814303b4287801d018e027c05080cf048a0dac114880b1022439414993c704510a4e8b082930fe65e6c7274293ac4e0a4a1b5c0ed0a1e031c04f801d0142033c122836b2c7a2cdc7368c41027655ec2f886d72b0260bc0c5436b81da143c063809f003a0284067824506d6391ccb68e5286d703b4287801d29a6202cb1389271cd1091636f956a8143007406380ed011e09140509813013e07dc8b08e4f0c46307492384d91c8a299c17d81b106022b9a050d813067a0514371850f1b3a44ac8b094a91016204485990b121ca59dc239923d1c7e3a24a9981b90c46181c00680a1262e0c24134c55304d21b12149ce892cee48f2122c01d01da031c04782453026393c19e81450a1e44ac31186e31b3a529472482fd034a5a1453189fd1ca617bc2a992c904d31e3c5b193b32579091600e9813003a0cf40a280ed0a1e1b8c08e803b018e023c04f94d30336204c405919310aa42cc2398ca9194a188c98b85590aaa491c72e82fb02f236b43b586a1241e146434286870cea014c37590ab000e003c122839b2f524e720bcc0df225606acb0181791f9e30f20e3c7430bf9031e0e380ed2f66159c0479389055a144caaa9409003a09a40658293018e40843f9950720290a4e076808f2aaa027c00e81c728125ecc2b382692446032c149900b20421fcc17a852b2c2d0a4e04780ed24ea144cbd985732aaa032c2b39409003a18446e2906730a607d48494269a7120ab4aaa80610a26502406f94ff0486529406580c7201651d44958ffe818f18448338dad0db2031a0fac6df0c0e073e25996d6838f03b428995b30c725ecc2b3808f27120ab40ab9409003a071c0e782f525a6204c405919310ce1fd485888b903ea1b6431190f52e5e0d64c13867b0a32147c38983ed0f76154c39f87410b52245c2f786071102102c2ee902f2b4a3fda0fad5550a720bd4969881300c2010c8d28867013e4e24156851328120dac0fa86070db25cbc1ac875f2c1907d696988130fea219c17a95b30c721b64311972f06b20d4c33d84a50ed61c420e7c08f01da555429c81c7040e023c00e80ed2f6615e42b98513225649d40e7860703ea462431193170aa6553c3a187470e161e24b3c41f5840e027c030938902ae010ca0480df06d653fc0c581a50c464c5c2a9954f021609a4afe41cf838e081c047801d01da027c28995b30c724e241568157281204ec0e7836b0452462440988110dae188c3fa90e50cf64c5c39f85530b5217bc3b191ff2d063f720e7c13b0eee1354ac0818b31865a1480784a50dae303a0e3c0ed011e032caaa40ed803a023c07480ed0d920e5c37186df038e02ec0fa8e791b7e36ec832908f009600bc15f91cd05ea1d8c405880f24a6467c48590b310060c2c0e780a283eb007407686e3072e071c05d808f0c12054c36f86c903ea0bd4b1882931c7655f4278809b1cf6204cca291930d7a4f2c42b42939cfe1d8c0a99119034e39ec2f8983d1cde54d41d884d92a5620bc62841f580aa149c37182010dbe023c0748d951b223994284802f03ea0a4c7ec94f70322368a149c047027644640d380df03b255ecb7f935b0f361ddc0c5913d034a63fa0fad87f1b0640ca0e3c0ed0dbe1b8c1cb86c9003a071c14981f52c62) (ReplayFast.packedGroup 6 0x1026cae801d211a14b4029803728d261944058fe721661a0ca72908b081239e48bc83092fe2635a204cba90d925644949931880a7657407480530812639c832440980a6657402a852d032a00dc0749469273a202c0db90b3114e435c69785fb061717a40e0c5670c7a13da029c01d32ba423401b9469101642cca0a81c1036e229c2938055089a23e402990b71026219c8c9801d070e12bccae906921220c2c2fd82f530a617a4abf85eb212a159c27b855d0b86059436c82bd0caa198c411972906b2220c83d820d0812104c29c8be48b872e8c3ea86550cbe198c4f989af183626722aec0370b8639f2257c4af003a6574c328fea895f657401b946930ca202c8598fd932ba45747f3449f8ab60654caf444d8e66552a220c52d27aa45e218ec5f30b56070ca7286ab28850c3e29698f683bf0c747ad416783be059c857852b003a110422683870096473417a88131016203c4088935232642cc40190e506120c3c185961f036e072c0d094a71fd6373c9af907b0ed658a42ae85570db2494c578849f2755059e00e8441089a059c0ef8e6d212111060b3801d088217b42578149212112be00e8441095e17b4bcb81a1296220448729871029242522f6c1670882007483994a720d1110622081df0a5a068497b8167013e17b4c4498808bdb11040ef852d2962202c85991790612068497b81b7006e4d7c2eed7ab031511060ef852d2962202c85991790612204487281a125ee06dc0b38609095e01b406697972ae21b2434191ab088262f46d64441a52a1304180823f06f64dfca6541678bda14b40ef803702ce45e440c880d295d059e18484af08821824ab886c90bba5e5c2f6801d006e4a542fe83012f8a068417195bb012e059c40545fd8d0600dc07497dd235e2e44c03904c888317f42f6852d0bba18240ef804b006e024c2208309034252c497b880b101e06dc85888a70d065c342f490650ace137427b861f0d523f648d594628bfb11342f6c01d0bba52c440590b10bda42cc30485fd0ace4d5c2f445fd803a17740ef94b1101642c42f688a70bf9187e06a92a3080e4b943f845fd803a423429397a68bdb4cf47f597b725f91776c4481de8883077c296844122f117662968683163e4bda2e1c5c30baf41a4b18908c8b87012c830961b20c9059e85890b30c12007420393fb0bd606dc0ed941502ce3f9a28ec8b52f1912be28181df0c1264c425744f18d061b2c8ba44af840210ac28e850303be12bc00e850f09e241a2257c1a1003a12bc28e850303be00dc2d2907b0ed652c417e850f2792204c84691930eaa197432b86a28b4b140c3a2850f31ad12be00e81a10a3a140c0ef85a50e8a14b426080cd0a06143c6e0931927924bdc15681b71a2a12bcab445a5819a147428181df2962143c6d093c91016423482582ad2166149cbc2451d8a064d0a278c81720ca18f40d0875481db08fc0c080ec83bf65740ef801d017639f20efd95d01d202ec87b860901761a0c29686a509e2657410080cd03be143c73c80550d964a8431e929b115222b4184880d12061fd4a6686b107da1304180837b27620ab416d8e7f17fe19fa278c0bb0a06657407481df21ee657400e8e7c83bf077c0d09797006e13c400e8e8b30e217c436b88cd329a42c473a936b08d23902278c03703420e6c0ef85ab2f2e657473f88b31cb217c4470957b1c75077e0ef995d1cf5077e0d08201067a10acbcb80cd32ba00dc30197a310e6475c3648e7f1cfa5644341839b03be282c29683ed1cb20ba48e1922d26fe38ec203840f07ba4a9c34988ed0c364702239d4d10a0a536a226c201006e476417a88131016464c43389030bae616c3a5444190322034a58443fa5d639da13fc61b089a09fa1f6d015017639ba1f1c03907350f060d28d5887370bec31298ed01390e5ec2d91a723c50e3640a92d286eb540c873955086d718e48c2435d88a25ac40d741178a56070c08b9646851f0bd417d8e5484530c04983420b92f2119c500420382625972047c1b9011d045664b825106e9044e2d8819b0bee1d8cbc19573119a0014858953281db06dc97b40c78fe614ac60e913525ee202ca588e208143024c2959637071d023ea0a8819106a4e7c0c295f2803b023c07680a102260074101802f0096023c050860901da143c43980c701d2082c1148dc31b8e3fa483381910b625d5417a88131016203c15f86d910ce42cc858880306a601cc1ac830f0616045448483eb25ee05ac425959f1f2908a6105801d040600bc025808f01421824076850f10e6031c07494f715be204c405880f1fb235246a688672166200c17a93592c3e0c2c15f86d900e624241ac420b8406023c050860901da143c439801d018e44ac0a980e902ca069c07e81d92cce63945b1881310160f248c9886710aa42cc5e6820b20ce36b4576945c84174b14b0f4203811e028430480ed0a1e21cc00e8d4f018e39ec732852b05ea080cc188e3a8407353c2d586090a1e326c8958153034e037c07e81d926b639bc3ad8b8d0be239fa063c08f014203b408980c682f35024023835d0aea17fc0a9985525b6443c2d3978d0ac644fc9ec918f0e8e0fdcaa290a8818f031c736808f003a03b4050809f0a1e182443980c702f2142c311939115ea06441e082a282f3143c30488732256054c0d381d901fa599c5b183c9179a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ac8ec880f113e028c73b8e82814700740298e2f1cfa00ec0a48e6b23b2202c859881310aa18240a981d9034e037c6588caf013e143c06380a3014a06dc184935f23720c6cad58bcd0aa60694a628e5e818f143c73e81491cd60bd4304815303b2069c01d8cb1195e003c02484fd0af22f3472f94790c56098c2a9810e811739f401d852b28d223e440580551d06143cb13405381ce007404583731cfa0074063836f00a6143c88780490bf6065401b852d31164e721b7c37301ce0074063808b006e0dbc73d831da8d20c74405436f81ce014c287801d018e022c1b74373803a127c063436f806e266474340e7803a014c07480e70aea17ecb8685e70617125c143c50f25b615d489591d108825e34ab691cf2a35059e28792db22560204372851c81cf0074073801d018e012c0b393470a1642420b3c01d009612ac063408b803a022a079cd7d3105022e0299409018e022cbd985670a22184407981672fde4152079c0c7006e51a4409919300a61444bd985670c225024045995d0cce014ca04803705f6522409997fa811700740299409018e022c02997b30ace144407481670c2203ca0b3c053018e5ecc2b385110c224242079c6233189022e029940900a6144435280c72f66159c30880530d4a52f401b808b291103beac096c88117014cada91d1018e4664407882710160114030873d0a225ecc2bc836f061603bc098808b058a589c2ad8053297a1444063819502ce00dc04f95bb008a0184074892b091a30a40688303083203cc90581b51b5a2a6c2148ab881df0114029830b2b6a1854030850f2b76031c0ca803706e60ba414383992c9203ba1b9c03700a6031c0ca850f297a56ec04e880b06e6589ca444373808a014c03096490cbd0c2ecae805301ce031c1b9835b293e031c8cc880b00a6143c01b98652c4e3fa4a4497f106150dce029804900c20dca220d3ef09f90dce2558e7a81cf031c073804b0a5a06540b3803701d2027c830919925ee12ac69788132446464c220925506125fc46d6436f80a6143c063816701d20dbc036837311de12bc8508649078e0aa40b18171222a04dc02585d9268d12be029850f018e0dbc1b985530096065401b80e909f6160488a84cf20c246642558d2f10224394a01865b0dca12ba267c1951b490dce074956c86df014c28780e906de13f427d806b2add0dbe02985790b02160c2be85730ace154c0638195006e03a4c468b330aca1bbc378872d06de0dcccaf98d086e70dbc1b986e700a6143cadd80c7032a059c074809f2b6a1924850949f078e0f4c9cd943f03fa1f9c267865d035e226232ed5db08ba111c16f437380a6143c063819502ce03a404f95f71382033c3cb865d2b6a19cc4ed90a109aa1d340d7844728f90dbe029850f2b76031c1b995f713821e5c32e836f0ce50dce029850f018e1b943cb83730cba17dc804465d832a014c30884afb2be424a1b9c6e500a6032c1b983790502184425745d98bb2293c3378a248bb319ac33b8a22895f3974bb48e88889b01c45af40c7818e197433180530a1e059c07486cb32ba408472585fb150652c448285d8818f113432e8663095e14b40b3803701d21b2c33a8e450342031ca58959110163ff4859861e8ceb19743658663294e14b40b3803701d2392c54180c729625644405901521663caa257c65d0cc619d40b38e47311212ba33ac16701d20c3cbba466380a611340b386631ffe52f4257466380a6502422681670cc6529c801466380a6502432e8167297a641ca53900e8cbf00dc0d0933e8cbb014c0b386290cbe502432e465f82ce18a4c448e50889b113402981670cbe50247288e4b0a5a156cbcc465f82ce03a432f90231506244232fc1671afa1976a53902c895f059c01b84ae889b35f4226461fb1e245e2226d34f02ce18a2029c16700a6187c00e844d0c6a1424c989011226e18a231ac01d205118a600e90228c3f113402981672962202c85988a72596187cb0d900c8c3f059c029844d2962202c29690b322f20c24a58880b114e586c6be9295200117f60da9464889b113402981671c96059c029844d1c9a621c0b3801d1ca200dcc7145ed9b6a04722aec5152c7e0b2c7cc93b5169a0c1466242c98d060b22226c05302ce007422690292bc6408a226c44d0aba014c0b3803701d2641421f981f2019157602981670aba35f411b90008abb032c00e805302ce157416582db0b8718f47d189ee8abb04cc0658515003a014c0b3808d02c21574c438b4d0c9a35f41548d711ffd15768ac912d0b161bc432389e1310e1d8c812444d80a6113400e861b02ce00dc8fb84afb19e408a226c01d0c36014c0b3844d23ee408a226c44d00a6059c099861b006e03a4c438a83204a025c85691c0889b186c029816723ee407a099c51502650c7645c90b30a5a0c72204c68305fa4352185c03703835eac6d6413381964caa029c05332ba1024099801d006e0154293819528d223e49ce88131016204484881b72326236445390e50bf655fc2f485eb0a06159c3be84f70382142473e41c181964caca5f909482671024029995d0266032c28a932b038200dc9cf8055233212ac4058fe9216645ecc7890b68383102402a85270bf6466440594e7114e0702099c40932ba113401b80550a4e06540b3813328d217ec9ce880b036e229c185444da7d6) (q (ReplayFast.packedGroup 6 0x3b4ada86392f66159ca04851500a6658c296831325a624146f240ed80fe007402980ed320e3e240cd93a11f7103b601d801d09b6014c0498fa11efe3e74296819b273e1a0c02a92ed29523dcc2fd880b2166229ca738877216e159c18484f70d5256440c596a31f1a51e431582fb0b72483a03fc0bb01da014c03f8f9b2cf63e0a03fc0bb00fe4e240879065033252942114199821e03b4341818b0d9646aa087c51500fe449c02480ed01b7435cbd0881e80ff02ec06d810f0a2a055c9a582ad01da15ac06d90672812419405d86330d06066403f81570086145421180df2d7e529482f94ff037e062c1ee82c52f8e185c8d584010d92196a0ccc0bb0a2a03b406d92cf2aaa0ab408785430d921a0c2b59065235663f4211410f8bf6181c13440ed8176007406d8053212241a48118fb328120bd484693371fd6037ca52819920f6499c0db95e509421dac0bf926d1025036e2e780bb0a56022c06d82f501da070ca5b8903021e072c189856b1c6a195c6f241cb8386145400e8199211a18fcbd94199803a4cdca208feb0332529483d41c1a7124fdcada410f803a014cb3d8fb281db014c7c182f500da010c31484350ad638d4c67947b01360ab430d80011ffe46c40e590d681b7402c00e80ed01b641a4341907881db014c7cd40db803a3f6483485ab063a618c2f980390aa62e3481996610315022e04580db005e03b408781c129125c54c6741c18382136c06d808b0d0629dcb9f41c181da043c10180db2c7a403a087c0ed01b6022c3418289005e14b40e0823b2f5600bc025809303b2025c0c08ebd021e2084b8a81cc847700bc025823b294a57ba11dc80b21665294b74410f821e474a0ecc0931016205485993a5039b0e3c80a41c181b6022c01781c101b6073418b98131fd103b611d820301da0a240e68fdd20ce0c6ca9a81d88637036c0458203063503b611d828902a6182406d802f011614b40a49681019a03b48bd423b8512054c3048203039a036c045852d0d4a08ecb4080cd01da1ddc1b78181034a271c1208db726c615842f8900886df18240a980cd01da052401792f7012e06dc4088dcb21ca069c63740ed899a03b4a1e423b805e17740a98609005e08ec7ec957b01e508ee0d685ab0d0614b404984db071e148441088bf23a606dca71823b0276126c3bf86cd0ec617c43e64317a94a0a220fec1ab2c064fc47e781fd07b2281a144c289062e073406d802f0116014c1b7814907c910a67c8957b1eed0f967ba8f8f2af60dcebd58fa486df036c0458203062e07340298f731f1a55ec18dc02f0bb90a2610180db00a60a247cf97151efd0a260e680db06360a2418d80db01160c5c025852d00a60dbc8ed893510160c2485993a5252a3df21b7c31700a60bf41b78f7d2af63e021b7c0db2e2a0c6e06d808b062e073429680531ef23e1c7c9831b05fa36b4b51830929d245e218dc05301b6022c18b8f9305fe14b485d8934862f35f404542f1901a142c14ac02f0096014c400881930d50a26b8a87f28407036c187808a83b3638481b41cd81b607340179894839b073406d802f0382022a0e6c0db005e012c045852d00a60734405880f2166200c8bc953b23a64f7418481b703b20a247c383010c120334260837b040608fa144c1d901b6022c0e6880b21664f74a9d88152d02408426d85b11179076606d808b039a202c859953b259620542d8906709b622f20e6c0db005e5d52073c5ab1b71036e06d803b0116014c0738e2d303e38940a4831d1c41039e045868301b600ec073981f1cd262ac72790791c7e52940e040e78116036c0738683007614b404981cd32120e3cc4a8815295254c4969947b251a5604a9a8e54839b00ec0498149071e625440a87f3295252948d640e780760c7206dc08b0a5a1a0c73d80db063a024c0008009274a20642d5887a81b7036c0738e790a1e39ec0458e4b03b20734c6841d982a6182473d88952f2e22ca0e6c0391cb200240008e4b02a61a0c732943b086a0bd486b8e3b01365a5c0e5c2f107d9036e06d80550116024c73d81cb1c964e9440c85ab18c9072e06d81cb1cf6022c0a986090d06137429680930b5658bc43d88ed11f657e4732889524aa39ba0e5c0db01cf014c71440db887e022a063ce530c263922045c08b003a00bc0258053018e34e47de8fb311f23e240a48e6d1f41031e045801d005e012c07380c70a5623e414480db0fe605247368fde81b7022c00e80e7018e0a24017831b01b607640a4947b23b240e206dc4db009614ac01788f9070e014c0498d75200a0dbc315947905f6204c405880f0aaa15645a4893510aa29dc0e681cb0d0e1a1446f88b710b2036c14a831710460acc82e83e5000d0c6e045801d01ce031c144831b278e0dbea5494a524cd0c6ea9a81d923b652a417a81a50292062a0ecc1a703b10a26025852b005e23e42d586291fd6054c144904b008e54d4426907b0aa606944434289834e35fc0ecc80b2166587c087c1b7222d031e045801d0096424406380e7003a3fd406f810f033606948168dad02a64102087c08b003a0bac84840e781160074017804b15be5a9c84840c7a6aa4152051c02f2eaa203c401880b2166014c293907d274e42f4bb1408b803a3a1c2958e7d011639040e482891ca2052473582f52c2d022e00e8e7d007614ac0458e510292) (ReplayFast.packedGroup 6 0x22c2fd80a3039a4f748aa901e839b17ec8aa8fe6831f001c04585fb01461a0c017852d0d4a024ca52818f25ee025c0db88131016203c8aa91932166227c8bc8309039a136c89b8877252a1f2c31190cb27a10736051852d25ee00bc04b880b000e022c0db915531ae072ec0580a2831f529406f833d0302066c0d28ba726b640540cc9137202d044e01781130602063c0e58819101a025c0c094b48397028c296861e831f001c04585fb01461a0c017804b0a5a014caf7880b031e41e47ba913729ce15d47bb418f81461a0c29680530fe6617c7c14113814614b407192f7036e001c04585fb00a64554c348fa5226e3e9a087d57d0135028e00e80a2820f451caf840a3821e044c051906f211a39b408340a38146080404f80070226033c04585fb020e014c287857525b644acafb80812e1a179c0db84972f1a473c2d381591a72066c97b4113800e022c19e811302f2063c0dfc50f0aea110437f81998a1e443c035912b0aea17ecb8685e7092e1e64bc693b32365063e0878107302642320bcc1451b99044e029810730263eca087c007011617ec051810728d658044054107800e014c7178e7d011617ec6588caf0146188c0818e830a1e15d4887806b29a6066c4098811262e464c8728553077e168474593b30f222c5a081d8870a0a6562051c0a3000e022c72880531c5e39f40a48e6b223255f4b1d93a10c46140c7419857262d028e05186290146040c003808b00a617ec01785d70a1e15d499e910f25b611048958feb00d618e48e8861520d23eccbaa86d9057e054c40985a70fea1cfc8c7867b00d2543a081c0070116028c017804b070e173c0298dcf1f6644640a996811fd641ec6a085b12eaa1dac17e8813101e204440691931006439457885cb0a32154c14a85030a12588484640a3b026028c003808b020e4cf4029802f070e040c69c8d371ef60bc4baa4103800e022c287910f00d64b6c2fd857502a6169c99398550aa644ac8e8918f00d251e408740698aea054c2d39855221e01a40358179276a0794081971f2279043e7369038820f604c73690108147604c02980a31f42043c7dc40a3820e028c08790108147001c0459119021e0e1c6cf80a31fbd043e283963a820f39b483740ed83360e6a047c2fd30a2102202ec24d05fe5714022805d067a18cc8ef4007800e032c05d8515003a014c04780ed28125554bd98fbd0c7e3e22076c08f0176007402980ed1f6634e47c4819b1f7200eca54805511f2202c7aa8fbc81db001c127808f026602ec00e80ed211a18d484d90510076189c0cd9469102620448c990e5077d03b6003824f011e04cc05d801d310e408c825909503360bec3128220811f001c0658515011e2ea40768157259e395cba240ed800e023c5d486c90bf6502409980cb0176007402980ed310e3e0c7da863d274e17dc34191ab13ca3dd47d2974f2fe103b60298f851f761a0c6be91ab022610a47d3408f800e014c0478107021e3ec4a69880b114e001c0298fd71f6e52f4076410f80a6001c04781070266093c08790932ed24122087c515000e032c8b380492aaa093c0cd94d31016229c08794d1209d043e01d839a820f032c05d85151f0e408412791672aaa400c024930b204d023e08380070266032c05d8053011e043c0c78f851f0652f426d8fa30591063e02980bb000e032c0998107021e093caaa901f2d724002087d02b2aaa3e2a083c0070266014c18e8001007600e40838fb5049e4132083c52d03864e94af480e6811f015427685ab000e04cc0658515003a014c31e8107031e066c18e81c3011e043ca20803b00723fb4ad882e91f6a4134a5283f512ed063e09980bb1f164094127930b200d043e02a80070266032c28a819b063a070c9d69441007600e409882e9209a395c63d41078c7a13b400380cb003a1b44087818f03360c740e18107288200b4bec82e93021063e00380bb00a6621c7c1410f821e1b4431e84ed000e032c05d801d049e4b3c16d81070b85043e26e861b0591041e9db853513f103b66be8f9280ff50040734007803a027c076800705d2560403f96bd049a1232068d5b52b7662ba03fc0ed000e0ed417d80d1017601fc01d8fd11ff64e7c64e940907dd034617a8007800e23d403f40078176001c17a807f003a001c07682fb2b0240e4aa381c103fe41ba030c2f52021001e076807f003a001c0309011200a4b4c405880f113e39dc81494090382501c81695470fe6063c80d406180c201fc0039531101e227c40590b12166204c8c9801d1cee188c83790510db243d428c910d2e523fc4abd908080c301fca98880b21620074076804300c2144ca0497b30ace501cadd99270c4627f401580d10c2241cc7fa972f030a16e40b4400780fe188c0768157008601fc00e8053020e043ca9889fd2156204c405880f0aa6003c3fc8855113e4dc400383990216037c7fa940926765c22087c10700fe00740768157008640449c298272156204c405880f0aa6003c42a90b3113e001c1cc810b01be5ba48169409267618d2083c01d055a041c15a9010820f03b49c4825702ae010c03f801d2a6227f4409880b101e154c42a889f20b6140c893943f0092041c0859371030248d43fc933b212e3fc42fd94a52e9103b600e80530a2a02ec07697b32812159c0878f890c223ef2087c07f0176))) (q (ReplayFast.packedGroup 6 0x2a20ffc1e5221643b20fec87710f624cc47d8652839317c400384d9302e253c16440a9800e0074295812921da226c45090e5114e42cc304804b014e02a40db81c91d8a07f478784690ec617c436b98710eee2f1c0c08c5b06ce08f20fec1b70c1216ac372932b099a57dc2cc8f070302069cbd38eb30ba610f20edc0071d9e076c75f4199800e3b040ed8ed08253001c6ff8c83003a3814053833d10a2188c09485fb03fa16c46fa819904aa23b44538fd71c02143c2ba92db2a825eea0ccc1fd000e04a42fd8dff0c46007470286cb0d06029c19e88510dca07fc0f2931511da37cc4538fd71c022c5c3c5819883ff16c46fa8dff0c461dac2dc85bb0b6a37f46218ac1189e06acc4641fd800e04a42fd8dff003a381436584db0d0614b404981ff10f6380440c88fb0a1e443c9d792848253001c6ff862309b6007470286830a5a029c19e88510126027c70185ab32b60e3c53b82c903fe37cc410883b11da381c70081e50c0e1b94287876b2ae237f46fb81fd221a37d2053c01d000e024c14380a7025238146fd8dff1c0614b4341862309b616ac43e887905923ea4a13889f2326381cc8f8df9255a079493f8df282530a1c00e826902520a22134c01d000e346c29585ab32ae136c0498683278a21f2094c04b014e0a1c134801d000e024c7808ee91dfe096c296868302524b2c18982bf2eda16acabd86391032206c75f835b10f6200c9be8025001201cc75681312081029e143801d000e0a3414a8f011dd23b3c144852d0d060c4c053976d04b655ec75f4295803a001c68d99570b56001c341953f01423b2a146c287003a001c7028dfb1bfe37dcb998e028513001c7808de11dd10a1e134850f003a17ec2ba92db0882474437f91550bce06641854269800e09a4143828d1df90a1e1348007003a0a1c52297f732ad0a1e00382871e0204a477442878a4e4c445bd4269803a001c7028e011bf637fc365852d0d060d9418992c084ab38148e08e068477255c8998952844316c49f697fc84071b54b4c41ff89ba14b404994131fad07a6281933883cb188c82141db83ca004429681db03cb16c4341852d28ae22f4006883b2a65029e053801103b700649dc41d984aa1c2a0e6c683114622848c990e5194616bc35041cb826e4f6c64a411b8a0e13a2053c1b92892029a08cc2f92f1103ce895978c8117046c08c808b01e600d400e80070a16230cbfb8eeb0a1e15d496d84410c2a1bfc0e68ea92ada156c0e58c18839b0464079808b006a046c28588c3000e0074bfb8eeb028a06620e5c6230115046e0798119000e00747778e6d01150466079808b09b617fc00e85cf000e024c066811303960e1c78385270a0e43b4311889b2162229c2798b7b0ace18eca648ec50b6221dc34381191df25a0426084b51d6504662d8876b03264d0439a811b023205a20e5c01d022603cc04597f703531a0c296833d028a00d426d8007012643b428586231146226c829919310ee0ba482191c10b621dac7848ec11dea06a4a2d40f38176022c00e80070126381429680f3022638040c7c5051fae059e7f288a8822703342ff85752bee45542f381e502cd03ce05d80071bf60074702808b09b61b4c089933d2e3603ca089c0071c0a37ec1898e010a0a4a6a079c007003a38146fd83130a5a024c28792db0c725cea051c15f238d022e00380bb1bfe022c00e8f0119ae17fc0518efd0aea5c3422085e703ca036e37f8199050d028e3658683000e024cb1691250b621df475f81db0bd5022e003801d1e02140c2878efd253619f418483131dba4a5477440538a1e4b6a016c09b215a36ba003c0a301b60c3c06d802f005a028c08980f3014600b406d805302261a0c00384d90a5a022c04f985f0c460a8c88c94a5019e54449cc4113805a044c0c580db005e5eac0514113849a014c01680a30d4a027cb5e83030919014e06d802d014614b402980930226348468e8f9b0a164e447f2819b0529044e06d802f0146012c83040db805a028c003805301b63894c8390f681b7028c089818f0002036a0c7c113005a028c003808b31a210fcc69850f221e012486b881905ea4dba089c007011600b4051852d1cca081c01d8683087e5eac733818b0a1e3634c23408f8efa5164217402d8226028c3418007011617ec016808f20f238ec08e94d30a06202c0ae80a30a5a001ca59808a811f00b40518683011e14b40038093031e0524b408e3b07da16c4a0e418f81461a0c016852d000e1fccc2f8e4a811f028c341800700a638a470f814920f23882016c02d0146001c029808f087e38a2047c0a3000e10fc34194a50d9646ac737402d800e022c029802d0396063c99e9614805b00e401d802d000e022c2fd91d703d20cf402998f5011e38a472c97bb0756417c17f82c32405072e0e5808f800e023c0a48e788397001c04585fb014614b4287910f22aa01244a6418f83360694b44408f8146001c0298e791c9a38ac08e94a5033639c404784e332bd044e017833d014614b4003808b00a6044c2ff8149174a063c06683731a5635f48e184c11f1e2cec1268d1525ee3eb4bce418f82265a0401780070116173c08981491a82025c40588a71026240c051852d25ee06dc2ff86830b4a1b2cbd5961b250a41da089c113031e604c051852d08224bdc0db802f2bde202c85981cb000e) (q (ReplayFast.packedGroup 6 0x3a32337c0071d21199e0038d0c8cc7001c687465f800e3cb232ec0071c35194e0038d1083a7001c0e94319800e0c6218ac0070629074600381d08c7f001c708463b800e33ea31ac0071a0d18a60038d048c3f001c7904615800e3c72308c0071e2117fe0038f128bbb001c78a45d9800e3c5a2ebc0071ecd174e0038f588b87001c79345bb800e3a3a2d7c0071e4916960038e0a8b33001c7944587800e3a5a2b8c0071d3515ae0038f1a8ad3001c685455d800e385a296c0071e7914ae0038e128a4f001c7a04521800e383a28ec00719ed144e0038e0c89fb001c79d44fb800e3cc227bc0071e6913ce0038e9e899f001c6f844af800e3a82255c0071d29127e0038cb6891b001c74c4469800e3c62220c0071e3d10fe0038e9c887b001c7a94435800e3dba217c0071e7110a60038f568847001c799440d800e3d8a204c0071ec10fd60038e1487df001c7a643ed800e3d921f3c0071ea10f960038e188733001c7af4387800e3db21bec0071e9d0dce0038f5c86df001c79b431d800e3da218dc0071c110c5e0038e928627001c7a3430f800e3cba185c0071e850bc60038e1c85b7001c7a242c9800e3212163c00719e10b160038cfc856f001c68142a3800e33d214ac00719690a360038d168513001c6894287800e33ba134c3a9249e112a12ac2f52c1e1a8a11dc99d069626ba108c5251f5107be363982d24de15c20d9c15f047e08e425e81b283b7009400f8104839307b4c2e9802838715542ac87fc837f10344d141b9804e4d820d4c5f3329506663be80a4811700c4045418fb0662a7a0b3c2f52d9104a60038683210a21dc26d8f5c805b0bd401641178c463ea2054c2f920e9029e01f92a881271a0c04940a58c7a1ac2050c7c1184d024e31e83650d61023e287912a811704dc078405f8d061b2c8924059b186084202ac33d04021ddc26a84a524ca15a2025c50502ce5342019c63d0b561a0c365876b210a319446688a911f61724bf084f6803b392cc64901e800f001c00e80330176012c02a84db0c46016409980cb00be022c7688ed728120b24769408b800e007401980bb0096015431180590266032c02f86cb0d0614b419e885109b61454049808f19ba3c243b182c904424c547828ec11d5e5afc045408f800e007401980bb0096015431180590266032c02f84db281255540478eb105923ad2047c007003a00cc05d804b00aa188c02c81330196017c36586830a5a136c04992ad262a43fc387889a80bf3b547838f0f281255542fb90ff1d65016602a804b006602ec28a801d000e016476a8f071dde5024bd9992b1e16159cb1392d12b5e213c759800f0002070477b95471dc5016602a84db009600cc05d8515000e024c29686830d9601642c38ed106265024ad98ed30c7216aca1940598d0614b402a84db00661454003809300be5024ad997b30ace01644578eec80b318e4365868300aa001cb99805910d24f8c7708dad2af63b0a02fc04b006602ec0038eeb00b221a40cc8edf2af63bd202ac04b006602ec00e80071dfa3c0476794092f6614b477f85670be6070ca078ddd1dd2236c09994bd23063c0cb8591c08097001c025808f00aa0adc7744055811e13b40198515003a001c09980cb1e06015430d970b049e595c2ae805f0c990156047800700961a0c26e85270c7a1b2c02a82c923823bfc47685fb114e22eca6f408f8096149c049818e809700cc05d8515003a001c7808ed50c4614140258f0b0bf6023c0998f0f013f17dc3b18ea2811f001c00e804b1e1617ec78085050c463bbc36c808f2afe23b444d972926723be4a528eb2811f001c00e8f010a0a188c01980bb1daa452476285b103726134a108d428097001c00e8f010a0a188c01980bb1daa173c8228eb3011e3bbcc95804b11365294274914907ce3b12047c033000e0074780850501763b548228eb30086055c0e185cf0c46339c6728515013e04cc065824f1e1e4b3c72b84d91dc61b5c16382cf15f65c9c67f81f72fe23be2045d05f1865012e0e1852b0066145400e8007216622e49d2941513ee0124a068f068067022c05486830a5a04a402580a7000e024c04780a10a1e00cc77f85ab022e21ec40c80a5274a0c2476786092f2e3c0c94a81c8822f001c04580331dfe023c050850f01521b2c05381171e06181c372979712a217cc7674117800e022c77f85ab015204a400e87a10ec61dfc2f88117047618247674033811602a4341852d0252012c05380070126136c87686230a1600cc0ff889b25ae1d8c3b590b327a60ab47868dad014a3b84372837c8143022c05486830252029c0038efd03523c140508ed0811f022c0548129000e024cbfb98fb2c59022e05486830252001c053833d10a200742fd81bf1136022c06d86cb21da3bf431e8509011e449206dc5fb0a1e15d48aa84410bce07bc06d408b837e226c04580a9025243b40ed41bf825202a429690b323a606dc45d808b037e04a4054852d2166012c0528309114e029c003961b1dfa06640ff97f10ed63bd20dfc5fb0d06143c3659284815304a400380a7067a214400e8f0121da142c44d90b301523b549fa96471d663c2c12a8527037e3c1a12ac007003a04a478090ed113642cc0548ed52c8e3c2c2fd850b23a606dc8aa957f1e0d02a600e800702523c040198ee3014e022c0668f0b256a) (ReplayFast.packedGroup 6 0x4ffc7b892d70cea0be4024800d0b0e5294287910f0b765bbc21f4249830261c200cc48d038e133c18b850b0572189c98688a323261fd400c84f32db21b2c8e081ff09561a04257875f099a1cfc372918c8033071c2678317091a006437190f10c72244c36b84af0a1e5e5a00cc4d9038e133c18b848d261a228c8c984ab05aa5fa4a9686df095d004e00c80132e01071e2468317038e19d4a0480bb087e19bc0fbc5ab0be65d020e3cd4f0cde0c5caaa938903ee032c0e381ab095610dc2c341f78b76353c3379409087e07dc0dd9555019612ac28895b327120a7ca04843f091a353c33783170be64e0416986270802092425784a9050a15041c242498c0e2c0c966913e838f010c0ab80df26f60414a529376819312bc36f85430106071c06680c90956133c123c6d9057e369ca91890700925bb42b841c7895e1b7c2a180830cde071c21f85f3208a308433a82470196133c31190ed183e228426c90e52b06161c91885bb03ee6302123c6d90955071e36f854301061e343ae86c1048e133c06584ab0c461b64615913f12361ca40e34247a6021e342f5812b0dbe150c14a849f00da091c0674235b0364f42112c62321da1b64c0d40f38ec617dc36d95d51582118462d40a58336068405285ff0822529435040a5832206840d280cd019203cc05285a50a56529418d40f385ea56042ee94a50b5d0296c488083891a020c0d281a1032210a423494a50b85020e041848d0a66029427b80cd01920fbc1fa82f5239a00bc409880f1022464c40190e501e610343b1987125ba0e6428f85cb0aa65884915837281e7029427b80f3073203241fa848d019a0fbc8e6881121ca203c401881323260bd404186290a7214cc29b86d924ba494c8cf837309360c2410e8ef10d8a1d7c3e892612c510876184848d07de0bd420495bb2182616c170869b060610a2079c0c907ea123406683ef239a203c401881323260bd431485390a6614dcaa186d924ba494c8cf837309360c2458b805301e61cb490491ce814b020c24685330a6e080405285f70be610341cc821d07ea033ca35880b114e08d43c6822508121d1cb0d85a70aea0dca11ac6770c52179c58b857706e6091cb0d8408845b1d1c264421d814a17cc1cc85f7081a123404885390a6e032ca0483ef06e60bd404d88131016219c36c821d0ebe16d4842976b0811087606583ef0db2123417a809b1026219c05285f3073250242fb840d040214e429b802d04aa102434d878d324a10b4abd8248814b020c24685390a6614dc10e875f0ec61da43b5840d085208b406583ef05ea026c409880b1022219c48188b921ca0bd403686d9148e2b045cd82bd08ba118c3f48c0117b21df41048235073250243c683730812149434180a4846b16acb388ab50bbd08b61008629091a0fd4067946b0986202c40887e90fda229c45c90e50efa1d1c11283990b5659c42a985a10ace176c291852906e63bc420442258c521e443c680f30812586c1b9421d810612342998537043a0fd4017946b2ae6202c40885170b56229c87283990b9a154c2d085670aea5e9c1b9421d81960fbc17a809b102620448c990e50b92147c36c869e8107123429c85330a6e111c1cc85ab096e089427b85f3010655cc017803707ea055c2344083888e0e642d5848d0a6e14cc29c822509ee17cc5c68429096e04c43af8763081a020c3f6849b098608741f7884705ea4cd2041c75f088e0e642d5848d0a6e14cc29c822509ee17cc5c68429096e1654201822d07ea032c04183ef05ea1b6455b8b9b1682114415a922d0a4d08b627b85f3096e04c4314806d28d620444248219036e317cb01846902c60f541ec8a0731460dca112c4b7019a032411a822d07de0fd48e6881121ca61c420682250ebe1fb42ca86d9156d089625b80c907ea03341f791cd10224394c38840d101e200c405802f045a08d41129629005a154c2cf858b0baa0a743e88c608b3f1024453815f0c521fac2cf878f0ace2d8c1b985232f4d12de0cd81a109ee054c23444478262123429b873d09ee066c223840d0ec61cac2fb83f5005e51acab9880b1022145c4538849043206dc8aa85e906e6159cbd344478e7a123425b874523ce111c2044745893613dc0cd8131036e1224b038217108e2034a3591992bca0fd423480cb0769111e25b848d0e7a13dc0cd85390a6e45542f585e906e61df43c887d30b061d14065815707de48043678ab7046206bc22387fa8e8b017c1fa44b78e7a13dc24680910a7214cc29b874507de032c1fa946b10161d3425b87eb2d9e1df4204874b0b86581c2d89155210a0dca3a5c40907ea18a406d874a8e9b18a42c584030bd2179c98084970efa1024079874b80be0dca3a2c48d0e7a13dc0cd8131012214e42998537067a0bd4a76809b06e6204c40591930e5a162c2f49301036e10246cc8aa08e5b5b3c396473d891a14dc06680c9044a0fbc1fa91550e6b0bd49a283728e5b1fb488384088e57032c05d83ef30a613da14ec0cd01920fbc8c783f524560a7414f835b06e51c3ec3096708dd7140cb27460b863e0c8c94b90cd016e009c415451b8c16538a0b4c0190a3605a2370c06711fd001e00395c88da3001cb4f46bf800e3cfa355c00729f91aa60038ada8d43001cbbf469b800e2e12345c00719d91a1e0038d008cef001c6844675800e)))) (q (q (ReplayFast.packedGroup 6 0xa1c2f9833d079a0f3c19d8289010247443698c5518ba1ab45e14203867a0f341e7833b05121c0c3cf8081078602ec16491d105b21b4c15f8b5f16a61ab458d412f879a1c0c3cf86090c0e080c3318289050e0a343bf812f0c51080e30386090bde0f34381879f074a080c6ea8d790b560e5ca808ce8872f181c1e687030f3e0e941018dd5028a37b429485ab0c1244bc6bc85ef07260e443af83970d0636dc236818119d2024420e44af8122066c20ed4a9102a0e3a101c6070c12020438186f5040610ac6b9877f0daa1dc43b18c74840717bc10181450c66326c2d58cd7033600bc3b195728407181c30485ef01020f3c1e683c307a20e4419e84a909ae080c6e685ab083a12bc2ad8d352cca32bc01a8ce5154648846398d5302620a146d944af81021c0c37a877117f5107604087030b1e547c31743a58c0e18241e687030f3e020438383cf1ada37146f38de9028a44bc36a84a9083a2fdc2be858f0b1a2a7c5fe83a50c9e376c2778c0a883b181c3048dc5225e37a40a28de70daa35b4254841d0aa65994653850b244910766e280810dea1c242b28d310ab62fda1c2c137244104be0408145225e12a409742338a1e0fbc39a83f4843b087404180a527210876054821d0bde58ec3118af5098a5ee42ee964f096a0ba4a7585ae843b0fbc17a80bb07ea473436c96311026467c1b991930a1e091410e40a98bde03341c297970dca1334003850301220474099850f07ea0dcc05484092c5a017c2d5877d0732121c3f540a98bde133424f802f083a1b44119990d0572189417d84690852027442980a8893f060425b8240870b03341c286e3000e127c3b184ab8dae491c34d84d918d664fc3bb4385800e127c2f883850292044e1cc811306e50e1624f80bb310e024420483f50d9a1a0c017962d0a125eac31e929d070a16c4214830905d2561c2e1449f82921032246c0bb07e9118e958831a888f02ec2ae443f812258b221bc3732c5a0fd2216c9bd00590e762839342870b1a0c3b186cd0122328c8d188ed0b6e4212197c6e307050c5e6758ce119ba13c464142bd9bfa3be477a97f71de50ad6204869b2c310a762eb96fb06150a56a38879f04ff125405b424796be2d6c3d18b5c8033141c00c41c7964a1e9c591412f8daa304208cc5b109d24b5ca40889a814f009c13f9228807b00f41598137283e022a035d0b521d9017626e85252ded010626c8b288033014496b4007800e01ac2b885050919001e08c84cf0a2a04bc337804109e600640e380950b76017412794a50956161c00386cf0ed6128449f894712921d3c4a0405d838e02542dd8119099e1454097866f0032127c33a8197127a06d402e80a70955071e0e38119099e145402084f300d615c42928019014e12ac6b8804900961232053c06b0ae201042798675014e12320e3c119099e0104279806b0ae2149426e86830032093c24684ab038e16eca2488a92faa4aa20e3c119099e0064127848d02ae01ac2b8804109e65a5c00393e6825f02ec267811980d615c402084f32fee123204fc0510a125154001975e80d7123404f850f00d610fc097866f0176182426781192f2e091c255406b8a1e010427986cb0d0600640299409221e18e4267806b120e49dc99382ad305504be28784db013e010427985f3025e133c0ff90ed0ec6226c25797010c0e250a097c09f208a19d42f9804109e614a426d86832f66501c2b3969d0b75046621f804109e612bc3b1877f0be2633204fc09f099e142c24640c9917224ca04fc04109e61a0c00c80bb297a5ecca04866f0956159c21f85ab0a5217cc246839709b6161cb4e957b0b7501060208607008217bc08c866f00320a5424f84af091a17ec21f85ab0c461b5c87f867501921b8c25597210b0e027c09784ce813f032437184ab013e091c24640c9803201042fd85ef091a0464337862321fe19d425786d7087e16ac04f8763052a127c0e382550a16133ca5e84ab2e42032212acc39228630aa0e3c4af0dae123431180410bf6027c3b185710a0a30e46568c2a813f123400c85150a1e071c2674041891a010426785150c46010426781190cde006414a849f013e14142b894bd281212ac21f86d90b5617ccb6097210cea03260978586808303242b88035003243b4452880924560102064c50b0c46143c04fc1190cde03243d0809e8233006405d8609099e123428581190f42032428781c78ae2548c02041198176133c24690ed1146464c3118019052a127c25787630dae1a8c1749247049a0b841728007065e101c679957b0b7620cc33a95472e460eb40d681430e525f6c1ce4041a48e12aa00cc48d038e010427986e3003215c408c84cf0a2a04cc257869b09b21b5c2828c2a823300642b8850700a20c5c34d95a68083046433781c7062e010400c857104aa133c09984af053a19d428281970ab6234a14ec1c704aa133c0658515003215c418b980122cd095600c85712fea0c5a08cc0190ae20c5c08c84f301765fd42674119838e0c5c02080190ae21b8c31580bb099e046c451889b2326229c878990d0c72161c5bd876b0a3204620e3c4ab062e189c00c85710a0a010499d886f114622942799193101248ac2678515062e1364bf486d9095e1b7c6154019862e071c267848d00320952142c1ab02110956986889b2162189c15c850b0cde) (q (ReplayFast.packedGroup 6 0x1a0c1fa85ef0c12031caf2880b117258bcae58e7882f337fc09e8e650d9e1a0c1fa809102f253c471d957d0b620754063965b2ace511c1848e790efa149463286b683ab16c409e8e6505ea02441fa94d51026202c8c990b1210a430473c952b126e06dc978922c82f304f473286030c0213e2002c17900090666c298dfe82f337fc30480c7024f04f4732985302f10016737813d1cca0fd40938e7b000a38ec0cc81d7018e17cc0ea8dff05ea0a36af2893b1cc107560488dfe8333140c09e8e650d9e1a0c1fa80b7126e02cc1848e79009218f421d40058b56140c1fa8095000a06dc14680b2800b059404a85ab0a521a0c09e8e651bfe0bd4abe92a51016027400280092635049e1fa94f11c7637fc09e8e6505ea02441fa81f1193e326c2d88127018e078cab389df1cf25f6c842823d101606b49588e28824f16c409e8e65012253544059085024d04f635283f5018a0c8c09e81990dca41fc3268e790c7a63e20ccc3f5018a075494b819883ab0fd40ea813c833339e429284dd07ea1a94062813d03320cec71d80951cfe1a0c11080c686775ac49fd985883330fd4062813d0c065fe40cc428d87ea0124033892483fb1dfc36486830a5216ac2f8876312aa255c63181fd2286314a09ec13d0c1239ec2d58dff012214a409e833b1cf242144668c6511b60fd4062828d1cfe22cc073987109825e4a146ce7b0b5637fc04885290d0604f419d8e7918ca23ec45483f5018a0c8c35286e52f2e140c326863d0d964dd4bf08c54827b0fd4062828d071a39ec06385f31bfe066c2d580910a520fd406286a518ca04f484288db1cde2334bc196451cfe1d7c37284c30fd21df499696f30bc238ec0db9256871b37fc0638e7b0b56024419d8e79210a2334bc181788677590c1fa428da52e39e20ccc5fb0331080e0f9967e833338ec2d88dff018e39ec29481bb0c0e39fc07388db23d65e0a0bcc6071cfd031e0bc8e51018e37da0bcc28d0a2605e47278df7018a391c17a820301362044872880b114e204c4459193066a48247298c8b19121d8c96e85190a3e17242f7907f1c9a0cec9249139004a007c013804900c6101c91c92bf25321e547249145082611440cc87f28677144c19a81791c9e4824729828d1bee031472382f50406026c40890e50ec6204c8c992dd0a3e172c2a9880b2162322c64481b703e607b43ec87f31c4205ac0b7840705ce0b8c8df970700464ecc7e5428d8a260cd40bc8e4f2412394c8cd80b7003e009c0db81ed05ce48e43f9860b080e0ba47238df70b62144c0f88c8b1912080c0b58839106e464c445881125de4a6491d861b1c920e9c72241798a260cd42e7817922e2466c05b8e4d004e018ca8b82e703f2392c2098df71c9200ec0d296532a0505e66fb81791c9506665bb8db11c4105e628980c51c8e4b4c40588b91026464c17a81791ca20664726963b21ea188c36c85030a321a8c4fe83350b7a5b6a0ccc513018a5d6472340c7851a393428980c71ca641fc0cc428d8a26031c729819904064e84725427f8f3207cc13f4179818e144c0628e471c964b4c409919305ea328c72940c782f2031a143c813232643d2063ce4f018e391c29486830122392c1c6838e8333393c0638e4705ea16ac29480910ec651bc26d8e4a818f16ac34180910a2603140cc8e530d9a1dfc2f888ff004e019c726962f119a61c40639809082106663728513018a621472541798332391c0bc811d1c950666289809104060bd404d880b1026240c0cc907f1c99066636786010d06144c29290850b621fcc0cc98588407060420891f52d2905e6289907f1c961414726414fabca439cb224145829e04bc2fd80810e0e0f3c143842b040e0514c7a885128d6080c314880b2bee229c3258dbd2c364a1c0bc4287829e0a1c1d28006850f0f3c1e1814f067a0b6414386f50e0e04bc31685fb20fe192c5cf80810db22dfc33485890a064c0496185e70efa0a346728cd719b61494049428d85ea1044be08cb319350a1e09785fb13a20a1c37a87030ee202042158207028a080c6ea85f71b110a1e37a87030ee21c1c316814f079e0f0c19e82d9050e274437a8707010204bc31683cf051a41fc37e4287879e0f0c19e82d913a2020436d876316ba31ac3368c7084070cf406281450c51053e09785fb01022e8ca04841d000e18a405293a10ad104be38386f5025e053c1cb862d06760a1c19d8397029e020431482030c0e1072143c39507261b6431184c926c20a1a264c08113e214dc05f8c4f0be6198a25ac6d916810e5e05d833b872e053c19d83a5859259043144397825e0e541c99361000d0ceec16812e8407358c6ea985319ad053e0978707079e081c0a28629018a0caca48864b040e04bc0a2862901024a1a097c081025e053c0bc8207028a18cc3148dc51936031442895f701224c946de414f810204bc101841d23a22d540a78ddf195e58c4672414f879e0f0c19e8081025e080c20e82d90e120f448e88b550af60f34381879f072e0e9436985d1214a053c174833b057e140c63f905919350e9619e83cf078602040978203083a0b6436983a4883b02fcbd643a5810247440978c55079a1c0c3cf83a50e0e1bd43168657189d0e965a08b3f0d4e2d1a1cbccdf194e19846ed433b81021c1c37a82898c5a19a2101c12f079a1c0c3cf86630406) (ReplayFast.packedGroup 6 0x444410183dd063e433405b8381004e08b40f6830126f108861308e050d0600fc06380c5063e4a5c05b8e0103da1374292815d012a0882130c10f04c200fc06386a5000e00143b185f703361aac29082fb0c564aba130c10f04c20bc21d2c53f0a82309a1cac52901cd044e003803f018e065c0898df286eb066cc8585c8822706040c491f51be90106282804080d3066c0cb98931d5d017615c82bf206900fe034805d02260fbc05d863f000e00fc2ee850b06e900fe02e80690226001c05d863f007e16bc1f7850b0ab624721bac069022601741f7803f0b5e0dd417d852d049a56041748191017618fc01a85b102a606b41d680472dc6076c5c4889a86eb0644be0403f8226017403483ef22321774003855b007e0dd4958880f113e02ec99e863f25aa0df21bac05d000e044c8e1958080d301740348007223202ec99e82a985ea050409c88a5102a473423141418e6a123209cc62321da4ab418d406980ba01a409c80bb0b4904e602e83750b8501a609c805d0282001c8e688130fea01b40898603072a18a433b815304661b6415f963106e615d40299855221e169c31c856305521cfc8c7867b227e01a434d439580ba0dd209cc05d0282001c17a8191091a00ec04e880f113e054c31197c11cee5f442818139088d05060a0839500ba001c36c806d0b62044c02e9631239a0bd48cf8b77101e0c24203889f21da0dcc11991f3221d0e560a0805d08d20dd687688a5102a078a0a0c05d028202ec18d41418b62063405d80050ab600fc39086230ed613ac2e3889b114242c43bd90e50281099629294e08227044c02e8007017608d60a4800482270174003805d302600bc08980cd0b9e10a46a097ab0ed6102437182350b8646dc255840c846b017405483748227017400380cd0b9e604c11a81130a960dca11ac05d0c06033426097cf000e604c2e185b1012258b420486e32f1d078e8e68006839b00ec017800480bb030ca2f80270c060e54132805d288e049e9fd82e480bb0ba430181e3018607c4b2d81452e56493c8828331063e517c024801f004a0e54132833b2ace478410085cf02be06cc11c823f32660604844810b0aa64b0c90e95450ace5e8c30d86c900ba5f44093802f013a204c8c9869d0d461a0c3b1909480bb1b2402e81cd074a380411a8eea839b36dc66a8ef91bfa33443b181cd27a10e961d28e05046a3bba1d2c525074a37d42d8903b1bf50e9601a85072625017677e8ee91d7e3bcc02e8f00872f136c407889f101600bc04885252f224b52132c1450c0a030cb2d8265018618140f1972b13be54821cac0c32e490e4e38d877086d752a4934926a851b3c341b58e89051a3efcc449092871b0cd490b90bf23750dae1c38deb212602f409d828d1f7e37a41b590990a221d4c786804505ea5f0c82b436b86d60e1a146c387045242641468e8906d702f48f7813b0612424c19a909d0a4a18f41b28de4851b3c3411490992126141c08e9631027508a61c395d71d1208a4786802f018624dc0ee8067308a52446f4860916aa57dc49186bb0d92075484e95911b6d08a61c395d71d123c34817946b101e227c1c395d71d1243b484941c7838e1f043da8b6482d75aec6fc415d9bea08a400285a5040205ac71b80c502ba04720c7c067126e2a7cc22812b0bc505762d2818f02b908a61148e3702d637d2114c503000a04746fa41a98dbe0cd4b5d8bd28333204c8c990eb000905aec298e43000a4a34a54881323261b640b586df2ece39020b5d28d2952204c8c986070b4a321c17a890d21d6188c281815d1c825ca494f85732b12073c71c4005835238ec0cc81271cf6001473e83f5193e326c6ff822902d6031c061946d03aa38a491381b70c1206ca0b5cdff02d608a60028e7d05ea0bec1b5416b9bfe049c73d81a91c7606140dd85b30332001473e83f52d76396401c809d1026202c8c990b102d6101c1148856835306640028e7d07ea0cd469996bb082639946ff8e592d6e0b9a0ccc3f50332030c0638e6f035237fa0ccce6f0332001473e83f51bfe06a4063828d2b4506a609381a91cf50daeaff8e64851b001473e91e907e9066629880051cfa1b7c73f86e31cca066473784a30eca1b240938e7b07ea1ddc2f8828d11aa464c46c972910ae1f3c335866d066a47948dd8bf328222cc2146c1271cf6001473e86df1cfe184c6ff4199800a39f436f8e7f024e39ec1fa8c9f19361d8c0cc80c7018651b40ea8e29051a23cc87291ff034237fa146c0051cfa1b8c1fa96bb10ad075625e80c32f6906660028e7d0dc6399436f81991cfd049e1fa8127018a39946ff80c3018e001473e985303a9049e0028e7d07ea049c0eace7f027b1b7cb5a412787ea001473e810f1cca049c1fa80052e4a39f2093c199018d043e19a80c5301e182a002cdff000a04f4acc8e64800b04f473283f51cde001406180c71bfe043c0ea86cf05ea579440991932182049c5cd83032a55049e1fa80050186031c0938dfe83ab37fc09e8e6505ea0fd400280c3018e17cc73d907f1cf237fc0cd813d1cca57944058179812210b2087c539000b39bc09e8e6507ea00140bc8e7b1bfe024417a81d5051a031c1b5880b256238a49a6810e86d71a0c09e8e6507ea22ecb178e79292260fc184836a851b0bd404885f30519075609e8e6505ea024473d85ab0a52))) (q (ReplayFast.packedGroup 6 0x380c6fd8dfd0ed6560c250819d04de23521bfc0570592031c0cd837f2f82140c29c8057066a46fc363982d00962f4c3619217083242fc303838d074e05cc924916d261201943a3938a874f311c5408743227d0e3602a8057053e444a1bfc0570592031c0cd8335237e1b1cc168055009645c48cd8337016e007c01380632a2e48e40fc83dd060e05cc1bf86c3071a192c48d920b1f920914297919c86ff14c436f84a509aa574448d8a9c85930cd48df80c322e20cdc05b81d725fd08d602b8e751c0a39ac179876b034a073404e88132326188ca9b41a380ae5602081c1031d05056e91c845326c1015602a8004828714a45aa96db0c720c246f2400980060024b8041178336031cabe818107024534078c3df03ae0094aed405580aa050c2a9804b01e23a1c70282f52abe031cc4b865d1c0a06841bf957c81e3050c08b81670346447c08b86830aa6050c8b1804b1c0637e46f985ab0a5240ec6fe80f102b6031a078c007028a154c0618609074e012c70185ab1906001c26d80952cda035498e928f104a03c40db8763026255dc70341a3822e1a0c2a9814322c6012c0d18e031bf216ac294903b1bfa08d40638007035a012c70185ab09b6154c061934d1bea025494787632d1a381a11ac04b1c0614a426d85f305920e9a0d1c11702861b3c2a99163009600ec17a81992b225f4472e976f1b59045e2a9814322c6012c0d181171c0608d41f241a3875a37e46f9818d034655321d6c1a12afa4534abd8e228703001c0d0831a822f14a42d5814309b60e04003809105ea045a1c0c5530286458c1c080c3018e066c0ce81892a9a37e21c0c52902861a0c2a99163046a37e41c080c7033a0624aa643a7aaf637d21c0c4db0aa64d346fa98a72cda23347e18e0706cb1834197c4c52f7108d60cd957d02a34d34063414380aa154c02580571cd218fc6498dfb040e39ac2948235000a5e640cc8e550302066c55881a5008e031c06f818b0186075c80e814302a2557211ac04b00ae39a46fd957d000a06662d585290d06024426d803b071e5c0494788151136027434c84ea80ab154c02a800502265d6a0b5c3c92e9a3f32089c2e900ae0bd417d974b0c7d015600280571bf61b640258e03000e154c311811300aa381c36f816b1bfa066406385f3189e5aec26c41998dbe31fc6418007018651b4a94854303aa06dc0eb85032fe637ca0b5c0551c0e015c6fd804b1c06001cb9488f111e6227c87284e52b06140c06380c30489015602b8dfb0096380c6c98055323d044e0258e030b56015c6fd85ef0c12181c0638e072e4237f402ac0571bf6012c701800731ba05aa025c199000e41fc70080551c0a015c6fd80050003149495480010006012a02ac199007e031c02b8dfb022617ec1b28e0709521d8c2fb8055065e14e42fb823480ab098402a4365833204f4003432f80ae066436c8dfa859302542d893ed2d5909864b989c508c227aa11ac0f329b1066602b819905ea00fc06380050c7e41fc73382352746389211ac05703320bd401f80c72b0218fcacd815d05f6395417491e51cd61a0c83f8e6717060012110c17f004a47520f2c7630dae523c91e4199800a07940cc803f018e015c110907f046a399c31185050336109211ac1e50332088401f80c725a6203c44f907f033239dc19a920909cd088601f80570c7e0a4cb1d85050ab907960cc803f00ae07940028221019e152c50c4221a0fe28620f2c03f018e015c31f8e2520fe5874733880f113e39dc002419980ae0664735863f20fe399c9f380048333066432e907f1d06040c002419983324b4c00240938c6e1db422a84672641015e11080c5252e015c0f2823501263a0a11ac1e500ae0d9411a8221018a0c8c371832b2c4a0ba4164800483cb015c1b2823504c2088406283231c0a37e4371832b0c4a589417499471c0e07948ca80c683cb088406283230656320c63f9019065e0b5c1f994cb223a02dc8e480631bf2079410081f9070237cc0fb80048703009c0ed817326c108d611080c50646060411a8c8318fe381419591c9016e009400f8381018e06740cb81891bfa37ccaf68df487034654110437fa69a38ba11ac19b046a031a1b2d28904410b261308221018a0474c4386230a06651c9958e8484c30794130405783ca015c130ce031d02024ec43800480af0884062800500ae04746da85032656621c7424057867a63d400285290d0608840628c81190631f470086cb0c7a14141b293e701261ad402b82e90efe0c246fc8e070dca0dfa110c1e507ca088413086e5000e0b240f283810ebe1dac29584c30602001408e98870a0615743038ef10fd256ec99682e4870307941f28007039a08d4063819b1c6509860f283e5000e0bc42d585f1000a073408e8db50782197429586e3082908862f980a9018d079601f80c70442001c00281e50dca180408e85030a86534c407889f039a098432e8d7d2f5604e429089b50a55079613082210cba0bc4003803f018e1d8c2fb838105fa14ac1d381e500090e9e01f80c7000e23cc47b90e5102a5a0c0ae94a529620c6a1c0c763000e066c3668683039a468a110c2210702140c08e800487030314ac9803f018e1b9411080c5063e433405b802703da066c00292892f8a13643118bb30eee06c45674221818a320c63f82211c0e1b9430081f10646) (q (ReplayFast.packedGroup 6 0x20f42b781d10a921ba40b340e780ae005434186cf000e00148d58117239a202c04885ad210a0bd440991930d3a186c40788031206219c01791af0ec62054496883f1126231c07384ad077a0c241a283eb03a201cc00686e90ade15240b3c5550aae0ad4b5195470c21059600a8057067a001c00282f50d061b3c8d591cd1026202c85880cd23261a7440788031206219c01791af0ec21da43fe888f11be238c497888501ce0c44186815d005e494c089c3450225057600380150d9e1a0c8d58057022e03640a8c2db007e0c3a08bcdad007e108a089c4a7104603c609a95d881cf1b3c34183552ee60d4a06cc0150d9e001c17a8683000a473440991930d3a186c40890e5005e46bc3b1876123560cf402b83032a8e0364100803f0bf21854abd83992e62166206cc007019e03640d7841112d503660b28413037d0336003838b19c6199c15182c50d1600fc1818413019e268a02bc0150d06001c002802f012214a402b91cd05ea1b3c8d591af1026202c40788150ed21d843b1890327a6200c1c7978109c2004426f82b7018f00bc3fe88df11220afc994925300e60c4418683eb2dc212b202bc005002a001c02b85ab0b9e00bc04883ef018e51ac27b80cd0c1202a41e084370852143cafb968109825e5c234849f081a07f4488932d2f4a149a063c00700ae0fbc003880b0a5216ac04881290a1e031c20680832655031e40890e5101622e440988d90a5216acc3886cd0be21dfc07384b73091015e04884db2e025cfa02ac2e105ce112c207845101e1005600a80068097142c5874015802a10f400298130811005600291cd101e227c8768408800b005402b863f0db2005406c804b07ca16ac089800700ae18fc17a809100aa045c2d2957d000a073426d8151013a14ac06b880b018e5c0430681ad0cba1b7c55b8a8902a65bc208bc01501b2045c295800502a3005400381a50226015c31f804b07ca00ecca695030be6204cc1480c72326605410e40d9802a001c02b863f05ea012c1f2831b07024ac440890e5000a156c8b596290d1e036208bd57b0356001400a852100aa18ac08b875f02a213644ee41518c0e044a08bc0150c56001c02b91570c7d044e00a800700ae18fc17a804b07ca0bc436d81130a5600143b185f12d0e1694abd85210c56483a089c01505e2015c31f800705ea012c1f296850009036600a800700ae18fc17a82872561035ec2985f3037653541ba96d50dd2202c42388db01ae03648588013043659a4205847f110a5bcc2ef88c90a4615b2081c1d72f9503c69d981088037030c1d980b5016612f4b89401582060014311811300ae37ec0258e0318fe320c0a8801b018e17cc0c48df52af637e400a82d509fe1364702952d167a15040d1401b8206006c6f98c7f1906054402a972303aa0054702401b822606040818151032e063406380f11be9005602b8dfb1bf20bbc0258e030a521b3c2d584ff0c4a006c8608fa911e2005400194368227001408181131c0a045c0a88303049a040c70280571bf600043118e0100ce0d6cc5782e51be6101c20988331be9045e0258e030a52015c6fd85ab1bf2509c00a84ff1895044e08181512d7637e4002862b00ae37ec177804b1c060b5426c99473269040e08b810302de001426d81cd012205440258057013a202c0ae8e5d191e3234b8081131cbe388c0d1989f0186031a0aec1c5039a040c0b7809d10224394424880f113e202c858881310aa464c0028151009618ac8319283210e438c97781131c5a140c718977b0dbe09143038335249a030c06385f32c8a059c3af815d0826561c3079707046246740f741c5839a040c0b7809d101e227c405800509b6024402580571cd23954b809087022638920b7c057051d044e081800502a2012c02b8113194e32ac7348e871cba075417a83350c5648ec063881330a6215474486df249a05bc91c9361088a114416a8a7082df00a4121802304a262b2089c1cd000a054402a80570b56071464982071cd6075408980c7013a17cc40590b102de52940ae41c58b560734002815100aa0bd404e880b21620844c1683350d8e075406385f302de057420981ab01be4d8489c9707004650d40f581ee82df0cd40dd9669038a05bc203813126c20b8c0118fca83ab030c0ea946c8423073417a809d10224394c3880051092202c858881310aa040c0a88e5f1d1618ac10880c701860d92108c60701d2073400285f3029e059c0ae81ab09b22afa0b3c1bb277a59a40e2821b002e11d475b8262820700140a8805500965aec126830302ce5984c5795472e4659dc5aa861b018e057408184db0122012c02b82351cd23a0417a8210846b1a0c294985e82cf045c00284db039a02440258057046a059c2ad8e251c5a0bd4b80933282cf012c02b819902ce39a211ac1512d76045c00280571cd65dec17a989683475aec19a919b066e02dc013806324724d84269841307ba07e40af86092e2d05460a8800480131dac34195910d3e00244764151846a012c02b84db02a2380c6fd8dfd0d0616ac294991f0d9e616cb7c91a911e6025406390e51bea531c9a68df282a308d404881a3007609bc04e8117833655f40a8811684df136c02580571026202c8c997011cd2616c6d64235800a015c11a826f05d2044c8f2950484df015c16480c7066a46fc203804b06fe) (ReplayFast.packedGroup 6 0x552428781a7250204b4023830681ab005436f8145177e1d0c3a3877932aa1b1428797348153140c4868232814f015c17e95810d7e10a41278166810702ec0f1800480af020c01f80570bfe13dc053800731120012053c057010600fc27b85ff2812001caf1836e80af029c0028515014e001402b80830bf6502406c800701524e8431191f70ad5029e06a846900da04e44528815014d03560418057006204dcc5085fb01b2140c287837300a201d4400880d014f51ac003405780ae020c05380150dc61b7c01f85ff0c3e1774c29800680af029c0028031002a1b8c36f80d5032e015c1f7813b0ab6142c469405781aa029c00a86df000a001cc50805681ab020c05380150dc61b7c01f84fd09f613dc2ad8af7000d029e041803f01b61b9436f80a70bfe177422080a9000e0bd4b648468814f020c36480db0dca180436f81d3014e00fc1f784092812001c1b980d5006e0bd4ac8863d008a52c4214880b02f20c0cc088b9881b7036c041811502fe04bc3b18128825f029c95688a5102a52a40034115814e1b2401f811509ee1c84311851f2629045608a861b0d3604a4097800730a608dc1f7412f8bee029c2ad85cd11ae2054a5880068253188c2064115814e1b2408a85f7081a4c5428f8720822b029c04086c90ee619dc2068515000e00dcc29872b329a0fbc21483010dc6077c9bf8409029a0e6c04682cb0a4d036e041803f0bfe187c2349409000e15acc43818c8153066c00340a78342001a041c129010604a41cc80db014e04bc00385ab08d219dc01b81a1015202ec28a84f7048a17cc02b8d5907de045421440a986e611a40d085ab006e00140b784f705520fbc37180a9321a3564214416f834200dc2d585f328a255cc2818763048a1032094c129000a02ec00381d30bfe066c06d93a10ad504a606d8007025205bc0cc856b009617fa0ccc55b1df60e741b7416fb02606640b7856a8333604c03682a90342156c2d5809106fa141431197c10a461a4412c412983a6185206dc007033204a428780a7025e036c00292752f6615cc0df81fc840f015c27b41fd8a1e04a40cc80db000a5ecc2b980a724ea04bc30a84690bba17fc2d5803b0be6066cc298d590c3e07d42ec41bfa9622044872995d0a1e0e641f784f700ae560c36f8607039e10a206dc0a700da033c12280db037e0684a58880f1022227c87296c530e20e620ccc1290c1202ec00380050332029c36f81bf034252c44078811113e4394b62839930e210320dfc4692c8217720ccc50f01b2142c9a1963b0bb904a628780a70dc64ba409780a70252001428780a7000e00bc3719813073213dc06c8ad10b5617cc303957302ff1d8c20641298a1e001c371912b01765ecca5e80cb0af2136434d95f72916161401094f3059e428c19284930d8a12440bf81af04fa2ab456586711599029e0fe801500da066410380a7091a13dc00380150266103420485290b56024434197830d9a33e446682fb025252f429340a7800e068400a80cb0b56047428180bb026606fc02282cb1ae2023409880a705d253742f885f309f906fe00a80bb0342156c26d9283037d081e0cc81fd08d2001c00a81330c3e17b42204199802a07f40cc8469088214a405d86830bfe12bc0034199802a01b42d580bb0a2a066431a82b708120fbc27b85f3032e001c048805705ea053cb0e86072abe1da43b0880b0aae5c0484284e1128a22c42864199802a02ec003855b03420664c4f842e83fb18541cc81d3b2ba001a0e8c2f52181072e190988f25910716217843d2e42174a0dfc09106260c3cb8097bc831b614c2ee416fac6217720b6d8873026111c1b74167b02600120b2c0bb0009045e425885b0631036e27e83870c3e627c20640d581aa066c34d80cd01b614b41f1843c81b752a49c788130a0a464c17a829c81ab0dbc27d830f09ee21bc21740cd8a4e35f42044057b0a61032029c4f7007e0e6200ac0cd00ae0014003815d073200140038057019a057401f84f7002a001408b8007005e51a440588a72c36203c41388030336059402b80cd02ba5eac293842906e60c1431480530a1e036c8878631315e170c00f804908d203540e54165800a001c02b80cd07de05768769813114a0f9c40a803f28d613ea08bc0071afa005206cc0830a85033600a80071afa0054367800705ea1a0c00291cd1026464c34e861b120646ac02b80d90c3a033206cc007067a1cc439986870ca61474359803f0612033c163819b2d460c0caa397cc819b0054003800505ea1b3c9298007000a473440580150d06059426f80910b5a21dc8428057067a0bd436791ab102642c4066886701ce2044424880f10061fd401791af0ec61da440a80d90336127425381170d5e0d1408987f701e221fc425892110820544006806f110611f40b681d280df00340cd85ad0e82232c2a485bd043201bc33f41518b5a137c017809100e61fbc10a85472ac1045e17a932881b3001c00291cd002a0bd4367881310ce1a0c8c9869d1206036423b847b06a6195c35940e7861a0abc1a940d982ca039c441801500ae001c367868302ba225c47381512356036408b415d80ae005434186cf000e00148d58117239a202c04885ad210a0bd440991930d3a186c407880310ce00bc8d78763102a12b41de83eb05760fa40398309001a057447288e31192))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9200ec007025e0f2c09e8057015204a4096879d018a0344191831f219a4a5c05b8025003e009c326815d3012048c00e82df06f605cc1ff932f0802041406a401d800e4a5c17f836d003905b62788f00803b001c3b180bd09b205b400e85f72d22314432b8c5682df001c062832306ce512c8f695a882db1d8c31189f482bb001c05e8005051a16ac0a09813029b3c24bfb8f0e82833c0c847843f212904f60038129025a031419195f7027a1bb437c862d000e1cdc1e5864d017a2dfc94482d6827b001c0628129025a0c8cafb864d028a034405483dd025e0c7c86697f1252a02dc012801f004e2ecc26c8bcf0c320b9ca41813d02b2472a09ec77701c62b3c2fe865115a504e61ff84010b4504ce10a896e825b001c06286e3037a04b2094c00700ae051406280d101520c8c3728607026604a408a41338dda1bdcb829825185904be00380c503ae1824051412d800e0314054832306561b1487980b70c9607b4ade4129800e0314866802730120c7c05b81ed252e02a419186e321e207bc0e5864b241608b2091c007018a0344191814501520f74866802730120c7c05b81d706ee0dc4a2583fb07fa448416f84d902e62b240ed80e2822b0f748888747266103f600380c506461b8c0de832b2ca903be00385fb067503b616189e281b7007c01281ab29710366c6a8f0a81af1424b2c40d581c606d44ed40d1800e018c0f380b280ff14a403f91fe819f1124b2540cb851a3b9478181f71d6902a600380c5064e07ac05b405d800e00fc59a81af09b201744ba80bf018a001416a8a7b20fe02a202ec0cb000e41fc01f8b35035e0334067805d06461b943268b6f0ca225da02ec00720fe00fc7d1805d000a47bc28a974f12e219544bb405d80da017497a40cf800e41fc300803f1f46136405f80c5000a0b5402e80cf060e034429f8a7f084e19442c88a7d0b7e18c4ba7845305cd0346003803f1f46001483f805d05aa29d4284850b211a3ebc8238911302d033e00380c5017e0b54002907f14de14cc53a80a705ea605a066c13d000d032e3118625209902a615f986f00bb0afc15c805d1f1a4fcc819401d803a408a053c50b0a124192052ca4d14961ea451d409b807e407c2408264813300fc03e81ae8107258c4b0834f12b501f6003803f2d625fb492c4057800e07b406292ba80a75444a82404bae3a001a00ac2f51371001e02b8053002a001c02580cb049e555403e8409310e175a03ec07d01360f8c293407d8076621c0b680ed0615012e025805300fa001c00a851500ae02ec37383ef027610f427d803b0c461d8c36b8683033609548d180ef0a0a0ba405280d106f901f6003801501760bd403e820732da5b240cd84fc80fb001c21a996d0811014e0418053000e00ec03e87630c461b5ccb680990316029c0d283b92a050266cb6863b0dae188c3b1803b013213ec0cd82eb000a02a49eb86a28153015cc8a80a4813365b436b86230ec600ec02b803f01760f9c00285ab0be2142c87685c51146154c8c99723014a1a8a041c053000e01f40258057027604a436c82f516ea001405d804302ae13f40cd93a1241e27f418e876b176616e42a9829304525aa406b865e80a701f41f7800700ae012c0bf840d30a613dc02980bb0282020c2d585f1039a204463990e508525a0c07e85c280fb012c371807d081a1b5c04d80990c4a1b4204dc057000e066c0d284f72d0210a204cc0070dc6026412b86d08133012c0bf84d90a4e31ac56582fb0eee119c5d0407d80ae001c0259813310e00140658ba9049e55541f6869b061605b418e82fb0336651a025c04b0266001c0029813009604cc0028607002a02642878373000e01f40538d830da101f602581330c0e005404c850f0dca6432025c0070096145402b80bb0c0e01f427b83ef03360bd404d881323260264066840903a2616c30d95470851026636f80d880fb012c28a805702ae181c3d0803b0c4601f426c80a5013224344fe88130a0a154c8c985a921d61d1c05486d9241e5ca43af85bd13ba313c5cb87d5060e314c228847f17c502a628a805706fa10f4c0e9388814b0bd417d852c80fb015c02581570c0e14549a580bb00fa0ed417a80a70822551cc8a93a103820df203ec6230076012c28a805702ae02ec3038145013224344fe8813102214142a9919321ca1684875807d09f610f41be86df052649d42b983e7039e521203ec04b121a141401d80991026464c875805702ae1454303862313fa154c2d487430b42219c02180bb0db243d4907851f0ebe16f405286df189e01f45cd913f04da18b43c695b50e0a04b2052c057038a175c18180d08097181c00280150dbe029406782452bee140c119963b02ba13ec025837c814b005436f80050c0e02a4bca80d9014a0baa054c0a9002a1b7c02b86070a0608cc06a81ad098a2c54b9184d90d36277206ac0a7121902a602b8153002a1b7c303814501aa06b41d8851b098a530cb8280db0e8e1f4424986c50eba1b041b0891f227e563c34d81150a0608cc054890105ea14b208ac6df0c0e03642d080a50245036e06a805702a606b4a6180150a66131430386df0fd61e3c02b81530a3600fc2d394a52c21035600a86df0c0e051406a80db0ef20a2c3c49955237e1fac3ae850f0666132c50340db80ae054c01f86f30ac61c9c2d185a90212) (q (ReplayFast.packedGroup 6 0x28fa087d24f000d03b600b84d51ce6648a029c01700a503660038065053602d2062d5e1000d030600b927c817b005c0c5819d1d9502a600b83c707a6135a051d239000d026e487809b0f721eb43e38c168137026c3da87c118ed026e60987a71829017e00b846f21b211c2020c01704f23b2a00ec01720160bd47674017800e017c060831f002e0ba47d590cc802f017c020801d0292005c4a580070082005c0d0818100be052406083230c1206f40a296811a56460200bc007008202f4002802f013a202c858881310aa02a402f814902de03041918609037a051400e80c51ba23fac99180a3036e4ef400b809b2512412a062c007008202f4002802f013a202c4538813232602a402f814901820c8c30481bd028a007429486832c32586c365839b0c365ddc8d19323014606dc0628fe71fa6143c34997971765031685881692cd902a6003805f008205240b780c1064618240de803f028a02f4002802f1b924244991814b098e09040c0839b2512412204dc007017a0014020802f21c1025e4b9813312b1017e0c781450bf6475c003805f0152010406285fb20fe07c410183230a860f742818097023a001c05e8005008200bc8468d7d2f56411cab19076812f001c06285fb0a86140c054832320fe193405e8005008200bc00e80d90822026c04b880b101e204440190e5218603b47f589fb0b625ff43a3814081db001c45380bd2c36001204dc0070082007405e809a81b3621c020405f800e02a4020907f01b2621c00380a920fe03642fd8041003a02f402f809b8fe6026c811405f800e02f40028041018a41fc898820303e21b942fd802f003a14240878feb1fda19f49f4805f0c7a3f4c156877d13aa03b4922854c821f001c02080bd000a1b940178185012e202c40888a721ca586cbfe909481b3001c062820303e20c8c1ee86e50d9202f40028041005e043c846901f211e1a0cc75944d20ee411c25d80d92f5d043e003812f0081036e363800681b3001c1bc8203058502a608780068083001c18f8007008206f408a86e502de0cf45d2803f018a0c8c05e80052b525244012801f00c607040e581c501b606fc0d39323058605e406c82f9057a64ccad6818102fe1d8c2f880a88397001c06294910dca01040de816f067a2e9401f8323017a131c0df9322838b001c062837b05d2069e00381c1018a01040e282410302001c05e8005008206f408a86e5018a52440b7803f01b61b240bf87631232069a0e2c6090081070600380c52922010401f81bd02de0454372833d174a0c8c05e814b037f0c5c67341bd800e0314a4a4115800e01040b7833d174a031419180bd000a0454991931f19b25fdc6734115837e001c0338041098e0f2c1e4816f067a2e9401f80c5064602f40028609022a028c0de80b108020e0a0dfd7eb000d06f63ce867301f905be00380c502dd010600392890081069e77f81ff1e150106003801d018a066430580408333001cc19929e8083001c0628041003a02f40028199034e0c0426c862303623af44ba41a7800e031418f8323017a58920cccf011dfa19f476e418f800e031400e831f219a02dc01380632d260b9a06bc6830d96035a0c6d7612e863c1a020c007018a4a5c003817f0ec60314020820303e21b8c04086c9003a02f4002818d197a3b04762867d0a12586c31e86831d7222a494e82c323060c2407695bf2dc90636002818d1daa5ff4468889f21da3c020c6c5b1012a1d8c002962d03fe3bf20bfc0070dc61b9400e80bd000a3b1c787906b1e110106003928902fe14c4020417f800e1b8c37286c9018a007405e80051dc23b8c75c8ec91dca05e4341877f0b6617cc3704041800e063437186e5018a007405e80050c4a0ae40208199031e05fc06c419989b22cf4594850b1dfe106c767418d800e0314191801d017a0d8c16b8167016d05fe7608ed11e0e06ec0c486830a524a9446698711e11010600380bd000a0ae431286e30cfa010478041799dc23b8c77284f11dbd05be00e860a82db4db4003416787924f020aec00703da4fec1109122829b300c603814d0f821ee4606414d980e303c3e38c70827b00bc387413997ba363a097c0bd02cd04b600383c907aa079c9844129800e49bc98440db9dfe036c7814123b146423a07ec14d1e0503b61b8816e803b001c0629297003903561d48284803b048c00e40a9800e02f400298130c4607fc3b98eb280af25c4aa98968803b001c06a805707ee00742cd858f025218240628bb30eee612c06f80a90215015e00e853500ad036e0b68efc8153007c8664057800e031419180a90252015c07e864d0f3a035406880db01d9048ec1b800681db05745bf83f913fd036e00380c509b20f2c0a280ec81ab001c06280d101520c8c0a283dd0dda1cdc37c873b003a0354316852f0cb5035600380c500ae04a400e80d10646051405483dd22521e6c376877101fa14ec39b86f90dda1cec3168b4d207e057200ec0070252015c0a280c501a202a419180bd000a04b43ce813d003a44a41ee86ed0df21cdc28087710c5a05743b180d506ce0ddc1b895a924a248a415c8cc73026361206ac7630e6e31b448786230be2372200ec007027a0314094801d01aa2d54a489141294103560038129003a1ddc062813d0976360402b80d10af65ebc003877706c60ffc09c95a901b6) (ReplayFast.packedGroup 6 0x9bc2d580c5017642c413e814504c601d41189349036e02dc05980630c1206cc08740758546024400b829d04de16ac06280bb065a06f403380b703c642141088232802f09bc15185f3018a09f40cd8075000a51ac09e80171022154c9108385109243940988263043606dc0dd80b7016608c4012801f00c65aa4085818b054a184c4e28607027501d616181b70336031405d88b904fa051428a8365008a072c03a813b072a05041194075848a0f8c1194017833602442f985ab017622e4136946b005e04f4aba880f1022154c401884921ca03540f180512c5e148c0cc8209002e01d20ccc7130be616ac85c85e11bba11ec3d485450abe1a2446040d58be60804062814500ce0b4c17881990a1e0d6c18d81b7054e281c85c82192b06098c09880d50315031605d826504da030c05f82a3053a0014048819b28d6204c40788112326209c87280c50d0635f43659255039618840c581f504de17ccb38964500264efc9e985530ec208c427084df2cc21ff4131886b070a2aec64a41f58176229c06280bf047200120f2c31f03c5031611982a301860a7405f800528d62044872880f1006204c8c9819b03ea078c9ca81cb018a079409d837d019a062cac1826e83eb08cc15180c3053a02fc002946b102243940cd8145063e0de4287826f0ae60b5cac19871031607d409d4239863e586c0f140bb854608e411980bb053a202c13e814528d6066c00283e306ca01140e5423981760a744058141000a51ac15140bb919a09f40a2803f0186182413780bb064e0e3c1bd815f0276092411c40bb8702019c0f1803f04de16ac05d8005046658b404882a28703030c059832d064e08c4119809502d2078c01f826f0b5602ecb16800482d300fc1378529065a08c404a80c3016a0c2405981b70b5618241ad95f7054618e436481912e761a0c0b497e30d690c9e40582a302820014017946b053a06f41188191013a0314193430f84020dd40c4822080f701ec187805b008646941d783de861f001403d8efd2dbe49aa17cc1d50591097e002814184220be203dc07b000a016c02191a5017e095c28a830f07b60e0203dc2b300720bb403d946b0c4a050203dc2b3270a01ec405880f2162200c12f8049001a142c80f8007007e030c7f3908b01660644c5243f580ce5f4c033857e825f1b4c09743ef90ba1d020a3c159028e043a1f6c6070fcd071e0e3969087d702ac07b424f83ce0c7c12740a7836e0c1200bc017014d012e00b804a800f4d3400341038206001a034c069000d0a5614a800684ff09fc00341a3800e005c0d143e9a9e2001a0a1c143000d0f9e5aa80068037006c00341d583aa001a0dcc1b9000d0f9600b91be8593001c00b82c882b7056c00341a9800e005c0d443dfafca001a030c01700c107260e4800684d309a40034059802e01621aec35d000d0f3e00b91508783005c57a43b9802e640a1dad171000d0ec600b9514875f4c7c00343adab2a001a1d3d361000d0ce619c80068733005c56c438fa8da001a1c6ca73000d0e1e6d580068707005cac04381802e43221bfc01709490df6b5d800686f754a40034379a53e001a1bbd429000d0dd600b918886e7005c8b24371802e2c021b7c01708850db6c2c800686cf49240034365afce001a1b1c01710590d8600b908886ab4604003433da612001a09fc13f000d0cee00b90c6866f005c3eb4335802e13fa199c01718890cc600b8c68865b0f7c003432baaee001a0c5c017031504ee00b813a864f005cc3f4325802e2e52191c0172b850c86c068006863f41fc003411f823e001a18ed83f000d0c6ec2280068633600c00343178ea2001a0f8c1f1000d0c4e1d7800686234f34003430faef2001a186ca9f000d0c2e8cd8006860f4c8c0034305a2da001a180d67d000d0bfe8ea800685f347bc00342f1a922001a170d5df000d0b7e8f2800685b7005caf342d991fe001a16bd589000d0b56a4b800685a724dc00342d1a49a001a167d217000d0b2e92c8006858f44e400342c5a32e001a161d219000d07ae0f58006817302e400342bd802e356a15dc01719990ae600b8cc8856f005c7ee40ad815a001a032c065000d018e0318006856b005c7ed42a9802e403a151c0171dd10a7600b900a8527005c6a3428f802e333a143c0171b3509f600b8d9684f3005c839426f802e419a136c0171b21099600b8d9484c7005c7cd4259802e3dfa127c0171f3d090e00b8d22846f005c7d04235802e4042119c01720d108c600b8fd8845b005c7ef4229802e3f42110c0171d7508761968006816302c40034211866a001a103c01709a9080e00b84d683fb005c26841f7802e0c1a0f9c331000d07be00b906c83db005c80641e7802e3e720f1c01720c9078600b82d283bf005c16c41dd802e0b4205fc0bf000d016e02d800683af005c16a41d3802e40da0e8c0171f19073600b90388397005c81941c5802e3fea061c0c3000d02de05b8006816702cc00340b5816a001a0e0c1ed000d06fe0f98006837b075c00341a783ba001a0cec1e7000d02ae0558006831f078400340af815e001a0c2c0171dd905fe00b8eee82f3005c754416f802e3baa0a4c0171d95019e03380068283204cb19880e826725844e18071132104be15f94732c35047600b86e6822b0ba4b158052814b029408a8a590f82290208ac7a70f6a))) (q (ReplayFast.packedGroup 6 0x14cc29b80af054a0ac40a682ab092e1e6c37786ff227e45641e3864b00ea1f243de82b9947e01c459140758a7214dc0a680ab02e201d415bcb210f822d7203ac5390a6602fc05780748563053409c84970f361bbc37f913f0e9245641e384030c9605c4b8182b1056b61cc52342b186460ac43df8b3918a10ac651d8071163901d603a87c906461ef45fc8c0909c62fca03ad4cf00ea01c4518834514790aae09c80a5038e1ec403894ce854b5a843628673072644b437f903c854714fc29e8672853b0bc435d83e6828314a4780404182820102149ca2d14520d3c50f424999ae334c1248ce484c70704131428f80b602fc05a428780b6010c05980b503bf022421c800482c70c0cc80406d80da058a0eec06d03bd075e03681dc810f01b40eb4005810e0012044c089000902160428004811b0234002415582aa001213ec2cd000909e628a800482af055c002416182c20012021c043000902fe05f8004808b0114002405b80b60012063c0c7002d050e287814280ab5d1c02a41a3828a068a019c5230065073e16b81ce81db0804076401b828a006a04fc09f017909a61c8826884df0d740da414f8336053a004c2fd001109b61b580bc84cb5bac09e4263807e588a12dc08f187909568cf80bc80d701ac05e40c581be0312127c225017909269ef80bc84874d1405e423984b6005a11acda7017908cea9180bc846307549f4422d83aa241a10dc1d521a104b61e8812c84331f445f0415d82ba44ca0fac2112205018e03182a483df58c405e41eda4ba02f20f3c0650555021e02d80868113016c044408580b602120f2c21d2e0d078e10882e283ab0afc05e41cb814611141d3419982920bbc76441959d7e06247674183891605be1fc8202817b005c285813d018605bc0a4939100b204f4061816f002e05241bc850b017a0dd49a18259030624040e24183acc2160cb4b416f82de01640c183e7002e142c02c850f032a04740cd8198832b01641bc85730302023c03381450c8219140ca830f06720ee420b93b33131065609e80c30179060e0b7813d018601640a2837907ce143c2b986070306190436f81cf0179060e02c816f063e0f9c00b850b09da18c40e586cb030606144868901032a0ba41c181d3315e093a0e5c631002e05fc4868901032a0ba41c181cd315e08da0c1c5290f4218e400b850b0c4643b40ff8683120e228c16082b112061fd435a86b10cf2120c18a870d07dd05be00b850b00b205bc18f850f030a060c0bf81cb0be6066436586071841072e29c813c830701641f38639027a0c7c0c2850f05720aec00b850b0d4a060c36485410dbe1aec35c813b21da0c142fa8907114206dc1d28bb505820ac442482190f0204d493c418380b204f418f8185002e142c01a93ff280a17cc0bc85530a6e060a0ccc13b002e0ccc31186d704a9060e02c83e70c8a0de42bc85730a1e0c7c00b850b011e051461086d7071a04ec5b193b30e8e53ba0b7c2eb002d05a60e282350736052209ec059076a04f20a0c1a104b104f602c83e705e2143c00b910100ea188c4e9411bab760b9205ec0bd034a062a06ec1f3016d03569d99952819b16442ce8694818b009406e838680eb142c00b4059818a046c00b816f019a0a3c03a80d5028a43b40d182c900b1031608d80c502dd033608d816f018a00fc08d816f00ea005c09e8221294a033209ec11b007e052406a81f1002e0a3c0b78075028a062487686231146228402c919321ca0efc09d86df24121e34a978487097e5b3a03ac07502f2046e06a8075002e051408d81e70486141c09e97f70c4608dc0d183c0827b046c03a803f0279046e00b8091006a050401f816903de141c00382b70b6206440c18279210a202c44d809d0236438c1c1861b2a8e074a0c1c03f050e005c0a281d50c460f020b4c141002e035401a860902a606640c182b5032205a487641838c12054c0c18199837a5c3a0c1c5ab02a618240a2818303020cc40c883b329860a4c258813b03aa0d542f8822d00ca1a0c366877f05b1060e00b80351cee05a630488a1114a439440a9871013a04ec1978382828305a40f6963d002d035600b80c301aa05040b4963d03d905a602880170a0e05a448081c503064b5cb7a83c08307188c00b4169802e594ca35414181aa030c03a813d802e079c12c850707724e4206ac13d02de014400b8507006a035403b807502f201b415696bd066904f60b7801700ea05e406180cda1da01660c581491136228445390e52b0606142fd813d00b2088404a85b1210a03340bf40d59002227406a413d8bf6005c2838149294a0704190805923ce159cb37817e81ab43b400b40c5802e5fdc0bf40bbaa261e1405b407580ea005c05d98a103d902ee00b839d27e6052203ac017007e01d40f7839d030901d6061803f002e051403a850700a20e74147847302fe5ce40d1818a80eb005cc44816e802f005c0f28017017601d40e08231012a16c406290850465031605d90b1002e00fc14e81b7038208c42d8818304c609f40a283df000a0314066813a818b005c01f829d038208c42d885f70ec655d41514075818a02dc10882c3000a02ec453961b0465005e00b829d018a182403a806705e20d6cafb81690d7608ca03ac2a3002e0a7413e8075012209bc2d580bb028a078c84282f9046501d61518017053a) (q (ReplayFast.packedGroup 6 0x27321adcccb0f7e1e944e743438f4204f4c9180ed04ce0dc219cc6db027909fe229875704fd0cd637686f70ee10cce05d90bf03710cc68b796a1016d0cbe19789cf139a1e9c4e2432f865e28243e089ec865f1ea43da89ea85ab25fc4b787a912f909fe0dc827e84bb0604617415782ae010c002423b81fa00fc0a28cd91dfe0e3c3bf8f008327252c75f81931de5033e0598025019d078606c81450e6e100409a810503c1060e0c189b3047626943d987a90f6a1ebc4d689b1135226bc8a7859b0a76097211dc183136608ec3d0829702de0fec1fe825d135e1eac3d689ad0a7626a20c1c23b0f420b544d68531065e26940c1829707f60972197c2d5135a14d44d487c70f820cba16ac2d5134a1f143df832f935e08644d842d584761e8419b8183052e0fec4d7825d0f8614bc4d4425d92ba26344d38071011908ee0a287a1007e03f400b825d13661ce485f80bb05aa0e3ca3f89b1172212f423589a507e60fdc3dd823a84bb1df4304825c857701f40d7896f02de0aea051c0a3004e0c2a0dcc1b9061509be01f826e8417272410587c113cd0cae01795f486530f2c1eb8202848f07541234321864204e43e087b518e90c9e3da8b20864304e460887a7181d0c563d38be8861f1b7402c425d935226cc3d687b50f4e26bc4d2825d13610be6756803104610bae1388f0880971b7c025427584661b6413a8eae85c71c649e142d985ea4a4210ec3d907b60f1c1e9821d02d90b5e0b781d512b50b3617d81c48497011412542c585ea0662161c16f0ee90b0614a80c3057707544b442b1af92059c002808d008a5272118cefd04623c02152ca3b148e0d3c510429f8f6e2922128c2511d9d0a6e14d81dc852f04fc101416f827e05ba14ac0c3026a0ffc92d418da9420474ab692bc82ab012411a40fd82ca080403c824902c902061848049016901e605e826704a201e4040850b006a5b64954979f01fa3b7cabd83b081fb1a9401a84db0d064aa48768f051d82063444d409383e6063c05b408180f21a94061814500ce023c16982f10636069c304850f07ce0de42b995f7293e248c153811d0dfe1d1c9a8815f02aa0a542d4809307d901e614b8609053e014428380c3006a051406d8f0b19ce148c0ea86d90c4643b412788a3113622844528ef9033e1fd445390e510121a04a5680790e7e159c09885a30aa63f0c07e815501025ee4ae9829481b7036c06181a305910a7e06183af1e0e093c0d18ef484a3094405e82978db209d611682718c720f9a133c03f04920c7c128c2331da10926b2080bc83ff141c8148ca32055067e032821d0169037616280dd060d055609f84cb060d020609e86d9045a43b428581d50c72228c0ff87f50d021cfc04087eb098a04fc2658249060d020628581d521da2294404803502aa04f436c822d0c7207fc040850b03aa43b445187f50d021cfc19581a7033e12e20ffc21d01b2079612881e6833f43b44519193027a1b643af87dd091e07fc35182e905de0b941268ee282ab020409880790092014405a831b075e08740a5413581b20772095c3c3079a080a08cc15504fa0212088c4b3075a3bc2082c05b017e0a3c13c804503be02ca00ec0770a6614e400e80bf03aa2cb2072c3f304e2075a00ec0c3017e14cc07285390a6e02bc00e8077817e1b6405e401d86120ab46108bef15fa11e410680bd27c201dc61c810508660bd400e81991d9a55ec34c922d0b821fcc2038118820b4f8405e835310c2203444e91db2e5a3b3a03bd3e1017a0c241568135020a2e4c1a982dd076e21844318bdf17aa2034401838b08420f848ed8077095a3304c1a41058ebe02f417a801d042207fc76a40e58a6e14cc29c80bf018603946108bef177604440828341017904165c9810504ea30ac0cf8213041a2abc0958afc833f2e4c1db8bd507c20e245dd8477055a4f840cf8c370e5e07948ed880f100601dc02689172c0907963118ece833f2eec15682ab04321b0c18e8c3118761ab48148ed5033e408a09ac7c70f6a30dc10c8c3a820b0edc0fb845308ce0794173860f155e0dcc0148023020a2cd2088cbef177611dc6108c39053e30dc20082ab063a30c402c8733052e0d045c9811103ee075c0f284510b822aba088cc3905822fbc12b827104ce2f54218838907c22aec435886d10ea224c08883bd026a44ec1098a4315fa2abc1f59556853f30845dd8bef0e7e0ac41a08b93054a0a7c04382750cb50a9639f808703ba09c41ff82a481cb14dc2998539017e039415d82c30db20ac2161c53301ca02fc15d8bf10cb22fb4194866517d50a2e14583e485772ec4155831d17da01641a18b870ca2306c5f540e58a6602fc15d80e5063a2ee402c8087069a2dac13a8651176d0396299853705762ed43e480bf05562ef4072808702760d345b582750585039615d8533017e0aac5de85370a721fb43f580bd069a2dac0728ae1058719945db412b891e119c8dd909e81cb02fc155829f0a6e14cc0618067061a0c1409585e5092e07e404381dd04ce09cc1ff987701ca4c1215dc0bf069202f2158c14d0fda04ea152c43117de2eec5218c39186e085438840758a6e14cc29c80bf015e02ac152814d05620aac15d80750583533c3e487bd17e50aee201858b22b20c3437786f10c96191c1e9879b0eb90aae14f840103b901d605580bf0a72) (ReplayFast.packedGroup 6 0x1f2067c3d507ae0f141708776816b1e8405a877700360ba4051806100421e8467983e907261dc439187270502047416140b580360ba43d084a900c200840768cf3016a06bc59a896f02de2f5c8a98280816b018467987a128cd01fe00d807f016903160a28104816b01843d08145066a0412030c01b016a018403fc2f50279018605a801b0042016c0ab80b3036e03140678061059a006c2fb82fb03a25304114406180360ba40518021016a055c3d0805b016606dc06280cf0ebe03bc03083b90bee01fc17d81d280ff16ac03f82372d960732030c0610552010403f40cf85ea006a064c19b020e52a2062c325003502d600d832500360ba4051807d016a0bbc77140b580360ba4051807d00421b5405a82510bee03141328087057e571a062c01b05d2028c03e80b5010e0afc2858992816b008400d80b50bee066205ac7a1004209e40af801b05d2028c03e875f0332016c05981b702ae12a493180b5032e3ac447e80c9072902d602d80b3036e055c03f8ee11d62189c3b9407d80421d7c00b813d02fe052402d81570bee02cc1dc8179036e01fca60818500fa0882010c6090f42006c3bb802101fa051405a80c5078e0f141aa8be7245a0c92062c0b5028a067c06e40b58f420cd202bc0fd0c120b040b24021837a033c081401b8f42060c02b80b506d6563405a81830f4204fc1b080570042054c0ab80d5035a076c06287370035031630482950189035605a81830f4204fc02b86090042055c0fe836907fa03160ea80b78d1a2b1205ac02100ae18243d097b9031d015e02b802102ae1e8405a816f027a14c412040b5816e015c01081830f4203540f5877708ce0cd405a8593018a17ec2a685910b3a042205ac157027a051400f804704f602d404382bf132e051c4ad899112d2083c7d140d580ae1e8406a8597065e0ccc02b802102ae03542cb85310b2202dc2ce81090302060c0e48339041502de02b81830f4244f405b959701ab14c44e540b788ae081a02bc02103061e8405b817d01aa05ec0628057023e166c2ca832f0e361f7cacb882f021a007c1c340578042055c09e80b70f4205f406a817b018a060c02b85430b1e0364084810b003e011c05981f708ce0a140cf823d02ce075a06cc02102ae04f40c187a12b2e08f406c80e480af00840ab813d016e1e840be80d502f6060c36481e1026612a41288057065e163c89e8021018a055c09e81090216060400f984f016a204c18490ee80af1c6c3ef882f0822015a0bdc02103061e842fd832f0fbe565c2f385810b16042206ac7a1016e00840ab818303d60ccc2fd81e101aa05ec2c581bf0bd105ee39b8145033e4eca06ac76313b2259c038899e816f1e840bd833302f61ce40108183028a1e842fd81c9016e0b6c09f80a908ae4ecc0ed85a70bca02ca05bc7a1030600840bd81eb0bf6055c09e91bd0392150c36481f10e7205140cf823b0b4e179405980b7004a007c0138309092a043c13480d51b620ab40c090fb0bee094211dc159028e0c4405b41c98042055c0c187a1040e07241a141eb866209fc3bb417b83061e840bd81eb045f153429a89fe83d7117c103417b8042055c0a287a113ae2b7409f80a9065205bc9d9823b1341055e13c815682bf0a5c0b783fb011900860bd822f0f42008439c8300804307ac010815f0f422b7414b816f07f60a7416bc27901190a7601081eb02be1e8456e816f04df268415f813c847701c416b41eb8042060c117815f0f421cdc0be826f053a08ec16a8451035e0cac0f581f309310cae0d780d1028a067c1ee429d8f42057c0be8021045e2cd40c08413227a11b2137c40308021e840af817d02f60084117823b065e165c046813d047a1e8439b81a3023908f61ad835c84771e8439b817b060208ba0bec3fd052d05ee010818302be1e842fd826f05962cd411d8973052e0ff47734021830608bc0af845f08ce00842fd82cb166a25bc4b987b50f8e25fc10c897a804308bc0c1845308ce117c0af87a106620cd4010813d02fa5efc4ff8b35072603440bd81eb047a09060ea968e847b0364200912882fb1e84198833500421c9429a85310a9a07841c986ff02fa047c201806c82fb015c2d0825d004a153c05a94a107cd00860a2805b051e09e4059831b03be008412e817d14065f240f0808c845f1e843bb822f0f42057c10380e3036a0ccc11dc5fb223508be3d0815f040e038c0da82d48367047c1ff806c82bf1e84304822f02be063e3bb836b065d057e11780fd0c1200fc0c187a102062cec0d9833108ce057c4bf87b512e5057e0a28609048208f40c78aa70e6e052c03280b5061216742a186c902be03f400b816515560cac11d41b3845e1824081803f028a1e841b8809b029a02ec1b28531053a057c0d990310b4d0dc61178609007e1e8439b832f0603068c05d422f81fa05943048183045e0dc4222830105832cec1604365807e1ce41b2437183061e8409f860903fa0da43bb83fd06d640240b2860903aa1a321b5c03f01b602ea117c609007e088c3d0813f030611740fe83fd016e1ddc1b480fd002e059411785f11b5a1d9c0ea86dd24a22d7435e80ba845f182401f8223045e1e8409f818308ba07f41fe82d307921ddc1b480fd002e05941b585a32ba63f84804436b8f4215ec3808fe1057e2b121b2c38f01750d76665899f069e)))) (q (q (ReplayFast.packedGroup 6 0x1865898b0b06922c32029c181166a5ec40ad401f803602fc00d85330f420474010987900a6007ca7987a1023a0094010801b0e3644b46a283c7080614dc324831d00b2018c15f8b5f064e0292013c01b018606bc59a8aa6804b00843d09140803f00843d0875727f661f4909801b00421e84899803f22460f541e683c505fe019c02c801f004a1d5cc3e901302ba014c013846508ce360410c8831021a01b459a8a8f14e217bc91740278f42008489183d322660bfc39c83d5079a0f1401382e080a7021c03f40218036030c3d08053065202a4103802107f20d8c095807f00c2075a029c01b017e14cc01085370a720534155831d00b2030c03886db0302014caea8251218a1042038c01b017e14cc01085370a720534155831d00b20ab400e807101e6014a038c01b017e016406187a104a20bd48ed8077102643ec8c983090d8607fc651902280a7006c02980c303623af429c80770ec62b5a029c01b0a6e014a02bc1dd07a60cf2029c05306da008400d87a1017e14e4131814d27f60aac10886c280a7014c02b802100361e8405f80710a72053203ac3d3078a0772038c4010e92077437783d30f35015e010801b0f42026c050873708021d24379871f017e14fc155829b010e077418e812d00ca0a642bd98772aae1682029c0c30035008600d80c30042014c042805f0299014e02b809300a6598a02bc05f00fe008400d87a109160cec03e853700ae029403a80b500e2308a05ac021168a1edc5a14075853e292a02bc02100ea015c3e187bd16c201c452b4057804201d402b87b916b601c452840a5856a3082049c0530f42081c0498367004e072a049c093014702f403f40938db61e8408e807f00421e842b0824680ff02fc00d4053803602bc147808503aa014a03aca8d0f7a1ee461b4053804202dc029807500fb14cc00d407580422cbc5758b2680a71e8424483cf07f60d8c103850300a6070485f879b2ffe574c2d440538a06169c2f281f88043021400d80c30f42014c18f807501520ff419b8021079e1214163807c80eb014c18f808500be006c05f8059057e1b6c03f405f8a72006a029c01b01861e84029802100be084404990bf0a720b1c03a86c28127006c29c82ce80bf1e8400d80c300a6008404280bf0f3a02840e3853f00be01c4052858b061a0afc02c4053803614e40294061849a0c0c1704053810a1e8405a82cf0146143c2ce809300c2014a05ad0bf092e0b1c9b940a3878a1e848ac86f107a602141678649063a024c050c0610641024e1e9807d010b14dc00d407f856e2d02029c01b064214f405f805300ae1ea461d844d14a901f600d80bf00b21e846a2864d0e3a0afc031807d0a7e021403f8b4f16ae19545984085967e2cf432a8b2680ff1e846a2871d0f4e03ac5ac865516a101f65af8b5d0f4e2d02031c01b061e02fa030c6c90f6204e202fc05f17e60c545fa405f80be30943da8c3e80bf1ea4050405794a630e40388b5c80a7006c2a0853d017e014c02b898f0f4a0ae202bcbf30f4a2fd2029d225147a01c4590402187fa080a00dc09302ae00840c0801b00ae014c03e8061027a0b1425485f700be17ec3b1826080bf006c09e82f500ae006c09e8061058a01fc177991103763b82010c09300fa006c17480a300ae01843d080210176055c09e82c5010a066c05a4021812601f4031802100ae017c05981b702ae006c02b813d04ce032405ac18900ff0bbc75c405f80ce016c09e8267033601a40c490d31d71008600d82e90f420084013807f0109008600d805700a60ba4051802100c21e8402f40858036008402b80610f420212049c01b00ae014c03e806305d2028c01080610f4206bc59a8093016a016c02fc31b00be4fec04240b58036015c03087a1027a099c25482ba8127006c17480a30042015c03087a101760216731817d05a901f60cf801b05d2028c010805700c21e84029958708260fa40f980bb00be06ac172801b00ae008403087a1004e008c059807d01260a5c0be83fb04de0212049c01b0042015c08a8ca1045d01f6068816f022a0fcc99786ed0775018e00d80570649018607e832480af018402b801b05d205140cf809300c61cdc05a830708020a02031c7a100360ba4126807f00422b7402b801b05d21e8403e949906de481400d82e900ae01f4a4c92290f42093403f806101fa008403182f719b2048422c957b06be398a03ec7a100360ba4126807f00c2015c059807d0456089c11180472a8e3f241cc406180ae006c17480210f420184067802300fe2b7414b816f256d033e030805700360ba401087a1049a01fc141816f15b9018602b801b05d21e840f0913d0501015e00d82e900421e84126807f00ae01840228277027a08f429a832e816b1cdc1fb830680c3006c174806100ae1e84126807f294608ba030c0570f42006c174824d00fe0084af58adc80af067c00d81450f4204fc030805702de0fe407e8307002e0bd466c4057827e1e8400d82e9049a480c1f881fd052e487c22c957b00ad01863d0801b05d2093403f804504ee018203fc0a3024d01860cf801f008e01841fe802104dd01f6059802101fa0cb411582231676276a030c0b3027e05143d082970456089ca938306804301fc030802100fa05141288cc3020901f63d0814500360ba40cf8061049a033c051807f016a) (q (ReplayFast.packedGroup 6 0x22c07a800d01a61c5c03983a1055e21ac43a831f1bc5008600d81451a7e0412009c10506260172004c01b000e000409d84a1094e0dfc00d85cf007604ec04884db313e534c2f985ab0e1e204c405950105ea5c048c988551f8243d400d87610ab234ec69f8d3d02761a1434781c303460df443580bf1f2e0e8c0c34007803600041bf8201000e3c0c0d7800900260a3400d8fb52962204442480bf0be642e40db88131206202c0488413058e425400d85ab117204ec8428143211d004e00d80011f6a002405f8f03063e048a004c01b000e002404c828c8013006c0008fb51e0604eca58881310ce37640a285f30012016c147810501660c2482681b705da2a8409882d7055a0c8c1a94009803600042f98fb5000e3c0c09d94b1102221244078803006e080409b90b9036e02cc024807305663c8c826400780363c0c00d8fb5000252c440590b1000e0a342fd831f211e002400d8001032e25cc165820d25fa3fb2004d8a3017d001e00d8fb5000252c440890e51092203c413880b2162065c1bf849b2ee217cc9fe875f1fda001c05f90b9036e104c236975102ed001e000837f2962202c04881971272006c2e78dd903465c0484a40018036126c0008145018603f400b80070026376400480251f6a0684010834b068225a44b686092ac9002600d800101fa004c00380271f6a06b400d80fd1b6e00fc1468017059242543678008804f001c00080fd0026005c17a8021803603f4958880b101e05948588803004207b48474021803603f401f828d0b56030c03382d3065a06dc9a48fec802700040b2800109360084009802581860eca009c001018603f424d860d0042462c0038181035a005c92088132326004c7f1985b05923faa009c001007e030c07e849b0c1a00848c58007316206dc0c081ad002e0bd492088132326202c85880250dd2004c0138dd1003e07bc8464027800200840d6849b018618348c5804a804b005c7f48dad2566616c20381b921210086000860d000e03f4061849b004a06f4081823f18ce0082012c00101fa005c00382f5093618340618b3b004208fc0db92411026219c01f81d50db2090c1a9830905e258e2010c001000e49044078803005e030c0988021043e02cc02481d500e5008600080c30c1a075414a8968800f006c00080fd1e063364003801f81860b4c0d3806706360bc43068145007e143c1f383792bee091415389230ae6052c3a39351031a53bc08080fb07e9001e00d800101fa3c0c306803f1dfe030c24d8efd003e3ab40038ebf012a009402897b903263bcc0198020804b0594000402181b63c0200fc0e9000203f401f816501b60be2000c00104a20004010801f004a00a400d82f523b6203c40188132326202c6b08d65204a024420f8027063e408436c80410dbe408cb8086831b5e138400884df0c421d84063404180360bd481286d904aa0c2430381450222408c00a959d1f4500a600080250a1e009e0f7901e804b0084b208000803b126c285801c8003009414780bf00b602cc0a280011ace09e40ef8287008a3e0c5418fff04222444811400184f2006c012802105ea02fc02d80b3051e05140138029008a077c39d86ed0df21cdc6bd86a90c5a000432d86df1aed00a605f81451aae0a1c6248f7c804f009401d84db00420bd4048828f017e016c0a2862b042245ac01390c111da23dcb808815013a10441898d6f050e3e1a013c0bf028a35dc1438f88804b02fc02d80b3051e05140108cc31d9e09e40ef8287008a3a94764855b22c6084476a40218292006c05e80bf002e0af409d8145007609e40ab8105048a01040b4401f803e0af405e8145004204140e240218316052417e82bd017a005cc5f802704b1007e00d8021004a4094127801e804b126c010802504a20bd400f91db1026464c4338855034a00a4c2d90230db207bc5768255203e3ffc1848067060a06a416f91bb03ea05cc0ba827314e100a61248250804b1b7c00f82f3049e408cc2d88f7102a476c1284021803e016c17980bf00420c2c01280271ace35dc01d86cf2b21009e05f828f028a009c0fb84d91f4626aa013c04300b6046418b40258936007c01081a5036a00940fb802700361bb437b87370e7235ec3bc83ec804f02fc02d80b3049601141478145021e077c13e85311a95009600f8021034a02fc17996508043008405f81571d4900867678cc3028a62fc0828ec8803f007c76680bf00b602cc14790151abe357412f901b0042140c14381df01c63e04022855b25063ff2010cecd05ea416480a401fa02a5904766401b80421e843bb801f0606007c01087a100361c9c02f401b80c200a400f80210f425264aa38cf306fa0e4c031801b2af6009a00dc029003600843d0801f19e60e4c030949906fa018c1518281004a1504850865a80c700843d0913305fe448a030c01f00421e84391805f99e61dc2014c0250f42008400f801b08b6117c061802910e2526414080f9017100a600d80210892117c00f80af2409007e00f80a3042200a400f807f0042021c02f806108be11240f1406194e2119c22a81e280a701840318b708053017c010805308a611940c0801b0186051400f87a11b0200940ad82cf0052008c418810d04b9014e00d85390036030c0a2801f00421e846c0802503c6104c167844f1062014a031c34f16d1) (ReplayFast.packedGroup 6 0x1c01e804f009a181cb82814500ad017e56a821318b101565d682131515013e14d804c807b003c003804d0012016424d86072e0a0514000803d0fd6005c24a80410426083410a804f00aa02bc058805f010501560008213041a013c00381450936260402a80ad00bf03dc15093b280a70b74024404f8936352c0578a69069e296a00bc001000e013400480590942181c24d80168093119c027403d801e0004003804d0012016425086070936012400bc03d042608345388a11091e013c23380530696005a027c20103620c642f98dac8093001c026800900b20004303849b00be013c10a82090091017e003804d00120164303849b2e0a017c0f9804080bf02bc003804d0012016424d86072e0a05140a3805580020854106805e801f001c026800900b2003c14d849b0c0e1fa424a87ed2e0a001c0a280010082084c1068215009e02b4057805500bf286c1a78a1480ab4ecc2ca82a101ee29842de8a6a809f55ac2ce8082809b02fc0ab404180820126024834f0097279c0578b0480932b8c05789948083001c0a280010936082410282a52766019415080f714f20d3c560400f8c0e126c3f4800900020a3c02c800f092e01d4508820d007b00f41a78349163100f65e183451681003e004828f00b20004303849b2e0a001c0a2833d001e0d041a5834d1376005c5e180ab03ba084c10a829900472a4407b8a30801f126c303828f0fd2001c00781dd010e019414c98772795007644f801d21da3bf200ec8ab1006086cb0d9232801f003c303849b0fda1d0c3f49705000e051400e80e10f160ddc385825303cd007624d800f028a181cb82801d03ca04a200ec1450936181cb82833d00020804003855100120a3c02c8053001e1fb43a187e92f920074011803d0d861e7c37f8288807b0004100849b162a2f44066401d8c0e126c3f480090039003e0a2849b0c0e5c1419e8009051e01643f687e90556185c01e800f033a0afc00b801d00a500f6004828f0936181c3f682ab0c2e1d0c3f49705000e0514070878b0382076400ec28f27960164000849b057e07dc173845114e2084c25a400f8936181cb828145067a0024147805900021fb415583470156185c003820102da61dc15f8017001e014a00bc341069a2c6a007d4a503ed00263038007028a126c28783e706f20c7c2bc857300121d1c00795bb002e1fa499682e7092a248a00bc49b028a001c303850f07ce0c7c1bc857300121d1c007874300ce05c42bc9705002e0f4c08783e70c92482c28795bb00aa001a00bc14507ba248c321876d0515003e1688b6280131fac3f68ae50eae0c1424b947104b6073c9668778800f00040048007003a005c250800f00633ab401881371de607541008ad1002e1b6401e83e706f2143c18f80410c72159c0128eff00e63c042d585291b16002c00880492e7501063ff88b9100e240c00b850f063e009401fceff1e0217cc0a1403d802e1b640ea82f90dbe00f412b8625010e13645a5403d9de60df476e400f80120754000801d002e127425084a704022b44017803d28d2203c4018827043601047d78dbf026e01cc007800d009a51d464a82e3011500f60008009003a0804568802f28d2203c41380411022212400b82f50db200f412a803f00930c240534041a106349201fcd29063e42e42f98dc6807b007400b82f500121b6412a8309060a06dc0ea802f000251a4407880301e213b4250820115a2001c016803b00e6471409b85031f4a00947d9403b80021274253804f022d00b600d82f50db209540ea802f000251a4407880301e2204442488130fea219c40a880b01221274253802d0d0600541cd80e70ed21d8430e811310ea237c3fb891709be16b40a8970110ee1abc03740378ec25e2a012c3790ae6181c0a286df039d0076012801d001100ce03580bd026e09d2012c0070c0e001c0008009027a0094c50850b2c760024285800100d608cc34b850f1d5d0096303820115a204f40ea80251d5a04dc36c803305f21b7c4cd81b312c500ce1bc850f05a60c7c2b38245036e3bfc0a08d8a804b04f49208813101e219c40182f5005e086c0ea813d004a3ebc36c813706a60204039402585e257dc18486c904a900260128009017e016c059831b051e001c0a280010402181c13c8543048a0ac4068802902c200cc39b810e8067009400380bf051e09e4000820100b60c6c05980090c0e150c15880d1028a091401481611246527426c8b4c805302fc13c8543051e0b5ca4e8401031a16a41f3816a804b001c009c1450c0e09e408286ed0df6159438a4009817e016c00380010402126c3008313035e2cd404b80bf03e21804147814502c2475c08740078036051400080070012009402d80bf19d6004c013c01b19d63ad405f805b01660a3c0a2828d208a140c0ef80450195009600d80091d6a0004c5080068013006c00380010276002414694d3102243944078827101642c44099193004e009402d80bf062600a40108fc120c63e5a014c01b027605144628ff91aaa04148318fd4804b006c0138007000204ec004828d29a6203c4138803033600ec24e84a1094e00a42ad8137004a022c1a5941e8053006c146813b1f820c7c0168683072e3eea013c0070002534c407889f21da097a012c01b0276534c40788271006066c01d90830ab645ac09b9805007a))) (q (q (ReplayFast.packedGroup 6 0xbeb518ebe805700741be8018803b0094005801f0056016200cc02500163bcc00e86df003100ae76e84d9010e54b200ec01f004a002c77e850900b22acc78091732b7100660058239004a3bcc00f8059005e007c012800b1dfa142402c86d900a2218442f9183114e5acc28c84f504224d92005c6070032002c36f801f00b2009403c823301823c1436c82250c4617cc02b8c4f16823bd40e5826b09b1002e00f805900020064119801f1e0e1a0c26d801f1e0a08d400e85ab0a52002c43e4025803e000402c4019803e0164000850b04ce007c02c942f00660064012804701be09340aa802a8033007c02c82bf0c46006476f4025803e06a4012868304663c1a012c01f00b200d426d81d50db208d48768623003a08cc475800b1136218c7838ec1006e1abc973401f817a00941f38639003e0004018401f811e007c0008250805f075436c802e804b00fc17a83e70c720094018d423001100961f38639063e143c17782f305ea0ba4100806b004a046c20986d900ce08b499380312a8e3b72035d423047100fe36c806b00020f9c18f863903aa08b4017885f117222ec01f406b80021b6428783e7063e18e40ea822d005e002477f8861004a16ac2f991eb23c63bca034d0f90075000600082d880cf051410e405d828a077a00dc01b00b9019600d828c80c7006c09d4061828a043a02fc01b1dad015e0008c0080ab006c812405380363762027c01b1f15012e00d8eb48093000410b404180363f5201ec01b1fd900ee0008350806f00041ab402f80020d62016c01b1e11008e00d9006802f006c772401580364132008c01b1f2d003e00d8d7a801b00044b7400980363c0a003c01b19d5000e341929c8003006c00380030276013436c80011e0608cc175822c8003006c001813b0db2001c02681d500021274253802f05ea47340f791a11026202c40788110612464c45c8803113e439407890ed1bae374c847819b06f20c7c1828567051a06dc2f985ab0e1e053c4fb802d006e177c389851900761e0c971892d125e187446f884b05220542001c001000e013400486c9017a12840018309001a46847798233045a09c477a400d800e01340ea80030612000400486df017a1b248d0800f06a600440358235046608b48768209001a529431c889b07ce42c4ac28ec080230134780832501ae058c1f38efc801f218442f8863113a22ec00e90ed07ce0c7c7808639230a3bfa001c001000e013400486df017a003c2508011002a0c7c03580171e023bcc1188efd294a000cc5d962c802f01ac17a81ef00f601a48469077208e5dbcc7740159b5a01ac8488eff1afa0054bb7904880230004003804d00121b7c05e800f0942005c008806b0b56013405e80170a520804779809f1dfa0de41828567036e362ca52819480230754048802f28d2202c407880300e60044b804017804600bca34819b002e203c13681b710060c140f6908c802f17cc00b402380d63c0200bc2f51541003e00386070012000410a800f009a14e44db81353251003e00082150262181c003804d09361d1c007840507520eac05e81f7067d003e3a383c50792002436f8007009a000410083f3010e011c007813d00b214fc033831f2b760c1453681f8801f0024003804d010e0004104820f042a04c430380e9007a14fc2d4800f00c22f145618b070682049405582731739003e0008209041e08545778a97175a02ac092834104e62de2004c607000e013407480010936002402c800f02b21d1c3f680230692010400b83f3009208545e28061175901265198061145d0106003804d00120164011834f069a181c24d800f0e8e1fb40ac800109425c1407480490082084c106804f00962834029829280970fcc030804a809f287405789648097285c057895e808301240038159078a0134074804114920fcc0308a3680930f140008007009a03a410a820900820fcc01e80af160e0184577403d93d201844df4023800e003c0ac80010c0e008c01e82150412012a01ec001148e258c10680af1435008e303849b001e1d1c3f6800702b20004026800900b203a400b806d07e6085451c806114a1003e003804d0012016424d86072e0a05140008201001e00f402780490fd60aac03a81dd010e01941ec829930ee05b42e7805500460d0402f8057042a083c5cd915b1581015e000820100ae291c1098a1280bf162c2f3405781ee06c42338a2c804700045e18213042a008a02ac2570002127425084a701d20d341a480570426085402f805500c603dc51340558692095c000849d0942129c07483b700de0e7c02a80f7145d01be00d886b12521b4c3c3405f952a03dc51a405780362f245b68bc1076e1a9c4c18bac8093001c01e804f001e0004026800900b2128430380e90fa2015c02f806f069a0d240248bc516da01841db8bac8093001c02680e9000208540248b73144e018407f8b6680df001c074804d00be0004250806d042a01240378341179628c403080ff175d01be0748bab145a018407f8b7c8093123c024406d98b22f0c030834117b20edc5cd405f8002017c1db806300da084c5e18341173501b654883411511018e000834d06922a141098b6c80bf000402f834900aa01845e282131525015602a800080bf000402f806117b2084c54c405f80be0002030c01b03f6095c04340578936) (ReplayFast.packedGroup 4 0xe001800b06150016000804d0056000c0058007001a002407e800500460044c4f891500ca0c4c02040058056000400580070012018c022800f03364b4c4078811113e21240248131004207a4002400f80160064000801d000e002407e8063001e0bd402786eb00b9001e000827900160064000801d001a005c003804500b9003600080030016002407e801502be00bc021802500be012c0138197062606bc006402580160004017804300c60bb40188131011a0ab4012806300d200b2018c06305da002407e80312f86013a018c02b005a066c8a38048805f006400e800100160094015800901fa018c02e8089000a003c00382ad02620bb40cd803b10ca0122016d531001100560008278801300240008053005a031400a402d805600940058001005a018c01c82ed013a204c4088867109200bc02a8049007604c415682d6805f00040b2402d8006066c0c88055065a00f2015c1b7003900961848018803f000c005831a803b000c00580b280330004147400b800202fa001c05b0003000c00f805900020024119802c80070094005801f00b23bf426e86d90a12006400e86df15663c04adc80030d06149409788a9061251240179816803b006400f802500163bf428480590db2137400e802b15663c04adc80030d06149445483092892)) (q (ReplayFast.packedGroup 2 0x2004c6fb0001001e3768000800b002c00a871480030064004800100c1000e00385648003000c000816080070014000800d0006002c0038028800b001c00080130009002e30380048013002400580d0801b00240e0801c8013002c00f8001003200740028279009a0594ab5801300360ac2003c0010099) (ReplayFast.packedGroup 0 0x240038003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42258 : (runProg 6 (evenMask 217) (s42258,get4 s42258 0) p42258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h46 h52 h54 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s42258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7402,(R u1 Z3 1)⟩,⟨Z777,(R Z4899 u8 8),Z777,Z777⟩,⟨(R u91 Z1429 91),Z5734,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2469 104),(R Z6722 u70 70),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z177,Z3589,Z7703,Z177⟩,⟨Z931,Z5085,Z931,Z931⟩,⟨(R u27 Z1570 27),(R Z5955 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2673 52),Z6851,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,⟨(R u85 Z1123 85),Z5276,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6127,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2940 121),(R (R Z6999 u70 70) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z671,(R Z4768 u8 8),Z671,Z671⟩,⟨Z1251,Z5443,Z1251,Z1251⟩,⟨(R u108 Z2252 108),Z6360,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3221,Z7191,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3390,(R Z7448 u98 98),(R u65 Z21 65)⟩,⟨Z805,Z4945,Z805,Z805⟩,⟨Z1501,Z5770,Z1501,Z1501⟩,⟨(R u54 (R u52 Z2552 52) 54),Z6749,(R u54 (R u52 Z2552 52) 54),(R u54 (R u52 Z2552 52) 54)⟩⟩,⟨⟨(R Z321 u8 8),Z3637,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z973 91),Z5141,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1620,Z5994,Z1620,Z1620⟩,⟨(R u54 (R Z2778 u38 38) 54),(R Z6900 u70 70),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u91 Z546 91),Z3864,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1178 85),Z5369,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6187,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2976 121),Z7052,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4798 u8 8),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1329,Z5495,Z1329,Z1329⟩,⟨(R u108 Z2271 108),Z6489,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3264,Z7236,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7517,(R u1 Z45 1)⟩,⟨Z829,Z5011,Z829,Z829⟩,⟨Z1526,Z5796,Z1526,Z1526⟩,⟨Z2632,Z6777,Z2632,Z2632⟩⟩,⟨⟨Z387,Z3707,Z387,Z387⟩,⟨(R u52 Z1009 52),Z5174,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1646,(R Z6043 u70 70),Z1646,Z1646⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z6923 u70 70),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R Z590 u44 44),Z4513,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1203,Z5399,Z1203,Z1203⟩,⟨(R u104 Z2057 104),Z6234,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z3075 u44 44),(R Z7085 u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z732,(R Z4838 u8 8),Z732,Z732⟩,⟨(R u27 Z1377 27),Z5567,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2345 46),(R Z6536 u98 98),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3280,Z7292,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7641,(R u65 Z118 65)⟩,⟨Z906,Z5064,Z906,Z906⟩,⟨Z1542,Z5851,Z1542,Z1542⟩,⟨(R u52 Z2656 52),Z6805,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3757,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5197,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6084 u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2894,(R Z6954 u70 70),Z2894,Z2894⟩⟩,⟨⟨(R u108 Z611 108),(R Z4740 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1233,Z5415,Z1233,Z1233⟩,⟨(R u108 Z2147 108),(R Z6309 u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u54 (R u46 Z3166 46) 54),(R Z7135 u98 98),(R u54 (R u46 Z3166 46) 54),(R u54 (R u46 Z3166 46) 54)⟩⟩,⟨⟨Z758,(R Z4881 u8 8),Z758,Z758⟩,⟨(R u27 Z1395 27),Z5671,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,Z6598,Z2406,Z2406⟩,⟨Z3308,Z7342,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7423,(R u1 Z7 1)⟩,⟨Z783,(R Z4903 u8 8),Z783,Z783⟩,⟨(R Z1468 u21 21),Z5741,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u108 (R u104 Z2479 104) 108),Z6731,(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩⟩,⟨⟨Z190,Z3602,Z7732,Z190⟩,⟨Z935,Z5098,Z935,Z935⟩,⟨(R u91 Z1585 91),Z5970,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2712 37),Z6877,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z508,Z3833,Z508,Z508⟩,⟨Z1148,Z5299,Z1148,Z1148⟩,⟨(R u52 Z1828 52),(R Z6132 u98 98),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2944 121),(R Z7008 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u46 Z675 46),(R Z4778 u8 8),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5457,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2257 108),Z6449,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3239,Z7200,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7459,(R u65 Z31 65)⟩,⟨Z811,Z4955,Z811,Z811⟩,⟨Z1507,Z5774,Z1507,Z1507⟩,⟨(R u54 Z2558 54),(R Z6754 u98 98),(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z326,Z3644,Z326,Z326⟩,⟨(R u91 Z982 91),Z5146,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1626,Z6011,Z1626,Z1626⟩,⟨Z2813,(R Z6905 u70 70),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z555 91),Z3880,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1183,Z5376,Z1183,Z1183⟩,⟨(R u37 Z1972 37),(R Z6195 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2980 121),Z7063,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z700,(R Z4806 u8 8),Z700,Z700⟩,⟨Z1345,Z5500,Z1345,Z1345⟩,⟨(R u108 Z2275 108),(R Z6494 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3268,Z7243,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z88,Z3472,(R Z7526 u98 98),Z88⟩,⟨(R Z852 u21 21),Z5039,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1530,Z5812,Z1530,Z1530⟩,⟨(R Z2642 u116 116),Z6782,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u104 Z397 104),Z3719,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1026,Z5178,Z1026,Z1026⟩,⟨Z1650,(R Z6053 u70 70),Z1650,Z1650⟩,⟨Z2859,(R Z6932 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z596,Z4581,Z596,Z596⟩,⟨Z1210,Z5403,Z1210,Z1210⟩,⟨Z2086,(R Z6253 u98 98),Z2086,Z2086⟩,⟨(R Z3100 u116 116),Z7094,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z739,(R Z4855 u8 8),Z739,Z739⟩,⟨(R u91 Z1381 91),Z5571,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6552 u98 98),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3284,(R Z7297 u98 98),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3551,(R Z7650 u98 98),(R u65 Z129 65)⟩,⟨Z911,Z5069,Z911,Z911⟩,⟨Z1547,Z5857,Z1547,Z1547⟩,⟨(R u52 Z2660 52),Z6824,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨(R Z1735 u38 38),(R Z6098 u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2917 57),(R (R Z6972 u70 70) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z640,(R Z4752 u8 8),Z640,Z640⟩,⟨Z1238,Z5420,Z1238,Z1238⟩,⟨Z2188,Z6314,Z2188,Z2188⟩,⟨(R u54 (R u46 Z3175 46) 54),Z7144,(R u54 (R u46 Z3175 46) 54),(R u54 (R u46 Z3175 46) 54)⟩⟩,⟨⟨Z763,(R Z4886 u8 8),Z763,Z763⟩,⟨(R u27 Z1399 27),Z5710,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2430 u103 103) u109 109),Z6686,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3314,(R Z7357 u98 98),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,Z7432,(R u1 Z11 1)⟩,⟨Z790,Z4914,Z790,Z790⟩,⟨Z1476,Z5749,Z1476,Z1476⟩,⟨(R u57 Z2499 57),Z6736,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3614,(R Z7761 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z947 27),Z5111,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1592 91),Z5982,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u54 Z2760 54),(R Z6886 u70 70),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z512,Z3840,Z512,Z512⟩,⟨Z1157,Z5321,Z1157,Z1157⟩,⟨(R u104 Z1851 104),Z6151,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2951 57),Z7037,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z680 46),(R Z4788 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5467,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2263 108),(R Z6453 u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3247,Z7206,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,Z7501,(R u1 Z37 1)⟩,⟨Z817,Z4975,Z817,Z817⟩,⟨Z1513,Z5779,Z1513,Z1513⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),Z6763,(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z343,Z3656,Z343,Z343⟩,⟨(R u52 Z999 52),Z5154,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1635,Z6024,Z1635,Z1635⟩,⟨Z2827,(R Z6912 u70 70),Z2827,Z2827⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u85 Z1188 85),Z5380,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R u102 Z2049 102) 104),Z6214,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7070,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4811 u8 8),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1352,Z5532,Z1352,Z1352⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6525,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3272,(R Z7252 u98 98),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z7537,(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5051,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1534,Z5841,Z1534,Z1534⟩,⟨(R u52 Z2648 52),Z6791,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z406,Z3745,Z406,Z406⟩,⟨Z1036,Z5184,Z1036,Z1036⟩,⟨Z1654,(R Z6057 u70 70),Z1654,Z1654⟩,⟨(R u52 Z2864 52),(R Z6937 u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z603,Z4659,Z603,Z603⟩,⟨(R Z1222 u8 8),Z5407,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6286,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z3116 57),Z7113,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z749,(R Z4861 u8 8),Z749,Z749⟩,⟨(R u91 Z1385 91),Z5602,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R Z6564 u98 98),Z2388,Z2388⟩,⟨Z3291,Z7308,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z161,Z3569,Z7659,Z161⟩,⟨Z920,Z5074,Z920,Z920⟩,⟨Z1551,Z5869,Z1551,Z1551⟩,⟨(R u52 Z2664 52),Z6830,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z481,Z3813,Z481,Z481⟩,⟨Z1109,Z5258,Z1109,Z1109⟩,⟨Z1786,Z6111,Z1786,Z1786⟩,⟨(R u121 Z2932 121),(R Z6981 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z645,(R Z4758 u8 8),Z645,Z645⟩,⟨Z1242,Z5427,Z1242,Z1242⟩,⟨(R u108 Z2197 108),Z6341,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7173,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z768,(R Z4890 u8 8),Z768,Z768⟩,⟨(R u91 Z1421 91),Z5714,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2438 46),(R Z6713 u70 70),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3321,Z7368,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z7439,(R u1 Z16 1)⟩,⟨(R Z799 u8 8),Z4930,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1487 85),Z5755,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6743,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3620,Z7790,(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z964 91),Z5123,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1603,(R Z5989 u98 98),Z1603,Z1603⟩,⟨(R u54 Z2771 54),(R (R Z6891 u70 70) u98 98),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u27 Z528 27),Z3859,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1174 u21 21),Z5333,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1880 37),Z6173,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2956 57),(R Z7043 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z685,(R Z4794 u8 8),Z685,Z685⟩,⟨Z1307,Z5489,Z1307,Z1307⟩,⟨(R u108 Z2267 108),Z6458,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3259,Z7227,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,Z7510,(R u1 Z41 1)⟩,⟨Z825,Z4987,Z825,Z825⟩,⟨Z1519,Z5784,Z1519,Z1519⟩,⟨Z2594,Z6768,Z2594,Z2594⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3666,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u52 Z1005 52),Z5163,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1642,(R Z6034 u70 70),Z1642,Z1642⟩,⟨Z2837,(R Z6918 u70 70),Z2837,Z2837⟩⟩,⟨⟨Z579,(R Z3979 u8 8),Z579,Z579⟩,⟨Z1194,Z5388,Z1194,Z1194⟩,⟨(R u104 (R u102 Z2053 102) 104),Z6228,(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7080,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z726,(R Z4820 u8 8),Z726,Z726⟩,⟨Z1356,Z5546,Z1356,Z1356⟩,⟨(R u46 Z2335 46),Z6532,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3276,Z7263,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,Z7566,(R u1 Z104 1)⟩,⟨Z894,Z5056,Z894,Z894⟩,⟨Z1538,Z5847,Z1538,Z1538⟩,⟨(R u52 Z2652 52),(R Z6796 u98 98),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3750,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1040 u116 116),Z5190,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1658,(R (R Z6064 u70 70) u98 98),Z1658,Z1658⟩,⟨(R u54 (R u52 Z2872 52) 54),(R Z6947 u70 70),(R u54 (R u52 Z2872 52) 54),(R u54 (R u52 Z2872 52) 54)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4733 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1227 u8 8),Z5411,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 Z2134 46),Z6302,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3138 121),Z7126,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z753,(R Z4866 u8 8),Z753,Z753⟩,⟨(R u91 Z1390 91),Z5634,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z6568 u98 98),Z2401,Z2401⟩,⟨Z3301,(R Z7333 u98 98),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z165,Z3575,(R Z7692 u98 98),Z165⟩,⟨Z927,Z5081,Z927,Z927⟩,⟨(R u27 Z1559 27),(R Z5915 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2668 52),(R Z6839 u98 98),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z491,Z3818,Z491,Z491⟩,⟨(R u54 Z1113 54),Z5270,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1799,Z6122,Z1799,Z1799⟩,⟨(R u121 Z2936 121),(R Z6990 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4764 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1246,Z5436,Z1246,Z1246⟩,⟨(R u108 Z2205 108),Z6346,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3209 u110 110) u118 118),Z7183,(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z773,(R Z4894 u8 8),Z773,Z773⟩,⟨(R u91 Z1425 91),Z5723,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2460 u40 40) u44 44),(R Z6717 u70 70),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3337,Z7397,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7406,(R u1 Z4 1)⟩,⟨Z778,(R Z4900 u8 8),Z778,Z778⟩,⟨(R u91 Z1430 91),Z5735,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u104 Z2470 104),(R Z6726 u70 70),(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨Z184,Z3591,Z7704,Z184⟩,⟨Z932,Z5086,Z932,Z932⟩,⟨(R u27 Z1571 27),(R Z5956 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u54 (R u37 Z2703 37) 54),Z6854,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,⟨(R u85 Z1126 85),Z5292,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1818,(R Z6129 u98 98),Z1818,Z1818⟩,⟨(R u121 Z2941 121),(R (R Z7000 u70 70) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z672,(R Z4773 u8 8),Z672,Z672⟩,⟨Z1252,Z5448,Z1252,Z1252⟩,⟨(R u108 Z2253 108),(R Z6362 u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3233,(R Z7192 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3408,(R Z7451 u98 98),(R u65 Z22 65)⟩,⟨Z806,Z4946,Z806,Z806⟩,⟨Z1502,Z5771,Z1502,Z1502⟩,⟨(R u54 (R u52 Z2553 52) 54),Z6750,(R u54 (R u52 Z2553 52) 54),(R u54 (R u52 Z2553 52) 54)⟩⟩,⟨⟨(R Z322 u8 8),Z3639,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z977 91),Z5142,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1621,Z5996,Z1621,Z1621⟩,⟨(R u54 (R Z2779 u38 38) 54),(R Z6901 u70 70),(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u91 Z548 91),Z3866,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1180,Z5371,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z6188,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2977 121),Z7053,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4801 u8 8),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1330,Z5496,Z1330,Z1330⟩,⟨(R u108 Z2272 108),Z6490,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3265,Z7237,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7520,(R u65 Z63 65)⟩,⟨Z830,Z5017,Z830,Z830⟩,⟨Z1527,Z5798,Z1527,Z1527⟩,⟨Z2636,Z6778,Z2636,Z2636⟩⟩,⟨⟨(R u104 Z388 104),Z3708,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1016,Z5175,Z1016,Z1016⟩,⟨Z1647,(R Z6044 u70 70),Z1647,Z1647⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z6927 u70 70),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z592,Z4561,Z592,Z592⟩,⟨Z1205,Z5400,Z1205,Z1205⟩,⟨(R u104 (R Z2062 u103 103) 104),Z6236,(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,⟨(R u108 Z3090 108),Z7086,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z733,(R Z4849 u8 8),Z733,Z733⟩,⟨(R u91 Z1378 91),Z5568,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2348 46),(R Z6549 u98 98),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3281,Z7293,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7642,(R u65 Z125 65)⟩,⟨Z908,Z5065,Z908,Z908⟩,⟨Z1543,Z5852,Z1543,Z1543⟩,⟨(R u52 Z2657 52),Z6818,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3758,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5201,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1726,(R Z6093 u70 70),Z1726,Z1726⟩,⟨(R u104 Z2895 104),(R Z6957 u70 70),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z612,(R Z4747 u8 8),Z612,Z612⟩,⟨Z1234,Z5416,Z1234,Z1234⟩,⟨(R u108 Z2159 108),(R Z6310 u98 98),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u54 (R u46 Z3172 46) 54),(R Z7136 u98 98),(R u54 (R u46 Z3172 46) 54),(R u54 (R u46 Z3172 46) 54)⟩⟩,⟨⟨Z759,(R Z4883 u8 8),Z759,Z759⟩,⟨(R u27 Z1396 27),Z5687,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,Z6599,Z2415,Z2415⟩,⟨Z3309,(R Z7343 u98 98),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R Z7424 u98 98),(R u1 Z8 1)⟩,⟨Z784,Z4904,Z784,Z784⟩,⟨(R Z1469 u21 21),Z5743,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2480 108),Z6732,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z191,Z3603,(R Z7736 u98 98),Z191⟩,⟨Z936,Z5102,Z936,Z936⟩,⟨(R u91 Z1586 91),Z5972,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u54 Z2755 54),Z6883,(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨Z509,Z3835,Z509,Z509⟩,⟨Z1154,Z5313,Z1154,Z1154⟩,⟨(R u52 Z1834 52),Z6134,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2945 121),(R Z7029 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z676,(R Z4780 u8 8),Z676,Z676⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5458,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2259 108),Z6450,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3240,Z7201,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3432,Z7460,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z813,Z4960,Z813,Z813⟩,⟨Z1508,Z5775,Z1508,Z1508⟩,⟨(R u54 Z2560 54),Z6755,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z331,Z3645,Z331,Z331⟩,⟨Z985,Z5147,Z985,Z985⟩,⟨Z1627,Z6012,Z1627,Z1627⟩,⟨Z2821,(R Z6906 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z557 91),Z3881,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1184,Z5377,Z1184,Z1184⟩,⟨(R u37 Z1973 37),(R Z6196 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2981 121),Z7066,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z703,(R Z4807 u8 8),Z703,Z703⟩,⟨Z1347,Z5503,Z1347,Z1347⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6498,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3269,Z7246,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3479,(R Z7529 u98 98),(R u1 Z89 1)⟩,⟨(R u65 Z859 65),Z5040,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1531,Z5813,Z1531,Z1531⟩,⟨(R Z2644 u116 116),(R Z6783 u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u104 Z398 104),Z3722,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1027,Z5179,Z1027,Z1027⟩,⟨Z1651,(R Z6054 u70 70),Z1651,Z1651⟩,⟨(R u54 (R u52 Z2860 52) 54),(R Z6934 u70 70),(R u54 (R u52 Z2860 52) 54),(R u54 (R u52 Z2860 52) 54)⟩⟩,⟨⟨(R u108 Z598 108),Z4585,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1212,Z5404,Z1212,Z1212⟩,⟨(R u121 Z2093 121),(R Z6254 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3106 57),Z7107,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z742,(R Z4856 u8 8),Z742,Z742⟩,⟨(R u91 Z1382 91),Z5581,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6561 u98 98),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3285,Z7298,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R Z7651 u98 98),(R u65 Z130 65)⟩,⟨Z913,Z5071,Z913,Z913⟩,⟨Z1548,Z5858,Z1548,Z1548⟩,⟨(R u52 Z2661 52),Z6827,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z471,Z3799,Z471,Z471⟩,⟨Z1106,Z5224,Z1106,Z1106⟩,⟨(R Z1737 u38 38),(R Z6100 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2929 57),(R Z6973 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z642,(R Z4753 u8 8),Z642,Z642⟩,⟨Z1239,Z5421,Z1239,Z1239⟩,⟨(R Z2193 u44 44),Z6316,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u54 (R u46 Z3178 46) 54),Z7165,(R u54 (R u46 Z3178 46) 54),(R u54 (R u46 Z3178 46) 54)⟩⟩,⟨⟨Z764,(R Z4887 u8 8),Z764,Z764⟩,⟨(R u27 Z1400 27),Z5711,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2432 u103 103) u109 109),Z6688,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3315,(R Z7360 u98 98),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z7433,(R u1 Z12 1)⟩,⟨Z793,Z4917,Z793,Z793⟩,⟨(R u85 Z1481 85),Z5750,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2503 57),Z6737,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,(R Z7762 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z951 27),Z5112,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1596 91),Z5984,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u54 Z2762 54),(R Z6887 u70 70),(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨(R u27 Z518 27),Z3841,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1158,Z5323,Z1158,Z1158⟩,⟨(R u108 Z1853 108),Z6162,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2952 57),Z7038,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z681 46),(R Z4789 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5469,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2264 108),(R Z6454 u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3251,Z7210,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3441,(R Z7502 u98 98),(R u1 Z38 1)⟩,⟨Z819,Z4976,Z819,Z819⟩,⟨Z1515,Z5780,Z1515,Z1515⟩,⟨(R (R Z2591 u98 98) u116 116),Z6764,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3661,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1001,Z5156,Z1001,Z1001⟩,⟨Z1636,Z6026,Z1636,Z1636⟩,⟨Z2828,(R Z6915 u70 70),Z2828,Z2828⟩⟩,⟨⟨Z567,Z3887,Z567,Z567⟩,⟨(R u85 Z1189 85),Z5381,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 (R u102 Z2050 102) 104),Z6225,(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7071,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4812 u8 8),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1353,Z5535,Z1353,Z1353⟩,⟨(R u37 Z2291 37),Z6526,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3273,(R Z7255 u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,Z7538,(R u1 Z99 1)⟩,⟨(R u65 Z872 65),Z5052,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1535,Z5842,Z1535,Z1535⟩,⟨(R u52 Z2649 52),Z6792,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3746,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1037 u116 116),Z5185,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1655,(R Z6058 u70 70),Z1655,Z1655⟩,⟨(R u52 Z2866 52),(R Z6941 u70 70),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u108 Z604 108),Z4667,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1224 u8 8),Z5408,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2117,Z6288,Z2117,Z2117⟩,⟨(R u57 Z3118 57),Z7116,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z750,(R Z4862 u8 8),Z750,Z750⟩,⟨(R u91 Z1387 91),Z5606,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R Z6565 u98 98),Z2389,Z2389⟩,⟨Z3294,(R Z7310 u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3570,Z7680,(R Z162 u8 8)⟩,⟨Z921,Z5077,Z921,Z921⟩,⟨Z1552,Z5870,Z1552,Z1552⟩,⟨(R u52 Z2665 52),Z6834,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z484,Z3814,Z484,Z484⟩,⟨(R u54 Z1110 54),Z5261,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1787,Z6112,Z1787,Z1787⟩,⟨(R u121 Z2933 121),(R (R Z6982 u70 70) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,(R Z4761 u8 8),Z647,Z647⟩,⟨Z1243,Z5428,Z1243,Z1243⟩,⟨(R u108 Z2198 108),Z6342,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3206 u118 118),Z7176,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z770,(R Z4891 u8 8),Z770,Z770⟩,⟨(R u91 Z1422 91),Z5715,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2439 46),(R Z6714 u70 70),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3322,Z7369,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,Z7442,(R u1 Z17 1)⟩,⟨(R Z801 u8 8),Z4933,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1493 85),Z5760,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2541,Z6746,Z2541,Z2541⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3632,Z7796,(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z5129,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,(R Z5990 u98 98),Z1606,Z1606⟩,⟨(R u54 (R Z2774 u38 38) 54),(R Z6892 u70 70),(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R u27 Z531 27),Z3860,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1175 85),Z5336,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1882 37),Z6175,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2973 121),Z7044,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u46 Z686 46),(R Z4795 u8 8),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1318,Z5490,Z1318,Z1318⟩,⟨(R u108 Z2268 108),Z6476,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3260,(R Z7228 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3449,Z7511,(R u1 Z42 1)⟩,⟨Z826,Z5005,Z826,Z826⟩,⟨Z1520,Z5785,Z1520,Z1520⟩,⟨(R u52 Z2597 52),(R Z6769 u98 98),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z384,Z3668,Z384,Z384⟩,⟨Z1006,Z5165,Z1006,Z1006⟩,⟨Z1643,(R Z6038 u70 70),Z1643,Z1643⟩,⟨Z2839,(R Z6920 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z582,(R Z4023 u8 8),Z582,Z582⟩,⟨Z1199,Z5393,Z1199,Z1199⟩,⟨(R u104 Z2054 104),Z6229,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7081,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,(R Z4822 u8 8),Z728,Z728⟩,⟨Z1357,Z5547,Z1357,Z1357⟩,⟨(R u46 Z2339 46),(R Z6533 u98 98),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3277,Z7264,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,(R Z7633 u98 98),(R u65 Z115 65)⟩,⟨Z896,Z5057,Z896,Z896⟩,⟨Z1539,Z5848,Z1539,Z1539⟩,⟨(R u52 Z2653 52),Z6797,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z429,Z3752,Z429,Z429⟩,⟨(R Z1041 u116 116),Z5191,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6066 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u54 Z2874 54),(R Z6948 u70 70),(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨Z608,(R Z4735 u8 8),Z608,Z608⟩,⟨Z1230,Z5412,Z1230,Z1230⟩,⟨(R u46 Z2135 46),Z6304,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z3144 121),Z7127,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z754,(R Z4867 u8 8),Z754,Z754⟩,⟨(R u91 Z1391 91),Z5641,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2403,Z6582,Z2403,Z2403⟩,⟨Z3303,Z7334,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3577,(R Z7695 u98 98),(R Z166 u8 8)⟩,⟨Z928,Z5082,Z928,Z928⟩,⟨(R u27 Z1560 27),Z5946,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2669 52),(R Z6843 u98 98),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z492,Z3820,Z492,Z492⟩,⟨(R u54 Z1114 54),Z5271,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6124,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2937 121),(R Z6991 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4765 u8 8),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1248,Z5437,Z1248,Z1248⟩,⟨Z2222,Z6348,Z2222,Z2222⟩,⟨(R (R Z3210 u110 110) u118 118),Z7186,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z774,(R Z4895 u8 8),Z774,Z774⟩,⟨(R u91 Z1426 91),Z5724,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z6719 u70 70),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3339,Z7399,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z7409,(R u1 Z5 1)⟩,⟨Z780,(R Z4901 u8 8),Z780,Z780⟩,⟨Z1446,Z5736,Z1446,Z1446⟩,⟨Z2471,(R Z6729 u70 70),Z2471,Z2471⟩⟩,⟨⟨Z188,Z3593,Z7725,Z188⟩,⟨Z933,Z5088,Z933,Z933⟩,⟨(R u91 Z1580 91),Z5958,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u54 (R u37 Z2706 37) 54),Z6855,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z506,Z3825,Z506,Z506⟩,⟨Z1132,Z5294,Z1132,Z1132⟩,⟨(R u52 Z1821 52),(R Z6130 u98 98),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2942 121),(R Z7004 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z673,(R Z4774 u8 8),Z673,Z673⟩,⟨Z1253,Z5452,Z1253,Z1253⟩,⟨(R u108 Z2255 108),(R Z6364 u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3234,Z7193,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7452 u98 98),(R u65 Z25 65)⟩,⟨Z808,Z4949,Z808,Z808⟩,⟨Z1504,Z5772,Z1504,Z1504⟩,⟨(R u54 (R u52 Z2554 52) 54),Z6752,(R u54 (R u52 Z2554 52) 54),(R u54 (R u52 Z2554 52) 54)⟩⟩,⟨⟨(R Z323 u8 8),Z3641,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z979 91),Z5144,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1622,Z6009,Z1622,Z1622⟩,⟨Z2806,(R Z6902 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z550 91),Z3868,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1181,Z5372,Z1181,Z1181⟩,⟨(R u37 Z1970 37),(R Z6193 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2978 121),Z7056,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u46 Z691 46),(R Z4802 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1331,Z5497,Z1331,Z1331⟩,⟨(R u108 Z2273 108),Z6491,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3266,(R Z7238 u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,Z7521,(R u65 Z64 65)⟩,⟨(R u1 Z833 1),Z5020,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1528,Z5800,Z1528,Z1528⟩,⟨Z2639,Z6779,Z2639,Z2639⟩⟩,⟨⟨(R u104 Z389 104),Z3716,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1018,Z5176,Z1018,Z1018⟩,⟨Z1648,(R Z6046 u70 70),Z1648,Z1648⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z6930 u70 70),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨Z593,Z4563,Z593,Z593⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨(R u57 Z2067 57),Z6246,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u108 Z3094 108),Z7090,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z734,(R Z4852 u8 8),Z734,Z734⟩,⟨(R u91 Z1379 91),Z5569,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6550 u98 98),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3282,Z7295,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3548,(R Z7643 u98 98),(R u65 Z126 65)⟩,⟨Z909,Z5066,Z909,Z909⟩,⟨Z1544,Z5853,Z1544,Z1544⟩,⟨(R u52 Z2658 52),(R Z6819 u98 98),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3760,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5204,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z1733 u38 38),(R Z6094 u70 70),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u104 Z2905 104),(R Z6958 u70 70),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z618,(R Z4748 u8 8),Z618,Z618⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z6311 u98 98),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u54 Z3173 54),Z7140,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z760,(R Z4884 u8 8),Z760,Z760⟩,⟨(R u27 Z1397 27),Z5689,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,Z6681,Z2427,Z2427⟩,⟨Z3311,Z7352,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7425,(R u1 Z9 1)⟩,⟨Z787,Z4905,Z787,Z787⟩,⟨(R Z1472 u21 21),Z5747,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u104 Z2481 104),Z6733,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨Z192,Z3604,(R Z7739 u98 98),Z192⟩,⟨(R u27 Z941 27),Z5104,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),Z5974,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 Z2757 54),(R Z6884 u70 70),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨Z510,Z3837,Z510,Z510⟩,⟨Z1155,Z5316,Z1155,Z1155⟩,⟨(R (R Z1840 u40 40) u44 44),Z6149,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u57 Z2947 57),(R Z7030 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u46 Z678 46),(R Z4784 u8 8),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5460,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2260 108),Z6451,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3245,Z7203,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7481,Z35⟩,⟨Z814,Z4962,Z814,Z814⟩,⟨Z1509,Z5776,Z1509,Z1509⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),Z6759,(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z332,Z3649,Z332,Z332⟩,⟨Z989,Z5151,Z989,Z989⟩,⟨Z1629,Z6021,Z1629,Z1629⟩,⟨Z2824,(R (R Z6907 u70 70) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z558 91),Z3882,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1186 85),Z5378,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1974 37),Z6198,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2982 121),Z7067,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z709,(R Z4809 u8 8),Z709,Z709⟩,⟨Z1350,Z5514,Z1350,Z1350⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6514,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3270,Z7247,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3483,(R Z7530 u98 98),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5041,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1532,Z5816,Z1532,Z1532⟩,⟨(R Z2645 u116 116),Z6784,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u104 Z399 104),Z3742,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1029,Z5180,Z1029,Z1029⟩,⟨Z1652,(R Z6055 u70 70),Z1652,Z1652⟩,⟨(R u54 Z2861 54),(R Z6935 u70 70),(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨(R u108 Z600 108),Z4587,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1216,Z5405,Z1216,Z1216⟩,⟨(R u121 Z2100 121),(R Z6255 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z3110 57),(R Z7108 u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z744,(R Z4857 u8 8),Z744,Z744⟩,⟨(R u91 Z1383 91),Z5587,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6562 u98 98),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3288,Z7305,Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z7655,Z141⟩,⟨Z916,Z5072,Z916,Z916⟩,⟨Z1549,Z5860,Z1549,Z1549⟩,⟨(R u52 Z2662 52),Z6828,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z475,Z3810,Z475,Z475⟩,⟨Z1107,Z5231,Z1107,Z1107⟩,⟨Z1765,Z6105,Z1765,Z1765⟩,⟨(R u121 Z2930 121),(R Z6977 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z643,(R Z4754 u8 8),Z643,Z643⟩,⟨Z1240,Z5424,Z1240,Z1240⟩,⟨(R Z2194 u44 44),Z6330,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3188,Z7166,Z3188,Z3188⟩⟩,⟨⟨Z765,(R Z4888 u8 8),Z765,Z765⟩,⟨(R u27 Z1401 27),Z5712,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2433 u103 103),Z6710,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3316,(R Z7361 u98 98),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3380,(R Z7434 u98 98),(R u1 Z13 1)⟩,⟨Z796,Z4921,Z796,Z796⟩,⟨(R u85 Z1482 85),Z5751,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2516 121),(R Z6738 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,(R Z7768 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z953 27),Z5114,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u91 Z1597 91),Z5986,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u54 Z2764 54),(R Z6889 u70 70),(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u27 Z520 27),Z3854,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1169 u21 21),Z5324,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6164,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2953 57),Z7041,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z682,(R Z4792 u8 8),Z682,Z682⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5472,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2265 108),(R Z6455 u98 98),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3257,Z7213,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3443,Z7503,(R u1 Z39 1)⟩,⟨Z820,Z4978,Z820,Z820⟩,⟨Z1516,Z5782,Z1516,Z1516⟩,⟨(R (R Z2592 u98 98) u118 118),Z6765,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3663,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u52 Z1002 52),Z5159,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1640,(R Z6030 u70 70),Z1640,Z1640⟩,⟨Z2829,(R Z6916 u70 70),Z2829,Z2829⟩⟩,⟨⟨Z570,Z3890,Z570,Z570⟩,⟨(R u85 Z1190 85),Z5383,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R u102 Z2051 102) 104),Z6226,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7072 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4815 u8 8),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1354,Z5544,Z1354,Z1354⟩,⟨(R u46 Z2332 46),Z6528,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3274,(R Z7256 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,Z7559,(R u1 Z101 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5053,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1536,Z5843,Z1536,Z1536⟩,⟨(R u52 Z2650 52),Z6794,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3747,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1038 u116 116),Z5187,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1656,(R Z6059 u70 70),Z1656,Z1656⟩,⟨Z2868,(R Z6944 u70 70),Z2868,Z2868⟩⟩,⟨⟨Z605,Z4669,Z605,Z605⟩,⟨(R Z1225 u8 8),Z5409,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 Z2122 46),Z6292,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z3123 57),Z7117,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z751,(R Z4863 u8 8),Z751,Z751⟩,⟨(R u91 Z1388 91),Z5613,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R Z6566 u98 98),Z2392,Z2392⟩,⟨Z3295,Z7319,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3572,Z7681,(R Z163 u8 8)⟩,⟨Z922,Z5078,Z922,Z922⟩,⟨(R u27 Z1554 27),Z5871,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2666 52),Z6837,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z485,Z3816,Z485,Z485⟩,⟨(R u54 Z1111 54),Z5264,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1788,Z6113,Z1788,Z1788⟩,⟨(R u121 Z2934 121),(R Z6983 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z656,(R Z4762 u8 8),Z656,Z656⟩,⟨Z1244,Z5431,Z1244,Z1244⟩,⟨(R u108 Z2201 108),Z6343,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3207 u110 110),(R Z7178 u98 98),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z771,(R Z4892 u8 8),Z771,Z771⟩,⟨(R u91 Z1423 91),Z5716,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2445,(R Z6715 u70 70),Z2445,Z2445⟩,⟨Z3326,Z7390,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,Z7443,(R u1 Z18 1)⟩,⟨(R Z803 u8 8),Z4934,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1496,Z5767,Z1496,Z1496⟩,⟨(R u54 (R u52 Z2542 52) 54),Z6747,(R u54 (R u52 Z2542 52) 54),(R u54 (R u52 Z2542 52) 54)⟩⟩,⟨⟨(R Z272 u38 38),Z3633,Z7848,(R Z272 u38 38)⟩,⟨(R u91 Z970 91),Z5138,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1614,(R Z5991 u98 98),Z1614,Z1614⟩,⟨(R u54 (R Z2776 u38 38) 54),(R Z6896 u70 70),(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3861,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1176 85),Z5366,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1883 37),Z6185,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2974 121),Z7048,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u46 Z687 46),(R Z4796 u8 8),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1324,Z5491,Z1324,Z1324⟩,⟨(R u108 Z2269 108),Z6486,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3262,Z7229,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z7512 u98 98),(R u1 Z43 1)⟩,⟨Z827,Z5008,Z827,Z827⟩,⟨Z1524,Z5786,Z1524,Z1524⟩,⟨(R u52 Z2600 52),Z6770,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z385,Z3670,Z385,Z385⟩,⟨(R u52 Z1007 52),Z5171,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1644,(R Z6040 u70 70),Z1644,Z1644⟩,⟨Z2841,(R Z6921 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z588 u44 44),Z4149,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1201,Z5397,Z1201,Z1201⟩,⟨(R u104 Z2055 104),Z6231,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7083,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z729,(R Z4827 u8 8),Z729,Z729⟩,⟨(R u27 Z1365 27),Z5548,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2341 46),(R Z6534 u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3278,Z7285,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7634,(R u65 Z116 65)⟩,⟨Z898,Z5062,Z898,Z898⟩,⟨Z1540,Z5849,Z1540,Z1540⟩,⟨(R u52 Z2654 52),Z6801,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3754,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1070 85),Z5192,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6068 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2877 52),(R (R Z6949 u70 70) u98 98),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4736 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1231,Z5413,Z1231,Z1231⟩,⟨(R u46 Z2136 46),Z6306,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z7128 u98 98),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z755,(R Z4869 u8 8),Z755,Z755⟩,⟨(R u91 Z1393 91),Z5661,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2404,Z6593,Z2404,Z2404⟩,⟨Z3304,Z7338,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3578,(R Z7696 u98 98),(R Z167 u8 8)⟩,⟨Z929,Z5083,Z929,Z929⟩,⟨(R u27 Z1565 27),(R Z5953 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2670 52),(R Z6846 u98 98),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z496,Z3821,Z496,Z496⟩,⟨(R u54 Z1115 54),Z5273,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6125,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2938 121),(R (R Z6992 u70 70) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4766 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1249,Z5439,Z1249,Z1249⟩,⟨(R u108 Z2250 108),Z6354,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3211,Z7188,Z3211,Z3211⟩⟩,⟨⟨Z775,(R Z4896 u8 8),Z775,Z775⟩,⟨(R u91 Z1427 91),Z5728,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2467 108),(R Z6720 u70 70),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3341,Z7400,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7410,(R u1 Z6 1)⟩,⟨Z781,(R Z4902 u8 8),Z781,Z781⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z6730 u70 70),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨Z189,Z3596,Z7726,Z189⟩,⟨Z934,Z5096,Z934,Z934⟩,⟨(R u91 Z1584 91),Z5966,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u54 (R u37 Z2708 37) 54),Z6876,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,⟨(R (R Z1147 u70 70) u118 118),Z5295,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1822,(R Z6131 u98 98),Z1822,Z1822⟩,⟨(R u121 Z2943 121),(R Z7007 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z674,(R Z4777 u8 8),Z674,Z674⟩,⟨Z1254,Z5454,Z1254,Z1254⟩,⟨(R u108 Z2256 108),Z6398,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3236,Z7197,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,Z7456,(R u65 Z26 65)⟩,⟨Z809,Z4952,Z809,Z809⟩,⟨Z1505,Z5773,Z1505,Z1505⟩,⟨(R u52 Z2557 52),Z6753,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3642,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z980 91),Z5145,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1623,Z6010,Z1623,Z1623⟩,⟨Z2811,(R Z6903 u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z554 91),Z3875,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1182,Z5375,Z1182,Z1182⟩,⟨(R u37 Z1971 37),(R Z6194 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2979 121),(R Z7058 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z698,(R Z4803 u8 8),Z698,Z698⟩,⟨Z1344,Z5498,Z1344,Z1344⟩,⟨(R u108 Z2274 108),Z6492,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3267,Z7239,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3470,(R Z7522 u98 98),(R u65 Z69 65)⟩,⟨(R u1 Z840 1),Z5038,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1529,Z5805,Z1529,Z1529⟩,⟨(R Z2641 u116 116),Z6781,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z396,Z3718,Z396,Z396⟩,⟨Z1021,Z5177,Z1021,Z1021⟩,⟨Z1649,(R Z6048 u70 70),Z1649,Z1649⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z6931 u70 70),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u108 Z595 108),Z4573,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1208,Z5402,Z1208,Z1208⟩,⟨(R u57 Z2074 57),Z6248,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u108 Z3097 108),Z7093,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z735,(R Z4853 u8 8),Z735,Z735⟩,⟨(R u91 Z1380 91),Z5570,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6551 u98 98),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3283,Z7296,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R Z7647 u98 98),(R u65 Z127 65)⟩,⟨Z910,Z5067,Z910,Z910⟩,⟨Z1546,Z5854,Z1546,Z1546⟩,⟨(R u52 Z2659 52),Z6820,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z455,Z3762,Z455,Z455⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5216,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R Z1734 u38 38),(R Z6096 u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2907 u116 116) u118 118),(R Z6971 u70 70),(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨Z639,(R Z4749 u8 8),Z639,Z639⟩,⟨Z1236,Z5418,Z1236,Z1236⟩,⟨Z2170,(R Z6312 u98 98),Z2170,Z2170⟩,⟨(R u46 Z3174 46),Z7143,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z761,(R Z4885 u8 8),Z761,Z761⟩,⟨(R u27 Z1398 27),Z5696,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6682,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3313,(R Z7353 u98 98),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,Z7429,(R u1 Z10 1)⟩,⟨Z789,Z4910,Z789,Z789⟩,⟨(R u85 Z1475 85),Z5748,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2493 57),Z6734,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z193,Z3613,(R Z7740 u98 98),Z193⟩,⟨(R u27 Z945 27),Z5108,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),Z5976,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u54 Z2758 54),(R Z6885 u70 70),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z511,Z3839,Z511,Z511⟩,⟨Z1156,Z5320,Z1156,Z1156⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6150,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u57 Z2950 57),(R Z7036 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z679,(R Z4785 u8 8),Z679,Z679⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5462,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2261 108),Z6452,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3246,(R Z7205 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z7482,(R u1 Z36 1)⟩,⟨Z815,Z4966,Z815,Z815⟩,⟨Z1511,Z5778,Z1511,Z1511⟩,⟨(R (R Z2589 u116 116) u118 118),Z6762,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨Z334,Z3652,Z334,Z334⟩,⟨Z995,Z5153,Z995,Z995⟩,⟨Z1634,Z6022,Z1634,Z1634⟩,⟨Z2825,(R Z6908 u70 70),Z2825,Z2825⟩⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,⟨(R u85 Z1187 85),Z5379,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u102 Z2048 102) 104),Z6200,(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7068,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4810 u8 8),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1351,Z5517,Z1351,Z1351⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6516,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3271,(R Z7248 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z7534,(R u1 Z91 1)⟩,⟨(R u65 Z866 65),Z5044,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5839,Z1533,Z1533⟩,⟨Z2646,Z6788,Z2646,Z2646⟩⟩,⟨⟨(R Z400 u70 70),Z3743,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1032,Z5181,Z1032,Z1032⟩,⟨Z1653,(R Z6056 u70 70),Z1653,Z1653⟩,⟨(R u54 Z2863 54),(R (R Z6936 u70 70) u98 98),(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z602,Z4651,Z602,Z602⟩,⟨Z1219,Z5406,Z1219,Z1219⟩,⟨(R u121 Z2106 121),Z6285,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3112 57),Z7109,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z747,(R Z4858 u8 8),Z747,Z747⟩,⟨(R u91 Z1384 91),Z5596,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R Z6563 u98 98),Z2382,Z2382⟩,⟨Z3290,Z7306,Z3290,Z3290⟩⟩⟩,⟨⟨⟨Z150,Z3566,Z7658,Z150⟩,⟨Z918,Z5073,Z918,Z918⟩,⟨Z1550,Z5863,Z1550,Z1550⟩,⟨(R u52 Z2663 52),(R Z6829 u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z480,Z3811,Z480,Z480⟩,⟨(R u54 Z1108 54),Z5240,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1773,Z6110,Z1773,Z1773⟩,⟨(R u121 Z2931 121),(R Z6980 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z644,(R Z4757 u8 8),Z644,Z644⟩,⟨Z1241,Z5425,Z1241,Z1241⟩,⟨(R Z2195 u44 44),Z6332,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3197,Z7172,Z3197,Z3197⟩⟩,⟨⟨Z766,(R Z4889 u8 8),Z766,Z766⟩,⟨(R u27 Z1402 27),Z5713,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,Z6712,Z2435,Z2435⟩,⟨Z3317,Z7365,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7435,(R u1 Z15 1)⟩,⟨(R Z798 u8 8),Z4924,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1483,Z5752,Z1483,Z1483⟩,⟨(R u121 Z2529 121),Z6739,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3618,Z7789,(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z954 27),Z5120,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),Z5988,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 Z2768 54),(R Z6890 u70 70),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u27 Z522 27),Z3858,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1170 u21 21),Z5326,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1879 37),Z6166,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2955 57),Z7042,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z684 46),(R Z4793 u8 8),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5488,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6456 u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3258,Z7214,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,Z7507,(R u1 Z40 1)⟩,⟨Z824,Z4984,Z824,Z824⟩,⟨Z1518,Z5783,Z1518,Z1518⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),Z6767,(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3665,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u52 Z1004 52),Z5161,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1641,(R Z6032 u70 70),Z1641,Z1641⟩,⟨Z2830,(R Z6917 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z576,Z3891,Z576,Z576⟩,⟨Z1193,Z5384,Z1193,Z1193⟩,⟨(R u104 (R u102 Z2052 102) 104),Z6227,(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7073,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,(R Z4819 u8 8),Z724,Z724⟩,⟨Z1355,Z5545,Z1355,Z1355⟩,⟨(R u46 Z2333 46),Z6530,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3275,Z7260,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z7560,(R u1 Z103 1)⟩,⟨Z883,Z5054,Z883,Z883⟩,⟨Z1537,Z5845,Z1537,Z1537⟩,⟨(R u52 Z2651 52),Z6795,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3749,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1039 u116 116),Z5188,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1657,(R (R Z6062 u70 70) u98 98),Z1657,Z1657⟩,⟨(R u54 (R u52 Z2870 52) 54),(R Z6945 u70 70),(R u54 (R u52 Z2870 52) 54),(R u54 (R u52 Z2870 52) 54)⟩⟩,⟨⟨(R u108 Z606 108),Z4671,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1226 u8 8),Z5410,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u46 Z2124 46),Z6296,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z3132 121),(R Z7118 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z752,(R Z4865 u8 8),Z752,Z752⟩,⟨(R u91 Z1389 91),Z5616,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,(R Z6567 u98 98),Z2398,Z2398⟩,⟨Z3297,Z7332,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3574,(R Z7688 u98 98),(R Z164 u8 8)⟩,⟨Z925,Z5079,Z925,Z925⟩,⟨(R u27 Z1558 27),Z5872,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2667 52),Z6838,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z486,Z3817,Z486,Z486⟩,⟨Z1112,Z5265,Z1112,Z1112⟩,⟨Z1791,Z6115,Z1791,Z1791⟩,⟨(R u121 Z2935 121),(R Z6987 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4763 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1245,Z5432,Z1245,Z1245⟩,⟨(R u108 Z2203 108),Z6344,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7179,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z772,(R Z4893 u8 8),Z772,Z772⟩,⟨(R u91 Z1424 91),Z5721,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2451 46),(R Z6716 u70 70),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3327,Z7391,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R Z7444 u98 98),(R u65 Z19 65)⟩,⟨Z804,Z4937,Z804,Z804⟩,⟨Z1500,Z5768,Z1500,Z1500⟩,⟨(R u54 Z2547 54),Z6748,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u91 Z971 91),Z5139,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1617,(R Z5992 u98 98),Z1617,Z1617⟩,⟨(R u54 (R Z2777 u38 38) 54),(R Z6899 u70 70),(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨(R u91 Z544 91),Z3862,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1177 85),Z5367,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1885 37),Z6186,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2975 121),Z7051,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z688,(R Z4797 u8 8),Z688,Z688⟩,⟨Z1328,Z5494,Z1328,Z1328⟩,⟨(R u108 Z2270 108),Z6487,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3263,Z7233,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7513,(R u1 Z44 1)⟩,⟨Z828,Z5010,Z828,Z828⟩,⟨Z1525,Z5788,Z1525,Z1525⟩,⟨Z2613,Z6774,Z2613,Z2613⟩⟩,⟨⟨(R u104 Z386 104),Z3706,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u52 Z1008 52),Z5172,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1645,(R Z6042 u70 70),Z1645,Z1645⟩,⟨Z2850,(R (R Z6922 u70 70) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R Z589 u44 44),Z4329,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1202,Z5398,Z1202,Z1202⟩,⟨(R u104 Z2056 104),Z6232,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨Z3052,Z7084,Z3052,Z3052⟩⟩,⟨⟨Z731,(R Z4831 u8 8),Z731,Z731⟩,⟨(R u27 Z1372 27),Z5550,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 Z2342 46),(R Z6535 u98 98),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3279,Z7286,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,Z7638,(R u65 Z117 65)⟩,⟨Z905,Z5063,Z905,Z905⟩,⟨Z1541,Z5850,Z1541,Z1541⟩,⟨(R u52 Z2655 52),Z6804,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5194,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6082 u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u104 Z2893 104),(R Z6950 u70 70),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4738 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1232,Z5414,Z1232,Z1232⟩,⟨(R Z2141 u44 44),Z6308,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3158,(R Z7132 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z757,(R Z4874 u8 8),Z757,Z757⟩,⟨Z1394,Z5668,Z1394,Z1394⟩,⟨Z2405,Z6594,Z2405,Z2405⟩,⟨Z3305,Z7341,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z173,Z3579,Z7700,Z173⟩,⟨Z930,Z5084,Z930,Z930⟩,⟨(R u27 Z1566 27),(R Z5954 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2672 52),(R Z6847 u98 98),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z497,Z3822,Z497,Z497⟩,⟨(R u85 Z1122 85),Z5275,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6126,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2939 121),(R (R Z6996 u70 70) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4767 u8 8),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1250,Z5441,Z1250,Z1250⟩,⟨(R u108 Z2251 108),Z6358,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3219,Z7190,Z3219,Z3219⟩⟩,⟨⟨Z776,(R Z4898 u8 8),Z776,Z776⟩,⟨(R u91 Z1428 91),Z5733,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2468 108),(R (R Z6721 u70 70) u98 98),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3351,(R Z7401 u98 98),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42258 ok42258)
