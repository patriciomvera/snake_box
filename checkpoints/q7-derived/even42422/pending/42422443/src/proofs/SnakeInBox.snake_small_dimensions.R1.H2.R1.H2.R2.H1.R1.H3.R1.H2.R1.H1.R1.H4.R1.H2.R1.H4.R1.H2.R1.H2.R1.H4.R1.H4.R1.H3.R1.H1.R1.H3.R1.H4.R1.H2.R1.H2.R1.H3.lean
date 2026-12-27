import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s19511 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117018059967430756) (lf 155653) (lf 155653)) (node (lf 12684992653) (lf 693632413846421518) (lf 12684992653) (lf 12684992653)) (lf 52232775721031) (lf 141304224751809)) (node (node (lf 96217938911367) (lf 1153057306105086000) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 8707754996888236507156) (lf 101716973625493) (lf 101716973625493)) (lf 7315693667) (lf 3244381)) (node (node (lf 981886983818403986) (lf 8559982879317617229832) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311901) (lf 8781695104366632828964) (lf 68723839311901) (lf 68723839311901)) (lf 13429734148749317144620) (lf 6862963500321660567580)) (node (node (lf 8412526040113757855906) (lf 8559955859918876213260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 860231) (lf 1071986461069115480) (lf 860231) (lf 860231)) (lf 991351) (lf 9371900847131911159852))) (node (node (node (lf 1409359877) (lf 1112485874110955528) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 9445525677347623534606) (lf 11879702695) (lf 11879702695)) (lf 66526963769429) (lf 3326221)) (node (node (lf 46732801155093) (lf 130853897093208) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466519) (lf 7305703371390492999706) (lf 1466519) (lf 1466519)) (lf 1892455) (lf 3211631)) (node (node (lf 103914386186389) (lf 8191147077034557440008) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401632412) (lf 1062946276331159600) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1144045712696983726) (lf 8265096193911231774748)) (node (node (lf 57727649128457) (lf 8191093036038052151308) (lf 57727649128457) (lf 57727649128457)) (lf 1695939) (lf 1153058410315186360) (lf 1144009971320356910))) (node (node (node (lf 9597689991) (lf 135799081992204) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 1152999578523074574) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846119067) (lf 3309861)) (node (node (lf 2080579607) (lf 8190984947447971807240) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 1044919782925336602) (lf 12416622745) (lf 12416622745)) (lf 7047274537) (lf 3211649)) (node (node (lf 8191210140077751713934) (lf 8781541966586139164680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1044938474623008828) (lf 1581121) (lf 1581121)) (lf 2056437) (lf 774706004842872862)) (node (node (lf 128105521160329) (lf 8707709956493916209164) (lf 128105521160329) (lf 128105521160329)) (lf 1695943) (lf 139105067180221) (lf 9150611986836148224064))) (node (node (node (lf 92368171745412) (lf 806241101328810020) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318457409704) (lf 9445471637450629873684) (lf 97318457409704) (lf 97318457409704)) (lf 140202699579551) (lf 3178821)) (node (node (lf 10268876937) (lf 9445372551661757775880) (lf 10268876937) (lf 10268876937)) (node (lf 16845856923) (lf 846766895805202468) (lf 16845856923) (lf 16845856923)) (lf 136355080077480) (lf 954846691403137048)) (node (node (lf 1859747) (lf 9445804897225986129928) (lf 1859747) (lf 1859747)) (node (lf 17248559281) (lf 8560289158177139441734) (lf 17248559281) (lf 17248559281)) (lf 8121131109) (lf 810742498443296812)) (node (node (lf 26941055082509) (lf 9445732841830971326476) (lf 26941055082509) (lf 26941055082509)) (lf 12470404365078758055954) (lf 2105473) (lf 1008922872280514644)))) (node (node (node (node (lf 286739) (lf 9372063007504822370404) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 8191093037137563779086) (lf 97318390243469) (lf 97318390243469)) (lf 1108003719927611542) (lf 1157563659344150720)) (node (node (lf 927837191354310790) (lf 1153057306910392380) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 6936804533563976614036) (lf 1044916484390453268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693605) (lf 3162463)) (node (node (lf 33537051025429) (lf 6493992579054663139336) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187765) (lf 8191201142220318539824) (lf 106115557187765) (lf 106115557187765)) (lf 139104127639725) (lf 9150359765465805717532)) (node (node (lf 8412526040113757855876) (lf 6493947545257412608012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 860249) (lf 9445777922907221852254) (lf 860249) (lf 860249)) (lf 2023655) (lf 9371954890327439704108))) (node (node (node (lf 2483200005) (lf 135798813556744) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 8560136005003482988558) (lf 97318524477583) (lf 97318524477583)) (lf 66526426865689) (lf 3490065)) (node (node (lf 83418980840616371454885892) (lf 1112518865231642718) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1368215) (lf 7305757414586021543962) (lf 1368215) (lf 1368215)) (lf 131407277777063) (lf 3539315)) (node (node (lf 12684861581) (lf 9445525674049088651272) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 8707863098672456384560) (lf 4362592287) (lf 4362592287)) (lf 9372022478413690945710) (lf 9298113862040845713436)) (node (node (lf 97318121824393) (lf 9445471633052583362572) (lf 97318121824393) (lf 97318121824393)) (lf 1925339) (lf 17114833147) (lf 864793390553235514))) (node (node (node (lf 10134610055) (lf 1062947927746248716) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688745) (lf 8707908115977032499214) (lf 62125695688745) (lf 62125695688745)) (lf 8389304349) (lf 3522869)) (node (node (lf 14429659287) (lf 9445363544462503018504) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 8707863086577828479002) (lf 12416524441) (lf 12416524441)) (lf 7047258153) (lf 7895909108658213191704)) (node (node (lf 15101075615) (lf 1062924286098604040) (lf 15101075615) (lf 15101075615)) (node (lf 11806492703664705601584) (lf 8707863105269526151228) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 2056439) (lf 1144001175227334686)) (node (node (lf 8560118009301034123400) (lf 8560181039900245147660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14966972615) (lf 1153060609606975676) (lf 1135012667536048192))) (node (node (node (lf 122891) (lf 1112511164757819428) (lf 122891) (lf 122891)) (node (lf 434227) (lf 8191147083631627206676) (lf 434227) (lf 434227)) (lf 1843297) (lf 3293509)) (node (node (lf 828746454143238280) (lf 6936642379230459625480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026797) (lf 9445579732637779984420) (lf 35738222026797) (lf 35738222026797)) (lf 15906726115) (lf 8265105198911463276568)) (node (node (lf 88255274414894044227608610) (lf 6936615359831718608908) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 8707908146763358076998) (lf 1859779) (lf 1859779)) (lf 7852564565) (lf 837764096207568940)) (node (node (lf 59926672416781) (lf 9445795892225754628108) (lf 59926672416781) (lf 59926672416781)) (lf 14430134419) (lf 70927023808625) (lf 9298185950421209350228)))) (node (node (node (node (lf 1335429) (lf 1144052852273938544) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 9445471634152094990350) (lf 130304007577741) (lf 130304007577741)) (lf 66526426882133) (lf 3252619)) (node (node (lf 3288440841) (lf 1112518863621029958) (lf 3288440841) (lf 3288440841)) (node (lf 516153) (lf 8781650059574266019860) (lf 516153) (lf 516153)) (lf 130307766132901) (lf 3342687)) (node (node (lf 4093878299) (lf 8191093033839028895752) (lf 4093878299) (lf 4093878299)) (node (lf 106115557138605) (lf 891809489148756016) (lf 106115557138605) (lf 106115557138605)) (lf 1135037413930401964) (lf 6862999529118679597084)) (node (node (lf 11745419427) (lf 8191048000041778364428) (lf 11745419427) (lf 11745419427)) (lf 876623) (lf 113643749955258445950943288) (lf 9371972904725949218860))) (node (node (node (lf 10000343173) (lf 1112518859460280328) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 8191246159524894654478) (lf 131403519221903) (lf 131403519221903)) (lf 8120901657) (lf 3162395)) (node (node (lf 117110136283283) (lf 5239505895649074839560) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 9445579727140221845530) (lf 4362543157) (lf 4362543157)) (lf 9076843046387410583718) (lf 3506553)) (node (node (lf 10671579287) (lf 8560136001704948105224) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 8781713125362212110384) (lf 12953575599) (lf 12953575599)) (lf 70926084202601) (lf 1134992876326748188)) (node (node (lf 97318121808009) (lf 8191147079233580695564) (lf 97318121808009) (lf 97318121808009)) (lf 15906480269) (lf 17114816699) (lf 1135009369001164858))) (node (node (node (lf 13356032135) (lf 891811142442729492) (lf 13356032135) (lf 13356032135)) (node (lf 4362477609) (lf 7305604288900155785236) (lf 4362477609) (lf 4362477609)) (lf 1567320846086340636) (lf 3309885)) (node (node (lf 14429708439) (lf 6493893499862860808200) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 6936768495413189017636) (lf 1531963) (lf 1531963)) (lf 128108608659625) (lf 9150422813661565763608)) (node (node (lf 105563720745112) (lf 8707863076682223829000) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575601) (lf 9445777904215524180028) (lf 12953575601) (lf 12953575601)) (lf 2056419) (lf 1026913081534218280)) (node (node (lf 12550791331) (lf 999876089399148556) (lf 12550791331) (lf 12550791331)) (lf 14966972559) (lf 2089087) (lf 9372081002112122585152))) (node (node (node (lf 9887652997285959254020) (lf 1112497971423395888) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466531) (lf 9445525680646158417940) (lf 1466531) (lf 1466531)) (lf 8657838169) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 8707529810309797806088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504349) (lf 999889283538681892) (lf 33539064504349) (lf 33539064504349)) (lf 1941613) (lf 9150611964845915668504)) (node (node (lf 95119098552483) (lf 8707502790911056789516) (lf 95119098552483) (lf 95119098552483)) (node (lf 6912925767) (lf 9445795924111591833670) (lf 6912925767) (lf 6912925767)) (lf 16712114389) (lf 864785693971841068)) (node (node (lf 59927477723149) (lf 666610816082149390) (lf 59927477723149) (lf 59927477723149)) (lf 5973385237) (lf 70926889590849) (lf 1144030862041284692)))) (node (node (node (node (lf 1335443) (lf 806222407751811080) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 8191147080333092323342) (lf 130304812884109) (lf 130304812884109)) (lf 53332287348761) (lf 3195149)) (node (node (lf 10403094675) (lf 127555362160728) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 738675007189975066) (lf 1515671) (lf 1515671)) (lf 1062977070778040484) (lf 3260781)) (node (node (lf 4093878285) (lf 9445471630853560107016) (lf 4093878285) (lf 4093878285)) (node (lf 139100905906333) (lf 8781541988576371720240) (lf 139100905906333) (lf 139100905906333)) (lf 110621361578709332567638062) (lf 9297996768450533867548)) (node (node (lf 8486285992611741450374) (lf 9445426597056309575692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695949) (lf 1153058410315284712) (lf 9298276000423524368428))) (node (node (node (lf 11074183301) (lf 806241099718197260) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 999877188910776334) (lf 16040583343) (lf 16040583343)) (lf 6376087579) (lf 3326235)) (node (node (lf 7822230220957885309074) (lf 6493884492663606050824) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705081) (lf 8707755000186771390490) (lf 8120705081) (lf 8120705081)) (lf 7047274597) (lf 3359103)) (node (node (lf 10671546511) (lf 891787498916200456) (lf 10671546511) (lf 10671546511)) (node (lf 17114325179) (lf 8560181066288524214332) (lf 17114325179) (lf 17114325179)) (lf 70926084186161) (lf 9372080982320913285148)) (node (node (lf 128104447385737) (lf 7305757406889440149516) (lf 128104447385737) (lf 128104447385737)) (lf 5302181903) (lf 8658067565) (lf 9298113881832055013440))) (node (node (node (lf 92919001325703) (lf 1112518860668239898) (lf 92919001325703) (lf 92919001325703)) (node (lf 91882494649641645491191848) (lf 9445426601454356086804) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 105785658228184424664121374) (lf 3408193)) (node (node (lf 48929945329673) (lf 8190993954647226564616) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107355) (lf 8560081973902582349860) (lf 12685107355) (lf 12685107355)) (lf 1117020816129425576) (lf 9371810764144247308312)) (node (node (lf 1335331) (lf 8781695088973470040072) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 1044943972181147718) (lf 141300197728433) (lf 141300197728433)) (lf 1859763) (lf 1116985074618597416)) (node (node (lf 128655344107682) (lf 1152998479011446796) (lf 128655344107682) (lf 128655344107682)) (lf 1687756) (lf 9445881521099734106334) (lf 9150548947436481200212))) (node (node (node (lf 112161730035853) (lf 1062947930162167856) (lf 112161730035853) (lf 112161730035853)) (node (lf 93091568025198314593337380) (lf 8781496937186935144468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15772459235) (lf 3342667)) (node (node (lf 120409073901723) (lf 6936669400828223897608) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221977645) (lf 1153011673150980132) (lf 35738221977645) (lf 35738221977645)) (lf 68726792478765) (lf 7084306414808068325404)) (node (node (lf 95119098552453) (lf 6493920523659648335884) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177349128326) (lf 1153043558988234840) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980549813) (lf 8412670155297269645356)) (node (node (lf 15906250925) (lf 8781316789903305113614) (lf 15906250925) (lf 15906250925)) (lf 14295908500) (lf 141304359002361) (lf 9150593984532266614870))))) (node (node (node (node (node (lf 286725) (lf 1135032458745348196) (lf 286725) (lf 286725)) (node (lf 15906349229) (lf 6493992582353198022670) (lf 15906349229) (lf 15906349229)) (lf 122609976631495) (lf 1157564759124410592)) (node (node (lf 113260302033030) (lf 1062952878165819452) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702591025317) (lf 8781541973183208931348) (lf 134702591025317) (lf 134702591025317)) (lf 7315726437) (lf 3277149)) (node (node (lf 981886983952621714) (lf 8707556831907562078216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661785629) (lf 9445777891021384646692) (lf 33538661785629) (lf 33538661785629)) (lf 13429788193594314407980) (lf 7084324429206577840156)) (node (node (lf 8412490009117514285188) (lf 8707529812508821061644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581641) (lf 1153051255569743960) (lf 581641) (lf 581641)) (lf 1040503) (lf 8412679162496524402732))) (node (node (node (lf 1409392645) (lf 1112492471180820488) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 7305757407988951777294) (lf 12819243183) (lf 12819243183)) (lf 53332287332377) (lf 3162383)) (node (node (lf 83417800140907063963435012) (lf 135805658841176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564839) (lf 792718202718519322) (lf 1564839) (lf 1564839)) (lf 61029942616135) (lf 3260783)) (node (node (lf 103914386186381) (lf 8560081958509419560968) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808193998979228) (lf 1071953475720118320) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1076488969238724782) (lf 8486457122796149047324)) (node (node (lf 97318121824421) (lf 8560027917512914272268) (lf 97318121824421) (lf 97318121824421)) (lf 1794255) (lf 8523849851) (lf 7084387492795500675124))) (node (node (node (lf 10134560903) (lf 999897532962947084) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 8560289127390813863950) (lf 1450033) (lf 1450033)) (lf 1126021967331868826) (lf 3326245)) (node (node (lf 10268893331) (lf 8559919828922833928200) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 1062934181703254042) (lf 16711622837) (lf 16711622837)) (lf 66528037642341) (lf 116555749425163)) (node (node (lf 10671595673) (lf 9445624753240890982408) (lf 10671595673) (lf 10671595673)) (node (lf 70922862567473) (lf 1062952873400926268) (lf 70922862567473) (lf 70922862567473)) (lf 2007267) (lf 9150359766565317345310)) (node (node (lf 6789194545579406164104) (lf 9445579719443640451084) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1827023) (lf 141304224653501) (lf 9298185939426093072448))) (node (node (node (lf 92369178402950) (lf 891811143516471332) (lf 92369178402950) (lf 92369178402950)) (node (lf 105564995961004) (lf 6936768486617095995412) (lf 105564995961004) (lf 105564995961004)) (lf 8265145767599913156766) (lf 3195205)) (node (node (lf 12416393365) (lf 5682263782215928414216) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 8191201135623248773156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925227) (lf 9150539907251877609496)) (node (node (lf 1351717) (lf 5460875833932270125068) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 8707863110767084290118) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121131061) (lf 9297969755648862617644)) (node (node (lf 59926672416805) (lf 8707908114877520871436) (lf 59926672416805) (lf 59926672416805)) (lf 14430150867) (lf 70927023841401) (lf 9150593983432754987092)))) (node (node (node (node (lf 9518673074317735018500) (lf 1117019159479058534) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 130304007577765) (lf 8560027918612425900046) (lf 130304007577765) (lf 130304007577765)) (lf 1108007568553853078) (lf 3162371)) (node (node (lf 1006739465) (lf 135802974306374) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 1062930883168370708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 130307766132963) (lf 3211615)) (node (node (lf 1946378261) (lf 6936714436824497684488) (lf 1946378261) (lf 1946378261)) (node (lf 139101174472891) (lf 8560136023695180660784) (lf 139101174472891) (lf 139101174472891)) (lf 1135037413930598604) (lf 9371720694350722990108)) (node (node (lf 11342766243) (lf 6936669403027247153164) (lf 11342766243) (lf 11342766243)) (node (lf 729097) (lf 8781713156148537688168) (lf 729097) (lf 729097)) (lf 2023639) (lf 8486529189186280128556))) (node (node (node (lf 172037) (lf 999897532694511624) (lf 172037) (lf 172037)) (node (lf 131403519221927) (lf 8707709957593427836942) (lf 131403519221927) (lf 131403519221927)) (lf 8120967257) (lf 3227925)) (node (node (lf 83418980840616371656237060) (lf 1062977067421630568) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023591) (lf 846761398247063578) (lf 2023591) (lf 2023591)) (lf 128108608413863) (lf 3252619)) (node (node (lf 846763051944411276) (lf 7305757404690416893960) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 8781650074967428808752) (lf 8523358271) (lf 8523358271)) (lf 62129856946281) (lf 9371900838335818137628)) (node (node (lf 128104984289447) (lf 6936768482219049484300) (lf 128104984289447) (lf 128104984289447)) (lf 1053962173398220994) (lf 16980598971) (lf 9150449853951027707962))) (node (node (node (lf 11208351879) (lf 1044933529370951694) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 8781713106670514438158) (lf 62126769446959) (lf 62126769446959)) (lf 1567320846489043028) (lf 3359035)) (node (node (lf 10671546515) (lf 5460875831733246869512) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 8781650062872800903194) (lf 16711622825) (lf 16711622825)) (lf 8121098345) (lf 7822194189957278826520)) (node (node (lf 15100780697) (lf 1071931485487562760) (lf 15100780697) (lf 15100780697)) (node (lf 11806492703664571351088) (lf 8781650081564498575420) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 2023651) (lf 9371720700947792756776)) (node (node (lf 8560118009301034107016) (lf 8707754992490189996044) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 16040714439) (lf 1153060609606910140) (lf 1144019866925006912))) (node (node (node (lf 221195) (lf 1044933530847346724) (lf 221195) (lf 221195)) (node (lf 483379) (lf 8560081965106489327636) (lf 483379) (lf 483379)) (lf 6510338137) (lf 3342661)) (node (node (lf 1269787) (lf 666607517547266056) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 891802892078989348) (lf 35738222026781) (lf 35738222026781)) (lf 1941739) (lf 963853890657894424)) (node (node (lf 88255274378863047984037892) (lf 7305550241306580729868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 827477) (lf 8781695123058330501190) (lf 827477) (lf 827477)) (lf 7852433461) (lf 9297996777246626889772)) (node (node (lf 33538124849165) (lf 9445804899425009385484) (lf 33538124849165) (lf 33538124849165)) (lf 1744981) (lf 70927023808577) (lf 9371972926716181774420)))) (node (node (node (node (lf 1204359) (lf 9372081032898448162936) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 6936768483318561112078) (lf 103915460010125) (lf 103915460010125)) (lf 48934106603545) (lf 3318163)) (node (node (lf 149536802701320) (lf 1071965574978715718) (lf 149536802701320) (lf 149536802701320)) (node (lf 1515699) (lf 8707908119275567382548) (lf 1515699) (lf 1515699)) (lf 134705812644005) (lf 3514795)) (node (node (lf 33537050976269) (lf 8560027915313891016712) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472877) (lf 8191246178216592326704) (lf 139101174472877) (lf 139101174472877)) (lf 1135037413527748780) (lf 7084360458003596869660)) (node (node (lf 15503515811) (lf 8559982881516640485388) (lf 15503515811) (lf 15503515811)) (lf 876635) (lf 113643749955258445950812216) (lf 9298194935630231552044))) (node (node (node (lf 11074084997) (lf 1112519958971924488) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 8560181040999756775438) (lf 11745419407) (lf 11745419407)) (lf 1794139) (lf 3195163)) (node (node (lf 117110136348821) (lf 5460866824533992112136) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 891797394520850458) (lf 3825639449) (lf 3825639449)) (lf 9076870068535266164902) (lf 3187075)) (node (node (lf 10671579279) (lf 8707709954294892953608) (lf 10671579279) (lf 10671579279)) (node (lf 17114341567) (lf 9445795912016963928112) (lf 17114341567) (lf 17114341567)) (lf 70926084202545) (lf 1144000075715706908)) (node (node (lf 128104984289445) (lf 8560081960708442816524) (lf 128104984289445) (lf 128104984289445)) (lf 1695823) (lf 16846119099) (lf 8412670166292385923136))) (node (node (node (lf 1122313) (lf 98416223518740) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 693635712381304852) (lf 62126769446953) (lf 62126769446953)) (lf 1826911) (lf 3326269)) (node (node (lf 14429642887) (lf 6936615357632695353352) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751533025091634) (lf 7305703376888051138596) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 136904835915945) (lf 9371783742546483036184)) (node (node (lf 123158188507292) (lf 8781650052977196253192) (lf 123158188507292) (lf 123158188507292)) (node (lf 17248559295) (lf 9445795918614033694780) (lf 17248559295) (lf 17248559295)) (lf 2056403) (lf 9150611973642008690728)) (node (node (lf 102266259734690) (lf 1044912086343942156) (lf 102266259734690) (lf 102266259734690)) (lf 16040714383) (lf 70927023726687) (lf 8265105231896812109908))) (node (node (node (lf 94568470126724) (lf 98418102566960) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466515) (lf 846758099712180244) (lf 1466515) (lf 1466515)) (lf 1843423) (lf 3244363)) (node (node (lf 85232590957989897477251082) (lf 8781316786604770230280) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570860085) (lf 1044925280483475492) (lf 68723570860085) (lf 68723570860085)) (lf 68727060930667) (lf 1116976278525575192)) (node (node (lf 99517145063587) (lf 8781289767206029213708) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 1044957166320730200) (lf 127008023044231) (lf 127008023044231)) (lf 16712114357) (lf 9150449846254446313516)) (node (node (lf 11879686309) (lf 8191020979543525720078) (lf 11879686309) (lf 11879686309)) (lf 958549) (lf 70926889525313) (lf 9298276022413756923988)))) (node (node (node (node (lf 1597603) (lf 1112467182413004808) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 8560081961807954444302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8120901719) (lf 3244301)) (node (node (lf 10403111059) (lf 135805256138840) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 8191093043734633545754) (lf 2023609) (lf 2023609)) (lf 1099005867797004452) (lf 3309933)) (node (node (lf 10537361557) (lf 6936768480020026228744) (lf 10537361557) (lf 10537361557)) (node (lf 7084401006900703232156) (lf 9445624775231123537968) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 110621361578709332299202606) (lf 864776897878818844)) (node (node (lf 1384489) (lf 6493992581253686394892) (lf 1384489) (lf 1384489)) (lf 1679555) (lf 9445854497302812360888) (lf 9372062976718496792620))) (node (node (node (lf 1105927) (lf 891811141905858572) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 1044913185855569934) (lf 16040452239) (lf 16040452239)) (lf 14967070931) (lf 3178789)) (node (node (lf 7822230218758660702340) (lf 6936606350433440595976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 8781541976481743814682) (lf 8120639513) (lf 8120639513)) (lf 7584161895) (lf 3383707)) (node (node (lf 12819095695) (lf 8191246156226359771144) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 8707755018878469062716) (lf 12819226783) (lf 12819226783)) (lf 1007733) (lf 7084324430306089467934)) (node (node (lf 101716705222793) (lf 846753701665669132) (lf 101716705222793) (lf 101716705222793)) (lf 7449862223) (lf 70926889492541) (lf 9371900858127027437632))) (node (node (node (lf 92919001325701) (lf 1071955127940530202) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524526761) (lf 738671708655091732) (lf 97318524526761) (lf 97318524526761)) (lf 105785658228184424395685918) (lf 3440961)) (node (node (lf 10330573028832560988168) (lf 8559928836122088685576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16845873339) (lf 8707655926492527198244) (lf 16845873339) (lf 16845873339)) (lf 128108541542568) (lf 7896161310237346398232)) (node (node (lf 11208532131) (lf 9445777875628221857800) (lf 11208532131) (lf 11208532131)) (node (lf 17248559293) (lf 1062958370959065158) (lf 17248559293) (lf 17248559293)) (lf 1728691) (lf 6862999537914772619308)) (node (node (lf 128655344124066) (lf 8560289126291302236172) (lf 128655344124066) (lf 128655344124066)) (lf 15034073292) (lf 9445881521099733975230) (lf 9298122900026426048596))) (node (node (node (lf 1171471) (lf 1153018270220443696) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 9445579723841686962196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15369789603) (lf 3162451)) (node (node (lf 837756402579759250) (lf 7305604282303086018568) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221977629) (lf 8560289139485441769508) (lf 35738221977629) (lf 35738221977629)) (lf 68727060930661) (lf 7822176177757792567324)) (node (node (lf 125905424130181) (lf 6936642381429482881036) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 1062977062656868440) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443547861) (lf 954857686519414828)) (node (node (lf 12684992677) (lf 9445399576558056931342) (lf 12684992677) (lf 12684992677)) (lf 134154714497172) (lf 141304358969569) (lf 1117010363386036310))))) (node (node (node (node (node (lf 155655) (lf 1144039658134306916) (lf 155655) (lf 155655)) (node (lf 15906218125) (lf 7305649321597894688782) (lf 15906218125) (lf 15906218125)) (lf 1108007568553951430) (lf 1157564759124213952)) (node (node (lf 113261375774854) (lf 1112518862949941308) (lf 113261375774854) (lf 113261375774854)) (node (lf 103915996881045) (lf 9445624759837960749076) (lf 103915996881045) (lf 103915996881045)) (lf 7047258149) (lf 3293533)) (node (node (lf 1286173) (lf 8781343808202534502408) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 7305757426680649449520) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 13429788191944845590572) (lf 7822194192156302082076)) (node (node (lf 8412526037914533249156) (lf 8781316788803793485836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159879) (lf 1153052355081388120) (lf 7047159879) (lf 7047159879)) (lf 2040055) (lf 9298122878036193493036))) (node (node (node (lf 2483134469) (lf 1112497968739041288) (lf 2483134469) (lf 2483134469)) (node (lf 11879702671) (lf 846754801177296910) (lf 11879702671) (lf 11879702671)) (lf 8120901717) (lf 3211535)) (node (node (lf 83418980732527781374738436) (lf 140749501890648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564823) (lf 8191147086930162090010) (lf 1564823) (lf 1564823)) (lf 128108608643271) (lf 3285391)) (node (node (lf 10537312397) (lf 8707655911099364409352) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1153018270220746800) (lf 1564735) (lf 1564735)) (lf 1144045712696787118) (lf 954848890426392604)) (node (node (lf 92919941079177) (lf 8707601870102859120652) (lf 92919941079177) (lf 92919941079177)) (lf 1925327) (lf 8389615675) (lf 8412553066105004310580))) (node (node (node (lf 11208302727) (lf 1044933529236733964) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 8707863079980758712334) (lf 3288719405) (lf 3288719405)) (lf 6107602973) (lf 3211569)) (node (node (lf 10671562903) (lf 8707493781512778776584) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 1071941381092212762) (lf 12953526441) (lf 12953526441)) (lf 7584161893) (lf 6198808653873847435288)) (node (node (lf 15100797085) (lf 999873890375893000) (lf 15100797085) (lf 15100797085)) (node (lf 11806208975238779568176) (lf 1071960072789884988) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2007251) (lf 9371783745845017919518)) (node (node (lf 8560118009301034123428) (lf 891789697939456012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1958095) (lf 139104664527037) (lf 9371972915721065496640))) (node (node (node (lf 92369178402948) (lf 1112497970618089508) (lf 92369178402948) (lf 92369178402948)) (node (lf 105564995961000) (lf 7305703368091958116372) (lf 105564995961000) (lf 105564995961000)) (lf 9371954918371161129118) (lf 3227973)) (node (node (lf 101715094446217) (lf 6051198663690790535176) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 8560136017098110894116) (lf 1548349) (lf 1548349)) (lf 7449976939) (lf 9298113859841822457880)) (node (node (lf 29140078370853) (lf 6051171644292049518604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 8781650087062056714310) (lf 1630403) (lf 1630403)) (lf 8389566549) (lf 9371756731943835041836)) (node (node (lf 33538393350157) (lf 9445777877827245113356) (lf 33538393350157) (lf 33538393350157)) (lf 14698586323) (lf 70927023841393) (lf 1026937270790029396)))) (node (node (node (node (lf 1106053) (lf 1135043453861691504) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 8707601871202370748430) (lf 103915728511117) (lf 103915728511117)) (lf 9076798001593970114710) (lf 3187075)) (node (node (lf 3288457229) (lf 1112516664597741638) (lf 3288457229) (lf 3288457229)) (node (lf 9002857885867424759956) (lf 1071938082557329428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 130307497681061) (lf 3277151)) (node (node (lf 33537051025421) (lf 7305649318299359805448) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 8707709976285125509168) (lf 139100906021045) (lf 139100906021045)) (lf 1135037413930598572) (lf 7084333436405832597532)) (node (node (lf 11745435815) (lf 7305604284502109274124) (lf 11745435815) (lf 11745435815)) (node (lf 860169) (lf 9445795942803289505896) (lf 860169) (lf 860169)) (lf 2039929) (lf 1026915280557473836))) (node (node (node (lf 303109) (lf 1112511162878771208) (lf 303109) (lf 303109)) (node (lf 105015240155279) (lf 9445579720543152078862) (lf 105015240155279) (lf 105015240155279)) (lf 6510288921) (lf 3277077)) (node (node (lf 117108257235091) (lf 1071984266676387944) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361316282518) (lf 8191201130125690634266) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 131407143297191) (lf 3424633)) (node (node (lf 1302559) (lf 846751502642413576) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9445732861622180626480) (lf 8523341883) (lf 8523341883)) (lf 70926084202605) (lf 9150548916650155622428)) (node (node (lf 128104447402121) (lf 7305703363693911605260) (lf 128104447402121) (lf 128104447402121)) (lf 1941709) (lf 17114816747) (lf 9150539925943575281722))) (node (node (node (lf 13355835527) (lf 1112516660839645198) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 6493947549655459119124) (lf 3288703017) (lf 3288703017)) (lf 1567305452923551772) (lf 3522875)) (node (node (lf 14429642899) (lf 5682236760618164142088) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 8707908122574102265882) (lf 16711622809) (lf 16711622809)) (lf 7584161833) (lf 9371720692151699734552)) (node (node (lf 15101075613) (lf 1152996279988191240) (lf 15101075613) (lf 15101075613)) (node (lf 106115691421873) (lf 9445732868219250393148) (lf 106115691421873) (lf 106115691421873)) (lf 2023635) (lf 8412670153098246389800)) (node (node (lf 11745468579) (lf 8781541968785162420236) (lf 11745468579) (lf 11745468579)) (lf 13893165199) (lf 1139548161054703804) (lf 9298276011418640646208))) (node (node (node (lf 1155085) (lf 1112516662316040228) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 8707655917696434176020) (lf 1482931) (lf 1482931)) (lf 8657838175) (lf 3490121)) (node (node (lf 32437673615379) (lf 8191020976244990836744) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723839311931) (lf 8560181053094384680996) (lf 68723839311931) (lf 68723839311931)) (lf 1958123) (lf 9150548914451132366872)) (node (node (lf 88255274414894044026257412) (lf 639588118806249484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 178127595274244) (lf 9445777909713082318918) (lf 178127595274244) (lf 178127595274244)) (lf 16980582645) (lf 7822284272944942678060)) (node (node (lf 59927477723173) (lf 6051198666989325418510) (lf 59927477723173) (lf 59927477723173)) (lf 729173) (lf 70927023743041) (lf 1117009263874408532)))) (node (node (node (node (lf 1335431) (lf 806221308240166920) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 7305703364793423233038) (lf 130304812884133) (lf 130304812884133)) (lf 6510288983) (lf 3547567)) (node (node (lf 1812111379) (lf 122057803939928) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 9445777882225291624468) (lf 1564857) (lf 1564857)) (lf 134706081079461) (lf 3178861)) (node (node (lf 1946329101) (lf 8707601867903835865096) (lf 1946329101) (lf 1946329101)) (node (lf 103915996946589) (lf 8560181059691454447664) (lf 103915996946589) (lf 103915996946589)) (lf 1957999) (lf 9297969746852769595420)) (node (node (lf 11745419399) (lf 8707556834106585333772) (lf 11745419399) (lf 11745419399)) (lf 876555) (lf 113643491687329514818043960) (lf 1135001672419770412))) (node (node (node (lf 10000375941) (lf 1153057303420731400) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 8707754993589701623822) (lf 16040452263) (lf 16040452263)) (lf 778331) (lf 3244315)) (node (node (lf 6641530511650192507012) (lf 5682227753418909384712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 8191246166121964421146) (lf 8120639541) (lf 8120639541)) (lf 9076870067985174806694) (lf 3219847)) (node (node (lf 12819095707) (lf 8781496930589865377800) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 891816086218522684) (lf 12819325103) (lf 12819325103)) (lf 70926084186217) (lf 9298275991627431346204)) (node (node (lf 101716168319113) (lf 8707655913298387664908) (lf 101716168319113) (lf 101716168319113)) (lf 6375989319) (lf 2072701) (lf 954868681635692608))) (node (node (node (lf 204809) (lf 135799618863124) (lf 204809) (lf 204809)) (node (lf 7583703081) (lf 8707556838504631844884) (lf 7583703081) (lf 7583703081)) (lf 105785658228184424664186958) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 7305550239107557474312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819341499) (lf 792723700276658212) (lf 12819341499) (lf 12819341499)) (lf 136904835899561) (lf 7822284261949826400280)) (node (node (lf 123158188507288) (lf 9445732839631948070920) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953559225) (lf 9445804925813288452156) (lf 12953559225) (lf 12953559225)) (lf 2056371) (lf 1035920280788975656)) (node (node (lf 128654538801314) (lf 1062926485121859596) (lf 128654538801314) (lf 128654538801314)) (lf 15034073292) (lf 115457138711704186634747966) (lf 8412679184486756958292))) (node (node (node (lf 112160656171140) (lf 135801497911344) (lf 112160656171140) (lf 112160656171140)) (node (lf 1482805) (lf 8191201126827155750932) (lf 1482805) (lf 1482805)) (lf 2105569) (lf 3260747)) (node (node (lf 85232590957988797898440714) (lf 6051225685288554807304) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 1062939679261392932) (lf 33539064438813) (lf 33539064438813)) (lf 68726792478821) (lf 9372080980121890029592)) (node (node (lf 125905424130211) (lf 5682263784414951669772) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575865442498) (lf 1062971565098647640) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16980549861) (lf 9298023798844391161900)) (node (node (lf 12685025453) (lf 8559955861018387841038) (lf 12685025453) (lf 12685025453)) (lf 696341) (lf 70926621089857) (lf 9372062998708729348180)))) (node (node (node (node (lf 873787397950718084) (lf 1112479277041090568) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1433647) (lf 8707655914397899292686) (lf 1433647) (lf 1433647)) (lf 5973401625) (lf 3260685)) (node (node (lf 7748434236364146507923) (lf 129754385449048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 8560027925209495666714) (lf 1564851) (lf 1564851)) (lf 1099008066820260004) (lf 3342701)) (node (node (lf 10537361549) (lf 7305703361494888349704) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401697964) (lf 999895880608448560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 140203773452463) (lf 9298023790048298139676)) (node (node (lf 26940786647049) (lf 7305649320498383061004) (lf 26940786647049) (lf 26940786647049)) (lf 1794253) (lf 1153058410315284664) (lf 9372080991117006307372))) (node (node (node (lf 1006706695) (lf 1112497969007476748) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 1062927584633487374) (lf 131403384938639) (lf 131403384938639)) (lf 14967070875) (lf 3195173)) (node (node (lf 7822230220957683957892) (lf 7305541231908302716936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 9445624763136495632410) (lf 12953526453) (lf 12953526453)) (lf 8121032807) (lf 3539327)) (node (node (lf 14966579343) (lf 8560181037701221892104) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 9445624781828193304636) (lf 17114325167) (lf 17114325167)) (lf 111830139851395718072385586) (lf 7822194193255813709854)) (node (node (lf 128105521225897) (lf 8191201122429109239820) (lf 128105521225897) (lf 128105521225897)) (lf 6375989263) (lf 8658067517) (lf 9371909865326282195008))) (node (node (node (lf 756688309476966532) (lf 1112519960179884058) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 8191093040436098662420) (lf 106114751783081) (lf 106114751783081)) (lf 140202833862871) (lf 3506497)) (node (node (lf 10268893333) (lf 8707502788712033533960) (lf 10268893333) (lf 10268893333)) (node (lf 12819325083) (lf 8781442902787499622436) (lf 12819325083) (lf 12819325083)) (lf 1117020816129425576) (lf 8265096191712208519192)) (node (node (lf 1351843) (lf 8781713103371979554824) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 1071965570348023878) (lf 12953526449) (lf 12953526449)) (lf 9224480056518695862450) (lf 7084360466799689891884)) (node (node (lf 1417261) (lf 8707863078881247084556) (lf 1417261) (lf 1417261)) (lf 1835214) (lf 9445881518900173848766) (lf 9371909876321398472788))) (node (node (node (lf 3154370575) (lf 1153019922709741616) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447589) (lf 891794095985967124) (lf 103916265447589) (lf 103916265447589)) (lf 15504007331) (lf 3178845)) (node (node (lf 981871590655615122) (lf 693629115311538184) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311925) (lf 8707863092075386617892) (lf 68723839311925) (lf 68723839311925)) (lf 68726792429613) (lf 756690506821730332)) (node (node (lf 125906229436549) (lf 7305577262904345001996) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 1071984262045827160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16443547829) (lf 9150539918246993887276)) (node (node (lf 11611185293) (lf 6493947546356924235790) (lf 11611185293) (lf 11611185293)) (lf 16376307860) (lf 141304358772929) (lf 1035953266137808996))))) (node (node (node (node (node (lf 286731) (lf 9298276031209849946212) (lf 286731) (lf 286731)) (node (lf 103915728511141) (lf 738668410120208398) (lf 103915728511141) (lf 103915728511141)) (lf 1108007568553951382) (lf 1157564758855778496)) (node (node (lf 113261375897743) (lf 1153024870713393212) (lf 113261375897743) (lf 113261375897743)) (node (lf 134702859460773) (lf 999880487445659668) (lf 134702859460773) (lf 134702859460773)) (lf 7852630117) (lf 3342685)) (node (node (lf 15944730714125) (lf 9445426594857286320136) (lf 15944730714125) (lf 15944730714125)) (node (lf 95509714830349899516968988) (lf 846773492874969136) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13429788193594314358828) (lf 774704905331245084)) (node (node (lf 8412526040113556504708) (lf 9445399575458545303564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973270537) (lf 8707908159957497610334) (lf 5973270537) (lf 5973270537)) (lf 2089207) (lf 9371909854331165917228))) (node (node (node (lf 106501) (lf 98415418212360) (lf 106501) (lf 106501)) (node (lf 16040468655) (lf 8191201123528620867598) (lf 16040468655) (lf 16040468655)) (lf 5973385241) (lf 3326223)) (node (node (lf 83418980840616371656237074) (lf 140754065293400) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023615) (lf 9445525683944693301274) (lf 2023615) (lf 2023615)) (lf 131407277777095) (lf 3309935)) (node (node (lf 12684861589) (lf 8781442887394336833544) (lf 12684861589) (lf 12684861589)) (node (lf 4362592315) (lf 8560289146082511536176) (lf 4362592315) (lf 4362592315)) (lf 1144045712428351662) (lf 9150539909450900865052)) (node (node (lf 128104447402149) (lf 8781388846397831544844) (lf 128104447402149) (lf 128104447402149)) (lf 1794243) (lf 8523833403) (lf 1026919678603984948))) (node (node (node (lf 13355786375) (lf 1112516660705427468) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 8781650056275731136526) (lf 35737416622121) (lf 35737416622121)) (lf 8389353501) (lf 3391797)) (node (node (lf 10268893319) (lf 8781280757807751200776) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 1153006175592841242) (lf 16711688377) (lf 16711688377)) (lf 8121032805) (lf 6346382606463792283672)) (node (node (lf 15100797081) (lf 1044909887320686600) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664705601592) (lf 1153024867290513468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 2007219) (lf 9298023791147809767454)) (node (node (lf 8560081976655523119240) (lf 8191246158425383026700) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695887) (lf 1153060609606975724) (lf 1116998268758130752))) (node (node (node (lf 106507) (lf 98417297260580) (lf 106507) (lf 106507)) (node (lf 105564995944616) (lf 792714904183635988) (lf 105564995944616) (lf 105564995944616)) (lf 9371950412022486253726) (lf 3260741)) (node (node (lf 12416393353) (lf 6493920521460625080328) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 8707709969688055742500) (lf 35738222026805) (lf 35738222026805)) (lf 16040960235) (lf 9371900836136794882072)) (node (node (lf 55528894308389) (lf 6493893502061884063756) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 9445732873716808532038) (lf 1728707) (lf 1728707)) (lf 8389566517) (lf 7084387488397454164012)) (node (node (lf 59927477755949) (lf 8781713105571002810380) (lf 59927477755949) (lf 59927477755949)) (lf 14698602707) (lf 70927023841345) (lf 9150611997831264501844)))) (node (node (node (node (lf 1204357) (lf 1144050653250650224) (lf 1204357) (lf 1204357)) (node (lf 130304812916909) (lf 8781388847497343172622) (lf 130304812916909) (lf 130304812916909)) (lf 53332287348821) (lf 3219847)) (node (node (lf 3288457225) (lf 1062958375723958342) (lf 3288457225) (lf 3288457225)) (node (lf 9002839869819446395028) (lf 1153002877057957908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 134706081112293) (lf 3318163)) (node (node (lf 1946378253) (lf 738665111585325064) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021037) (lf 9445579739234849751088) (lf 139100906021037) (lf 139100906021037)) (lf 1067481769849749676) (lf 783712104586002460)) (node (node (lf 15503532199) (lf 693631314334793740) (lf 15503532199) (lf 15503532199)) (lf 1477237858288320520) (lf 70926621024345) (lf 9150611975841031946284))) (node (node (node (lf 9463472261) (lf 1062947927477813256) (lf 9463472261) (lf 9463472261)) (node (lf 131404458762415) (lf 891790797451083790) (lf 131404458762415) (lf 131404458762415)) (lf 66526963769369) (lf 3424537)) (node (node (lf 99516339626131) (lf 1112519965414375528) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 8781496940485470027802) (lf 1515577) (lf 1515577)) (lf 9076870068535266394278) (lf 3449251)) (node (node (lf 52228882915343) (lf 8191201120230085984264) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575611) (lf 9445777897618454413360) (lf 12953575611) (lf 12953575611)) (lf 62129856946225) (lf 1116978477548830748)) (node (node (lf 101716705222821) (lf 792710506137124876) (lf 101716705222821) (lf 101716705222821)) (lf 1679501) (lf 17114816731) (lf 1026922977138868282))) (node (node (node (lf 13355901063) (lf 806241100255068180) (lf 13355901063) (lf 13355901063)) (node (lf 7583703085) (lf 6936669407425293664276) (lf 7583703085) (lf 7583703085)) (lf 1567320846489042972) (lf 3195197)) (node (node (lf 10671546503) (lf 6051171642093026263048) (lf 10671546503) (lf 10671546503)) (node (lf 9150449853405299277976) (lf 8781695098869074690074) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8121032745) (lf 9150395792063801491480)) (node (node (lf 15101075609) (lf 8560289124092278980616) (lf 15101075609) (lf 15101075609)) (node (lf 12953575613) (lf 8707908141265799938108) (lf 12953575613) (lf 12953575613)) (lf 2023603) (lf 954855487496159272)) (node (node (lf 12550791341) (lf 9445624755439914237964) (lf 12550791341) (lf 12550791341)) (lf 16040845519) (lf 1153060609204256956) (lf 9372062987713613070400))) (node (node (node (lf 3020136461) (lf 891811144321777712) (lf 3020136461) (lf 3020136461)) (node (lf 1532083) (lf 8781442893991406600212) (lf 1532083) (lf 1532083)) (lf 70925010329689) (lf 3162443)) (node (node (lf 50029859659795) (lf 8559955857719852957704) (lf 50029859659795) (lf 50029859659795)) (node (lf 33539064504365) (lf 8707755005684329529380) (lf 33539064504365) (lf 33539064504365)) (lf 2056427) (lf 9150593950447406153752)) (node (node (lf 88255274414894044227608580) (lf 8559928838321111941132) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 8781713137456840015942) (lf 1630279) (lf 1630279)) (lf 16712114405) (lf 8412580083304722071596)) (node (node (lf 59926403915789) (lf 7305577264003856629774) (lf 59926403915789) (lf 59926403915789)) (lf 5973385237) (lf 70926889590897) (lf 1135023662652325972)))) (node (node (node (node (lf 1597575) (lf 1112466082901360648) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 792711605648752654) (lf 130303739076749) (lf 130303739076749)) (lf 66526963769431) (lf 3178765)) (node (node (lf 10134659219) (lf 135804584968280) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 9445804903823055896596) (lf 1515687) (lf 1515687)) (lf 1099008067021611234) (lf 3244397)) (node (node (lf 4093878293) (lf 8781388844198808289288) (lf 4093878293) (lf 4093878293)) (node (lf 139100905971885) (lf 8707755012281399296048) (lf 139100905971885) (lf 139100905971885)) (lf 110620845065368920025317422) (lf 7084387479601361141788)) (node (node (lf 15503581351) (lf 8781343810401557757964) (lf 15503581351) (lf 15503581351)) (lf 1486246157188972554) (lf 141303956185273) (lf 1144008871808729132))) (node (node (node (lf 11074117765) (lf 806234502648332300) (lf 11074117765) (lf 11074117765)) (node (lf 12819226767) (lf 9445624756539425865742) (lf 12819226767) (lf 12819226767)) (lf 745499) (lf 3277083)) (node (node (lf 7822122132367603810436) (lf 6051162634893771505672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543129) (lf 8560181047596826542106) (lf 4362543129) (lf 4362543129)) (lf 1908841) (lf 3416479)) (node (node (lf 14966579355) (lf 9445579717244617195528) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 8191246184813662093372) (lf 12819325087) (lf 12819325087)) (lf 62129722695729) (lf 9372062967922403770396)) (node (node (lf 128105521160357) (lf 9445525676248111906828) (lf 128105521160357) (lf 128105521160357)) (lf 7449731143) (lf 8389615725) (lf 9150539929242110165056))) (node (node (node (lf 335881) (lf 98416626171930) (lf 335881) (lf 335881)) (node (lf 7583834161) (lf 8781343814799604269076) (lf 7583834161) (lf 7583834161)) (lf 105784551419033653416149022) (lf 3375425)) (node (node (lf 1253401) (lf 639585919782993928) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 8191147092427720228900) (lf 105016045559963) (lf 105016045559963)) (lf 136355080093924) (lf 9150449835259330035736)) (node (node (lf 123158188490904) (lf 8707908112678497615880) (lf 123158188490904) (lf 123158188490904)) (node (lf 12953559217) (lf 999907975236354118) (lf 12953559217) (lf 12953559217)) (lf 1859795) (lf 9150620980841263448104)) (node (node (lf 128655344124076) (lf 1071933684510818316) (lf 128655344124076) (lf 128655344124076)) (lf 15034073292) (lf 140203773386943) (lf 963886876006727764))) (node (node (node (lf 112161729912964) (lf 999897535378866224) (lf 112161729912964) (lf 112161729912964)) (node (lf 33538661720085) (lf 8560136008302017871892) (lf 33538661720085) (lf 33538661720085)) (lf 15504023779) (lf 3293515)) (node (node (lf 85232590957989897410068490) (lf 6493947543058389352456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570860077) (lf 1071946878650351652) (lf 68723570860077) (lf 68723570860077)) (lf 59930565189677) (lf 6420223628153316507676)) (node (node (lf 125906229436579) (lf 6051198665889813790732) (lf 125906229436579) (lf 125906229436579)) (node (lf 963883583311200390) (lf 1071978764487606360) (lf 963883583311200390) (lf 963883583311200390)) (lf 16980549845) (lf 7896161321232462676012)) (node (node (lf 11879686285) (lf 8707529813608332689422) (lf 11879686285) (lf 11879686285)) (lf 16376307922) (lf 116061638510497148122693696) (lf 9372081013107238862932)))) (node (node (node (node (lf 872488965) (lf 806241099449761800) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 8781442890692871716878) (lf 61026184060943) (lf 61026184060943)) (lf 66526426882073) (lf 3293453)) (node (node (lf 1220629) (lf 135805524607064) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 8707601877799440515098) (lf 1466535) (lf 1466535)) (lf 1099008067021611172) (lf 3162479)) (node (node (lf 12684861595) (lf 792708307113869320) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697948) (lf 1044931877553242160) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1144045712696983758) (lf 9371810766343270563868)) (node (node (lf 57727649128485) (lf 738667310608580620) (lf 57727649128485) (lf 57727649128485)) (lf 1925325) (lf 1121531563521933496) (lf 954858786031042606))) (node (node (node (lf 4764852231) (lf 98415686647820) (lf 4764852231) (lf 4764852231)) (node (lf 131404458745999) (lf 1071934784022446094) (lf 131404458745999) (lf 131404458745999)) (lf 14698569883) (lf 3227941)) (node (node (lf 7822230220957885309060) (lf 630578720528236552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 999883785980543002) (lf 12416622761) (lf 12416622761)) (lf 66527500754985) (lf 3178881)) (node (node (lf 14966841503) (lf 8707754990291166740488) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 999902477678215228) (lf 17114325151) (lf 17114325151)) (lf 2023669) (lf 8412490003615593103390)) (node (node (lf 128104984289417) (lf 8560136003903971360780) (lf 128104984289417) (lf 128104984289417)) (lf 7449731087) (lf 8389500989) (lf 1026926275673751616))) (node (node (node (lf 83572078723204) (lf 1153019921233346586) (lf 83572078723204) (lf 83572078723204)) (node (lf 864788446912544936) (lf 8560027921910960783380) (lf 864788446912544936) (lf 864788446912544936)) (lf 140202699612375) (lf 3547567)) (node (node (lf 10268893321) (lf 8781289765007005958152) (lf 10268893321) (lf 10268893321)) (node (lf 16845889723) (lf 9445525689442251440164) (lf 16845889723) (lf 16845889723)) (lf 136355080093864) (lf 8412670144302153367576)) (node (node (lf 1368227) (lf 9445795890026731372552) (lf 1368227) (lf 1368227)) (node (lf 17248559289) (lf 1153030364848652358) (lf 17248559289) (lf 17248559289)) (lf 8389599349) (lf 7822230229749414133804)) (node (node (lf 33538393350181) (lf 8781650055176219508748) (lf 33538393350181) (lf 33538393350181)) (lf 1835212) (lf 9408965512754617893054) (lf 8412724220483030745172))) (node (node (node (lf 81605370723245044522893318) (lf 1153018270221000752) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916265447573) (lf 8560181044298291658772) (lf 103916265447573) (lf 103916265447573)) (lf 1876069) (lf 3195229)) (node (node (lf 981886983952629915) (lf 8191047997842755108872) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738221912093) (lf 8707908128071660404772) (lf 35738221912093) (lf 35738221912093)) (lf 13429788193594314408036) (lf 6641602571436743295004)) (node (node (lf 6641602578041397330052) (lf 666609716570521612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 729159) (lf 1153049056546455640) (lf 729159) (lf 729159)) (lf 16443416757) (lf 9298113870836938735660)) (node (node (lf 15906218149) (lf 7305604285601620901902) (lf 15906218149) (lf 15906218149)) (lf 1761367) (lf 141304224751841) (lf 9150621013826612281444))))))
set_option maxRecDepth 524288 in
private def p19511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x762204c58b08112fc627685248d5700540c1462b8d5618aa318c6310d661982233c46708c6020c1f18bf08c1300bc030435386a60ab42cb860897cb04dc5f24c0788e2112a2ebc5d708c9301601980e7036a01921b4c3690ab9300e27683aa980305740bf4bff875e01d25fcc11d17f201d2327c6b50c9d2ff6236844e97f701045cb4bf9873a03f25fbc47507b52fd623483da976f07f45db46218caa18825f9c23b010919fe35a867e97e301242044bef801a020a5f6c23b17d713b42e54be98082020a5f3c4ed03b52f9621e80fc88cf162c2c3846697c70a7c2ac84ae97c3129c2914bdf8462021231bc6a50c6d2f760ae821a97b705740ed435f8d361a121a9c35306be0ab25ecc39b173b09cc138801c87932e74281418b86ca2e54156837906f6062c1e4801d07d2101a5ebc13902760ab234dc68f0d352f5606684069783161c19c8bc08bb7161c2ed4bd385320a540a046798cf20e5a2cec5850b390c4618880b48d77022c49245a18b0a168200dc58500350b36166801a8d731aec35c4bd1887204bc07846638d6a198a5e7c0f1179b2e8c30b466b8c421954335464b8d76192a32cc18f09610d1632c83449797122c2ae459b8b0a13542cd4bc9867a148a53bc579051d192608c8a768c2b1854324427b84d209ea5e3c5870b521762357c65b0d5b1abc3564bc58aea17225e1c26d057a0a32527c5510b8d18be0878a4e81b718bc06d46b78b0a15cc161859a8c8f1adc3234bc18b62176a317c62f0d5e196a316c55505590b4e11582ac851709b4145428f84da0a3a135c26b05a5173e27585cb82ba075224fc6a50c590a26136828888fb173c2a085ca882316142b78410832716240c9847d095d126624c8543093d20363e3880d0bce203a5dfc09901f92ee62fe83330bb52ede01b8b9a975f03a4377c1250ddb00d403a4217842e0ec401b80768dd31a5c332c6ab0cc90de61b283788967161416585a087fb12cc15285dc87f30fe42a283fc8dbb15042a983f68413082403b44b38b0e101c2a985d88397063c25941c7838e0a5c0e544118596167a207c4110dc61bb420786ee88430b342d04411882e1ba420886dc882f105c21086da974b065c23b84ae973f15bc2cc446181a2118419f84070aa6176a452c083010a018402f80d106760b245ca4793844e148a3c2c44f0ed318743b0c6a50d05139e27383aa8c8b038405a464188d218fe1d683da8c7b1a3c32042d785ae04d407d463b8cca10d435586810895188e273850e8c2708445cd461187820f62307c3c707b118360a583dc8c170044223401b8ada1672005c00b17060eb400d8b25086627641ec83c7011a2902219c011072308145cd401b80162e0c1d6839107b1002e00a800b003601a45208159878e0d0200dcb9f091200b445281590032004400d83c507ba0f641ce83af13b210cc33286690c22184c30d864100e205b4082810f022a09d45638a8f01fa051c05a4433878a002c5cf8489005a0054008836d07ea10cc5478b5f175e2dfc1c6894d09e7038402f401b8016004400d89d9088f07dc5cd401b8016006c1c8c3c1088d006e005801b002a0e441bc844796be10ce1c0838316fe09644a643958cc2199430686110cde186c34b839700e2111c282439180160054453847d032612bc12c894d011629041a0c2250109096600a801103a306fc030400b973e1224592800b0a5e2e141e281d083870b2c0e141d1973e00b44528159002a0f641d789d900ce2e940cd816b0c7e184430d8071011a043c5208ac701db04cc041400b964a002c5cf802d09122ee4452850109ca03b45c2416380c2017c077c2c9038903b61e28b25114a1e340e68015172e0f6452083af011a2762005cb9f005a12245dc84f102c6229423d8499093a15bc2be857501de138c2728b85078a2ebc5af800b0a0e03b4268801500220e0c5db40ed82b2137c291819b043a07440e6816b0ed21d8431e82f30c1e2d1c322831d06820962005c0ef09ca2e14278847b173e058c24c83c5175e2d7c27183950722122424e85750a8200b445281590032229c2798bbf033613440b5851f0a4618ec10e823903a208ec0e6860d0bb61dac52087930c16188c01f8371001601fc3c2812d01da117c5e040ef973e122423d84f102c612640168bb9114a056400c85010a5e2e141e284ed175e2d7c5df819b09a205ac291863b043a074411d860d1482182c311866f00d200fc1dc800b00fe0e5c096843301de2f060818ac6977f2ef45d289d8977b0ebc1ec4ba5974a2eee00a801100c12ee65cf88a502b2005400886970c2218fc0b5819b033a2ede030894c976b14bc2804bb387062d7a5d8c1b100c12ebe00d8015094e0de25d6c1b900c12eae1d68ba9878a0f625d2c09112992e863598622914b2e944ec8ba117060eb40ee801500222294453815f02ba2be40f581e1168e2c941ec83c714820d5c13182670446022c4a6805f03762e9e06f82ac974b07740088b9a97471acc31846258c661ad43124ba183ba00445d08b9b13b12e860f78b9f82ba2be25cec69b0d1e187a5cdc3af00ed2e6630d86ab0c7d2e5e1e3808487bf0e7c1d283d687bb0f741cc83de972b16240c782ac82f70ce42d882e282eb05d40bd801c9727065c25a4b91831e12ba5c7c0c9080d06ae0de81ab055905c60b8817900391b3e15882b70d9d) (ReplayFast.packedGroup 6 0x43c54e4c7181c200c4082886d10d633940a8810f02322a745728099026a04c466d8c2518e13396070803106a20d5c1ae8c8d184a025c63846ed99be04143764ce38dda268a66fccdf1346297c082811702162b9454e83af184201e403a8913041a003456c808f141603b61e380ec99c3080403c4cdf822a297a66ec1330b9d1bb61d786ec99b7039466cc27f0169335e1cf839d05b233560808cd38032076227ac4f506d92f7e1e38ca6973b026416c81008a2701045ef450d8a1a0e7c2894191803a2e740c882ac847f08fc668c13b010d333e0238688986713b46194c778282302e0268c768b47168c13c46af8af216ac6058295066a1354145432986520d1a15cc5f105721604357834697fb10d45fe4ccd8b560762665c4e30b6a1442657c66f0d2a140a104c03704112efe6578bbe99930ea42874cc7872e33163b0844a9987046c09b8bbe9983314c21a8cac997f0874043469d86c2099a321c6430d39320e2768c82997b078c2728cb7195532ee0fb822500ee02141cf8cb9802a075265bc69b0ced32d6016848906d917561e680470ba932ce15a8590996319d433e4caf866e0402656c761072d32ae2448bb4995303442054bb589ca2ed2653c0410681306e0d68c1a994b0eec33745d586ee17541bc4229810608a404242c185820a32651c15d03fe060a60ac233182908a619d822882ef05dc00e4ca18092012c1564c9f81ca309264ec03300bd30a60ae8c28993707540ec818d19330cd4120468987961a2264bc46d0895136e25384da84230ec41088078992b127c30e4c938c5618d205fc573017d32460978594991f0b140e2457f816a15fc05b4c31827a0f445f4458f8b1e30c2646c0b5016e15fc1454c8b812a041c2174c8982c2126a643c17f030612541464c8583f2143a641c23b03b53206338868a98ff11041708100817f0b0c2ce40b9817e003c05c4c7d89d607e40ea46b3887e15720d5c6b3046208f409d813917ae06ac1ae826498f704cc6204c63820e318a63cc3b1005e081403b4c77879a021263ac3f501492fce1e98bf298e701040a1813b027231c60d4805c88bf0f9c22f84068bbf177c3024c6f8266021a2d8c3390b62177a5e5c48f179517e62fc85c898db020c02482ac98d7302c2d585108c6f18dc1cb4c6988fe143a5d3c0e7174d314e21a8c5298cf0cd46054c5d98ba16ca625c02b18953196023805e8b67025408580f085c716cc17140cb855a032c067801c98c702540784c618b7214e428344f589ea114262fc3f5005613e427b84510d0630d262ec6311869316e009805e98b3155c24e4c5783ee307a62ac4a706e9314e235844c98a3011c00e4c4f8b7214e42814c49806e3122626cc2500b9312e28086e9186931260fe8072988f07dc0394c45844e0992621c2270a49310608d8bbe987f06fc1324c3d844a021a61dc4350cf11af60ad801c8c9b193435e4c39822a008c038469f82361a7a61bc01103a930d61fa836c985f037c0d4428180720a02614c1f30305304621b866e97e310dc5f1c09501e92f760198bdc97c306c41334bdd836201725eac35118512f460708c10979f0f2c5f048a58872165235ac0dd01c60ab2359c23107a6021a354c3a503a91a7e04c80b68d2712a40cc468f89da2f9c5ee81d68a33139410f85188d13129c1bc41a9835206ec156465f879a013404145d7808e0d94617446787a2119a2eac041114916560118bce8b270f145fb43cf879e175a217c06b17a10ff62c383fc882f10bc20b45818b02164a2c8c5810b21160e2c0859484f3160c2ea40f780d603da07ac06b01e903ce03580f281e301ac078426984d209e203fc06900fd01c603380708cab0f4c5f8464d8cbe1932329c6550ca5190e32a86428c73195431c46278caa189a338c6b50ce119b6349866c8c531a4c31446518d1e19421f0c6b307c119be359866e8cf71acc34f46758d661a2229ec6a90a790f8633d83e0872f19d41cb46738ce60e5a338c671072d19de33b83968cdf19bc1cb42cd8b0a0b3232cc5890cb12ee61f48bd48b370b2c2cd4ba58b0e2ee2230c58708c12e7e2c28b9e972716245d241cb8b12072a1bec36506f90dd61b283748bb3161c2ec46cf85721b3a2efc5870bbd167e2c2859e8b3316142cc45dd8b0e177204ec27301390a36136828c896316242584b918b122e4a5c7c589172112be2c484ae86f70d941bd437786ca0dda352c58b171d10162c58404881b162c20644078b16101a205c58b081508f61e9823c8a9f153c5f145cf878e2fa226ac1ff0b9d104626a84108d4701341e683408d1b1a8c352868c979f019c0838095179e01c2619c1f30b950a0615680e3050202d25e1c17f0afa2f0a618c5d3101d30be019815d003930b60dd81a9026a04c4156422984520ab2353c68f0d4d30ae2e9851897bf0f4c5ef4c2986ba30960218c24984f0d441178264984b01141564c2383ee01e2610c02f00e901960df806380c600340324c1f89da089c0ea4c1d8b7e113a0c4c1b7055906060c48011030108f6025823d0109306e0e082ac8c671ad43194bf184762fc225ac4e109be11dc25a46198d6a18620bdc26f02f51a0e34186a50ccd30662d785da982f16fc2814c15846e0ab2609c041182300c402e42e384de0cdc1714c0f802a2e5a210c585084130361d783da981709bc1714c0982ba)) (q (ReplayFast.packedGroup 6 0x193413c45218a4e0e942904a4d97fe0f1c5f74979813203ea35ec36500a21af2194c5dd17820ccc19042b7844e30ca06dc0d10281030606082b701b60ca2300ca4d021e25e2163c601058e006a67bc1b10305167e0a782668abf0cf42ee42b986560ae20b6cb9902d90436086811314a50ae62af82b88ae715cc161859e97f3170c28846738cca19ca03ac133023a2fe403a80130732020a67ac061019e306a679c19704811a3628d868d08a933c621084b300c5189e31386908c4b04bc21786250ea517de1a185bd0bed33be019827d036a05fa676c2ad182a0b540e94ceb85b203ea5cec121173933a6026801c99af09f40db817e8247048c66b8078860b0d0c1824ce7879a013432f8377025a0ffc22b4ce3808e018266fc2dd03a533261188c0a997f07ac038407783ee01da620c099188210fc2bf83f7016d1aae00686aa997700540c98378996700cc6144447805e111a63bc3c118e7011c1bc4b9b805e2e6a182c5bd060931c609a815098d70014078409b813604c407e4073825201ca631c28502fd31560fd85ca842b08542758774987b1254246855c986f051432f4c13873a33225f4c5bf09ca0d020adc039050a061400c827102b60a02189c31308f92f361d683d88d5307fc6044077844a2f3403b800d00221aa40424bcd844a0e641cf8c3719752bfe0fb83b109d601dc00881d503b2088c63542198762086403c4209875e0822506c20117351e8e0968cbe8eeb057416c81d88ecf1a0c22547638cd21a6c27f475f87c60344203475d873a0f5a3adc91300e11c0e1d78c208e03006400880ba8aef05740c3456b809a0f341bb456787963152207c5470a7e2f5c2e743038aee171a17fc2ff1416120c50642ff890a122452442fb880e103a17ac2ff06060bd43d142f185f60bac37f82e70e050bae17d82eb05e21d7207ac095004603d45e6807085f71c043ad82fb0ecd15962b2877f0ace1d7a2b2c56b0aca1d8a3b5caff0eea1d8c173876a95ff2bfc3b382f30eb92bfe17682fd0eb52bee5ad8383129105ee0bd852486e328cc0978ab6818f0dc45ac40c3818e030c00e4af3846a08e41564ae7892e07fc24d49a3819a00723fcc1f103de2b423abc757161a07ac56d475783ca07845734615934612244f1433786760cdc5f3453d8c2a14f20bcc17903891d4e01f83b900fd158e2b18cb2899b12ec26584cd0ead108e2c485870a3d10660278378882f00e405a4413812e02d2207c40f082e108c20c84130fc5108e3ec84230ff1105e2148417083e1f4a3a8ca3d16ea2a2c6488ac289931d4426484cd098a1d4a264c7510eb2132440047518996133c263875087ab0f141ea4a9d823e335a52fc1e90a5e140a489c76908991bb60238376819f033c062805e81df017c030818d01dd184e01786128d0f0f1c1eb45b38ba611621e4c3c307b50e46007807486830f24038401f87ba0e444d186871226022c505801f14be1bb42398afb15e610d43a383410cfa04b40998ba30b662a7256cc35704c51a1e2d08af315f6007c52f83911346008c56c8a0b086a0ef403386ed07e21d1c34086870cca18841b68071195a077423f84e309ee2bfc581c3ad0a1d2bb60a383dc95b30e444d1801f14be1bb461885cf19ba2bec0968a9d0872318c5d1867d0e8e2bca436c5bf08a121ae21b85b2876713ac0ec43918722244c1c58af2872300bc1d983908e8f0fbc62943b38766282c020802f075e173c03a86c98286017a1d9c4f1005e007c52f86ed00d20ebc5cd8075023a04a454e8ae5012a10dc2df81f715b20ecc36483d707860f1457d8b01085e139431b46c995ca11cc0a28475029a2bec581847d025e0d0c3a346798d0611421d9c3b3077a2bec329c47307ad0e461c88afe8c33194c343401f803e0bde1d786ee810318e4343401f9346020408d8127153a007c505808b122600c407082f715f6168623983dc85ef022c4898ae50dda017c0238aed15e60ef4097843708d6100422b868b0c3219fc319844f085e03cc00082f700e1007e4d1801f15b20244489803101c21b2200fc9a3078e020408d812710da21ac2d08913003e30f41e38a9d13461bb40968145027a04ec09c8afb044a021463b801515da0ed433c8b0107b60e7c292817b17cd19e633c84e309ca07540fc8afe8cf310dc0338c110cf2185c31c807101e6077416881d28b4300c463985ce810321b443580810b4204cc09a8131141602340458ad9122606a4396c0e100c51686436886b0b410206436886b010216861a08a0b011a022c56c891301c233940a84341878e2fa404389130122089456c408190da21ac2d08a0b078e04e40408341010a1cb456c8091122603846098c7102ad1cb611480e306ba055a1a0c13b10da21ac020804b12262f5c35a809102ae0d7456c4081878e21b4435814702921cb4489809115b20d04009800d0102012c05a8bd7057e0992396c0310d93010402f45a18dda21b4435807b011a022c56c891319ca00c4070815708e611d457d8af319be050414a85a100be011c576840b08021b24218872c99bf00c4067805e98e306341628bd68ddb337c638891319c62b6437689a30116282c1e38ce7020a21b443581330106021c08c804b045a2b9435a835702a1338e638891319be04140488ce298e3337c0828ce319be31c456c808d14160f1c5f4813319cf) (q (ReplayFast.packedGroup 6 0x22c48b881d1afa24641d384e5077e16e468e8cc6812f0d5c04b859f04ce06cc467838b140d025e04b8a0a95d306c46594287806606c4574817f04da0a1c6b88033036235926c7c5b910953616334869b0b7204546c24d8d81ae02aa0d1c1a31b17088412f4bd597aa2f72426c5770aea171a425c4e50a5a13fa0d7c4e50a5613fa04bc84b109a28a40ae8d33024e0a1444481af03461ad404b82ac8a43161c2904d898912361e241801e98c707bc00f43a7973a0e9c6314d8598be13fa6c1c5b90b7e0da26c0c26d04de0c6a6bfc3a3073a0f626bec3ed121d0b4e1e281bf07ba018c5d480df01ce053c1cf8c3f08460b4c2a3859d08ed35ee0f9859e850302641404d738a5a13946b94d7986ae35826bbc667072633126bac0e100c935ce2dd8113068134d62968d349ac70d5c6b146078b0a161c3034d718a96125a6b2ccef1ac90b4e61382d29ac3089c6b04d6f89ca0efc1ca4d6d8802115a302c5d10c090e5603383949ad716fc6944d698d66040a109c1370425359e23a83dc9acb2e9c6264d63840e099a5f4c11917d135860fa826288ef138426f84770939357e24485049abb0f2c2538c329ab7009c08a83f5189613d461c493b928a0dfc49d4d5987da253227ac3930c3a1d8430d866509e9355e1bf838116f935564ac83891295354e6678adc82b7049c0ad486d96f6121457a463387ea10d4436453d822a16e41a042698a7a09a207bcb2710ee306a002c0050c6603da6a8c1e115dd330e099821288cf0af41564073886e119a01bc03700e501d666180749a9f0eec68940d981b2042c05242138eea0b6408f83a901fd0206109808110d535361af8506998700340078133023a330a6a5c083002602d415e8150842710dc1fa810b089901ce109807283cf079c2df85069a93306c5d380629a8f16fc088844e9a8b0c8c0e7831e80bb00cc073805c9a870cc41b14d418dd2141269fc4e50ca534f627283b70cdd34ee27283b70ce134e60f385bf0c850df6256837c9a6f18cc0794d3589ca140a294c3d30b0e162411d84ed0a51105e13682710a8e156424b8184812f025c20b41a5836a069415640c5818a0ab2699c15d03f629ea698c1fb17d9348e00c817e8aef07ec2bb4caf879a348a60bc1e7182d190e272852f195d06262df8cc682d7069c0c4402d805a12244e1864302d534be34d8504824708040914d1380d6344a696c2d90641140624481e30a0105f611d8c0a82ef05f40bb4d29804e043c6948d2b8ed201c2694c437021e113a693c285024e0d5c1914229809608a2692c04d0cbe04e41144d238b12162c690c04d06f9347e1f183f69a3b10dc21a88fe9a371a942ad8ba69a330d740de82669a2f0fd41f68852990b13ac6424d158b120df2689c4390cdd3446139826f020101760da805c9a1f19d422a41218132048401c828501791ace22086b298cf076463381d48aef00e4142857687a30f4409e80869a1b09f40c04d0b8afa0a2a684c5410aa2126a636cbd718d9341e2c580d10559322627581d90bfe3222615c3bb185531761e38bcc9883046c6204be983e22fa2233c02b18b90ca632f846685eb2f1c19442eb85ea0baa648c439192103d608380f498bf0e4c62f45198a5e14625fbc3af17ed1fe60f487f899b700c466d4c35805630d20c1c1ff030534161e08c0c8eeb07ec3ba4bf1875e01e2357c30d0d5d08fe1e9823e8d53042c5f845ff89d61aa2166c5ff05992ee62c58bb88b3715bc2cd4d0386ae099a680c0470c4933fe1e184730c7d145e297851699fb00ec2794cfb81c233de0dc806288af10d422b4cf587822f32655c67508b131c602384f298c7026416b835702362e7416c81f5075225e40ec831b03ae04c400a801104fe0642617c46d0b6528b601c8a2c97930fac34f4bb183ba167a5a9c57d092d2d461138262968f00c427980e1023624dc5ea8c708d3f00c4070869e961f2f2428f4ae9806633da2cfc065037e167c1ee4ab188ee13445c74a7b8072318a516c2850d7a1ad420b49c383c632aa16bc11f05ad24de49b805f185e018249bc04500862e9c0d480628a4f04dc293488983ea0b5411181d28a4f10f408f80fc86d30da42938b5089e700c4279462580662ec21b4c62513862cf4587836919f9221e1f88cb486d318944e18a2d14f6008c5a38cff06d224dc444888700820f1c2e78bfb179a0cec5a98cf500662ba424483f119f60db2516c369126e22244438031156228b402085cf17f60cec67a4ab18c4a270c59e8ab0975b00cc5d64cff967a2c3c31289c306d224dc0ee81e903c22d4c5748183806606e40ae8491030533f60468a2c967b2cf431289c306d224dc01381bf008e0f040308bcd006600c45a98ae914f612240f78c3519f719ac61c4b3d968e0dfc59e4cf987820dda312cb4706d224dc312838916a1330e07e83a3010532961f68c5286d30e2c5a3432d82660894196436786ce0da22ccc5710b3130ce2768792984710d41da866e97df10f46614b55886a1142171c4eb03a903e607c82e2969b0ebc6114ab1811a2c3a364c14700bd194e21a8ca48c9b0f0c3294625805e1934312805e8c9b18343814625808e2cf401787030c9a28b41d78ba916aa041417b811d14f62ac404a83dd029611cc0328b4d161e087c312464d80821b242e7452787122d1a196c3c7010d09e619685a704d6) (ReplayFast.packedGroup 6 0x3392199c4230665137616c85110b8a3222254c099093f046c05a443f982610fc5e544678a9a0fda1e8c4eb01721abc0ec801907a10fce1df8439025e16ca1e8c011016d0d760188061193e018a0c2c0bf0b3a15bc0c24333855a08ac13283330a490c3e0df8ce2845708ac187434d8b12161426f431384da09c40bf425f84460d3412f430f845e0ab20c4cccf140903561368466812f025c0c48bfb012e062460580d51ace09ea06ac09701aa0c3c118851306250c3e04b83c7194e0c3c04b4351820a0d02189cc0b08890a0608d82808313089404b40d58bc2025c0c480d5061f0f7423986a3040e0fc4169894b07062d72169c38b05630dfc4a0420792760e2c1c18b5681ab0f1c06a839f1751035611883d1047e108c06a85248313173c576806481ab06ac2aa85da812f359c04b80d503120f742398207187204541a2861d09061d845bf87471711081e10382b107120e045478c7116bd0ac61038b7f152a0dfc279804716d9081e1038389071a2532103c95b07162dfa0c4c0d5012e359c27883dd1afe11a42398189078a2ea41cf842310ba09ec2cf82d30362189403282070066309c009814702962cf449b80fd0b7e34a442f427b84f625341bf894284f70e2c5d9418987ba11cc23480d51ace019c13d82b1036635ec6b1896111c235644aa8b3d09ca0efc21a81888563359c04b80d507ba11cc13d80270562167c0328d75037e039c0a583f9061e0c4c1a28a61151e27ec1f68cb51ade2a5a1a2cc390cd630d2189c47f09120dac27d84e114c2006c08a8728861f009c1878d5b152e2fa40fa8368861f12241b58a61022a1c92158c06712c235644aa891909ca32d4329866084f70e2c0458a4081ab0d4415b8351078a2ea41cf842307ba11cc23480d5012e359c1218d890b7234a413d8535003e0ac418783ed07ea22645608b4715110c3e2548cb51aee1412158c2b11aca251a158c38b07da253c31d8cb484f713c424c878d1ab6141c40184a908fa0c4c18b830f07e60b943df87a70f5e0ac413d83270c8e0d121a8c0d506ba0d4424f852d0a6a355c6aa8d0116d5127e04b80d506ba0d44013849f0362340403180e10a06137424183811ab629f226ecb7d09ba2a22281c02707120dfc5b58a7f09bb139429e449f8b72009c6aa869709ca14f41a0810f093e0e244758bef11f9127e4778bef12011116222849f07120e0449c449f888a251c1bf893c888b0e341c5838316b10d7606a80971ace13c424c835d07ba11a423985b91a521a5c67884450a5a14d46ab84dd115a2dac4578b7d159e0f04023837707da2d1c1fe83f90fd617a43f3444581aa0f742398d67012e16e42788499088a139426e878d100607d423e44458b72009c03383410a061a5425483ed088a127c33783bf077a2dda34bcd5507e2253c1c4894489eb07d46c544dd8912120c58044a9804e1a5c3328cb51b0e0db21aec0d506a30e346b840d581aa0adc1ee80d50366358c2398469012e35ec26e84f481ab0f742398d6709e2212c42d83c517520b4c1cf842310ba16e449884891af211f41138c330a4a12a45e08be70032005413887c306a20d740a78149174a0ab42a9840501a91f0e62284d109a6200c3e185f5100d24c6487837f1219217625385670832147c58784070aa6176a42dc84b07ba11cc2348d7f012e009c4ac85b91a5213d42cf80651aea06fc06f80e7029e051c0a58265044608840e780ff10b61394498485b90b6217415649318b7214b45f4853d0c5e0d0227ac5b9004e019c4988b511296254c49a83ed077a10d408c8cc709ea01c25a8c0270a5a2fa41f8892e92b3212c4ac4ae58ece32d253bc5d30fe125661ab83dd08e611a46bf809703ea34642cf89310b7234a44ac82d9173a047c514c32114ee0c6a4acc9051a4e23fa498c8df07e22362425c38b0706212c6ae808b145d21361de866e90970f7423984dd8716022c24fca3f14720fc61dd884a858316e469a42878cce127c05541a3893a137204bc1dd03de07c404b838903460adc1608ae08347068c04b84b703ba13c40ae83f1006606c43128ae9180a05fc03180450afa03841468889050d0fc60d18097071a0e2424181f103ba359c278894b125a2534295884d11d6361461a41a3812e0e041c6838903de359c0d1890e835f005449841a389062bdc57c8aeb008e13cc2dc8a5b035e1ba461a409783e207bc0ee809703460fc2498c01100bd0fc615b801e83470b040d1859f056e242a0d1c053056e068a160c35716a1025e0f881ef03ba025c1f88ae502ba2564498803303622ba4031817f01c215f41604959811628a21f8c1f11ace0da40ee859f07ba11cc1f8838b126a234c693892e87e328945a28d27167d068e485838b15c1025e6be8357012e32cc63181dd06ae359c278806702ba068c444828712b2256c46d88ef128e13941df83f10b7211c44258cc7129e10dc10989009afb0d5c6598d71871635960458a3a996707bc0ee8d670b3e0f741338473036632cc48888cf122e2464693c3bd109532ce1c5808b140d0e5e1cb8c8b8ec2114231bc067087218dc6454a0b808e0dea425c5b909ca019c23684350ca6331c34a836b109520762a985c6812f07c40f781dd1ace13c404b881d003e2136693812706ae0a1418d85ab109920761ab81ef03ba359c0338d7507ba099c23484730366)))) (q (q (ReplayFast.packedGroup 6 0xaec1c787cb0bde1f4215dc3f9055e1ee43da83f9055e1b543d9843109f62e0a157c425063909e61fc87c70f6e1f3c3e686d70bca159207bc06307f2065c2c4824105be145428e849919e2071414c82af01ee0aec3e387cf0f561f342f2827885770aec195838f8bd2178c3e4432b84f212bc26587a885771f2c3e887bb0bde0aea07bc3f900a603dc19580c10bea0c9e2f888108183030419383470cb6195c356864b04d614ec2d285810dea10a43fb40c18da61d1421880c086570cac2f58347071e09e432b86b90b46095c3d840f799e2018c1fc80f70986112413c85698f5a1b442b2c4270639130e40784c5101103de07b84af04ae2032257ca9513ca2e243918b7e889317b440640f781ee2c7c4d9872314d504060a881010d2e0ff619d8d068447002c63b81970b120e64023837718e20eb41d780e70c1a0f7423a8473029e346c35283350a8a154c14785c7063e088c10d438f936e2a9c5388a2119222cb218ec3f5151d0b161fa8a668017002c16282a5052a0cc419d83350c1a05561cc804706ee31c41d683af073a017c0aa800f08ea11cc0818407025615142a9828f06390b16005871718e20fe41cc804706ee31dc1b783ad00a6183403183dd08ea053423982df093233c41628289060314741fe42df832e06fc2538240858b0b143be836b0f1d0b16162877b06d61e32162c1bb05761b2c21884cb16fd0aee265842516fd0a263c087970d9a1e443cd80db857615a406d41678f2e1e743c8879b0986059a077c2a10ab6101a005c71718ee065c2c48399008e0ddc638836f073e014c077800b025a0a2412e8ba704de09c40ec425d808e018c0a8825d058a090434481c48573018c0a8825d056b0b146a1428987f20eb414a8331067a0cd4113828902a60544174847508e61a941b4847d0a8a15942ce81a903761d943c0879b056a036a0ddc5e90bda1dca0d4c7710f2a179c3cb40ef873a03bc19d833501fd03be1ce8d1101361c5c63883f918ee065c2c4836f075a014c1568ba7055e018c16282cb03760afc0ab824108ea147454e847d0aca06a4077870708921e520d4c7050d961db43be877f0f0210c418082b881df036c38484490f31036e2658425071e160c33686b080171c5c63883f90732011c1bb83ad073e03bc0d4800b0d1212641ee8473044e036c39e836b0e7d089e14a834f066a28a2005cc77032e090414e834f05aa002c0ec41a998ee065c2c4804706ee167c1ab8d81044e32ec4448ba700c606a40a84227845e0f745d3847301b60542077c71718e20fe463b839f01de167c0cb839f0732089c65d84af0aa2319a077cc77032e162402381d301de0cc41208ba70d12323c03140ef98ee074c0cb8589008e002c63381d905be09045d3868900c605440ab81c508e62f4a005cc77032e16240238011035e03bc0308ba709a60cec3a18d670e7a1d0439d85f5084a002a38bcc77032e16241cc804706ee30c42e786c70272101c2ab855b174e018c60d823b095d18be013862e8c2b1c5c30a462f8c5e01c238bc483090a269229fc78b097a1e3a286c0311881119e381802f008e052c02f43e38106021c00681950d6a352c63642f9808e0de4558806085e313942978c1682cf16d4178879b0b321adc2598421173e1e043b2874b0d9a1e44213816685e317bc5bf842b0836109421887890f0e1e0436683e308e61a920b3c47f02ce13ec0c0850d15e90bbe29f846685d7156c2a383f685d30bc417582ef0e220ba438942ef85f20bbc38b418780720a140c34843907e11ac42148ef811a024446648af85d61bfe4bd810b13151b1e042833b0105169e2d3826a81431b1c38286ff017202844f843e987ea0fe438243cd879a34921e4c3af079103361f480cd013922b62b8859c862707cc189431d8b8e0c7242fc04d079a0de224fc031093d03ee13782730266046c07d449f84da09cc070849e817b151c2ad826d04e60fdc05e46458062191210cc1290431216e138827306ca33a2403c26f04da0834403484b823a3082403c3570635200e13782730266047c07d47c384e209bc64143b3840609c413783b283a70a7c14e827104de074c0ec84ed04811ebe1c984508f4f09c413781f907650c4e0d883128e3b09c4139836518a115f638e82f30e2d124e2be89a085070a0c2498180858f06cc24882c68c5f18bc30d4727878e2ef2391c11518721da43a3445b876e174c237840108b51a460128cbe8c7318e434841a981a206a2064c0c9081505b6089827702da01c2380c70113920e244e2470187020dfc4e946af844a31f2189c033062518be332836c8afb174c4d4410d823218ba083c10d020e2aaa2bdc49b0afa15ec380462d96f60dfc5b441a38b0a162429f854b034515262a4862c8d2f0b245e981508cd715ec1fb85570935194e0d8803302ba2f0c57444bf8df61c8c25f87268c8f0fb4545463b83621aac0c08bdd04ea3632312c22319bd143e54e84dd0a1d188e08f8d2c8bc3011c67c450b837e0eb43088bcd17560f7403183a50a16122c2478d6701ce053c2ce85e1187d142e1d6850b059a13822f0cb9109bd17165238ccf146113a60c881950559137627584dc89b3333463342c78a1a143c311826704c213a41638b9109b116ce04c811b020115be0fc85108a27009c08c8d2b0a0f16f45fe4505875a3212281c0e117aa) (ReplayFast.packedGroup 6 0x1b0c3bd844b198e13dc3408665186905d609583af07ba11d405089d9075a275406389af0b7211cc4e8800b138a0e7c10e8105029605145fe81af0b9e1a1433e896d0ca22e840348753184604bc0ec898f05a2046c54e897f1376317c182412b875e0f7423a80a113b20eb44ea80c7135e14e4005847302ea041c095870082eb27544ec85b907f225fc13c83f50fde07ec23e412b8296018c0dc838f04f1031e1d783dd0142002c380859f00ca052c1d780a107ba11cc1d68475020e07cc13c40a187ba11cc00583ad073a14ec0508bdf012e14745ba825b086a018c18a80e10296051c07e8750814314ec1ee847308d20eb405080c7020e04ac5ba8a8b086a05061fa8115122630e2095c0a1018e041c29d802707ba11cc23a846900160eb41d783990256173c02086c70272033c0a381490066018c10d818d039e08ec29f81bb02820c7c191817503820554033834504d505d60c68179064e006c26b414184da0afc5eb410781c213cc01880bd020e018c00980b7067602d417782bf184904ae0958b25163a299c2dc8435089104ae146811518720c7430f869b0ac1041e1ee847501c213cc01881510572004c18840c78a76009c1ee847308ea11a41d68105028a01c42e7861f0c3a1a6c3b081750a7e158418e844f024e046c2dc8140814314ec1ee847308ea0eb40508b8316ea144c21a8b43018e0514093811f0b9e1d42063c3ad07ba11d45c1853b08e62dd42898b43113a227c06380e109e600c40098045008602dc66d82ad0dba0c0c19883350641031e1f48a8a814314ec1ee847508d20e740508063062a03840a5814701fa173c063808d148228042dc8d28818f0fe41628a67022a1c12050c53b07ba11cc23a8469075e14fc050808d018e337402084f30256050429c8707020e04320a0c3691ad62b1a067c5cf00821b22063ca411472144c51240a1831a14fc29d83dd08e611d4005839f07322a7406381d3019e05040a68331029e0d5412081af08460764612830909e60fe404689f1022a02820a0c18d0aae050415781b90382158c0ec81af029628a22b1c2d51782147c120414182820abe0468376828306e426984d1055e12245788a5b1532324450340cf818e2a740c6853b07ba11cc23a839f07320cec0a28147029205045e98241035e010c06781d909e600cc5e081c50a3e134c26882af0912296c1f4c11507d10abe1fc878f0ef21e343b785f5055d031e0c6853b07ba11cc23a800b075a0ebc1cc85cf00821b1c09c823b028a051c0a48ca900be360401981bb17ae306c165849902aa072c0634561872610d46278b78863b01c430e8761089a113c2dc831c8aaf038409381508a7f14ec1ee847308ea11a41ce8b25163a10d42dc85131a5211245838aa3173a299a29dc00b075a0e7c0ee851d0a7e07a40f781f110ea21cc56a853b160d14fe0ee889f113a2c840f281e116862bd429dc15d03b200cc60282d5184a017c030818d174d14762cf80970655112608a8785187110ae224841b0855130e39287ed029610c4370444989e6010c20580e1085610c4375442b81c213cc3798043083a102c3fd442982321a42212c1f504cd105629b87e4871f049c10d4377945e0e0451d434783d23242195cb5b07022dea193cb91032e15641564325812e0e24316425d84ba105421587d8864715d4527849c862b003c009806086031fe43ab42e983d22292135ca8714fa296c545826b15190b7e0468ad4851b02344f8427993a227644bf89d5133e10d423685b907ea2b92135c3b7086a32f212ec7d308361f8a111c489068906ee451889f1082229c1f8889682eb2c840468a3c818f1e0c29f80c70f1505566c4886c8017002c1ee40f78482036e19a81d88017002c38b8c77032e16241cc804706ee31c41d683af073a11d4239817500be00cc06d814d066203da06dcc770732011c1bb847508e60c041ce83af075a31c42c48197001605d402f803300c61c5c1fc836f00a6055416f849919e2036c0dd822309960abc26387e484470fe4111826a81b712641fc80db04ba09ac2f687b706d61f02135c7ed06d6200212ec3f910120dac3fa40db81b617ac2fa880506d61fc206dc0db0bd21ed41b587be81b71f143e586d901b61eea111c3f9098a1f9c2b286f08377007c4f281ef1719062e15d81a910190556023805f0066002c0ee82a5052a0cec19a815502a105d65dc81dd01ce052c0a781471a361a9407e833d066a15142a9859d0b8e0c8414682e906d205cc0c581a902ea1c7a0d4c2bb064d062e0ee873302eb01bc457417382ce203415d838e82cf17a42f685e50f99002e63b85890732011c1bb83ad0736002c5d68033180a017c0308bd901be062c198833d066a0f7423a814b08e633c45dc86a502e205d400e85450aa605cc2e3832305d2059c1b481bb035104062ab86a48017002c1ee40c186760902005c00b075e0eb4111806304b6086c38b8c77032e0e64023837718e20e7423a847301820d3c0a680f782920972060c0ef00c6096c10d82e5039e011c02f800f07f2065c02981010632047c18a814501ee0a54192833d047205e455884b709a609e436780c104d6203422483278be6204a135c3470cae192c19385a704d61694409432787f215a2060c2bb01820d1c32d86570d5a192c2b185910b4e15843d242bb8bea17ac193427984f2)) (q (ReplayFast.packedGroup 6 0x10f4232864d075a2ccc109862f090612245978adf175a30140098c250672040a109cb33025607bc1b4821315bd0a0e0c683fc84f309b415f82ac84d70d2c148834884bf16f42dc80f884b705cc40682bb0f9506860ce81a1003d05ce2e88172849b07d412f4235995e0f32113c85b0ba908461df8518839f04a440341cd875e2ea20e2c099177d06460db828282f315c468f4175824e28b2092c3bb0d19041e08e8bfe81ff0f045de40f981fe2c340838a2b01f2023c49940f9820e28ac07f8b0d01f20ebc0ba40f9968604941eb83c101f105d604689c0824b2d0c07f8b0d020e28ac04689c108ce03e2083c8851106041c092893317f6173c005813b02721a1c60d814700c504961c58b42820f2d0c1c48b4e81ff2d0c07f838b126503fe5a180ff07122d3c0df83dd00c6053c005826481ff18445a180f986fe2cea01ac125006a311a07bc4730791033e1e9823d047e31b2063c67519cd028627283bb0a2d016e0dc8ce280b3139465b8bb48037016451380a1125e173c096804100360f1c1eb846919ba13cc556808114e9016602d808d137a023c4978703018e052c6828058818f016c04689bd011e24bc017805f008e0162059c4e514bd006e02d83af137a0244497800b17f6006a02dcb0900b626f40598b490422047457f40b380b626f417b8a7507ea02cc513806904122b8c1d78cb50cc207dc3058079183e04745a58aad077e139460840b397be24bc050c38b167d016e59f809716922f341e0837f166d016659b837f167d006e0468a26802f0b442ff4011878e2fcc276823b002a005c1d5808701f22f9a005c3ad00160f7423980a1020e02cc0088325012e167c1bf81dd00dd004605983f9020e02841ee847308ea002c1d683af0732004466e85cf00821b1c09c80cf025a051c0198063031a0dfc00d805907da0e24063805b162a21bc4388c1a80b7016c29c806e818f1b8421887ec80df2d8c3918a8080b707a46a84059957a2a1458d8b7105d22d9a00dc2cb081e1672008c3f9073e0e741cd8399002201bc02c801b052a0b2c05f837f00b502fe0078c5a803706341fc801b054a010c120805f001e00cc0e2837f017e016e1f6805a817f134c2ce851f0a82176a02dc05b017e10c420e87ed0fb232a420281030a8a154c07b85c70bb61fcc2f287f4817f1b84371841b0db632a420281030a8a154c07b85c70bde1b9202dcbc105b203dc02d84310dc217a4373405b8fda1fd42f280c706161fca00dc1af031a006c198824101fe108c57981dd03f60dfc431888f0446214200dc18d00b6047c0c68179035e0fe405f801b07da0dfc07b816782ce05d43dd85f30fed05d62f285ed0f71059e3f787b50bce1fc205fc18d02f2102c05f80ff831a07640e982d5172a158a05fc31902ce05d202dc1510676064202cc18d01be039c0a5814f028e016402d8191066a03fc05f81a583f6302205fc335044e073400e809d0a8a154c2e3828f063d01be1fc839d00c60c5406f80e70296053c0a380fd00de069416680bf1a8906961fc81cf032e137c24c84c9003e18b40f784af046a0fb42af81a4839f0fe41cf839902f20644153822703ba08e41f684b50932069426484ae834b0e243168d890fca031c3f541918a9209042118af304da09bc2a385c7063d01be03180e701be2eec019818500c201140ba806f02f30cf42a485da82eb0dfc07bcabd150a2c6c51b8b71068e2d9a037c3ed03f6053c0a580f7018e1dec03784c281ef1e04037872a818f17a42f687b680230fe400880631776039c0a780c901ee031c019818502f1031e10d830107da1dec3c0876d0bda031a07bc0e701be161c19e85dd0bb615545794011831a00442c3833d1782176c2aa8ba7035e05d40ec8043193a086a008c2b5031a014c0088299054a010c06f824100be06bc28f803301ee086c0e2830109a211f41bf80c702e60a22008c2b508fa102c0d28019002a00440d780e70296051c07e837f02f2161421080bf032206e419a821b06020fb43b58705021e2aa20d2c40b056a03dc0bcc47d02ce031a07bc18d19e2134c0dc851f043603da0b3c17302f1031e1bf8a8506d22d9c09587228167041c05083dd08e611d4234800b075a0ebc1cf80e109e600c40d780630026010c063840b085602cc0a68127023611f41bf81a502ea059c1b48b71157a16fc0958d2882cf059c0bc41a59aea0c920bcc18b0f9e106c3de41758b0e0cf45e085db03b215540d2821a8167004c01880e1016a02dc15f80b2825707c40f28b32820f02841ee847308ea002c1d683af025605e4070810700c6049c12d8175043505e623483ed06fe1c044e789c7139625f42dc843508961a043328887186a267423f8033180a06e45dd818509c104ae05083dd08ea002c1d683af02560fe41f681cf06fe1c044d689cb02f21dec0f1824d133a06e43a741cf8b3e1c020ddc14f00c504ae00583af073e03842798031035e018c009812b057e02cc34f80b7024e05d4145854118cd05e64d689cf0a72272a0bac1b90e0102ce13680e105de02cc0dd412b8062038405d80b50dba049c08d8c66818f02fc16588ad017502861ee847308ea11a400583ad075e028441f8841138a27544ec89d10b720ed421a80c7135e14e4095817502f20384279803100c6004c05a82bf03773094198833b02a105e61fc897f07ea) (q (ReplayFast.packedGroup 6 0x5e24882c9130211fc00b8993051e0b842ff4017802e0fa2147c491108e211461e849506ce11fc1648981137e123457384eb051e276c1d683e0851f045c1fa843503b616d414742c98922274c01c870107160be4461421b875a11d434341db8cf230d20eac23909da076c0ea82d50435031616480c4869304541a443f782ba07ec67743e587ca0fda215c11508550226650808888770234598432988da0c8a09ec13d012e113c481413d91ee0454471811911f2359c483844f120610ec29c88fd07da11c421e83d9073a114423987e111de04f4194445191fe0f3423f84890aee23d2227c3ad11fa10f41ec40c5831a031221ec3c106fe23ea21dc1e9012e23da218c1fb17d510ae0878a5285f32eac1e082f8865f0cbc1988be684eb09d4001441f8cce1d84334869b022e16fc228839309fd107621a85b9192d105e0af823305c50a8e15182950391103e2e98c2b0a360e4c250845507fe282a206c4350776331a205c3f5089a19f4340866f0cca138c6348c34881319fc3388ccb089d095621a82548043025401042af8b7235341574035806a26ec2048404806b2d341d780350c9a006a01ac105006a29cc20480f904122b842448c350cce1d841578d6706d1095e308825688130eb42048611166910261c08b410706142c4964405812e03e21fec1f904cd0fee26c851087d31aa43188c3485b713bc16d81a487c30f0c21d83aa858f0eb424782c70a210f5602884ad06f1016e019805a879b10d463085b908da331434c43c98c16315a112c6af044a303a163c5c10ab9095e10582c684ab01a4426425184ae0954128871a84af1bf412b86f881970cec06540c586760312069c0d313450e661488bc70a210df61be8045008635221bec05f00c206b45d341cf839e0c4c1ea882f071622720e7c1d306fa0ebc30882a1062615642a384f10412127401a82930ab62ebc1fd83af041200d407b81cf0542156c20484f10aaa151c14e8d170b9a0e641e683c908ea0d842c985de8793151c149859d1b061fa43f98489083e219a1ccc4f10aaa151c68b85cd0dbe1b8427d86e486fb0c4c0e98097102a0e2c41f4313873214540e985590a8e0c4c1be849b0a9e31dc3d3844707920fa46c483e087d30e0444743e18a561ff4251809710750f261e488aa86fb0c4c0e987a706f90c4e18981d286fb151c0e981bf08ee0f7423a837c87ab1e9c0e943998b420e621e9c83f06fe20ea1e6c7d50fb613ec3eb439983a603bc2f083991752002c1e643998732224a1e6cba9073e0f141ee85590aaa0a7429185250bb617f413280ef037e1bb432c439986fe22820e9c1d310c20e6440f80330e3a15542a3829d0526156c150886f07ba11d423980f50bb6167443b840d10e60fdc20083ed0fae1f742f487d884e30a7c14981c9082d074e13883c7079a01040e981dd18ba2ef443c83d9107212245ec8031068a213a138c3d5053e0a7412083d304e209bc0ed83a507b10f561e6827104de2f9c0058ba8831705cc0c587d087a709c4137839f03b50f36439838b103d074e137827103b20e7c30781d28793025c4224399871621ca1c7c12919c10df62a382930b3909ce13682730c890dce45c811511cd0d962f28736850f00ac61a83f5050d0d2e4db85b913690d260858988868f0454134422383de088a19cc9af064f0dfc4d64323825e020218ec3bd0c6d0c660dc86ab175908a6155822886230fb41fa8a528617043c0858986857711c423589e081d3014c07442b985720aea184c05107960df215fc2cd0bde178c399410d857e045408642bf857e1bfa182c14f07b90bce2c285870c050b3639887350bd21ce2165c2cb099a12f426787548597133440584c10eb10ae625c82b8857f0afc08b811112e90afe089810c85770aec3fe84cb0ffd0aee25e84bb10010ae626284c710150ace1d1875c854f023c4d841778116248206cc1771a15008601083ef01b1089e113891b07162c1a113c5a1054e0ae44d583c1044e0aca153c2a716090ae6583837f01fe2c1215ac0e10a190ace5e680f8855f16e45fe42a786fe2c1a113c01b086a019c0238c7114c60fd408a826915a22eb40198b0b044e120c1538a13068a19841de8c5f0cdd0a9e2418381186a2c146388a62854b0f1c31f42918b5a1762134c48904d10a3e1d68510851b0634120416f87a6139a0b4c4eb03ad000e0b7800302d10a2e645869885130d941e083aa84272ee400e837301a6102a07acb2504262c6c07a8a7118e20e2c494412b90d618e422b40f580560fd41448b2d01ea26dc095802f0e0604140838129154e0da404a828b0c6a2e8c315867d015218cc13b8b33042e2b7a145c09510d610bc09685cf14410a2607b8288826f0eb41ea40f580da03d409b4289936e03d607a864c826f04dc592426983de18ba09bc38907162cbc4948b2d026e2b7c0dc803319c62c6c109c37f164904de4db8b2506fe1c8c58d81ef07822f345994103891201ca07ac11507ea03d45538103025724a41c58b2481eb0fd41d68b3308e60454011839f10fe21ec21b809501ea077409581ef06d22b7c0d285cb05a2002c5f189290c6a18ac02a80a481eb025421b83f5022a008c1ce8399187218bc07a85950c2e186c30e848709121204096862b0ec2118c05280a908a20ffc17982b30b6e0f84134410388e60f0c43e8881026e) (ReplayFast.packedGroup 6 0xfe40148d67037e16841ee8d7f00ca0c5413e814f028e30fc07e800b0c220dfc13140298486278c4c084990c2a00a425e836d137e19a404983570d3618a43d98d8f0cba09aa079c0f319ea139a079c0f3071622da079c2c11aea31c4079801e858326944bb83ef0712007c2cf8d670b4207744d489a105820d7c20e40f3870a267203fcba1174601fc20980f2882319cc65a428f87120dfc58a41138d6e166405c400182260a3c64a800086f702344734331811a2422182c0970c590b3e0f88070857b230446185150732060416788c884c315cc2088c0083e7090c18981b1006607cc1bd8c0104ce09842a582bd060a0cc462642639396273c4c68263138d04060808b8e8a0309f41ee44818a5e120227fc4f5117e13ee1c189c489eb0e2c277c37f117913a61bf89ca89cf0dfc4ce44e186fe271a26ec91f09b30dfc48e436b8716230a1b0c389071a22fa167c5310b1d098e1df846f084d08865db801e82db32bc41e415f859e34ca051c15f044100261b0869d0c0e098a000c277004e0004051836b001205b20c4c189141d134e6a98ad2844312ac1108198884f10e4213424d86ae06fc12644bd83da0fd408b839287c70fd41f68a5a849b093427a84bc830f061c5588a7a838b071464342dd894e0f2c2b38419080d02ae09980ab18f6046c16e83a307c5038e041800d01c504962508124885f13ac00a805103b23264171442780d2139464083f2880b230404b895087cb101445d433d821e044445d422d845a334216dcacd090a2a7a0c8c587067904260ae82db03f6064467640f1812a04bc078863907e502a604a802904ee042421786350c5602a421380a286f730a45a98c008643162c1bd42f58b620bd42e1832086370d2430041f58ba6049208fc11f06ae07d416c8623063615e42e384ef07c91346275856e832306442ae416983f205a21d4c77507522e721c9c5bf091232d42688669072634ba268c6791969133e2df861f0c3a1a6c3b087af182d03362eb82dd01990e561ca8cb4899b07940f480f887cb334c63f40b78afe0f9405b430986122ee435e41e786d6079a265c4eb0406326a264c253048d10c6579843087c304542dc8c3907c218741c98c8a83b7120c0ed446388c633ca052c62b085a0292263c3ed072d13161ad848b81c2122a0bdc4ed02f61a3a261c437086a2ad225bc02503c201c225ac1dd081512ce1678ca28917049c0ab437b8b120dea240c4e50901103e276823b179d0fee1f68cb50d060fea0e2c2970481026e0e2809a804312ec01043fb886a11ac2df844a86a707541be42ed86a60bb44c24353822a042c4cb4291852217642d782d4867f19fc360433b8b562f1210ac20309d60854287400384ee0a3c5cc8002861716c42af8168860f0efc09783f30c4e01fa10ac11f060e0852179c1eb0a250bb60878a5684331cbc10c871a85cf13ac0ff8510859f1354146c46305190b2e08a84b4859307fc1fd429f896e0b2a0c0cb9f030108a614f8228858f0eec20742bf89160b1a154c2f306a508a615482288557163415f427d8296018a129c253021e045452841c985360aac0e4425392fa042c4c641818d6e12cc0c0424b836a09f41aa80e7059d092618582e7133102be057800f1a45091e124871b0dfa091c387424984a6092c12486f884a71bdc129870c85030b24388871505da1c4a12dc03901321af414041a98b1634520c5c33f067614920b9c1730316096c0d485ef0f9d126e2428440889b045c2834441986a1a0c226443f83ca144a0edc3f503b5104e10e82d102d1037601c8285024e037420943b1886e043c3ad42198bd61cca102c21904090c1e220843e840b0ec41028307023a01e2183c3b1060d08ae0df825900ca309c1a680df01ce2e9c115849a8983045c1a185bd17fa18640ef44bd974e019222bc13301550f3e09f83ce88030ed4200846b08ad007604c801c8977324c43544b987da0fd44bf44b5823223a224fc1f103d2089a09ec10f0279098e0a98157018a098a044c49f011112be08a8648895b046451244a3886e351a24ac095021202a2246c8f1173a03e2118c20f15b106ae118848d035510ce022824087f7057424a4307840a13ac21983fa85f304745f2409b81360a020efc1df04ee16f4183422f845e0cbc13240cb85f2032a24fc2f909d1034e17c80d281870be406140d985f203620b7c2f902dd084e17c821287570be460142d585f20eaa0b8c2f902e1007617c801c83af0b5411b81d689373094349444d87ea1132100c2010021125627583fa891b162429042c582323072055c11b12f1029e1f682c4800302ac00080a6867b0be419e84e885970b2c5c984c8890f0fd43234481996a1ba4280447b8b5215b42fc4477811a247a233c0910116285a232cb2109122b5214cc29905520722231c3350bfd03060c680c082db00a40b6427384e6140a228c1170c6508562758214835317b40d4431780460c5a227c035160d0f561e583d4887b080c26e43e987962172071c0e31a9505b60f5816c87c3008c29e43a1869a12d21cdc47b0af50d9e0f98652862f07c46b9402d83c600b2186c49f168d0bf618b830d03b10be61cd83a107b10b9e08a8a5885c3023407a42c98afa0b9c17e8718851f044c348421585b2080c66a401789220a3c4c98215002d0a3e2ff82d109220b244c0847f07d1))))) (q (q (q (ReplayFast.packedGroup 6 0x80c1d984eb18ee011c2f0832101260f9c0fa819305c6036c6794093875a13ac144407f8d660a22028cca5170d00a65d18c6b00fd00760b2874c802f005c045851500f60144057801700da00a400e801706fe01ec03680af0052014428a84d500f617fc19a8241032a118c0468093123a0f041bc4093875a024a057c0170116014403d801700da00a42d080c901e2359c1f680af004e0eb428284d1029a11fc21e85b506da04f43418b54815f0e244a7401d80720eb42ff84d502ba0cd414682411a66065400e82c8802f0e2c0d9805100f614540c28217038a07441f6803903fe17fc26a815d09660cd4231828d0922098400b824102fe34cc14b819501b222ec00e80af016222d408884be83a306140288217038a01ec0d98515013507160c281b300a201ec28a81c509de0f040ff84d5085e118c1bc41c580f601441d681b30a2a024e01984eb03fe13540ae8093051a05fc17e851083670e2c02885a1075a0614104820b01e203246b382bc830b014403d8205005105361d685ff0a0a0cec17340f1875a095a064c20b0362340c5f0872d06cd02a6046828e813713ac0ff85ff09aa057464d833508662f42049c4eb03fe17fc26a815d19360cd40e2406f86fe2c5a028c05100de024c07f838b06fe24fa037c09300a20fb41d783bf00d2139404d8435198201bc0828c4907160dfc308890c8137014407f85a1040e024e02882f7075e16840178b9b1096283404980f9013603fc0fe837f15de2a040548ab881370dfc07f8b6281271c0c08283ed077e01a428a84e51982006c13182bb086e2a6c080837f09850146049808d019203c404981cf0d76024c2d0807b00520324078818506fe11ac1f6851507120e2c4188957127e0f746b381b312be358c6bf85d3060a03e408c851303ba0574028862504ce026c2ee814d07f21caa049c0f1012506161c5895081e3032403d80290b4214540f980f1020205de1bf808d162d0406019805b020103c6064807b005203c402d84e881e3168403d8029006614540808700819301ec01485a1077e01a427280c901e20fb40c2817719820dfc08c808d0716073c1b9891d044e208409e80dd01320b5c12d4185819203c41f684e50b420efc0348185086a11ac33b8cc70d4e16d42dc85bf0716232445d88b908ea0d6c3028210830b0a9c4604177811a05da078c0c909ca01ec014806907da03c40d98d63030a11ac20685bf07160f920c2c0c90b420e2c20240f1812e09ac064c4e500f600a42d08069006607441f680f11ace016c0dc8cf7180a2eec07080c9030a0fe412e8469067e10342dc82e101e50cfe270808d06e103c628a810107120dfc07889c883a301ec01485151a02025c0e88700841b04a41068bf08203011c2f08c7719c6040402f41f380f600a428a81f303a306c468080331ace074412c8c05008a06141d042bf88d60c8a15dc3bf00d213942df84c68517122465a81ed1a8109ee17885bf051508561d9821482b703740ad40ab81f602aa131c1ed0725077e1da8d6c82270d0c0ef40a38842044a028c051014508a614b822882df0eb40b741f5857e2c0a0efc11703bd026e08d809a81e3023458a400988ea0022037c3bf00d2139420840298b4200a4046806f01e20fb40478481118a33d427740f1843e359c15d83ed090203c421a837f04c6178463b8cf507fe12844f4853303e9098e21a8d67043e20ec41e89cb139e14cc2e98263131a08544dc85bd0bee0cfc225426386460c1c67e897c81e3277467a84e080df087c4d0843508d6023c45b8d671352124c29984e70bc203c463b4029805216840e7834b00de098c13d83c1179a0efc1f686bb004b009427281ef09120e5213dc37f04f501be1a583bf1ace03d4238836b07da01bc2f08c7119ea0ffc1a384350ba60fc422a8a6d0d16045433f8ca4868f29a41a38b2880df0dc4179837f044e21c41f88b1700de0854550406f88e2043c037437186fe2c4a1b5cd6701ea2b5c1bf8ad319ea0fc456d434b86fe26b46b38cf501ea26d4296834a86c30e244ed414382861c821a5c99b069626d41f684e5196a12243b1435f8712278a186c3890716248a13dc08b1239098e0458908824b078c1e640f187fe0492014c02901e21684013809707da0e2c1bf8d6707ba35fc234806504c60eb467a8bcd04f6081c48683a505e610d4495820f1606144423f85b50ece0db2131c09712a2257c48a82f304c61234182c13d120601be6528cb107e501961ee8d750b3e019428581dd029e01bc61f800b0c2103c61df806901e20d7c18283ad05820dfc1c48d67179a0f741e08469088a22345b08b6d061a10d417985d306e22adc59c8459021e083c204868a86bf03c467f8305812e0e241c5830518e2255a078c3bf00d2168407883ad06fe0e245e683dd078211a453f8b61022a10d425a8722823f04543a340f19ace0b0404b8389170e2a4c5c6843508d60bcc08a80f101f2047c56642c18712007a131c11507de098c21a872303de07ac4af80f9023e03c4481426392a225540f7852d07c100a601482c119ea098c27a42c184c6024a135c36106d5098e6ba8c710e0100a6014826319ea13d2131c029075a1844285870081e70dfc4e74029871200a4049c3dd1ace1684049838b1189024e23483ed077e01a4272838b1182232421a85b9198d00a6079805307da) (ReplayFast.packedGroup 6 0x5c17b883f108213c40bc89af011e062c45f4179802e0bdc0bc418b81c200c417b8701035e0df467d81d482ff2eac4ea41798e0235d427f40af801e2d6c44e801707022dec0578afa82ef043c13440179756005a06cccf50c262712069c08f1641014e0f480d2802f005c04581cd00a6005c0078065871a274a029c01700a606cc0e684fe802f005c03280d9011a036400b800f01e3025c48f40d9839a036400bc0f1002e05940a6c00f029905960078047812e2a2a00bc0f1002e011a066c08d1621011e0b2800f008e16840b283c5001e02340e980a710ea2c7408a8269019a2b5458f803303722ea41be831507ba35fc1cf818b08d209f407e83231545059600781650702025c5ad416584860c4c04b822b16f5058e1c08a7c81e3005c0e680f1001e0fe44e289af13aa12e41dc83c5001e359c2d08ba907ba27644e8839f001611a429c8435083a14943cf867d0ba201f465540f1888e090c18981d081b7003c4d7401781b6005c032c00f1291005e03280db002e058c1bd80a901e20cc2054c47f015236220b1c09700c9037e4758223121d036e00b806501b6037c007804681bf005c03280db199e003c06f814d811a299a06fcd8901be03c60f7834481bf003c16f40db999e025c1ee8469001e2bd45bd8a8b022a126c21a85a116e9019600b8065001e252400b8065001e23ac06d801700ca003c48784bd00de24b206dc01700ca036600788be80cb03fc00789d501fe003c4bf8ccf0932003c0328d89135e274c25c83f908290196667800f07f2362424c89d3133e12e425e87e5137614d406c89d8802f0adc032801700b9034e29c83e0819b10d424181db068a30d427c82550cc101760078476802f019415b8016808f023459040178066338c63280df008e017463b85e1011a074c00b8b9480cb0adc032800f176e22fa032c00f00ca07344ea4065801e0f2c02381a90bc2333c0e68033135e20fc4e9897f0972120c29b802b06da107c4dd815d01a605fa00bc4ed047203345ed400f8716036c032800f002e33d415840db81e2036c032800f19ea0592078c06519ea31e407840db80ca003c00b8cf50a16036a072c5a102010196032800f002e039407f814c81cb0394032816305ee003c00b817711e6023c537417782c60bdc5db800f002e01bc0bb8179097a023c56e4179801e005c113808f1269058e0078017005e041c17b80ff06fe03dc55d8a83057e2d92072c065001e005c0b180e482ef23cc48b84bd1269058e223806482b705ac0ad406587ba01940788163001e059600b837f011a2c620b1c00f002e025c0a6c37f16dd03c600780f080cb019400b800f08e611d40b1814d001e005c046808b124d058e007801718e204040b1800f002e10ec046800f002e01a4595817914dd019600b800f08e611d4032814d012e0e2c4ae406586de31c46808163012e0e240328b8a82c7279c4ef89eb130a0fb44d388870d0610720a6c38b118d003e5d5800e816305cc0a6400f839a003a037c3af071d01462a2881c80871da4162400f8716010c00781c500de0144021800f011a025c26e406f8086003c0b280510086003c04b806f015203cc05882dc81e7151462c40a987aa129c26d81c309ad01be0218051012e003c046830c80a3010c00784f50366010c0d1800f81e6003c02880a9011a073c115806e81530c940bb4051801e03cc6388ccf0bc20ffc1c48a93022a0f145d483dd0b420e7c0058469170e014429283bd086a19f42e88d0e801f03cc1e2800f0152359c5d485a11afe0f741cf800b08d214945e0837f011a025c00b80f509a6064c0f785b90b6634a455040a9812e02a2007c0f3012e31c4667804707aa058c0078389003e0fb413484af011a06445358527069103ce07984e9199e0d7a079c5a101e504462dc8c0681e707cc08884e709c212240f18d6707da0f3407941f38222073c19381d184561c02088cccf07da0e2400f8cb50cce1d846b385a113ca10741b040438222010c0e2c37f127e05961c481b312ad010e088804302ca023404b84d9012e02c41864165811a025c26c809712420ef441081cf02ba13b41e2806902ca239c01c8309061a159c16e84a707d2071406985450aa62c3c23a85cd0551044602181d10066057408882b702ed0746021803302ba044415b81d101c233dc05441d18066057408882b70b420dfc046819380d229940bc8b128323025c0348a6b164e05e61de81648087010c462815d006604442744043856e13b41e28043102a205c45c84f504d6159c34484a7002600340278b0f0a3e148c0c8819302d622ec26f83ed0b7e165c23d8179119214e43f741c5807203740c9404382ba0adc019811106721c041e981b917522eb41a6837d180a33dc6bf83dd062a002c0218337065e10c4070827d01fa04341234111878a011c0d48c6507aa1c740888ba708e60acc1e741b3816218446b3839f07d1068e1c488c2832b049c66c419382ba07ec66b8430830b0f1425383750a3e106422f417f87ee10c20b2c43508d60fb408a8441028213dc660413788d204da0a6c28106d104462f0821318ed03c600b837f139902c61e280b081cb03fc16940db86fe0e245b540d986b23582058c4a71752159c1cf851f08ba0f72057c0af03620f145d68cf71752011402180e5073e0cca057c1bf04b2068c117835c8127)) (q (ReplayFast.packedGroup 6 0x359c5628b8501ee0ca45bb4003800201bc00c80030012023c1df8001001e01a44968b9b1ace07746c1864280130064000800f086e10d404783af0011000e00c8001075e003c1788695011e000c01d803f086e10d4004c03d109600244a2403f877e01a465e403d8c9a2afa01dc001075e003c034803b121e34f44258437153100661df800105ee003c0348019007a113c01f820914b603dc04d8af0807f2edc56a403d841a00dc56a401989ca0efc00082f7075e003c0348019089e16fc25e808b051610d421b831100122a1a01dc0ff15d500a61028000803301bc000400588da04aa001cbb700031684007800113a2000c00b89d713aa13941df8069086a19c4350868b1ace2764014807d0039000e00b8001001e000c67f89d080070014000800f00f600fc4d78003011e0e0445f80931389000e007800113a6003c0008019000a26bc10f8841107e00fc22983ad00f613ac101803d06160854581851113b2263c23f848f0ba614cc097807300061e843a4808f12fe00ec0608bd1117d00fe0078001007e359c4ec403f886a0064000800f0ba611b401f8533137616f42fb86c10d7e19fc33a808f07e622fc4c7844d08962f244bf403f800a000406d403d875a13ac1018bf88033000400789d6800b0014000800f002e275a002c3ad09a214142ba81f909d61e9c000800f19fe359c4e8803d000608740b482310675000e21a800f000227642368841077e00140ec801902c20c1c4c7807f1ad2271409680030ea500f6000800f007a00fc06c88be800b003c00089d905a216ac2e482d9131e04bc1f98307000a1a2a00ec4e5003902be09784bb0929026e21a84e50135022e65b808a813732b4228408d891230d2045c1ed1abd002608e839105f10006045800119fe0022045c08d0116000400780971291023600080ee8007189c01440018006025c04d800f000231c419580e101360234075800301920eb428281f909d613443358d0907360f440938c668003026c0018001001e2a240238cf502c5026e0018001001e026c2858046813735d4001408d8136000c000800f011a011c0fc859f07022a22046c09b011a000c0078d75012e02fc0578381158102fe1c0862c815f1a7c0018d75019219ac282409b811a000c12183130002003c53e888b15660ad408d8097185a09cc1fe8b5a811b000c67a8c7100020592001c003002e003c03d80af011a168458e80e101362b546b381af00c603d426582f3089d000e00b800f01ca000a05dc03101c202fc03180bb033609d2072c0af001e02345908c71001e2c441c08b1f01ca03c4007887506260efc01880e106fa359c05f82d7069e03d45518557091604fc2348427163903c600780f307022c7c2728875062600c4013844f01c20df46b380bf052a03d4646852d0b760d42072c00f16220e0467d8b1e815f00040a6405d801e005c5464029886a30ba004c00f0116251402e8829104e00044758515015e25240778029041e049c1ab800905ea25342e98357041e340c0938505074e166c09e87370e3e17d410c4029801e0eb421a8827000223ac1df892d023214140fc84d10aea039447e82c9025e00a448786170851039604c811b18fe00242e440af801e0234078405d811605fa011c023022a31d200ec52d1855000604580008017025c5ba4003811a2c8a000c00f0002000c04b89490002062c1df800f00d233fc1d6894507ba11a40aa400380ba00060c58001011a00746b38003001e073c43a8b2101ea13942968317089e02bc01981b906fa0c5416b8aa3063a2c74239864d07be002c62a40af964203cc2328c4a803b000c00b800f015e0234590848307022c4407280f30689000e00b800f075a02340018d670c9a03d458e8b1f022a10d4236849b07022b540728b108007003c0468115075a0efc0348d6703060f7407a85a115aa11a458e82f3086a113c101840a8003062c00081b1037e0efc00b800f00d2359c6788003075a33fc67a83dd039611a400e8b7302ab10d408a80d7896a050200ec017001e0ae468485d90702027c1fc8b5f16ae14c41fa8a76800706fc6b38cf10362066c04b8017013e003c5c18b7b15ea055424c838100062d6c07c8c7706ae2e3c1fc84870a8615443f387b30b8e17c43f44001812e003c000889f00c6035c12181cf013e04540c8824d001e045404f848707f22dec1c08b5b1a022bd40aa84990c5e00741434191812e121c1fc800f1ace2e0c23e825f0a021ca2000c06301ae359c1218017001e03241ee850b029e10841338265041e0a7c2278001003d062e00b800f011a05fc0c58b22800712140f580028317003c00b8097170233d42858b7d07022d720bfc017001e252a0b5c1190087010c16740f383d207bc56a40ef81160172057c00f011a2c7a032c1e903de242200bcbab002e003c03282f713aa02bc638808b12910196032808d015e005c638817f00c9013e1e58689094e0fa4211804f06ea147c58782dd07ba03bc2fd84d709be05ac07941798342251c0cf890e80cb02bc00b800f05ee31c445f81b300c903362d089d0815f05e404680cd175602ba066c179011a03340bc817f812e003c045891e819b05e404b800f019a05e4046801701c200c40bc809709e20bdc0078875039e0e0403181af163e06e41a940af801e02bc5904179802e0bdc007817f001e) (q (ReplayFast.packedGroup 6 0x4404488c10776024c2d080111182205c1f580ab116a01ac66088be811300ec012852f09ca0fac2d0802703d205ac1a085b91ace255201dc5a100220fe401d88c101ca20b402cc0ab027901260088093022a02fa01dc3bb086a009429783eb0902004402481a10076024c0cf8067004e07a45f4813d00b2068c04c847f0906037416b815b015d01261dd802509ca0fac2408011009222dc0088815102e04141f580ab116a0cf4689867d083a232423a835b02a6055c45f813b015a0dfc0ba88bc80930f1c082813d08ae03b409980fb0096012404380e3066a0bbc156402581520fac2d080b300de004449081f9104222e40e98925124e0f1c1dd81f1004a05ac484810506e6046401c8099044e04cc16b80dd01c602220f8c5a1016624840378925002222e409e816b886a0eec2728067004e30ec69f83970c42198403884fd06d902a60f885a1016601bc054892103f220840e98925123e08f411f80cf004e0fe421a846b005205ac11340a99ace02a411f85a10dba176c32a40a983e201bc105805d0b42039410083eb086a359c03481110d0a1a6c62784e3041a0fa4054420d80ba0e240574201816601bc0ee8201041624945f681e1122908060ee80b303d207bc0fc8bed121107c600888bf04d606fe0088093081e13ba0ccc15d0096069c1198198816701bc05981bf127e0dfc4a441bf80de02cc351820a832702ac479418991860e2445f40b3812e004445f801101661a8c27a41138e460172059c011012601bc0df40a986fe070a037ccf500dd026e1e382d480df31740e1837f00b90046393801103f20f240c44011840a00440c98bb7075e01bc2c982f70b420044121819f121e2394488891900ea11bc47a8439021611041bf80a9121901be17b85a10022062403a8bb700de24544728917122223d4485806b0776026a03bc94900ee24b2045c23b17e613b41008cb880230ebc008808b071e068a045c2f7075e08141e38075011623c448180f9025229340968bf50101022e2d08075078e0bdc0f1806f11d223e400d810b17ee0da429c8489055d004617282f70b420ebc10280b301162544478801112ba07c44af811308da174c299864f0d8217da0f8c3c717ed022e2d080b300ea347417282f7075e16fc25e88ed11c6004403588f309ca0eec04540b385ee16841d7818901ca02fc2c984c100d101de059891f00ee025c45f40b380ee22fc08c81f10b7e0b94278805d078e090c01380710c3e1a6c059894b047605ee637817a80ef0b9402e83af041a1a1434d8077123e0bc4008894a80ef01dc02e420d80ba0ebc1e38bf500ba128c03a88fc8413043c13481a9071207541c5837f03f2016c06c41d1871601ea011c02b07de025408581e9076201c4216861b0c56008a0e5c079071201ea0dfc097041506260c48035040d064e5db891483130814105402986aa049c35a802908ea055a014c355078e049c35a827f017200a436e80850606351200bcd3b002d05560c4846b078e05540c5419188ce01720c5cd67007906261e383c3078203c41bf80f283070e24075417f840a00d406d4155878611b41e3847101e5041e07f81c481ef03bc240803e806b03dc0aa817f01ee082408380f705ee00d405f838b02c100d60aa84bd01ee060c11381a3071600d20c1c20d02ff07e40b4c38b03ed05565db80f705ee05540b0819307da12020aac3f50902041e0cf838b033503de17b80f702aa1c0c08280ff005e13941f6810706fe03c40ec83bb00d633020aac3af01fe00bc0d8816101e6212c50683b7041e04ac035809a812705540b4838b0306024c1c4805b0315024e049815583960dfc0b440938126060c1c581688127024c638815503160e240b4415584220f0463984a702d205fc5e683dd037e055403184bd029e10940e8417f84220fbc0c8817f09022f340aa40018002062210cc0010b89085e00084ac842b00041bb421380020bfa108c00112c5083e0008a008417000446e42078002237a0ffc001146907f60008a1c83f3000446841f78002285a0fac00113f507ce00089f683db00044f941eb800227f20edc0011199076600089fe83ab000450d41d1800225a20e5c00112d5071600089ee8387000446a41b1800228ba0d4c0011405068e00088d28343000440d419f8002233a0cdc001140d064e00089ec832300044b9418b800225ba0c1c001116105fe000896682d300044b64165800227d20b1c00113f1058600089f082ab00044b8414d8002291a09fc001143d04be0008a3e82570004512411d8002288a079c001147103c60008a3081df000450c40eb8002290a072c00111b1036e0008a4481b3000450a40d3800228ca064c001146d03060008a4a817f000446540b5800228ea057c00111b5024e0008964811f0004507407f8002284203ec001140901ee0008a3c80f3000452440698002238202ec00111ad00fe0008a08807b0004520403b80022062014c013001a02d200bc68b0d42116c3d1801c801f0f1c6064003836e3432000c00100060ebc0078029002e2b0c425811d129201e40fb80d2802f003c00082f7000600a4545802b090e01bc5db80f915ea09dc05780f716e900261028b7a8007000c00082f700ba005c0078009164608241068af7003312f45a24009802e003c004808f1295002600082f700ba005c1d7800f1096) (ReplayFast.packedGroup 6 0x6a2000c5a1004a0004049801706fe041a00bc0490002024c1028025009e10d4235801708820dfc0e680ff00d601ba00bc117021600d40088017070e0f141d783ab09da06140ec81230239013e0bf81cd029901260008093004a03fc01fc38900b900060128015000200940f6837f038a00fc66781631ace33d40fa83f103e500fe000802507120592000c02507da000401f81830e4607a40f0838900f2007c02e8bab020100fe01f838903a900fe08a8027030610d42358c530e46110434081dd071211fc315805d0c7633d41094001822a0dfc0008049009e03c467a8d0101b609a401f404f97621c8a024c11501b203bc667813f02d633d40fe400184860dfc08a8049086a11ac629872308821a1433e81dd03c2093c122847f0d4e19d46b38319000201f4163807e80930dfc02780f10a2a016c67a8048806b041408a870301250096012803502c203cc0d8805300ed01a61c1801080a710d41da806903ee0fd4044807b00a6062a044c3ad026e0222034c3c500d201ec10283ad012619040444069811a0fd408a8269056e066a012c03500d2009402c808d8792024a012c36f004901a601a81f700d233d403d406980d200440488077839a024a034c161199e03fc05a8093090607a41a2403581e6058421a8077012600d41d6812f077601a4044c11500ce035a03bc205006901be0608489176e023a01ac12f00f60fd401a8093022a05aa035c03503fd01a6234815507ad016604b807a809f0dfc1c4821901d5011602284f3009e31dc02285a1071201745d6805906fe03c202cc37f00b201f40ee81e10b3e0362032c10f06fe0762027c04f008a063c5e8404f809e063c031404f809e0f7202ec37f01a5013e0a587030126013c0a7818f032e09941c481d502ca0454128404f809e063c0cb83dd03760992027c045031e1824255819709e6018c18a804e809301240a6405986fe1c8c0e2404f87ba35fc0a5814f028e03f41bf84c901b1012607b80da802f005c04980110122008c00b80930022025c0b4403b8336057c0b04023804600441c18015004b33d40d84017802e081401a802383a2004200dc2f70125005e097801587160042009c0910023004c05981f90b4201bc10580110a5e14dc10380af09da01741bf804f0385004600985a101ca0044049806f041602cc0fc81e9002a04f401380710c3a1d84652805c802b004c00a8017034600440098093023202cc0fc806f0416009c167861f099e1a6c0f340158026005405f4017973a0e8c1ce83db08ea004c008809300de082c05981f903d2168407280690036068c21a85b908da34a422481db017e0ea40cf8489002e0f3200dc01300de082c03480b303f2004404981e90b42144c072401787da017200ac0130022024c037820b0b42039405981f903d2044a009c0250022006c00b8817102a005408280131166008c01d88b7117e004405988b900de23141f68481037e231a01dc15d03f634cc1428039036e069c05c80c319d9008e00880170311004e00a81050022005c00d810b002622d200ac01100de005c46280b3117216844608015118e139429783bb0b42004446088bf004a0fb43618cc0802b08ec00880170b42230421a83c702fa2fcc04388bd002a22fc0968133190611ac0ef88b505a234dc3454017809200ec00b8059004e1684038861d0ec2008c4888ca5121d008e032803b004e005c02c80710c3e1a6c4e1826900460fb406f40658076009c00b805900e2186c332861700ce16840598921121234fc046802311cd016605980648047006c2d0806f004620ac416804312a5008e037801b0166008c41081d30086249a011c06f0036008c3e185290087033c11f823d0051008e01d802703d201c430e8761194a252a00bc01b1a62012401d80170086330c01140438b4225144a588eb07ea05aa011c0b30086249c482802311e5010e1f685a102d607c4476802311fd005e00d8d3103f6057401d8067078e00942d08121030e00e468e804319ae066442f8059034a075c1378c6d1ace20cc412882d1052005c41a4059878e0e7c1ec4043803615dc01c81fb02ba34c40c38d33078e1684059806f053209c40218c5508f2125c2a284071a421112021c0b305460a640e4801b00de08cc0148c14807701bc4a4806f007625741bf817d127d00ee01d85a100de25441dd8435106202ac09e8949194a0dfc2358088807701bc2d08951077600ec478894907ea16840378951086a02b200dc0430b4202cc03780110036231440b88c1117222ec21a83bb05e234e434c806b0ec222d422880ab1165006e021806700b2009c03b801b00e2012609e8119009200ea00dc5a10166187c30b869b1a7e2484178801a80ef009c02c85a100de254407c811900e218743b08ca500ed010e059806f0022010c054895c8087010c008806f016602a611d83c702f5010e2d0806f0022254c49a88c7086a0464013804308d601da02cc0b300de133424f89248093115c05582d9104500ee09e810500920b2c009c0ed0266004c6754025815200941f585a100de004401d895d12a6231c01381e900b201c430e876118a6252a02cc207106600444638115032604f201dc06f002200ec462820b10620fe402c85a100de00ec4a883bb086a082c1f58949015b11ac629837f011319f4063893e80770fe401d84e50b42)))) (q (q (ReplayFast.packedGroup 6 0x10457680488003151c14980011ace1672000c5a105d6073c2ad82a1004a024c01f812d0002003c00582fb075a000c44e8853112a0ba442b40018b4215542ad80930886151c137826d08ea05246c0831f0b8e0eb42848000807f008c01f807f0092010404383d2804b168414e829307ba11d4012805902a10096012804701520432023c5550a8e0a74137826d08ea05242ed85c9016100f6025805b008d00de043802c800f00cc044400586fe01f2001c0c5000e267c04189d501820e0c4e2801b000a02cc3318002800b03141c189c5012e128401e821d000a275c04189d5006e26ec17886950cf602840664005800e267c04180ad00090316003899f004620fc42080bb808200cc03a804902ba016c065808981a60182016c033018e0182003c08313aa008c01b883f1082001c03a805f0972120405d4007800e02244eb4007806e067404189d503c612245da802d0d2a001c69f80cc811302240d984fa811302244eb8015018201d6011804100e9022601b808313aa0024011883f10820e3424084b900bf0104018804900ea018406280108007025c25580890366006c011883f0092023468381fb00be000c4bf847f186902ce04b84a50956128404481b313ae008c01b883f10821a84024803d01a2087405980a10806274202fc1fb02ba061a008c05f00210186030801080c7018c00840d581ce0042069c1b50021033e0e08010819306b400840c783720042061c0e1002100be0178010806300c4008403380660042020c041002100a614d80288133362416d40878122014202fc04100bd0186020806080fb021c4484055810e2192029c08700a501460418055007e01142d0803d010e073c6b3808907ba01e404f8461080e1d7c03e8147029201440b98167058602e404c40c1871a0e2c004405587060e2c02a40bf875a13ac00040bb802a275a04dc5a1150d000604d8000805300a400040a98e4e0002002c001000a02a205bc2a50001003e0078000816b05b400040b382120002057c005063502b669880008117022c00040ab800a1192053c0ed0001028e0028226813f001407a4099800a029a04bc85f0001024e4018000811f03ec000408d8d8e0002044c56b0001021e6578000810b31b4000408398ba000203fca4d000101f661b800080f700141804079982a000203bcbd7000101d6042800080df0014552404b80960002035c005165101a6002887480cf00145334065800a29a202ec0051545016e119800080b300141b14057846e000202ac0051621014e002887080830104000404f800a2b5a026c087000101260418000808f2e5c000404582720002021c13b000100ee00289b0806f00144d74023878e000200dc04d0001004e000804b031a2e5a004c0010026274c03a8ac100360022009c0050002008c5a083c71136226458f8037043600ec0ee81e1003e13ac20b81d7030231b41258012807700042d08b7304362dfc23683ad00462d0421a83c71136050454480ab024e028c560810f1a5216d401d8b7d0522174c101870a807700042d0816f047e30640274037800a00040118b410b422dcc21a889b11322c7c5bd81e9006e2df40218a89028211b46b38b7e806f001458f81e900462d0403385a116e610d469f83bb0c86185c2dc809118722dfc0088a8908ea1312011c005000201b42d08b73163e0b940f28119004e144c0388b7f0c3e086c054869b16f60bc45be401b85ee2a24085801b168212f4110401b800a0bdc5448b1f006e04a438183f9038e05e41fa86fa800b00041128005012e008a005c68700010016002800117be004400d838b15850016011810f000a000412181cf00462f7c008838d07160f1c0248b7b008e227c57d822907ba1ad411a8c37037a00ea002c0010b42008c5ef80110716002c57d80451ace15ac32f8b8117060ffc09683bb0009013e15582cd06ca1cba024c001078e08b2011c001078e0f641d78023000201345ef84fe808b000412181cf047e06ac66485a1078e08a4307839f0f26310c25885511ace176a01fc65f000100f660580008077015402b86c4806b01d4000402582660002011c1590001006e1968000802f2a3c57c8b8302062b1a00ac23b000300541d68ba90002008c09740018036009400080231aea359c0fb801708a600541028093075a000404f803d0ba614cc21f812b040600ec1cc81e10f2d005e00b837f0b4203ca012c069002d008e1bf80168037005c1c0801706de017405a4017802a2eac00b801b01a6005427880230002081404985a10a1603846b3802500c606bc265401b802a13c40248022802f00541d683890c2206c200ac0010036005402c8015012e005400081cb07160dfc00881ff00620c3a00ac035007e005c00a8035007e064400bc017000201140fb819b0912013c107810f096e18bc30f83eb0c7a02ea027c00101c200c404c811b0d3e02dc1f58269173a085a022c049002e0114029804f06fe0362029c37f00f9013e1f6800101c200c42448cb504d219a4082811900ca1a6c05e8099056a1a7c2548c61026a04c417780d504f231340ab819508ea0da2024cc71000100fe000803f032231c467d8214807f00540008c7119f600fa00bc00103d2127c00b81f707520fb410481ea806b000403d81fd06fe07fc6388012804b036406480f1087e047200bc1e903de) (ReplayFast.packedGroup 5 0x2200bc013002a2edc00180010046120c00b803d004a057400c81e900a201a40038084803300040118087068a010403a8007006621540658048802f00540098bb70006021c00840158026005400b801f000600741d786ef006a022c0f1838f003213942978481176a312c18886951a9e026a00cc0191519007e244801d802a1684578899f086a0ebc377803501160f8c52d8a99071e2bdc085827b15c1005e0098015002e00e40534017802600540118017025a00e40244017802600540f48027003a007c03886171746005c2448a9910d6296a00bc027002600540f4801d003e01c430f869b09e231846b38016803f004c215401d802600540488010802b13c4011805100820124053805d015604b4039801100cd004e000802307da004c028804100ea01240968045002a007c010801d07f632d405186610cce19d43b08401083a3294029809f020a11d41ad8157005b035403c4021804601440208049025a029c2d0803b00de013c1d786ef091201cc032401f802a004c0288041014e0fb42d0801f00de05dc027401f80da005400980510082029c1f6801d04d2004405740158046004c02880410092011403a8001000e01e41bf8052802700040118015176e00c40208075000e00b40248045002601e442383810169004e1f68015176e00c40208033000e01d40f4801107f201840118049008a029c046800100260a0c042854d0b0a02740b8877708361df200ac0150042003c018801d801e0fb400f82c100460104024812d00ea087405384350022359c12481110d0a19f43538675003a100417681b304a5007e0118041009211ac1f6800107120dfc00f805500220fe40158063028e050a015c0cf019201da007c02307160104017804917fe05140074021802a0fb41fd8cb5090200fc3338761194a041401583af0dde022c03f8bff071e04b40178aaf004229e2015c01507da32d43338761194a00fc2448125006200446b38248802b0fb42d08023005612240f18cb5090219845d1803f0716010403a8049025a010c0238011002a2a42023c86b068a2642021c5a1075e1bbc0458a9110d62b2a01fc035014e00c4020402b8b4200ac54d8035014e268401cc091008100ae1f685a100460e2c0208049025a00e452e802b021621ac0408095014a18d201cc5a110d20004011805e8063024400540118062030c008402580ae010c026400180460004054800d008201240a283dc801b021c005c38b0005000617585590aaa151c2ad826d0046168400082f7011e02f405c8443001a00e401880bf0092021c24e81470006210c424883707da12243ef400185260a84011800101d2)) (q (ReplayFast.packedGroup 3 0x5c03581e115f9005e235808107122a4a009c041014e004c04c400d80060fb4013800906da199c3b0800d010e00242d08041014e2b2408f801580222952009c023004a00f40008041000e029c42c8084801b009c1f6836d0cce1d842d080010046043c629862f010e01ac45481e101762bf2001c0150006168400480130082029c0118049025a020c5ba8a8b158611b40404003802600540048003001a2a2a001c5a1000611a423680b716e9000e0288023002e0124053812d01022b0c04882050005005e00d808307062d6a006c2050019005600480831ace2e0a009c2f7001a0042004c013002a2edc0018017006e) (q (ReplayFast.packedGroup 2 0x242d080230002002c4ee804108d60124053812d132a020400889828003000c004800100460034043804100ea01240228005000e00ac0168062800f010405380090b42001c0098ac90e460052009c3ed004e0ec42358389170d001e2d08009000a008c0208049025a0234000803d00260214003807b0052) (ReplayFast.packedGroup 0 0x20c001800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19511 : (runProg 6 (evenMask 217) (s19511,get4 s19511 0) p19511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h46 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s19511 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5857 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1129 85),(R Z7061 u108 108),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2175,Z3303⟩,⟨⟨Z343,Z6492,Z343,Z343⟩,⟨Z1347,Z7262,Z1347,Z1347⟩,(R u34 Z2547 34),Z3745⟩,⟨⟨(R Z669 u69 69),Z6775,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1516,Z7562,Z1516,Z1516⟩,(R Z2776 u38 38),Z5090⟩,⟨⟨Z931,Z6913,Z931,Z931⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z7830 u108 108),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,(R u57 (R u27 Z3003 27) 57),Z5480⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5984,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1175 85),Z7117,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2235,Z3380⟩,⟨⟨Z475,(R Z6646 u108 108),Z475,Z475⟩,⟨(R u91 Z1385 91),Z7334,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2594,Z3820⟩,⟨⟨Z703,Z6824,Z703,Z703⟩,⟨Z1550,(R Z7670 u108 108),Z1550,Z1550⟩,(R Z2854 u120 120),Z5158⟩,⟨⟨Z1008,Z6954,Z1008,Z1008⟩,(R u101 Z1894 101),(R Z3103 u108 108),(R Z5583 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6076 u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R Z7157 u108 108),Z1199,Z1199⟩,(R u101 Z2322 101),Z3495⟩,⟨⟨(R u27 Z518 27),Z6726,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R Z7379 u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u36 Z2657 36),Z3888⟩,⟨⟨Z776,Z6854,Z776,Z776⟩,⟨Z1606,(R Z7714 u108 108),Z1606,Z1606⟩,(R u121 Z2931 121),(R Z5218 u120 120)⟩,⟨⟨Z1035,Z6989,Z1035,Z1035⟩,(R u104 (R u101 Z1985 101) 104),Z3193,Z5740⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z6354,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7214,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2427,Z3632⟩,⟨⟨(R u80 Z602 80),Z6747,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u85 Z1493 85),(R Z7515 u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2699 u100 100) u120 120),(R Z5025 u120 120)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6883,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u80 Z1652 80),Z7787,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u57 Z2948 57),(R Z5439 u120 120)⟩,⟨⟨Z1107,Z7030,Z1107,Z1107⟩,(R Z2086 u33 33),Z3264,(R Z5798 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1133,Z7090,Z1133,Z1133⟩,(R Z2220 u108 108),(R Z3316 u120 120)⟩,⟨⟨(R Z352 u69 69),Z6532,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1354,(R Z7274 u108 108),Z1354,Z1354⟩,(R u34 Z2560 34),Z3750⟩,⟨⟨Z677,Z6794,Z677,Z677⟩,⟨Z1527,Z7638,Z1527,Z1527⟩,Z2788,Z5099⟩,⟨⟨Z935,Z6920,Z935,Z935⟩,⟨(R u36 (R u34 Z1832 34) 36),Z7845,(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,(R u121 (R u91 Z3040 91) 121),Z5493⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6004 u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,Z7124,Z1180,Z1180⟩,Z2239,Z3397⟩,⟨⟨Z484,Z6680,Z484,Z484⟩,⟨(R u91 Z1390 91),Z7344,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2627,Z3841⟩,⟨⟨(R u80 Z711 80),Z6828,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1559 27),Z7679,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2858,Z5163⟩,⟨⟨Z1021,Z6958,Z1021,Z1021⟩,(R u101 Z1901 101),(R u121 Z3132 121),(R Z5659 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6090,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1208,Z7167,Z1208,Z1208⟩,(R u46 Z2348 46),Z3570⟩,⟨⟨(R u91 Z548 91),Z6730,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),Z7389,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u36 Z2663 36),Z4913⟩,⟨⟨(R u80 Z813 80),(R Z6866 u108 108),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1630 u16 16),Z7724,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u121 Z2935 121),(R Z5309 u120 120)⟩,⟨⟨Z1040,Z7005,Z1040,Z1040⟩,(R u101 Z1995 101),(R Z3207 u110 110),(R Z5748 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6384,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7233,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2435,Z3639⟩,⟨⟨(R Z615 u108 108),Z6753,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1502,Z7521,Z1502,Z1502⟩,(R u101 Z2732 101),Z5029⟩,⟨⟨Z905,Z6890,Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7791,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2954 57),(R Z5450 u120 120)⟩,⟨⟨Z1111,Z7035,Z1111,Z1111⟩,(R u121 Z2106 121),Z3269,Z5805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5871 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,Z7094,Z1137,Z1137⟩,Z2226,Z3322⟩,⟨⟨(R u8 Z365 8),Z6592,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1363 27),Z7285,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2580,Z3757⟩,⟨⟨(R u46 Z681 46),Z6801,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1537,(R Z7653 u108 108),Z1537,Z1537⟩,(R Z2803 u120 120),Z5115⟩,⟨⟨(R u91 Z973 91),Z6927,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1880 37),Z3074,Z5498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6020,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,Z7140,Z1184,Z1184⟩,(R u36 Z2243 36),Z3441⟩,⟨⟨Z495,Z6713,Z495,Z495⟩,⟨(R u27 Z1395 27),Z7352,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2644,Z3863⟩,⟨⟨(R u80 Z751 80),Z6835,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1584 91),Z7685,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2864,(R Z5188 u120 120)⟩,⟨⟨Z1027,Z6977,Z1027,Z1027⟩,(R u101 Z1941 101),(R u121 Z3144 121),(R Z5703 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6198,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1218 8),Z7179,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u46 (R Z2354 u38 38) 46),Z3603⟩,⟨⟨(R u91 Z557 91),Z6736,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1447,Z7501,Z1447,Z1447⟩,Z2677,Z4999⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z6875,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u80 Z1640 80),Z7729,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2939 121),(R Z5404 u120 120)⟩,⟨⟨(R u85 Z1079 85),(R Z7017 u108 108),(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u101 Z1999 101),Z3211,Z5752⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6460,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7237,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u46 Z2447 46),Z3663⟩,⟨⟨Z640,Z6761,Z640,Z640⟩,⟨Z1506,(R Z7547 u108 108),Z1506,Z1506⟩,Z2753,Z5044⟩,⟨⟨Z910,Z6898,Z910,Z910⟩,⟨(R u36 Z1773 36),Z7795,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2975 121),(R Z5460 u120 120)⟩,⟨⟨Z1115,(R Z7046 u108 108),Z1115,Z1115⟩,(R u34 Z2132 34),Z3277,(R Z5813 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5958,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,Z7113,Z1141,Z1141⟩,Z2230,Z3373⟩,⟨⟨(R u65 Z437 65),(R Z6638 u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),(R Z7313 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2590 u98 98),Z3814⟩,⟨⟨(R u46 Z691 46),Z6805,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1546,Z7658,Z1546,Z1546⟩,Z2830,Z5136⟩,⟨⟨Z985,Z6931,Z985,Z985⟩,(R u101 Z1889 101),(R Z3099 u108 108),Z5506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6054,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1189 85),(R Z7153 u108 108),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u37 Z2291 37),Z3449⟩,⟨⟨Z508,Z6719,Z508,Z508⟩,⟨(R u27 Z1401 27),Z7367,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u36 Z2650 36),Z3880⟩,⟨⟨(R u80 Z755 80),(R Z6849 u108 108),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1592 91),Z7701,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2874,Z5192⟩,⟨⟨Z1031,Z6983,Z1031,Z1031⟩,(R u37 Z1971 37),(R u46 Z3172 46),Z5723⟩⟩,⟨⟨⟨Z175,Z6284,Z175,Z175⟩,⟨Z1223,Z7187,Z1223,Z1223⟩,Z2406,Z3615⟩,⟨⟨Z580,Z6743,Z580,Z580⟩,⟨(R u85 Z1481 85),Z7508,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2695 u120 120),Z5011⟩,⟨⟨Z830,Z6879,Z830,Z830⟩,⟨Z1647,(R Z7778 u108 108),Z1647,Z1647⟩,(R u121 Z2943 121),(R Z5412 u120 120)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z7021 u108 108),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R (R u104 (R (R Z2060 u72 72) u100 100) 104) u120 120),Z3258,Z5793⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6482,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1329,Z7246,Z1329,Z1329⟩,(R u121 Z2519 121),Z3670⟩,⟨⟨Z660,Z6768,Z660,Z660⟩,⟨Z1511,(R Z7551 u108 108),Z1511,Z1511⟩,Z2762,Z5077⟩,⟨⟨Z921,Z6905,Z921,Z921⟩,⟨(R Z1814 u100 100),(R Z7826 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2979 121),Z5475⟩,⟨⟨(R u85 Z1125 85),Z7051,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3291,Z5820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5858 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1130 85),Z7083,(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2207,(R Z3311 u120 120)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z6522,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1348,Z7263,Z1348,Z1348⟩,(R u34 Z2553 34),Z3746⟩,⟨⟨(R Z670 u69 69),Z6776,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1517,Z7563,Z1517,Z1517⟩,(R Z2777 u38 38),Z5091⟩,⟨⟨Z932,Z6914,Z932,Z932⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z7831 u108 108),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u57 (R u27 Z3012 27) 57),Z5482⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5988,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1176 85),Z7119,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2236,Z3382⟩,⟨⟨Z480,(R Z6648 u108 108),Z480,Z480⟩,⟨(R u91 Z1387 91),(R Z7336 u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2600,Z3822⟩,⟨⟨Z705,Z6825,Z705,Z705⟩,⟨Z1552,(R Z7671 u108 108),Z1552,Z1552⟩,(R Z2855 u120 120),Z5160⟩,⟨⟨Z1016,Z6955,Z1016,Z1016⟩,(R u101 Z1895 101),(R u57 Z3106 57),Z5587⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6082,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,Z7163,Z1201,Z1201⟩,(R Z2325 u110 110),Z3496⟩,⟨⟨(R u91 Z541 91),Z6727,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1424 91),(R Z7380 u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2658,(R Z4605 u120 120)⟩,⟨⟨(R u80 Z804 80),Z6855,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1621,(R Z7715 u108 108),Z1621,Z1621⟩,(R u121 Z2932 121),Z5219⟩,⟨⟨Z1036,Z6991,Z1036,Z1036⟩,(R u104 (R u101 Z1986 101) 104),Z3199,Z5741⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z6366,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7227,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2430,Z3633⟩,⟨⟨(R u80 Z603 80),Z6748,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1496,Z7517,Z1496,Z1496⟩,Z2700,Z5026⟩,⟨⟨Z883,Z6884,Z883,Z883⟩,⟨Z1654,Z7788,Z1654,Z1654⟩,(R u57 Z2950 57),Z5441⟩,⟨⟨Z1108,Z7031,Z1108,Z1108⟩,(R u121 Z2093 121),Z3265,Z5799⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z5863 u120 120),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1134,Z7091,Z1134,Z1134⟩,(R Z2221 u108 108),Z3317⟩,⟨⟨(R u8 Z354 8),(R Z6576 u108 108),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1355,(R Z7275 u108 108),Z1355,Z1355⟩,Z2568,Z3752⟩,⟨⟨(R u46 Z678 46),Z6795,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1530,Z7639,Z1530,Z1530⟩,(R Z2800 u120 120),Z5101⟩,⟨⟨(R u91 Z964 91),Z6921,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u36 (R u34 Z1833 34) 36),Z7849,(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,(R u121 (R u91 Z3041 91) 121),Z5494⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6010,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1181,Z7125,Z1181,Z1181⟩,(R u36 Z2240 36),Z3415⟩,⟨⟨Z485,Z6690,Z485,Z485⟩,⟨(R u91 Z1391 91),(R Z7346 u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2630,Z3854⟩,⟨⟨(R Z722 u110 110),Z6830,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1560 27),Z7680,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2860,Z5164⟩,⟨⟨Z1022,Z6971,Z1022,Z1022⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),Z5660⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6154,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,Z7170,Z1210,Z1210⟩,(R u46 (R Z2350 u38 38) 46),Z3589⟩,⟨⟨(R u91 Z550 91),Z6731,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),Z7390,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u36 Z2664 36),Z4957⟩,⟨⟨(R u80 Z816 80),(R Z6867 u108 108),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1632 u16 16),Z7725,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u121 Z2936 121),Z5326⟩,⟨⟨Z1041,Z7006,Z1041,Z1041⟩,(R u101 Z1996 101),(R Z3208 u110 110),(R Z5749 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6386,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7234,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u46 Z2436 46),Z3641⟩,⟨⟨Z618,(R Z6757 u108 108),Z618,Z618⟩,⟨Z1503,(R Z7532 u108 108),Z1503,Z1503⟩,(R u101 (R u85 Z2736 85) 101),(R Z5032 u120 120)⟩,⟨⟨Z906,Z6892,Z906,Z906⟩,⟨(R u36 (R u34 Z1726 34) 36),Z7792,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,(R u57 Z2956 57),Z5452⟩,⟨⟨Z1112,Z7036,Z1112,Z1112⟩,Z2117,Z3271,Z5806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5872,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z7107,Z1138,Z1138⟩,Z2227,Z3326⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z6594,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u91 Z1378 91),Z7287,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2582,Z3763⟩,⟨⟨Z688,Z6802,Z688,Z688⟩,⟨Z1541,Z7655,Z1541,Z1541⟩,(R Z2805 u120 120),Z5116⟩,⟨⟨(R u91 Z977 91),Z6928,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1885 37),Z3075,Z5501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6024,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1186 85),Z7141,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2276,Z3443⟩,⟨⟨Z504,Z6714,Z504,Z504⟩,⟨(R u27 Z1397 27),(R Z7363 u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2645,Z3866⟩,⟨⟨(R u80 Z752 80),Z6836,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1586 91),Z7686,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2868,(R Z5189 u120 120)⟩,⟨⟨Z1028,Z6978,Z1028,Z1028⟩,Z1958,(R u121 Z3150 121),Z5719⟩⟩,⟨⟨⟨Z141,(R Z6206 u108 108),Z141,Z141⟩,⟨Z1219,(R Z7181 u108 108),Z1219,Z1219⟩,Z2382,Z3604⟩,⟨⟨(R u91 Z558 91),Z6737,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1469 u21 21),Z7503,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2682,Z5001⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6876,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1642 80),Z7731,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u121 Z2940 121),Z5405⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7018 u108 108),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z2000 101),Z3219,Z5789⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6466 u108 108),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7241 u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u104 (R u80 Z2470 80) 104),Z3665⟩,⟨⟨Z642,Z6762,Z642,Z642⟩,⟨Z1507,(R Z7548 u108 108),Z1507,Z1507⟩,Z2755,(R Z5051 u120 120)⟩,⟨⟨Z911,Z6899,Z911,Z911⟩,⟨Z1811,(R Z7823 u108 108),Z1811,Z1811⟩,(R u121 Z2976 121),Z5461⟩,⟨⟨(R u85 Z1122 85),Z7048,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u46 (R u34 Z2134 34) 46),Z3279,Z5814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5960,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1147,Z7114,Z1147,Z1147⟩,(R u36 Z2231 36),Z3375⟩,⟨⟨(R u65 Z443 65),(R Z6640 u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),Z7315,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2591 u98 98),Z3816⟩,⟨⟨(R u80 Z698 80),Z6818,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1547,Z7659,Z1547,Z1547⟩,Z2831,(R Z5144 u120 120)⟩,⟨⟨Z989,Z6947,Z989,Z989⟩,(R u101 Z1890 101),Z3100,Z5507⟩⟩,⟨⟨⟨Z88,Z6066,Z88,Z88⟩,⟨(R u85 Z1190 85),(R Z7154 u108 108),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u101 Z2313 101),Z3488⟩,⟨⟨Z509,Z6720,Z509,Z509⟩,⟨(R u27 Z1404 27),Z7368,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u36 Z2653 36),Z3881⟩,⟨⟨(R u80 Z758 80),Z6851,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1596 91),Z7702,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2915 57),Z5211⟩,⟨⟨Z1032,(R Z6985 u108 108),Z1032,Z1032⟩,(R u37 Z1972 37),Z3173,Z5724⟩⟩,⟨⟨⟨Z181,Z6286,Z181,Z181⟩,⟨Z1228,(R Z7208 u108 108),Z1228,Z1228⟩,Z2407,Z3616⟩,⟨⟨(R Z590 u16 16),Z6744,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u85 Z1482 85),Z7509,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R (R Z2696 u100 100) u120 120),Z5021⟩,⟨⟨(R u65 Z859 65),Z6880,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1648 80),(R Z7779 u108 108),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u121 Z2944 121),Z5431⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z7027,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R (R u104 (R Z2061 u72 72) 104) u120 120),Z3260,Z5794⟩⟩,⟨⟨⟨Z300,Z6489,Z300,Z300⟩,⟨Z1330,Z7247,Z1330,Z1330⟩,(R u121 Z2523 121),Z3697⟩,⟨⟨(R Z665 u69 69),Z6770,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1512,Z7557,Z1512,Z1512⟩,Z2764,Z5079⟩,⟨⟨Z925,Z6906,Z925,Z925⟩,⟨(R Z1815 u100 100),(R Z7827 u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2980 121),(R Z5477 u120 120)⟩,⟨⟨(R u85 Z1126 85),Z7052,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R (R Z2167 u98 98) u108 108),Z3296,(R Z5832 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5859 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1131 85),Z7086,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2217 u108 108),(R Z3314 u120 120)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z6524,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1350,Z7264,Z1350,Z1350⟩,(R u34 Z2557 34),Z3747⟩,⟨⟨Z671,Z6777,Z671,Z671⟩,⟨Z1524,Z7634,Z1524,Z1524⟩,(R Z2778 u38 38),Z5093⟩,⟨⟨Z933,Z6915,Z933,Z933⟩,⟨(R u36 Z1826 36),(R Z7832 u108 108),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u121 (R u91 Z3029 91) 121),Z5486⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5996,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1177 85),(R Z7121 u108 108),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u36 Z2237 36),Z3384⟩,⟨⟨Z481,(R Z6650 u108 108),Z481,Z481⟩,⟨(R u91 Z1388 91),Z7338,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2623,Z3823⟩,⟨⟨(R u80 Z708 80),Z6826,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,(R Z7672 u108 108),Z1553,Z1553⟩,(R Z2856 u120 120),(R Z5161 u120 120)⟩,⟨⟨Z1018,Z6956,Z1018,Z1018⟩,(R u101 Z1896 101),(R u57 Z3112 57),Z5592⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6086,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1204 8),Z7164,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u46 Z2336 46),Z3546⟩,⟨⟨(R u91 Z544 91),Z6728,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),(R Z7381 u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u36 Z2659 36),Z4905⟩,⟨⟨(R u80 Z807 80),(R Z6864 u108 108),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1627 u16 16),(R Z7716 u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u121 Z2933 121),Z5257⟩,⟨⟨Z1037,(R Z7002 u108 108),Z1037,Z1037⟩,(R u104 (R u101 Z1987 101) 104),Z3202,Z5742⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z6368,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7229,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2432,Z3635⟩,⟨⟨Z605,Z6750,Z605,Z605⟩,⟨Z1500,Z7518,Z1500,Z1500⟩,(R u37 Z2703 37),Z5027⟩,⟨⟨Z894,Z6887,Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7789,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2952 57),Z5442⟩,⟨⟨Z1109,Z7033,Z1109,Z1109⟩,(R u121 Z2096 121),Z3266,(R Z5803 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5869 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,Z7092,Z1135,Z1135⟩,Z2222,Z3318⟩,⟨⟨(R u8 Z356 8),Z6588,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1356,(R Z7276 u108 108),Z1356,Z1356⟩,Z2574,Z3754⟩,⟨⟨Z679,Z6797,Z679,Z679⟩,⟨Z1533,Z7640,Z1533,Z1533⟩,(R Z2801 u120 120),Z5104⟩,⟨⟨(R u91 Z967 91),Z6923,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z7850,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,Z3052,(R Z5495 u120 120)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z6012,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1182,Z7127,Z1182,Z1182⟩,(R u36 Z2241 36),Z3417⟩,⟨⟨Z489,Z6694,Z489,Z489⟩,⟨(R u91 Z1393 91),Z7348,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2639,Z3860⟩,⟨⟨Z724,(R Z6832 u108 108),Z724,Z724⟩,⟨(R u27 Z1566 27),Z7681,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2861,Z5169⟩,⟨⟨Z1025,Z6973,Z1025,Z1025⟩,(R u104 (R u101 Z1934 101) 104),(R u121 Z3142 121),Z5677⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6156,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1213 8),Z7176,(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u46 (R Z2351 u38 38) 46),Z3596⟩,⟨⟨(R u91 Z554 91),Z6732,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),Z7392,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u36 Z2666 36),Z4965⟩,⟨⟨(R u80 Z819 80),(R Z6868 u108 108),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1634,Z7726,Z1634,Z1634⟩,(R u121 Z2937 121),Z5384⟩,⟨⟨(R u85 Z1069 85),Z7007,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1997 101),(R Z3209 u110 110),Z5750⟩⟩,⟨⟨⟨Z247,Z6388,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7235,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u46 Z2438 46),Z3658⟩,⟨⟨Z630,Z6759,Z630,Z630⟩,⟨Z1504,Z7535,Z1504,Z1504⟩,(R u101 (R u85 Z2742 85) 101),Z5033⟩,⟨⟨Z908,(R Z6894 u108 108),Z908,Z908⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z7793,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u121 Z2973 121),Z5455⟩,⟨⟨Z1113,Z7039,Z1113,Z1113⟩,(R u46 (R u34 Z2128 34) 46),Z3273,(R Z5811 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5954,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z7109,Z1139,Z1139⟩,(R u36 Z2228 36),Z3339⟩,⟨⟨(R u1 Z411 1),(R Z6634 u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z7289,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2585,Z3810⟩,⟨⟨(R u46 Z689 46),Z6803,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1543,Z7656,Z1543,Z1543⟩,Z2806,Z5125⟩,⟨⟨(R u91 Z979 91),Z6929,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1887 37),Z3076,(R Z5504 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6028,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1187 85),Z7142,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u46 (R u37 Z2278 37) 46),Z3445⟩,⟨⟨Z506,Z6715,Z506,Z506⟩,⟨(R u27 Z1398 27),Z7365,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2646,Z3868⟩,⟨⟨(R u80 Z753 80),Z6837,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1590 91),(R Z7698 u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2870,Z5190⟩,⟨⟨Z1029,Z6979,Z1029,Z1029⟩,(R u37 Z1969 37),Z3158,(R Z5721 u120 120)⟩⟩,⟨⟨⟨(R u36 (R u8 Z159 8) 36),(R Z6208 u108 108),(R u36 (R u8 Z159 8) 36),(R u36 (R u8 Z159 8) 36)⟩,⟨(R u8 Z1220 8),Z7185,(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2403,Z3613⟩,⟨⟨Z560,Z6739,Z560,Z560⟩,⟨(R u85 Z1475 85),(R Z7505 u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2688,Z5003⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z6877,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1644 80),Z7732,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u121 Z2941 121),(R Z5408 u120 120)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z7019 u108 108),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R (R u104 (R Z2058 u100 100) 104) u120 120),Z3233,Z5790⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z6468 u108 108),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1307,Z7243,Z1307,Z1307⟩,(R u104 (R u80 Z2481 80) 104),Z3666⟩,⟨⟨Z643,Z6765,Z643,Z643⟩,⟨Z1508,(R Z7549 u108 108),Z1508,Z1508⟩,Z2758,Z5056⟩,⟨⟨Z913,Z6901,Z913,Z913⟩,⟨(R Z1812 u100 100),(R Z7824 u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z2977 121),Z5462⟩,⟨⟨(R u85 Z1123 85),Z7049,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u46 (R u34 Z2135 34) 46),Z3282,Z5815⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5976,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1148,Z7115,Z1148,Z1148⟩,(R u36 Z2232 36),Z3376⟩,⟨⟨Z455,(R Z6642 u108 108),Z455,Z455⟩,⟨(R u91 Z1383 91),Z7316,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2592 u98 98),Z3817⟩,⟨⟨(R u80 Z699 80),Z6820,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1548,(R Z7668 u108 108),Z1548,Z1548⟩,Z2850,Z5146⟩,⟨⟨Z1001,Z6950,Z1001,Z1001⟩,(R u101 Z1891 101),(R Z3101 u108 108),Z5508⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6068,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R Z7155 u108 108),Z1193,Z1193⟩,(R u101 Z2317 101),Z3489⟩,⟨⟨Z510,Z6722,Z510,Z510⟩,⟨(R u91 Z1421 91),Z7369,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u36 Z2655 36),Z3886⟩,⟨⟨(R u80 Z759 80),Z6852,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1597 91),Z7704,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2929 57),Z5213⟩,⟨⟨Z1033,Z6987,Z1033,Z1033⟩,(R u37 Z1973 37),(R u46 Z3174 46),Z5731⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6288,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1232,Z7210,Z1232,Z1232⟩,Z2414,Z3618⟩,⟨⟨(R u80 Z592 80),Z6745,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u85 Z1487 85),Z7510,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2697 u100 100),Z5022⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6881,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u80 Z1649 80),(R Z7780 u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2945 121),Z5432⟩,⟨⟨Z1095,Z7028,Z1095,Z1095⟩,(R (R u104 (R (R Z2062 u72 72) u100 100) 104) u120 120),Z3262,Z5795⟩⟩,⟨⟨⟨(R u8 Z308 8),Z6490,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1344,(R Z7258 u108 108),Z1344,Z1344⟩,(R u121 Z2529 121),Z3742⟩,⟨⟨(R Z666 u69 69),(R Z6772 u108 108),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1513,Z7558,Z1513,Z1513⟩,Z2771,(R Z5084 u120 120)⟩,⟨⟨Z929,Z6908,Z929,Z929⟩,⟨Z1817,(R Z7828 u108 108),Z1817,Z1817⟩,(R u121 Z2981 121),Z5478⟩,⟨⟨(R u85 Z1127 85),Z7056,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3300,(R Z5853 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1132,(R Z7088 u108 108),Z1132,Z1132⟩,(R Z2219 u108 108),(R Z3315 u120 120)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z6530,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1351,(R Z7273 u108 108),Z1351,Z1351⟩,(R u34 Z2558 34),Z3749⟩,⟨⟨Z676,Z6778,Z676,Z676⟩,⟨Z1526,(R Z7636 u108 108),Z1526,Z1526⟩,(R Z2779 u38 38),(R Z5098 u120 120)⟩,⟨⟨Z934,Z6916,Z934,Z934⟩,⟨(R u36 Z1827 36),Z7843,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 (R u91 Z3038 91) 121),Z5487⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6002 u108 108),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u85 Z1178 85),Z7123,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u36 Z2238 36),Z3390⟩,⟨⟨Z482,(R Z6652 u108 108),Z482,Z482⟩,⟨(R u91 Z1389 91),Z7342,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2626,Z3824⟩,⟨⟨(R u80 Z709 80),Z6827,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1554 27),Z7678,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2857 u120 120),Z5162⟩,⟨⟨Z1019,Z6957,Z1019,Z1019⟩,(R u101 Z1898 101),(R u57 Z3118 57),(R Z5639 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1206,Z7165,Z1206,Z1206⟩,(R u46 Z2339 46),Z3564⟩,⟨⟨(R u91 Z546 91),Z6729,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),(R Z7382 u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u36 Z2661 36),Z4906⟩,⟨⟨(R u80 Z810 80),(R Z6865 u108 108),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1629 u16 16),(R Z7717 u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u121 Z2934 121),Z5266⟩,⟨⟨Z1038,Z7004,Z1038,Z1038⟩,(R u104 (R u101 Z1988 101) 104),(R Z3205 u110 110),(R Z5747 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6374 u108 108),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7231 u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2434,Z3637⟩,⟨⟨(R u80 Z608 80),Z6752,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1501,Z7519,Z1501,Z1501⟩,(R u101 Z2729 101),Z5028⟩,⟨⟨Z898,Z6889,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7790,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2953 57),Z5443⟩,⟨⟨Z1110,Z7034,Z1110,Z1110⟩,(R u121 Z2102 121),Z3268,Z5804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5870 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,Z7093,Z1136,Z1136⟩,Z2224,Z3320⟩,⟨⟨(R u8 Z359 8),Z6590,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1357,(R Z7277 u108 108),Z1357,Z1357⟩,Z2578,Z3756⟩,⟨⟨(R u46 Z680 46),(R Z6799 u108 108),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1535,Z7642,Z1535,Z1535⟩,(R Z2802 u120 120),(R Z5111 u120 120)⟩,⟨⟨(R u91 Z971 91),(R Z6925 u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R u36 Z1843 36) u40 40),Z3069,Z5496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6018,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1183,(R Z7138 u108 108),Z1183,Z1183⟩,Z2242,Z3434⟩,⟨⟨Z491,Z6696,Z491,Z491⟩,⟨Z1394,Z7351,Z1394,Z1394⟩,Z2642,Z3861⟩,⟨⟨Z739,Z6834,Z739,Z739⟩,⟨(R u91 Z1580 91),Z7684,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2863,(R Z5187 u120 120)⟩,⟨⟨Z1026,(R Z6975 u108 108),Z1026,Z1026⟩,(R u104 (R u101 Z1935 101) 104),(R u121 Z3143 121),(R Z5694 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6186,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1217 8),Z7177,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u46 (R Z2353 u38 38) 46),Z3599⟩,⟨⟨(R u91 Z555 91),Z6734,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1446,Z7393,Z1446,Z1446⟩,(R u36 Z2667 36),Z4988⟩,⟨⟨(R u80 Z822 80),Z6874,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1635 80),Z7727,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u121 Z2938 121),(R Z5386 u120 120)⟩,⟨⟨(R u85 Z1070 85),Z7008,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1998 101),(R Z3210 u110 110),Z5751⟩⟩,⟨⟨⟨(R u8 Z261 8),Z6458,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7236,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2441,Z3661⟩,⟨⟨Z631,Z6760,Z631,Z631⟩,⟨Z1505,Z7536,Z1505,Z1505⟩,(R u101 (R u85 Z2746 85) 101),Z5039⟩,⟨⟨Z909,Z6897,Z909,Z909⟩,⟨Z1765,Z7794,Z1765,Z1765⟩,(R u121 Z2974 121),Z5458⟩,⟨⟨Z1114,Z7044,Z1114,Z1114⟩,(R u46 Z2130 46),Z3275,(R Z5812 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5956,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z7111 u108 108),Z1140,Z1140⟩,Z2229,Z3372⟩,⟨⟨(R u65 Z434 65),(R Z6636 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),Z7292,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2588 u98 98),Z3813⟩,⟨⟨(R u46 Z690 46),Z6804,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1544,Z7657,Z1544,Z1544⟩,Z2829,Z5127⟩,⟨⟨(R u91 Z980 91),Z6930,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3096,(R Z5505 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6046,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1188 85),Z7144,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u46 (R u37 Z2285 37) 46),Z3446⟩,⟨⟨Z507,Z6717,Z507,Z507⟩,⟨(R u27 Z1400 27),Z7366,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2647,Z3875⟩,⟨⟨(R u80 Z754 80),Z6838,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1591 91),Z7700,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2872,Z5191⟩,⟨⟨Z1030,Z6981,Z1030,Z1030⟩,(R u37 Z1970 37),(R u46 Z3166 46),Z5722⟩⟩,⟨⟨⟨(R u36 (R u8 Z160 8) 36),(R Z6266 u108 108),(R u36 (R u8 Z160 8) 36),(R u36 (R u8 Z160 8) 36)⟩,⟨(R u8 Z1221 8),Z7186,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2404,Z3614⟩,⟨⟨Z565,(R Z6741 u108 108),Z565,Z565⟩,⟨Z1476,Z7507,Z1476,Z1476⟩,(R (R Z2694 u100 100) u120 120),Z5009⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z6878,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u80 Z1646 80),(R Z7777 u108 108),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u121 Z2942 121),Z5409⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z7020 u108 108),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u104 (R (R Z2059 u72 72) u100 100) 104),Z3257,(R Z5792 u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6474,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1324,Z7244,Z1324,Z1324⟩,(R u121 Z2516 121),Z3668⟩,⟨⟨Z644,Z6767,Z644,Z644⟩,⟨Z1509,(R Z7550 u108 108),Z1509,Z1509⟩,Z2760,Z5074⟩,⟨⟨Z918,Z6903,Z918,Z918⟩,⟨(R Z1813 u100 100),(R Z7825 u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2978 121),Z5473⟩,⟨⟨(R u85 Z1124 85),Z7050,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3288,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5982,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z7116,Z1158,Z1158⟩,Z2233,Z3378⟩,⟨⟨Z459,(R Z6644 u108 108),Z459,Z459⟩,⟨(R u91 Z1384 91),Z7317,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2593 u98 98),Z3818⟩,⟨⟨(R u80 Z700 80),(R Z6822 u108 108),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1549,(R Z7669 u108 108),Z1549,Z1549⟩,(R Z2853 u120 120),Z5147⟩,⟨⟨Z1002,(R Z6952 u108 108),Z1002,Z1002⟩,(R u101 Z1892 101),(R Z3102 u108 108),(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6074 u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1194,(R Z7156 u108 108),Z1194,Z1194⟩,(R u101 Z2320 101),Z3491⟩,⟨⟨Z511,(R Z6724 u108 108),Z511,Z511⟩,⟨(R u91 Z1422 91),(R Z7378 u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2656,Z3887⟩,⟨⟨(R u80 Z760 80),Z6853,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1598 91),(R Z7713 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2930 121),Z5216⟩,⟨⟨Z1034,Z6988,Z1034,Z1034⟩,(R u37 Z1974 37),(R u46 Z3178 46),(R Z5739 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z6290,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1248 u72 72),Z7211,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2420,Z3620⟩,⟨⟨(R u80 Z596 80),Z6746,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u85 Z1488 85),Z7511,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R (R Z2698 u100 100) u120 120),Z5023⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6882,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u80 Z1651 80),(R Z7781 u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u57 Z2947 57),Z5434⟩,⟨⟨Z1106,Z7029,Z1106,Z1106⟩,(R (R u104 (R (R Z2063 u72 72) u100 100) 104) u120 120),Z3263,Z5796⟩⟩,⟨⟨⟨Z326,Z6491,Z326,Z326⟩,⟨Z1345,Z7261,Z1345,Z1345⟩,Z2541,Z3743⟩,⟨⟨(R Z668 u69 69),Z6774,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1514,Z7561,Z1514,Z1514⟩,(R Z2774 u38 38),Z5089⟩,⟨⟨Z930,(R Z6910 u108 108),Z930,Z930⟩,⟨(R u36 (R u34 Z1820 34) 36),(R Z7829 u108 108),(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,(R u121 Z2982 121),Z5479⟩,⟨⟨(R u85 Z1128 85),Z7059,(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2170,Z3302,Z5854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19511 ok19511)
