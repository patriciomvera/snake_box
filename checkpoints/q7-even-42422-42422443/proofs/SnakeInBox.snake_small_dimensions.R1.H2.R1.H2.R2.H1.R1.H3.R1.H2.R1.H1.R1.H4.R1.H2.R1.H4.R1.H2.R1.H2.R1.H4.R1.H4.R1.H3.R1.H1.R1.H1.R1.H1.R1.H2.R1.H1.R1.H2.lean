import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s22046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297933715856727310360) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 9150666049822886068324) (lf 11745435815) (lf 11745435815)) (node (lf 5436465223) (lf 96768029491236) (lf 5436465223) (lf 5436465223)) (lf 132507192107185)) (node (node (lf 1155085) (lf 8855301932278463594524) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 114358336749576) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057749) (lf 127558247841886) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527037)) (node (node (lf 2080579607) (lf 9298059825442386935848) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 8560226075896518934540) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497435301) (lf 8707854103567829532742) (lf 130307497435301) (lf 130307497435301)) (lf 3408153)) (node (node (lf 1302559) (lf 8265006135112823734324) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 129752305074196) (lf 869299194305118384) (lf 869299194305118384)) (lf 7449976939) (lf 3342685))) (node (node (node (lf 872488965) (lf 8855392002071987912728) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 5682236760618164142088) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712329) (lf 107763145932836) (lf 1712329) (lf 1712329)) (lf 2056419)) (node (node (lf 14026924173) (lf 8855464061865049227292) (lf 14026924173) (lf 14026924173)) (node (lf 12953460909) (lf 81373255860236) (lf 12953460909) (lf 12953460909)) (node (lf 105784551419033653416149022) (lf 120958090969136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8523849849)) (node (node (lf 3825410057) (lf 7084333445201925619756) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311925) (lf 81373390077966) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777063) (lf 130857722298476) (lf 131407277777063) (lf 131407277777063)) (lf 3178801)) (node (node (lf 999886538786652302) (lf 9150666026733141884986) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295834821) (lf 129752305074196) (lf 14295834821) (lf 14295834821)) (lf 13429788191944845590572) (lf 3178861))) (node (node (node (lf 13221666949) (lf 6420223628153316507676) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8559982879317617229832) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 129754184122416) (lf 51132995510293) (lf 51132995510293)) (lf 16980549861)) (node (node (lf 10109185061857406386195) (lf 9372026940224896368670) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1098981675520925844) (lf 8781388846397831544844) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 794719) (lf 114361826410556) (lf 794719) (lf 794719)) (lf 8121098337)) (node (node (lf 102265185853586) (lf 8265096202707324796972) (lf 102265185853586) (lf 102265185853586)) (node (lf 106115557138589) (lf 8560081961807954444302) (lf 106115557138589) (lf 106115557138589)) (lf 66527500754985) (lf 3178821)) (node (node (lf 1297089473536032792) (lf 8855473088855513284672) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 44535120453701) (lf 120956614574106) (lf 44535120453701) (lf 44535120453701)) (lf 110621361578709332567834702) (lf 3449251))) (node (node (node (lf 13355901063) (lf 9371720694350722990108) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 130851011411976) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 130855037943876) (lf 122609976631495) (lf 122609976631495)) (lf 8389615707)) (node (node (lf 83418980840616371454885892) (lf 7084387486198430908456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825541145) (lf 103363488743436) (lf 3825541145) (lf 3825541145)) (node (lf 59930162520133) (lf 122058944790596) (lf 59930162520133) (lf 59930162520133)) (lf 3178765)) (node (node (lf 6241361933) (lf 9150422825756193669166) (lf 6241361933) (lf 6241361933)) (node (lf 8523341855) (lf 8781695092272004923406) (lf 8523341855) (lf 8523341855)) (lf 128108608659625) (lf 3260753)) (node (node (lf 99517413531813) (lf 9298239987019668127816) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 8560172040397571784730) (lf 745551) (lf 745551)) (lf 62129856946225) (lf 6346391613663047041048)))) (node (node (node (node (lf 90119) (lf 7084360455804573614104) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 9372063014101892137072) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 114360215797796) (lf 6375989319) (lf 6375989319)) (lf 132507057856721)) (node (node (lf 9887652997285959254020) (lf 8265042150715703230492) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 129751499767816) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441861204) (lf 103365904662576) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1139548161054572732)) (node (node (lf 10268893331) (lf 9371954888128416448552) (lf 10268893331) (lf 10268893331)) (node (lf 137451705688218) (lf 129751768203276) (lf 137451705688218) (lf 137451705688218)) (node (lf 9003074083391570215076) (lf 8781695123058330501190) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178785)) (node (node (lf 2080563215) (lf 8855446060660679245876) (lf 2080563215) (lf 2080563215)) (node (lf 106115624272048) (lf 96766955749396) (lf 106115624272048) (lf 106115624272048)) (lf 1941613) (lf 3342687))) (node (node (node (lf 1409392645) (lf 9371954879332323426328) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 81372987424776) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948553) (lf 120957285662756) (lf 16174948553) (lf 16174948553)) (lf 8121131093)) (node (node (lf 11879424137) (lf 9372026939125384740892) (lf 11879424137) (lf 11879424137)) (node (lf 8855301943827497320616) (lf 6493947545257412608012) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140202833862815) (lf 8191345257408394657840) (lf 140202833862815) (lf 140202833862815)) (lf 8523817073)) (node (node (lf 84122707067016) (lf 9297969755648862617644) (lf 84122707067016) (lf 84122707067016)) (node (lf 95509714830349899919622172) (lf 90169483231246) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1071984270166999206) (lf 8781713149551467921500) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375413)) (node (node (lf 2080612377) (lf 8486403099391829803072) (lf 2080612377) (lf 2080612377)) (node (lf 1026937276696404100) (lf 8707863083279293595668) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139104396091565) (lf 3342701))) (node (node (node (lf 1543577607) (lf 8412471988117571960860) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 7231862342004387381256) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 120958896275516) (lf 117112149942421) (lf 117112149942421)) (lf 16443547829)) (node (node (lf 10403111059) (lf 8412490009113151242280) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 114358605185036) (lf 1515687) (lf 1515687)) (node (lf 794705) (lf 129754989428796) (lf 794705) (lf 794705)) (lf 14167666970339759226976)) (node (node (lf 4093878299) (lf 9150593961442522431532) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472861) (lf 107761669537806) (lf 139101174472861) (lf 139101174472861)) (lf 62129454227497) (lf 3342661)) (node (node (lf 1351717) (lf 9298276011418640646208) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 130852219371546) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735783) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 7084360458003596869660) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 7305757404690416893960) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211594469526) (lf 129755660517446) (lf 118211594469526) (lf 118211594469526)) (lf 16980598971)) (node (node (lf 99516339658901) (lf 9297996775047603634216) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 107761535320076) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 8191345268403510935620) (lf 57731139018789) (lf 57731139018789)) (lf 3293453)) (node (node (lf 51131384569877) (lf 8265042160611307880494) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325103) (lf 84672327663636) (lf 12819325103) (lf 12819325103)) (lf 136904835915945) (lf 3391829)) (node (node (lf 99517413499013) (lf 9372081006510169096264) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328519692063621130) (lf 120956614574106) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 62129856716849) (lf 8855148807692109463576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822284261949826400280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 5682227753418909384712) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989263) (lf 127554355527716) (lf 6375989263) (lf 6375989263)) (lf 8892402629997261095088)) (node (node (lf 9961593105863866925062) (lf 8265096193911231774748) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124826914795126824) (lf 8707908112678497615880) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839492374438441811996) (lf 8117450194722365145136) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8523735135)) (node (node (lf 10671546515) (lf 8855473075661373751336) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026781) (lf 8707854071681992327180) (lf 35738222026781) (lf 35738222026781)) (node (lf 57731273252903) (lf 127557308317776) (lf 57731273252903) (lf 57731273252903)) (lf 3375401)) (node (node (lf 87421577519247) (lf 9298239976024551850036) (lf 87421577519247) (lf 87421577519247)) (node (lf 680003) (lf 107762072190996) (lf 680003) (lf 680003)) (lf 59930565189677) (lf 3424613))) (node (node (node (lf 4630683653) (lf 9298275989428408090648) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 8781316786604770230280) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107619411) (lf 8781641061171104284708) (lf 6107619411) (lf 6107619411)) (lf 8389566517)) (node (node (lf 96766553849992) (lf 7379454321087469649950) (lf 96766553849992) (lf 96766553849992)) (node (lf 11363716799950966136852) (lf 90169349013516) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139653010940062) (lf 8781650074967428808752) (lf 139653010940062) (lf 139653010940062)) (lf 8523751489)) (node (node (lf 85232590831888008332066826) (lf 8265006130714777223212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187757) (lf 103363622961166) (lf 106115557187757) (lf 106115557187757)) (node (lf 62129454243941) (lf 8781713156148537688168) (lf 62129454243941) (lf 62129454243941)) (lf 3359031)) (node (node (lf 6509813785) (lf 9371846814931498893376) (lf 6509813785) (lf 6509813785)) (node (lf 98531217821732469624815622) (lf 90170288537626) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484269) (lf 3359091))) (node (node (node (lf 4764852231) (lf 6862963500321660567580) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865974057410596) (lf 103363220307976) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1098999269653364932) (lf 130854501072956) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1693419988130267192)) (node (node (lf 1220629) (lf 7379481348182792060968) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 127552744914956) (lf 1368215) (lf 1368215)) (node (lf 123709958095056) (lf 8781695117560772362300) (lf 123709958095056) (lf 123709958095056)) (lf 3252619)) (node (node (lf 51129237069845) (lf 9298239971626505338924) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401697964) (lf 120955809267726) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66528037642313) (lf 3342663)) (node (node (lf 55528357437477) (lf 9150593976835685220424) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 8191147086930162090010) (lf 57729796874249) (lf 57729796874249)) (lf 139654084813030) (lf 1080969471201927232))) (node (node (node (lf 9740205152083657170948) (lf 7084387479601361141788) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 8117450172732132589576) (lf 131403519221903) (lf 131403519221903)) (node (lf 8255152219) (lf 1802332) (lf 8255152219) (lf 8255152219)) (lf 68727732019293)) (node (node (lf 117110136348821) (lf 9150449844055423057960) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 8707745985290935238668) (lf 16711688377) (lf 16711688377)) (node (lf 107598678076773038304280612) (lf 8560289157077627813956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260687)) (node (node (lf 121506572230805) (lf 9298167915131978907694) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325167) (lf 103364025614356) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3539285)) (node (node (lf 8412490009117514285188) (lf 8855446079352376918102) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712269) (lf 8191345245313766752282) (lf 1712269) (lf 1712269)) (lf 7584194641) (lf 9297915701458217795608)))) (node (node (node (node (lf 1204359) (lf 7822320290746845429784) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 76974940848136) (lf 57727649128457) (lf 57727649128457)) (node (lf 1513262256791076936) (lf 96768029491236) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1666398940121808978)) (node (node (lf 11745353871) (lf 8855446047466539712540) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783081) (lf 8559928838321111941132) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332690001951) (lf 108863462883376) (lf 53332690001951) (lf 53332690001951)) (lf 140204511707358)) (node (node (lf 7895918115861830975622) (lf 9372026945722454507560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 8707908114877520871436) (lf 68723570860085) (lf 68723570860085)) (node (lf 13208337187768711561254) (lf 130856648556636) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3440941)) (node (node (lf 122608365592731) (lf 9298023806540972556346) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940565910847266882) (lf 108861583835156) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 13221568645) (lf 7895918118056491204636) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 7231817306008113594376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1744981) (lf 107763951239216) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 114361021612168) (lf 8265042151815214858270) (lf 114361021612168) (lf 114361021612168)) (node (lf 101716973625493) (lf 8117306059743079727116) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338141) (lf 8560172059089269456956) (lf 6510338141) (lf 6510338141)) (lf 8389599297)) (node (node (lf 102815008776339) (lf 9371810775139363586092) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399599773) (lf 127552879132686) (lf 103916399599773) (lf 103916399599773)) (lf 66528037642343) (lf 3522875)) (node (node (lf 6510092317) (lf 9150593972437638709312) (lf 6510092317) (lf 6510092317)) (node (lf 117661167575174) (lf 103364428267546) (lf 117661167575174) (lf 117661167575174)) (lf 62129856929839) (lf 3539315))) (node (node (node (lf 13355786375) (lf 8264916049926136627228) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 120955406614536) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653250196) (lf 120959433146436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712106168)) (node (node (lf 46732801187861) (lf 8412526037910170271784) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 8117360102938608271372) (lf 3825639465) (lf 3825639465)) (node (lf 15504023779) (lf 8117504248913009967172) (lf 15504023779) (lf 15504023779)) (lf 3178761)) (node (node (lf 1946329101) (lf 9372080991117006307372) (lf 1946329101) (lf 1946329101)) (node (lf 4362592287) (lf 130851414065166) (lf 4362592287) (lf 4362592287)) (lf 108807456308923179341512744) (lf 3342667)) (node (node (lf 125905424130211) (lf 9150611991234194735176) (lf 125905424130211) (lf 125905424130211)) (node (lf 128106595147913) (lf 7231970438291049119770) (lf 128106595147913) (lf 128106595147913)) (lf 139654017630382) (lf 6346382606463792283672))) (node (node (node (lf 7379454317793297612932) (lf 7822284264148849655836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410598) (lf 8781532959386884407304) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8255135771) (lf 122060555403356) (lf 8255135771) (lf 8255135771)) (lf 68727329366109)) (node (node (lf 7822230218758660702340) (lf 8412616109902717845544) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405299277976) (lf 8707754992490189996044) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307766132901) (lf 8781713136357328388164) (lf 130307766132901) (lf 130307766132901)) (lf 3227925)) (node (node (lf 121508719730837) (lf 8264979113515059462196) (lf 121508719730837) (lf 121508719730837)) (node (lf 532541) (lf 1212436) (lf 532541) (lf 532541)) (lf 8855486620552901755048) (lf 3490135)) (node (node (lf 2751782947) (lf 9372026976508780085344) (lf 2751782947) (lf 2751782947)) (node (lf 1941725) (lf 8707863086577828479002) (lf 1941725) (lf 1941725)) (lf 7584161841) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 90117) (lf 8264925054926368129048) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 9298240002412830916708) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 103365099356196) (lf 6376005711) (lf 6376005711)) (lf 132507192074449)) (node (node (lf 1206980094170578948) (lf 9150449837458353291292) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 120955406614536) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555767837) (lf 130856782774366) (lf 53332555767837) (lf 53332555767837)) (lf 139104664395965)) (node (node (lf 5838675991) (lf 8855446054063609479208) (lf 5838675991) (lf 5838675991)) (node (lf 104466222637210) (lf 120955675049996) (lf 104466222637210) (lf 104466222637210)) (node (lf 134705543946405) (lf 8781641079862801956934) (lf 134705543946405) (lf 134705543946405)) (lf 3162395)) (node (node (lf 2080595991) (lf 8412580087702768582708) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305118384) (lf 130851816718356) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315742819) (lf 3162463))) (node (node (node (lf 1409359877) (lf 8855446045267516456984) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 78074452492296) (lf 128104447402149) (lf 128104447402149)) (node (lf 1843409) (lf 8117450188125295378468) (lf 1843409) (lf 1843409)) (lf 2056403)) (node (node (lf 11879440521) (lf 9150611967044938924060) (lf 11879440521) (lf 11879440521)) (node (lf 16174686381) (lf 8117234002149041668108) (lf 16174686381) (lf 16174686381)) (node (lf 105785658228184424664121374) (lf 127555160834096) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523849841)) (node (node (lf 10330428896601853558792) (lf 8855220876281263800364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311917) (lf 84671925010446) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608413863) (lf 8707863122861712195676) (lf 128108608413863) (lf 128108608413863)) (lf 3211569)) (node (node (lf 999903581552459926) (lf 9298239979323086733370) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369576645) (lf 130851816718356) (lf 15369576645) (lf 15369576645)) (lf 13429788193594314358828) (lf 3195245))) (node (node (node (lf 13221798021) (lf 7084306414808068325404) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 8707556831907562078216) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509879316) (lf 107764756545596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549845)) (node (node (lf 10134659219) (lf 6420241649148895789096) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 96766418878476) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321745) (lf 120958896275516) (lf 6510321745) (lf 6510321745)) (lf 8121098305)) (node (node (lf 1286173) (lf 8855392013067104190508) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 8707655914397899292686) (lf 139101174472885) (lf 139101174472885)) (lf 57731273269289) (lf 3195205)) (node (node (lf 11208532131) (lf 9150666030031676768320) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 122056126218266) (lf 40136939708425) (lf 40136939708425)) (lf 110620845065368920025317422) (lf 3187075))) (node (node (node (lf 13356032135) (lf 7084333436405832597532) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 7231916385199915925512) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 1622086) (lf 118211661586583) (lf 118211661586583)) (lf 8389615675)) (node (node (lf 83418980840616371656237060) (lf 8412553059507934543912) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639529) (lf 8117414146134136815628) (lf 8120639529) (lf 8120639529)) (node (lf 55531981545509) (lf 127556503011396) (lf 55531981545509) (lf 55531981545509)) (lf 3195149)) (node (node (lf 6241624093) (lf 9297996778346138517550) (lf 6241624093) (lf 6241624093)) (node (lf 12953575599) (lf 8781713106670514438158) (lf 12953575599) (lf 12953575599)) (lf 132506789404873) (lf 3293521)) (node (node (lf 95119098552453) (lf 9372026963314640552008) (lf 95119098552453) (lf 95119098552453)) (node (lf 876623) (lf 8707745992987516633114) (lf 876623) (lf 876623)) (lf 62129856913489) (lf 7084261376612771282968)))) (node (node (node (node (lf 155655) (lf 8264952076524132401176) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 9372081028500401651824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 1343524) (lf 7449731143) (lf 7449731143)) (lf 132507057856689)) (node (node (lf 1417357) (lf 8855337961075482624028) (lf 1417357) (lf 1417357)) (node (lf 62125695672361) (lf 8560280116893024223240) (lf 62125695672361) (lf 62125695672361)) (node (lf 12839366271999406669852) (lf 7305793455477668479024) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1139548160517701820)) (node (node (lf 10671562903) (lf 8855464068462118993960) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 130851279847436) (lf 1548349) (lf 1548349)) (node (lf 9003074085041038983332) (lf 8781713137456840015942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211553)) (node (node (lf 4228112399) (lf 9298167918430513791028) (lf 4228112399) (lf 4228112399)) (node (lf 106115490054320) (lf 8560081965106489327636) (lf 106115490054320) (lf 106115490054320)) (lf 62129722712165) (lf 3514795))) (node (node (node (lf 2483134469) (lf 9150666008041444212760) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 81372987424776) (lf 128104984289445) (lf 128104984289445)) (node (lf 16175079633) (lf 127554355527716) (lf 16175079633) (lf 16175079633)) (lf 8121131061)) (node (node (lf 14026907785) (lf 9298275991627431346204) (lf 14026907785) (lf 14026907785)) (node (lf 1482805) (lf 6936669403027247153164) (lf 1482805) (lf 1482805)) (node (lf 140202699579551) (lf 8560280138883256778800) (lf 140202699579551) (lf 140202699579551)) (lf 8523817057)) (node (node (lf 101165338640532) (lf 7084387488397454164012) (lf 101165338640532) (lf 101165338640532)) (node (lf 95509714816837451367415836) (lf 7231862345302922264590) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1044962122311188646) (lf 8707908159957497610334) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391797)) (node (node (lf 4362330141) (lf 8855337980866691924032) (lf 4362330141) (lf 4362330141)) (node (lf 1630279) (lf 8707908119275567382548) (lf 1630279) (lf 1630279)) (lf 16175177901) (lf 3285391))) (node (node (node (lf 2617319431) (lf 8855193845887406506012) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 8117306057544056471560) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330671253) (lf 122058407919676) (lf 121510330671253) (lf 121510330671253)) (lf 16443416757)) (node (node (lf 14161207443) (lf 8855211866882985787432) (lf 14161207443) (lf 14161207443)) (node (lf 1515671) (lf 1146892) (lf 1515671) (lf 1515671)) (node (lf 123709958095056) (lf 130854501072956) (lf 123709958095056) (lf 123709958095056)) (lf 14167666970339222224960)) (node (node (lf 6241361947) (lf 9298167914032467279916) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971885) (lf 8560172033800502018062) (lf 139100905971885) (lf 139100905971885)) (lf 66527500738633) (lf 3162439)) (node (node (lf 29139809902627) (lf 9372062987713613070400) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874309) (lf 7231916395095520575514) (lf 57729796874309) (lf 57729796874309)) (lf 132507192058031) (lf 3277185))) (node (node (node (lf 9740205143286557491204) (lf 8264952078723155656732) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 8117414143935113560072) (lf 131403519221927) (lf 131403519221927)) (node (lf 122060220711062) (lf 1704016) (lf 122060220711062) (lf 122060220711062)) (lf 17114816699)) (node (node (lf 117108525703317) (lf 7379562412976084877352) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622837) (lf 8117450174931155845132) (lf 16711622837) (lf 16711622837)) (node (lf 64328745918533) (lf 8560280149878373056580) (lf 64328745918533) (lf 64328745918533)) (lf 3326221)) (node (node (lf 51131384569869) (lf 8855337970971087274030) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 8117261028144852451348) (lf 12819325087) (lf 12819325087)) (lf 128108608430249) (lf 3424597)) (node (node (lf 125906229436549) (lf 8855446078252865290324) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712325) (lf 122056126218266) (lf 1712325) (lf 1712325)) (lf 7584194665) (lf 6346436649659320827928)))) (node (node (node (node (lf 1106053) (lf 8265006119719660945432) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 6051162634893771505672) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731087) (lf 129753378816036) (lf 7449731087) (lf 7449731087)) (lf 1085498367919390896)) (node (node (lf 9961593105864873598986) (lf 9298113862040845713436) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124835161333678124) (lf 8781713103371979554824) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1826911) (lf 8560172052492199690288) (lf 1826911) (lf 1826911)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 9150620980841263448104) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 8781641047976964751372) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029808365639) (lf 122060555403356) (lf 61029808365639) (lf 61029808365639)) (lf 3408169)) (node (node (lf 122606218076311) (lf 8265006138411358617658) (lf 122606218076311) (lf 122606218076311)) (node (lf 811075) (lf 8560172037099036901396) (lf 811075) (lf 811075)) (lf 68726792478765) (lf 3457381))) (node (node (node (lf 4630814725) (lf 9372062965723380514840) (lf 4630814725) (lf 4630814725)) (node (lf 128105521225897) (lf 6051225685288554807304) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430150867) (lf 8781650068370359042084) (lf 14430150867) (lf 14430150867)) (lf 7852564565)) (node (node (lf 114358739894408) (lf 7379562407478526738462) (lf 114358739894408) (lf 114358739894408)) (node (lf 11363716797751741415444) (lf 6936714439023520940044) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 139652943757470) (lf 8781713125362212110384) (lf 139652943757470) (lf 139652943757470)) (lf 8523620417)) (node (node (lf 85232590957988797898440714) (lf 8855301941074556616748) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187741) (lf 107761669537806) (lf 106115557187741) (lf 106115557187741)) (lf 66527500755045) (lf 3424567)) (node (node (lf 6510092319) (lf 8855392024062220468288) (lf 6510092319) (lf 6510092319)) (node (lf 127008023060679) (lf 7231862351899992031258) (lf 127008023060679) (lf 127008023060679)) (lf 1135039063399366828) (lf 3391859))) (node (node (node (lf 9597689991) (lf 7084324429206577840156) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 107761266884616) (lf 103915728511141) (lf 103915728511141)) (node (lf 990909030104334484) (lf 108864805060676) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905641238713)) (node (node (lf 29139004497941) (lf 8412499016312405999656) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465954029718) (lf 129751768203276) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101296848) (lf 108864805060676) (lf 15101296848) (lf 15101296848)) (lf 3318163)) (node (node (lf 33537051025421) (lf 9372026947921477763116) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401632412) (lf 122055320911886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66528037642281) (lf 3162443)) (node (node (lf 55528894308389) (lf 9298167929425630068808) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147973) (lf 8560081968405024210970) (lf 128106595147973) (lf 128106595147973)) (lf 131957436235950) (lf 1080987063388209219))) (node (node (node (lf 11342651529) (lf 8264979100320919928860) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 8191237149027105013768) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 1900648) (lf 6241869851) (lf 6241869851)) (lf 8389501021)) (node (node (lf 6641530511650192507012) (lf 9298023796645367906344) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416524441) (lf 108861046964236) (lf 12416524441) (lf 12416524441)) (node (lf 128108474425509) (lf 8707863109667572662340) (lf 128108474425509) (lf 128108474425509)) (lf 3326223)) (node (node (lf 103914386186381) (lf 9150666020136072118318) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 107762072190996) (lf 17114325151) (lf 17114325151)) (lf 136904835670185) (lf 3359063)) (node (node (lf 8412526037914533249156) (lf 8855473106447699329120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1810629) (lf 8560280126788628873242) (lf 1810629) (lf 1810629)) (lf 7584194609) (lf 6420241640352802766872)))) (node (node (node (node (lf 1335431) (lf 8265042148516679974936) (lf 1335431) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 8117197971152999383048) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1513271052884099144) (lf 8117360116132747804708) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2056437)) (node (node (lf 95668115988614) (lf 9150593952646429409308) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702697) (lf 5682263784414951669772) (lf 11879702697) (lf 11879702697)) (node (lf 69825498701855) (lf 114361021104176) (lf 69825498701855) (lf 69825498701855)) (lf 140204511707326)) (node (node (lf 1253401) (lf 9298275998224501112872) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 8781695091172493295628) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777123) (lf 127558247841886) (lf 131407277777123) (lf 131407277777123)) (lf 3408175)) (node (node (lf 122606218043535) (lf 8855446063959214129210) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868501719538221060) (lf 8707754996888236507156) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13429788193594314408036) (lf 3506535))) (node (node (node (lf 10000375941) (lf 8264852999531353325596) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 7305604282303086018568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132995625029) (lf 1441840) (lf 51132995625029) (lf 51132995625029)) (lf 16712114405)) (node (node (lf 114361021595784) (lf 8855337962174994251806) (lf 114361021595784) (lf 114361021595784)) (node (lf 103915996881045) (lf 8191093036038052151308) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338141) (lf 8781532987974186729532) (lf 6510338141) (lf 6510338141)) (lf 8389533793)) (node (node (lf 86871888846994) (lf 8265042159511796252716) (lf 86871888846994) (lf 86871888846994)) (node (lf 139100906021037) (lf 129751902421006) (lf 139100906021037) (lf 139100906021037)) (lf 62129454243913) (lf 3309885)) (node (node (lf 6510092313) (lf 9298167925027583557696) (lf 6510092313) (lf 6510092313)) (node (lf 126457260597382) (lf 107762474844186) (lf 126457260597382) (lf 126457260597382)) (lf 62129856897071) (lf 3252619))) (node (node (node (lf 10134610055) (lf 8855211860285916020764) (lf 10134610055) (lf 10134610055)) (node (lf 1062946280693858444) (lf 122054918258696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 122058944790596) (lf 1761367) (lf 1761367)) (lf 136905574121656)) (node (node (lf 83417800140907063963435012) (lf 8855247895680004816936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 8191147079233580695564) (lf 3825639449) (lf 3825639449)) (node (lf 15504007331) (lf 8560226106682844512324) (lf 15504007331) (lf 15504007331)) (lf 3211529)) (node (node (lf 4093878293) (lf 6862999539014284247086) (lf 4093878293) (lf 4093878293)) (node (lf 4228341807) (lf 8560280120191559106574) (lf 4228341807) (lf 4228341807)) (lf 132506789404901) (lf 3178833)) (node (node (lf 99517413499043) (lf 8855473093253559795784) (lf 99517413499043) (lf 99517413499043)) (node (lf 128106595131529) (lf 103364428267546) (lf 128106595131529) (lf 128106595131529)) (lf 1974385) (lf 7084252369413516525592))) (node (node (node (lf 106507) (lf 8265006121918684200988) (lf 106507) (lf 106507)) (node (lf 1071961176664227982) (lf 108860778528776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 127558113624156) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 7822230220957683957892) (lf 8486403086197690269736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 114358605185036) (lf 1531963) (lf 1531963)) (node (lf 134705812644005) (lf 114362497499206) (lf 134705812644005) (lf 134705812644005)) (lf 3277077)) (node (node (lf 990878240020267148) (lf 9297996781644673400884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532529) (lf 120956211920916) (lf 532529) (lf 532529)) (lf 9150634525732254580904) (lf 3539287)) (node (node (lf 3154452519) (lf 9298276029010826690656) (lf 3154452519) (lf 3154452519)) (node (lf 1810573) (lf 8707908122574102265882) (lf 1810573) (lf 1810573)) (lf 62129454063665) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 155653) (lf 9150368770466037219352) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 9150666050922397696102) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 107763145932836) (lf 7449747535) (lf 7449747535)) (lf 132507192074417)) (node (node (lf 1206988890263601156) (lf 9298023790048298139676) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695688745) (lf 122054918258696) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 129757942218856) (lf 68725987057693) (lf 68725987057693)) (lf 1139548161054703836)) (node (node (lf 5838659603) (lf 9150593959243499175976) (lf 5838659603) (lf 5838659603)) (node (lf 137451705696443) (lf 122055186694156) (lf 137451705696443) (lf 137451705696443)) (node (lf 9003074085041039229124) (lf 8707863110767084290118) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163)) (node (node (lf 2080595983) (lf 8855301945472603127860) (lf 2080595983) (lf 2080595983)) (node (lf 106115624304824) (lf 7231916391796985692180) (lf 106115624304824) (lf 106115624304824)) (lf 8255283307) (lf 3211615))) (node (node (node (lf 2483101701) (lf 9150593950447406153752) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 6936615357632695353352) (lf 128104984289447) (lf 128104984289447)) (node (lf 1974481) (lf 8191237164420267802660) (lf 1974481) (lf 1974481)) (lf 1859795)) (node (node (lf 14026924169) (lf 9150666010240467468316) (lf 14026924169) (lf 14026924169)) (node (lf 12953460905) (lf 8559955859918876213260) (lf 12953460905) (lf 12953460905)) (node (lf 105785658228184424395685918) (lf 129754184122416) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8523849825)) (node (node (lf 84122774184073) (lf 6862999537914772619308) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661785629) (lf 6936669404126758780942) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407143526599) (lf 8781650099156684619868) (lf 131407143526599) (lf 131407143526599)) (lf 3244337)) (node (node (lf 999903581552459918) (lf 8265042170506912530496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377215173) (lf 8560280123490093989908) (lf 125908377215173) (lf 125908377215173)) (lf 16175177957) (lf 3244397))) (node (node (node (lf 1105927) (lf 7379454319987958022172) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 8781343808202534502408) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308434414017740820) (lf 108864268189756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980549813)) (node (node (lf 10403094675) (lf 7084324435803647606824) (lf 10403094675) (lf 10403094675)) (node (lf 1396149973103722518) (lf 103363488743436) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6510321745) (lf 122058407919676) (lf 6510321745) (lf 6510321745)) (lf 8120967233)) (node (node (lf 1946378261) (lf 9298113870836938735660) (lf 1946378261) (lf 1946378261)) (node (lf 106115557073053) (lf 103363622961166) (lf 106115557073053) (lf 106115557073053)) (lf 66528037642341) (lf 3227973)) (node (node (lf 15235063971) (lf 9298239982621621616704) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 127553684439066) (lf 57729796874311) (lf 57729796874311)) (lf 110621361578709332567638062) (lf 3219847))) (node (node (node (lf 1122313) (lf 8855220867485170778140) (lf 1122313) (lf 1122313)) (node (lf 11142112670088899641358) (lf 96766150443016) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609976533143) (lf 120959567364166) (lf 122609976533143) (lf 122609976533143)) (lf 8255135803)) (node (node (lf 99516071190675) (lf 8855274917277769089064) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 8191201122429109239820) (lf 12953526453) (lf 12953526453)) (node (lf 59930430971973) (lf 129755526299716) (lf 59930430971973) (lf 59930430971973)) (lf 3244301)) (node (node (lf 33537050976269) (lf 7379562416274619760686) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575583) (lf 84672327663636) (lf 12953575583) (lf 12953575583)) (lf 132506789404841) (lf 3342673)) (node (node (lf 125905692598437) (lf 9298276015816687157320) (lf 125905692598437) (lf 125905692598437)) (node (lf 647179) (lf 8781532969282489057306) (lf 647179) (lf 647179)) (lf 7584211025) (lf 7379409281792660979736)))) (node (node (node (node (lf 548871) (lf 9150395792063801491480) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 9372081032898448162936) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 120957285662756) (lf 5302181903) (lf 5302181903)) (lf 132506789224625)) (node (node (lf 1171471) (lf 9150485866255372320796) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 8707854069482969071624) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441861148) (lf 7674728336952530599984) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1139544861982818492)) (node (node (lf 10268893319) (lf 9150611973642008690728) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 8191345237617185357836) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 120960238452816) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 6375596047) (lf 8855464075059188760628) (lf 6375596047) (lf 6375596047)) (node (lf 565315) (lf 8707655917696434176020) (lf 565315) (lf 565315)) (lf 68727060930667) (lf 3375461))) (node (node (node (lf 4630618117) (lf 9298239960631389061144) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 8559955857719852957704) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 129753378816036) (lf 5839167571) (lf 5839167571)) (lf 8389566565)) (node (node (lf 14027202701) (lf 9372062967922403770396) (lf 14027202701) (lf 14027202701)) (node (lf 11363464596172608667668) (lf 84671790792716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 139653010940118) (lf 8707854091473201627184) (lf 139653010940118) (lf 139653010940118)) (lf 8523817025)) (node (node (lf 101165338640520) (lf 9297996777246626889772) (lf 101165338640520) (lf 101165338640520)) (node (lf 95509714830349899516968988) (lf 90169483231246) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1071983720075411622) (lf 8781695136252470034526) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473717)) (node (node (lf 6509813789) (lf 9150485886046581620800) (lf 6509813789) (lf 6509813789)) (node (lf 98530627489893313900199942) (lf 8781695095570539806740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484325) (lf 3309935))) (node (node (node (lf 4764803079) (lf 9150341751067296202780) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 8191093033839028895752) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206549) (lf 127555966140476) (lf 134705007206549) (lf 134705007206549)) (lf 2039929)) (node (node (lf 14161240211) (lf 9297933724652820332584) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 120955675049996) (lf 1564839) (lf 1564839)) (node (lf 123709958095056) (lf 8191345264005464424508) (lf 123709958095056) (lf 123709958095056)) (lf 14167657960940944228416)) (node (node (lf 15944730714125) (lf 9371954890327439704108) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905906333) (lf 8707745986390446866446) (lf 139100905906333) (lf 139100905906333)) (lf 66527500738601) (lf 3211591)) (node (node (lf 55528357404707) (lf 9372081002112122585152) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120437257) (lf 96767358402586) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735727) (lf 3309953))) (node (node (node (lf 9740205152082650513412) (lf 9150395794262824747036) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 7305793433487435923464) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376104027) (lf 120960238452816) (lf 6376104027) (lf 6376104027)) (lf 139654890217658)) (node (node (lf 99516071190661) (lf 8265006128515753967656) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526441) (lf 8191237151226128269324) (lf 12953526441) (lf 12953526441)) (node (lf 59930162274341) (lf 8707854102468317904964) (lf 59930162274341) (lf 59930162274341)) (lf 3162383)) (node (node (lf 86322065875085) (lf 8855446057362144362542) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325179) (lf 90169885884436) (lf 17114325179) (lf 17114325179)) (lf 132506789388489) (lf 3473749)) (node (node (lf 6641602578041397330052) (lf 9150593983432754987092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1810641) (lf 127553684439066) (lf 1810641) (lf 1810641)) (lf 62129722695761) (lf 8264898033328603856920)))) (node (node (node (node (lf 1204357) (lf 8855301930079440338968) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 76974940848136) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 130852890460196) (lf 1712209) (lf 1712209)) (lf 1085497268139327664)) (node (node (lf 10671480967) (lf 8265105201110486532124) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333661736) (lf 78074720927756) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53332690034719) (lf 8707746005082144538672) (lf 53332690034719) (lf 53332690034719)) (lf 140204578824383)) (node (node (lf 14429708439) (lf 9150666016837537234984) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 8560289126291302236172) (lf 33539064504365) (lf 33539064504365)) (node (lf 61029808136231) (lf 127558113624156) (lf 61029808136231) (lf 61029808136231)) (lf 3457321)) (node (node (lf 105014032031887) (lf 8412580091001303466042) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 8707745989688981749780) (lf 1613893) (lf 1613893)) (lf 68727060930661) (lf 3359079))) (node (node (node (lf 10000343173) (lf 9372080980121890029592) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289417) (lf 84671522357256) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430134419) (lf 8781713118765142343716) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 936845489046913160) (lf 8265006123018195828766) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 103916265447589) (lf 7231862344203410636812) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843297) (lf 7305793462074738245692) (lf 1843297) (lf 1843297)) (lf 8389599345)) (node (node (lf 87421711769747) (lf 9150449846254446313516) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472891) (lf 1163278) (lf 139101174472891) (lf 139101174472891)) (lf 57731273498697) (lf 3473719)) (node (node (lf 4362313753) (lf 8412724209487914467392) (lf 4362313753) (lf 4362313753)) (node (lf 127008023044231) (lf 8117306067439661121562) (lf 127008023044231) (lf 127008023044231)) (lf 1957999) (lf 3473779))) (node (node (node (lf 10134560903) (lf 7379472334386467536924) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 114358336749576) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269653364884) (lf 114362363281476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712106216)) (node (node (lf 46731190542357) (lf 6862999535715749363752) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 130851279847436) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 8117459212916736180292) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 51129237069837) (lf 9298276000423524368428) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298010295745849426076) (lf 127552879132686) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 62129453998121) (lf 3195211)) (node (node (lf 95119098552483) (lf 9371954905720602493000) (lf 95119098552483) (lf 95119098552483)) (node (lf 110514274869385) (lf 8707655920994969059354) (lf 110514274869385) (lf 110514274869385)) (lf 139654084812974) (lf 1144037459110920203))) (node (node (node (lf 13490135177) (lf 9297996768450533867548) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 8560172030501967134728) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 1933420) (lf 6376087579) (lf 6376087579)) (lf 8389500989)) (node (node (lf 7822122132367603810436) (lf 9371810772940340330536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622825) (lf 8117459182130410602508) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681061) (lf 8707908145663846449220) (lf 130307497681061) (lf 130307497681061)) (lf 3358995)) (node (node (lf 121508719730843) (lf 9298276001523035996206) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 108861583835156) (lf 1581121) (lf 1581121)) (lf 9150666052579048063176) (lf 3408215)) (node (node (lf 8412526040113556504708) (lf 9150666047623862812768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1941701) (lf 8707854079378573721626) (lf 1941701) (lf 1941701)) (lf 62129722499121) (lf 7084324427007554584600)))) (node (node (node (node (lf 1335443) (lf 9298059816646293913624) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 8190984947447971807240) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1513271053890756686) (lf 8191147092427720228900) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007267)) (node (node (lf 9597722761) (lf 9298167905236374257692) (lf 9597722761) (lf 9597722761)) (node (lf 12953460911) (lf 81373255860236) (lf 12953460911) (lf 12953460911)) (node (lf 69825364418591) (lf 8117504237917893689392) (lf 69825364418591) (lf 69825364418591)) (lf 140204511576254)) (node (node (lf 1677910025) (lf 9372062974519473537064) (lf 1677910025) (lf 1677910025)) (node (lf 35738221977645) (lf 8781713105571002810380) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108608643271) (lf 129757271130206) (lf 128108608643271) (lf 128108608643271)) (lf 3440943)) (node (node (lf 122608365592719) (lf 9298167921729048674362) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940559313576148996) (lf 120956211920916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13429734148749317144620) (lf 3539303))) (node (node (node (lf 11074117765) (lf 9371657643955939688476) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 84671522357256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734814781461) (lf 120958090969136) (lf 46734814781461) (lf 46734814781461)) (lf 16712114389)) (node (node (lf 1204243) (lf 8855446048566051340318) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 8560027917512914272268) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510338129) (lf 108864268189756) (lf 6510338129) (lf 6510338129)) (lf 8389533761)) (node (node (lf 102265185861787) (lf 8855337969871575646252) (lf 102265185861787) (lf 102265185861787)) (node (lf 139100906021021) (lf 130851414065166) (lf 139100906021021) (lf 139100906021021)) (lf 62129454243881) (lf 3350935)) (node (node (lf 1297089471254331416) (lf 9371954901322555981888) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 126458200121478) (lf 114359544709146) (lf 126458200121478) (lf 126458200121478)) (lf 69826572574767) (lf 3375481))) (node (node (node (lf 11208351879) (lf 9150359765465805717532) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877965025420) (lf 127552476479496) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1540282755446358038) (lf 127556503011396) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16712007864)) (node (node (lf 83418980732527781374738436) (lf 9150395800859894513704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 8707655913298387664908) (lf 8120639541) (lf 8120639541)) (node (lf 126459139874978) (lf 8781587035567761784900) (lf 126459139874978) (lf 126459139874978)) (lf 3227913)) (node (node (lf 6241361941) (lf 9150395804158429397038) (lf 6241361941) (lf 6241361941)) (node (lf 4228243487) (lf 8707854072781503954958) (lf 4228243487) (lf 4228243487)) (lf 136904835916005) (lf 3211601)) (node (node (lf 125905692565667) (lf 9150620998433449492552) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560226109437932765320) (lf 8117414153830718210074) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584211053) (lf 7822122132363240767512))) (node (node (node (lf 122891) (lf 8412580074508629049372) (lf 122891) (lf 122891)) (node (lf 1450033) (lf 8117459179931387346952) (lf 1450033) (lf 1450033)) (node (lf 53332555817045) (lf 129757136912476) (lf 53332555817045) (lf 53332555817045)) (lf 139105067180221)) (node (node (lf 7822230220957885309060) (lf 8855337967672552390696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1414197357364871227) (lf 8117504218126684389388) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 128108474179749) (lf 120959567364166) (lf 128108474179749) (lf 128108474179749)) (lf 3326229)) (node (node (lf 990895282651873420) (lf 7379562419573154644020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691421873) (lf 122055723565076) (lf 106115691421873) (lf 106115691421873)) (lf 9150666052579047833768) (lf 3195229)) (node (node (lf 6912548903) (lf 9372063005305799114848) (lf 6912548903) (lf 6912548903)) (node (lf 1941645) (lf 8781695098869074690074) (lf 1941645) (lf 1941645)) (lf 7583965233) (lf 8855211858086892765208))))) (node (node (node (node (node (lf 548869) (lf 9297942723055982067736) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 9298276037806919712880) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 108862657576996) (lf 5436465167) (lf 5436465167)) (lf 132507191877809)) (node (node (lf 1206988891270258698) (lf 9371810766343270563868) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 62126769446959) (lf 127552476479496) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718556701) (lf 130857453863016) (lf 68725718556701) (lf 68725718556701)) (lf 1139548161054703804)) (node (node (lf 5838725143) (lf 9298167911833444024360) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261210) (lf 127552744914956) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8707908163813707907236) (lf 8707908146763358076998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277083)) (node (node (lf 6375596059) (lf 9298023803242437673012) (lf 6375596059) (lf 6375596059)) (node (lf 106115624304816) (lf 7305703368091958116372) (lf 106115624304816) (lf 106115624304816)) (lf 8255299691) (lf 3318163))) (node (node (node (lf 4630585349) (lf 9298167903037351002136) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 8707502788712033533960) (lf 101716705222821) (lf 101716705222821)) (node (lf 15101206729) (lf 108862657576996) (lf 15101206729) (lf 15101206729)) (lf 137455329886418)) (node (node (lf 14027202703) (lf 9298239962830412316700) (lf 14027202703) (lf 14027202703)) (node (lf 16174817457) (lf 84671790792716) (lf 16174817457) (lf 16174817457)) (node (lf 123710025162911) (lf 130853695766576) (lf 123710025162911) (lf 123710025162911)) (lf 8523849793)) (node (node (lf 101715094446217) (lf 7084360466799689891884) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570810925) (lf 84671925010446) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143297191) (lf 8707908158857985982556) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)) (node (node (lf 999903581552427150) (lf 8412616123096857378880) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15369674949) (lf 8707854076080038838292) (lf 15369674949) (lf 15369674949)) (lf 16980517101) (lf 3309933))) (node (node (node (lf 1006706695) (lf 8264898035527627112476) (lf 1006706695) (lf 1006706695)) (node (lf 59927477755949) (lf 90169080578056) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510330785941) (lf 1540156) (lf 121510330785941) (lf 121510330785941)) (lf 16443547861)) (node (node (lf 14161191059) (lf 8264916056523206393896) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 107761535320076) (lf 1564857) (lf 1564857)) (node (lf 794717) (lf 127555966140476) (lf 794717) (lf 794717)) (lf 7584096321)) (node (node (lf 1946378253) (lf 8855446056262632734764) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472877) (lf 8560136005003482988558) (lf 139101174472877) (lf 139101174472877)) (lf 62129454227529) (lf 3260741)) (node (node (lf 124255955353763) (lf 9372026958916594040896) (lf 124255955353763) (lf 124255955353763)) (node (lf 44535120453641) (lf 129752707727386) (lf 44535120453641) (lf 44535120453641)) (lf 110621361578709332299202606) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 6862999529118679597084) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567662002214) (lf 7231970428395444469768) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122060220809366) (lf 127556637229126) (lf 122060220809366) (lf 122060220809366)) (lf 17114833147)) (node (node (lf 99516339626131) (lf 9150422822457658785832) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622761) (lf 8560136003903971360780) (lf 12416622761) (lf 12416622761)) (node (lf 59930430971941) (lf 130855037943876) (lf 59930430971941) (lf 59930430971941)) (lf 3260685)) (node (node (lf 51129237020685) (lf 9298023799943902789678) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 6936669407425293664276) (lf 17114341567) (lf 17114341567)) (lf 136904835915977) (lf 3375445)) (node (node (lf 125905424130181) (lf 9372062992111659581512) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 8707755000186771390490) (lf 876635) (lf 876635)) (lf 7584210993) (lf 8264852997332330070040)))) (node (node (node (node (lf 548883) (lf 7379562404179991855128) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 5460866824533992112136) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 122056797306916) (lf 7449862223) (lf 7449862223)) (lf 1085498367919587504)) (node (node (lf 9961593097067773902854) (lf 9298059818845317169180) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11215908654132681343016) (lf 8560289124092278980616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839492372788973043740) (lf 107763951239216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2089087)) (node (node (lf 14429659287) (lf 9298185926231953539112) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026797) (lf 8560280119092047478796) (lf 35738222026797) (lf 35738222026797)) (node (lf 61029942616135) (lf 122059750096976) (lf 61029942616135) (lf 61029942616135)) (lf 3326241)) (node (node (lf 52228882915343) (lf 9150666023434607001652) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 8117414150532183326740) (lf 581699) (lf 581699)) (lf 68726792478821) (lf 3391845))) (node (node (node (lf 2483200005) (lf 9372026936926361485336) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 8707529810309797806088) (lf 128105521160357) (lf 128105521160357)) (node (lf 6107603027) (lf 8707854084876131860516) (lf 6107603027) (lf 6107603027)) (lf 8389566549)) (node (node (lf 14027202697) (lf 9372080982320913285148) (lf 14027202697) (lf 14027202697)) (node (lf 11363716799950966136868) (lf 8117261023746805940236) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 123160269340830) (lf 8781641067768174051376) (lf 123160269340830) (lf 123160269340830)) (lf 8523751521)) (node (node (lf 101165338624136) (lf 7379562415175108132908) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115557187765) (lf 96766553096206) (lf 106115557187765) (lf 106115557187765)) (node (lf 1908841) (lf 8781713150650979549278) (lf 1908841) (lf 1908841)) (lf 3522869)) (node (node (lf 4362330137) (lf 9298059838636526469184) (lf 4362330137) (lf 4362330137)) (node (lf 98531217785703672605851654) (lf 8781713109969049321492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676909) (lf 3482023))) (node (node (node (lf 1543626759) (lf 6641602571436743295004) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 8560027915313891016712) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470204565) (lf 129754989428796) (lf 134704470204565) (lf 134704470204565)) (lf 8121032761)) (node (node (lf 945840594210685075) (lf 9371720700947792756776) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564823) (lf 122055186694156) (lf 1564823) (lf 1564823)) (node (lf 15101313244) (lf 8781641074365243818044) (lf 15101313244) (lf 15101313244)) (lf 3162371)) (node (node (lf 33537051025429) (lf 9150666019036560490540) (lf 33537051025429) (lf 33537051025429)) (node (lf 7084401006900703232156) (lf 108861181181966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 57731139051561) (lf 3227975)) (node (node (lf 29140078370853) (lf 8855446071655795523656) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 8117360110635189665818) (lf 57729259970569) (lf 57729259970569)) (lf 140203773452463) (lf 864774695835664408))) (node (node (node (lf 9740205152083657170950) (lf 9297969746852769595420) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 107761266884616) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869907) (lf 122059750096976) (lf 6241869907) (lf 6241869907)) (lf 2072701)) (node (node (lf 117110136316053) (lf 8855301938875533361192) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 8560172032700990390284) (lf 12953526425) (lf 12953526425)) (node (lf 64328208785445) (lf 8781641078763290329156) (lf 64328208785445) (lf 64328208785445)) (lf 3211535)) (node (node (lf 103914386186389) (lf 9150593962542034059310) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819226783) (lf 96766955749396) (lf 12819226783) (lf 12819226783)) (lf 136904835899561) (lf 3490133)) (node (node (lf 8412526040113757855906) (lf 9298167936022699835476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1941713) (lf 129752707727386) (lf 1941713) (lf 1941713)) (lf 62129722695729) (lf 9150341748868272947224)))) (node (node (node (node (lf 1335429) (lf 9298023787849274884120) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 7231754255613330292744) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078771784) (lf 7231916400593078714404) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 811091)) (node (node (lf 11745222791) (lf 9371909845535072895004) (lf 11745222791) (lf 11745222791)) (node (lf 11879702701) (lf 78074720927756) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701911) (lf 8781532981377116962864) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 14429642887) (lf 9298239969427482083368) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 8781650055176219508748) (lf 33539064504349) (lf 33539064504349)) (node (lf 13208364209916567371814) (lf 129757136912476) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3506473)) (node (node (lf 122606218076303) (lf 8855301948771138011194) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 8781532965983954173972) (lf 55531042054213) (lf 55531042054213)) (lf 62129722662957) (lf 3408231))) (node (node (node (lf 11074084997) (lf 7084261378811794538524) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 6936669400828223897608) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661972979858) (lf 103365904662576) (lf 117661972979858) (lf 117661972979858)) (lf 7852433461)) (node (node (lf 114361021612172) (lf 8855301933377975222302) (lf 114361021612172) (lf 114361021612172)) (node (lf 103916265447573) (lf 90169349013516) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690051153) (lf 107764756545596) (lf 53332690051153) (lf 53332690051153)) (lf 8389599329)) (node (node (lf 102815008792731) (lf 9298023798844391161900) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021045) (lf 120955809267726) (lf 139100906021045) (lf 139100906021045)) (lf 57731273498665) (lf 3522871)) (node (node (lf 6509797401) (lf 8855446067257749012544) (lf 6509797401) (lf 6509797401)) (node (lf 126458200129735) (lf 96767358402586) (lf 126458200129735) (lf 126458200129735)) (lf 69826572574827) (lf 3506547))) (node (node (node (lf 11208302727) (lf 7822194192156302082076) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1114120) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 1605700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905574121656)) (node (node (lf 46732801155093) (lf 7084360464600666636328) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 96766418878476) (lf 4362543157) (lf 4362543157)) (node (lf 7181475939) (lf 114362363281476) (lf 7181475939) (lf 7181475939)) (lf 3383707)) (node (node (lf 51131384569883) (lf 9372062976718496792620) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808193998979228) (lf 129751902421006) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66527500509225) (lf 3260747)) (node (node (lf 99517145063587) (lf 8855464086054305038408) (lf 99517145063587) (lf 99517145063587)) (node (lf 128107132035271) (lf 8781442897289941483546) (lf 128107132035271) (lf 128107132035271)) (lf 1144046262788341934) (lf 5829873772398985314328))) (node (node (node (lf 13490266249) (lf 7379562406379015110684) (lf 13490266249) (lf 13490266249)) (node (lf 855780697969049742) (lf 8707745983091911983112) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107586587) (lf 1949806) (lf 6107586587) (lf 6107586587)) (lf 8389369917)) (node (node (lf 7822230220957885309074) (lf 8265042157312772997160) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 8560181039900245147660) (lf 16711622809) (lf 16711622809)) (node (lf 125909316706469) (lf 8781695121958818873412) (lf 125909316706469) (lf 125909316706469)) (lf 3195157)) (node (node (lf 103914386137229) (lf 7084387492795500675124) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575929) (lf 114359142055956) (lf 4362575929) (lf 4362575929)) (lf 9150666052579048063144) (lf 3473751)) (node (node (lf 8412526040113757855876) (lf 9298240000213807661152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613965) (lf 8560289133987883630618) (lf 1613965) (lf 1613965)) (lf 7584161873) (lf 7379472332187444281368)))) (node (node (node (node (lf 89070240841860) (lf 8265096191712208519192) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121824421) (lf 8559919828922833928200) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513271053890756680) (lf 8781442902787499622436) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2007251)) (node (node (lf 11879440525) (lf 9371954881531346681884) (lf 11879440525) (lf 11879440525)) (node (lf 16174686383) (lf 6936642381429482881036) (lf 16174686383) (lf 16174686383)) (node (lf 105785658228184424664186958) (lf 8191291214212866113584) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 140203706269886)) (node (node (lf 1677893641) (lf 9372080988917983051816) (lf 1677893641) (lf 1677893641)) (node (lf 35738221977629) (lf 81373390077966) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777095) (lf 129757942218856) (lf 131407277777095) (lf 131407277777095)) (lf 3457327)) (node (node (lf 855771350710796430) (lf 8855464078357723643962) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910645915652) (lf 127553281785876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429788193594314407980) (lf 3309929))) (node (node (node (lf 11074183301) (lf 6346436651858344083484) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8117261021547782684680) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 127555160834096) (lf 64327672045637) (lf 64327672045637)) (lf 16712114357)) (node (node (lf 1812111379) (lf 9298239963929923944478) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 8707601870102859120652) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338129) (lf 8560181066288524214332) (lf 6510338129) (lf 6510338129)) (lf 8389402689)) (node (node (lf 102265051635858) (lf 9298059827641410191404) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115557138605) (lf 7231916388498450808846) (lf 106115557138605) (lf 106115557138605)) (lf 66527500755017) (lf 3547567)) (node (node (lf 1297089473536049180) (lf 8855464081656258527296) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1646665) (lf 1261594) (lf 1646665) (lf 1646665)) (lf 69826438324271) (lf 3408249))) (node (node (node (lf 13355835527) (lf 9297933718055750565916) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 129751499767816) (lf 1433647) (lf 1433647)) (node (lf 1540278906820018198) (lf 129755526299716) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 8389615723)) (node (node (lf 83418980840616371656237074) (lf 9297969753449839362088) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543145) (lf 8781442889593360089100) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 120959433146436) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 4093878285) (lf 9297969756748374245422) (lf 4093878285) (lf 4093878285)) (node (lf 8523341871) (lf 8781650056275731136526) (lf 8523341871) (lf 8523341871)) (lf 128108608659657) (lf 3244369)) (node (node (lf 125906229436579) (lf 9150666034429723279432) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044949476249731208) (lf 7305793443383040573466) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856946257) (lf 8264843990133075312664))) (node (node (node (lf 221195) (lf 8486367050803601473564) (lf 221195) (lf 221195)) (node (lf 26941189365801) (lf 8191246156226359771144) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133398294557) (lf 130856648556636) (lf 51133398294557) (lf 51133398294557)) (lf 139105067049149)) (node (node (lf 1237015) (lf 9150485872852442087464) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 8191291194421656813580) (lf 105016045559963) (lf 105016045559963)) (node (lf 134706081079461) (lf 129755660517446) (lf 134706081079461) (lf 134706081079461)) (lf 3375385)) (node (node (lf 990895282651824268) (lf 7822284277342989189172) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557171377) (lf 127553281785876) (lf 106115557171377) (lf 106115557171377)) (lf 9150666052578913616040) (lf 3277149)) (node (node (lf 6912598055) (lf 9372081019704308629600) (lf 6912598055) (lf 6912598055)) (node (lf 1062970472298741900) (lf 8781713113267584204826) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 132507192107241) (lf 9150359763266782461976))))))
set_option maxRecDepth 524288 in
private def p22046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100471047938802387a3c8c38d1bf51cae315872a8f170e34713473f80fe368a1cdc38d07350e7e1c6839e87330e341cc439d871a0e72099c07f02650ec61c783b0875f0e3c1d7413180fe04c2049c07d0125023e03e808e875b0e3c1d6408380f6020a043c07b010d022603d80888e731cfc39c476b8f821e4239ec7c10ed51bf639e86fc8de71cf437946f58f8a1bd23bcc78b0ef11dbe3c5876e8f1f1ebc3c947878f8e1e3a060c7c901811e0e3c387cc8e771e1c39d47578f561f2a3a7c7bb0e9d1b3e3e186ce80231f0c00847558f861e0a30cc7b90c311d4e3db86188e6b1ed430c43e98eae0fa237ac75507d11b3e3a983e8858b1cd416240c18dea0302008c6cf0021350e206807d1a85358621a8dba8adf0f3c6b044db8ade136a718c527041538be3a186da9c5b09a434647ad8f0e1eb2715c6910b89072e0e580da9c53097c2e1409180a201f41c786db0dde1d34035806d011e02441d6810306ba07ec6a24e27805a093427686d09c4b01547124e2380f6388a712c05705a535166eb806b05c235123cac79504391cce399859c9c47008471146df8e7a1b7a711ce1f0eba1b8c0414e21878a106a70fc3c70835387633d848c9c3701346eb41f7845e0b4a0f7c1f7002e07ba70cc19105a51cde162873f0e6d1c163e287049c2f007407c4e158afe15f426c852c91d30a144744e139c222aac0a58ae29c23051c0b08bdc9c1f09245624e0d8db61b8e3e286e29c170084701477f8efe1eac3a34e09804208640428d6505291c0e0108702955f246c48386ab123d0c1e1b583068293057c0a48163155d381e178865a84f30b2413c4e058ada07ca6fec0131bf9380e10c8d629c03131c2464dff803607c26fec01b03d937ee01684e50da137e624587a38efa1d7237bc7a30f8a1d72038c7c50ded01be038800100dd08ce08582329bef1b9c38681c08df31eec37c470f8e7a1c3a6fac2b905a537ce1b58df18cd20c126f7c4b90919367e09382d287cb0f941f08d9e8dd71cf4375470d8f561c323bec7c50ef937b620a8de49bd7026c02980ba9bd3101c5a74de782c612326f2c27d0175378e062813a9bc300840424ddf880a31da6eec51f1bb718142e94dd9845a01e2381c0830dc21b8c3e187c50e061b6c098800b00d9194e32986269baf00840364d99828e371c05f8d988e0f1eac3834dd5807201e26e9c05907aa0eea6b4c2131ad1373e6e780849ba319ec127816b0b3e34ec0434dcf9a76167a6e6c4c51a25372e28f83d307751c9e3c387269b931d943c0841907c2122a6cbc02d1b2d371e03d802902b2020a6e2c1fd03c5370e262841e9b8334ec2ce47a78f0e1e9a6dfc043075136f6179812c9b77044c2334d7f86da35fa6dcc0c5003d03a60748db785d20b02376c6ed0f861b623acc75907d136d63a1875c9b67021420c8db18dd61cf43b24daf86d60c0a6d6c2eb0cb11b763dd86dc9b571f143d14da985ee353a6d3c5711ae12f3e0b08bce9b4b0b2c163819e9b4711d40c781309b430b3c1c44d9f817e04c26cecd950109366e37787438f8a1d0a6ccc1311a7a1b826cbcd97010515ce2b984589b2f0e6c6cac6eb0e7a1d226c8c7830f861d6a158c3631b2106960d282b09b270bd46be4d9184020a6413b4d8f86ca0e22395c2dd0e551ef61b885d28ee718a469c86510f7a1dca6a2c21d0e5f0b146a2871082d305a455746d58daa1cba34cc6670d311da63e387689b1b05140ae8aae9b170d0c1728d898c8a0b023dec7c90f791c563d787149b0f2b340a58aa68f7f0b9416042e385c618ac0e7872b8ca20abc0d2c72b0f7d06860d082cf0349361637187c50e151886310868496cf2d9c0aa8b8e9b070d9c1c44bf397e6051c58747b18eee1e663d787988caf18fc17586568daf1b5c3d886188dff23d437f47018e561c026c0c4d90a551cae3e3872a9aff19ac34e47318dae1cc41624d7d8c72195a6bdc6670c4d30de335862698033004620824d1585198e1278c3685fb198c17e47958f2a1f2438848f58f921dca37dc6670d351a360e1820a8d171eac37d450b8d1a186c3454507821e10cc23344db8c7635c2103c20709b614a21c5c61b0c461152097c5070c3a142a094c12f059604a21c3c38b058e0e1a478c8f511da1aac4784d7985ea18f432d4d77937a27e436189fc8f4b191c282479f86ce1a723a2c2f304751b4e369879e8e671e9438ec7bb0e891976162871d0f821cca22cc2f50cb9114e229861f08b135d630d862308a11c7e3d7871e9ae70bcc11ec10f025908e611c82c9047935c617a865a9adf0bdc32d4d6d8c7619526b5c11509560dcc23386230d3935a60158241010a359e1488d658dc61f143914d63879235426b0c38d09ca009c1ce46d1810a1b9436887450739357e3738d5d8f561dfa6adc38d09da0e726acc38d09da00cc1ce4d5784c235326aac67b0b41021603d80849aa700cc10883c31aa301340364d4f8c7219626a6c07d0121352e26d8207038d352617783888f67117430c87750f8e1eca3a5c7c30e95351e2f0859c8e530abc16287291a8b1f243984d4380a20242254c3730cce12a26a0c6e11a7f1f0c3764d3d8f861c0a69dc7a70f0e1ba269cc42d08b912a6254869c9a6f080c1694d3586da19ac1834d3383b2079c00f423385de04b2112c233044a0b4a0f1c4d50a2d07560ea81e3003d) (ReplayFast.packedGroup 6 0xc644934f4986260c844924cfb9e9233ec1e68cd29e930f0c1e38cd69d7b339467f83c31511390e0138e431e8d04360778ebc82130434084801e9e8f0f34013806a9e8b00b40424f4389da139c577418f9a7a34fc208818e9e831b8c3ae841a9e7f13941e5839c9ce700b47394f3d8226007a75ec64b05852af655e84ed16313676203809291f3139c47c49dd880e106a4ebcdb50835151e2a389d69227154c29e89dc8a7714ec2a885551225280e0168d9d07352806200841a93b3011c036499f80c20eea4c6c03f01e51b461c686d0921b0f1c543454f9406267c18c898c8a9700fc75e80f48a8f152c2a785550a8e24322a7c54b122a153c500454b8aa2155c2a5890a93af3cf44ec89d70a9a277a4ecc5490aa6276279ec8fd11fe151447c4f3b8bf61eaa79cc581080a1b3a79bc5f508391c1e02387070dc1129620f859d077e137c1d442d78302116c25242b386560ca416b82b29e6b06042574f338f9204c2798c15508e604c2797c1671e2e3cb66af848a9e573c741e08f298eba1d0c72b4f2788da100c37a4f2580a20eba791c1470492021a78cc6e31a7e3c640414f21805a3b9270fc0510759038670f80e10632123a3bfc39b0efe122a78fcdb108393c761e08eda9e37049c15b80f29e3300040474f178052059c0414f15809a0eb2789cdb507353c460aa8f0f805a020a39ac7150e691c06159870102453c361e083c31501081600f820505a53c2e009801b03e93c261ec80590f893c1e1e084189da300ac2738ed09e0b199c34246518c561942781cd91093d3c061f1875f08353bfe203841b1dc23532759c6670d3937be2368dee9ab71b94371871d1ab63acc1ce4efd805609340424efb8c02174a77cc4050bc6106a77bcee11a853bd6026850f0bc63bce3a787929de3058476b8eda9ddf1d2c36e846e9ddb04743ba4eb3809a1b6c3a6806b00da0ebc1708e9288df0134236846e8e5b1c543964e379d66378a389c21d0e2613c23c3c04d1c32009c1c686db0e9a1d7403583ad0832047425f81b701061edc37287750e3a18cc1ce47138f0e1c4a711c0231c45113e2278e369dd705b46f14ee99dce36c476d4ee780423b960b0808289133b6420c43e987d235742444ee3849a313a770c6f30ec93b7e367875a9dbb1d6c69f8dca9db7131420c4e798bda009473c87ab1db31b7c3b24d639ac60eba76ac4011daa1eba769c04d1c33008470c4ecd9be20502734c40100423b347348ed28e9f1d3c3af4ed79b62020a769c04d0db61d347694ed5809a020c37086e50e961b74769c3af0a7a386a768c59d1d9f34ec0424ecd80421eac765cdb101093b2623986f49d8f00a40424d638a6e358a390cd3f0e4137660938dd89d8b148c1694ec3803201e2760c7430735366e6cd839c9d7f065c6f14ebd81860b4a74cc25f1d313aee028840d011d11be238846f004e0f0c1d6806b02060e6c1ce83ad075e10fc26a87b29d7309840494df3827e37cc09d4d578826355a75bc4411cae3ad63bf8e528d3719cc263849081bb0374005806a86db19ac1b6869a9d670dac09f4e578062395a758c1851b95351e2c08d469d5f04ac03c4ead8dc6371a755c19108cd3aa620786ce9d4f09d404d83730bb13a96139827505a53a8e04d819b833606741694ea1886a11a2729c4bb1ca53a7e0b88e9d818a04fa74dc6db0dc637ea74cc18101353a5e23084369d2b046c0de473983be007a30cc7390c3139761ba82a88397072c0084e1982b23974711475380b60174169450f8816143a23cc1951c3111de23b847908861dbc3a9478f885a135422184f10f1e1db2749c1fd0f2a37123bac42d08ba110c3b487749d231f2c2594e8f8e6e1dec22e8d3908de122a378c473030a1bc40984e8d803607ca745c1211d131cdc3bd4e87806e01e411480b69d0b04941694e8380c60b4a740c4111d010f960c283e5011d3a060c6808e9cff0dac1824e7d80a210340c281471cf7023c6a080829cf3085c6b14e77808e01aa73ac02d09ca39ce73580829c47047c0354d959b2a388a738c68b0dcd39be12080849b5b18fc6d64e6d81e6192c07a43078cd20c1a735cd95073939a637180849ccf07b40f884ff058139961d7825f0a1a174a731c4df07393986063843681fb00740f840f781fa005407b4e5f8f2e1e1c2784e5b86d237c2705ce5b1c15397670680829aa709046a98e5b9c1a3782725ce4b1bc13966274839c9caf11041cd4e5589e21e3c39a42c58f320b1271fc4131c7d394e236848a9ca3119408c4e4f8e92393637580829c9700b41e18e1b03a20e72724c6430d111c1e69f808e8de31c1c378808e9c8f19cc2f9859e9c8b141c1dc4e439c5e0e72720c3c3073538fe0238d568a37071428d4e3d8d2e0b4a71dc05f04be026a71cc1c3003d38de22486269c6b167c719c3e70919389e27b85030c4d388e220839e9c4334f42398e21026104ce69e84730266388600786ce9c3f11cc05f81328a1f143c1d74dfb8042020a6e5c047011d368e1248de08a3713cc28d84dc9b33011c6a64d9780be026a6a2c07507711f3625887cb8cd60db4182473f84c2350a0c7c18f0e7e1f26005808e8f8f007407945c58b0209842e247c58a3e0eea3e1c05f1b951f0602386e11a7e35323ddc0211a891ee6085812c8f6f01ec6cb47b580fe3662368c02d0da11ebe2008e228f57)) (q (ReplayFast.packedGroup 6 0x40f612b8f8e83ef088c0fb503b9f3a38843ad468d81920502290c5210d1940ce8198c6aa0730ae40f64475830e11d42505037818a05b407a5035818a05bc4c6501580fe4052819d031206513ee27d8626a0670f3452b5031813a2b2a817c37b05293da67b48f7ca05b00dc12d502b87962a1a814c3cb160d409e2638379037d40960ac814702c22daa39cc1eb0e7103f600a80fca047089c15c81eea04305fc7f8817c9c23065c04d8019028133360a1815f02b238446668ebf171d11462198450a03f10142018d24a03b3b2c20d4e5382c2394a80dc40b1e2940667f48fc8a02f100c80ac4750d9d404e15d8e1703de046c106806e950334441e78a8081b7047c711800b01b514de37286dd0dc21d2c2048e1b0a6e3d92808c60b1ebd403e1138ff2a01b123424883e1072e1062805c4c5097e31e2804c11102162632717c3cd007e07bc0fa820d003a263407d811b087201bc7178f66a00f0f0420d4faf87963eba802c3c11401400e0cb829701353ffe062816f1ffd40060628fff807e0aec07d4f7d897e3df27fec6e31fed3fee1cd8ff99b6a107a7fbc75d1efd3fd678f80829fe70ad40f74ff1818a05027f7c11505a53fb61a8813706ad3bee28f8efa9c57103c7154fc1805a0f047f48a009f430aec0f74f1d9b623e722dfc3e30b7d39b60898e6c9e3706bc7d0470185b61c021f2c14507c91bc60a586f0826701fc0994e2180fe388277ac4011e39390e1e68e429dab008476a4ed187a23bd26e8c24d1da117162f085c4925b01ec6e8490d878a2432331c30b125914ee12486628a7314ec29c4e69806a3c6a1e4c3c91cd13bee1388efa9ca301847284f898a623f027c3c0351f0d3dde01b8f889e4b103479246518a6e3dda16ec2dd0ca1371629b8dc48e671ccc1ce4371833a0dc404d410d85d204327f5c41b1fd336d41ce4fe78a5a36b42bb4fe580f236a42bf4fe386f60a4a7f0c3cb073a36d477c4d9188da12822dec5bd094516fe23684b70b7216fc7bf8d91094539b608784631cd91ef63de85d09f7700dc7dd4f8f807e3e3a6cac02d1b2a3c5a7b6c5ed1ed936fe27e8dbe9fbf0e343db4fdd82e2378a7edc04d1e8d3ca67948eda9e5f10041e38f649d6f057475b44bb897611b47974fd98f021bac78b463b8c3a18ec29685789faf0bdc32c4fd58bea09247e9cf9d1b623e92072c0e5003d3f4620184b708313f262018fc89beb115c6fa46fd898a0f340138441023e05746e486df0dfa03727e7c16d1d7d3f3620285df08353f2e1c7846d08121b3a18fc48b0806357418f4edd880e3b7476d4fc9897e10627e3c13d028203140bf4ea9880e3b6a72dc46d1d51384e2f687aa86770cec72d445780c638e21d3c3a70a0a0fe422b41498292384a7e2c499020d3f0e32580ef1b6d3f060ff85bb03c53efe0fd821c9f7b15c422c4ee398063b8c5624c09849a30227ddc22903e1195631c865486d30da41844fb986d21752383c7071bf53ab6756875c9f6f0aec0bd4beb831a2faa7dac30f188d3ece19f8c409d3700840238e9b00d93ec61e58ca28f8b0f5c3e24faf8bf6106a7d6c2eb058139962068e6497d3051c0b08be896d3051c0ac8b689f5706145df4fa9830a061c5a94789849231d2379c6f30f113e9e1a283869f4b05840434fa3806e0ad411681ec9def3bdc3d5429185220b7c1494e6f805639ba341c6830c4d3e8603381b113493e7e15a822f03d91c8639082909f3b131420e42f385e608da7c9c04d078e3e4c3c94dd9806e37622e3c05f0ec6171c3d683e70b813e6e3d1848c9dbf3b7c20b4f99809e06240474e6d9cda114407a4dff802637fa7cbc01b040e0eea7cac05907753e4e76c806c9f230f1c3c98ed91c353e3e15d81ec9f1b017c3e24f8b82de3afa7c4c221038607b27c3c0c3024a03e27c2cd5f010d3e0e27f84f50c4d3e0678f8f168b8f1d8c3ad87ad0eaa128c24f818108b6026c1de825f0a1a171a7bfc4b71efb100c20e4f7b8992107a3c3c4010f0d3de601c83a89eef07f428cc4d50a31376e1388dda9eeb062c6e54d63804e1d743ad875f0e861d2c36e8d6307393dce20285df08393dc62fd841e9c3f103470f4f6f880a106a7b6c3cb13ae3cfa732c0511a7e1d2c7328d4c857b07c40f781c5057a189a098c473029604c27b5c163097611b470e4f698dee16727b3c027079a0e6a79ac02d0735387e3a58d3f00a2387c047845b1e693d9602683ae9ec709240424f61822a119a7afc4f90b653d760b08e4d891a39343c04f5b88c2033421b44558c8611527accf2d010d041e0838d389d0701847414f578052020c6d88a009eab1b044994f538bee107a244c48900d53d4602683c300d53d3e00e801701f1385e01f8e1703e925fe216844290130c1409f431f8ec2106206cc31f01b20354069897e81b303643ed46ed808e101c6e586ed1e8d036640480d910213d360a38f0e9e97017c1dc4f49820e1dd243cc87710f20e5c43e4e8d85de0e1273fc3cd083132160098e8c98830a841c3492b827e39fc09d4927807e03e4489c01d03e523ee2068e1e863f1f6c43480d710f10c5e203841886230c7c188884f061a214a188c31f06220c5c4934539922623fc29c88fa924b32141278c4c90a3147c2e9827700be119c1de431f90a2249418f892a925b09143318c4092533d2449b8929061a24b27a4cf491256) (q (ReplayFast.packedGroup 6 0x40640a1814719063afc5e445198a32321a3cbcb390ade1c743af8f7a8ed300b42728e751fc205645d1471b81821c6c3c58c1116da056473a471b8e361e2c0168c1109ca39d480c8143028e303c75f8bb08e371e2c0168c111652101c7b6452184a605d407e813a889b111c22684f30602189a060c0c118d511fe6c280828183030452b41f9880a177c7a08dc68183030401680850dc61d747bd411d80ba148206ac02d20aa31da060c52f04fa00b4127811d0456030406a81d1188a3dec0fc875c81ab09f40168fcd01aa1d7462281f98dc61d0c6e3839d219a2dd206acfcd0eba1b8c6fd838d207e00b43a1839b08fe10bc1ce84eb0ebe1b743ad874b0bbe1e2c06a40c19b360e5402f871b1b2e07e4060471b84e2030663b83ab011a14bc13e80c0823b1e2c6cd808d0a5e09f408e82710a32305208ecd9b011a14bc13e811d0a321c6c0e8c78b0802013484390a303a239fc6fd8597036e390a38dc78b180d14663c5802d071a10142ef903f1f9a3ba43ae875b0ebe1b8c3a1874b0dba37ec1ce839b09d610bc06a80c0823b366c02f8d97072a04740fcc6050a3e420c6b585d6823b09f42978d9b011a0eac060878b18290306016807b071a101481f8fcd1dd21d743b1875b0ebe1b8c3a187ad0dba37ec6e3839d0736051c275842f0182012c28c876908850306036806b023a110c3b38769018214640fc80108a33177c20285810f2e1c6c28c876f0b820d7c1324e63a1561d0c731432d8cea0de41964f7b8be23dea6cdc08101651f0601684071b361f040424a51849e294283bc67520ed403e129900ea19b137c85550cb849a3052786ca831d9f0f0c67e4a7b9e1a0e5467d8a7a8b473b3c2d150c98ce641da863c2530551396e0578a568c9319246db43e99cb60fa43d08397216d43163118684a187093460550c18c821a1285fc7bb010542f67418465077942ee2f689dca17317c44ee50b78b0217742cd50b589da1394615503f80f640fc7e65091855215dc12f850d0edd1e6e15d9090866f0cdc09f4017803a005c07d47798ef21e6a859c24f188d42468488f8e9ab700b46ad50a98be242a2858c24f166142be15c8e82a0ef177483b4a51a1562942856d0ab1661356e2068d5aa157094c7d050a78eba36ac85350a9880e40723ddc413008e1b843728d3f0dba023c6a687bb00d53b3e0168ecea14f16042ef859e8b3b16042ef859c9e273c4c20d50a5a14a19042bf4d9b808e00b42038eff1b32165c6cd4ec188723b02852c57f0afa136428447bb82020d7413187baa14700b4851509982c23802821c147030f061c8214e018ce6380281ac2bb206941fe52d901514693f8e7f18c3a93af177c20289d6a0ab177c202901c9fc73f8c6355033848209246164fe3a0aa40cc7f18c7520fe00b47b186e30eba13247b98c76a0ff0f041df8f8d18c541568198c750bea00b47b186e30eba3dea7f1d033005a31d47b186e50e3a3cfc6394fc1845a34da0b8c1711d7d1db610682ab03dd11de23984768e2b1db4090871504393e46061907e9d970f0c70d4e93838a007a6b3c5f31fc522862a688a08f5f359c7b1476f880a42620e8c78b005a01ec1c684010f5e01347e08a011eda415427581d10b221d743ad875f1f963cd437a874b0dba10bc06a47179d9628020e8c7410e921d2c36f8f2f1c363f6c17081d11d2503567c88f2f1fb60b840fe80d5043a110c3b78716a14710046ad50a18b9e12b284fc2e505a542762b28610a02b103c80a509b8b9a173c2bb50998b02170a84bcd750611364622d81811b21415601387930eba1d6c3af87430e961b747b390550739425615c80f68ca70b4c0fb86530aed41ee33d815709194156013907b00d937164bf90551b8941ee78a83af1fb6040c83d5033a06631aa849c177057640f4848c01d1319423e2c0840b0d9d42362c0840b0de91ece21f843b0f6500f615d8177007a03dc07d811b003a01bc106903ca0db0d9c34f492780d601b408d820d124d41a601f8df4a06740c4819906d20d1422e0138f6ca1131d746e15087804e1d743a1839d0ebe1b743ad874b009a3d947ed806d0f2b37140fe81210f2942162628ca0a0db41b461d508387720ef428f83dea103149c1de507f818a068a83ec733185141ee69c87b11b8908f66b080fb01ea0ba411e50799d2e189a836d06d18ea1ccc605506d98ea17d452b83fb20da370c638506d87f617d4013875d0efa36ac3a18f67073a10e426f907920da31c42628e35188d41e663886fd8dfa2de2833c07f20cd41de2c0859e9c6b091c33d81631c6941d652d8ebf146941ce349866ca0e30404380506d807a095c836506f8b9e0ef2836c177057641ae07d801d03e9397e26a8e5f0a2d1cce2fa8732a0d340c405d50558ede1e6a093c12720a9419e2398f38a0cb1314654506380623db2830c0331cb1417e481854d13e9417601a8125018603d282dc22d04420b4a82cc44d0c4d415e0b7813e8ef31de469c505585722632829c12501860462780cdb51ab11cce6ac803309da090c38e8f010e65414621c83989d8b3b141dd504f880612fc20b4e29880a16047148d96a07300dc11690389c77060471d504d803a07b2825c19d209309d46cb4df582e23f7406280fb032206546fa50479ac2007a822c4730296122a821c37b098206fa820c07f08e63e7481fcf390eb5) (ReplayFast.packedGroup 6 0x1672603c4c908392806500874f0a1d2fd61e28f5697bb3df46704bbd8dee1672102c26d04092e8e2748d2693af275c6ac4b6b9b6a41825b3caa11cae2c0a5afc0a9156d2d668308b06962f10142018b16829b05345ee451982c214625a2c3571fda05ea0a9cb6702a605ac5b547b78f6e3bd2341c161199919fe33f868290a731a41268c06909f21ec44e86a7113d0c4642783030621213e427813f10a637c4190885e96533c7c04247b185761ec2535c16114b128fe0b08147147d276e29c89df13b6150447e47b1807e1ec24f6c379065127763e080fc8f93110468b433783de03f419b47c1844e087c16947bb830a1f2409847b1873a0e6c26f843920d51dc619981408e9327b435a89ea8e6b100478346d582c22dea13dc2c9058e09ea0c9c19305a51b462028b5e8ccb273c35e89a48b2f11f42cb80af07f22cd463587b918e1165e23e83ef1b35162e0b08c708a33051c5fa449587f2330a23ec1e318e910be1ec83b8865b13e485542ff9ff20e720fcc5e51edd078e19680af01ab078c06a87c083c70bfc196824f1982028c12780d505fe00b40fc8db503c507e61278589124a42ec59841e39e7e313206ac32d015e0cb40518c6b03f2035459a86d1005a021437086e30eba14bc2da8a031a7e1d2c18b81e3065a3c2463141e39e4a23ec75d8d4303fe078c3d88fc481ab03540fcc1f905fe093c5b88a6b166107e60fc832d015e31aa159c3670ba907e628c832d0e6a0bfc051802d010a1b8c3ae86e71aba1b84374873b0da213842758a0301a207241c6807b08fa057c0fc842f08020acc38b442f81a2072424a8f091bd210ba24ac02d20aa0724217840716b110be01686d1010a1b9c6ae86e30eba057c0fc86e10dd21cec27084eb14060e3403d901d0567162c2ca86cf085e110c3b387710daa0acc33286d688fb00b404286e30eba1b843a58d3f0da213ac82a8a03071a01ec24a84010e2e3c1c2c586cf08fa2d1224acccb1e1232f223ec47d1d7623ec24a8f488a330cb417f824f0a3202bc6604519865a028c3a4875d0dde093c39a832d046a0bfc28c8e730b2e3c245988c45062e06b475d45978e921d7412782ff0b2d1d261968735006e08d411f824f05fe00b4371874301060e741cd8143028e137c21c902303e203f482e81c317720b4c09f836b0275165e7e68cca8a33093c26f859713ba42b2135c26b16510bfe19680a3065a2cd40578c6b05fe00b4854444d82de378a17fc32d01460cb405782ff166a31ac3dd815916f10bfe19690c3045208fc2c483952156137c73982ff0286146217fc32d045208fc7c7802d2156137c1ce871d0ebe1d24375801d05763ddc01b830b1ce63c840a1814701e639a42268125217231b45de82d305fe3a7a594c26f05a529ae0ac87bb805a020c73986e30b2e1d744ee47b99d521ede6d88f208f230e741cd84df087200fc12982bb02f241aa3c5c15f02c229aa196ca570183030419680a70ade1d2436f86eb0a5e16241ca8e750f22050c11f824f0e6a371c0a3878b008e375c1068ba316f11e2e5988b1f0a320834037811b206a2c9a196c0c1014e1e2c1968b55008e38645cf432d8f6e1cd43c5802d010a1b9436e8a0308721b4426f8b290dd21cec6638b5502be011c49382ab06591e2e06080a70f162cd40238e1916f11e2e39a87b7018200b4042878b04fa1eec3dc4b7582061dd23ddc02d010a1b9436e8a0308721b4426f8b29045618343dd85790f1609f428f8b35005a31dc623815f217d1eee1eb802d010a1e2c13e87b9966a00b463187bb1ab51ede2c4802d072a0e3411f8735181224943dc8b75010639cc3db86e509be10e436e86f916521db45bf4b758286051c0b08159178a31ec5bf90351fba06446de85188f73162439a8c09124a08fc59c80471c322dfc3dc8c11041a3a6a3dcc0471c322dfc0a1814702c22dd45e28c7b044e40d43dc8fdc9813030439a80a70456093c11f802d1812020c73986e509be1b7437c876d16f2304673984df049e42ac6234c09847e05645bc8161028e050c115844d1747311c5bac02d21560aec7c784df003a0e744c6874902361b7c73b444d84562cc45918b37215a3a7c22690008e6b1e2c60541d18e6a0872060c1d114aa2dd42b787490dbe1bac0e880c10b120e5473a8791028608fc1278cc11b8e051c6048b770a320834037811b206a2ef25bac1d101823442594c25320251db608f876c83a303040e8802d14ba139479f87490e3a1bac3af90bb2032371c73a8143028e288c83a8a2883a303040e887c18f2231ca3cbc19b0e37017c10f85271c59164622b847883f3131433d900c83a303042c4802d072a08fc127871b03f21da43cb87c103a213942f6856f1cea40643a4871d0286051c36f875f083e06dc721806f008a083404d859116ca065c5be45918a32312c75f8bb88a3300fc15d90ab1f1e00740e287a501f5074611f87c10ed21e5c13e851916fe16d42c881d11b2e319a3e0c02d02b2047c6e38e730dca137c36e86f90edb01bc3b680da8b231da43cb802d0b2239cc80c8143028e320475f8bc48b23162449282bb047e01ec1c684df0b22403c8558e2f043e050c0b7819b1bf62f1464090170dc1146664385191f9a3ab45bf4769805a101c7b68c7283f309f412f87c10f2e09c428c876916fe07e46434519805a14642728e751fc2)))) (q (q (ReplayFast.packedGroup 6 0x10141ac821f19be1cf47c5821f0e521d743718dfb1dfa051c1198bb28e7b087c2ef840506b2337c0b887290eba1b8c6fd815f028e2f62394c4051995102e2058d5a8cff028c53545239e1e021c1278a668943028c0a2440b8bbe10141ac821f09422f743ae86e31bf63bf40a38c59180a102c5dd44a1843e177c5ee875d0dc637ec0af8c42843f0f340f1420584a6017c10f8f8f1f2e081c1de821f08ca0e8c102421f80be087c11384a089e71c240de4301818a0c0482b449182c61242119c179014600fc11590ab04a60aec22184f31f1e111c00e867f01e60d5c119829d1b2d102e81a8fff0a0e102a250c19b1b3510f602f83d3077614742918f4b08ca010406281972006007c6cd81c709fa08120bac24f20ed00260fc800918d62bcc0ba8b9886b33c74773400998d6028c004843c853f001c83341d1800e020a0a2c5df1efa2a1206eca1b08da3dcc06dc05f077614347a5845b0bbe10143b1875b0f5a1d543b78e3b0941012614f8d9680132de46358049001101c62628b02809305d40518129023e177c2648049028a012c0cb8aac801331ac0ba80a302521b5c024815d16060fcc004404b9b2e0a7c14e87e903562052024c5df1ee61d94387875f0dba1d740388dab0046047c02f859f037a0704286818106b20eec6cb83bf053e0a5c71180dd00de036c3fe804b00920b7c31b81d1063a1ca236bc4bf1609167e2ef8f730ec61d9438787ad037a38ec3b74445898a12fc58640c18dae1d9c2224009814631ac00480c114de028c2cf8a0f145a19861e581e28b3f101405180311eda2a1a060c0c116e6030463580090bbe10145748dc70dc61d7420d855f87a2338a060cc6b0012101405183cd004e03047b68b06801331ac00480a3087b10f4515450f94f6078a21ec175182100260048c6a866f1b8c3ae8cfb083500260048b9102ea2ba20e8c1d3039e16720bac4051b8e1b8c3ae8cca8013028c1e680c11542009c1e685df080a106c3ae8743073a13842758f670ebe1b743ad89d7014603041c685811c4610f400486cf16ce2adc3af86dd023e01bc10684df0eba01c405181d1047e16643b6814302b605145708129155a05d419b881c83a3047c2c0875f0dba1d740388dab0a5e028c13e859f0cc207440ad814515c2094c0948aad02ea1fda0e8ce230096047c03781d101b5102e02f82531e960ef42af8174865b1b7419641f9813e07e44bf80a30e7a143c52a890d07e6102c0518c11124e028c3d885df0eea1b8c3ae8d108a1f1cf40fc897f01461d843e38c1114e20fcc5488ef90eba1d6c371874b0a1e0004535ca6b01052a461fa8a9094e33f343ae875b0dc61d2c1f98a5902c2020c000850f14b91f1e05183f318221f1c493c3f514bd1f1e7e6875d0dc61dd43d8c24d148e1e4627e822b14a11dd60428fa5010e00ac3c5825114951d860fc8a548e7b1cf40fc876114a91dae0518a588ec3028c52980a318221edc52c475789be414239ec1f918960fe439e80a314bd1cf6051873d1432078c529473d878229ba0fcc09f03f11c661f98d1483f3102c6358acb078e3ba40fc86cd87e631c228ac24d20a91256062817c83f307e462b4443807e094c11582bb01f600747c7432d80420aec01f804d1c3601ac106811b0f8e3e3a128c22b09fa42aa0fcc09f004e0f0c4bf80d104fa07e41858c4b1da20cb42c48acb0f6e1dd451c878704a21d0c38c8f67073a1dac39e863309e2185c221432d865a0f0c05184950eea03046094495865a0f0c55889d715a50cb67688253092a0cb456887b70f61125601383c308161e447748edb14e22b4a0fcc027078625fc62581f915961edc3ba87870dc6020c0af8c0283f33b4401383c3075600fc28a81f90f6e1e1c371808302be12520fcc2550b6a2b44562822b0c16404427c81f10cde07140e1852d0aee193426485e506f207e436687570ec1145601383c3014614543db80c10f0e1b8c041815f189d14560e483c301a2102c13e8ad31f9a14543ae875b0ebe11ec262877d0e861d2c36e8ac5188a11bc6f345159da2009c1e185df1f9a3e4c3ae875b0ebe1d0c3a586dd1ece0e74797851520351e4612987b11da2009c1e18791124d1ec61e1804d0f0e1d0c3d84a718bbe1d747c98743041a43341ce492796222c3c7e6822b1cc61d723c8c027078611ec3c8871d0e861d7c3c38dbc865b08ac19647b18576009c1ce839b0f62137c21c8143124e38347874205807e408c0f88dff01fa070c1028ea29473009c1e180850dc61e1a4bfc09f1b69105e2ef84c50cf6429c20b4563809a1e4c76c8e228a430f041e38a6e84d329c48338a3882eb08ac07e81ef1bfe05d4290813f1c5a09a419785630551074616c81d08e2b065c04d4521a01e11e429045159fb618cc28a871512fd390e3ae875b0ebe1b3c3a18eee9c5f065c2574de9898a3e023bac7b700f60f04019838f009a3b4c3c386e30e8602147258f67073a1b6436e84ef039a1d2c3af801120363f24082c1050ee936d66ad8db518d536f67e68b089b6b2b2c1e38ed316f1366e14d809a9ab7028c52b4d119f3a2a0a665c4c90bca1072661c3c71da532061e18ed298d3065c09d4a5581462952633c1971fe1313606290569897029c6354c45958a19ec56649ed88e6052c70046758cea27b260ac673216d124633d84909823028c50a4c0989ce) (ReplayFast.packedGroup 6 0x14c04d4661830a3aea2d0c0870dd21b9c3d38d5d1c66168232cc0a30b2d167e22980c5024e00dc712859f024a38e4169459f88a603146ba90351011167645488a50d562262192c32510d5159e2b3859d13721ac44fe459d8d5e1b1c4e545678d861b0435489bc8ac700fc15d81f482a32b8c54f81511555157e25c84bd1a1915666e68d0e864b0c5419288728a473b8420f45158a2a2c3c0ac8ba48a2b05740b08aa48a1f0f1c21ac4011dd1033e21a8113019d13ae31e865889c33bcc79744a18bda00ac1268dd107c6407223bc05f077511d612a822b09f207ba222c6590aed10f60518fe2882f105405b440b811a02da1ffcdeb016d0f4e2fd8d688747105405d43a1898a00c4794844107c21dfa1acc3c10e650cde2008f2a853f0f1c2b1426d878e388a134c269036206a443d4269902606b43ed424b8eba3c643ad423d8efa101c03e84c5029611cc7ce86f50b1a1232119c75b1ee5081620a80b283a31af40df40db80ca02ca06ac6e30e861b7c725404b910a0c644384041825a03ca004c1f9001231ac020804b15e6177c20285810146036c06a83f314fa05844968f9d14d21d743ad8f8b0dc628ec14f808281ab036c2ef840506b203520b8c24d1dfa051669d859c81b7028c06d85df080a0d6410f8cd502e22f7c0a383371bf5012e0208c6b03f22bcc2ef8581014601ec0258a7f1efa1d74371814507e629f40b081d11e4d0516051804b01b7143c536404b8bbe10141ac804b01ab0fcc632404b843e314a020c041159501261e6855e8083012406d8c6b001216d4051804b07e603543b0875d0eb61b8c77e8041028a017c0518f8b032e1e2c6cd83a3010e294452340419dfa0fcc020805f0b6a028c7cb801f018a051651f8083010e001c127814520ce29620a2c0a31466081451b40d587e6124c2ef84050b6a0d6401080d5083614543ae86e31bf6050c0a38ccd1d7e08145da40d587a23452025c04b0146037406a8a5281bb40ac537404b8b120ffc10f85df080a05c42af82330835012606d800918d603740a283f3099a2c1402483f300961b5c02f83bd0a1a2c0c2228aac840f017c21e404b80921b5c7b9875b0eaa101422d84751559012605183f30b6a1b5c7b987650e1e010402f85df018a007c7cb8207077e0ef40258269049605bc11e889908923aac024424b8dae3dcc3ae8dab0efa10141368abb161a2b94125841684db09b45708f6b04963024587426d95723dac55942698742010406284571ffe19fc6cb8049028209b46f88c4513ed05162ef85810146051450b8a1d143e0e3427283cb209e1d743ad8743202a356479f83991422284c001843920d23c9c50d41458bbe10142da80a304d21d743b187430da6017c1ef8477077600fc2868145156a2bbc7a1821707a215620a2c589079a009c7b68abd073903762c080a301ba0f4c0a2875d0eb61b8c1f984cd081628fc041800720fd102e2da80a307e6402c0a2875d0dc61d6c020807b00be177c062801f040e0ef40258083000e3ce452c846d14b50f4e2da80dd0082017c2ef840506b20fcc80584cd1ee61d743718dfb028e012c1de8207003e03145e0404b82860104051823d0892141c23381150092012c0d488bc81bb16d405180dd07a61d743718efd081600fc23bc05f07be10f67a58f97208d102e527866114910f4e2ef8f7d1f9a29cc1e58a8e81bb177c2028359043e316410f805f0bbe028c06e844707be2f747a583bb0ec6119c28687ad022a38a206ec21f0bbe160406e84c91ee608ce3ae86e31bf6051c5dd40dd843e41a406e8f7d0eba1b8c77e8c0481bb33c46e88c2481b731ac004823307a60fcc06d80dd087a102a222c14b0bbe10142c082972082167c0c081af1b2e012414e87d08817017c03883bb0a1a177c20285811ee61d8c3d6876f04be365c0c08aad16060a5e0a5903a81bb0024635823301b60f4c1f980a3088a0a5c06e8a1c852f017c1e983bb0a1a3d2c1f980410bbe028c7b987630f5a1dbc12f8d97022a13342338449075208f42ad85610286273c48180670b3d036e1f980a301b610f414b8761147e1d743ad86e30eea3bf40418791000e292c8338a32852f124c2ef840506b21ca43ae86e31bf63bf40a38ccd04a22ed206dc3d307e6028c14b84a10eba1b8c3ba8efd0f22293452584bf08da036a14bc05f07a60eec2868f4b07e601042ef80a320163dcc3ae87630dc61eb46fd876f0286097c11e8d9708923d82119cc6b0012028c1198297143216241ff8ae902e2177c20280d1071a0f34013841b0eba1d6c3a18f67073a1384275840b15590a5e0048c6b0466028c50c800918d608cc1348523099a2ba422287650e1e1d8c3d6875d0e8603441e680271ece275c1ce843909be2adc23b8aad00be00fc11585df018a115c33f8d97009222f414e826d052e26dc4e79091204606bc2b382d31046043c1de467f818a00fc0c08479057203ec07c81431d29148e1348ae90eba1d0c06883cd1ece275c21c8ab7007e37d455684778eba1d0c01383cd073a13ac2708f67071a1d6c205c07f08ee3ce2134c5df1efa3f341e68aec8467028c205873d04661d843ae875b0dc6148c7c5867f0ece001c13445238f16148a3b0c5df080a3442119c73d014605c4394875d0dc63bf43b08767046629223b3cf0f028e28f23b0c52302be051c51b473d8bbe)) (q (ReplayFast.packedGroup 6 0xb7219fc2e5067e0e0a104c5d1041217522dbc15d02c62a7a049c46d080e01f426285bd1e4e16e42db80930de6128a3b3c4070ece107255ec5ff0ba1296e6768a5b18452aee1208ac6912b098463047479b823bf2123c8950cc6091c56147418e8e1d0255cc15f188d2ad62038b2893ff27d44fb86b9136d27f678f8e6e92b327f44ff86b9137925560548b88926f0b2c16381a68e8f1d1c49b86a112691d1e35686a712a91d064ac89390d72255a345c2e505da07ca070c3e70b3502fe05f84730882395c3a087471a7a1a2c6ae80e0956710041e38eda95630b34163823a955b0d940d347a983f60a0c10e408f880e023c7708ea8863f12dc236831e8f4309246a387a10f5234fc3758d5700023d8a555c6e321112a6e34785d48bc70f142f148ad9d763b847094447818e111a44fc4610779111e01f81790576111c07d462d8c5a22b4359889a8c5b1ab4362889e89af18b426b406380c6149c1dd4109821204aa54cc4c31ea51dfe016815508e61dfa548c3df1e951a2633e86268d0f199c34483f90d0d1bfe31e8fd68c7f18fc7d64137826e36ba175c63f05d60b0a08bc1171e79048e081842d01ae117c37f8122951f10142f28f9c81eb03d407c82bb02f91d662c084130eb12a1611581ee91e30f3c23e488d86f623c2445c8f1155e1a9c35c86bf13f92116010884501091c8613084130e4121167068eca8aaf0dec462435d8e220d7408087308aab0e9422945518aa221344468555114915462ab88450aa2212a2abc5570aa6222a24dcc3904922b1a0abc49b1136055c44c449b893622ac35d88a489371b0424d491192222b2a540c1611b0d29fe35188ac94fb0d8c14e8388940b2b3461e82411819276e05c83f10161225e8128896928b092461e4151806e05424a0c673098e252a438c36506ce12ca3edcb1115d613b455c4485817610f405b4483880e21c2076c0ed090a120c4a54485890e12144a042438fb62c441218ab88907120c4a24911a06630020a8c22102a122be5f9814b17d92276586814717e1225e6c68aa08c532244314889a8f23225c42f87911135225e457889d0d5622aa44acc891c1e332242fc6b70d4a22b242bcfe30171157e1b281a28ab3157c2ac483d8d5622ba41cc89b113a1e46350889e8b3b018c840457f8a7e1ad435088a889371adc45341578d6a126a0a9c0a3153219645a54151838607c20a6c15702a2054c0b3814c82a3055c0a845438f222bba024c0490a86336a112c2250afd150e0248a808a7f229c45586a9115d14e62ce849b0d761a8c44f449b91561b0444e416982d2276c29c853f0aae244224cc367213d05a64ed8539140a150c48a4165827e067a0abc16502d22a6c0ab8aa282d3053c0b4416582ca054a24bc4970932225424e889e8933126c24c8896892f20ec41c849710791e2e3c58c970bbe32323c5c5f50bc233722ddc5bb1cbd03b642c885f0902215a072c0ed01c913ce1e287ab0e9e23ea0c7c185031e13ca3c0c78b0f0116f60c6846d080e1314377875d0f0a024c2de8f9c8b1b16346f74a7b8b96365a525c3c1149529c634884b913a914de29b8e7294db1ef47594a01804e39ac6f0423d9dce05846fb400f880e0614378808f001e1bbc69f875b0479178e2f18a008cbb310c660865d14da078c5624a6d878a0f2c65a465d997232fc5348ae684cb19741324a6b879e078a534c3c103c505160a2808694cf3ea45f58b2694b713b42738cea923f246c354891e94ab262c18689ba94a3131c2608d1288d706340c28bf6876b358400f83b5022e11aa096c0650259293e20387671d51293675d8ee10e691f367f8844d0f9908ce79c82329497014451e4a47977a3dca244c04d091128fe27681708977110425d427584ea026a4bdc6b113fd0c6e193831b12ed0c761878323063a25ea51ecfc91dc23a0251dce811dc23df251cc02504223542508c211043230aa3e3c16102b22e3a331c6631421037635687c68093012406e411d844604722e2c3d11da913d620985c489bb13d426e490d8142243251bc0c51c6d015602a9052946718f42284a2b84aa40420e5c1131d4102462068090805f00bc0e5470380fe1c0a2e3c40f0b8d287e1e78d628f0f1edc3c346658cca274a50ec43f1cbd286e0628e370b3d285e01c84fd04620ea40f78fc31ba91db6200876d0e7d1b3e062816d030204ea208cd411dcd0036208807d1a7e1b3c0068e808edf177c3b74a13871e423a252cf590dd21b8c21c87a70eba1292508c53b189d1c5e01683c10e2d283e1ea8059046213f46ea897f9c8a3de23b3c75d0ece1d6a493c3cb16d63eba292c033079617ec27482fe89bb071429284dc8a1f143c51c490d813e3f8a438c41b1db239da244c401078e122213bc7bd04ed20762fc902e9013104c75c47f7973617cc5c345eb8bd633d42fc8c948bd717cc2f58c928fd3190431085088fb709041248c2e8fa31a944dc47c78d421aac4dd47bb991e32842208b888f631aa435889348f231e4455e439f805a393c1cf479189ca13a455f47218e4235323c5c6eb1dc91dd630a85d28edb17a469f875b1f391d9e3828d3f0f751d867d28d3b21911cf60cb84b08deb13142fa8f9d0eba1df46d58e348dbf09247d286e90dce1e9c6ae8e4707ce426236bcd3b1f49197e1e18a0289af135c2c7865f1ca91b4e01080888cff) (q (ReplayFast.packedGroup 6 0x8723ccc08d017106a61fd81a88173105405c479383f23f8a3c7c43d15263f8a1bcc37b06f232223bdc3f516651cde2648586804b009402683c7080212243a78735023e1d743ad875f16ea1d0c3a586dd20323d9c78a806d09de37122c3c04d078e100401387350e9e12243ae875b023e1d0c3a58f67073a0eb4319878e89c70f9c70041a997e606a45654359823637520d4c3f718ea31c40d483591816138c62b435986b2161c04e873701522cfa39bc4ed18210d6639b83590ef3027459941878802131479b87650e1e052c0c34737882a2b845954587882a2b8461044e38b0e138a30bca4f011e060430b458780a213141e08c1100663bd4526874f147a1d743ad81890e8634fc3a5839b1a8623ec3bc8f8889c710047ce875b1a7e3e646a1874b00a228ec03e84c5071e0f0460880330e9e3fec47d84e303fe34e43d9877708e21e642c38ede88bb131467c83c1066e29345278baf03023bac5ff4431815230f210ac401082a0efc20d8bcf0eb506a6218845d14ae302c559875b1a7e350c3a58f2f03fe0f1c2008f150ebe1b743ae877d1dba06240c58051147a131401289d91cee08540d48e8e8c2f2e547758be288bb10c422e8a568a2f19ec6f3445d9816117404f8b3488bb2fc461d44318f2630a454183c71a2e3dec1e38051147a009403e84010eb61d7c69f874b0dba350c7cc8f751e5e3c544ec81ff042a1cdc3ce877b08ba185c2188a130a2d1e4e6148c451506105451c86dd0ebe2a943c94a3994723282625c09f144d2a4e0fc8a928f2b0f04026802709123cbc0368795073908760288fcd0bbe1d6c77f8d3f043a3aea622c09f16a1310669481f916b9041e01384891ece3a2c08345878b0e145a602c11b1809308e00a8ec298230f0477a80331fd130260548b0296eb009c02683c108021d743ad875f0e861d2c36e8f67073a3c547ed8e2309de2dd2602c4390075300e1bd89b698030fd462b4b2b813a2caa5fbc3f518412fce1fe8aca92430a14490462f823e1222060c473020a411424685870c5e10b40604bf195663b6451c4beb878201342448f2f00da048426a81fd1cbe17a4389410580fe3b22008c10500212f7e1e58e58929337fc4a44bcf89a6387a547c5d5013212c237bd0c90dee2a3a5dec5f5203929b63b8813a920309647af475781963e0a282c4070a09110e85587570885122e220848a8a0b1cfc77085048ea311b425b848c8e9b29b455e40d58e9a03543a8448386ce3aca10ec4e103fe0f1c7c9848305c2087247ac19b01291e3620083c7071e3f342c08e4289e310041e390051fd63c4c270875b0ebe18cc26a81fd0e961b742788e5f20362a8c3c6810311e9192e0b58e1c85cf1adc48041f183e207bc0e2864b0c4d0b0e32582e70585158610185611b012ed60518b48976702b4581426984d206cc0d781ab0fbd2e9621c8f7881c70f2c54c40df81c6001406f46f180a2103437880051cf92e6676b8728971f185447e4a39878e28e23d5c3d11ee10ebe20083af0f5505a62a38d8102d12e1e0a38bce80af015c1054b6b87aa3d2a5b4c5ed07a2370a2f7c5ef1c112d9e0af824f010d2d2e3d7876e96530144049ca3b031a024a397c72f0f512c9e21e8b568e9f100439a83af8e9e0eba564ce7315912a9668b8ca10bea34321c2c36705e20e1228ac5151ce62c3c58083a115491f263e48ba0961b0a1c3dd4ae795122b9608f8ba09487290c5468a4f144d0b6e13e885681a70b6c06942b185621752179c07305e5121620a8484854b0a941768d8291eb23d469c4ae1887a2cb23c5c5e91fc61e2c64a4abf85960b4411d4aad82162ab23c3c3c30f0d2a8e0138f508c5717f431547a985be1ea218dc32306352a7e016839c807700ec81b411d84e6047250fc3670df511be1f0846e81230084048431186160c4250bc5df2081253616590bc92930f6c50b43a182ba0e82323c38f21190e9e0b1902685b3191c1d341cf85b2073a495c3390f95225631c8f0485670d8c159449b8936339243ac09d14a51f1e1b986fa8f5f2ccc44a8c388ecf131c2648cd88ea71004803872d809a287a390c2ed14f91bce26287668d1739943ad45058bd2401a0a7ce3f049235046f040bf9b5a03e2018c14f006202fa0f4c6410a09076e0ed81e9003d18c61658da0885f0164217462b8be21794659404b80960c3419088748b7316e449545bd89f22c1a2ddc6950ba916e60668f82867f0c9442c415b867e057c0b1815b1545123e7ec848e8b6f16dc2dc894d0d5225222dcc6af0d82255a2dbc94f12a61aac4a342ad8bc20924390826100021eba10dc2d904361cb4156456da0720074093433f8f8e16dc57142af99462d540518a86839f18c40e782af0e5a0cfa1aec1ff0b7508761ae821c87070d14620433f84fe3efa0d2cf41010d02563a9809a8117022c04a82a7084a0e0c1ff4095854e0254212808b016d02560d285cd0b920d9c153838905da0b2c6a48c41068a0cc419f80950b721a742558e11077a109404585ab0c2a02ec242902d00f21a2c2b683db0b7a0074079862a8d170bb42ed8079077e15b41ed85bd003a03cc66b8ae917223d5c669462b96d22ba22dec68b04b516e634981a3027e005400e8425011616ac05d861504b6381403c41a5854e06921c1c2a70b9a069216ec2f11b05069621285ab0c25034e31580d3034a) (ReplayFast.packedGroup 6 0x2ca098c1311fe1041e0d48093020a2b4408381a9012604140b68ab3143105b60d48093020a2a5c0d48093020a1d6c3a5816d1bb614347978a1482db06a40498105074504c622687ca820f06a40498b03020b04c40548c71020e0414028800f02da29745e283c715663b743af81810dba09b47758b7e82db0fdc098860518e204140b68a53078e1a2c559416d87821a2c77a413198e2041c0828131187e13142c48401082a17d479b87630eb61e0c69f8d4304be19cc1bd861515361b2a098c79907ee0144007813102da34fc3ad8ef5187105b675d818118722edc19b8eeb16dd04c61fb8051001e131420085f50dea3cdc3ad8d3f0e96350c75d825f030204c41e08c568263014451d823107ee146c47d8f2508b61434098816d066e2eec62d8c4304ae05cc259813d027619ac06684fb01f905b61188b7116ca2df412b81730276085400e80c918463e8c095413180aa3bac5dc8bc304ae0aec0bb8f770ada38f42ec410598e2041405483f7013e07242da827d098a2ccc51184e11de904161fb810507821de4290410598e2041c1158779000b02745978337013a100437a800502da2c7a002c4011db61d6c3a5875d0e861c143be84c5071e052c2398105208a061c24685830b0a163c1ce8001000a0eb409881830f6505b6598816d164508ae11581068753105442b422b8b12105442b8c56843b07fc2fa8c3c83ff100420d875b1a7e198475d86cf1781041e1fb83fd020e12240ff83c119c907fe1fe8051011e293c0c08bc71dd62e0419b8c5e820f041c1fe8b56820f0fdc083416387fa0302083c3fd013e030620a8fe319c9024e0d480c1087e041c0498a9716061314585876d1ee61d743be820515862b4402184fd07b60ea421c8491158a094454e815d0d35024e54a8acd161613147b9875b1a7e3aec0c08051001e2a9c049844d158e0cdc54e4093898a3dcc3ad8d3f08023e6403e875d0c8e11c43a5877d071e01440498ac707821d3c47d8513158a1ecc2484107820e0fdc59c805118f6131400781630eda3dcc3ad8d3f1d7606040ff821d0152324c19b8b8a843b3bac5e241ff898a3dcc3ad8d3f1d76060403e875f0dba014400781ff1dd6087453a826d1725087619b821d145907fe520878d17c1058e2628cf70e6a2ff419b8a4d175a06046f1410787ee058c115810703fe315a14fca53053e2dca0ffc4c51ee61d6c69f8ebb030201443b6800f066e08740ff89551dd602a45db41ff946a3bac278410782c608ac673833717061314526818100a2003c08381ff01523bac5eb41ff80a2003c08384010dea31440b68bc8820f01440838a7917ca0f1c5598edd0ebe060436e826d1dd62e5a083c4c500a20f0419b8ef50e9e293451e875d0eb606040c4818b0e8634fc3a58d4311f607fc0838a451dd628c2115c1631a32337c1158505086108ae62c821d14b1058e5a88b3d02c608c40548b33066e2c7c1158b2e82db05b450d8ffe845710041c78a170dea2cc412b8177212640f42b68b23024a070c51b82d282c702e45998401098a3dcc3b2870f0ebe1b743ad874b0eba1d0c3be838f142e0cdc58f83c1098a1174510816d1dd606041158a2502c6124460281bc845708ac221445d878213140268f671e8e10e408d803d00762c942378516887f06a4060843f15a62b440d480c1087e16f45818a97040a08c456a845d04aa182c23a8fbb02a207147f3445d8eda2b0a21fc3f7087e185c1c783fd08ba1e2c6798b2916991e2e1e0833716760144527808f147a2fe40c08eeb1751185e21f83fd1a462d745258cec887f10fc30b84888e6b33dc5b083c1066e293c5d6816d17f9185e1fe845d0b0e339405483370782131459d876d149a293c5ea86cf1719161e2628a2714ee29341e083370302290c7758a2e88bb11745b1443f892607241e3804d09121314559843f0ebe1b7413683fd0c2e2d32244c3fd1a2d03060d480c1159631c42c383f70b12105424487350f2621d239ac7350b1210547f1809d14f112262c484c5071e10540268ab30eba1d7c3be86dd04da1e2c2ef85810f26316c7b58f27000612247c9811b041a2dcc8498c428f172acc3af86dd0eb61d2c3ae87430b1213140e48c61082a2a4c7f1458787ee161c20a83fd0f26317a2c3c09f082a0ff47f18cf889c31d743ad875f0e861d2c36e8794818306a456580c107ee13842c3841503f21cd60518a608b0f162420a8fe310e9138602683f7018216240e48401082a13842628ab30eba1d6c3af877d0e861d2c36e826d0b0e1bd428b84730e6a07e43ca8b971f9e2f9239acfe3170a3f3c5e54587813e2acc026875f0dba09b41fb8589082a3f8c5c88589082a3f8c559875f0dba1d743be84c5078e0fdc7e78587007a10e48228bba8b0f10041c78bd9142e32ea270c09f07ee162420a8fe318b1038633d80e10a2d03062c384c913ae10041c78415078e01341fe83f7083233e4676875d0eb61d7c0fc878b0efa1d2c36e84e11e2a09b42898b951f9e2f8c0a580c08b0f124c0e4841507fa1e3c2c384c5087d161e0468c411fc513c652c8337145110fe39a875f0dba1d6c3a5875d0e860f04013858709e23d9c1ce843f17d52a9608f8aa0952709f43ca41a983522b2a51cc3f714270ff467249d9813e2d224ebc09d14ad13c601384f11f251e7604e8b20843b14141e089d7004e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dca002c093000a2ae40114005807a008c1d483dd002208a400290ab02f213dc00b82e1115d005e01183ab007a00441ee82290286094c3cd8f8f075242ac15d8017074a11242818d6f1eee05a41538357069e19a4713403d889e04bc01183a90126056401e412f87ba008c04980a302b22c7a011c093048a100401183ad010d008e011812f048a16244928092825f09140498401078a17b485981a4804704bc15783a907ba004411490ab02f213dc0118093002231ec37882e11789008e00883dd045242ac27b817900a2091420a83c50bda384c45680230eb606145e782e1178502e65b386e30eba1b9c6ae824f098a3b6c1df80b8825f04bc1ee4179889605e2157c3a9055e0ebc227c245012610045bf8447875a371a1d7c245012617b45fa803d848a384c3b187830eba36ac3be8051078a17b41d784f308b622b40c0875b00462df42598e1f07e61a3c25a803d16f50abe1ee827d00ca0abc1ee80a3048a024c2f68bf5163d10fe3d28016875310fc049824507ba29a400284150756113c1d48093048a0f7453480110452162412990ab1f1e31740e288ad0f4a06147ff8bba8753111c049824507ba29a41d4444f8cba2d9c371875d1c263172223c093048a0f745348c5d012609141ee8a690bda2fd45b9443f812609141ee8a6917690f761ee8c3a8863324c7f18b4087bb10c41f983dc8863024c12285f504921c5c62b43dd98e2024c12282490bea10047e943c18daa024a1d6c6e30eba04121d4c15917210e3e27e8948860305840ac8ba682f3094c0bc4245866e0912170c301089e3ffa14fc16102be333a136c62d10f5091663a83f918ae024c3db8c7083f3091462441cd888e3ffc180905882f33e3c0bc82bb002d06ae239907a820f0054489403d8ce61b2436585330356138c2cd40118126302c008803d08020f140158ef0807b00f463840d58ed62d4201ec3f900220f142508c74804b0dcc13a4011812600f413e810714d2004413680251e421cda012c3c108021b84372874b0dba1c747b28ecb1fb63cd454f81fd05c213543198712802300f408383c10b2e00b403d8401082a0e3c3db81f904da013428780d50f0e009466183ad0dc61d0c25f8f35153e392c27781cd00221b62136c03d020e0f043db8a690cb229641fc8a5e820f041c60540c1880209b40604107820e315c14f833700563b94371875d0802041205cc1610cf6124405c85a0853f00ac14f83a38802021437183f50eba041468b429f849a0fd463e4107820e093414f833787ea31d214fc3f919c9041e1fc83f3020d09b61e384c91b6504be0518b34820f00ac04286e30eba10040828ce4807b30ec049812f000a00f408387b71409041e0978401078200b4083403d825e09b41fc8401078200b401e8c1284db100409783c1005a090408342679e4e3fda0ffc4c502c23fd2097c12f187506a63718ee4825f06a462b83f3025e10040ff422b8bea3f4a0ffc3f518ea09042fa81639fa631c2097c3f308020fd46148fd51859041e2fe901c820b17c460340b989be2e92049c005159500f61248bbc80473a0425f8522800b0fec6388023015202041d5803d012602e41d08005025d02e651c8093804601941fb8005010210041d58093098a0f1405c83a11eda00043a7850d020a178c2f6852f0b12001420a8ef704be1dd45c140b98ef2384c3ad874b0bda0f14297808d1dee3c9412f850d0f5e16240ff402387ee02041d580230172041c1e28a1307fa0cda05cc3f701020eac0838005080202e4831822a817317b4002829e80470fdc01181630171008e1fb808108020eac08382670046418c52942678b1200141d48b7284572dcc8458a28843b11b425b8f9b1efd07fe20a8774825f0ff45c041058f3a28a2011c023098a18ba060cb5b01462a2a002c3fb01020eac002803d878a024a002c03d000a07fc1fb89d8807b0fdc0028c5903fe0014133810507ee30e43bc83fd1e761d7c36e875d0efa100426280b901821bd46218a53043200f403784390236411481a8bba820b041400281ff04ce0ff41fb8779025e087460b412f882a0eac1ee82390bf604bc5248219171d04be20a83ab04262fc409741ff845609b41d185ed03fd0e8e115848884db09b4115c00507ee01440478181149e3bac5dd421d94c639e464a412f87ba29dc09788f8800b1054115800507fa10f459b822b01520ff4002821d18f909b60828c7a800b08ac054826704da105411583fd087a0e5420083a30862001421f444382ee0aec03980f6887f09b420a822b07fa2c9a218c41515c10e8e49380331eda2d0a136c22b0152014413385e307fa04142008415098a3b6c0478a4f0e9e1d6c0c0850d1a7e350c12f8eeb0eea2f22133c0810756024a115c08108020eac04982670456422c52c422b84ce02041d5809307fa08ac546426784da09f404083ab01260ff420084c51db61d743ad872d0e861d2c19b85ed09ca3db41cc80010bc61d3c1d6851104ce243451142679db61d6c69f808f1dfe28f47cc818b1a72099c38f8776866f02041d5809308023b6c3968c4b080202041d580931db61cb41ca808d0b0d09b61fe83a8846342542a5422b8bee1d4a082c081075614bc049c1a90126041456542159f16319c0cb8e90830f09647d04183882a102a0b9c3730ba9041e0d48093020a041c20a816d811a) (ReplayFast.packedGroup 6 0x69e1138e831a65036e4e986b513a103363008255002a007406480cd03da07d47c182270f8209ac2dd40d5804618040d483f501aa056c0bf80db01e213fc32482c1016616e4165893700b23a1c311813d077e119c3e584cd092e112a078c2550b6603a46c4822701f903a66f985b281b703540bf815b004606a412a81c90166019401b82291eee07b421a81ef003a13fc09d8937070a069c2aa80ff0216402c266865b0c5222443ef886b01ae1c0206acc47004618040d4825507ea137401f80c508ae036c22380590452402c21a8449057e0ae4109873905a6050c07480f10b660abc743866f030204541df8e610c4e199c2ea825f0896100c20c875d0eb61df469f87511b3a0352225cb051a262d4c3dc8ce0889306a412a8229086a016401a803f018a115c224844e886b18041378434889306a41fa82290c0209540f78449028616b426f8059018a03ac74383bf0895113e7a78f871b3d112e80584391aea106c0a08181063a06fe225840308321d9438781be8897112c0df431d86ea0c74494444b8e161c3c3a18dc9073233a2224c0c5007e286c07d4447804602ca06dc02301b510d62ea83670551107e8578738870b1804122826f02e509167f78e830771084e06282b9146e37cc74187390b65008e1fa8601014609c46cb85d506e6008c122860104e217546cb80a307ea084a011c1a90c0209c42ea8d9706e61c6c12a819708f2089c154838509a23acc0ab81a90e3618041388d9708f2095411382a90baa0dcc74681910932065c34e83f51aea008a0abc15b02fe055a0d4c3fd03510bfe01984e907960bfa20dc7cb1f720c12200c909120e1a8448243dd87be0ee21e3d04b0a4e172c47a409381260b44233859c835306a463543a98d7e23ba0d4c3f9035109160d18115152106a660581a918e1084e2558a9083a324ac0a041a98352084c05941a995960e8c10981d107ba0ea40d483c714c906a623684b7080600ac12281a90f090ea623684b70752084c54343dd83a211b425b840307462b2c1d48c7307a23ba21d4c40300be147c7c68abd077a0efc347845b1e0610620e8c3a315960ea40e882130175074626182710c0217546cb81811df600ac68d8197095622bc7728f4b0dce1b8c1df870d0eba106420f83e103a239321d4cacb0746084c1d480bb07ba09c46cb86010baa00ac2558ee51e961b8c1df875d15310f760158ee50dca1c745ef83f514e50ea626183a887b70554239870287532b2c1d183db075230ea1edc3f504e218042ea8d970a5e084c1ef8d6b1e9509163008271048a365a1e4c45b093d0ea67378db10f55084e63583a9013a0fe410983dd1e1230ac1d483c917ee0f2c2fd8ab707b630a21eec1050426309a1edcaab1e410f260518c1884270ea404e83a907920e8c56582131e12028c1ee802b07b639ba1eecfb107ba13a465143dd9ce60fe45c3421395960ea41d18f0907ea0f746718e6f0dd21c9c120821310390f7605183f5191d0f4e1df8fd087930ea4051810507f20f240198c631e120f4c1ee8a051e8a1b9438e8bdf1a290f760198ee507b71b9438e8bdf18e50f4e1fc8acd098a2b5c2928b0687930ea4051810507b6065c1fa8deb04be0f247848c5d191e0f4c56343db8752028c1ed8f0907ea317461c85fb07ba39bc371875d17b90f761fc8c39042617ec5758aed1efe1d8c3938abb10390f6e08283c987ea334a1e3c5fb1ffa39ba1d4c3a918d50f1638587090e0a34fc79943a987fa0ea21e0c24115690ea61fc83a31e120ea41e083c5166e00b477286e5165a2d5438e8bde878b0ea454b43c18ef60ea61d18f09180231c41d487b9075f0f2c6394035806a36e21d4d0291d521d743a18b59156d0e962ce82d287470414631438f8bfa2262196c4b708da37e47bf42e184b23fca157cecd0b650aae2ea82a78f963f1a13bc6c1110509461bd84c7037d09160c080991536128a118c37b098e26da0b4c25902d105e61bd82931d3206fa0b4c2bb1c2d04160028c6a81f306440ca815108f2416c7f940df8e820a244e487d1139503066378c6d18aa3adc5bb409384ee174a048c9f5084e277a01ec7c919c9008e01f80f9092a08c2008c84b1092151442640058022008c0498005048a0414060809107e6378401e80df128a094409740df8046024c00280c101220fcc06f8de08183008c1f983dd020a008c0498005048a00f401083c7002210040608251025e17c480e412f849e3122060c3dd007a024c002802101be0f2406040df820a091401e80050126093c63d8c490b8a17b40a180de820b2de4002804d01260f1c70c403d807a001206fc093000a00841e380110802106c80e875f047e0cb2021c0c50086094c15d82e11d2613dc7854091812601341e380110392100437086e50dc634fc3a586dd0eba350c7b28dd708360a1429e8090807b0f1c21a8092800b001452b40178bfa17dc6554005800a008c00883dd002e09441f982450126100462380b918e1005e002801107ba08a412280930802005c01183f3071e08fc01e8029188e02e41d1403d87e6311c05c8b9c8047024c12283dd14d2315a00bc0930046005c1f981590781008e00883dd04a6001411482450126100400b83f307b613f47bc8dff150a10e46ea82ab0236008c6e38e7101bd008e5bd81050f461a6a00bc3dd012609145348401088e)) (q (ReplayFast.packedGroup 6 0x1b0c4dd41958d7a1aec35a89b883271b1c35789cc82631a8c35d89bc8097012c433886f062621a208cc0590b9235ac1de40e790be20f445540c589862c0c7ef8cde80ab39442654041804609bc02c804100aa05f405b819504e901560208055004606fc32b836b1d3a05241b980c5209602da062c4d3070e156413640418352010402a86570572008c1c3803f018a05f407384570b4e134c05b8479026212c42ac80d592b203744fd86a713710316137804100aa195c0d482b907ea008c06280b707fe3a940618192818b06a41fa80c502920ae405b81190442035208cc0990572016408c801d01863e4416983c7041504662698099057201641c3803f08ae3fbc47a83bd0ab2172413640c5857200fc062845705a6167c82e40558046015408c81bfa09202da08cc055004606fc08c817c837f0154011826f008204dc0d4803f023205241b5837307ea0e1c05b807700e6412c7a5898d01ee1344519801d03ea16a415580cf819e330209bc1a90b5607ba08cc195016d01560d4803f04de01641fa805502fa031401a8457089e04646ba83052041046602081a904de00fc02a817d018a115c2d581ef045a035603b8244808309bc020805905b209d408c404184de01640d480410046035415c80e703ae37c401f817d016e16440a041279912331418f812681ab06a401f826f00b20fd40208143004605f4062803508ae113c21c81db026e06fc519863d1af20ee432d81ef077e0bc405b8099047e16c40cb84d301aa06940f9900b193607e410982f9061a259c479828513890be64c388df0506257a109c9a311d2258a0fcc1f906320c4c4c188d70a9226120fcc1f9064226544708549132d07e64bb88d50506256a0f9c1f314aa26720f9c1f306420c644c941f392f20c4c4c041db82fa03141fa8d75083605020dfc04102fa06a401f8137030209bc062845700b200d422780eb08720fd40a18023016e02640c88c6708f2416c6ec82f903de0efc2698375047e16c406a81a5037e326c0ed854f03e6153448b88db063223920f9c98f140e0c644d041db83b60a140f9854511c6243c18c88d883e7246c473831911b9076e0ed85450aa6234a0edc95d12c20c644ba41bfa01606fc82f85490a8a24120d2ccc11912331420185fb065a069457141d783b616ca093c1f915c5010602082d92092046601180b681ab015c5808fdf19b5015e02b8fdf19e20c7c6754057962a0c7c5874041804602dc0d4804104de0ae406a801d01860b4c752905b0a4e015a06ac1a900820ae4011838107ea3a0c01f801f03b6115c0c981d70b66084c183819b0292134c2ac885901aa211c44c828b191101561fa805520b603ce02c803f0231015601f81f3003a070c07981271d09010602a82d9058e0b3416781a90046010402c8275016d0b661b9836f0ba9010601f823b03e6007402042bf8c8635ea155c04b10da21a435c886e80ab0fd40d4803f00aa09bc02c905b0233030c736812520120462137c023017501560d4803f004607cc00e81c3007e0aac137805485574024169826f824e02ea011c02318d5067e5648cd682e739cc1cc8afd1d6a2bfa078c60104de03c40b98d9682cb09c405940e388a2046206bc5671aee27d435689b68023004406b85531141035e4528549114503564398859061e21ea067ccc5097a09b2011c0d5004606a412a83f50c021374078830302ca038c27f80d7088e00dc02c822908a6066473381ed1b4a19243df8e8705521ce4067906f0555066600e85ad20e641e206bc1a901c613fc0b280d5004603c4181817d0292180412a83f50166066411480d683331efc80584cd10f621cc7da885881af0684181817d0292035c03a900b099a35bc2a88859064a20ec2358b4681af01940e4900b08a6133444887df10d620ec06b863720e1038e0b2802301aa06a40cc819f01c606a412a86010b6637fc0f786451b6e02cc7438687055717441d984b2833f18040d482550b6603c41fa8da5033e362416881ef070a08a41ef4199834205f40a4900b099a299c41d416581aa06a401180f1060605f412a83f503320abc15581a904aa03c41578da502ca3a0c39c9008855f00fc00c801d01861f040f682b905a609ac71842ab816615b40c94199835200fc01180f101aa05f4300825507ea408c2d9819908ae064c169810b01ea35d47244199818627720c9c03f08ae0152078c1a904aa10d4071c229016501561698e831cda0ee402a83de81ab03540d480e302fe03c42d685b90d2619b40c9813909a612c20c9c1a901c605fc078802303261ce402c80b2832706a406a81990c02038c0bf80f10b721a4c09d85d509ba188c16c85ad09fe008c12a83f501660a7402c8193077e3a1c1dc8d6f094e055a0c9c4df02fe056c62382bf062201d40c98b0315d22a8422080d90646224a0c9ce7318ad03c612a860101d203c406640e3835203540cc8601007e031422b8193083e06a430080d50332031401f84570326069c1fa82550556050c2d684ff09be008c0f6801b0166113c6ba8439055e106c1df84d3188e0c542de8ae907321c743af80e316050c567398cdf0ece19dc4a5899d062a262a160c31d12520c6c4c3831513310abe22883b88557031401f82130b7235d407d4193818a095481181928333180413781990555064e0c982ae857f223c42a832310ed) (q (ReplayFast.packedGroup 6 0x67c2fb80c0818b240c4c4896d03f6086a060c3fd0b7a054c203824b062d015e0d485a507fa096400b85a507fa06a405b8a8f0d263e0c230859d033612ba00bc1a904520aa4078826b08ca42844a6401583520044011801d006e01642d685a507fa13fc26f83f504b2137416482c705aa08b47d182b5002a015c1bf82ef00f20efc05b808d00c62a3c3498f83061211840cc8355095e10e40a18099002e01d60628ac90ecd005e2d28017128e240c411899b13e225b4081835b04fe07ec132401787fa137c00b85f90bfa2b2466d401787fa137c00b8ac91919005e1fe85f7002e16f4649877f17a5018e0cb8a6c80af0d441ab8057089e05bc84b405786ae0d442298b4502f612c47ad8c36803b132c02b85a500c60acc1c480570b4a018c15981a90046016427f83f5002209640518229003a0aec1578f8f1eee0b4c227812501c640d40d0401d83520044011805700c6028c27f865b006e16b42d283fd04b203045568109003a077c03a8355027635fc44b8538818306a401183f500ae114c0318559045213fc32d85a5056600dc02c85ad07fa041403c829d077e174c2ea80e90a4e0ecc6bf82d301fe030408885f713ea240c4f8899b12da193c216845f06b607ec74440578b4a018c2d683fd0352137c0118059006e0fd4032801104b2041416a822d1f460ad41bf82f105de13442ac8079077e044c3cd8f4f028610e46ba879f0b6e100402b805593ea01544fb405780ae0a2c0834113877e156426885ad0b4a0ff4074845302221eec2fc89f51206208c4c48541024627cc1d989f082231d244f74063899a018a083c173191903ae4db89470512240a031c5ad0b4a018a074c4df0a2a338a073c5b30d021a22066c2ed05c1008e1fe8023017502ce32b845903dd00c635d81f280470ff426981a90022008c078860107ea096426e80310b66403c340867d1d06189c23083dc806306a4008802300620dfc14e80b30f2e365a018c1a901e2180401880cd03ce07643e08111022e12ba06fcaaf0d4a1adc48e40dd81ce0372066c601035203c40d38030804706a40088259004619f42d685a7019a0d0c3cf81ef0412175417682990475033601185a707fa033475981bf01be02d2073c0e7114a1b1444040e78d8e09da06fc023019a3acc1fe80f081bb226c44c86c310f5015e2fb8056819b132c06640cf8cae35c40f740cd8046169c0678d7d0199033e01185ad035200442d382e11b2603362ac80d681930dac82440c78e82035444580c701be0a2406e86b71399008e011860107fa02ea063c0cf0972130c64f402387ea06a400882590b66008c15a81df03d6031c19782b31d06007c06680c8819f32a425e8c9c819b0acc741879f0c4636ec1ee40c9841219b43ab82d2818f008c32b84cb03ad030e25f906480470ff401180ba809327e44fb86a7136d008e0d4801104b216cc01183fd0092089c07881a70f823a0c06680cb022205ec7c18d9b06aa0d5c33582b080930fd41ef81a90022096400a84350b6613fc01183f507fa00c4266837f1c0e01042ac80750276225c2a88049111101d63b8817a80c715646b6819480470fd40d4801104b20aec01180630c0216942d381870ac62afc55881c305a61d141768e17212e0d42031c01103520aec1fa825909ba018c340867d0b5a061c785862707ba10cc6b9816880c70fd41ef83fd002206a41fa802304b216cc05d8063035213fc01f83f507fa096407882af034e3e3c00d83b900620dfc02082d3021e038c07a403182ca431a011d03502de11347ff8a3707be141c0208f4b126d00461fe80110b4a008c0088d6d09a616b40ab40238062008c1c340318022169400881a904de0164018803703be36e408385ad05721ce406380c31f0641cc3368d610d2a0e92018c0110b4a06a413780c91eee01d40a18059006e004427f8501004605f405b8035037e076422785ad087203ac2288d7500f2085420d83bf058200c2064c07504de01640d48037002207746dc817c80eb00442d2801104de008c0d485010b5e3ddc2b681a901e60b4c0df80b6802b005482640558d4227e2020c0630489004602081a900220154137807301ce16a40f782e91b110156008826f00e606a401180c900b201d41dc810f00c602dc0df82d305d20462008c04102fe039c2d3801101ce01040118d9304de02dc02c807707723e540d4822d1b1208840df8d371fde0e1c0ad8df108ca044c02a85591d66075419f80ce8063330409381a500ad004607385a701ce195402081a901ce09bc01b80e9029a0fd402c8079077e00445f68b9f1a2a331c0188ce281d316c407e80e8823316c40f740e7808205fc0118387008204dc31f80c904de008c269811902b60ffc2e680e6823304640ad80e6826f06a413780c90082008c1c3815b016e07d409b822d00ee3e542e585c9078e0ffc2688daf00963304264884e83eb02dc0d48137045a01dc110847914f63e520f9c6c10d8e27220edc9e50d8227820ebc5590329032613780410046056c0bf80b7019218fc2698156819306fc1c381a90192041c02584d319823224264838e837f0b64824419183222204425828310c906460c88287050a210a0c8c841051a218a083c7cb1f720c0a064c1910f9617542e880990276041c0648fc0832304f409f819120b6041a073c0e7109d06564ff819513f6) (ReplayFast.packedGroup 6 0xe47d28161094903fe00483f71ba614342fa8059033209245668ad51f3a16043b187ad01fe170c54a825f0cfe1c540c08297154d06661fb85f504fa10540b18199016d058e0b180708333124c2fa8f370eba1d8c371877d0f5a0664763808704562dec3418f231f162f020ccc00907ee374c286805907aa2b3456a8581148e170c26f825f1ef21c5421c9045154d061e5608fd3186105de12b903d02ee0aec0e2843f03dd002600483f7030d064e0ff8c70807724f403387fc8013105401d8de50011044612f8110830f315c01dca57030e105416d803a831f047c5bc418794ae00ec1fe8dec82e72a842208b02819f1054067416b87422e2204fc405080632c201dcc3b02e6027c01d83f902d631d20b9c03b07f6081201dc173013e2cd40048c7102e61bf401d83cd030d00ee2038027079a3bac0c086ed1b96046c3778ec10075061e5278bbe82e71054004817315960f34008847c82e700245658c7118ee0f342028ee882d7002410f8aca8013315c00486cc82d310142f28ff482af1ca42f280d682ab2b7c06b8ada82a7019c48141158c3a1882004c0091875002e69f800a8013002452b400d8b1a0032005c18d00160032003c07b0bbe101411980071fe9002e2df8d9c8013315c0ab809f18ae002c20a815700120cda01fcb7f00862f12005cc7718ae05a40058113007e027c565403f8f863b9c371875d16d231ca005c4150022027c584827102a6365c773816b030e05cc2628415002211ec28c8271013e3b9c37286dd0dc234f437580211b2e06043e1811502aa372423987b51e6210e405e800b00d6046c01f8ba0830f365c0c087c3082a00440c38115082a00440aa83db1a3e085c61641879b2e05ce20a8011032e34720b5c4b708061b8437187550eba0f4c0884153800a10540a9416982ae315a0b2c41502b7004463a415787ee08120aac41500222fba0a9c01119fd04ce2c08473080a3dcc119875d0eb60e4c1c8877d0266123417e86790ce21862006c46d001905462c085df1259045e0278116829b11cc0aa8f2d1e2104962018124827f03fc673413784920214027c6e9009e1b82098c005169d049e07f8c7680830e3478884730dd60102092c4070da1000e0b084bf08063f4c7fa821d0b26000a091c11f1711047608f8b9082331f4c119404f8e4e1eb469f804e822f092476341159a3e0f445444113800a318a001c003000e099a088cf4b1b22365a086c16b1f0a192a084c923050624ca083c0211eb901e608682c300f1041667884e71849040e2838f7881ff09843b7404f849217842c0826108261e841568d5709ea1cfc40482910b8607f4328804f06c20b1207ecf97076901de03b897b137503ce0af80f281eb104c75840f3805a2e62078d0431b0a3d32074ca7d06c609e2073c0a91615035e02f8691080612f43ad80d70b8e1d5412f850d1b2e0b5c1de40e384be397206bc05f0bca12f420786910ec61d6c2e387ad0eaa143471583bd07ce0f22067c01118ed033601583c0802f18e400b80ce819727e445e849d13e103264a786ad1265031e2b380d7018e1b143598a08818f035c2b389c70d56270a062c639019d03064ef89e30d42278205ac9ab0d7e2782059c147031d024e35d819280ef1af40984075864e073a039c589048d00fe01f80f480af11ec540404180fa1d62011c53106b90076326857e802f36b46a7822f03dd004600883a2802b27544e986a113a100460d48011002a147c55e86670bfe1ef427c84dd002e25340fb85771b5a18e4642889f0c4d005e2ff851f0e99005600885ff035213e428f8abd14561ef41fe8f0909ba00544a6869303ee15dc6d68c85077a1184329811d0169005600885ff035213e47af851f157a28ac28f87bd0d3a188c30d80930a3e1ef402f811d077a21446b082cb03aa1112008c3f90352004401183f5006e005400e84d3002e0334020822907120d9c1b284b0808309640f7818701fa362c197845320e63a5c15e40178352134c00b822d04b2054402c805700ee0b4c23283b8802f06a412c815105c203f400b83fd00b202dc825819b05a639442328d44802f18040548016803b06a40088015003a0ff4066855909a2008c53e8073045201041b283fe80e7033412c81ef030e03f432b8d8b065e0d041fe85b3027e18046c18897107100760088015004601d400e8057835208a403b80731f2a015c2d38059035206fc1fe8e8680af06a412c85b30b9606a412c83fd016e0ffc07c80c906a23edc1a9401d8352004412c8075002a03f40c380570ab213440118059006e0fd405983bd08a60072059c1a904b200dc21a8187058e0b3c02c8eaf00b20ecc1fe8ea7016d01d60088015004601d4020c1a904b2016482d822d0452137403b8f950772010423180e70b960ff41ff40758352008c1fa80150022061c01b825908a6054402c82e105a603f402b855909a201d41de801d803a19f421b82bc80eb00540d4801104b2015c2688023006e137408a846301ce0af4300867d07fa0ffc2e680c680af06a40088259002a02ca00ec5b30b92035200ac4d3004600742d28011002a015c15983890b4a0044011801d0352005402b82b300b20fd4185829d0ba61754293869305a63e0c23280cb095e0ee439c843703020efc21c845301e6050c06881a9045209f42d283fd09be01940e48075018a)))) (q (q (ReplayFast.packedGroup 6 0x31d401c8009082a10f40008b34800f098440481b305250006000808d0102105405b80070226000401c801f0016002478481e3005a101c63b85df03fe31c400480591e1231dc1df802d0776147407984c902d2311c0a381cd177d002e0008113000e00e400f80091e120164040808d082a078c1df8e87045210bc1dd810f02560b1c00782e905ee311c005824f02be137c0a28c76803f00043b48038800f0024089800100721da47848c0b147e31da002c003184100060068415003e00040028fe30012001c02b811300b23c241ec83bb0a1a2cd42fa84071f3a1d8c3d68126800f003461d40058012010c0038009098a001420b803500b23c241ec83bb0a1a00fc0018779001100fe00184071e6e1d8c3d6813e800b00242628003000a322c02c8f0907b20eec64b850d1ee61d8c3d68b4a8003003401c803f00ae2b2c1d784151fc601e463984c50bea370c3ae877d1b5638d43a184e51e7e0e640008b3508720e840018009149e023c0c08b791dd601c45ed40799946131400480030bda13946e1875d0efa36ac3a180e1073232240b5843900e3110c0bb4057803e31c2003c09d000d00fe0068039003e0ebc20a800300ae01c461587330862101c01f40718bda131417f8c0a80af015c61587331955015e2f6907d210a0bfc60d40438006337a01fcf011db500e60018c56803f0fec00f4035800a000c669401f801a1214003400f8452028c1bf900f0ab609ec863400b844a0a8c0f7400795d2000e003841502b6000a003c00f0d9a002c0038c3a801f002481884150222001e0018165000e007c00480a30006003c7848b38801f00240518131000f002408983d5000600e41148f09001e00d4203801f001a1314003803f0be237a201cc01f0012000c01c8f0918e500e601a800d082a000c008800510a6030a01ac01f0012000c0898f090e31007e00480a3166a003400f800f0d9a101c2f686f31bd22de40218bbe803f007c20385ed001a3f4c00f84070012044c02c8dd30bda003412686f31bd200d200fc3f3001a17b42038081181a00ac12681631569003e0068009014610540018011001e3c243668071124a015c5a38039098a007a038c6cd0012003405185ed00ae42c403c40578d9a00342038c47007302e4004401f87c20432007c0050012028c5a7800d080e0eb40028b671979001e203800908e6052c0078185078a001a006c00901522b2a001c3f30005002e2fa824900f1000e0018112800f06f4022835880070cdc04f84150222000c63f8003001202a400f809f07aa016420a80071d0e046c02b84df159a177c2c08c79097e3df47b4875d025e1b8c59b8dc701662dec0218bc0800f001c001801f007200241ea8059046a375402b84df02e23032003c00318120022001c09f003e001c00680090016283c6418003190d00360058071001a09346198c2b000717b4001400d82c23e9403c86e10dce17b46ae8d2d001a2d82038c00907aa016411a8dd5023613140b090cb1f4a1b9c38681bd1906063459e400b81ce0022003c09f003e0494038800b02a2177c0b08003098a37a40038cc508e62f0c0218b7c80e3007c00585df000601e41268c0e8017027c00f81250bbe3e743ad800901522b3c0058a948073002402c83d50072374c07e83b880af01641ea897e803f007c68c80d707ee027c20a80b7013e015c11f8071003e094c14f80870dce357400480790bda01fc5b08cd1080e02e203fc4c5013e00241ea8dbf0872124403f40d7803e01c486580c38be201e67d286e30eba131420e83e107c60662038c3f71616007e03c801f013e03fc61e8071047e093402b8c0c80e303fc04f801f00f230f41fb80711ee61d743718efd010e30340af807f80ae094c6234079803e0fdc56640718bbe10140b1401f8bbe007c0618405001201646e9809f02c213146f481ff1fa6001c015823f08e6015c01acd4b176200d45b6401f813e030c37b823f003e015e00483d500b20ee42328dd307ee00e420a82291d0e015c26c84fd1f2e14a40f682c901ca04aa02bc3d500b20ee423080391ef207c40f780ef0715007e37b823f080a16042ef80091ba614341fb80711ee61d8c3d685c10d1e170c1af87650e1e1d746d583d500b20ee42308589007210546a58057006a007c2698c150962137c0c0813502723de41d3845500f20d5477140579ee61d743be8057154e01fc0d5813281870fdc20b809f81fe162400483d50146027423b850d02ae18ac04f8103018610740aa80d71962000c65740d78012028c20a80c3083a1d743718efd00f613443b187ad1b56160406b81750b8604646548c1d1912097c2398fa5182a365c5e8823f09be03e20abc0ff030e10140ab41878012028c07f8187187a177c2c0800907aa11dc28680a3013a01642628f730ec61d6c3d685c304be19fc38a818103362e1c7108bb683370a5c554418781fe055e00480a3194d03fe07f827d082a04461fb80b6820700241ea847716d6016420a8611213a156c0818dd481ff002404e80ff0bea04441f083e3162e407c12484c50331044600483d5013a03fc088824900120f5407f809d022208ac0c3815718f1061e07f800907aa00e404e8111045617d469284bf13fa061c507820682232b3423b850d0bea131479b87630eb61eb43aa8ad50b02170c0888ace81ff377c07f41998012) (q (ReplayFast.packedGroup 6 0x357c6f740a980ca04a2051c36906120dac04d403f807e20ba047c919122a1a8448b408d81420042040c80f134a06c44594069885210ac4e8404f82de03da023c673098e17cc1188899069227da020c7811ca500fe41686a1105500460088b34806f028c67a402d95de0f0c57b401180020fc40088aca80530f0c1ce401180020fbc05b800101ce00441f58029010200b45418d17029e3282016c0e7002200b4544803f194900b60738011005a29bc647804f1dcd00b60738161082600b479086e90dc21b9439d8d3f0dba1c747cc808d008e1c1c71f8d991eea15bc0c0804104c63fc422682fb188e14ec01b867b00d102360738011009e2992040c01114ae31c463a80e708263b9c3708d3f1b32098c0b08707031606240c086e50dba1ba439d8021008e0fac0148c57010223c47f8844d05f6311c01b867b049e01a6194832b06ee06bc39880690e22074c3d4408181ea2efa03ecee7007b36141284037849e1b5c0744011800202bc00083ef006e004401b8c3b18ea00b409b403781fa02ca017c93d084e251a014cb790156295c01480bf18ae011c70c83cf18e500a607c80ab010202340588001015a047c05f80d1015604a430683ed08a600a41f0841319ce348468c84411b2a20842ca80d6805300046e3860d006e02a406880bf07da114c08f804700521b9436e80690df21b8469f80ab025205640408dcb1b32097c017807d188e05fc3ec87dd049e00f203ec0ad023e011c01486e50dba01a410686e11a7e366412f80010c1a02040ac80d1015604a437c83ed017e114c0548dcb005e0aa40c0837d06fe01f41b684b114a101f60008d3f008e34f41f2808f07ae2efc0a0868d00323b12017c1b30302083408f804701a201f415082690f9e20440bd817f06720d348638141102e02f4240802f185102a600083ed015a047c02380290dca1b74034820d0dce357438686e11a7e02fc06880ab0252056404087df104602a40e0817f1b320dd412f82a9069a1af4413403780021834056811f008e00a46e386e50dba01a410686e71aba1c343708d3f017e056425a8037047e02a40e080e31b3102a61f0841319ce0fb42458d18806f12d408f81590da61b9c38681bd038206240c580ad02b21b4c3738d5d000202fc01b8ce71a420fb40548d18806f047c023802902b21b4c37286dd00d20b7c3708d3f0dd21e9c000852f0826366413183ed0e5e02fc62b8c75006e31c207ec3eb18ad03e61f7800081e70fac67240ab800202ac63b800107de00040578c3b022e31d2077c8b111ee06cc47540e98b02093c6aa408f817e315c0478c631902000472d8c3a811f023c008c395002231da047cdc70dc234fc39f8c628083023c6528bcd191e32840208ca681cf02b463b40d782ce123a05fc3eb000102b600080ab87d6023a04fc11f06f608f2047cc57002300440ad83ef002231d2028c3f1159500460558011016e1b7c6384011802230ec00080ab015e295c5358c728023000405580810022027c046808f07da0142030c0ad187501463e280190c0e1f1428f8ddd07ae004c03083b704d60a6c2be8a3305ee02fa008c01101ce318c7d580e88023003c63a8c6301ce000462b83ed013e00b40778051081a311c0af824f002239ec37481810e763fc417d80d681df0144206844d0302162c73d40e99d761bbc3718c571e9a2efa073cacb01c30fc400040ab81c22b2c000808d0156276a070c001015b02b456540d782be19d2067c673098e168205cc4d71bdd027e007809f18ad028e1e783c31a0d027e63a8b790146027c78b86e71aba059c054409f8172027c051808100ca05b2051c001019e027c1f880a2819f027c0678001088211ec03284530252047c21184c7103d033e00083ed1765033605b8c7081870f0c57a40b787da0002051c065011a02c204fca5718ae2de4051809f18ea371c3738d5d02b20fb463880a988821a6a04fc09f0745028e0518000813f295c62b8c75016e3c24054809f017211ec36f8b8919461eec0ac84e5073d02e61f68c70816f02a404f80b38102102a054c00114ae028e0558aca813f396c000409d8c3e4312047cf090161021e49f892f0d7a24f203fc2690fae20dc08d81bb00ad01e634b842508460b64258407190f610ac4404059a16a041202bc7e7116a06d441d404388561e4201fc4111c7d00e6412842b105500de2768c14806b0a7407440338b022b52015c53b1bc1007e2c0824d0bba1d1a008c24f0111003e1f78010801b119c1688529133d002e4b588d1051a2592004ca1915d20f0c5794007800e12ba000c00118d5001e3e384ac800b000464d400395f6000620a8001002231dc0198039005a101400185e903fe003c6384003800600240518c3a80072cd400183fd0001000e0c18009000600dc046800104520954006800509f228ac3058dff000e165c1df8fe4800f000c0048001000a095427c860b045237fc5158037006a0f647f24005807231cc006808d0796165a001c01f0bca007c0058407001e00cc001802d03fe00140038ca0800b00cc2038003005a07fc0078c28800700cc007800b080e000c002802b000e07fc648403397e60002003c0cd1cde090437486e10e4e34fc003401f819e0002005c039080e003c005803303260032005c00f0016101c01c802d03fe30a2007c3f90001002e5af80088003) (ReplayFast.packedGroup 6 0x197c58e403b87de00ac2118421084a023407a8079037606d437f803b014e08440d941bb918e232c35d88cc836b06d405341b98bba04a20dac0b7011a01e401580f5042206cc4a88943128e120460641b38be6179c61a41af975e34bc67c84bb163906ae48c89170d4a240a0d4c0f5014e02341f585f90bce30ac67b8b1b1aa634220d2cecf0349024e1bd80a68093176c0498048834f02dc1f584c719d5069605b8c58834320b44f08067122d067e05b8b1319de01dc500419d85e204320cdd0c30251066686081ee823304647ff8b78807b058401e8f0e81bf037c2004197816e2942064c7b10191027e263809e8327064c02486bf0d66282a0cac6b311dd064e02489c70d4a27120c6c6b31265062e49881ef068204420c4c3490221061e12485ee81a3160406840438a5a010c2848578830b051c23f90428307038405d417f885202ea0bcc6b5104904b60b180350abe026a093c5f9024d025604a85d9059a14aa087cbfb01e22c62077c673097211b41c6840f14e21a442c087d507d102f66a9800280570384001802b0492029a015c02b025102d658e80d7163100ae3c4800280470d041b18f0b0135002e01184230842109401589cf135606cc45d80990016029a015c023084610841f68425011a029c05a800b013203bc146828b134a22cc49781ad005621da040c10f05ee04b2037c5f3014d00ae19d834d2041008e01184230132083421083ed07de03d4046817900de1b6c371817f010202a40018da3004200ac041844d017902060bc80810fca06cc40d417f8006008404181430602378c28c4179823602040dd81af117102d605a86648047108c21083ed084a0fbc01189cf135605e436286b313be22544f14179816a273a011c42308420fb41f780f5011a05e44d280230d8226b2011c965004626bc44a86af1361008e07480a7050224bc4d48079039207840f2897d134e18d42ca802282f3108421181790d8e25a20bcc287014d03a62b481788017002c0bf80e9135505fe142828711d502d605a86c70d7626ba0bcc20305ea01920a9c153104505de409806711d905a62148427018d052e3fe87f5051a1faa09ac57b085215da081c2ef0259000e028800280cb019408140ff80ca03fa07ec06501f9014e0298a568163354c058407b82c201ea021c63b1c290076021801c824f382405340e79c16029a067c0c1027902e610c80a68123045c09980cf09da024203dcee70dce3574370807b01ce02e47e54117824e0fac00240d787ae04d205ec169023e052c08b407f94ae01fc00040bb80ca02ea059cda31aca035a00dc0b3003502b605980bc814702cc05640118146004205fc0bf002105d60598d8e805702cc01541238166048a0b9ca8f002105c68248010804b0094008416d82f200420b5c0b306f105a60598b8682cf02cc17941658e7a00420b1c0b30c61025604a801082bf02cc6a4415b81660b720abc0b31409055605987f682a302cc2f5414f88ee00420a2cf4b0021050623c8010827f384400841399b2e004209bc371002104d67c68010826702cc65941318166183a05dc0b30175026e04d8010812f025c008405d80ba0042097c0b315b904ae0598cac825302cc65241278166323a092c0b3195d047e0598ad8823b02cc309411981662f3208bc0b31551044e1398010822302cc1c3410d81660e22082c0b304b900160598004820702cc11d40ff816608da029c053002103f6059823881ab02cc60d40cf8166307a060c197002102ae0ce80108133026400840a581662b6a02fc05f002102460598c1f15be32bc1268161019d007e0598ad9195a007c60d40399052024401c40a181660b241668388810f035404386b70d561b144e64087810e1acc35f8a0c810f272435289ca80f302cc12d40779a060f0c677401d803a14fc53f88a480e7030403989e90d522792039c6a30d6a279a018c195006201cc35f86b7138501ce01889c50d8a281a020c0210081012603b804880c702bc33385d4809f0adc0274059985642d42a1805900c60934055406382c22bba02dca5b216a2e8c617401b84b6244441f4009802202cc0cb800f000202941f6801b00b60fac1f8806309360024039844d0252114c03c80870f7605cc12487c8810f108440c40738cc601cc5694063802200040cb806308461f32031c00100c6108c00880010036016c0cb873d1c5e072c0e88c6880c70044059800f000202941f6801b00b60fc403c8129032e108c71780bf01fa072c031400981fe002203cca57023e048c57381051549016e008805b084211da02dc0110b9e108c39e401b8022065c04d801918d20004050805b00ba006c0098e111b2e0fb4052800f01660fac2118425084201e42ea85d31c5e02fc3e68095125611a4199833d025218942958f9f1222040c04341058dbe2e72081ca5708a6002407f811d0ffa1fcc3fa8b0d0ff103fe52b8f0d07863af436f8c9881fb1fec3f081b30fe903d600880a514ad01fe052801080af01fc1348057036e06e43f140e9850623f2073c3cf00423b940b0853681c713b42d140d78be640ba068c5f31b9d0246350882680d301a404840bf832e0a9c39e40bd93863e9c45240a7802200040538c3a8167000405380108163009c1e1901b0762386c701839b073a07f450e40af8c721a12056c8a7138a3e9c4a840ab9f4a))) (q (ReplayFast.packedGroup 6 0x20c37486e50e4e1b7402085e7007a131c04f89b5008e33e42e9825f00560a3a023c3c3072e05540a6844d17cd00f605b803c808302dc07a80a706f60fac4db8231036234045518cec807f02dc07a8421000a108c212803101d2053c053820d00160dec26d808d07d6005402385f3138a26fc2cc80b30073030c5754015800202dc00a808d02fa052401c816b01ea001443d88850d6e1aec441888109b603a46d38571085221f443f863d012a14d443c81a6807305ac05b842b084e0054046814902fa0fac002888511021ad43518883110e0bd426d84eb1b5a34d443c804b196d00d616682c701fd005605680b7002a000404680be802b000401a800501ea023400a80b71afe0bd407480390ae200fc0a08fc6807f0b3410085d30d3d00e617a8d7100ca186c166869c806b00140438fbd0091001603f8183000a00d40568015884a00c2002c015000a00e4000803f084e12c201fc039011601fc0b1803500e6040c020803f011d010601a804100ce013435a86a31239013601a891e8083010441a86a91061010635a86a3106500e6045800100fe00d41b3815f0052108c01c802f0082013403380da809b00d448386b5120901060bc8826807300d409180390d821aec48d8067106100e601a812303421adc48a8067105500be0a989ce80531084000401580020fbc000808d000602dc0148111000a0054015837500fe000405385b5011a0fac0178ced1e8a1ba439380391a0204e406b825f1a4e17e41494039816e33b41d580e7078601aa017c0b71a2602dc6d186e90e4e359c12f809b003204e41ba818707d617cc01081850982319463d8c591782180c1e1813b068a00ba014c01506ea01fc00080a7006a00a4028802100560214373870d0dd21c9c1f584c70dbe01d411e816119e6048408080391a0a017c06b816d0bf234aa01cc6df098e008401580850dca1c7436e86e10e960f0c02680e701623904040877300d100a6000808d0006001400a800106ea01fc77386e70e1a1ba439384b9047a046c020843902c2029c04f8021030a1b7c1f5802b007201540278b9500522e6a02acbe717c600a677386e50e3a0104010843b1aa601ec014404f889a044201cc08d07d6044402f817101ae05b408681510bf2043c0278baa802b0054053401f81aa04ac276801e802b02dc8368001011a0fac0888035002a17cc2f38d2f19f22c7469480f102c206bc5ff816f003900568368001011a01fc01a8055085605fc06f81630206065c00a80670071015605b906d006a133c0cb8054807f019c01f400580fe0014056c4230001028e05b807d00ea00f203ecaf107862be203ac16100f900160ba82ef05ca00d406080b9000a03cc045817505ca02641ba80a30d761adc4b9898f00ea253c0db80ac814705d41728099014625d40828a068147044418583750d82264406982e30145048e0ed86bb0d6e277a079c17505ca0bbc05c800500ce026407989d312e2048c070817e824704144fb40f382ea0b9417780b9000a019c04c80f312de060c082806881e71ad40ba82e505de02e400280670116048c4e7408b884a0002002c099000a209c401880b104a01d435086b50ff620a40458822800b02640798831100e1b04355882d106a022c400827f084a0012079c6bb0d4a1adc41588051066203404580750ffd03060ba82ef006a03043f887ed0d6e1fba060c03501be0304079812381c2108405d40f3806a23fc17388f681830d940b1811103060fac04680f3018241b46bf800f084a31340cb812315ca17cc48140f3816e0efc0c081a309560514053800317d201f40d240ed816e000c0538cdf0486211467e4095911e21dc35f8888806b00d4000409385e205d2024c049032500d60498035084a108c0538231019900d601a82f102b606740ba8a7d02e20bc415986031c0e187404a4093806a176c04980cb85660672049c03b006902062f98c7480d702dc6808ced16220134640802714063d146a9884514021b84372820f0c661d2c36e8e5f1eca01ac1d884091dd900f668083c319d900ee1f784210846002c05385f30bf200ec07980b701ea0dec04683c31a022be4263803c807702dc07a80d7028a349c04084c706f605da01ac3ef084a1084211802b007603b404980cb006a029c05b808d01ea0fac2f985e719f234a458e837b007b00f411e8f1b11d900d61f78421005606cc211808d01ea0fac01a82f102b605d41c18fb3096204e404d8c85014e006400984df0be6179c07d81af033d032e0658092820b0a1405340cb816e0fbc05385f30bce131c69440938846109404989030356245c0ad83a8812702dc04683ef084a1084211802b007603b408280f5012627dc4e7806710460bdc04086ff13d6029c601815b033a05d41c1833110e2032c09e8899090e2272049c3ef084a1084211802b007603b404983ef0056109409280a3138a0bc40ba81ad117d049605b8421084a03d41f586a5024a002c033881501021bfc0a289b309020692092c2f102b605d41c188c1035a22a2076c1bb01da25444a386bf0d4a24cc0ad895281db03d405c81b3036a053c07681b9016e04944a0813281db02dc2f985e7051a34c4694855d098e062c07641b5816e03d41f580a70be6179c67c8d0b1a520f0c263893a836702dc04680f507d610e45198145014e17cc2f38cf91a16) (q (ReplayFast.packedGroup 6 0x3e05b80f90006001400386450d0a00ac333800f002e002407c8013023a00362118425018d001e001800f1e160014003800d00221a62006c02901f200ac00080f50006003c0f7800908461094006803901d2029c2e88046800f03e401580010006003c0f78019000a108c212800d02e612c400380c505ea02ac1118fee803302dc07c802b00020024002889508461094053837b126a3d544984011804a3aca007c001016e03e400286410d0a00ac333800900920fac0f48423084a1084006855d0ba2008a004c0f9000a000c1a48343068e0cd40008009001e00443208423084a00ac09e84b10b6e007426d8dfd0259004678581ef0e42026a007c0b7000a0d1c1a180f90006199c1528198801302dc0008005068e0d0c07c800302ea024c176802b03de190434286670019000e001800f0022000c0008009014e023403f80050032180c03c802b00360d2400e885b10c218e4354885c803700ac00984230ba203a401d8953031a03aa00cc001000a0024053808d00fe03f4508802700320d341bd884280330014000808d001201fc07e80a71422009c0158556802302dc00180010012029c04683eb00fe001400885cf003e1fa444a807900560dec00c80fd1422006c0c480328033173c2e6807f01ae15d484d8427009a1c8449840159a9e0bdc02b40118006003c05b801500120004046800300fe001444a80190c06004415280351d6600bc21180dc805f02dc19e813f02f5004600180010032180c0028015001201fc0088349068e02a4015818f0fb100660048001011a01fc00280fd1422006400880278692006a00cc0b700fe284407e800107d600143f4808d085601e401588c71192131c02d40158002029c21280b7000a007c04e800100920afc33386850c8a005444a8009000601fc008820d01fa035c00c816f011a0fac03f804f01d9006600280dd01ee12a40b3805d01350056002834906ce057c07b401183220d34015801100320422004c003001e0024000808d00f1002605b8001011a00240ab8161159500260a18003002a0024017800f016e000c0008425001a023403f800500921a1403186690016025c08985d1069e029c0e380e905d60394013402f816e002400180050cce003c3424019851a2482008c8cb11860a1c4624009802a050c000808d0006001430d86430c8a18e41a78011003200246bf401980fe004c215860301fa01040534013819224e44ab86c312a5004605b8143112e004c0084015816e050c000808d000600141a18015112e007c00e864301ee0bbc02280138032004c07d401f801e000a00ec0b7000a1a1433384250196003200ac005066a050c00a8093027900560028001066a050c0678483001b108c21285b6800701fc00083ef084202dc00e813100920fac00287e9013a005401e8003003e151c017800d028900be05b813107d600143f4808d0cde029c0d48a11121623f402d8059006d007e0988049000a18e46be8e0705920bdc2118529029e029c0d48a1112320654017401d80920fac0028015007a02340018423084a1084852801d003e002c00290a51b52009e03c802b0296019c46288cf0d62232a00fc0a10126067402183630271007605b808d022e024400e801f025e03bc05240038306108c05b8183000a012c01e808d0cde05940138051048600c40018d1700a70084068405183060234027c4c7000a19bc00186df020e11cc5f7404d816e029c04683eb098e33f466f80bd1851012e1f78182809302dc08a8004808f0dec0da8932808b05d453e809a80832844446403d816e00143338183007a18741f78684807b060c046803d07de01e201ec0050df60b3434c813700be14b40c180a7143e00541f78033816e0fac00287e9112a00ac1bd88c5026a284200ac005002a1a6437d8137059a0b1c07f8052802b01fc0c183ef002900c605b808d04860fac002866f1a5230c45898cef0be6038a013c0b7011a024400e8061003f04a40cd8760803b02dc00f8116802b005400e82f500fe03f401385650846031a013c0b707d600143f48169084a15d200ec07f002a001407f82030306023400e83ef0056108c21284210047053c0da894712661acc4a9401d8b6201e200ac2ed014203fc03f4005800a005417680a10222043403f803101fe007407089010c1202ea00ec03d003a005400282ed06ea05d403f87210272029c10680e1005602ec14a83eb0e461c9404d86e31b561b7402280330046375c036802715e100ce05b80a71b4600cc7238aeb005a009c036403d802a0014176807f021a00c439082a501c202ec30185d4804700f4773807c803b00540508111000a0bb40ba807f01fe043401887210272029c152820d0bb617cc2f3890101c200ac05d83eb0082175c2b4856b0ac201cc01f801d068a008a020cd0b163a211467c4015802a000201cc0e90ae6053a018c2cd058e0192016c0b70071005605b808d01ea0fac002820d08461094210800b07de00c402484db01d2053c0538015007e17cc020837b138a26dc4df89c1035a06dc2cc8535116e20540598373021600b40fb87da808303d421080050846109401880e9029e029c1f5808d00160fbc00a803f0be608c201fc07d02c200f200ac0f5084200142118425006203a40a780a709b60fbc005808d07d60054106837b007e028c03e81810042) (ReplayFast.packedGroup 4 0x2dc002800101f2142a000c0b7001203e400181c906160014003823f06960d3400080f5001602bc00680110026003c095837b10d2220c093872a802702dc0068007047e03e4001800101ea004401080890dce3574002800b0d0a190c06686df0d3627b408b84410231004605b800d000a03e400586850c82190c003800107d60d3407080090022004c08f8aeb00de0dec440842910f1004e263806106f617cc0384011816e003400280f900161a143208643000e00041f5834d01c200240978b1115e20dec2638879084e21ea006c0b701f2000c070800d000a002c342864300223ffc6c3401180220574070800d1539004605b80e1159a003605b800501f2002c3428643000605840a3815916f63ffc5e0400b814e001c0008005084a108c333834d00120dec005887b11021abc443400b816e003c053837b01f2001c0008009000a002c2108667001a03d41f5834d0696038411f8011002605145198da901b203dc5bd4013816e0014337803f00ee014c0164011816e03e40038001000a109421180090cce00341a6806301320052007c0a706f603e40038001001200140058425084603d41f5834d01c2131c118887b0bf217cc2f38161016a00fa003c0b7001203e400280070c8a1a14333800f000203d4212801b014d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22046 : (runProg 6 (evenMask 217) (s22046,get4 s22046 0) p22046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s22046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4964,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z5857,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1959 37),(R (R Z7489 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2889⟩,⟨⟨Z247,Z5144,Z247,Z247⟩,⟨Z1205,(R (R Z6856 u44 44) u108 108),Z1205,Z1205⟩,⟨Z2341,(R (R Z7623 u21 21) u85 85),Z2341,Z2341⟩,Z3202⟩,⟨⟨(R u27 Z518 27),Z5380,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,Z7012,Z1483,Z1483⟩,⟨Z2586,Z7784,Z2586,Z2586⟩,Z3433⟩,⟨⟨Z724,Z5601,Z724,Z724⟩,⟨(R Z1653 u80 80),(R (R Z7224 u21 21) u85 85),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u37 Z2703 37),Z3749⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5025,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z6732,Z1018,Z1018⟩,⟨(R u102 (R u72 Z2050 72) 102),(R (R Z7524 u44 44) u108 108),(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u72 Z383 72),Z5179,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1241 72),(R (R Z6910 u44 44) u108 108),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2404,(R (R Z7667 u44 44) u108 108),Z2404,Z2404⟩,(R u64 Z3265 64)⟩,⟨⟨(R u16 Z582 16),Z5420,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1513,(R (R Z7046 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2627,(R (R Z7830 u44 44) u108 108),Z2627,Z2627⟩,Z3545⟩,⟨⟨(R Z772 u80 80),Z5702,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1749 102),(R (R Z7275 u44 44) u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R Z2778 u38 38),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5074,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z6775,Z1107,Z1107⟩,⟨Z2135,(R (R Z7575 u21 21) u85 85),Z2135,Z2135⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z429 u25 25),Z5309,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1356 u89 89),Z6957,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u64 (R u16 Z2445 16) 64),(R (R Z7705 u44 44) u108 108),(R u64 (R u16 Z2445 16) 64),(R u64 (R u16 Z2445 16) 64)⟩,(R u64 Z3281 64)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5474,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1538,Z7114,Z1538,Z1538⟩,Z2656,Z3632⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5743,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1819,(R (R Z7326 u21 21) u85 85),Z1819,Z1819⟩,Z2827,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5101,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R (R Z6816 u21 21) u85 85),Z1158,Z1158⟩,⟨Z2207,(R (R Z7595 u21 21) u85 85),Z2207,Z2207⟩,(R u57 Z3111 57)⟩,⟨⟨Z484,Z5352,Z484,Z484⟩,⟨(R u27 Z1402 27),(R (R Z6985 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2547,(R (R Z7749 u44 44) u108 108),Z2547,Z2547⟩,Z3372⟩,⟨⟨(R u16 Z686 16),Z5529,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1572 27),Z7168,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2677,Z3692⟩,⟨⟨Z920,Z5784,Z920,Z920⟩,⟨(R u37 Z1879 37),Z7358,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2863,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4980,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z980 91),Z5870,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),(R (R Z7493 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2897⟩,⟨⟨(R Z272 u38 38),Z5150,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1212,(R (R Z6866 u44 44) u108 108),Z1212,Z1212⟩,⟨(R Z2350 u38 38),(R (R Z7636 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u91 Z541 91),Z5402,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7019 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2592,Z7792,Z2592,Z2592⟩,Z3469⟩,⟨⟨(R u16 Z729 16),Z5634,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z7231 u44 44) u108 108),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2753,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5041,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R (R Z6751 u21 21) u85 85),Z1027,Z1027⟩,⟨(R u72 Z2056 72),(R (R Z7546 u44 44) u108 108),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u72 Z391 72),Z5189,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1249,Z6920,Z1249,Z1249⟩,⟨Z2418,Z7673,Z2418,Z2418⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5441,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1524,(R (R Z7082 u21 21) u85 85),Z1524,Z1524⟩,⟨(R Z2642 u123 123),Z7840,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3563⟩,⟨⟨(R u16 Z778 16),Z5712,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1762 u97 97),Z7284,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2794,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5082,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z6796,Z1111,Z1111⟩,⟨Z2152,(R (R Z7582 u21 21) u85 85),Z2152,Z2152⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z443 65),Z5321,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u64 (R u16 Z2455 16) 64),(R (R Z7715 u44 44) u108 108),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩,(R u64 Z3285 64)⟩,⟨⟨(R u16 Z674 16),Z5491,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1542,(R (R Z7130 u44 44) u108 108),Z1542,Z1542⟩,Z2660,Z3641⟩,⟨⟨Z883,Z5750,Z883,Z883⟩,⟨Z1828,(R (R Z7330 u21 21) u85 85),Z1828,Z1828⟩,Z2837,Z3881⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5116,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,Z6830,Z1180,Z1180⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7602 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z3138 121)⟩,⟨⟨Z497,Z5361,Z497,Z497⟩,⟨(R u91 Z1423 91),(R (R Z6994 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2557,Z7754,Z2557,Z2557⟩,Z3378⟩,⟨⟨Z690,Z5544,Z690,Z690⟩,⟨(R u91 Z1590 91),(R (R Z7181 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2682,Z3708⟩,⟨⟨Z926,Z5788,Z926,Z926⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7377 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2869,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5003,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,Z6715,Z1001,Z1001⟩,⟨(R u37 Z1973 37),(R (R Z7497 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2908⟩,⟨⟨(R Z323 u8 8),Z5158,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1224 u8 8),Z6878,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2355 u38 38),Z7646,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u91 Z550 91),Z5408,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1503,Z7024,Z1503,Z1503⟩,⟨Z2604,(R (R Z7799 u44 44) u108 108),Z2604,Z2604⟩,Z3508⟩,⟨⟨Z761,Z5648,Z761,Z761⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7250 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2760,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5054,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z6762,Z1031,Z1031⟩,⟨(R u57 Z2076 57),Z7555,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5198,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1330 u25 25),(R (R Z6946 u21 21) u85 85),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7680,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,(R u64 Z3273 64)⟩,⟨⟨Z640,Z5457,Z640,Z640⟩,⟨Z1528,(R (R Z7096 u21 21) u85 85),Z1528,Z1528⟩,⟨Z2648,Z7849,Z2648,Z2648⟩,Z3572⟩,⟨⟨(R u16 Z784 16),Z5716,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1789,(R (R Z7307 u21 21) u85 85),Z1789,Z1789⟩,(R u102 Z2799 102),Z3833⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5090,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u21 21),(R (R Z6807 u21 21) u85 85),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z2164 u108 108),(R (R Z7586 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z459,Z5330,Z459,Z459⟩,⟨(R u91 Z1390 91),(R (R Z6967 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7728,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3322⟩,⟨⟨Z678,Z5504,Z678,Z678⟩,⟨Z1548,(R (R Z7152 u44 44) u108 108),Z1548,Z1548⟩,Z2664,Z3651⟩,⟨⟨Z896,Z5771,Z896,Z896⟩,⟨Z1837,Z7338,Z1837,Z1837⟩,(R (R Z2853 u103 103) u117 117),Z4539⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5127,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1184,Z6842,Z1184,Z1184⟩,⟨(R u37 Z2284 37),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3166⟩,⟨⟨Z504,Z5370,Z504,Z504⟩,⟨(R u91 Z1427 91),Z6998,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2563,Z7759,Z2563,Z2563⟩,Z3386⟩,⟨⟨Z704,Z5570,Z704,Z704⟩,⟨(R u91 Z1597 91),(R (R Z7216 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2691,Z3715⟩,⟨⟨Z932,Z5819,Z932,Z932⟩,⟨(R u102 (R u101 Z1935 101) 102),Z7383,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R u64 Z2873 64),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5012,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z6724 u44 44) u108 108),Z1008,Z1008⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7505 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u72 Z334 72),Z5174,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1232,Z6897,Z1232,Z1232⟩,⟨Z2389,(R (R Z7653 u44 44) u108 108),Z2389,Z2389⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z560,Z5414,Z560,Z560⟩,⟨Z1507,Z7031,Z1507,Z1507⟩,⟨(R Z2618 u59 59),(R (R Z7821 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3530⟩,⟨⟨Z766,Z5661,Z766,Z766⟩,⟨(R Z1733 u38 38),(R (R Z7258 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2771,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5065,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z6769,Z1038,Z1038⟩,⟨Z2117,(R (R Z7568 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z5270,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1347,Z6953,Z1347,Z1347⟩,⟨(R u64 Z2438 64),Z7693,(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R u64 Z3277 64)⟩,⟨⟨Z656,Z5463,Z656,Z656⟩,⟨Z1534,(R (R Z7103 u21 21) u85 85),Z1534,Z1534⟩,Z2652,Z3596⟩,⟨⟨(R u16 Z793 16),Z5735,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7321 u21 21) u85 85),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2810,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5095,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,(R (R Z6812 u21 21) u85 85),Z1139,Z1139⟩,⟨(R Z2169 u108 108),(R (R Z7591 u21 21) u85 85),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z478,Z5346,Z478,Z478⟩,⟨(R u27 Z1396 27),Z6976,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2516 121),Z7742,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3351⟩,⟨⟨(R u16 Z682 16),Z5508,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u27 Z1559 27),(R (R Z7156 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2670,Z3670⟩,⟨⟨Z913,Z5776,Z913,Z913⟩,⟨Z1854,Z7343,Z1854,Z1854⟩,(R (R Z2858 u103 103) u117 117),Z4906⟩⟩,⟨⟨⟨Z191,Z5139,Z191,Z191⟩,⟨(R Z1196 u85 85),Z6846,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2296 37),(R (R Z7618 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3175⟩,⟨⟨Z509,Z5376,Z509,Z509⟩,⟨Z1446,Z7006,Z1446,Z1446⟩,⟨Z2580,Z7766,Z2580,Z2580⟩,Z3415⟩,⟨⟨Z716,Z5591,Z716,Z716⟩,⟨(R u64 (R u16 Z1622 16) 64),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,Z2696,Z3722⟩,⟨⟨(R u27 Z938 27),Z5849,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7389,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u64 Z2877 64),Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4972,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z971 91),Z5858,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),(R (R Z7490 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2891⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5145,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1206,(R (R Z6863 u44 44) u108 108),Z1206,Z1206⟩,⟨Z2342,(R (R Z7625 u21 21) u85 85),Z2342,Z2342⟩,Z3203⟩,⟨⟨(R u27 Z522 27),Z5399,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7016 u44 44) u108 108),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2587,Z7785,Z2587,Z2587⟩,Z3441⟩,⟨⟨(R u16 Z725 16),Z5602,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1654 u128 128),(R (R Z7225 u21 21) u85 85),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u37 Z2706 37),Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,(R (R Z6735 u21 21) u85 85),Z1019,Z1019⟩,⟨(R u102 (R u72 Z2052 72) 102),Z7525,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 Z385 72),Z5180,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1243 72),Z6911,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2406,(R (R Z7669 u44 44) u108 108),Z2406,Z2406⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z589 u44 44),Z5427,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1515,(R (R Z7055 u21 21) u85 85),Z1515,Z1515⟩,⟨Z2630,Z7834,Z2630,Z2630⟩,Z3546⟩,⟨⟨(R Z773 u80 80),Z5703,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1750 102),(R (R Z7276 u44 44) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2779 u38 38),Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5077,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z6776,Z1108,Z1108⟩,⟨(R Z2140 u44 44),(R (R Z7578 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z434 65),Z5313,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1357 u89 89),(R (R Z6959 u21 21) u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u64 Z2449 64),(R (R Z7712 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(R u64 Z3282 64)⟩,⟨⟨Z671,Z5477,Z671,Z671⟩,⟨Z1539,Z7115,Z1539,Z1539⟩,Z2657,Z3633⟩,⟨⟨(R u65 Z859 65),Z5747,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1822,(R (R Z7327 u21 21) u85 85),Z1822,Z1822⟩,Z2829,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z6819,Z1167,Z1167⟩,⟨Z2211,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z2211,Z2211⟩,(R u57 Z3112 57)⟩,⟨⟨Z485,Z5357,Z485,Z485⟩,⟨(R u27 Z1403 27),Z6986,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2551,(R (R Z7750 u44 44) u108 108),Z2551,Z2551⟩,Z3373⟩,⟨⟨(R u16 Z687 16),Z5530,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1584 91),Z7170,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2679,Z3694⟩,⟨⟨Z921,Z5785,Z921,Z921⟩,⟨(R u37 Z1880 37),Z7359,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2865,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4984,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z5871,Z985,Z985⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2898⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z5153,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1214,Z6870,Z1214,Z1214⟩,⟨(R Z2351 u38 38),Z7643,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u91 Z544 91),Z5404,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,(R (R Z7020 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2593,Z7794,Z2593,Z2593⟩,Z3470⟩,⟨⟨(R u16 Z732 16),Z5636,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1658 u80 80) u128 128),Z7234,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2754,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5051,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R (R Z6757 u44 44) u108 108),Z1028,Z1028⟩,⟨(R u72 Z2057 72),(R (R Z7548 u44 44) u108 108),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u72 Z392 72),Z5190,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1307,Z6921,Z1307,Z1307⟩,⟨Z2427,Z7674,Z2427,Z2427⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5443,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1525,Z7085,Z1525,Z1525⟩,⟨(R Z2644 u123 123),Z7843,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3564⟩,⟨⟨(R u16 Z780 16),Z5713,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1765,Z7287,Z1765,Z1765⟩,(R u102 Z2795 102),Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z6800,Z1113,Z1113⟩,⟨Z2161,(R (R Z7583 u21 21) u85 85),Z2161,Z2161⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z447 65),Z5323,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1381 91),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7716 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u64 Z3288 64)⟩,⟨⟨(R u16 Z675 16),Z5492,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1544,Z7133,Z1544,Z1544⟩,Z2661,Z3642⟩,⟨⟨Z885,Z5751,Z885,Z885⟩,⟨Z1830,Z7333,Z1830,Z1830⟩,Z2839,Z3890⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5120,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1181,Z6833,Z1181,Z1181⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z3144 121)⟩,⟨⟨Z498,Z5363,Z498,Z498⟩,⟨(R u91 Z1424 91),Z6995,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2558,Z7755,Z2558,Z2558⟩,Z3380⟩,⟨⟨Z691,Z5547,Z691,Z691⟩,⟨(R u91 Z1591 91),Z7182,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2683,Z3710⟩,⟨⟨Z929,Z5798,Z929,Z929⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z7378 u44 44) u108 108),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R u64 Z2870 64),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5005,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z6717,Z1002,Z1002⟩,⟨(R u37 Z1974 37),(R (R Z7498 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2909 u128 128)⟩,⟨⟨(R Z324 u8 8),Z5163,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1225 u8 8),Z6881,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2382,Z7648,Z2382,Z2382⟩,Z3251⟩,⟨⟨(R u91 Z554 91),Z5409,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,Z7025,Z1504,Z1504⟩,⟨Z2606,(R (R Z7818 u44 44) u108 108),Z2606,Z2606⟩,Z3509⟩,⟨⟨Z763,Z5656,Z763,Z763⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7253,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2762,Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1033,Z6765,Z1033,Z1033⟩,⟨(R u121 Z2093 121),Z7559,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5258,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1331 u25 25),Z6948,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7685,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z643,Z5460,Z643,Z643⟩,⟨Z1529,(R (R Z7097 u21 21) u85 85),Z1529,Z1529⟩,Z2649,Z3575⟩,⟨⟨(R u16 Z787 16),Z5721,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1799,Z7310,Z1799,Z1799⟩,(R Z2801 u117 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5091,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,(R (R Z6808 u21 21) u85 85),Z1132,Z1132⟩,⟨(R Z2165 u108 108),(R (R Z7588 u21 21) u85 85),(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z3093⟩,⟨⟨Z471,Z5334,Z471,Z471⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6968 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z7734 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3326⟩,⟨⟨Z679,Z5505,Z679,Z679⟩,⟨Z1550,(R (R Z7153 u44 44) u108 108),Z1550,Z1550⟩,Z2665,Z3661⟩,⟨⟨Z898,Z5772,Z898,Z898⟩,⟨Z1847,Z7339,Z1847,Z1847⟩,(R (R Z2855 u103 103) u117 117),Z4659⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5131,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,Z6843,Z1193,Z1193⟩,⟨(R u37 Z2285 37),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u64 Z3172 64)⟩,⟨⟨Z506,Z5371,Z506,Z506⟩,⟨(R u91 Z1428 91),(R (R Z7002 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2571,Z7760,Z2571,Z2571⟩,Z3390⟩,⟨⟨Z705,Z5581,Z705,Z705⟩,⟨(R u91 Z1598 91),(R (R Z7217 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2693,Z3716⟩,⟨⟨Z933,Z5843,Z933,Z933⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7384,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u64 Z2874 64),Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5014,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1010,Z6725,Z1010,Z1010⟩,⟨(R (R Z2034 u8 8) u38 38),Z7506,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5175,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u72 Z1233 72),Z6901,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2392,(R (R Z7660 u44 44) u108 108),Z2392,Z2392⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z565,Z5415,Z565,Z565⟩,⟨Z1509,Z7032,Z1509,Z1509⟩,⟨Z2621,(R (R Z7823 u44 44) u108 108),Z2621,Z2621⟩,Z3538⟩,⟨⟨Z768,Z5689,Z768,Z768⟩,⟨(R Z1734 u38 38),Z7262,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2774 u38 38),Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5066,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1040,Z6770,Z1040,Z1040⟩,⟨Z2122,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z2122,Z2122⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z5273,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1350,Z6954,Z1350,Z1350⟩,⟨(R u16 Z2439 16),Z7695,(R u16 Z2439 16),(R u16 Z2439 16)⟩,(R u64 Z3278 64)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5466,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1535,(R (R Z7104 u21 21) u85 85),Z1535,Z1535⟩,Z2653,Z3603⟩,⟨⟨(R u16 Z796 16),Z5736,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7322 u21 21) u85 85),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2813,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5098,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u85 85),(R (R Z6813 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,(R (R Z7592 u21 21) u85 85),Z2170,Z2170⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z480,Z5348,Z480,Z480⟩,⟨(R u27 Z1397 27),Z6977,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2529 121),Z7744,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3352⟩,⟨⟨(R u16 Z683 16),Z5509,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1564 27),Z7159,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2674,Z3689⟩,⟨⟨Z914,Z5779,Z914,Z914⟩,⟨Z1860,(R (R Z7346 u44 44) u108 108),Z1860,Z1860⟩,Z2859,Z4910⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5141,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1200 u85 85),(R (R Z6849 u44 44) u108 108),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2329,(R (R Z7619 u21 21) u85 85),Z2329,Z2329⟩,Z3178⟩,⟨⟨Z510,Z5377,Z510,Z510⟩,⟨Z1447,(R (R Z7009 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2582,(R (R Z7769 u44 44) u108 108),Z2582,Z2582⟩,Z3417⟩,⟨⟨(R Z719 u80 80),Z5596,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u64 (R u16 Z1626 16) 64),(R (R Z7221 u21 21) u85 85),(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,Z2697,Z3724⟩,⟨⟨(R u27 Z941 27),Z5850,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7392,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,Z2878,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4976,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z973 91),Z5863,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),(R (R Z7491 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2892⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5146,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1208,(R (R Z6864 u44 44) u108 108),Z1208,Z1208⟩,⟨Z2345,(R (R Z7627 u21 21) u85 85),Z2345,Z2345⟩,(R Z3205 u128 128)⟩,⟨⟨(R u27 Z528 27),Z5400,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7017 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2588,Z7788,Z2588,Z2588⟩,Z3443⟩,⟨⟨(R u16 Z726 16),Z5604,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7228,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u37 Z2708 37),Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5039,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,Z6737,Z1022,Z1022⟩,⟨(R u102 (R u72 Z2053 72) 102),Z7526,(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u72 Z386 72),Z5187,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1244 72),Z6913,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2407,(R (R Z7670 u44 44) u108 108),Z2407,Z2407⟩,(R u64 Z3267 64)⟩,⟨⟨Z593,Z5431,Z593,Z593⟩,⟨Z1517,Z7057,Z1517,Z1517⟩,⟨Z2632,Z7835,Z2632,Z2632⟩,Z3547⟩,⟨⟨(R Z774 u80 80),Z5710,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1752,Z7279,Z1752,Z1752⟩,(R u102 Z2791 102),Z3813⟩⟩,⟨⟨⟨Z88,Z5078,Z88,Z88⟩,⟨Z1109,Z6777,Z1109,Z1109⟩,⟨(R Z2141 u44 44),(R (R Z7579 u21 21) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z437 65),Z5316,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6960 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u16 Z2450 16),(R (R Z7713 u44 44) u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u16 Z672 16),Z5479,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1540,(R (R Z7121 u44 44) u108 108),Z1540,Z1540⟩,Z2658,Z3635⟩,⟨⟨(R u65 Z866 65),Z5748,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1824,(R (R Z7328 u21 21) u85 85),Z1824,Z1824⟩,Z2830,Z3868⟩⟩,⟨⟨⟨Z141,Z5111,Z141,Z141⟩,⟨(R Z1169 u21 21),(R (R Z6822 u44 44) u108 108),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2214,(R (R Z7599 u21 21) u85 85),Z2214,Z2214⟩,(R u57 Z3124 57)⟩,⟨⟨Z488,Z5359,Z488,Z488⟩,⟨(R u91 Z1421 91),Z6987,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2553,(R (R Z7751 u44 44) u108 108),Z2553,Z2553⟩,Z3375⟩,⟨⟨Z688,Z5532,Z688,Z688⟩,⟨(R u91 Z1585 91),(R (R Z7175 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2680,Z3696⟩,⟨⟨Z922,Z5786,Z922,Z922⟩,⟨(R u37 Z1881 37),Z7360,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u64 Z2867 64),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4988,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,Z5872,Z989,Z989⟩,⟨(R u37 Z1971 37),(R (R Z7495 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2904⟩,⟨⟨Z300,Z5154,Z300,Z300⟩,⟨Z1219,Z6871,Z1219,Z1219⟩,⟨(R Z2353 u38 38),Z7644,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u91 Z546 91),Z5405,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1501,Z7022,Z1501,Z1501⟩,⟨Z2594,(R (R Z7797 u44 44) u108 108),Z2594,Z2594⟩,Z3472⟩,⟨⟨(R u16 Z733 16),Z5639,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7235,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2755,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z6760,Z1029,Z1029⟩,⟨(R u57 Z2067 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u72 Z395 72),Z5191,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1328 u25 25),(R (R Z6925 u44 44) u108 108),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7675,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5452,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1526,(R (R Z7088 u44 44) u108 108),Z1526,Z1526⟩,⟨(R Z2646 u123 123),Z7844,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3568⟩,⟨⟨(R u16 Z781 16),Z5714,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1787,Z7288,Z1787,Z1787⟩,(R u102 Z2796 102),Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5085,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z6801,Z1114,Z1114⟩,⟨Z2162,(R (R Z7584 u21 21) u85 85),Z2162,Z2162⟩,Z3052⟩,⟨⟨(R u65 Z450 65),Z5325,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7718,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R u64 Z3290 64)⟩,⟨⟨Z676,Z5493,Z676,Z676⟩,⟨Z1546,Z7134,Z1546,Z1546⟩,Z2662,Z3644⟩,⟨⟨Z890,Z5752,Z890,Z890⟩,⟨Z1831,(R (R Z7336 u44 44) u108 108),Z1831,Z1831⟩,Z2841,Z3891⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5124,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1182,Z6839,Z1182,Z1182⟩,⟨(R u37 Z2278 37),(R (R Z7606 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z499,Z5366,Z499,Z499⟩,⟨(R u91 Z1425 91),Z6996,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2560,Z7756,Z2560,Z2560⟩,Z3382⟩,⟨⟨Z702,Z5568,Z702,Z702⟩,⟨(R u91 Z1592 91),(R (R Z7202 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2685,Z3712⟩,⟨⟨Z930,Z5799,Z930,Z930⟩,⟨(R u102 (R u101 Z1933 101) 102),(R (R Z7379 u44 44) u108 108),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,Z2871,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5008,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z6718 u21 21) u85 85),Z1003,Z1003⟩,⟨Z2011,(R (R Z7499 u21 21) u85 85),Z2011,Z2011⟩,(R Z2911 u128 128)⟩,⟨⟨(R u72 Z331 72),Z5165,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1227 u8 8),(R (R Z6888 u21 21) u85 85),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2386,Z7649,Z2386,Z2386⟩,Z3252⟩,⟨⟨(R u91 Z557 91),Z5412,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1505,Z7027,Z1505,Z1505⟩,⟨Z2613,(R (R Z7819 u44 44) u108 108),Z2613,Z2613⟩,Z3512⟩,⟨⟨Z764,Z5657,Z764,Z764⟩,⟨Z1712,Z7254,Z1712,Z1712⟩,Z2764,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5056,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1034,(R (R Z6766 u21 21) u85 85),Z1034,Z1034⟩,⟨(R u121 Z2106 121),Z7564,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u72 Z402 72),Z5261,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1344,Z6949,Z1344,Z1344⟩,⟨Z2435,Z7688,Z2435,Z2435⟩,(R u64 Z3275 64)⟩,⟨⟨Z645,Z5461,Z645,Z645⟩,⟨Z1530,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1530,Z1530⟩,Z2650,Z3577⟩,⟨⟨(R u16 Z789 16),Z5732,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1811,Z7314,Z1811,Z1811⟩,Z2806,Z3839⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5092,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,(R (R Z6810 u21 21) u85 85),Z1134,Z1134⟩,⟨(R Z2166 u108 108),(R (R Z7589 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z472,Z5340,Z472,Z472⟩,⟨Z1394,(R (R Z6969 u21 21) u85 85),Z1394,Z1394⟩,⟨(R u57 Z2490 57),Z7735,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3339⟩,⟨⟨Z680,Z5506,Z680,Z680⟩,⟨Z1551,(R (R Z7154 u44 44) u108 108),Z1551,Z1551⟩,Z2666,Z3663⟩,⟨⟨Z910,Z5773,Z910,Z910⟩,⟨Z1848,Z7340,Z1848,Z1848⟩,(R (R Z2856 u103 103) u117 117),Z4669⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5136,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,Z6844,Z1194,Z1194⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u64 Z3173 64)⟩,⟨⟨Z507,Z5372,Z507,Z507⟩,⟨(R u91 Z1429 91),Z7003,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2574,Z7763,Z2574,Z2574⟩,Z3401⟩,⟨⟨Z707,Z5584,Z707,Z707⟩,⟨Z1606,(R (R Z7218 u21 21) u85 85),Z1606,Z1606⟩,Z2694,Z3718⟩,⟨⟨Z934,Z5847,Z934,Z934⟩,⟨(R u102 (R u101 Z1937 101) 102),Z7385,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,Z2875,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5019,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1011,Z6726,Z1011,Z1011⟩,⟨(R (R Z2035 u8 8) u38 38),Z7507,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u72 Z380 72),Z5176,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1235 72),(R (R Z6904 u21 21) u85 85),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2401,Z7661,Z2401,Z2401⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u16 Z570 16),Z5416,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1511,Z7034,Z1511,Z1511⟩,⟨Z2623,(R (R Z7824 u44 44) u108 108),Z2623,Z2623⟩,Z3539⟩,⟨⟨Z770,Z5691,Z770,Z770⟩,⟨(R Z1735 u38 38),(R (R Z7272 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2776 u38 38),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,(R (R Z6772 u44 44) u108 108),Z1041,Z1041⟩,⟨Z2126,(R (R Z7572 u21 21) u85 85),Z2126,Z2126⟩,(R u121 Z2975 121)⟩,⟨⟨Z406,Z5294,Z406,Z406⟩,⟨Z1351,Z6955,Z1351,Z1351⟩,⟨(R u64 Z2443 64),(R (R Z7698 u44 44) u108 108),(R u64 Z2443 64),(R u64 Z2443 64)⟩,(R u64 Z3279 64)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5469,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1536,(R (R Z7105 u21 21) u85 85),Z1536,Z1536⟩,Z2654,Z3613⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5737,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7324 u21 21) u85 85),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2815,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5099,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u85 85),(R (R Z6814 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7593 u21 21) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z481,Z5349,Z481,Z481⟩,⟨(R u27 Z1398 27),Z6979,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7746,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3353⟩,⟨⟨(R u16 Z684 16),Z5518,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1570 27),Z7160,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2675,Z3690⟩,⟨⟨Z916,Z5780,Z916,Z916⟩,⟨Z1867,Z7347,Z1867,Z1867⟩,(R u64 Z2861 64),Z4912⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5142,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1201,Z6850,Z1201,Z1201⟩,⟨Z2330,(R (R Z7620 u21 21) u85 85),Z2330,Z2330⟩,Z3193⟩,⟨⟨Z511,Z5378,Z511,Z511⟩,⟨(R (R Z1469 u21 21) u25 25),Z7010,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2583,(R (R Z7776 u44 44) u108 108),Z2583,Z2583⟩,Z3420⟩,⟨⟨(R Z721 u80 80),Z5598,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1634,(R (R Z7222 u21 21) u85 85),Z1634,Z1634⟩,Z2698,Z3743⟩,⟨⟨(R u27 Z945 27),Z5851,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7393,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,(R u64 Z2879 64),Z4962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4977,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z977 91),Z5869,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),(R (R Z7492 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2895⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5147,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1210,(R (R Z6865 u44 44) u108 108),Z1210,Z1210⟩,⟨Z2348,(R (R Z7628 u21 21) u85 85),Z2348,Z2348⟩,(R Z3206 u128 128)⟩,⟨⟨(R u27 Z531 27),Z5401,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1496 u89 89),(R (R Z7018 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2590,Z7791,Z2590,Z2590⟩,Z3446⟩,⟨⟨(R u16 Z728 16),Z5606,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7229,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u37 Z2714 37),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5040,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,Z6745,Z1026,Z1026⟩,⟨(R u72 Z2055 72),(R (R Z7532 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u72 Z389 72),Z5188,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1247 72),(R (R Z6919 u21 21) u85 85),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2415,(R (R Z7671 u44 44) u108 108),Z2415,Z2415⟩,(R u64 Z3268 64)⟩,⟨⟨Z605,Z5432,Z605,Z605⟩,⟨Z1518,(R (R Z7061 u44 44) u108 108),Z1518,Z1518⟩,⟨Z2639,Z7837,Z2639,Z2639⟩,Z3550⟩,⟨⟨(R Z775 u80 80),Z5711,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u102 Z1755 102),Z7280,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u102 Z2793 102),Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5081,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1110,(R (R Z6793 u21 21) u85 85),Z1110,Z1110⟩,⟨Z2150,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z2150,Z2150⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z441 65),Z5320,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u64 (R u16 Z2451 16) 64),(R (R Z7714 u44 44) u108 108),(R u64 (R u16 Z2451 16) 64),(R u64 (R u16 Z2451 16) 64)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u16 Z673 16),Z5490,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1541,Z7124,Z1541,Z1541⟩,Z2659,Z3637⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5749,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1825,(R (R Z7329 u21 21) u85 85),Z1825,Z1825⟩,Z2831,Z3875⟩⟩,⟨⟨⟨Z161,Z5115,Z161,Z161⟩,⟨(R Z1170 u21 21),Z6829,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7601 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z3132 121)⟩,⟨⟨Z491,Z5360,Z491,Z491⟩,⟨(R u91 Z1422 91),Z6988,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2554,(R (R Z7752 u44 44) u108 108),Z2554,Z2554⟩,Z3376⟩,⟨⟨Z689,Z5540,Z689,Z689⟩,⟨(R u91 Z1586 91),Z7177,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2681,Z3707⟩,⟨⟨Z925,Z5787,Z925,Z925⟩,⟨(R u37 Z1885 37),Z7367,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u64 Z2868 64),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5002,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,Z6714,Z995,Z995⟩,⟨(R u37 Z1972 37),(R (R Z7496 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2907 u128 128)⟩,⟨⟨(R Z322 u8 8),Z5155,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1222 u8 8),Z6874,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2354 u38 38),(R (R Z7645 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3211⟩,⟨⟨(R u91 Z548 91),Z5406,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1502,Z7023,Z1502,Z1502⟩,⟨Z2600,(R (R Z7798 u44 44) u108 108),Z2600,Z2600⟩,Z3475⟩,⟨⟨Z739,Z5647,Z739,Z739⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7242,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2758,Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5053,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z6761,Z1030,Z1030⟩,⟨(R u57 Z2070 57),Z7554,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u72 Z398 72),Z5192,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1329 u25 25),Z6926,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7676,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5454,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1527,(R (R Z7095 u21 21) u85 85),Z1527,Z1527⟩,⟨Z2647,Z7846,Z2647,Z2647⟩,Z3570⟩,⟨⟨(R u16 Z783 16),Z5715,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1788,Z7290,Z1788,Z1788⟩,(R u102 Z2798 102),Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5089,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,Z6802,Z1115,Z1115⟩,⟨Z2163,(R (R Z7585 u21 21) u85 85),Z2163,Z2163⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z455 u89 89),Z5326,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1388 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7721,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3317⟩,⟨⟨Z677,Z5503,Z677,Z677⟩,⟨Z1547,(R (R Z7138 u44 44) u108 108),Z1547,Z1547⟩,Z2663,Z3645⟩,⟨⟨Z894,Z5770,Z894,Z894⟩,⟨Z1834,Z7337,Z1834,Z1834⟩,Z2850,Z4079⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5125,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1183,(R (R Z6841 u44 44) u108 108),Z1183,Z1183⟩,⟨(R u37 Z2281 37),(R (R Z7607 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3158⟩,⟨⟨Z501,Z5369,Z501,Z501⟩,⟨(R u91 Z1426 91),Z6997,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2561,Z7757,Z2561,Z2561⟩,Z3384⟩,⟨⟨Z703,Z5569,Z703,Z703⟩,⟨(R u91 Z1596 91),(R (R Z7215 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2688,Z3713⟩,⟨⟨Z931,Z5800,Z931,Z931⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z7380 u44 44) u108 108),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,Z2872,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z6721,Z1005,Z1005⟩,⟨(R Z2032 u38 38),Z7502,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u72 Z332 72),Z5171,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u72 Z1230 72),(R (R Z6894 u44 44) u108 108),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2388,Z7650,Z2388,Z2388⟩,Z3257⟩,⟨⟨(R u91 Z558 91),Z5413,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,Z7029,Z1506,Z1506⟩,⟨(R Z2616 u59 59),(R (R Z7820 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3514⟩,⟨⟨Z765,Z5659,Z765,Z765⟩,⟨Z1726,Z7255,Z1726,Z1726⟩,Z2766,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z6768,Z1036,Z1036⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7567 u21 21) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z5264,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1345,(R (R Z6952 u44 44) u108 108),Z1345,Z1345⟩,⟨Z2437,(R (R Z7690 u44 44) u108 108),Z2437,Z2437⟩,(R u64 Z3276 64)⟩,⟨⟨Z647,Z5462,Z647,Z647⟩,⟨Z1533,(R (R Z7101 u21 21) u85 85),Z1533,Z1533⟩,Z2651,Z3579⟩,⟨⟨(R u16 Z790 16),Z5734,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7320 u21 21) u85 85),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2808,Z3840⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5093,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z1138,Z1138⟩,⟨Z2168,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z2168,Z2168⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z475,Z5341,Z475,Z475⟩,⟨(R u27 Z1395 27),(R (R Z6975 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2493 57),(R (R Z7741 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3341⟩,⟨⟨Z681,Z5507,Z681,Z681⟩,⟨Z1552,(R (R Z7155 u44 44) u108 108),Z1552,Z1552⟩,Z2667,Z3666⟩,⟨⟨Z911,Z5775,Z911,Z911⟩,⟨Z1850,Z7341,Z1850,Z1850⟩,(R Z2857 u103 103),Z4904⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5138,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1195 u85 85),Z6845,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2294 37),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u64 Z3174 64)⟩,⟨⟨Z508,Z5375,Z508,Z508⟩,⟨(R u91 Z1430 91),Z7005,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2577,Z7764,Z2577,Z2577⟩,Z3413⟩,⟨⟨Z714,Z5587,Z714,Z714⟩,⟨(R u16 Z1618 16),(R (R Z7219 u21 21) u85 85),(R u16 Z1618 16),(R u16 Z1618 16)⟩,Z2695,Z3721⟩,⟨⟨Z935,Z5848,Z935,Z935⟩,⟨(R u102 (R u101 Z1938 101) 102),Z7388,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u64 Z2876 64),Z4956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5022,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1016,Z6727,Z1016,Z1016⟩,⟨(R (R Z2037 u8 8) u38 38),Z7510,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z382 72),Z5177,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1237 72),Z6906,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2403,Z7662,Z2403,Z2403⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u16 Z576 16),Z5417,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1512,(R (R Z7040 u21 21) u85 85),Z1512,Z1512⟩,⟨Z2626,(R (R Z7827 u44 44) u108 108),Z2626,Z2626⟩,Z3540⟩,⟨⟨(R Z771 u80 80),Z5694,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1737 u38 38),(R (R Z7274 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2777 u38 38),Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5073,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z6773,Z1095,Z1095⟩,⟨Z2134,(R (R Z7574 u21 21) u85 85),Z2134,Z2134⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z411 1),Z5308,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1353,Z6956,Z1353,Z1353⟩,⟨(R u16 Z2444 16),Z7701,(R u16 Z2444 16),(R u16 Z2444 16)⟩,(R u64 Z3280 64)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5471,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1537,Z7108,Z1537,Z1537⟩,Z2655,Z3620⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5739,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1818,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z1818,Z1818⟩,Z2821,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5100,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z6815 u21 21) u85 85),Z1148,Z1148⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7594 u21 21) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u57 Z3110 57)⟩,⟨⟨Z482,Z5350,Z482,Z482⟩,⟨(R u27 Z1399 27),Z6980,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2541,(R (R Z7748 u44 44) u108 108),Z2541,Z2541⟩,Z3359⟩,⟨⟨(R u16 Z685 16),Z5519,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1571 27),Z7165,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2676,Z3691⟩,⟨⟨Z918,Z5783,Z918,Z918⟩,⟨(R Z1870 u108 108),Z7353,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2862,Z4914⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5143,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1202,Z6851,Z1202,Z1202⟩,⟨Z2336,(R (R Z7621 u21 21) u85 85),Z2336,Z2336⟩,Z3194⟩,⟨⟨Z512,Z5379,Z512,Z512⟩,⟨Z1476,Z7011,Z1476,Z1476⟩,⟨Z2585,(R (R Z7779 u44 44) u108 108),Z2585,Z2585⟩,Z3432⟩,⟨⟨(R Z723 u80 80),Z5599,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1643,(R (R Z7223 u21 21) u85 85),Z1643,Z1643⟩,Z2699,Z3746⟩,⟨⟨(R u27 Z954 27),Z5852,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u102 Z1957 102),Z7395,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2886,Z4963⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22046 ok22046)
