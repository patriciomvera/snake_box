import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s15693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 882808885755805756) (lf 90117) (lf 90117)) (lf 12349489302) (lf 16980549813) (lf 123152819290184)) (node (lf 9731940489) (lf 680003) (lf 3277117) (lf 738665110377365512)) (node (lf 121508719730829) (lf 1531287651155091538) (lf 3416479) (lf 8117504218126684389388)) (node (lf 1523874) (lf 15101305041) (lf 107215269527616) (lf 8117450182627737239578))) (node (node (node (lf 1089541) (lf 1062963868517138502) (lf 1089541) (lf 1089541)) (lf 1531963) (lf 14020088513050675216444) (lf 13960110160)) (node (lf 5838675991) (lf 12027628456416746422278) (lf 3490121) (lf 990866690986786824)) (node (lf 10625756967207516225564) (lf 15034138836) (lf 878307490923020316) (lf 107762877497376)) (node (lf 11611185293) (lf 16443547813) (lf 1135030264486920288) (lf 792721501656055840))) (node (node (lf 10134560903) (lf 68723570810925) (lf 16913268928) (lf 6051162634893771505672)) (node (lf 10268893321) (lf 1794243) (lf 3277149) (lf 9396011020)) (node (lf 29140078370853) (lf 53332555767837) (lf 1135014319756378152) (lf 114361021104176)) (node (lf 62125695688749) (lf 68726792429613) (lf 8412490002516081475612) (lf 8117360116132747804708))) (node (node (lf 221195) (lf 4228341791) (lf 3490073) (lf 120955406614536)) (node (lf 18143888236557) (lf 62127843434569) (lf 3441009) (lf 8707601870102859120652)) (node (lf 8412526040113556504708) (lf 53332690001951) (lf 107214463893556) (lf 14764703814)) (node (lf 434227) (lf 2007251) (lf 94562832203820) (lf 8707854084876131860516)))) (node (node (node (node (lf 286739) (lf 990895278289109052) (lf 286739) (lf 286739)) (lf 8120639541) (lf 991351) (lf 123153356292192)) (node (lf 10805715081) (lf 1613893) (lf 3440961) (lf 7231916385199915925512)) (node (lf 1302559) (lf 14295916741) (lf 125353990062091) (lf 8707854071681992327180)) (node (lf 59926672416805) (lf 1843361) (lf 117660831105096) (lf 936833391197290522))) (node (node (node (lf 2483134469) (lf 990906273539784784) (lf 2483134469) (lf 2483134469)) (lf 103366643826842) (lf 16980549853) (lf 882803944261713956)) (node (lf 14429659287) (lf 44535120453641) (lf 3178833) (lf 990866691121184776)) (node (lf 123705863954585) (lf 15034138776) (lf 1026927927893983260) (lf 10738188320)) (node (lf 15906218125) (lf 1876137) (lf 13087211632) (lf 8707745996286051516448))) (node (node (lf 9740061028098481635332) (lf 106115557187757) (lf 3547567) (lf 630578719320277000)) (node (lf 12416393353) (lf 15906513101) (lf 3277151) (lf 6051252709085342334988)) (node (lf 88255274378863047984037892) (lf 12839366271999406669852) (lf 1026927928967725100) (lf 107764756545596)) (node (lf 62125695672361) (lf 13429788191944845590572) (lf 85766739181596) (lf 8117414159328276348964))) (node (node (lf 1206988891270258698) (lf 11806208975238779502624) (lf 3277089) (lf 7231817306008113594376)) (node (lf 51129237069837) (lf 1513271053890756686) (lf 3473779) (lf 792710506539778060)) (node (lf 31339370061833) (lf 12913153249393756454942) (lf 107214464221236) (lf 13959413840)) (node (lf 1466531) (lf 2007157) (lf 105557948629038) (lf 7674728336952530599984)))) (node (node (node (node (lf 1597573) (lf 107758448328772) (lf 1597573) (lf 1597573)) (lf 8120639529) (lf 206716307161144) (lf 1062947927477813256)) (node (lf 14027071633) (lf 11953940565910645915652) (lf 3227973) (lf 8707655911099364409352)) (node (lf 10671579287) (lf 1098999269653364932) (lf 107212584845336) (lf 107762474844186)) (node (lf 33538124849165) (lf 59930162274341) (lf 13087211592) (lf 7231862355198526914592))) (node (node (lf 11074084997) (lf 33539064504349) (lf 16980353213) (lf 936856486645727300)) (node (lf 14429642887) (lf 1477224663142137864) (lf 3293521) (lf 87970325725196)) (node (lf 123708011454621) (lf 6241869851) (lf 107212987498526) (lf 107763145932836)) (node (lf 130304007577741) (lf 62129722712165) (lf 9664593992) (lf 1062937480237989920))) (node (node (lf 92919001391241) (lf 106115557138605) (lf 3326217) (lf 84671522357256)) (node (lf 85232590831888008332066826) (lf 13758931085) (lf 3514795) (lf 7674566187574735667212)) (node (lf 99517413531813) (lf 123709890928797) (lf 107214463729710) (lf 12617236540)) (node (lf 106114751766697) (lf 130307430383788) (lf 1008892084880998428) (lf 8707745998485074772004))) (node (node (lf 918820095555379332) (lf 12953559217) (lf 3309861) (lf 6936696422425988169736)) (node (lf 51131384602653) (lf 14027423888) (lf 3424633) (lf 882782497476739084)) (node (lf 11342749833) (lf 53332690051105) (lf 107214866546746) (lf 8707583863400931000346)) (node (lf 11363716799950966136882) (lf 8121131061) (lf 98963563282484) (lf 990888681219342384)))) (node (node (node (node (lf 1335443) (lf 990899676470018116) (lf 1335443) (lf 1335443)) (lf 12416622745) (lf 68727732019293) (lf 936847138179645452)) (node (lf 7674638256168252833928) (lf 1026937276495052932) (lf 3211591) (lf 8117450172732132589576)) (node (lf 53330676293663) (lf 14430126230) (lf 878294296783290396) (lf 129752707727386)) (node (lf 12685025453) (lf 16443613413) (lf 116561319755860) (lf 8707601881097975398432))) (node (node (lf 13221798021) (lf 35738221977629) (lf 1139544861982818492) (lf 129754385449030)) (node (lf 1261038683667218440) (lf 876635) (lf 3473751) (lf 107761535320076)) (node (lf 8265006124671490523280) (lf 14698569883) (lf 878300894658461736) (lf 129753378816036)) (node (lf 8707709976289488437388) (lf 68726792478765) (lf 83567715926040) (lf 990879885260718112))) (node (node (lf 756688309476966532) (lf 9298023808194401697948) (lf 3260685) (lf 103363220307976)) (node (lf 120409073901723) (lf 5436465223) (lf 3244397) (lf 7231862344203410636812)) (node (lf 125906229502117) (lf 9298167940976811344028) (lf 13087211566) (lf 120959433146436)) (node (lf 105564995944616) (lf 202317723467824) (lf 92363808948264) (lf 1062939679261245476))) (node (node (lf 10604380294) (lf 12953526433) (lf 3309873) (lf 8707583853505326350344)) (node (lf 121508719730843) (lf 14430150867) (lf 3539321) (lf 936825693676290060)) (node (lf 828759099802157192) (lf 1585320401323032608) (lf 107215269199936) (lf 8117306067439661121562)) (node (lf 1098979476296319140) (lf 7852564565) (lf 105560633049152) (lf 8707800048277673082928))))) (node (node (node (node (node (lf 286725) (lf 8117450201319434911804) (lf 286725) (lf 286725)) (lf 1515577) (lf 16443547861) (lf 1135030259721961544)) (node (lf 10805715085) (lf 811075) (lf 3309885) (lf 8117306057544056471560)) (node (lf 990879889489084556) (lf 1531287650685304900) (lf 3383707) (lf 936825694615896076)) (node (lf 1417261) (lf 123709890896033) (lf 107215269593152) (lf 936833390257684506))) (node (node (node (lf 872488965) (lf 120952588042310) (lf 872488965) (lf 872488965)) (lf 11585104751533025091634) (lf 14020088513050138345532) (lf 84667093377050)) (node (lf 5838659603) (lf 12027664488512300269574) (lf 3162443) (lf 74773099495432)) (node (lf 10625756967207516209176) (lf 123159665344664) (lf 107212853280796) (lf 10737991712)) (node (lf 15906218149) (lf 15369543845) (lf 125357412712548) (lf 846764695573987360))) (node (node (lf 1237127) (lf 68723570810909) (lf 3162371) (lf 6493884492663606050824)) (node (lf 101715631349897) (lf 14631403714) (lf 3342685) (lf 129751768203276)) (node (lf 55528357437477) (lf 68725987057693) (lf 878300894926897196) (lf 120958090969136)) (node (lf 35737416622121) (lf 13429788193594314408036) (lf 774704905331245084) (lf 792723700679311396))) (node (node (lf 1155085) (lf 1581121) (lf 3162395) (lf 9127575560)) (node (lf 33537319477275) (lf 62128917192777) (lf 3457393) (lf 7231916387398939181068)) (node (lf 3154452519) (lf 52232909938719) (lf 954870335466537012) (lf 770118)) (node (lf 483379) (lf 2007219) (lf 864785691287486508) (lf 1062939679261442084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 103360401817660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362543145) (lf 974935) (lf 882803942382665736)) (node (lf 11879456905) (lf 55531042054213) (lf 3522881) (lf 792708305905909768)) (node (lf 52229017165851) (lf 14832804037) (lf 125353990062147) (lf 1062926485121908748)) (node (lf 33538393350157) (lf 15101206689) (lf 123158389325896) (lf 8707800036183045177370))) (node (node (node (lf 4630618117) (lf 8707854109065387671632) (lf 4630618117) (lf 4630618117)) (lf 1548349) (lf 16980549821) (lf 936847139790258212)) (node (lf 10671546515) (lf 44535120437257) (lf 3211601) (lf 8707854069482969071624)) (node (lf 106113677910161) (lf 15034122392) (lf 107212853608476) (lf 129753110380576)) (node (lf 97318390243469) (lf 1867944) (lf 138551552344176) (lf 936836688792567840))) (node (node (lf 9740205143286557491204) (lf 106115557187741) (lf 3178761) (lf 8117197971152999383048)) (node (lf 828750302635278472) (lf 14027432077) (lf 3318163) (lf 6936696424625011425292)) (node (lf 88255274414894044026257412) (lf 12839492374438441861148) (lf 107213927350316) (lf 12617039932)) (node (lf 62126769446957) (lf 13429788193594314358828) (lf 85769423536156) (lf 8707709969688055742500))) (node (node (lf 9887652997285959254020) (lf 11806208975238511067168) (lf 3326241) (lf 693629115714191368)) (node (lf 51131384569883) (lf 1513271053890756680) (lf 3252619) (lf 7231970430594467725324)) (node (lf 10920724719606218145800) (lf 12913153249393488019486) (lf 107214464286772) (lf 129756331606096)) (node (lf 1466515) (lf 8389599349) (lf 7516782638) (lf 8117450194722365145136)))) (node (node (node (node (lf 1204359) (lf 1062957271447289924) (lf 1204359) (lf 1204359)) (lf 8120639513) (lf 8389615723) (lf 12013633548)) (node (lf 14027202705) (lf 1026937276964839618) (lf 3293509) (lf 846751501434454024)) (node (lf 87971601793174) (lf 1761367) (lf 1026927927625547800) (lf 10335338522)) (node (lf 59926403915789) (lf 64328208785445) (lf 138551552344136) (lf 738678304516898848))) (node (node (lf 13221568645) (lf 68723570860085) (lf 139104664527069) (lf 990899682174271556)) (node (lf 1253401) (lf 745551) (lf 3342673) (lf 90169349013516)) (node (lf 106113677861009) (lf 6376087579) (lf 954870333990141982) (lf 11006427172)) (node (lf 130304812884133) (lf 68727060930667) (lf 123154966904928) (lf 8117504229121800667168))) (node (node (lf 6198790635083801870468) (lf 106115557073053) (lf 3178765) (lf 87970057289736)) (node (lf 85232590957989897477251082) (lf 15906611405) (lf 3457381) (lf 8117288045344570212364)) (node (lf 95119098552453) (lf 139103053717661) (lf 13086818350) (lf 129754989428796)) (node (lf 97318390276241) (lf 138554371571884) (lf 85769423749148) (lf 936838887815823396))) (node (node (lf 918828891648401540) (lf 12953559201) (lf 3457321) (lf 7231844327605877866504)) (node (lf 51131384569869) (lf 123159329734800) (lf 3449251) (lf 8117450174931155845132)) (node (lf 12416589993) (lf 53332689952801) (lf 954870335869190202) (lf 6493992588950267789338)) (node (lf 11363716797751741530148) (lf 8389566565) (lf 1008905280094470196) (lf 96763332050992)))) (node (node (node (node (lf 1597587) (lf 8707854102468317904964) (lf 1597587) (lf 1597587)) (lf 12953526441) (lf 68727329366109) (lf 11811577904)) (node (lf 14161240211) (lf 8412670172895966150788) (lf 3227975) (lf 882780300064096264)) (node (lf 53328528777241) (lf 14430150809) (lf 107212853067804) (lf 90170691190816)) (node (lf 11879686285) (lf 15906676933) (lf 1026943873429831776) (lf 7231916398394055458848))) (node (node (lf 1105927) (lf 68723839311925) (lf 2072801) (lf 76974940848136)) (node (lf 10330428900450345598984) (lf 12175328519692063621130) (lf 3178845) (lf 9395814412)) (node (lf 1351843) (lf 1810525) (lf 107213658587176) (lf 103365904662576)) (node (lf 166030416937007) (lf 68727060930661) (lf 756690502392545308) (lf 1062937480238186528))) (node (node (lf 756688309946753158) (lf 4362592315) (lf 3293453) (lf 107761266884616)) (node (lf 981871590655615122) (lf 6376005711) (lf 3260781) (lf 738667309400621068)) (node (lf 6641602578041397330052) (lf 9298167940976811278492) (lf 138551552344110) (lf 13154107460)) (node (lf 97318323159184) (lf 1657386792527724592) (lf 864783492264230952) (lf 8117504231320823922724))) (node (node (lf 1179782) (lf 869298094524989600) (lf 3375413) (lf 6493992579054663139336)) (node (lf 103914654638221) (lf 8043744303020015894674) (lf 3187075) (lf 990868890010042380)) (node (lf 1409186) (lf 15101305041) (lf 954870336271843392) (lf 8707601877799440515098)) (node (lf 516153) (lf 7852433461) (lf 105561169920064) (lf 990888681353740336))))) (node (node (node (node (node (lf 548869) (lf 8707746011679214305340) (lf 548869) (lf 548869)) (lf 4362543157) (lf 16443547829) (lf 8053981256)) (node (lf 11879456909) (lf 1614019) (lf 3350935) (lf 738665111987978248)) (node (lf 990895282651873420) (lf 1531287651155091524) (lf 107212853870620) (lf 8707800028486463782924)) (node (lf 33538393350181) (lf 15101304993) (lf 1135014321366990912) (lf 1062934181703106586))) (node (node (node (lf 2483101701) (lf 1062970465587003462) (lf 2483101701) (lf 2483101701)) (lf 94905178124558541550665754) (lf 14020088509751603462204) (lf 98417028677664)) (node (lf 5838725143) (lf 44535120453701) (lf 3195211) (lf 1062924286098456584)) (node (lf 88521357631633) (lf 123159665344664) (lf 954870333855924252) (lf 114359947362336)) (node (lf 12684992653) (lf 130307497435301) (lf 125357412778084) (lf 8117450185926272122912))) (node (node (lf 1122313) (lf 95509714830349899919622172) (lf 3252619) (lf 6936606350433440595976)) (node (lf 10805780617) (lf 14027432133) (lf 3162463) (lf 693631313126834188)) (node (lf 55528894308389) (lf 68725718556701) (lf 107213927022636) (lf 11811930160)) (node (lf 62125695688745) (lf 13429734148749317144620) (lf 9297933718055750565916) (lf 8707655926492527198244))) (node (node (lf 1206980094170578948) (lf 35738221944865) (lf 3195163) (lf 129751499767816)) (node (lf 51129505521691) (lf 1513262256791076936) (lf 3482023) (lf 792710504929165324)) (node (lf 1384489) (lf 12913153249393756520526) (lf 1008913530995081268) (lf 15838576710)) (node (lf 1482931) (lf 1728691) (lf 94565516771372) (lf 8707709976285125509168)))) (node (node (node (node (lf 1106053) (lf 1062952873400778812) (lf 1106053) (lf 1106053)) (lf 4362543129) (lf 206716307161204) (lf 98415418064904)) (node (lf 14026940553) (lf 11953868501719538221060) (lf 3178821) (lf 8117360100739585015816)) (node (lf 10805829787) (lf 16443482325) (lf 9664593931) (lf 87971265249306)) (node (lf 59927477755949) (lf 7181475939) (lf 125357412614216) (lf 1062934181703303194))) (node (node (node (lf 4630814725) (lf 1062963868517253200) (lf 4630814725) (lf 4630814725)) (lf 35738222026805) (lf 16980484317) (lf 98418102419504)) (node (lf 14429642899) (lf 1477224663142154308) (lf 3244369) (lf 1062924286098653192)) (node (lf 88521223381137) (lf 1794139) (lf 107212853674012) (lf 96768029491236)) (node (lf 130304007577765) (lf 7315742819) (lf 138551552344184) (lf 990879885126320160))) (node (node (lf 9740205152082650513412) (lf 139100906021037) (lf 3211529) (lf 630578720930889736)) (node (lf 1269787) (lf 14832738501) (lf 3342687) (lf 7231844329804901122060)) (node (lf 88255274414894044227608580) (lf 12839492372788973043740) (lf 107213927415852) (lf 114361826410556)) (node (lf 62126769446953) (lf 138554371768524) (lf 864776897878818844) (lf 8117450188125295378468))) (node (node (lf 95118293082253) (lf 11806208974138999439392) (lf 3195173) (lf 6051252706886319079432)) (node (lf 33537319477261) (lf 123709085556881) (lf 3375481) (lf 846753700457709580)) (node (lf 11879653541) (lf 1843297) (lf 1135014320561684532) (lf 129757136912476)) (node (lf 1482805) (lf 8121131109) (lf 8053653550) (lf 882802290296651824)))) (node (node (node (node (lf 1335431) (lf 8117504248913009967172) (lf 1335431) (lf 1335431)) (lf 12953526453) (lf 8389615675) (lf 882803942651101196)) (node (lf 88520417976457) (lf 954875284410613892) (lf 3342661) (lf 8117414143935113560072)) (node (lf 1318945) (lf 12618104422856248672278) (lf 107212585173016) (lf 114359544709146)) (node (lf 59927477723149) (lf 13134604257418382426148) (lf 1008922877850550356) (lf 8117306070738196004896))) (node (node (lf 11074117765) (lf 68723570860077) (lf 139104664527037) (lf 107764152778820)) (node (lf 18143619768329) (lf 876623) (lf 3391829) (lf 96766418878476)) (node (lf 123708011454609) (lf 14832853203) (lf 1026927928028200990) (lf 114360215797796)) (node (lf 130303739076749) (lf 62129722712109) (lf 125353990160484) (lf 936836689732173856))) (node (node (lf 684626317392527492) (lf 139100905971885) (lf 3195149) (lf 90169080578056)) (node (lf 102815008792731) (lf 14832738445) (lf 3178861) (lf 720652912501719052)) (node (lf 125905692598437) (lf 9298167940976811344076) (lf 116561319460910) (lf 13153910852)) (node (lf 106114751766673) (lf 62129722499121) (lf 1134992876326420508) (lf 990882084149575716))) (node (node (lf 918828892453732493) (lf 106115288670369) (lf 3359023) (lf 8117288043145546956808)) (node (lf 88521223397517) (lf 15034097808) (lf 3473785) (lf 882782499087351820)) (node (lf 11879653513) (lf 53332555735073) (lf 1026927929907249210) (lf 738675005982015514)) (node (lf 9002857885867424759972) (lf 8389566549) (lf 954868679756546112) (lf 1062946276331012144)))) (node (node (node (node (lf 1597603) (lf 1062957271447486532) (lf 1597603) (lf 1597603)) (lf 12953526425) (lf 68726792364093) (lf 12013928496)) (node (lf 1237015) (lf 12027664488512367419458) (lf 3342663) (lf 8707745983091911983112)) (node (lf 10625612834976808796184) (lf 15101255833) (lf 878300893853155356) (lf 96767761055776)) (node (lf 15906250925) (lf 15906676901) (lf 123158389456992) (lf 792721500045443104))) (node (node (lf 4764803079) (lf 68723839311917) (lf 2072769) (lf 5682227753418909384712)) (node (lf 88520954929289) (lf 1679555) (lf 3195229) (lf 114358605185036)) (node (lf 1351717) (lf 53332555817045) (lf 954870334661230632) (lf 107763951239216)) (node (lf 1450033) (lf 62129722662957) (lf 7084306414808068325404) (lf 7231916400593078714404))) (node (node (lf 756688309946753156) (lf 4362592303) (lf 3326221) (lf 9127378952)) (node (lf 981886983818403986) (lf 6375989319) (lf 3309933) (lf 7674584201973245181964)) (node (lf 8412490009117514285188) (lf 9298167940976408625308) (lf 878304193998700596) (lf 129755526299716)) (node (lf 105564995944592) (lf 1007733) (lf 92366493515816) (lf 8707800041680603316260))) (node (node (lf 1294480) (lf 565315) (lf 3391797) (lf 6936714436824497684488)) (node (lf 121506840682637) (lf 1744981) (lf 3219847) (lf 76972122750988)) (node (lf 1523884) (lf 1843421) (lf 1008913531800387648) (lf 792718201510559770)) (node (lf 1515671) (lf 16980549861) (lf 1008922871206674504) (lf 8707854091473201627184))))) (node (node (node (node (node (lf 286727) (lf 936852081955356732) (lf 286727) (lf 286727)) (lf 3825639449) (lf 16443416757) (lf 1026943867859796064)) (node (lf 14026940557) (lf 1728707) (lf 3408193) (lf 8707601867903835865096)) (node (lf 990895282853224588) (lf 14832804051) (lf 123158389719136) (lf 990868890144440332)) (node (lf 26941055082509) (lf 1843409) (lf 116561319460936) (lf 8117504225823265783834))) (node (node (node (lf 4630585349) (lf 129749620604998) (lf 4630585349) (lf 4630585349)) (lf 12685107355) (lf 16980549869) (lf 806241101328810020)) (node (lf 10671562903) (lf 40136939708425) (lf 3260747) (lf 8707800026287440527368)) (node (lf 88521357598865) (lf 14363033752) (lf 1008913529384468508) (lf 120957017227296)) (node (lf 15906349229) (lf 1099008066820014244) (lf 1135032463510175844) (lf 882793494203629600))) (node (node (lf 40134926082057) (lf 95509714830349899516968988) (lf 3514795) (lf 7231754255613330292744)) (node (lf 12416458905) (lf 14832771277) (lf 3211615) (lf 693631314737446924)) (node (lf 88255274414894044227608610) (lf 12839492374438441861204) (lf 1008913530458210348) (lf 129754184122416)) (node (lf 62126769446959) (lf 13429788193594314407980) (lf 864776894657445916) (lf 846766894597242916))) (node (node (lf 1206988890263601156) (lf 11806208975238779568176) (lf 3211553) (lf 6051225685288554807304)) (node (lf 33537051025421) (lf 1513271052884099144) (lf 3391859) (lf 8117360102938608271372)) (node (lf 26940786647049) (lf 105784551419033653416149022) (lf 1026927929504596020) (lf 120960238452816)) (node (lf 1532083) (lf 16376283314) (lf 98960878764078) (lf 882802288686039088)))) (node (node (node (node (lf 1335429) (lf 990899676335620164) (lf 1335429) (lf 1335429)) (lf 8120705081) (lf 1693419988264583224) (lf 936847137911209992)) (node (lf 11879587985) (lf 11953940559313576148996) (lf 3195205) (lf 792708307516522504)) (node (lf 10805829783) (lf 16443416773) (lf 878300893584719896) (lf 90170288537626)) (node (lf 59926672416781) (lf 1876069) (lf 13087146056) (lf 6493992592248802672672))) (node (node (node (lf 9463472261) (lf 1062970465587019868) (lf 9463472261) (lf 9463472261)) (lf 68723839311931) (lf 16980484285) (lf 107764152582212)) (node (lf 14429708439) (lf 1477220814650114056) (lf 3260753) (lf 84671790792716)) (node (lf 106113677893777) (lf 6376104027) (lf 1135014318951071772) (lf 103365099356196)) (node (lf 130304812916909) (lf 1941613) (lf 94567664582700) (lf 87967239028768))) (node (node (lf 84122371432583) (lf 139100906021021) (lf 3227913) (lf 8707493781512778776584)) (node (lf 32437673631771) (lf 15906480325) (lf 3490145) (lf 720652910891106316)) (node (lf 95119098552483) (lf 12839492374438441811996) (lf 1135014320024813612) (lf 120958896275516)) (node (lf 11216124835161333661736) (lf 138554371768492) (lf 954848888547246108) (lf 882795693226885156))) (node (node (lf 774704907479523460) (lf 106115557105825) (lf 3227941) (lf 6493974564656153624584)) (node (lf 51129505521677) (lf 15034097868) (lf 3408249) (lf 8117414146134136815628)) (node (lf 12416524453) (lf 53332690051153) (lf 878307492936286266) (lf 15838576734)) (node (lf 93091568025198314593337380) (lf 8121131093) (lf 864790089333997620) (lf 8707746005082144538672)))) (node (node (node (node (lf 1597575) (lf 8707800059272789360708) (lf 1597575) (lf 1597575)) (lf 12416622761) (lf 2072701) (lf 98415686500364)) (node (lf 97317584773261) (lf 1026932878448541828) (lf 3162439) (lf 846751503045066760)) (node (lf 53328528793625) (lf 12618104419007622332438) (lf 1135014318682636312) (lf 120956614574106)) (node (lf 11879686309) (lf 13134604253569890156580) (lf 116561319690324) (lf 738678306127511584))) (node (node (lf 13221601413) (lf 68723570860061) (lf 139104127525053) (lf 120958292295750)) (node (lf 1261038684137005078) (lf 647179) (lf 3408215) (lf 103363488743436)) (node (lf 8265006124671624741008) (lf 14832853147) (lf 107212987826206) (lf 120957285662756)) (node (lf 130304812884109) (lf 68726792478821) (lf 9664659568) (lf 8707800039481580060704))) (node (node (lf 756683911430455428) (lf 139100905906333) (lf 3244301) (lf 96766150443016)) (node (lf 102815008776339) (lf 15906480269) (lf 3195245) (lf 6936714439023520940044)) (node (lf 125906229469349) (lf 8265136760400524181660) (lf 117660831105070) (lf 114362363281476)) (node (lf 106114751733905) (lf 202317723697200) (lf 774711497971826728) (lf 90166262284324))) (node (node (lf 918828892453707908) (lf 12953526449) (lf 3211569) (lf 720650713478463496)) (node (lf 121506840682651) (lf 5839167571) (lf 3506553) (lf 8707745985290935238668)) (node (lf 12416524425) (lf 1585320401457250336) (lf 107214866939962) (lf 7674584209669826576410)) (node (lf 1098981675520925874) (lf 8389566517) (lf 1026926274868215872) (lf 8117504237917893689392)))) (node (node (node (node (lf 873787397950718084) (lf 990906273405468742) (lf 873787397950718084) (lf 873787397950718084)) (lf 12416524441) (lf 14020088513050675347516) (lf 11812134960)) (node (lf 2080579607) (lf 98530627489893313900199942) (lf 3457353) (lf 936823494653034504)) (node (lf 10625756950164884652056) (lf 15101239449) (lf 878304192388087836) (lf 103364830920736)) (node (lf 12684992677) (lf 16443547845) (lf 123158389522528) (lf 8117360113933724549152))) (node (node (lf 1122439) (lf 68723839311901) (lf 1843393) (lf 5903588682303826657288)) (node (lf 10805780631) (lf 1794253) (lf 3244381) (lf 120955675049996)) (node (lf 55528357404707) (lf 68725987057749) (lf 107213658914856) (lf 11811733552)) (node (lf 35737416622125) (lf 68727060930605) (lf 756690506821730332) (lf 792723699068698660))) (node (node (lf 106507) (lf 4362592287) (lf 3408153) (lf 114358336749576)) (node (lf 1286173) (lf 1712209) (lf 3285391) (lf 8117306059743079727116)) (node (lf 8412526037914533249156) (lf 53332690034775) (lf 878307492533633076) (lf 13959299142)) (node (lf 105564995911824) (lf 111830139851395718072385586) (lf 1008898683024703528) (lf 990882084283973668))) (node (node (lf 1294470) (lf 581699) (lf 3359035) (lf 7231862342004387381256)) (node (lf 121508719763613) (lf 51132995625029) (lf 3391869) (lf 1062926485121712140)) (node (lf 12483657890) (lf 15101304993) (lf 1026927930309902400) (lf 882790194058133530)) (node (lf 1466519) (lf 16980549845) (lf 1135023662652096584) (lf 1062946276331208752))))))
set_option maxRecDepth 524288 in
private def p15693 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xade14282cd006621b2073c2b701ce0b743a844dd889a115627e845489af0a1c16144cb850a00e414b4481802601e215bc4cb05e60ada1bdc41d078d0bce0488246856f0dec26580e705ba0adc06f82f301da03c426b870685e7037c3dc80f309ae1b5215bc4cb0982132c1c380e705ba0dec26582b704ca06f4179827b03fa087419484f306550bce08385cc856f1ee43dd818d09ba0db417982b5056e221c36a437b89960dec24084ca89bb0ad4159841d09b908a60f3822889cf0b743b444dd914a0f1a26dc4e707bd132e07382dd05b21da2260c38705e5039e073874a89070d24233c4bd0955117614282cd0585039e26583870996039c179c2cb05e5039e07384db0996120c26e869f1026130422e87b101220bd222ec82501e620e415b802b00d6115427e846708ba121426182b304ca0dc4091834901660bf4195469f858a0bba26ec0e709b610743b044db89960dec24084ca89ab1164234812285e7021c179415f8276057a265c8ad0ebd1306411841d104d015e01f802f0102015a25ac4b308d7121423544838dfe107437d446384ca048222fc1810717005403f4383850a00cc14b438188be12d2123c38b05e9091601a88aa81eb068442b40eb81ea03ac038415b843a09ea075c2bf01b5039e45680e702b6020c3af82cb07160bca073c74b02b622b441c8247070209140868713012203ac07386fb058e0e0c179424582b622b441c8247048a0e0637c838101ce226c08687828703208437c88990d3d091e41c815b115a06f415b82b50566091c04883810212043424183c70dfe1e14034845309f6118c069807b044200540c04483856e137426a84cb0d8a116c034438182b622b441c8247048b024403e415b915a0ad4122815b101a201c04382cb11420f1c26d84df09820e0406f848287030acc179836d07020d2c404415b848a22b40ad80df0ebe135e04382cb090701c423bc00d00f5056e12288ad08ee213415a815b114d11de45682450f561e8c04382cb09b6137c26082b305e60db41c0834b0f5909164568245101a1bb4403818f11321a4c01f808d00f509164598839115a0adc15a86cf04ca09140848247090611dc40583c70dfe01a422a84fd08ce04841b68371104a0b1c1794483915a20e412386cf04ca091408482b5011a225c27e846702420db423b880b078e0dc44128481858e0bba23bc2b709ba132c22d80690d75091e15b82b51042221437c424590720ad403f8015048e20e426d84df09020912123c3c70905056e13284d709b613f426f84770902073c123816503da056c0b387d300f600fc32e47d38102021c34f415b82b6021c03d800d106e0684399415b8fa600d409d815a909b060c0c2818d0fb22084043884c91671aec0768722907306340c586fe8d9f0adc3d188390d9d22c6242845c915f0c2c1ab48ad85b61d8a455c1a100ed11a626f8468915300fc040807a89ab0adc15984d509f6118c0698221111f0604447817c897b13f425e48a7878e1d92452c4db108a0d2a0adc1a102b5228e03e807f007e0262450c183114220340c488570f8d22860c18185031a215c3ec489f81e20d2a44ec28505a200dc1d18296913700fc04480789133008c4404483901a1bfc03f8013002a00fc352802300ce116c2658483048a037c07980e7104a21543c24245848a08840c0480b856a209c44c880a8f470ad43d887a3113306341e3489788aa135c15a83c70d4a1bfc44ac02300cd220615a88809127023c03d489180460132447c13b037122360198058885710ac1f3488b833e222609d815c910322040334887883a06540798885878e20e641c8068910709e410041eb83d607a400f488190720f1a23cc4cb08f121a6015886890ff0b4c161487d821e080243dc4cb09b921e6168807690ef00e414c421980660a620fbc1e5043207da43ac48f095521ce015887180ce0b94243c45d090a12ca227c4eb089d089627e84d683c7121c0f840cf83c6033c112486f90ce019a247c4fd091d21b6185829490d720ec229486980ca0a34433c45d090a125223fc50308fd21960748710862f1c8435c80e10e21029605282f7062d217e42f81f090c7031402a4307860e0f9a0f7c409041207ba279c2f9063107c60f081f088e7140425a40b990c202e20b5c47302d5122624484f189e613c2430c44709ed11ce23984e509e90506108840903c20fc40a081ef881e07bc42fc47d09dd122e08f845509fa119a224c4490915117e280845e890f121c23ec50108f9138e27284e290bb03bc386485b880a07e2306c2a50c19118607480e10e4d111e223846090b3079c1f341f583ca07d20fcc1e503f1088e20a81e30445215e09d817a90ab0cdc06d485387fe10e2428c0fd109f00dc038484d806a20da425c2770401136626c849189d61242135c03704d506ae0d58072815707ac05582009093087c100444580ce115c2228491051d211e22c884589be1302421c27d072200b4147484183520f42249c49308e3132c238446f805211bc033c05f00cd20fe0168167054e20f601e804c892f13ec24b40bd817a080241dc4fb08c520e626e84cb08b520de165807288df052422b84eb08dd133e26884ce84d70b4414b425f84be04641354835863202a4195483383a601b40dc483182e608020a9c205045a099a0a7c14f02a6007a206c4090819) (q (ReplayFast.packedGroup 6 0x88a4b1c4e307ad23be1f888ee91eb0fac151486787ee07c20fac40103e907e601588f510ce23520abc217080a055c0fc4961871e1f2a4afc42f07a5257622780488a0f10dc1e944818a0e007a075c10d090203aa4adc0ef00d12016402818b0ded22f601488bc92b3060c42b495782ce061c0e7495586ea0ba24a9c03d0552254c02e446788ce0d2a4a9c8e300992546154805d11c61e8a037c1a501f601ba4a7c0f108c525360cf8856929706cc0bf494986de251e16d82e8816b0b6405a4945844e05f20dac39d05ae06d41e8407585ae06dc03a47ad81e20dc419787ac928700ac1464929861624a20bfc13b044e05fa4a0c03d054124fe0c780669103063c4404883858e103a09bc079026e010c44142f5870e0bd249ec39d079d24ee1c3832a90a30d2c42884c29273026c17d486b90d6019248ac42f079d0fd648a8068860b0cfc1fa8304926f0b4414a493580a2087c065493386560c84054869e853700dc14d4931906a0c8247fc15f037107ce0f9847d11fd0c0617b830091ff13bc47f492f81c2241a496c1d7075524ae15582e492530b34149492785aa03f403a43ef87de0a8a41cc0271072248a492c87505c9248e155802700952486015806691fb03fc461c43106b11f9622a84ab05cd02ee47e80ba8f9700ac46140ad815a007a3e2c7cb0fca06443e247cb8316061c3e545c5886211022e1c33508520c341ac45c18b8617041dd85c4923f063c0c4818d0dad234e1f888d2923b13c4270491b805621bc146491985b20b9a222c27d0889245e1ea82e8922b211c1a444a3865e0b6c251435d88ae115424884ab051a0b9417e836d06b30d6415f835c84df00ac47441dd84de0772489c48705d1244615288e4921f089c06e801902fd243601e829e921721d4146490981d2241e0158064920b0fb4206409f813e045c05d4903854a0b92480c27d0556111247fc3f1054508361fa820d047607c247ec861054523ee06a8228864b0e2419242b5856a12b417348f987aa017204bc09700e9113622a844c906f00e409d83a3106d23de01488f58326019a479c8e100b906ae01a81aa889b00f424c82a0816b00f4013827d089a1264255804b053e0b9405a8373023601942688457062a12441fc828e91e3010c42548ef8546122413348ed91d6121c47248eb804623a6077806491cf031c05f820085770aec422834691cb0dd417248e388a212ca470c49b0959237e243806691bb001c02641a385ae068a249c4930291236e042819b11ad2366228804c91af01ec00a817a91ab00b41c8829091a7082415148d1806e0b441858294811700fc04548cf81920304100457f851615fa466c0d50301232e189829c81870dc4061408b811601ea464c8b100cd231e0b283aa918b042c068c33301a106b616781ac862b0bdc18a830108e612da1d2c39b052506b61d281ac918722d403248bf85ae22fa460c39b04d522fe0d48076917b061c03348bb86260bf419340538062014a45cc87d113522de044803f00f522d6433828e916710b41e948af882e0d1a456c335058522ae14282cf0585132e16783a50995225e0c38167112e1e8a0b6c16d0755229e44a84dd112122960ce817a8273031c09c4275821a01fa087c08f09ca043c43e883104ea077a219c2d3079a10cc26bc33509ae0f9a450c319064906b60d683d09133061c41f889789ba22520a1c1431129068e0d4807282bb068c09d817102b90e0e167839b070522160ce884e90ef0b4c21683cc90db0e24220412580f6049403f43df87320f9a1cac39509a60f7a082c10d020921a603c885580860802187c309061e0f9a061c32f069102f606180bc90a322c4032414380560a9c3d18143051d0576018839d02b9213e167839b07a1014e0b88052909b0e241954297852e0a54184840307cd20e641c828e8f770b44427450387120ca2280c31301a513fe1988060878f0f1c27ec2b9069513ee007817a89d7008c03244e9831e2252272c08f00f9136e0b8805889a3017c43444458056111202ec2d900b907be1f881ee882309f43dd440f870e0bba052c40b01490a3613e828c852309f4148428f84fa0a3a18ac40b0629102620484108547102420740d384fe0a8a030c06101a50a7613f829c854309fc15040d180c203420f9c1e103e50a7e13f829e82a7096c0a9406580be0192034c05f00d101ae02f806a894713f4251446d89fa11b2250c4d10941134e27284d2893f139424f44c58a02136a253c50109fd11d62818474893713ac24d444389f6110a005c4fb0015129627d84c487bf13a41ef42bb894e0aea251c4a50575110e25182ba8017110c0054219850a0862424c28510ed0bee14382fa852b0a1414a4293850a0a4a14dc28505350a661428298852f0a1414b44df8346215a135c28504d5132626f84c89073123c226483782da0572409c2cd115d20361cf83e69017065c42b47bb8056064c1c8844486470c2c19144d9812a1eea1e2c4d907891eee16a80fd00e300bc0384485854a00ac3dd82e688a312142284807859a21423e9c0f710a91eee255845500c9017615482e680b7016c006805c8f730a14166830b00720a523d6c41d06951e8e01e88908e2705bc10046cf8222080219ac33507cd039e07386cf09ce1d7c367c2d905b60f5441346c582ee0802232c4fd08c91a7e19588490755) (ReplayFast.packedGroup 6 0x1e3c3df8887016903ae01580eb00cd03fe16c844c81d7115425589af01fe1134075879c81ff19bc4b3868e80bb03fc20883010cf61efc02e82d913990c064ac82eb8056019c22a84ab135e0b9a07fc691136a1fd2073c06f06020f54015893f08aa12ac175818f12360b9c440833f12320bf41c082db082e0db4073882301fe0d621c0c06f060201e4031809907aa00ac49f845509560bac0c7891b05ce220419f891905fa0b6c20b836d01ce208c1ac844104a616ba180c06f00f211dc308802b06020e043b980670382072c3e282730bd10e0603186a50d0e0b640c3891b10e61ab417e836f0d560e140dc888f02f608a400c899e86030c044da87d9030e0f12180c6a50d0e246424388bc8143028405b83810601184623b806f00f218444ac802b00ce114c22a8497095626f44138975104a04ec4e9810d04ea004c3e946118c221a944ac82d90056019c48d845305fa1dc624b8325853a0c4c473832488ef01bc03c8063013211dc3b8877b0306235a3bdc02b00ce1dce4df84568ee31a9433c868705b2061c43983730d59189e10a820088ef01e403789590056019c2298455092e12ac31389bd08ee1ec2313c9b90cf10f164cb82db104d01e645b8078819b0e3c1d5407980de01e43a3802b082203343df879d12b2019c22a84ab01d7259c3f940cd85b2104406680eb08221114439838f03d21e3c1b987c281d7060c42b8627134e1dca066c411019a0f1407584110056017c13e80e100ca1f2c229838f076226440f487c2878b033420882d900be121407080eb81d61e3a03cc06f005601e420883d5031e24fc2228455071e12ac48c82e705b61f5c0f4c171075501e6037802b00f21ec423b84ab08aa035e45e806712b21f6203cc3c500de018c16c80d700f226b40cfc1e703d2060203cc7710ef61e340c3807881af01bc03188a3007e01ec018813b10ae03ac450819f0222032449a80d704f6154c29d81c30af12286037806311460b6409d885701d6060c088891b10e6035c17e836d050e22821e2c06f0056018c45183c50f6203840328455095611de4b38826878b033416c8113018202bc193832905fa0db4492894281d704ec4e9407986e621ca037c3c5136e020c23b83c5136e020c03c807b00de00544e7407980f203aa4e9c18102f6067c11449b7936e1af203cc00d0106043403c49d18952125c15049b7878a26dc041807b00fa003400a810d00de273e11481809397063420e83ca80b71b1405e805a93930434113845e937708a4447499f821a1f4a45cc0c50112016c0bb88b880a702f402948dd811200fc0628052878b267c1e289bb13921d0432f876b092603d439a4493804e210c1c8818902ce1254249845111b9272635e89bb878a267c4db89bb1392272c4d789cf0f3a03d43c78843136212324e7c9af01ea27344b38744939b12ac247884313661efa4e5c9bb0cde272407a867b005a0e444c9868e939326ec3a349c782160ccc1b449bb9376271c15a80f50e35271e4dd872a938b12a44e1c497137927064c5807e937726ec4e082b501ea1ccc1ea89b4938303d44dd89c112ce1dba4e0c4ad137f113c39c883f0ec926d616c89b4937b0b644a049bb81ea199415a865483430dcc1b44035806a068444443c7831a107407883c69373259c35649b78d6a26dc4cf86c30d660ad61ea82b4936f0f1436183d5133e215c0cf80e70c761aec4dac05d136712a44d8c49712810f1645483c50d79136e01884da80af05c402b49af85b20b6c3f943c591520f124c6c03f00fd232e18983268c27232c19343c58d861ad44cf86bb05b20f544c684ab091e210c3598171006200fc02c8613119d038e08580e2856b210c01683910312124415a83c481c7038c231499f935e267c4d5437b831a0dea4d7c8a9133e1af24d6c8a3007e269c08881b90d8a089c0c0800f12f9267e4cf89a286930cc41a4414988e2113c0a449ab8ebe0a9c32f434981ca0d224d4c8cf0655269e01f807f02f6044400789a58d8a25f2461c0f906fa230a4d1c2a513430aac32e499f91520a9435d442988520f9a42ec2270225035e00f81811146035c089471781da0482230c46110ba1c5a3d9c0ed01e61eca4cec2bf07a5266e39380f30e3d19ae198832f0cd5266621b83ce932f00ac4cac8df05cd141e0d78506915b0b4c45640c381de030a4c9c98312cd264616d83330885263e199810b00c10d2e1a5834f05660a2c172498d854a0b9a44dc10d1135262e0848368928f0dcc4a349898956252243ec91300c921a643e8868930f02bc1004911885e09c41e783a903b121d6147887512e923f620b83ce892700b4249488785b2244241cc2ab107120de02f888683df0fb415141e183c207ba075c08301d505fe0cf817e870b0e1447e4197832e20da1e2c3c5051d24de01b893685370b4414d498585ce260e43a828e8a0f0b4c2834367865e0d9a268c27d09a121e601b887893030b644bfc2a9128125f6467805892f72554243895a90c700fc044886292f300740bd4977854a210a493c0830352249a4bac2db06de0b924b3c2db12cd25ce197834a92e30a1c1f3496f804a059c4a941498092001c0a4496d84fe0cbc16e844292d70e6c4944969865e0d3206cc0d90451124e249828e92cf0dcc17248d991b21252210c415084107de20381f692cb084c1f7422388fe))) (q (ReplayFast.packedGroup 6 0x118623085ff0d7d17f639080e50e2113562fe84d48c071c2437983910dbd17fe35880e50d5d17f62fe83450682180a2fec5ff068617f22eac75901de1c822e8c79d0131148e15380608197011406544e780ba1fba250c8930e12062436f404f809e01fa130c4e70e49033e13080ce884308dc210401f8a46007a157c4a1055d173e16b83cc803300640c044d58b9e175419f85d0831b20140c6818f0dd5108e10f805102f107d643c84c282a3009c45a889480e723ac07784d4805f00bc0408072829b05440fa41478722108a001c14d0006051a245c0a7022509b613682a2884b042c070848b125d108e0c9861087bb08ec47743d986722032136c91d07b107d610b81f484d3108c1ee842483f709b40fd826891870fc442fc85f11a501c60408070907b00940b3883c82730e2409c48b1810e22c21cac2d70729189601586249177084447a40b5871602d2003c167004622f42378457000e257213cc90d0f1e012a09cc279027122ce14282c505851a063ec86809163021402e41db80f6010c0ed48af91e201ea317c1670c5d22b603d8015002e0b0c03e80d9030122860cc89449127061c0c787e08943128427b46118056184403548818326063c3de4879916223a2435c1a510f1201e041880685370e3c14d441391b601721e3c2fd115d0ede1ba83d512aa12ac25e8225078d0e560db895e871b0e341db8413072913f6034845b08b221ec42284fd07911f6615482d911d9025e0cd80968fa723cc4c047c581d6112a03ac0fb00e91e8e062884c8f3b022c02e478f862602cc281435d80561f2c03380df06b91e36167839b07991dee15282b48c5f0f544a9434d85720d32306c455091e11440a1460b8c1a182c154862e8c1b0aac30647758666042c1b982db01c213ac22984a506d107ae01f81ea8ee7081411681e302a51a56036810687330e64456427d84fa1a523a7c2ab00c10d3e078834e8e2b10141f340f9833203e236ac38f118d1a5e15280608d170c4c17d4681804e0a9c03384550169184630884568cfb10b449e466787460eaa18ac38f10ed028e05183148c7313ec14c44f189e224121d2c2cf07490b4e169819d11650d3e20e834e81f30cdc07c890e8c5b00cc43141eb850a00cc0f54627833a05f2312c0290e61184624882908b8b0dd41b786d489b700ac24784da87170e2c44344e781de1d9a1c2c3850ca5136e147838f079d123616c8902890b03bc3a743c585a60f3c4ce83c506b510a616c89c512550f1606f8960869723f41a5427784ee0762030c08b00c10e2e243826e870b03b432c436781da03bc34a435f8ca603bc330406180c20d6604982f483b720c40ed434790620eaa183c0ef0e6d0ace0f2862680f30e2c0bd40619016018403c40ff892e114a030c0610566104407f802b00ce1154255896710161a1207fc18301fe215c0ca81930306017c33e868105b2251433380e10f960ef424242b380c203fe174865280c30184208802b00ce03fc15984550956259c40587d6856700ac030806701fe1044174880b0f2501864ac819508220c1c15980610f8d0ace16c803d136603fc4da892b09d60ef408d883880c3060c208817b128a05f400a8775044201fc07081090f9613ac1de845308aa20ec255806105660b9a19ec27103b10c1e20882e90e350bae05380ca85d3224c00a810f03ce0602170c19902f50a7615c834684fb0cbc34b41e98326195207bc90b05cd039e07383fd0755039e1d383aa81af0c341834089882e0cfc2208263024501be1b8897280a700fc044805280bb0174037874081370a9c3d1407988221cd2037c06f00ba026c4d5406f80de01e402e809b005624fc22984970cbe1d7c2738940813722dc04d40c981c221ac064409b81360174392409b931a035c037807900ba026c015893f08b211a422b849101ce0a4417e80f701da0384077874d0ece230c38a40f7821202cc08f811d06da0dc413182650e9a17143b340e7871e07a4073409b81ae01bc015807900ba018c04d803f09b618844d6409b927e114c25281090ebe1c5404d82dd06660dc41b4409b81361d9a073c3910e69035e02e876881370df404d40c981c2231203cc76b00bb0174152873f00ba0a94155807907aa1a9445b806f00560174152807907aa035c22c884508a6129417082e300c6209c45187b10212032404d837d104a030c45d8366819318e4467409b86520cac05784f280f3017403c82a5116e268203cc0791346017203cc03f00de00ac03c893f08aa12ac22b849100ba0a94073809b0c4a1e4c3d788d505b60bf4174836d00fe0cac19080c9130d026e037802b00f224fc22a84ab01360172073c06f00f2017415280e70c4a00fc46784da81cf00ac49f84550956026e15289470ec501e602e82a50ec90176037807901ce01743a382eb053a104401589af01360ef4147848d01d60f1204dc91b0056019c22989010762017c13e844d10e6110c19e805f04fa114c015862d0fe21fcc4c8877d01ee267c1ae809b08510a761ac868f135e1a2c015805f04fa111403388730762114c221849706be0a72175c06f01ce1d1c1c2841105d626d41e2447781d612a21e2c9590f7d0e1603c80e70cad0e0646f891886b3060c180c19310ae19ea075c49713010176073807900de01743a38411005603ac1de828f0922123c25689590cf6) (q (ReplayFast.packedGroup 6 0x8d41ed855d030a21641d087dc82b31414008801703aa0fbc28781590a3a058e097815b80da074402c809882b30d0c08d837880ef01dc12982490a3a15741a1842080ef09cc138822b0ad2141415e801107a6150c2e883bf00ee107c12584150ab9054e0a985a30abd054e2d1856b0b46051410783eb02b6007c28282870ad205ac0a9823f0afe14740f3885907be0e842a88833038e14e40b1815882a715a4282815303a61cec0e3855082d715a415e83d30a860efc11e875282b705142d1855f04560ea40a9c56b0ad214e40e681530aa105660b582ab04d9054e1f5820f09120a8a0a2c5a30ad9036e201861081ab15cc1458574819f14941458528817b0ff44b8401f803e033c06a8440803f067c067857901aa162c2c78591041e0af4177801d00220a1c00b801b12e2109c21583fd080216342b088d309f2112406d85710aa6071c365825f047214c405e801e81b7234c27c8449045a054c3a9874d056a0782067c43d02b2154c0ad85930b220fac282814507de14442a784ed08fe033c0ab827a819f1414160801d0022005c00d812b025e14c400f80db019e08a42b84157850e05560fe8318828b164c2c883eb0b1e035415e82ef0b1608ac13981450a22153c0ab84ef07a6151425383bf0e5607043fc837504d105160ad85930b22163c06a82bd05de162c16080b3063602a40aa858706aa0acc29d833f0ac207140b187f10fee1f940a2816b007a20e20adc5930b22163c06a82bd05de14142a983290266055429d81c502c6067c0b5804502b202640ad83c300b90566240850482af08ac10a84850ac1055628281d7057a0144099815b013201740db83d281ab03542c8843b087e164c2bc83eb041e0a8c27784f908fa11240ab8155042e087c2b085110476081a0abc505037a074c2a28553047a09420aac0d50a0a055c028843f0af210ec2c9815902aa0e740bc41558b1e03542c8843b0b2610fc2bc83eb041e0a8c2778159041a13e422484a709ea138c282805102aa151411e81cb03f609a43fa83db0d22084623b888682ab0554282420d8a0a0efc2a2815582aa108a0acc59107d6083c15184f509c608442c741578b22163c06a843f0af2083c21d859307d6055c2c382a309ea138c10885910876164c1f5843f0af2083c15184f9089213bc2538287080621642b88415045e099c20f86ef075e15140ac88e482af14442bc85930b22163c4b284f509de138c23e820d0ac2055c108c58d0776163c2a981c707ad03562c883ab01aa10fc2bc40d58a76035421d859281ab08442c78287117613bc27c847d089203542b888590b46100c2b08587047614ca487c5990b220a2c2d241e583ca10044b8490b87fe0f9a38ac3ff12e10d4e1ff8285050e0d4c188415982b21c520f9c3f103e5240e48183bb0b4a07842b349038ad207842d448e18a9609042b44715850a23822d1c28703ca1c522bfc5a30afd24062ca832883e708240f945a7850e02bc18c454f84260a8a2a4c3f707d615aa1e0c3c10a9e15242a543c187820efc1de85a687bb097410783dc91cb16442b8856104661aba2d1c23b045e1572105c6af0ad10356105825b045e0352133c25b045e099a05ac2a70169165610f88e48a670fec0f8423780560a3a067c237019d068e00781a288530a942144481803a1202282c01700f512060ea817a826b168c2ca4131890204c409a85048903007400880170036149c0978480891714d41458532825304a424545a38516166a2cbc5a30516165a47ec285050e101c18848e1880a0e9a2a4c3bb0a910f062d183c10b55230e10d86b891630ffc1884865855221c240ac2850d320a1440a82a9101d21561d9896c8ddf072c2c7457f8abe08cc2b742558afe15ea10dc8650eb103c612a821b01da03c435f401980320372365c20f03de12262448250890b084c46143ef8266056a12ac99b0d61086e10d848511c21bba10dc99b0d9502e610980b907dd03560e68266817b035405e414d84aa05320e8c21b03a209ea128c25d04cd085610a825104f51f960ad822b03c117f63f280688447088c103447b90aa01fa103c20710cd118623081b7116217f43ac4223844611ea470c0f10d6d1326014819100cd12be08488a285430dbc19782db095e0da4084807f00760a844708974895f132425748f584e621b2479c9131179121e49f8487122d23c6139842f10d9001e0c3800691df0cd422e48e5814e080221ac21f06510f0e15e81b707860f4a213c42712e10f0e21a897085730ae41e148c7835205ec0be8015003a01fc06c88c680eb020c03a48df85b20aa447248d7908a12be257897491130e044a8818302ca222244bc2a9112d235615589c2918f0b5c16140cf882a033a424c3a310910fce0c7872b030e0fcc1ce871a87e7060c1e7818b085e1c7a1c6c3f3071921be0d4817a85e30b5c0d4802e85970b2c1784861858a103a14dc2c910dd06ae0c082e1045102de20e8850816302dc43088d2809f013c04c40ad816202b205ec24f0451016e04281aa80ab0bf414d404180aa010402d4055817a0152462c41710a122d6153894091270bf410c4879865e0dbc428486f81260bc2402c2c9081d1eee011806709ba026a357c209118507ae3ce81eb0c6103ee07d87ba852300ac43782908c230a1c14282bd06b60c420b5c8bb042205aa2ffc5d50d71) (ReplayFast.packedGroup 6 0x8c07d40db8e4602ec0a088d1006b036c094803481b70aa416f80dd01f601743664035822e0b641548027130a254c1c78165006a036a0a2c39d10ed050605d8135833e02c2097c193003903ae16f805c81771c8c05d80ea8253009416f816712a60f5402e87a881d703ac38e411781ea1e42075c7d307aa1caa06dc2df00ba1e4205dc72301b602ec265871a81b7035438e40bb8e3a1c8c05d80db0e460aa423b89750f4e03ac229811681d703ac391411780a21ac207dc3f30701036e3d286d301b61e7a06ec023004e1b3206dc051019f03ac22940bb91821c8c05d82a9019e036c23b89750f41036e05d80d58f8a007a067c7a50f3e02f63e2883e81770aa40da879502320dbc3cb40b991c625d2058c011073210ca04fc2d1006e0a5a042c08503b50276008887e80ef10b41e2806d83060c541ae405187e62482027c08301f5007e154883c803b260407f8894803704bc06d401781da065403440118022169c05d40118162007c21f843b00220c9c028819f06fa0e2404e801d002e02e440a8979019e0eac027801b00fe2334094401b837a007c21f843b06fa0e241608285050e005c00d819b00fe04a406e8859080a17fc28e852f0a4214b41ee851a809f141404c80bd00da027c027834500ed033e00b859500fd02f600f82850d121fa415487e68177005c03f40b980220c9c0cf88ce816300441438930813b054c2c883e9081a01442c783e3003e1414142809d07fa109c2c6875d0eae0ef41ea83ab0a8a074c39e409d80a213bc239859107d200442c3801f050a0a1c2c987550eae0c0c18282d905ee162c172858909520c7418c84970a22027448680b88023007c15e82850022163c0a983ff0806164c1e6858d07761d72028c2bd081d00460088285003e1d52008c011033e0eac2018970802300442828051003e0a140a282bd00220c7c17781408023007c28282bd050a0074008813505de02ec1948159019e0ffc2018407061a11041e683ab102a055c0eb820102f2027409e8161022e02c434e82a9102d02c606a80bd0b5a16842b680b10a5d033e09a80cf0651056600f82850c1618c205dc135065202ec0674153833e25c2067c287019e25c205dc011002e016409a82bd02a605dc00f8329008a0a141f183e907fe100c20383cd0402261c04e80bb0eba110415e83cd01aa0f0408b815905c60eec2d041598b3a16a42b480b10a55054e14282bd026a0bbc00f8756826b007c142838906fa0e1c0a98757050a007c39082bd050a0a1c18883ff08060f3400f875d05b2004400b8059050a0a1c188840307fe23f400f85050782074c3ac873d07aa0edc09a4153803e0a140a081458552196a0a0c01f050a1d5a09ac20b0b51035606a851682630b644e8848c82330b6423b82e4822f1414097801103aa094c03681d111fd02c6109811b0161036e129869481ab14541dd8512819f07fc18c409f8b5616140e6854080ef146429081cd0a55013e29e857b0386155200fc04f057a01dc1e6801f05de027c02e40bb8b4a144c2cd85350426045c05d409f80ee1104027892d0a09007e04f83870116013c15e8077079a007c28283ab03a60f0406782a7054a1a9a067c6a50556208205ec41d1205027e0278077057a0f341c3805c80ef10ec03b804f003e0af414382ef013e08140cf87150856165c487813511a60b8c27b84f90e9a133c224822d0472035406788fb0916046412f8377038e0d8441a8556813f0794027801f0ace0a2c2b1819f0e2901de0f28077087a157a03bc04f003e01dc38a843d04a901de00f804f057a079c1f1843b087a0bbc2be856f0b0209541718285050e0c441a984310a4208c43a6404f809e067c05e404f850a0a1c03b81ed009e10fc04f80db02621664201885904b20d44188413180ee04ac04f40db813e08ac03b804f087e036c357858281b701dc04f83fb0456081406d885f0b51036e03b809f04561abc10283fb0456078c06d8558825708ac35740db838e094204fc01f00ee013c21f809f0b5616b42c288d309da11d42ad81c704ba06ea04fc43f013e160c11d83870e9a0a943a5409f83da005c357823b048615fc29088fb00fd013e03b82bd05de110402785ad07e2082446984ef08fa054c00e817b0a0a07541f7809f01b60caa04fc50503aa0fbc008801702c5013e22082bd05de01dc2828011002e013c2cf820911a613bc23e809f025607541f788670486149c098815a8257167415e83d30a8e0efc1208752813f234c277847d04120fdc0a9404f80ee0fdc02785a904121024277847d02a6013c2d4801f00ee082420484f7088e11040f682bd028a0a94155809f07a6152c470875302820784349853f031205d439d409f803e0aac28281d507de145404f8537025609ec0ab8328809f110415e82ef00ee007c2828011002e0b8c0ac816b0e9a090c11982410a5a15dc2a6812f00da07540e8809911f6013c02c416b85c6110416082bd02d6094c1ad852d06861d9a0b5c2bd07a615341df876a82b301dc1fb801f11a613bc23e820905c605140a9c22b03e1036e16080da828b110415e82ef00ee141400880170e9a090c119897903aa0fbc0a281630a3d0516143885908060caa03bc01f057a0a1c0a28153087e0bbc2d185690a9215942b582e3081a13d427784f709c6129c26780770e9a05641e98543077e)))) (q (q (ReplayFast.packedGroup 6 0x3940cf86b9020324a41cf88ee81cb039408083730d8104061d7848d0956123c4bb848d0952125c16f879d13021902072c19f01ca0dcc058870a81cb067c16f842901ca02c43ce40e58162193a071c1a7133101c603880a2810b075434e4071806a021408b817505aa0b6446881a3036e038c08080710cb5038e46d80e501c60cdc16a819a81cb22a407240e391a21c440718748836f22a434d41a3804a06da071c373122e12d40714175822e05d20adc08b0ca9045e1d78116810b021409a815a810b067c0d182df010a104a0d1c13501d505d64688730804b0094317415b91a21d72072c8d10d1102ee1c788928147039405180bb02b6022c35a415b81ca00fc0ad8033033e077c01a81e506ea078c16c8917095612f4072803f02b600cc05180bb033e068c1a482fd02ea08620d1c37505b2245c25484a5007e0204363415b814602ec16f80e50f3a1ae2072c03503ca078c05180bb02b6068c01a80e50d6a0dd416c819f03b618f40f38499098e193419789c1061e004c01d8043068e034c1ec868b1019079e25e864d0f5a228432241db806a039435a837505b20cc40f384c703b619320f3c331097a0d240e882fd0c8a066419e8153875218e2072c37505b20b7c0de83b7122e02640a984ab08ca079c03d88a3002a04240c08221044e18f407284fe83cf06f416f809907aa0aa42d8415b834619040ad864683cb028c05d86be83c7028c05d86c283bf01fc08889a482b70e440ad41db82160da20ebc79d0f9d075604587ee83631e743e840bb915200d40d88117034602ec32d41d1883a227a0dbc8db0e7906c639b88db006a198415481b1036e113c25688f912ce1fea0dbc01f0e8506c63fe801f089e12b41548967105d045e46d80ea8147028c04580a3022e236c01a863b034711dc46f415b854a221c0168982822f028c08b86be810b06c404240d5871e03520a9c6450e76054c36b40d585ae2102051c0a302b600d406a819f034e245427d803f02eb0ea44be415b806a035445482d907061bcc37586e306ea00fc37a832f00fe270408484cd02b311ac4a740d5833e056406a86b502b6058e18783a482b7191c0a986d881ab192c36f80d50dcd056646081590e7a230439881530cb5056634c87eb01aa1f320a9c8df11c6007a078c01f0cb5028e01a80a3054a22a4359802d0d7e221c25584a9091e125c14682fd01bb0b640cf80bd919e184a051c03501460a9405e80dd06ea03c408c864281e300b415288870956123c147838f096611ac256844f107e056416f83750c8a12bc4a740dd854a02b422784ad12ce1c1a05ec64104221b7a051c035054a028c05e874306ea046432b40bd805a0b5c15280bd06ea221c25584ad097a123c227828f107e0e3c1e885cf033606dc20b832d113e196205ec2a501ba259c05e86a881bb12b4227883f0cc1028e39b837508521952005c0a3001502b637386df107e192a040c32f138100d63918035101600d406e815302ea00cc0b18081033e0adc0ad80ad034603c40e887268377017c0dd41d18e3e1ca420e8878837721e44b683b31291068e170801512f902b6014871a806b1c7406e80350ca600fc019819f015a05c44be40ad81ba00d40b1815b0ca60b6438d8029090e02b41b78728815b0adc3934011802202b20cdc0110585053e008814e82b7037401a815b0ca50586074870c82b70e0c39540dd81ba058c0ad86970e41056e06e872102af0ebc075412987aa265206ec03505be03740b087a881bb00d406e8673011604a206ec12901ba022c01a82a50a0e19d4150867682531cac0b180dd006a055c094815a830b06cc0b5c39d1229056e0ad84370e4201b616c806d09b612ac246836d0789056e390815b0e3a0b641f98445123621cc1c782fd06da10bc220891504a613520adc2d9033e1e7c1f9891b10e60bf41b689a882af0b64337867307e60a940158871088a0e3c0ad81570ce9058e04086b082b3069c48a40dd82b203720b0c79d0cf1056626f872a81bb1c840ac8081006a1ac40b0871b0116037433c4161806a05820acc72101020b7c35881590f3a04d44cd82a5033e241c3e584d108aa12ac246836d05fa0e3c4994159854a00d404086b10e3619bc3388385030a05643e5838f02b503763388191054a03720b0c16101160a9416c80350ce219d40c8815710e50586045866c81bb0b6406e887282b721dc33c415985b219cc31f8675054a00b4438815786de19da0a9c0350ca505062e180d706ad04c6467832882530a94390408191b60202001c23b0005020604080bb833e027a040c8a9010200d416f867301760172040c03505be0204339805d072a231a06dc07b008620c445781de8177068c4374035806a036c39180bb025e1ac201ac0350e5503ee24c860d093900d609a872b01f600d405d80db0e4604a40c182d90552260424c849b08aa12b444a82e50b8a1b4a094c025007a0aa44c08499093a126c2478451095a01340b281d9087a0f3c1c7828f0f4a25d43d341178362067c04240db81b600d40cb871a81f7221401a40dd86da01da06dc0db01ba1e4206dc0db01bb202c01a40db8176037401a8723007a0aa40cf86c90e9e1e644c08131016212643ca8455091e13ac1a0828c8177236c01ac71d006a0f540a0872a806b1c8c4b7872301f602ec0a0803501b61ee436440fb8552) (q (ReplayFast.packedGroup 6 0x22dc01a838b0f9225143bc80e10f960e3c08bc9150f9102f600e82a5033e246c49082fd08a6125c05e40dd854a061c45e891b05fa114c24b80dc817b0b6405e4077803a0a9403b811700db10b4036411785b20a94015805b05120b7c0d8407785b20074152818710e60db403b80ea818b128c4c4407592d61ce2010c41d069a20da00fc62d0c75007608b801f05b2008403a861d0f7a02c43f788f708a6115425284ab003a00d406286890fda0df430e83730261031615489670fd9007603a861d01621fbc44088b9003a1a2203ac2d9018a00d403a81250eb622f422984a5033e0dcc1be8131807e028c1898130824b067c05882df0fa2075c1b98625090d031645b807583ce19fc31480a101620492010c1170e7a007c08b807505b2008440c803f035200d406280ef06ea1f3c01488bd030e21f422c846900fe04244a781210ea2071c0e681a703e2175a062c0c5103906a631a88b88043015c16c82df004200d40cf837303521f3401488bd030e121c229845908aa068c25284690956251c2ea803f138201fc051833306c61e0409084630222071c0e688030d8a069c2eb40a3814601fa0d4c2d900ae008401a80ef065e0dcc0cf8731117a061c22983f5094a0bf40d441f1875224520efc453094a2702062c88107aa25ea010c86311360084461806508a612940628633117103161b780c483530d9446788ca818b0cbc06281de80eb06a43f5868900ea1fb20d4c1a903cf225c32d41df8a060c4c1b241a98f9a19fc3e7803d055225d407e87d2824b1f4444b869c822f045c166830b052a003415b805705be049404c807a824b067c166830b052a0034494839f06fe0cd4092881282ef239c4264117803e05dc0cf81170352058c3fe41a9833e058c3ff836f065e1cb40148747109e04a40c188c90985045e00f8177022e0e0c3b6817703520e0c3b741a982ee06a445e862d08a61294197803506ea0b6401f89c083530e0c39c4117803e05dc0d48117112e198a08bc19f022e0aa401e87e30736213c1d5818302ca229a0d4c01f02ee077c1b7832f035200d43ec80ef03ce061c1fa82fd074a19920f6c015037205ea0f3c19f022d077e0cf81df112e058c35541df82c61f820d4c36f065e06a444b88bd08b22114094866483530dbc0cf83890352045c154803d01fa25d208bc1170d0d06a630082a90ca90696011865482ef05dc3a281a50c5a00d43a1837300be0b64077832f0e5a00a447b81a910f906960ef8035034a079c3ec868e834b0b641b981a50f821a34014819310c906961b9805f05b21f64077867b005223dc43c81a510f9077e0ef87c3005223dc2298457092e113c34782d9055200f413c41df83be079e3e0812f0d19077e16c836f0e5a00a40c988710552195a0bbc05705b2077c0f38029090e18b401f819f06da00cc16f88cf12fa0ca40bb89871145079e1ea818f05b218b401a897b0e6d077e0ef82d90052121c050866306de19820efc65501430b64154802300b5007e0388057003e077c30a80b111721bdc050864683bf007c012c2cd12520e7c0cf84d6803f01c402b82d9004a1b6430a86e31172191c154801f017326c4225402580e2015c01286e700ae18b432186e900eb0aa416c89b312e900960388025033e18b403a816300ae1c2a03ac075033e058c02b87090c9e0aa405c801e80eb015c37086df07060cbc1b7864102520aa446b402580e2015c03a81df004a18b432641df80e2015c31681df0c8101d61ea807103ce0094316807483cf015c16c86df129218b42548641092e25fa0f2c00f00b1078e21888f483bf00940eac0570d6506a642881a590aa114a0b4c939101904de02b86b482530b3c1cd878d078e0a4a08bc1630cfd03f625584ad08aa113c44a81c91121028602b86d9004a1b8a04bc2bf052d01d602b863a80b7063c094405780ea018c02d84d900ae01c202dc05b054a0aa4050865a812b0cbc1b784671291010604a8037033e0102041c76d12ea1dba02dc05b01ea04540ea405b806a01d407e805b075e020c16a82df012e201c08b405b80b605a408a813680b701d40b4811500c601c416a805b02d20454031807101060b7c26f84e682d300d403a80fd01060b540d280970e8d04de031889d00e1020e07a80828143234403a408383aa01d4468813700ea03f426c811505aa0cec0b4824505b20f5417384ad089e02840414169826e01d407e84d9037a0b5412281690cb504de03a8807026d06960d484fb117d04de0de82df026e01743ae4137924e01d603181b705d201d207bc38911ce04da017c1a5005d03c61ba803480eb03d40318075036d020e078873080eb22a407b807501061cf203ac0f700ea077c01280830e61077e041865a80eb03dc03a875d01070b44041804f1159076e1ea87d282d3195c3bd865481ef236c16f807500b90286013803d05b20f5447c895301ee261425484ad02d20fe424b844f121a028449141d580c601c203ac063036e01d4463415f883a0a741bd4031874608640b88031007e057a0dbc071101607540db807101ea0b6401a86b5076e253435b41d580e203d426f86c283a3017437b41b780e203d435f41a380ba206a072c0e500aa0d3a0afc15f1119066e013899282bf222c0fb815e82eb132c361411780ba1cf2072c41d05720742051c10906d501c601a80a300e2) (ReplayFast.packedGroup 6 0x5e005873502ce00f415380d5002d00b600586bc803f002c45486bc803b002c0da86bc802f009c46c828e8017002c00b87b90016005c0cb801d005a012c050801f0e85012e00f8017001601c43dc876c803f0074016804b0142007c079800b1016253439d404b8096014c0058017005a0aa400e833b007a132c3a380fd0105014e0058017074600740168023055200e4444404b805a0aa416c801d11da00d400b800b035a007c07484e5021a1c62016c01700161ee4005880b0096002c016801d00a612ac32b866107aa2524331405388aa195c4a6818f007700ec034404b802e00b400584cb0cc900ee32c80f30cc100c60748650802f002c00e802d0076005c405804a802f00c415482d9089a002c405803b00a61cf4018801d112a060c01d80170016015c33e818c80a700ec3ae801700a6002a033c10f0069014e1ce80e2806300c401dc03b00ce03aa01dc053002d007e00e82a905b201da00bc067005a007400582df00da005c00f84df0345005e036801d002e00ec00e82d900ea0aa403bc44d09d501d6036803080e3137c005406d80160b7c26f805c8097012c32d401f8fd6028434c4017803e005c00e80310097028439e4031805a196a00fc157002f005c00f801d0436002c4a5875c803f005c00582df0062068c0d9801f122900c616f805d0016007415282d90062060c0b5403192360d044394017802e1d6400e804b006a00c415484eb08aa12ac4ba88f1103900c601680310015012e016801d00161f64018c1850d39005e016800b002e00c40d986648063007415287cb071e00b400b89150cc9005e00e8017120d00b6033800b02e2199c0164021831e01a422c884508b621ec0258020805b00b446e800a805b00c4016801d0016015c01a831701da05fc3a4403180da0a9439e800b11ba00c416c801d031e01a422a84ab122e01b4152803506e61d6a036c031003a0b64036873d003a002c0b880cd0f9501b61ea818f0bf9014e036801c8063019c02980310015014e029802d85be00b402e4053805a1d7201dc0f30e91007e1ce800a803b007c01d800b1016014c00e801f803e04540db401f803e019e405800a80a7015c16f805d0d71007e02983af003e015c16f805d00ce076c371406780a6007c005884903b6187418740538016015c16f817509be074200fc00b006a015c16f8067075e007c0294067806a002c02b82df00ce137c0294067899618b4327405380ba18540298646809702ec4e5403b8f72002a016c15d001500760a2800a8027069c4a2400b803a002c174807080170b6400982a5005a00f400b8907001610a408d80b91245002e01a801d0026002c34b80670e71002e00982a50056017c16c827f00ee0e2c016803d0d0203ec05a8429053e11542478373128608dc0a18393027e002c225402d803a004c03b86970116067c0168907125e194401d88a106cd00ee0588664805b007400982a507161a5c04584550956259c354819f01621ab200bc8d508a5004e00980770e6200b43ec801700ea1cda00bc077005a007400980cf09d6005c07083070e1e03e4397402d803a004c0ad402586de0cbc0944013803a012c0128013005a22143ec8035011e04bc06784c9112a1d4c0c181dc805b2214097876c8027012c0128013074a067c1874013803a00b4042802901de0dd4474845300520b6443e84a5092e022c0cf805f04fe036c187807907560e3c40680130d5a064c27e83b3083a110c13e88a10cd5004e187832f007627041898013001a025c17d4085803a022c330407983a6054a025c0250052007416c807700f20aa401e89410932127424d845508a212b4032804b02360b9203cc085033e00a4045869901de23a41ba845308b220ec234808b033a189c03c8221021213fc090866904c61b3c0b981d8810b00a416c808505521f6440d819310e20dcc40c4085837a00a404288f708a61154255808b0d3203bc0dd869a80ef00b400e4067811e229400a807a805b0ba401a4025804a064c0c1819f005a0b3418584fb052900b6058875c804b0094014806708a6125c016819f006a007416c8077128200a403384550956259c0514077855201dc051c08b0d3501de014806708a60b641b9837d094a125c06b8321062600ee069803b0145016e1f08930805b0ba400ec02d026e00b4396807700b600b4056801c80ef0074016805b00ee02f40c888f10e7502f615282d90cae1134490407780b600b400e8077015b00d41c5806d0e8501de02d802d003a0a9447887a30e760bf40c8891a80db0a94036405b803a00b415284110e8d00b6016805b03a900b600e805b00ee03ac0388135005a02b402b86c0815b0a9402b836f023218ea016c2a5005a02f414682fd033e015c16c80ad0ee2112a05ec2a500ae12542488451095a20fc05689750c9901de02d88b700e1016e00e805b00ee037416f805d024a060c08b838b006a23c405e4117803a016c03b80dd05be0a9402e81250316060c34181170fa60ea40e081c90bb10496152892108aa12ac092868312ea1a12092c0cf1241037600e82d9054a061c02d8873112e01dc06e803507160dcc35440dd803a0a940c3891b05fa22f42298497033e0b6419240bd82f605f4114801504e901de00e82a505be01b402e405b85b20074152802b00b60a2416f807701ba02f40c1818b0362))) (q (q (ReplayFast.packedGroup 6 0x760108740800303bc1b982db12f621f404a83b90001000e00e80030043002c39f401d80061d02002c74100161f9a001c00500060174003401180161972003c00b0ea9001602e87570007000c008800b0ec9000e00182b70006001c0088071008200d4005801d000a1d8200ec2d1005d00161ea89470956089425e800b06e600843a54003800e2344003801100e2000c0058761006a0f544a384ab044a12f41b980e5126e002c3a582fd00da037c435400380e20044003889d07aa0b6c0058005122e12ac258822508da11e400e86a10faa06240b381cf009e2024135838f00060f2a00ec2db122e12ac11284bd00160f54010801d009e1a4a00ec3d505b6245c2558225097a008425884790016013c3e3818902ce073c131826b071e00741e54005801600dc168836f0c6e0a5a000c001000a0312010c9cb00aa057a003c011000e002c35d40078022002c0c78021000e0f5403882db006a25ec15b87608043001c0088071004200cc00582b70df500ce0388011000e00cc1b7804507aa002c14483890c020abc03a403391ba001a010c00b07aa0b6c01988f30e660adc0058761004225343a54033856e002c1b78760800f004403880070066002c1ea809905b600d41b985b306fa1bec1db80590dd900ce0088007013201c40c7800b07aa0b6c01a837312f6121c2d9802306fa1a82003c01100e200cc1c483d5000e0b340f1830b0372247c42683210b5e04b441a83e50281001e005838907aa001c32486db0c2e1bec0b3836f0b66177c18784231099001e00583d5009200ec22d87d50d4218dc23c8957000e098c1848038809300ec45e873680770f5416d836f11e6069424340338f722124184866702ca002c4a686bb00160f540c7803308b6115423c84ab039e252413186370073242c4364033831e225401d401180221daa00fc32f01de0dc41fa4011802224dc135839f0612007a008c081006601c4041865f00722124184866702ca012430c801111ce140a008c13b0021012601184e908a6115c24b844f0ebe0b7401e80d30f1e0122041c0830ebd001e1c4884d016602fc003838f0d3d020e03880330102020c32f86bd05ba13a42298457092e113c011803d0a02140c059804902ca0eac1c7803d011e02cc06380070c5621a2042c5010641020e04180850612025c1d5842302f2055428140978d7a1d7c01e82dd071e0c242748453092e023c0598133000e21b4315890a811f14042814085909a031c093802c8107183c1878176810300cc04c828900e2020409e87b90746212417e8083010a1c941b8808f065e063c1de83bf076a1be4284850b05ba0aea047c32f06e21af413083f4810b16c428685b50b6e24141f684f509a6127c1cb82b1055a0eb44b6845309d21af2041c7b90ecd0206019809900b207b403d405980f6005402188a310ba0602019c059018200cc0f5803f13490166019803f00b207ac040830f064d02061d4821906120c64057898c80f303fc47b40758c12241420488d30c0e080c42d85f280430f54079802080e31da4034c00b0ec5014e3898043029d012e155819a805b067c23d40298466088a012c0350f5500460088318802f005c2e685bf0386172a00bc017038e07142de40178b7607342e3401389be004c1ca88c7002701c409a80530026005c3b04013802e00b403c8075010600941558013002e1d8a009c02905b60dbc4ba8871095601a40c38455002624243be4025802e1d8c03c802d00ea00a400b82db06de0cbc39f88bd030e114c22c84a5108a0094040832f06de067c478880101e621e41fa841705fa21b442681330095020e00b865c8103262c45140758052067c0418081010a0aac087803506ea23a4077845908aa1f2c42284ab033a01d2042c19f002e043c01a837501de2044455878d065a2312041c0170d4602060de8029075e067c00b82db06de0cbc087803511d201de077845308b221f4252884506d20d9406180a512c612e2016c071005a014e00b8732805b0bc445b803500f2067c00b8053005a02c43b0402d917a11642348453094a00fc1ba80ef131a042408f8081016600b40d381e502f5014e45b803500a6067c058808480a7005c02988b7006a01dc0cf8083117a114c252898d02120e0c058877f1022203c19882db0341020e04583830fcd01de1c186f080a7023c0418053007e005c0428097117a114c22c84a508d2263400981090102208c404837300ed02061ba894f0ea20b6c04040978106014c0478085002e00fc37e86fb05b60dcc197898d1382004c08484cd02b21bb2042c017011600fc3f887f3135e02143f8826f0dc9023e0418053007e022c00b83830de21f9c408880f117a0b6c042c373065e077a041c89b006901e600b86ba80ef099438b4075871e0d2a038c0170ebd01a603487bf03161f1a034c19100d101b61b7832f09062522034c1870e75012e43480f7020a04e200bc04b002e06bc488404b8096005c02bc19f033a229400a807f0d9e05cc13b4053866e0272025c017033a08a40be402d834e07c200bc135002d007e31083e6803b105c436401780161d9c00b800b0c42007432f801f02c61d5a00fc00b0e82226426f8734803b002c00b815d0e6a002c3108741117a22e43928453094a00fc3b482dd065e0dc44e04017803a007c016800b0e82197c00b88c10ead) (ReplayFast.packedGroup 6 0x16002802880170e3c06a40058176002c015801d0122021c0028013003e00ec012803300720a9c025841109a21f2c17f802111d61164422845300be02f44b6400b803a021c005402b91060072014c2f500390016002886100390016014802b11060012014c00505ea00140438037012200d4046800d11d611644228469006203bc061806f05fa0e1c0144001800226ea025c0010161000e0008002808f0004211404180020fba01dc0010c3d00e60008746800b0004002403780021b8a01ac0010f3500ce0008742806300043f6402b80021faa012c0010e3900860008744803b000400e401f8002186a00ac0010371004e000873e801f00040bc400b80021ad2004c45b0292115a003c6db0faa1e4c00f87d680030ba4000802b00910006405802b001200040528041004a00d4003805900720b74045800d007a00ec47b8453092e067c01181ab01a60054007831300fe008410080a7052e0b3401b80df064d002601580130056020401280e101160034011806508a620ec4058047131e088406480090216116442284a50056067c000800b0062016401982dd08be031c010809f138e0bac4c387ad06da0c8c02a4047805601c2018c02500c2022c006802300ca1164234845b08e206f40c98391028e052c23783fb008e1dcc08e402f8f520a9c3d84025805e00940498246805f0094015c093000201ec03e80430225009646d804a804307f4089401180460372000c8db00020cdc1ac801108ba0162008c35900ae00440408007006500461ac804a80030d64009835911b600c400080770042001c02c8197002201e41ac803111b6000403b819f0042001c02c806d05ba022c006803d00a6031418480be800f022c291800c80030d64174800700ce067c01282dd0116003401e832f11b6026401180530062228404f800101460334425845306da125c22088530109001e1ac82e911b600c401580db00d2236c1ac832f009e0d640cf802f05ba014c045800d097612fc2528491000e01641b280c5061e0c4c056402b80560d64038405383fa014a015c02b0061014e088847a80570d64045802b0019013e3d680b480630d64174819f11b6022c006809d00ea020c0478095004623ac06e803d05ba114c17e8497116a034c0168059062607f405680c4805703bc1b88023065e02dc05a4029819e022200dc1c30bb9003607680f10cc2003400d80ef00622724329401b817219540558053005602e40f4806b08b2211423484531076116c238865b001a03c402783910cc60bd41c3840f01220afc329837100de00a420b8651044e251400c801b088100a608580d1131e1094090800904b600a40a540b9929a0032029c04f058a103c027400d809e014c07580bb01d202e432d82c51166223c06c807f001a0a5205cc0eb017603a402789bb01ae07f4078819f0512014c17a893b070e0c841f7869f0632110405c83a1087103c6441804e815702ec332405385fa03b402780f110c2196c4418387033e03cc07580e905e60a441c783ab06be03dc0bc80d701ee040c0298441116211ec17c890080a711ec21e80ab00a6170207bc1fd09e610d2078c88301e60bd404880f10ca503ce07580bb030603cc3488857030e1a1a079c18301d6063c18040f181761ab400f86aa81db03a431d40eb86b2013a074c0e9010e013a074c2cb009d00ae01580230cb503964ad884700dd038e26e805081bf0bf406ec1f5018501763ce805c81b702641b8806881af067c016c6cf0059017606b801300b9035e06b80130101035e46d804f009601841538032800f236c4058007005e0a9c42140d5854e0a3a067c0b31275033607980b6818f06640be40c5833e20341a3405184de0142060c0ef02c102fe28080ac817b0e3403740bb900a004a05cc3e1074d02d6450809e816303bc35a40ad867224e2052c29b0025028e0ca806a814317ac2ec81cd0bd1000600087b2813f00043a6409d80021c1204cc0010da1025e00083da812b0004410408f800220b2041c0010f6d0206000876a80ef00043804075800220aa036c001105101a6000870280cf00043da405980021d5a02ac0010ecd013e000865e8097000435e404980021c92020c0010f1500ee0008776807300043c4403780021e1a01ac0010f0500ce000875e805f000437c40218002207a008c0010fb5002e0008734800f1b74000c2df0006022c00081bd00210006005865d0022236c00382d3000e0004155819f00ce002c01088270dfe1dd44b387850956115448380ed00650086005874f0dfa0084025400791b6000415582df033e004c003874f005e043c0058035104e0b6c476402f80160b7c009874f1049001e000819f000e002c16f8013004e0aac37e88750dfe00861c8802e800f0b7c009802705560a2408786d30e0e264c1c7816d0c050006003819f00020404010403381f21d4a010c00b0ec10006000802080230b7c00140018022001c000819f0016027c35d4001800e0ba401a80f10066067c03488eb004603bc22c884508a6129402f800b05b60cbc3ba80c3000221e417e841b08320ecc2218283050200dc084807f001a0a5414c82bf06ca0c4c20580a502d212dc31184c4806f0cbc16d836880670ba401a80f100160b7c0098827033e027c19782db00160b7c00986ff004601dc475402f90161b6a001c0130005)) (q (ReplayFast.packedGroup 5 0xac00183af003e01140088027000e008c01481f911ee059c1c8800905fa02cc01f402b800600841d7894d00360104012401b80420056194803f05f20052008c02b000f00c40018007054e00142498011006e063c22286d50f75004607a8034800f001c16e800f854e00f400788b4800f001401e8003003e00e4274845308b2125c23480130066004c01082dd01a60c4c19480b3008e00b41b08006800702ec00840018002000a006c00d0005006600c801b0ba9011e00c801b0bfd011600c84a0807f24ec001403b85ea000a01cc01900361bca01bc0190e0d00d600c87de8067006400d87a48063006c00c8758805f006c35c4007800e0472016c007024500ae00c801b101d00a600c86fa804700643ea4021870e000a008c01900520044015876d0017000c00282f300460084028816508ae0eac248800a8023000c00c82f300521ec441288270006001c008837105fa033c039402b80361d72014c6c3003f1304001400f804e126424e848f08a20a3c36a804c800f000c1c3802904c611040cf890b05f20ca417a8007022a003c49a8435014e11ea007c86104c60e1c220840f0592007c0074029800e098c17a840f070e1104164800f10c2045449d8321015224d400fc94d01cd001e003801385e6000a007c0190872214c02d40078092007c014826310c202ec1c3819f0882253407383a9001e03dc4994001800e218417a840f100a00bc000400787e600ac00383f3081e004c15387228027054400083b10b61001e490845300be25b422c884508b621ec031838705ea103c0008441082e0f241c7839105160eac4b480c1002600640cf8713000d00ae17a840f0f5e0a9c000402980920e1c13180bb004b00640cf84410872214c1fe8932803f003400f807a802f005c12b824f02f90086071809a8033006400dc8610005006600c801b058e016200dc40f00b1006609a888300b9005618c8043015e01fa000c00100360014006400185da0b1c16482bf001a021c0488861000217e42f58441002a06fc00240158bca005409e85e5029a17c40f98604802b00541268257003211842e9400185da110401085fb0bd20ea42fb80010bc607041de809709e21382000c02105920b1c2fd814d0bde000409584388003008404382c90bf605342f78209075217dc0f784ef08fa0f8c1ff85f5004a0054000816f0059009611585328043008400685ed05da0b1c0438091088200140e585e1029a179c01285c904ae041a012c23903c2121409e80470b71008600681c70009006e0508021003617e2010c1c5038e176a007c045001d0036046800c803f00fc006401d81de0392009c1ff00a5) (ReplayFast.packedGroup 2 0xec00680030002007c017400380420054009803b000200840028003075e006400389350196087422080170049000600d8001000f010c053807e800300840018013000a002400d80070016063c065821d0882105c000801d0ec5002600f8009001e0b743604009803e1aea003c03b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15693 : (runProg 6 (evenMask 217) (s15693,get4 s15693 0) p15693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 49] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h10 h38 h55 h71 h74 h85 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u127 := (R (R u119 (R (R (R Z2856 u87 87) u103 103) u117 117) 119) u120 120)
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u128 (R u127 (R u119 Z3239 119) 127) 128)
  have u111 := (R u128 (R u127 (R u119 Z3245 119) 127) 128)
  have u95 := (R u128 (R u127 (R u119 Z3246 119) 127) 128)
  have u51 := (R u115 Z2594 115)
  have u113 := (R u119 (R u116 (R u115 Z2621 115) 116) 119)
  have u99 := (R u119 (R u116 (R u115 Z2626 115) 116) 119)
  have u83 := (R u119 (R u116 (R u115 Z2627 115) 116) 119)
  have good : Claims4 f s15693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7688 u99 99),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R (R u91 (R Z1393 u83 83) 91) u95 95) u123 123),(R u121 Z2979 121),(R (R Z5770 u100 100) u120 120)⟩,⟨(R u71 Z380 71),(R u37 (R u1 Z1677 1) 37),Z3602,(R Z6797 u99 99)⟩,⟨Z717,(R (R Z2140 u10 10) u44 44),Z3875,Z7010⟩,⟨(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R u128 Z2475 128),(R Z4540 u120 120),Z7356⟩⟩,⟨⟨⟨Z35,(R Z7773 u99 99),Z35,Z35⟩,Z1447,(R Z3181 u64 64),(R (R Z6202 u10 10) u74 74)⟩,⟨(R u27 Z522 27),(R Z1788 u51 51),Z3658,(R Z6850 u99 99)⟩,⟨(R Z801 u8 8),(R (R u108 (R Z2270 u100 100) 108) u124 124),Z4148,(R (R Z7192 u10 10) u74 74)⟩,⟨(R u85 Z1127 85),(R u116 Z2582 116),Z4668,(R Z7429 u111 111)⟩⟩,⟨⟨(R u65 Z116 65),Z1518,(R u128 (R (R Z3316 u120 120) u124 124) 128),Z6717⟩,⟨(R u108 Z600 108),(R u101 Z1898 101),Z3746,(R (R (R Z6912 u10 10) u74 74) u111 111)⟩,⟨Z894,Z2342,Z4308,(R (R Z7230 u10 10) u74 74)⟩,⟨Z1205,Z2771,Z5096,Z7506⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u27 Z1565 27),Z3437,(R (R Z6758 u10 10) u74 74)⟩,⟨Z673,Z2017,Z3828,Z6956⟩,⟨Z934,Z2389,(R Z4432 u100 100),(R (R (R Z7259 u10 10) u74 74) u99 99)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u121 Z2933 121),(R (R Z5421 u87 87) u100 100),Z7554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7699 u99 99),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z1398 27),(R u57 (R u27 Z3003 27) 57),(R (R Z5847 u120 120) u124 124)⟩,⟨(R u71 Z384 71),Z1712,Z3616,Z6819⟩,⟨Z724,(R u108 Z2145 108),(R Z4025 u8 8),Z7024⟩,⟨Z1108,(R u128 (R u108 Z2480 108) 128),(R Z4560 u100 100),(R Z7372 u111 111)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7803 u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1496 u95 95) u125 125),(R u128 Z3196 128),Z6362⟩,⟨(R u91 Z548 91),Z1825,Z3689,(R Z6869 u111 111)⟩,⟨Z810,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z4168,(R (R (R Z7197 u10 10) u74 74) u111 111)⟩,⟨(R u85 Z1131 85),(R u116 (R u115 Z2677 115) 116),(R (R Z4712 u120 120) u124 124),Z7450⟩⟩,⟨⟨(R Z162 u8 8),Z1528,Z3339,(R Z6722 u99 99)⟩,⟨(R u108 Z611 108),(R u101 Z1934 101),Z3754,Z6932⟩,⟨Z906,(R Z2351 u38 38),Z4348,(R (R Z7238 u10 10) u74 74)⟩,⟨Z1214,(R Z2778 u38 38),(R (R Z5105 u87 87) u100 100),Z7516⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z1630 u64 64),Z3472,Z6769⟩,⟨Z680,(R (R Z2035 u8 8) u38 38),Z3839,(R Z6977 u111 111)⟩,⟨Z1006,(R Z2406 u63 63),(R Z4456 u120 120),(R (R (R Z7267 u10 10) u74 74) u111 111)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2946,(R (R Z5532 u87 87) u100 100),Z7644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7736 u99 99) u111 111),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z1403 27),(R (R (R Z3077 u44 44) u52 52) u64 64),Z6018⟩,⟨(R u71 Z388 71),(R Z1737 u38 38),Z3635,Z6826⟩,⟨(R u71 Z761 71),(R Z2168 u74 74),(R Z4084 u100 100),(R (R Z7178 u10 10) u74 74)⟩,⟨Z1112,Z2560,(R (R Z4580 u100 100) u124 124),Z7401⟩⟩,⟨⟨(R u65 Z64 65),Z1506,(R u128 Z3200 128),Z6538⟩,⟨(R u91 Z558 91),(R (R Z1844 u44 44) u52 52),Z3694,(R (R Z6902 u10 10) u74 74)⟩,⟨Z819,(R u37 Z2285 37),(R Z4216 u100 100),(R (R Z7205 u10 10) u74 74)⟩,⟨Z1137,Z2754,(R (R (R Z4864 u8 8) u100 100) u120 120),(R Z7458 u99 99)⟩⟩,⟨⟨Z184,Z1537,Z3359,(R (R Z6748 u10 10) u74 74)⟩,⟨Z640,(R u101 Z1938 101),Z3763,Z6938⟩,⟨Z920,Z2368,(R Z4372 u87 87),(R (R (R Z7243 u10 10) u74 74) u111 111)⟩,⟨Z1238,(R (R Z2802 u117 117) u120 120),(R Z5150 u100 100),Z7528⟩⟩,⟨⟨(R Z295 u69 69),(R u128 Z1647 128),Z3495,Z6782⟩,⟨Z687,(R (R (R Z2060 u100 100) u103 103) u120 120),Z3860,(R Z6992 u99 99)⟩,⟨(R u116 Z1031 116),Z2439,(R Z4476 u100 100),Z7304⟩,⟨(R Z1330 u10 10),(R u57 Z2950 57),(R (R Z5613 u100 100) u120 120),(R Z7654 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7754 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1423 91),Z3166,Z6070⟩,⟨Z405,(R Z1762 u100 100),Z3644,Z6842⟩,⟨Z787,(R (R (R Z2222 u99 99) u111 111) u123 123),Z4128,(R (R Z7185 u10 10) u74 74)⟩,⟨(R u85 Z1123 85),(R u116 Z2578 116),(R Z4612 u124 124),Z7408⟩⟩,⟨⟨(R u65 Z71 65),Z1512,(R Z3209 u125 125),(R Z6590 u99 99)⟩,⟨(R (R Z589 u10 10) u44 44),(R u37 Z1885 37),Z3721,(R (R Z6907 u10 10) u74 74)⟩,⟨Z829,(R u101 Z2320 101),Z4264,(R (R Z7212 u10 10) u74 74)⟩,⟨Z1147,Z2762,(R (R Z4969 u87 87) u100 100),(R Z7474 u111 111)⟩⟩,⟨⟨(R Z191 u100 100),Z1549,Z3376,(R (R Z6753 u10 10) u74 74)⟩,⟨Z660,(R u37 Z1959 37),Z3813,Z6949⟩,⟨Z927,Z2378,(R (R Z4412 u87 87) u124 124),(R (R Z7251 u10 10) u74 74)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R Z5330 u87 87) u100 100),(R Z7536 u99 99)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R u128 Z1651 128),Z3550,Z6790⟩,⟨Z707,(R u121 Z2093 121),Z3864,(R Z7001 u99 99)⟩,⟨(R Z1036 u83 83),(R (R Z2461 u44 44) u64 64),(R Z4516 u100 100),Z7314⟩,⟨(R Z1357 u74 74),(R u57 Z2954 57),(R (R Z5713 u100 100) u120 120),Z7664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7691,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1394,(R u121 Z2980 121),(R Z5772 u100 100)⟩,⟨(R u71 Z381 71),(R u37 (R u1 Z1678 1) 37),Z3603,Z6800⟩,⟨(R Z719 u74 74),(R (R Z2141 u10 10) u44 44),Z3881,(R Z7011 u111 111)⟩,⟨Z1095,Z2476,(R Z4544 u124 124),(R Z7362 u99 99)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7782 u99 99) u111 111),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1469 u21 21),(R Z3182 u64 64),(R Z6257 u99 99)⟩,⟨(R u27 Z528 27),(R Z1791 u51 51),Z3661,(R (R Z6851 u99 99) u111 111)⟩,⟨(R Z803 u8 8),(R u108 (R Z2271 u100 100) 108),(R Z4152 u100 100),(R (R (R Z7193 u10 10) u74 74) u99 99)⟩,⟨(R u85 Z1128 85),(R u116 Z2583 116),(R Z4680 u120 120),(R Z7435 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1519,Z3317,Z6719⟩,⟨Z608,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z3749,(R (R Z6914 u10 10) u74 74)⟩,⟨Z896,Z2345,Z4320,(R (R Z7232 u10 10) u74 74)⟩,⟨Z1206,(R Z2774 u38 38),(R Z5098 u120 120),(R Z7507 u111 111)⟩⟩,⟨⟨Z247,Z1606,Z3441,(R (R (R Z6759 u10 10) u74 74) u111 111)⟩,⟨Z674,Z2028,Z3829,Z6972⟩,⟨(R u27 Z941 27),Z2395,Z4436,(R (R (R (R Z7260 u10 10) u74 74) u99 99) u111 111)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 Z2934 121),(R Z5454 u100 100),(R Z7558 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7700 u99 99) u111 111),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u27 Z1399 27),(R u57 (R u27 Z3015 27) 57),Z5990⟩,⟨(R u71 Z385 71),Z1726,Z3619,(R Z6820 u99 99)⟩,⟨Z728,(R u108 Z2154 108),(R Z4027 u8 8),(R Z7028 u111 111)⟩,⟨Z1109,(R u128 Z2481 128),(R Z4564 u100 100),Z7374⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7805,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1500,(R u128 Z3197 128),Z6370⟩,⟨(R u91 Z550 91),Z1831,Z3690,Z6871⟩,⟨Z811,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R Z4176 u120 120),(R (R Z7199 u10 10) u74 74)⟩,⟨Z1133,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),(R Z4716 u120 120),(R Z7453 u99 99)⟩⟩,⟨⟨(R Z163 u8 8),Z1529,Z3351,Z6725⟩,⟨(R Z612 u74 74),(R u101 Z1935 101),Z3756,Z6935⟩,⟨Z908,(R Z2353 u38 38),(R Z4356 u120 120),(R (R (R Z7239 u10 10) u74 74) u99 99)⟩,⟨Z1216,(R Z2779 u38 38),(R (R Z5111 u87 87) u120 120),Z7519⟩⟩,⟨⟨(R Z272 u38 38),(R Z1631 u64 64),Z3475,(R Z6774 u111 111)⟩,⟨Z681,(R (R Z2037 u8 8) u38 38),Z3854,Z6982⟩,⟨(R Z1014 u52 52),(R Z2407 u63 63),(R Z4460 u124 124),(R (R Z7269 u10 10) u74 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u57 Z2947 57),(R (R (R Z5547 u87 87) u100 100) u120 120),Z7646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7738 u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1404 27),(R u57 Z3110 57),(R (R Z6034 u10 10) u74 74)⟩,⟨(R u71 Z389 71),(R Z1759 u100 100),Z3639,(R Z6830 u99 99)⟩,⟨(R (R Z773 u95 95) u111 111),Z2170,Z4100,(R (R (R Z7179 u10 10) u74 74) u99 99)⟩,⟨Z1114,Z2561,(R Z4584 u100 100),(R Z7402 u99 99)⟩⟩,⟨⟨(R u65 Z65 65),Z1507,Z3201,Z6546⟩,⟨Z565,(R u37 Z1879 37),Z3696,(R (R Z6903 u10 10) u74 74)⟩,⟨Z820,(R u37 Z2291 37),Z4220,(R (R (R Z7206 u10 10) u74 74) u99 99)⟩,⟨Z1139,Z2755,(R (R Z4885 u8 8) u120 120),Z7462⟩⟩,⟨⟨Z188,Z1540,Z3372,(R (R Z6749 u10 10) u74 74)⟩,⟨Z642,(R u101 Z1939 101),Z3780,Z6940⟩,⟨Z921,Z2374,(R (R Z4384 u87 87) u100 100),(R (R Z7245 u10 10) u74 74)⟩,⟨Z1239,(R (R Z2803 u117 117) u120 120),(R (R Z5153 u100 100) u120 120),(R Z7531 u99 99)⟩⟩,⟨⟨(R Z296 u69 69),(R u128 Z1648 128),Z3512,Z6783⟩,⟨Z691,(R (R Z2061 u103 103) u120 120),Z3861,Z6995⟩,⟨(R u116 Z1033 116),Z2444,Z4480,Z7308⟩,⟨(R Z1331 u10 10),(R u57 Z2951 57),(R Z5634 u120 120),(R (R Z7655 u99 99) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7756,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1425 91),Z3175,(R (R Z6185 u10 10) u74 74)⟩,⟨(R u65 Z450 65),Z1763,Z3645,(R Z6843 u111 111)⟩,⟨Z790,(R u108 Z2253 108),(R Z4136 u87 87),(R (R Z7188 u10 10) u74 74)⟩,⟨(R u85 Z1124 85),(R u116 Z2579 116),Z4652,Z7424⟩⟩,⟨⟨Z88,Z1513,(R u128 (R u127 Z3293 127) 128),(R (R Z6714 u10 10) u74 74)⟩,⟨(R Z590 u44 44),(R (R u37 Z1888 37) u38 38),Z3742,(R (R (R Z6908 u10 10) u74 74) u99 99)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2329,(R Z4276 u100 100),(R (R Z7227 u10 10) u74 74)⟩,⟨(R (R (R Z1172 u7 7) u21 21) u55 55),Z2764,(R Z5074 u87 87),(R Z7480 u111 111)⟩⟩,⟨⟨(R Z192 u100 100),(R u27 Z1554 27),Z3378,(R (R Z6754 u10 10) u74 74)⟩,⟨(R Z666 u69 69),(R u37 Z1960 37),Z3814,(R Z6950 u99 99)⟩,⟨Z930,Z2379,(R Z4416 u87 87),(R (R (R Z7252 u10 10) u74 74) u111 111)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z2885 u52 52) u64 64),(R Z5363 u100 100),Z7540⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R Z1653 u95 95),Z3563,Z6794⟩,⟨Z711,Z2112,Z3866,(R Z7003 u99 99)⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R u108 Z2472 108),Z4520,Z7317⟩,⟨(R u27 Z1363 27),(R u57 Z2956 57),(R (R Z5714 u100 100) u124 124),(R Z7673 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7694,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z1395 27),(R u121 Z2981 121),(R (R (R Z5783 u100 100) u120 120) u124 124)⟩,⟨(R u71 Z382 71),(R u101 (R u65 Z1692 65) 101),Z3613,(R Z6801 u111 111)⟩,⟨(R Z722 u74 74),(R (R Z2143 u10 10) u44 44),(R Z3980 u8 8),Z7013⟩,⟨Z1106,(R u128 Z2477 128),Z4548,(R Z7367 u99 99)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7784 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1470,(R Z3184 u64 64),(R Z6314 u99 99)⟩,⟨(R u27 Z531 27),Z1819,Z3663,(R Z6853 u99 99)⟩,⟨Z805,(R (R u108 Z2272 108) u124 124),Z4156,(R (R Z7194 u10 10) u74 74)⟩,⟨(R u85 Z1129 85),Z2586,(R Z4684 u124 124),Z7447⟩⟩,⟨⟨Z141,Z1524,Z3322,Z6720⟩,⟨(R u108 Z609 108),(R u101 Z1932 101),Z3750,(R Z6923 u99 99)⟩,⟨Z898,Z2348,(R Z4332 u100 100),(R (R (R Z7233 u10 10) u74 74) u111 111)⟩,⟨Z1208,(R Z2776 u38 38),Z5100,Z7509⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z1620,Z3443,(R (R Z6761 u10 10) u74 74)⟩,⟨Z675,(R (R Z2033 u8 8) u38 38),Z3830,(R Z6973 u99 99)⟩,⟨Z989,(R Z2403 u63 63),Z4444,(R (R (R Z7262 u10 10) u74 74) u99 99)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z2944 121),(R (R Z5469 u100 100) u120 120),Z7640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7702 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1400 27),(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z5994 u99 99)⟩,⟨(R u71 Z386 71),(R Z1734 u38 38),Z3632,Z6823⟩,⟨(R u71 Z752 71),(R u108 Z2155 108),(R (R Z4033 u8 8) u120 120),(R (R Z7173 u10 10) u74 74)⟩,⟨Z1110,(R u57 Z2493 57),(R Z4568 u100 100),(R Z7389 u111 111)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7809 u111 111),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1501,(R u128 Z3198 128),(R Z6458 u99 99)⟩,⟨(R u91 Z554 91),(R (R Z1839 u44 44) u52 52),Z3691,(R Z6875 u111 111)⟩,⟨Z814,Z2276,(R Z4180 u124 124),(R (R Z7203 u10 10) u74 74)⟩,⟨Z1134,(R u37 Z2706 37),(R Z4724 u124 124),(R Z7455 u99 99)⟩⟩,⟨⟨(R Z164 u8 8),Z1535,Z3352,(R Z6726 u111 111)⟩,⟨Z618,(R u101 Z1936 101),Z3757,Z6936⟩,⟨Z909,(R Z2354 u38 38),(R Z4360 u124 124),(R (R Z7240 u10 10) u74 74)⟩,⟨Z1219,(R (R Z2800 u117 117) u120 120),(R Z5144 u120 120),Z7525⟩⟩,⟨⟨Z287,(R Z1632 u64 64),Z3489,Z6779⟩,⟨Z685,Z2052,Z3858,(R Z6983 u99 99)⟩,⟨(R u116 Z1028 116),Z2435,Z4464,(R (R Z7280 u10 10) u74 74)⟩,⟨Z1307,(R u57 Z2948 57),(R (R (R Z5548 u87 87) u100 100) u124 124),(R Z7647 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7742,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1421 91),(R u57 Z3112 57),Z6062⟩,⟨Z390,(R Z1760 u100 100),Z3641,Z6833⟩,⟨Z777,(R Z2193 u44 44),(R Z4108 u120 120),(R (R Z7180 u10 10) u74 74)⟩,⟨Z1115,(R Z2563 u52 52),Z4596,Z7405⟩⟩,⟨⟨(R u65 Z67 65),Z1509,Z3202,(R Z6550 u111 111)⟩,⟨Z570,(R u37 Z1880 37),Z3708,(R (R Z6905 u10 10) u74 74)⟩,⟨Z823,(R u101 Z2307 101),Z4232,(R (R Z7207 u10 10) u74 74)⟩,⟨Z1140,Z2757,(R (R Z4890 u8 8) u120 120),(R Z7463 u111 111)⟩⟩,⟨⟨(R Z189 u100 100),Z1544,Z3373,(R (R Z6750 u10 10) u74 74)⟩,⟨Z647,(R u101 Z1940 101),Z3810,(R Z6941 u111 111)⟩,⟨Z922,Z2376,(R Z4388 u87 87),(R (R (R Z7248 u10 10) u74 74) u99 99)⟩,⟨Z1241,Z2875,(R Z5155 u100 100),(R Z7533 u99 99)⟩⟩,⟨⟨(R Z297 u69 69),Z1649,Z3536,Z6787⟩,⟨Z699,(R (R (R Z2062 u100 100) u103 103) u120 120),Z3862,(R Z6996 u111 111)⟩,⟨(R u116 Z1034 116),Z2450,Z4492,(R Z7311 u99 99)⟩,⟨Z1355,(R u57 Z2952 57),(R Z5708 u100 100),(R Z7657 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7760 u111 111),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1426 91),Z3178,(R (R Z6186 u10 10) u74 74)⟩,⟨Z512,(R Z1786 u51 51),Z3651,Z6845⟩,⟨(R Z798 u8 8),(R u108 Z2256 108),Z4140,(R (R Z7190 u10 10) u74 74)⟩,⟨(R u85 Z1125 85),(R u116 Z2580 116),(R Z4660 u120 120),(R Z7425 u99 99)⟩⟩,⟨⟨(R u1 Z92 1),Z1515,(R u128 (R u127 Z3294 127) 128),Z6715⟩,⟨Z596,(R u101 Z1890 101),Z3743,(R (R Z6909 u10 10) u74 74)⟩,⟨Z883,Z2330,Z4280,(R (R Z7228 u10 10) u74 74)⟩,⟨Z1201,Z2766,Z5077,Z7502⟩⟩,⟨⟨(R Z193 u100 100),(R u27 Z1558 27),Z3380,(R (R (R Z6755 u10 10) u74 74) u99 99)⟩,⟨(R Z669 u69 69),(R u37 Z1969 37),Z3816,Z6951⟩,⟨Z932,Z2381,Z4424,(R (R Z7254 u10 10) u74 74)⟩,⟨(R (R Z1251 u87 87) u120 120),(R u57 Z2915 57),(R (R Z5378 u100 100) u120 120),Z7543⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R u37 (R u1 Z1666 1) 37),Z3564,Z6795⟩,⟨Z712,Z2117,Z3868,(R (R Z7004 u99 99) u111 111)⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),(R u128 (R u108 Z2473 108) 128),Z4528,(R Z7334 u99 99)⟩,⟨(R u91 Z1381 91),(R u121 Z2977 121),(R Z5754 u100 100),Z7675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z7697 u99 99),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z1397 27),(R u121 Z2982 121),(R Z5839 u120 120)⟩,⟨(R u71 Z383 71),(R u101 (R u65 Z1703 65) 101),Z3615,Z6803⟩,⟨(R Z723 u74 74),(R u108 Z2144 108),(R Z4024 u8 8),(R Z7022 u111 111)⟩,⟨Z1107,(R u128 (R u108 Z2478 108) 128),(R Z4556 u100 100),Z7371⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7788 u99 99) u111 111),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1481 85),(R u128 Z3195 128),Z6354⟩,⟨(R u91 Z544 91),Z1822,Z3666,Z6860⟩,⟨Z808,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z4164,(R (R Z7196 u10 10) u74 74)⟩,⟨(R u85 Z1130 85),(R Z2592 u113 113),Z4688,(R Z7448 u111 111)⟩⟩,⟨⟨Z161,Z1526,Z3337,Z6721⟩,⟨(R u108 Z610 108),(R u101 Z1933 101),Z3752,(R Z6927 u111 111)⟩,⟨Z905,(R Z2350 u38 38),Z4344,(R (R Z7235 u10 10) u74 74)⟩,⟨Z1210,(R Z2777 u38 38),(R Z5104 u87 87),(R Z7513 u99 99)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z1628 u64 64),Z3470,Z6765⟩,⟨Z679,(R (R Z2034 u8 8) u38 38),Z3835,Z6976⟩,⟨Z1001,Z2404,Z4448,(R (R Z7266 u10 10) u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R Z5511 u87 87) u100 100),(R Z7643 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7735 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1401 27),(R (R Z3076 u44 44) u52 52),Z5998⟩,⟨(R u71 Z387 71),(R Z1735 u38 38),Z3633,(R Z6824 u111 111)⟩,⟨(R u71 Z755 71),(R u108 Z2157 108),Z4072,(R (R Z7174 u10 10) u74 74)⟩,⟨Z1111,Z2541,(R (R Z4576 u100 100) u120 120),Z7399⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7834 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1504,(R u128 Z3199 128),(R Z6534 u99 99)⟩,⟨(R u91 Z557 91),(R (R Z1842 u44 44) u52 52),Z3692,(R (R Z6901 u10 10) u74 74)⟩,⟨Z817,(R u37 Z2278 37),Z4184,(R (R Z7204 u10 10) u74 74)⟩,⟨Z1136,Z2753,(R (R Z4809 u8 8) u120 120),(R (R Z7456 u99 99) u111 111)⟩⟩,⟨⟨Z172,Z1536,Z3353,Z6728⟩,⟨Z621,(R u101 Z1937 101),Z3762,(R Z6937 u99 99)⟩,⟨Z910,(R Z2355 u38 38),Z4364,(R (R Z7242 u10 10) u74 74)⟩,⟨(R Z1227 u8 8),(R (R Z2801 u117 117) u120 120),(R Z5148 u100 100),(R Z7526 u111 111)⟩⟩,⟨⟨(R Z294 u69 69),Z1646,Z3491,Z6781⟩,⟨Z686,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3859,Z6986⟩,⟨(R u116 Z1030 116),Z2437,Z4472,(R (R (R Z7284 u10 10) u74 74) u111 111)⟩,⟨Z1329,(R u57 Z2949 57),(R Z5598 u100 100),Z7649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7745,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1422 91),Z3158,(R Z6066 u99 99)⟩,⟨Z393,(R Z1761 u100 100),Z3642,(R Z6834 u111 111)⟩,⟨Z784,(R Z2194 u44 44),Z4116,(R (R Z7182 u10 10) u74 74)⟩,⟨(R u85 Z1122 85),(R Z2565 u52 52),(R Z4608 u120 120),(R Z7406 u111 111)⟩⟩,⟨⟨(R u65 Z68 65),Z1510,Z3204,(R Z6578 u99 99)⟩,⟨(R (R Z588 u10 10) u44 44),(R u37 Z1881 37),Z3718,(R (R Z6906 u10 10) u74 74)⟩,⟨Z828,(R u101 Z2311 101),(R Z4240 u120 120),(R (R Z7209 u10 10) u74 74)⟩,⟨Z1141,Z2758,(R (R (R Z4898 u8 8) u120 120) u124 124),Z7465⟩⟩,⟨⟨(R Z190 u100 100),Z1546,Z3375,(R (R Z6752 u10 10) u74 74)⟩,⟨Z656,(R u101 Z1941 101),Z3811,Z6948⟩,⟨Z924,Z2377,(R Z4392 u87 87),(R (R Z7249 u10 10) u74 74)⟩,⟨Z1244,(R (R (R Z2881 u52 52) u55 55) u64 64),(R Z5313 u87 87),(R (R Z7534 u99 99) u111 111)⟩⟩,⟨⟨(R Z298 u69 69),(R u128 Z1650 128),Z3546,(R Z6788 u111 111)⟩,⟨Z701,(R u57 Z2067 57),Z3863,Z6998⟩,⟨(R u116 Z1035 116),(R (R Z2460 u44 44) u64 64),(R Z4504 u124 124),Z7312⟩,⟨(R Z1356 u74 74),(R u57 Z2953 57),(R Z5711 u100 100),Z7661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z7770 u99 99),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z1428 91),(R Z3180 u64 64),(R (R Z6187 u10 10) u74 74)⟩,⟨(R u27 Z518 27),Z1787,Z3656,(R Z6848 u99 99)⟩,⟨(R Z799 u8 8),(R u108 Z2262 108),Z4144,(R (R Z7191 u10 10) u74 74)⟩,⟨(R u85 Z1126 85),(R u116 Z2581 116),(R Z4664 u124 124),Z7428⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1516,(R u128 (R u127 Z3300 127) 128),Z6716⟩,⟨(R u108 Z598 108),(R u101 Z1891 101),Z3745,(R (R Z6911 u10 10) u74 74)⟩,⟨Z890,Z2341,(R Z4300 u120 120),(R (R (R Z7229 u10 10) u74 74) u99 99)⟩,⟨Z1203,Z2768,(R Z5084 u120 120),(R Z7503 u99 99)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u27 Z1559 27),Z3433,(R (R Z6756 u10 10) u74 74)⟩,⟨Z671,Z2011,Z3823,Z6953⟩,⟨Z933,Z2383,Z4428,(R (R (R Z7257 u10 10) u74 74) u99 99)⟩,⟨(R (R Z1252 u87 87) u120 120),(R u57 Z2929 57),(R Z5399 u120 120),(R Z7552 u111 111)⟩⟩,⟨⟨(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R u37 (R u1 Z1672 1) 37),Z3589,Z6796⟩,⟨Z713,Z2122,Z3874,(R Z7006 u99 99)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u108 Z2474 108),Z4532,(R Z7353 u99 99)⟩,⟨(R u91 Z1385 91),(R u121 Z2978 121),(R Z5759 u100 100),(R Z7679 u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15693 ok15693)
