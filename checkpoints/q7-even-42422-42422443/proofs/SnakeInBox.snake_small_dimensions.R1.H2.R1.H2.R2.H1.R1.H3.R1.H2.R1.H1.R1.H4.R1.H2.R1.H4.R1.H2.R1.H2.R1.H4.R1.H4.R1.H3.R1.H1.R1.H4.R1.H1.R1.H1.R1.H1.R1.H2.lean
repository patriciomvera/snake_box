import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28719 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 963877535526600768) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 1802332) (lf 5436465167) (lf 5436465167)) (lf 1117020815994978472)) (node (node (lf 3288457229) (lf 3359103) (lf 3288457229) (lf 3288457229)) (node (lf 1071953480082833550) (lf 1035953271707844708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150857) (lf 8117288045344570212364) (lf 14430150857) (lf 14430150857)) (lf 2007267)) (node (node (lf 10404368998033204142098) (lf 1134992877333479452) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639513) (lf 9150611973642008690728) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 8117288049742616723476) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719085)) (node (node (lf 35736342749209) (lf 1135014320024813612) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630403) (lf 140747018862606) (lf 1630403) (lf 1630403)) (node (lf 125909316706469) (lf 8707863089876363362336) (lf 125909316706469) (lf 125909316706469)) (lf 3416479))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 1008916277022687304) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714383) (lf 122059079008326) (lf 16040714383) (lf 16040714383)) (lf 139104127639781)) (node (node (lf 10403111059) (lf 878300893584719896) (lf 10403111059) (lf 10403111059)) (node (lf 532529) (lf 1144050657881211000) (lf 532529) (lf 532529)) (node (lf 15101141145) (lf 8191237151226128269324) (lf 15101141145) (lf 15101141145)) (lf 7852433461)) (node (node (lf 51129505521685) (lf 963857191004717086) (lf 51129505521685) (lf 51129505521685)) (node (lf 12752216218) (lf 9150611983537613340730) (lf 12752216218) (lf 12752216218)) (node (lf 53332690051105) (lf 8781541973183208931348) (lf 53332690051105) (lf 53332690051105)) (lf 141304358887615)) (node (node (lf 106113677910173) (lf 1035935128356700206) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 90170288537626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 8117504231320823922724) (lf 1892455) (lf 1892455)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 1026937272601968724) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 129757271130206) (lf 14698569875) (lf 14698569875)) (lf 1144045712696983726)) (node (node (lf 6641530511650192507012) (lf 1116976279800709144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363716797751741415444) (lf 9297942726354516951070) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14832853203) (lf 87970459942926) (lf 14832853203) (lf 14832853203)) (lf 1693423836756508728)) (node (node (lf 990879889489084556) (lf 878304193193394216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575599) (lf 9298185951520720978006) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 120956614574106) (lf 141302345490641) (lf 141302345490641)) (lf 8658083905)) (node (node (lf 11208532131) (lf 1008905281906409524) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 108862389141536) (lf 15638012103) (lf 15638012103)) (node (lf 1071983720075411622) (lf 140750642741316) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457321))) (node (node (node (lf 9887797121271134789636) (lf 3482023) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288719375) (lf 1117010368419266646) (lf 3288719375) (lf 3288719375)) (node (lf 14295802005) (lf 7231790286609372577804) (lf 14295802005) (lf 14295802005)) (lf 7315726417)) (node (node (lf 7895918115861830975622) (lf 878304192388087836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515687) (lf 8412670147600688250910) (lf 1515687) (lf 1515687)) (node (lf 105180088500219139439820828) (lf 140747018862606) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980598971)) (node (node (lf 87421577519247) (lf 1116999921246863400) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691323553) (lf 127552744914956) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 8781442900588476366880) (lf 15772475619) (lf 15772475619)) (lf 141304358772929)) (node (node (lf 125906229469349) (lf 954870335869190202) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 129753378816036) (lf 1925259) (lf 1925259)) (node (lf 7047028777) (lf 8707908152260916215888) (lf 7047028777) (lf 7047028777)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 57727112241189) (lf 1026927930309902400) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449862223) (lf 1949806) (lf 7449862223) (lf 7449862223)) (lf 909419)) (node (node (lf 5436219407) (lf 3506559) (lf 5436219407) (lf 5436219407)) (node (lf 1450033) (lf 1135032463510175844) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 6493992581253686394892) (lf 16711950551) (lf 16711950551)) (lf 1859795)) (node (node (lf 8043492070650799079562) (lf 756691608145297438) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 8412580084404233699374) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 7231862348601457147924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131228)) (node (node (lf 2214830105) (lf 864786795295408174) (lf 2214830105) (lf 2214830105)) (node (lf 55531042054213) (lf 96766955749396) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705812644037) (lf 7231916400593078714404) (lf 134705812644037) (lf 134705812644037)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3539287) (lf 1597603) (lf 1597603)) (node (lf 1044936279962468516) (lf 1035937874786959432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 663625) (lf 140750776959046) (lf 663625) (lf 663625)) (lf 138554371817644)) (node (node (lf 29138736029715) (lf 878307490654584856) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766697) (lf 7084333434206809341976) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008923978503880856) (lf 8781587004781436207116) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16712114357)) (node (node (lf 88521223397517) (lf 1035914785042776094) (lf 88521223397517) (lf 88521223397517)) (node (lf 137451705688218) (lf 8412724209487914467392) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332555735073) (lf 8781695095570539806740) (lf 53332555735073) (lf 53332555735073)) (lf 1153061709118423230)) (node (node (lf 123708011454623) (lf 1135014320159031342) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 108861986488346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208364209916567142438) (lf 8560280132286187012132) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3162395))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 1117009265149542484) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509879364) (lf 130857453863016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9372022478413690945710)) (node (node (lf 7822230220957683957892) (lf 1143997877564981272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152768102564) (lf 8412526032412612132894) (lf 134152768102564) (lf 134152768102564)) (node (lf 16846151899) (lf 8560009904213916385294) (lf 16846151899) (lf 16846151899)) (lf 17249018089)) (node (node (lf 18144022454287) (lf 900827139132686376) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 78074720927756) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 8560172040397571784730) (lf 15101304993) (lf 15101304993)) (lf 70926889590849)) (node (node (lf 29140078370853) (lf 1035926879670681652) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077641) (lf 127554087092256) (lf 15638077641) (lf 15638077641)) (node (lf 8121032807) (lf 130856648556636) (lf 8121032807) (lf 8121032807)) (lf 3195179))) (node (node (node (lf 94567463469188) (lf 3375481) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449600047) (lf 1144031966183538774) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 5903651734897633214476) (lf 1761367) (lf 1761367)) (lf 7315529777)) (node (node (lf 1261038683667218452) (lf 900827138327379996) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1368215) (lf 9371954882630858309662) (lf 1368215) (lf 1368215)) (node (lf 123709890977949) (lf 8560226076996030562318) (lf 123709890977949) (lf 123709890977949)) (lf 16846250171)) (node (node (lf 7010483411371519295630) (lf 1144021519011135528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695665) (lf 81373390077966) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 122056528871456) (lf 1876069) (lf 1876069)) (lf 141303956119745)) (node (node (lf 6641602578041397330052) (lf 1026927929907249210) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7315529805) (lf 107763951239216) (lf 7315529805) (lf 7315529805)) (node (lf 128108608659625) (lf 8781713156148537688168) (lf 128108608659625) (lf 128108608659625)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331929636) (lf 1116999922857476160) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966989007) (lf 120959433146436) (lf 14966989007) (lf 14966989007)) (lf 16040943843)) (node (node (lf 5436219425) (lf 711652313336627224) (lf 5436219425) (lf 5436219425)) (node (lf 4362477615) (lf 1117019164512288870) (lf 4362477615) (lf 4362477615)) (node (lf 16711868569) (lf 8117360102938608271372) (lf 16711868569) (lf 16711868569)) (lf 8121131109)) (node (node (lf 1286173) (lf 878300893987373086) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 9298185929530488422446) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 7674638249566820237332) (lf 140202699579551) (lf 140202699579551)) (lf 1139548161054703836)) (node (node (lf 6509830173) (lf 954858787842981934) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276696404162) (lf 114359142055956) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307497435301) (lf 107763145932836) (lf 130307497435301) (lf 130307497435301)) (lf 3260685))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 7181131823) (lf 1135017066589290568) (lf 7181131823) (lf 7181131823)) (node (lf 14027440328) (lf 129756331606096) (lf 14027440328) (lf 14027440328)) (lf 8523735147)) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961000) (lf 9298185917435860516888) (lf 105564995961000) (lf 105564995961000)) (node (lf 1117015867118911640) (lf 8781713105571002810380) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16443547861)) (node (node (lf 121506572230797) (lf 1135014319085289502) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 9298185939426093072448) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450596896) (lf 7305631313796454940698) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023841401)) (node (node (lf 123708011454617) (lf 864790093830291508) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259987013) (lf 127553684439066) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 8707800048277673082928) (lf 131407277777063) (lf 131407277777063)) (lf 3277089))) (node (node (node (lf 13355835527) (lf 3539303) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 1144030862913814612) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916741) (lf 140753461313646) (lf 14295916741) (lf 14295916741)) (lf 7449976881)) (node (node (lf 5838675991) (lf 756690508633669660) (lf 5838675991) (lf 5838675991)) (node (lf 516153) (lf 8412553054010376405022) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 7674584203072756809742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410180968632)) (node (node (lf 88521357615255) (lf 963877533915988008) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 90169349013516) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 8560289133987883630618) (lf 17248821457) (lf 17248821457)) (lf 8658034785)) (node (node (lf 88255274378863047984037892) (lf 1135006071473012788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695939) (lf 96768029491236) (lf 1695939) (lf 1695939)) (node (lf 57731273269289) (lf 8781587035567761784900) (lf 57731273269289) (lf 57731273269289)) (lf 3359023))) (node (node (node (lf 5301854223) (lf 3473785) (lf 5301854223) (lf 5301854223)) (node (lf 131403519221927) (lf 1035951072684589152) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038163) (lf 7305604284502109274124) (lf 14967038163) (lf 14967038163)) (lf 13577380159482921549904)) (node (node (lf 10268893333) (lf 963877533110681628) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 9150422822457658785832) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717661) (lf 84672327663636) (lf 139103053717661) (lf 139103053717661)) (lf 70926889607261)) (node (node (lf 8191210140627843072142) (lf 954870334929666092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620231119024) (lf 1163278) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139018789) (lf 8191237162221244547104) (lf 57731139018789) (lf 57731139018789)) (lf 1157564759124213952)) (node (node (lf 8412526040113556504708) (lf 1135014320964337722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167947789) (lf 122057602613296) (lf 5167947789) (lf 5167947789)) (lf 136904835899593) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 130855037943876) (lf 16040714439) (lf 16040714439)) (lf 8389501029)) (node (node (lf 1812111379) (lf 774702708119928856) (lf 1812111379) (lf 1812111379)) (node (lf 401453) (lf 1144040762276560998) (lf 401453) (lf 401453)) (node (lf 16711852233) (lf 120955675049996) (lf 16711852233) (lf 16711852233)) (lf 8389566549)) (node (node (lf 15944730714125) (lf 900806796221415454) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 9150593965840568942644) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 127553281785876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14093889002893577404478)) (node (node (lf 53330676293657) (lf 1008901983371526190) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 129752305074196) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 7674728330355460833316) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457297))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 963886877818667092) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 127558113624156) (lf 5839167571) (lf 5839167571)) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 1008913529116033048) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 7084306415907579953182) (lf 64324987297813) (lf 64324987297813)) (node (lf 8255152219) (lf 7231790287708884205582) (lf 8255152219) (lf 8255152219)) (lf 1693423836756607080)) (node (node (lf 121506572181645) (lf 878297596123529256) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341883) (lf 9372062987713613070400) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 8707583863400931000346) (lf 123710025212065) (lf 123710025212065)) (lf 8658083961)) (node (node (lf 1008911880453079192) (lf 954862086377865268) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512069) (lf 90170691190816) (lf 13490512069) (lf 13490512069)) (node (lf 1071984270166999238) (lf 8781713125362212110384) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3326245))) (node (node (node (lf 1171595) (lf 3309933) (lf 1171595) (lf 1171595)) (node (lf 129754184655012) (lf 1026938372113596502) (lf 129754184655012) (lf 129754184655012)) (node (lf 14832804037) (lf 8707502790911056789516) (lf 14832804037) (lf 14832804037)) (lf 8657952849)) (node (node (lf 14429659287) (lf 878297595318222876) (lf 14429659287) (lf 14429659287)) (node (lf 516119) (lf 8412580075608140677150) (lf 516119) (lf 516119)) (node (lf 68725987057749) (lf 8781442890692871716878) (lf 68725987057749) (lf 68725987057749)) (lf 8523833403)) (node (node (lf 88521357582479) (lf 1026927928699289640) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806492703664705568816) (lf 108861046964236) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9445746397716005126304) (lf 7674584212968361459744) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304359002361)) (node (node (lf 125906229436579) (lf 864793392365174842) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794243) (lf 114360215797796) (lf 1794243) (lf 1794243)) (node (lf 66527500738601) (lf 8707800060372300988486) (lf 66527500738601) (lf 66527500738601)) (lf 3391797))) (node (node (node (lf 927837190347636870) (lf 3219847) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403384938639) (lf 1135030264486920288) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 87970325725196) (lf 14430036119) (lf 14430036119)) (lf 13577380158383141290032)) (node (node (lf 12416393365) (lf 1026927927893983260) (lf 12416393365) (lf 12416393365)) (node (lf 4362543129) (lf 9298023796645367906344) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 8781343814799604269076) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 14020102025498824900700)) (node (node (lf 2214846493) (lf 1026927928967725100) (lf 2214846493) (lf 2214846493)) (node (lf 1153027619828400288) (lf 122055320911886) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108474425541) (lf 8191291205416773091360) (lf 128108474425541) (lf 128108474425541)) (lf 3227907)) (node (node (lf 6912548903) (lf 900827140743299136) (lf 6912548903) (lf 6912548903)) (node (lf 1695823) (lf 140749300564016) (lf 1695823) (lf 1695823)) (lf 1117020816129425608) (lf 3547567))))) (node (node (node (node (node (lf 286727) (lf 3293509) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 1008911878976176192) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 1818718) (lf 6375989319) (lf 6375989319)) (lf 1925227)) (node (node (lf 5435940877) (lf 3383707) (lf 5435940877) (lf 5435940877)) (node (lf 1071961176731410574) (lf 1117018061242564708) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711868629) (lf 8191075021639542636556) (lf 16711868629) (lf 16711868629)) (lf 2007251)) (node (node (lf 87421711769747) (lf 1135014318951071772) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 9150620980841263448104) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 8191075026037589147668) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719069)) (node (node (lf 53328528793625) (lf 1144008872681259052) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 84672327663636) (lf 1728707) (lf 1728707)) (node (lf 134706081112293) (lf 8707908125872637149216) (lf 134706081112293) (lf 134706081112293)) (lf 3449251))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 128105521225897) (lf 1008916280780783688) (lf 128105521225897) (lf 128105521225897)) (node (lf 1712209) (lf 127556637229126) (lf 1712209) (lf 1712209)) (lf 139104127590573)) (node (node (lf 14161240211) (lf 837753102903230488) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 1144052853146370172) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950489) (lf 8781541968785162420236) (lf 16711950489) (lf 16711950489)) (lf 16980582645)) (node (node (lf 51129505521677) (lf 1008893187278503966) (lf 51129505521677) (lf 51129505521677)) (node (lf 16778772667) (lf 9372062984415078187066) (lf 16778772667) (lf 16778772667)) (node (lf 53332689952801) (lf 8191291198819703324692) (lf 53332689952801) (lf 53332689952801)) (lf 140204578824383)) (node (node (lf 123705863954589) (lf 1116988374428614702) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 96767358402586) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 8191291207615796346916) (lf 61029942616135) (lf 61029942616135)) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 1026937276360065108) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 130856782774366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1076488969238724782)) (node (node (lf 7822122132367603810436) (lf 1116999920173121560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 9371729702649489375262) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846135515) (lf 7231844330904412749838) (lf 16846135515) (lf 16846135515)) (lf 17249018101)) (node (node (lf 990878240020267148) (lf 864783496760524840) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 9298185957018279116896) (lf 12953575583) (lf 12953575583)) (node (lf 123710025113761) (lf 127553684439066) (lf 123710025113761) (lf 123710025113761)) (lf 70927023611969)) (node (node (lf 15235063971) (lf 1008913530995081268) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 114359947362336) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 120959567364166) (lf 1908841) (lf 1908841)) (lf 3506473))) (node (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1135024763170685014) (lf 7449485359) (lf 7449485359)) (node (lf 134705007206597) (lf 7674512144379207122956) (lf 134705007206597) (lf 134705007206597)) (lf 7315726385)) (node (node (lf 1253401) (lf 864776899690758172) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 8412724190796216795166) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715726917660) (lf 8560172033800502018062) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 17114816747)) (node (node (lf 105014032031887) (lf 1134999474403246120) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744817) (lf 129751768203276) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 107762877497376) (lf 15504007331) (lf 15504007331)) (lf 141304224751841)) (node (node (lf 125905424130181) (lf 963872584167505978) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053962173398139018) (lf 130852890460196) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 66527500509225) (lf 8781695128555888640080) (lf 66527500509225) (lf 66527500509225)) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727649128485) (lf 1035933476740448320) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989263) (lf 2097280) (lf 6375989263) (lf 6375989263)) (lf 16040960235)) (node (node (lf 3288604685) (lf 3539327) (lf 3288604685) (lf 3288604685)) (node (lf 3288719405) (lf 1144039659006836836) (lf 3288719405) (lf 3288719405)) (node (lf 15101255833) (lf 90169349013516) (lf 15101255833) (lf 15101255833)) (lf 137455329886418)) (node (node (lf 8043618172539944263818) (lf 878294296917508126) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 8486367060699206123566) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 7674584206371291693076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153060609606975724)) (node (node (lf 35736342732825) (lf 878307492130979886) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 1212436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 7674638258362913259556) (lf 128108474179749) (lf 128108474179749)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936280432255142) (lf 1035937878545055816) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 794705) (lf 120960238452816) (lf 794705) (lf 794705)) (lf 1135037413930598572)) (node (node (lf 29139004497941) (lf 900803497686532120) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544936) (lf 9298023787849274884120) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253227672) (lf 8191345237617185357836) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980549861)) (node (node (lf 121506840682651) (lf 1116979578335592478) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 9445777882225291624468) (lf 70925010313249) (lf 70925010313249)) (lf 1153061708313116862)) (node (node (lf 106113677893785) (lf 1144009972192886830) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486466157489704943750) (lf 114359544709146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777123) (lf 9445777891021384646692) (lf 131407277777123) (lf 131407277777123)) (lf 3195163))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416781) (lf 1117009268907638868) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509879316) (lf 140753058660456) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7449976937)) (node (node (lf 7822230220957885309060) (lf 1144021517937393688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134152768102548) (lf 8486313008707584557086) (lf 134152768102548) (lf 134152768102548)) (node (lf 14967070875) (lf 8781370833098833657870) (lf 14967070875) (lf 14967070875)) (lf 141303956185273)) (node (node (lf 52229017165851) (lf 954855489308098600) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 81373255860236) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474257) (lf 8560181047596826542106) (lf 141302345474257) (lf 141302345474257)) (lf 8658067553)) (node (node (lf 55528357437477) (lf 1035935128759353396) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249747652) (lf 129753110380576) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274569) (lf 130857453863016) (lf 7047274569) (lf 7047274569)) (lf 3244331))) (node (node (node (lf 94568470126730) (lf 3408249) (lf 94568470126730) (lf 94568470126730)) (node (lf 7449468943) (lf 1026943869671735392) (lf 7449468943) (lf 7449468943)) (node (lf 1540282755446358086) (lf 6493947545257412608012) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 8657903697)) (node (node (lf 1261038684137005078) (lf 954848892238331932) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 104465954029718) (lf 9298185920734395400222) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218709) (lf 8707908115977032499214) (lf 139103322218709) (lf 139103322218709)) (lf 16846119099)) (node (node (lf 8191075032088930599054) (lf 810742500255236140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695649) (lf 87970459942926) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139264581) (lf 127554087092256) (lf 57731139264581) (lf 57731139264581)) (lf 1157564759124410592)) (node (node (lf 8412526040113757855906) (lf 1116994971498381370) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436448781) (lf 108863462883376) (lf 5436448781) (lf 5436448781)) (lf 136904835915977) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 10920940896786848227366) (lf 1135012668542779456) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16040730831) (lf 122058944790596) (lf 16040730831) (lf 16040730831)) (lf 16846282987)) (node (node (lf 1225023082331226124) (lf 878288798956634136) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362477615) (lf 1135033559263707238) (lf 4362477615) (lf 4362477615)) (node (lf 15101239497) (lf 8707655913298387664908) (lf 15101239497) (lf 15101239497)) (lf 8121131093)) (node (node (lf 18143888236565) (lf 878304192522305566) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 9150422829054728552500) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 107762072190996) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153060609204256988)) (node (node (lf 53330676293661) (lf 954870335063883822) (lf 53330676293661) (lf 53330676293661)) (node (lf 954873085387358340) (lf 120956211920916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134705543946405) (lf 120957285662756) (lf 134705543946405) (lf 134705543946405)) (lf 3293453))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966160048162) (lf 1135017070347386952) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15034097870) (lf 130855843250256) (lf 15034097870) (lf 15034097870)) (lf 8523735143)) (node (node (lf 83418980732527781374738436) (lf 963853892469833752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105564995944616) (lf 9372080980121890029592) (lf 105564995944616) (lf 105564995944616)) (node (lf 1794139) (lf 5682263785514463297550) (lf 1794139) (lf 1794139)) (lf 16443547829)) (node (node (lf 88521223348365) (lf 1144001176099864606) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523358271) (lf 9371972915721065496640) (lf 8523358271) (lf 8523358271)) (node (lf 15101321437) (lf 7674566195271317061658) (lf 15101321437) (lf 15101321437)) (lf 8658083965)) (node (node (lf 864779649745649816) (lf 878307492533633076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 57729796874311) (lf 129752707727386) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 8781587024572645507120) (lf 128108608413863) (lf 128108608413863)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 1144030866671910996) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 5460875833932270125068) (lf 14295916693) (lf 14295916693)) (lf 8657952873)) (node (node (lf 5838725143) (lf 878294296783290396) (lf 5838725143) (lf 5838725143)) (node (lf 466983) (lf 9150422816960100646942) (lf 466983) (lf 466983)) (node (lf 1810525) (lf 8560027918612425900046) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 88521357615247) (lf 1008898684836642856) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 96766418878476) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 6493992592248802672672) (lf 15101206689) (lf 15101206689)) (lf 8658034753)) (node (node (lf 88255274414894044026257412) (lf 1135014320561684532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794255) (lf 1343524) (lf 1794255) (lf 1794255)) (node (lf 8121032805) (lf 8560289157077627813956) (lf 8121032805) (lf 8121032805)) (lf 3440943))) (node (node (node (lf 9961593105864873598982) (lf 3506553) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015240155279) (lf 1117015862219309152) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134471) (lf 7674539165976971395084) (lf 14430134471) (lf 14430134471)) (lf 13577380159482921549872)) (node (node (lf 10805780631) (lf 1008892087766876188) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 8412580081105698816040) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520916) (lf 7231817312605183361044) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926889492573)) (node (node (lf 8191210140077751713934) (lf 1008900883859898412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119008) (lf 108861181181966) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 59930162274341) (lf 8560172043696106668064) (lf 59930162274341) (lf 59930162274341)) (lf 1157564758855778496)) (node (node (lf 8412526040113757855876) (lf 1144016569262653498) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7315628109) (lf 127555160834096) (lf 7315628109) (lf 7315628109)) (lf 136904835899561) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 954873081494143048) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165199) (lf 140750642741316) (lf 13893165199) (lf 13893165199)) (lf 7315693613)) (node (node (lf 10134659219) (lf 878296495538143256) (lf 10134659219) (lf 10134659219)) (node (lf 4362477609) (lf 1135043454868357240) (lf 4362477609) (lf 4362477609)) (node (lf 14295834777) (lf 127552744914956) (lf 14295834777) (lf 14295834777)) (lf 8389566517)) (node (node (lf 51129237069845) (lf 900827138461597726) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341787) (lf 9150449853951027707962) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 8191237155624174780436) (lf 1843297) (lf 1843297)) (lf 14093889002893577273406)) (node (node (lf 6510092321) (lf 1008913530592428078) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 130851816718356) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003056068993060733092) (lf 8117450188125295378468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 3288703013) (lf 963886881576763476) (lf 3288703013) (lf 3288703013)) (node (lf 14430150867) (lf 129757136912476) (lf 14430150867) (lf 14430150867)) (lf 131407411994799)) (node (node (lf 99516339658901) (lf 1026904287253135384) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387139475112755220) (lf 6862972508620426952734) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6241869851) (lf 8117234003248553295886) (lf 6241869851) (lf 6241869851)) (lf 13872528070710125199416)) (node (node (lf 720662262378037388) (lf 810740301231980584) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8523341871) (lf 9372081002112122585152) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 7674584209669826576410) (lf 15101321425) (lf 15101321425)) (lf 70927023808609)) (node (node (lf 1008911880453062808) (lf 954870335466537012) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 128106595147973) (lf 96767761055776) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071984270166999206) (lf 120959433146436) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375401))) (node (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 129754184654988) (lf 1026938375871692886) (lf 129754184654988) (lf 129754184654988)) (node (lf 16443482325) (lf 5682263784414951669772) (lf 16443482325) (lf 16443482325)) (lf 8657952817)) (node (node (lf 10671546515) (lf 810733704162213916) (lf 10671546515) (lf 10671546515)) (node (lf 319511) (lf 8486367051903113101342) (lf 319511) (lf 319511)) (node (lf 53332555767837) (lf 120955809267726) (lf 53332555767837) (lf 53332555767837)) (lf 17114833147)) (node (node (lf 122606352326807) (lf 1035920282600914984) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806492703664705503264) (lf 114358605185036) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6913040483) (lf 8560027928508030550048) (lf 6913040483) (lf 6913040483)) (lf 141304359002337)) (node (node (lf 99517413531813) (lf 878307492936286266) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 120957285662756) (lf 1925315) (lf 1925315)) (node (lf 57731139051561) (lf 8707908146763358076998) (lf 57731139051561) (lf 57731139051561)) (lf 3424565))) (node (node (node (lf 927837191354310794) (lf 3391869) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131404458745999) (lf 1144037459983581280) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 7231844329804901122060) (lf 118211661586583) (lf 118211661586583)) (lf 1007733)) (node (node (lf 12416458905) (lf 1035935127148740636) (lf 12416458905) (lf 12416458905)) (node (lf 8120705081) (lf 8412616109902717845544) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 87970862596116) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224768237)) (node (node (lf 35736342749213) (lf 1116987274916986924) (lf 35736342749213) (lf 35736342749213)) (node (lf 565315) (lf 127552879132686) (lf 565315) (lf 565315)) (node (lf 128108474425509) (lf 8560226086891635212320) (lf 128108474425509) (lf 128108474425509)) (lf 3293443)) (node (node (lf 6912598055) (lf 954868683447631936) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 1605700) (lf 5436465223) (lf 5436465223)) (lf 1117020816129425576) (lf 3178821))))) (node (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 1008913531800387648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 1900648) (lf 7449731143) (lf 7449731143)) (lf 7449976939)) (node (node (lf 3288604687) (lf 3441023) (lf 3288604687) (lf 3288604687)) (node (lf 8781505959783715618958) (lf 1117018065000661092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150809) (lf 8560009903114404757516) (lf 14430150809) (lf 14430150809)) (lf 2056419)) (node (node (lf 102815008792731) (lf 1144000076588236828) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 9150422825756193669166) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 8781370836397368541204) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653533)) (node (node (lf 4362346527) (lf 1144021519279570988) (lf 4362346527) (lf 4362346527)) (node (lf 1859779) (lf 87970862596116) (lf 1859779) (lf 1859779)) (node (lf 130307766132933) (lf 8781695102167609573408) (lf 130307766132933) (lf 130307766132933)) (lf 3482023))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 828759099802173604) (lf 1026930675532202056) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6510223433) (lf 129755660517446) (lf 6510223433) (lf 6510223433)) (lf 138554371817700)) (node (node (lf 945840594210685075) (lf 878304192119652376) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106114751783085) (lf 1144052856904466556) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711753881) (lf 8560226075896518934540) (lf 16711753881) (lf 16711753881)) (lf 16712114405)) (node (node (lf 51129237020685) (lf 1008913529518686238) (lf 51129237020685) (lf 51129237020685)) (node (lf 137451705688218) (lf 8412616123096857378880) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010329633) (lf 8191345242015231868948) (lf 70925010329633) (lf 70925010329633)) (lf 1153061709118554334)) (node (node (lf 106113677910169) (lf 1116999921649516590) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486466157489772093634) (lf 1261594) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13208364209916567371814) (lf 8560226089090658467876) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 7315234829) (lf 1035944471856726100) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 140752387571806) (lf 1744981) (lf 1744981)) (lf 1144045712696787118)) (node (node (lf 7822230220957885309074) (lf 1134990678310223896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 6862999530218191224862) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853147) (lf 7674566188674247294990) (lf 14832853147) (lf 14832853147)) (lf 16712114409)) (node (node (lf 990879889489035404) (lf 878307491728326696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114341567) (lf 9150621013826612281444) (lf 17114341567) (lf 17114341567)) (node (lf 15101305041) (lf 130852219371546) (lf 15101305041) (lf 15101305041)) (lf 8658067577)) (node (node (lf 124255955353763) (lf 1026919680415924276) (lf 124255955353763) (lf 124255955353763)) (node (lf 128107132035269) (lf 120957017227296) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274597) (lf 127556637229126) (lf 7047274597) (lf 7047274597)) (lf 3522857))) (node (node (node (lf 774704907278172292) (lf 3391859) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060943) (lf 1135024766928781398) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330671253) (lf 8117234002149041668108) (lf 121510330671253) (lf 121510330671253)) (lf 8657936465)) (node (node (lf 1261025489527685140) (lf 878307490923020316) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564839) (lf 9150593953745941037086) (lf 1564839) (lf 1564839)) (node (lf 105181121517887267174711324) (lf 8707745986390446866446) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17114816731)) (node (node (lf 122606218076303) (lf 1135014319756378152) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744801) (lf 130851279847436) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442787) (lf 108862389141536) (lf 15772442787) (lf 15772442787)) (lf 141304224751809)) (node (node (lf 125906229502117) (lf 1008908580441292858) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448837) (lf 140748495257636) (lf 5436448837) (lf 5436448837)) (node (lf 136904835916005) (lf 8781713142954398154832) (lf 136904835916005) (lf 136904835916005)) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145828) (lf 1035935129564659776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449731087) (lf 108864805060676) (lf 7449731087) (lf 7449731087)) (lf 15906726115)) (node (node (lf 5436088333) (lf 702645114081869848) (lf 5436088333) (lf 5436088333)) (node (lf 3288719401) (lf 1144039662764933220) (lf 3288719401) (lf 3288719401)) (node (lf 16711868617) (lf 7674584201973245181964) (lf 16711868617) (lf 16711868617)) (lf 2007157)) (node (node (lf 8043618171440365453450) (lf 878297595452440606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 9150449847353957941294) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 8117306064141126238228) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609606975708)) (node (node (lf 53328528777241) (lf 900815592314437678) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 107762072190996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134706081079493) (lf 8707655926492527198244) (lf 134706081079493) (lf 134706081079493)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3195229) (lf 1089541) (lf 1089541)) (node (lf 1044936280432255140) (lf 1117002668079775816) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 123159329751240) (lf 122059750096976) (lf 123159329751240) (lf 123159329751240)) (lf 138554371768492)) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457409704) (lf 9371810764144247308312) (lf 97318457409704) (lf 97318457409704)) (node (lf 1117010369560772760) (lf 8781641047976964751372) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980549845)) (node (node (lf 86322065875085) (lf 1116999920575774750) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 8486529200181396406336) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976450695248) (lf 87971265249306) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 1148555359906676926)) (node (node (lf 123705863938201) (lf 1144021519413788718) (lf 123705863938201) (lf 123705863938201)) (node (lf 1646665) (lf 120956614574106) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 8191291214212866113584) (lf 128108608643271) (lf 128108608643271)) (lf 3277083))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 1135023663659057236) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 130857722298476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8657952877)) (node (node (lf 1237015) (lf 711654512359882780) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 9371756724247253647390) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14698569883) (lf 6493992582353198022670) (lf 14698569883) (lf 14698569883)) (lf 17249018041)) (node (node (lf 52229017165839) (lf 954870334661230632) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 84671790792716) (lf 12819226783) (lf 12819226783)) (node (lf 123709890896033) (lf 8781541976481743814682) (lf 123709890896033) (lf 123709890896033)) (lf 8658067521)) (node (node (lf 55528894308389) (lf 1116991672963498036) (lf 55528894308389) (lf 55528894308389)) (node (lf 876635) (lf 130852622024736) (lf 876635) (lf 876635)) (node (lf 7047274537) (lf 8191246189211708604484) (lf 7047274537) (lf 7047274537)) (lf 3309867))) (node (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1026943873429831776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540282755446358038) (lf 84671790792716) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 8657903665)) (node (node (lf 1261038684137005076) (lf 954870333855924252) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 8781713106670514438158) (lf 123709890928797) (lf 123709890928797)) (lf 9372081034554964132026)) (node (node (lf 8191210140627843104918) (lf 878300894926897196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 90169483231246) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930430971973) (lf 130852622024736) (lf 59930430971973) (lf 59930430971973)) (lf 1157564759124410560)) (node (node (lf 8412490009117514285188) (lf 1116999922454822970) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6241755205) (lf 114361021104176) (lf 6241755205) (lf 6241755205)) (lf 136904835915945) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 10920940896786848227364) (lf 1135014321366990912) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027448463) (lf 127556503011396) (lf 14027448463) (lf 14027448463)) (lf 1126030764565946594)) (node (node (lf 10035389090458612383756) (lf 756688309610414104) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 401455) (lf 1135033563021803622) (lf 401455) (lf 401455)) (node (lf 16711950549) (lf 8781442889593360089100) (lf 16711950549) (lf 16711950549)) (lf 8121131061)) (node (node (lf 18143888236557) (lf 864777999202385950) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 9298023803242437673012) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 108861583835156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2089087)) (node (node (lf 4362346521) (lf 963865987097739310) (lf 4362346521) (lf 4362346521)) (node (lf 1026930679425286276) (lf 122055723565076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 129753378816036) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326221))) (node (node (node (lf 2483200005) (lf 3342685) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965354530) (lf 1144024265844047944) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15034097864) (lf 140751448047696) (lf 15034097864) (lf 15034097864)) (lf 7449927727)) (node (node (lf 83418980840616371454885892) (lf 963877532842246168) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 7084306414808068325404) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 5903624714399380570126) (lf 6376104027) (lf 6376104027)) (lf 16443416757)) (node (node (lf 121506840682645) (lf 1144021518340046878) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341807) (lf 9150620994035402981440) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 8117288053041151606810) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841377)) (node (node (lf 1008894837821505688) (lf 900818890849321012) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 57729796874309) (lf 130852219371546) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 8707908134668730171440) (lf 131407143526599) (lf 131407143526599)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 1008923973604081750) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 5682236762817187397644) (lf 121510330785989) (lf 121510330785989)) (lf 7449944145)) (node (node (lf 10268893331) (lf 878296495806578716) (lf 10268893331) (lf 10268893331)) (node (lf 466967) (lf 9371783745845017919518) (lf 466967) (lf 466967)) (node (lf 53332555817045) (lf 8707601871202370748430) (lf 53332555817045) (lf 53332555817045)) (lf 8523849851)) (node (node (lf 105014166282395) (lf 1008913530189774888) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862469153) (lf 1146892) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248821409) (lf 90170691190816) (lf 17248821409) (lf 17248821409)) (lf 70926620958785)) (node (node (lf 95119098552483) (lf 1144013270727770164) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925327) (lf 107763145932836) (lf 1925327) (lf 1925327)) (node (lf 7047258185) (lf 9445777908613570691140) (lf 7047258185) (lf 7047258185)) (lf 3522863))) (node (node (node (lf 783713206178758790) (lf 3539321) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458762415) (lf 1117015865977405536) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038151) (lf 8117261023746805940236) (lf 14967038151) (lf 14967038151)) (lf 13577299093589848621104)) (node (node (lf 101715631349909) (lf 1008913529384468508) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639541) (lf 8486367057400671240232) (lf 8120639541) (lf 8120639541)) (node (lf 1008927827197329564) (lf 7674539170375017906196) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 14020102025499227619420)) (node (node (lf 1318945) (lf 1008913530458210348) (lf 1318945) (lf 1318945)) (node (lf 1153027620231053472) (lf 114358739402766) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 107598678076773038304280644) (lf 8707745996286051516448) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 1157563659344150720)) (node (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 6241755149) (lf 129754184122416) (lf 6241755149) (lf 6241755149)) (lf 128108474212521) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 954873085252239432) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040845519) (lf 114362497499206) (lf 16040845519) (lf 16040845519)) (lf 8389500973)) (node (node (lf 10403094675) (lf 878297595049787416) (lf 10403094675) (lf 10403094675)) (node (lf 4362477609) (lf 1135043458626453624) (lf 4362477609) (lf 4362477609)) (node (lf 16711852185) (lf 140746884644876) (lf 16711852185) (lf 16711852185)) (lf 7852564565)) (node (node (lf 51129237069837) (lf 954849991749959710) (lf 51129237069837) (lf 51129237069837)) (node (lf 1414197357364863002) (lf 9150548933142830039098) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 53332690051153) (lf 8560172037099036901396) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985967)) (node (node (lf 87046201075363972919820312) (lf 1026927929101942830) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 98531217821735768226848834) (lf 140747421515796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9003074083391570215076) (lf 8560172045895129923620) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 1008922874092453972) (lf 3288702989) (lf 3288702989)) (node (lf 14295916691) (lf 130856648556636) (lf 14295916691) (lf 14295916691)) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 1035911486507892760) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387172460663054372) (lf 7084333437505344225310) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 6376087579) (lf 8781316789903305113614) (lf 6376087579) (lf 6376087579)) (lf 1693423836756607032)) (node (node (lf 8117288054694580748428) (lf 878300894658461736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341855) (lf 9150611991234194735176) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 7674638252865355120666) (lf 17248821471) (lf 17248821471)) (lf 70927023808577)) (node (node (lf 1335331) (lf 963869285632622644) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1310752) (lf 14027399367) (lf 14027399367)) (node (lf 1044962122311188646) (lf 127556503011396) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408169))) (node (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 129753983254668) (lf 1035945571368353878) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832803989) (lf 5903624713299868942348) (lf 14832803989) (lf 14832803989)) (lf 7449747505)) (node (node (lf 10671546503) (lf 878300893853155356) (lf 10671546503) (lf 10671546503)) (node (lf 1396149973103722518) (lf 9150449838557864919070) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718556701) (lf 127552879132686) (lf 68725718556701) (lf 68725718556701)) (lf 16980599019)) (node (node (lf 105014166282383) (lf 1035935127954047016) (lf 105014166282383) (lf 105014166282383)) (node (lf 96718788228421268019740704) (lf 120955675049996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023779) (lf 8707601881097975398432) (lf 15504023779) (lf 15504023779)) (lf 141304359002305)) (node (node (lf 95119098552453) (lf 900822189384204346) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925339) (lf 122056797306916) (lf 1925339) (lf 1925339)) (node (lf 8121032777) (lf 8707854109065387671632) (lf 8121032777) (lf 8121032777)) (lf 3473717))) (node (node (node (lf 7600842271574514024582) (lf 3416479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 855780697969049742) (lf 1144037463741677664) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999917328870719638) (lf 7305631306099873546252) (lf 999917328870719638) (lf 999917328870719638)) (lf 1666398940121808978)) (node (node (lf 828750302635278484) (lf 1116978478823964700) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825541145) (lf 9150485872852442087464) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 7231844334202947633172) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 53328528793629) (lf 1116999921515298860) (lf 53328528793629) (lf 53328528793629)) (node (lf 581699) (lf 129751902421006) (lf 581699) (lf 581699)) (node (lf 130307497681093) (lf 8707800039481580060704) (lf 130307497681093) (lf 130307497681093)) (lf 3318163)) (node (node (lf 11745435815) (lf 954870336271843392) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 1622086) (lf 6376005711) (lf 6376005711)) (lf 1049465172316979368) (lf 3195205))))) (node (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 1026926277485690944) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 1933420) (lf 5302181903) (lf 5302181903)) (lf 893035)) (node (node (lf 5436088335) (lf 3473791) (lf 5436088335) (lf 5436088335)) (node (lf 1071961176664227982) (lf 1135032459752079460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255881) (lf 8707583855704349605900) (lf 15101255881) (lf 15101255881)) (lf 2056403)) (node (node (lf 6862900449933387776138) (lf 1144021518205829148) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 8265006131814288850990) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 90169885884436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664527069)) (node (node (lf 6509830175) (lf 878300895061114926) (lf 6509830175) (lf 6509830175)) (node (lf 1613893) (lf 90169885884436) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 8781713116566119088160) (lf 130307766132901) (lf 130307766132901)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 1026930679290298440) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6510223433) (lf 130855172161606) (lf 6510223433) (lf 6510223433)) (lf 130307833233580)) (node (node (lf 1220629) (lf 864774700667502616) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 8412426949922274918424) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253227720) (lf 8707800028486463782924) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16712114389)) (node (node (lf 88521223397525) (lf 1026927928028200990) (lf 88521223397525) (lf 88521223397525)) (node (lf 16778748058) (lf 9298122889031309770816) (lf 16778748058) (lf 16778748058)) (node (lf 70925010313297) (lf 8781650059574266019860) (lf 70925010313297) (lf 70925010313297)) (lf 1153061709118554302)) (node (node (lf 123705863954585) (lf 1135002772938129454) (lf 123705863954585) (lf 123705863954585)) (node (lf 7896134315035445444742) (lf 107762474844186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208337187768711561254) (lf 8707800041680603316260) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3522841))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 1035944475614822484) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 129757942218856) (lf 51132995510293) (lf 51132995510293)) (lf 1144045712428351662)) (node (node (lf 7822230218758660702340) (lf 1135014318682636312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101167217803412) (lf 7084360459103108497438) (lf 101167217803412) (lf 101167217803412)) (node (lf 14967070931) (lf 8191075022739054264334) (lf 14967070931) (lf 14967070931)) (lf 16712114361)) (node (node (lf 1302559) (lf 900812293779554344) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 9298276031209849946212) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 8191237158922709663770) (lf 17248821469) (lf 17248821469)) (lf 70926889590881)) (node (node (lf 1351717) (lf 1026927929504596020) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 122056528871456) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 127558113624156) (lf 57731273498665) (lf 57731273498665)) (lf 3162411))) (node (node (node (lf 85771370446980) (lf 3252619) (lf 85771370446980) (lf 85771370446980)) (node (lf 7449468967) (lf 1144031962425442390) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 8781316788803793485836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8657936433)) (node (node (lf 10330428900450345598996) (lf 900805696709787676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564823) (lf 9298167906335885885470) (lf 1564823) (lf 1564823)) (node (lf 105181121531399715324264476) (lf 8560181040999756775438) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 17114816699)) (node (node (lf 122606218043535) (lf 1144006673658003496) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288670369) (lf 140746884644876) (lf 106115288670369) (lf 106115288670369)) (node (lf 8634112179769926238370) (lf 120957017227296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224555201)) (node (node (lf 125906229436549) (lf 1008913531397734458) (lf 125906229436549) (lf 125906229436549)) (node (lf 6241787981) (lf 1441840) (lf 6241787981) (lf 6241787981)) (node (lf 128108608659657) (lf 9445777922907221852254) (lf 128108608659657) (lf 128108608659657)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678582308) (lf 1116998270033264704) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027448519) (lf 114362363281476) (lf 14027448519) (lf 14027448519)) (lf 16846266603)) (node (node (lf 5436219405) (lf 878287699444989976) (lf 5436219405) (lf 5436219405)) (node (lf 3288719401) (lf 1117019160754192486) (lf 3288719401) (lf 3288719401)) (node (lf 14430052505) (lf 8707601870102859120652) (lf 14430052505) (lf 14430052505)) (lf 8389599349)) (node (node (lf 8043618172539877081226) (lf 810734803673841694) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 8412616113201252728878) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 8560027921910960783380) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606910172)) (node (node (lf 4362346525) (lf 900827139535339566) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115943859833552900) (lf 108861583835156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134706081079461) (lf 8781442902787499622436) (lf 134706081079461) (lf 134706081079461)) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 3959808045) (lf 1117002671837872200) (lf 3959808045) (lf 3959808045)) (node (lf 123159329751240) (lf 127557308317776) (lf 123159329751240) (lf 123159329751240)) (lf 1957999)) (node (node (lf 46732801155093) (lf 954846693215076376) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961004) (lf 8412616101106624823320) (lf 105564995961004) (lf 105564995961004)) (node (lf 1117015867253129368) (lf 8781695091172493295628) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980549813)) (node (node (lf 121506572230805) (lf 1134993976845107230) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 9150611986836148224064) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600452128) (lf 7231844337501482516506) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2105473)) (node (node (lf 123708011454621) (lf 878304193998700596) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 122056126218266) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 8560226095687728234544) (lf 131407277777095) (lf 131407277777095)) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 1135023667417153620) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804051) (lf 140753327095916) (lf 14832804051) (lf 14832804051)) (lf 7449976913)) (node (node (lf 2080579607) (lf 878288799225069596) (lf 2080579607) (lf 2080579607)) (node (lf 134152566636692) (lf 8264979101420431556638) (lf 134152566636692) (lf 134152566636692)) (node (lf 16846119067) (lf 7231862345302922264590) (lf 16846119067) (lf 16846119067)) (lf 16712016057)) (node (node (lf 52228882915343) (lf 963862688562855976) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 87970325725196) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 8191345245313766752282) (lf 141302345474209) (lf 141302345474209)) (lf 70926889394241)) (node (node (lf 55528894341157) (lf 1116999922052169780) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519692063703106) (lf 140748226822176) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 66527500754985) (lf 8781541999571487998020) (lf 66527500754985) (lf 66527500754985)) (lf 3326251))) (node (node (node (lf 3154370575) (lf 3449251) (lf 3154370575) (lf 3154370575)) (node (lf 97318524477583) (lf 1035951068926492768) (lf 97318524477583) (lf 97318524477583)) (node (lf 1540278906820018198) (lf 7231817308207136849932) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 7047094321)) (node (node (lf 88520954929301) (lf 963856091493089308) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543157) (lf 7084360464600666636328) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 5903651739295679725588) (lf 139103322218653) (lf 139103322218653)) (lf 2072701)) (node (node (lf 8191210140627843104910) (lf 900827139401121836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 869299194036617376) (lf 96766553096206) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930430971941) (lf 7305793446681575456800) (lf 59930430971941) (lf 59930430971941)) (lf 9482770506747171569856)) (node (node (lf 8412526037914533249156) (lf 1135009370007896122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315497029) (lf 120958090969136) (lf 7315497029) (lf 7315497029)) (lf 128108608430249) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 1144019867797536832) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 129755526299716) (lf 14966972615) (lf 14966972615)) (lf 1941613)) (node (node (lf 1204243) (lf 878294296514854936) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 1144040758518464614) (lf 3288703017) (lf 3288703017)) (node (lf 15101239449) (lf 114358605185036) (lf 15101239449) (lf 15101239449)) (lf 8389566565)) (node (node (lf 51129505521691) (lf 878307491057238046) (lf 51129505521691) (lf 51129505521691)) (node (lf 9150449853405299277976) (lf 8412616116499787612212) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 120956211920916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023726687)) (node (node (lf 6509830169) (lf 963877534318641198) (lf 6509830169) (lf 6509830169)) (node (lf 1026937276495052932) (lf 127553281785876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041039229092) (lf 130852890460196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965370914) (lf 1144024269602144328) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1728595) (lf 122060555403356) (lf 1728595) (lf 1728595)) (lf 8523735087)) (node (node (lf 99516339626131) (lf 1008889888743620632) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 6862945487022662680606) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869907) (lf 81373390077966) (lf 6241869907) (lf 6241869907)) (lf 2039929)) (node (node (lf 121506840682637) (lf 878296496611885096) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341791) (lf 9298194946625347829824) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490653) (lf 8560009910810986151962) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841345)) (node (node (lf 1008911880453079196) (lf 900827139937992756) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912455614661) (lf 140747824168986) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 8781695110963702595632) (lf 131407143297191) (lf 131407143297191)) (lf 3309861))) (node (node (node (lf 1155211) (lf 3260781) (lf 1155211) (lf 1155211)) (node (lf 96768634421388) (lf 1008923977362178134) (lf 96768634421388) (lf 96768634421388)) (node (lf 121510330785941) (lf 5903597691702104670220) (lf 121510330785941) (lf 121510330785941)) (lf 7449944113)) (node (node (lf 10671562903) (lf 783712106397941788) (lf 10671562903) (lf 10671562903)) (node (lf 516135) (lf 8265006123018195828766) (lf 516135) (lf 516135)) (node (lf 53332555767885) (lf 7674638246268285353998) (lf 53332555767885) (lf 53332555767885)) (lf 8389615707)) (node (node (lf 122606352326811) (lf 1026913083346157608) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806208975238511067168) (lf 107761535320076) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 141302345375905) (lf 7231862355198526914592) (lf 141302345375905) (lf 141302345375905)) (lf 8657838145)) (node (node (lf 125905424130211) (lf 1144021519816441908) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695883) (lf 108862657576996) (lf 1695883) (lf 1695883)) (node (lf 7047258153) (lf 9445795923012080205892) (lf 7047258153) (lf 7047258153)) (lf 3375413))) (node (node (node (lf 927828394254614662) (lf 3187075) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131403519221903) (lf 1135030260728823904) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038103) (lf 8191048000041778364428) (lf 14967038103) (lf 14967038103)) (lf 13577380159482652917808)) (node (node (lf 10805780629) (lf 1026906486276390940) (lf 10805780629) (lf 10805780629)) (node (lf 4362543145) (lf 9150449844055423057960) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 8117261028144852451348) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 14020102025499227553884)) (node (node (lf 18144022470681) (lf 1026915282369413164) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933327044768) (lf 120955809267726) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307766132963) (lf 8560181050895361425440) (lf 130307766132963) (lf 130307766132963)) (lf 3162371)) (node (node (lf 3154452519) (lf 900825487919087680) (lf 3154452519) (lf 3154452519)) (node (lf 7315496973) (lf 130853695766576) (lf 7315496973) (lf 7315496973)) (lf 136904835670185) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 128104984289445) (lf 963880280748900424) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972559) (lf 120959567364166) (lf 14966972559) (lf 14966972559)) (lf 110016824868412175078228012)) (node (node (lf 14161191059) (lf 810731505138958360) (lf 14161191059) (lf 14161191059)) (node (lf 401449) (lf 1144050654123114616) (lf 401449) (lf 401449)) (node (lf 16711950537) (lf 8117450174931155845132) (lf 16711950537) (lf 16711950537)) (lf 7852564533)) (node (node (lf 18143888187405) (lf 954870333990141982) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001528610971) (lf 9150593969139103825978) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329693) (lf 8781532965983954173972) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647)) (node (node (lf 88521357631641) (lf 1035923581135798318) (lf 88521357631641) (lf 88521357631641)) (node (lf 98530627489893313900199942) (lf 87971265249306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 7674737337554715590692) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 7315267629) (lf 1008922877850550356) (lf 7315267629) (lf 7315267629)) (node (lf 14698602707) (lf 127558247841886) (lf 14698602707) (lf 14698602707)) (lf 1144045712696983758)) (node (node (lf 117110136348821) (lf 1035935126880305176) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387172460663054356) (lf 8486285987109820284958) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 14967087323) (lf 84671925010446) (lf 14967087323) (lf 14967087323)) (lf 1693419988130267192)) (node (node (lf 990879889489084564) (lf 837761898996252712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575611) (lf 9298185943824139583560) (lf 12953575611) (lf 12953575611)) (node (lf 15101321377) (lf 107762474844186) (lf 15101321377) (lf 15101321377)) (lf 8658083937)) (node (node (lf 303139) (lf 963877534721294388) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 107762877497376) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071984270166769830) (lf 129755526299716) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3424553))) (node (node (node (lf 3020136461) (lf 3457393) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 1117010364661170262) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 81373255860236) (lf 16443416773) (lf 16443416773)) (lf 8657936489)) (node (node (lf 14429708439) (lf 837755301926486044) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 9298023791147809767454) (lf 1564857) (lf 1564857)) (node (lf 105181121531399715726983244) (lf 130851414065166) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16980599003)) (node (node (lf 122606352326799) (lf 1116985075893731368) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664302850080) (lf 122055186694156) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15772459235) (lf 7674638256163890004000) (lf 15772459235) (lf 15772459235)) (lf 141304358969537)) (node (node (lf 125905692598437) (lf 954865384912748602) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 127554355527716) (lf 1794187) (lf 1794187)) (node (lf 8121032745) (lf 8781650092559614853200) (lf 8121032745) (lf 8121032745)) (lf 3506485))) (node (node (node (lf 2214715405) (lf 3441021) (lf 2214715405) (lf 2214715405)) (node (lf 1071961176731410598) (lf 1035953267949748324) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101255893) (lf 7674566187574735667212) (lf 15101255893) (lf 15101255893)) (lf 2056437)) (node (node (lf 32437673631771) (lf 1116999920441557020) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 8486529186987256873000) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 7674566191972782178324) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180253)) (node (node (lf 2214846489) (lf 1135001673426501676) (lf 2214846489) (lf 2214846489)) (node (lf 1614019) (lf 130851414065166) (lf 1614019) (lf 1614019)) (node (lf 130307497681061) (lf 8560289137286418513952) (lf 130307497681061) (lf 130307497681061)) (lf 3326211)) (node (node (lf 15503532199) (lf 963875882702389312) (lf 15503532199) (lf 15503532199)) (node (lf 7449747535) (lf 1704016) (lf 7449747535) (lf 7449747535)) (lf 1117020816129196200) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p28719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aac1754eb5851222dc5378a6b14aa0bf4754c1f901a23aa40ba8eb385fa084c0758eb18f8221843d14ea983f23a2c10986590f8a16943c488509d4f3a7474487851cfe3aa47538eaf94423ab62148bfe9d4f3ab436d8ea717fd3ab636783450e521c9c756842b07c20f5c3218e6504e20bac7458eab803e005c23b8eaa9d5b0d1439487270d8a1b3c2d585b106e6007c00b868b05d611c4755c15b01c13aa653984af096217fc300874b0d6210ec2ae8a9b1d4b1b6c3454e9d9d121e1474e8345094a123c53980d50e961ca436d8a9a9d3b39fc3c28e89061a0d141ef8e9d0922127406a872b0e521b6c2798ea50b62179417580f31d160f84312800f00460e4c3328ea7182e288451e838914d53a967528ea708522882753c74b084a28c2752c3d7002e008c1d38c1d185a30ac28f8e9f94aa29bc1cd8a2081ab0f7c1eb805b00b2008c0108017001e145406a81a502d13a761eb80230042005c0078a730bfe18043a5855d15361b6c35587290e4e1a2c2d8847101aa0baa744c7851cfe3a2425081b109463a4674e8a2c9d131e1473f805900ae3a44744850f1d3e23044958ea39d1605fc5a78ea181062daa74fce91068a1b3c1b94e9d88523a2a744c0591d220d1402d816f1d12016c02c88c1125605fc74ccbc716d63a4e0a78b9e9d230d1402d853f035206bc39486e71d1224ac47e89eb01fe2e92744c72b07c20f5c00f80170d9e122407082eb0b62190c74a8e649cfb02b474b47859cfe39f40ba8e890a7e3a443c2849f090e283c4608a5f053a1d3417b80d115361b6c394832b069e268c0fb82dd0fc21e2c3f783568f0b39fc73e8e891d2214fc2a485c307ae008c00b800f1d261b1424a848907260e9c732878513ee1d347418a308f0b0a240ba80571cae3a643a688a713f627fc17e80d1087203ac3ce87a30f161e1441087c108de084c1cd81f71416262431e8e9b869e1caa74cc05905620d3c741872b14c618f472c839b15253a5e02d805916d22e540a78b829d2b0d3c395827105d53a4e50786010e9a2a6c36d86ab0e521c241a7834b0c46268c4f5822f12f53a462a483d700b6015c0118017001e12840d684a3092e122c51683a711fa0e4c2148e57175604746154e899d0239f473f8e651d120ac2747c00f00460e5451e8a6b138228841c481cd17a93a2674286db0d8a1b3c1ef83d7069e1c9c39482711d063a24248849d0a2a067c27a4e898372056c1754e7d9cfe3a241a78e7d1d023a1436d87270c5e18f4747829d0b863a3c3ab82f714de07e4745821308521eec510878b0be221242d28a6a9d1f280c746c42b1d17016402b8bc316ea01fc5ad4e7d9d1239fc7328e8b0d9e1b142518489093e39f42878e8d114e27dc48a842902fe2f0a746c74d0a66143c741892f118a28c40c0842917853a2e1a78a0f0e9a2a6c36d87270e5218f429985fb0d563a0a744ce7f05623992743cbed17d60ebc5f44e859d0a1d5c3a58a129d0b280c3a68a769d071b6c3864e81941e1d5c5394e7f87ae39ca73ec05b00b2007c00b834f0e5605bc1388e7b81c20baa62dccef0246316a632ce7b18ba045c6324e7b823a04546804e7980b6015c73acb831cea2e1273bc39b1a4139d608a8b4a9ce70f242184e718f0e1e92737cbd9075e2f52736c51102e53986541895f0042003c0f68e6112f525de373868a92d725ac0e581c9138925ae4bb81cd12d539ae45b88c50e9e229a733ca59071228e2649c2410486324a644cd8d048a3222732c05900ae3994735808f1ccd39ae02c805716de39a60418b529ccf02245a44e6580b2015c5ba8e6396b602045f64e6183960a0a72fc8831041397636d87269cb709146184e59983a2dce0418b729caf2d6c5ab83af16b10a0e02b8b51048a2f82140c28105ca0a0a72ac54901ee04d40dd4e539ca602ca0e0c1c10409394e400879b90b61e6a389c4c502111c3e389867f0e1d3946370832695df0bec17a8aee9c9f1aac38886850b2d1666356871086f31664340859e86eb0de416f83749c9b0b7c17282289c9704dc01f80669c931d841a287289c8b04cc7224e47817a391602b803b00cd390e1b4836305d5390623a83a680d3015c12a803d00d1215642a87ff90ce1ffa71fc03b0272019a3f1c03f07291f4e13682dd0fa621bc3f143a987020ea271ec057007e01a271dca9f14e61d0c5074e39865e0cec5564e3786160c440dc4e35849e01a2116c1ff0b7d089e11382e10459035606b80d50a2a0f7c0154e3380b201e2718c2030aba16ea717c05700d138b643b87c69c570c0c1b94e2989c6389e3c88e2590b620c2711c37b0ae60e32710c37b07de15cc01c838c8f9b1aac345477d8efa1f3270fc60b07c5387601c837b071a074c70dc8030f6f20ec3db4e19898e1a2a70bc34d05d5385630586268f9321e43e44dff9bfe1f22709c4150861384626583e29c1f182413182329c1b00e4105857103a1382e1868376900f21dc4034e0991061f82703c7c710ee1e32702c413086137e61a886db1bf1380e12886269c0321dc3d44dff90f21e5a3dac8670f6937f620a80789083210c4204dfb887211b26fcc50f0eb61ca26fbc1ff05d537d61a581e38dce0c920ebc1d703c600aa6f9c63d1be3080c2e04b038b8a175c58140d988fa03642584def85de073c15e4ded8446086c1754deb85de0d622d2c55b0b49) (q (ReplayFast.packedGroup 6 0x27dc3ab8a208b3f17441cd8c228953124423483d7002e008c1d3800f062a0c3c4ab82b50506007c06384a90726167c45388af115628a452a88909b531fc452cc87d0fb1295602d805714aa3a5c058888d14b215240a14a5980b6016402b813d0a8a395c0c28e591d160ecc5e44a5580b6015c299853f027a22340588e7894530b8c16f805b00b205a429f81728b3f003c011839308d20f5c00b83a705c20b7c17880d10b3e27ec2df89bd01d61e743c587e105ba0ccc196833114a2277c48e850f13bb1b9c39449bd85c60b7c02d805902ea06040b4891c8b7f07e40fb8a45132216fc31e874114a1167e23483d7002e008c1d382f1015e39fc2cf49298f161f8416e459f81a20b8c16f805b00b203a45b48b830f3a1e2c4108dfb09fa053c0b9891889230a0c1eb8023003e005c00784910da20c54184859f092a122424f80c7072628e44de88b3074e287c39bc0af1cfd167e14184910da20c3c2cf848d0e6d167e14184910da2167c187892909061cda3dfc86f0f7d24a63688309062a0b8c16f805b00b2008c00f800f018e12a41c989dd138228f445b8a21015e033c5cb8b8d1252248a4eec6d1062a12a4184830f05c60b7c02d805913ba26c444f8743019e2754736890e93bb003c0118393003e1b441848315018e0c3c17182df00b601643ab89fb114e27dc05780cf13ba2452494c92902e52126441884893bb05cc5cb8b8d125311d44ee48a3949a1d3c4fd449192ae0a0c1ef86a50d461a9c3548491137226f44e289d1091a12244da89c109e6176c26c8c3889230084354800f0d4a07bc35386a312ae0a0c1ef801f11461234244849109e6031c747892913c7290450d8995839a176c5ef49299252073445d8a87015e13645c94929913222ec46288ab09b2176c6d448a38d46255c53188a30e962952451c6a514b207343538a3900421aa400781ef003e128c06388b3113302bc5c3459f861e167c24184950e6f27fc3ab8a548b3f1cdc187859f147227ec244875714791cde184830f136226f424487571381167e18782e105be255c14180591132228c4ff87370b3e07dc4ca82870c7a1d0453348a38506255c4f180af003e003c1848315018e0c3c24688a313ee17845cb48a3801e005c18a848d09120a0c4ab889913c602bc350801f0612031c17682e305c20b7c1eb805b00b2008c51486850b7a39040b98ea91d2e248a44cc899003e003c1848315018e0b8c16f805b00b2228c0b98928945312244f180af0d420bb45148ea91d571d0453d4ea983323a460738a5d8f4a0afc3c387de94530b7c007848d09120c24363895700421ca4238868b0aba07bc3ab8e8e93c70c5418788a7116612244afc757116d226600f800f06120c54063830f05be016c0fc895f0b3e226439bc2df00b6278c19486e70dc2299c39b8a62925322f449480af1d2d228e00f800f06120c540638023114622f452e80af091a11d41c98a291cff2e5c5c689dd87622e3a451c01f001e0c2418a80c7061e0b7c02d81f912be167c4ee8899891222644518e6b0dc20ca244cc0af1131277617182df07be0f5c02d805913c60ca437385130a3214fc0b4489985be016c2468489113228844ee874306521b9c51a495f862a0c3c4ff88a7091a02bc4fb88998ba22e5a2cfc6a1062a1b1c18782ed0046003c19682dd0fc21e2c3eb82bf057a02bc0e381c9039a22cc44c88bb091a12241c98e6b0c46167a4abc28312ae257a704c2dd1c121e724b5c7a110de1fca4abc96b12ae254a4b5c7570e96250c4b1830f12b71a8c3684957802e003c1eb8023092a122424f8393128e10c41d3883f8852303c362cc1d076230ba141c3d70046005c00785c30506257c362896b1cfe225441f84950912127c4a58393129e251c21883a70852303c60e83890736255c2f2895a907f0f5c21989531cca1d5c3a5819708560a244a18963068a1b6c394872709fa18bc386870b09a6185c2978675107e217e430885e9cff128c24889530eae1d2c4a189631cc30d1436d80d581aa1ca24b5c9670e7e254c24f894707ae1e162188eac8507007c0078e7f050625ac54f873f0e8229cc5078e9111823ab4516849314923984754853f035206bc495878511f93aa602b8e8b0cb23a72730ce6507c20f5c322863f054a179c3138e609d3b2f340468b649d2312840d88e9092d725ac74e8ea78eae1cfc50b4e9d8b86008c0078e9d053a1d0453d84a3092a122424f88c9072629445338a35032a03442148eb3181e07e41c48a970bca2a2a74ec3d70046005c0078a03092a122424f839313f627fc1d389f70852303c60e83890736281c2f28a0a92d725ac25184a51d1a1cfc7574e8d9d5a28d24b5c96b1cc939f64d58983045e27ca4b5c96b11921cfc45b849f1d5a22aa4b5c2890d9e170c75682cd12d6122424f8a1f01a239f4745865906e60f841eb805906820d0c322898d12323a260378b7e9cfb0a2400f801702ea0d840d48eb301c207d4175496b85fa170c51085eb0be212345378a6b1d5229523c2c0c31cf90a0e73f8e651d4e3a7474487851cfe0a0c53982cd88562ffa141c5c30d9e1b142f585f10932123475a874b1d1a0d141f083df07ae008400f8017001e3aac152862703da0a0c0d0851501c23a52141c3df003e003c27a80c30e1e0b344bf896b05053aae1f083d70042005c32182050e56) (ReplayFast.packedGroup 6 0x125c24280f114e6297c5108e610a262a7c0b584ff125605f46b44a21892e3a02431c01f001e2a6c4de80c1092e1d2c5394491884e03540c889cd00b6015c00f800f149212443d0814101911e8602d8057027a23f405888630fad124606a842712ae0a0c51685e100b2015c5e48b7b00fe2d82213c19101aa255c14183d7092229cc21387a1091e28b42f088a3885a109461747a1884e03544ab819109223a0452f80f714e60f7c1eb81ab034a23f449585151146140426d85271492126c2178c2c884f03544ab8191092229cc1ef83d70f4223f42138a5f1d02068449585150a0230dc29384331859109e06a8957032212443d088fd14e60f5c02d8057003e003c0a180c7090228b4217842717fd278e539873f153d1e8608887828b3f0d442cf4491939a124447e87830a7e125c0d380f7149224ac0588e968f0723f44e6805b00ae007c00788c1018202ac62f86f199e2136608e8d16892305d417881ad034606bc460892b141e0a6c06783310de1064606a805b00ae064447e84d90286136406a819111fa12441ef87370a9213cc35782cb06063a0239bc05b00ae04ea26cc0d5032223f439b8a2d092229244ab80a70176230417e84d909a604d43c1848709de297c54d843901a21a64225881b0f021e7c07447839d0216fe53983df07ae0c0c1b9834506862a7c28b892b0a06060c6b444d992ae03540c888fd0176230417e80a7092229241ef83d700b601644de81750f0629cc25587a10606068449580cf01da1e743c587e116e22e94600806f029e13644d18c0315360d0428b85bf13bf1abc38647a194e6283c71d874f15361abc741478382ea02ec46082fd014e068c0d7892b141e0cc414d80ed0f421e0c3f98356937b016c02b8140913320a41ab87f78f121fda0c8c0d50e6e28b42488a4907be016c02b801f001e04440c880c301ee128453984f509b62eb45ae81151789064608880d50e6e28b42488a4907be016402b819109ea15142a484a1118202b444c89bd18c631740438c52937b045467d489980b633c20c8c0d50e6e28b42488a4900b6015c44c819092bf047c0898c748faf016c02b87d690c7016c02b88629133035439b8a2d0922292402c80571132136c53984a10aa623040568b691696020c5c8489981aa1cdc51684911492226446084a1091e228c0d28e809147297c53983df07ae016c02b892b0a2a14046928d4f023232aa44cc0ad172506460c8886389b629cc25088c1015a213e6328c5a8323016c02b8743032229cc25088c1015a1f5e6328cf68e87016c02b8c811a02046469a47378506255c2f08c048de30d5c4b580ea8ba321bc3d0449181aa255c14186b50922124c51685d106060b2c22e80bf11fa17843634321867e0c82363c05b00ae2ec45b0811d1871176e275870c8ba3035424886b5141e17443a08a9e8ba30354507874d153613ac741449181aa12422dfc6e713d6167c495833708ee0bac0fa82dc8b3f016c02c80df1cd9124653986b50e961cfc7408a9b153e0c0c36d82cb08ba1c3218ac0a701cd035614180d503320c5435384950da216fc4e04315850603542488957062a06644e0859f0da216fe18787571361167e351874b13a115ae430884e862b06644dc846907ae008c00b800f093e0e9c1c989b50b3e27242548315138912a63528a5505c21b4218ac5db071230520ccc6a906121b4206ac49108d2255c14183d70046008400f8017001e0ad418a86d10d4a1a9c1cb81ef01aa128c24f80c7074e278c0cc88bb0e6e28920ccc1cd0d8e226445540d580420ad40078283062a1b4435281ef0d4e1a8c3468957092215ac06a874b14990356141895709220c54368868d0d4a1a8c3538021056a003c0f7856b0332008c1cb867f01aa1d2c54340d587be13cc23481cd0d8e12a42528a310e6a28d41a280d48953073417882b5003e003c06384a90e962312254c0d1015e0b0468687d70a3e1e2c254456b87be13cc011800f072e0bc415a801f147a29ac53b8439039a1b1c51084a5018e22dc05782c11a1a343c68487d70de215ac2df41998046003c1cb82f1033228f453581cd057a1f643c0879f0d8e28842528e6b01a202bc07441998ba2008c007839705e21d3c4518a87039a066473584a514621b1e2ed83891b39066606880af03320b0472c80e68ba30f7c2798023001e0e5c15a801f13f6280c5038a13039a13646cd838913ee12940638e6b015e34322dfc78b10c619f2254c8211bf50ca672f879c862b124423480230952126424f8315061e255c178828307ae005c2e883ab0d8e257c17082df05e2016c0688a5d147a16fc4de88a30e8603ac528879d0db61e2c19487e113be0cb416e4a5d81a21a840578a5d01d11b1e4fd8a03114e10e435080af01a203a43ce879f0f161e04410881b1bf6147c22545d18952126424f83150d8e0c3c1708957056a0a0c53785d09cb329643cf4a6f8042003c52a855d0772166c2ca81e90c463a122e8c00f056a00840f785d114de1d5c5354a6f839a22462eb8bde8ba3007c00782b5018e27ec4538a07015e07345c344a9861e0b8415a849108d2255c14183d70046008400b800f074e12a424a85d10b3e22445058a5503de2654503489187ae005c01183a705c2224252ac55d0b7922461eb8023001e10b43ab85e114de308c61785bd075e15741ca8c148ba3))) (q (q (ReplayFast.packedGroup 6 0x3c061805b00b205ac47189fb114e223448a419182de035400f800f03221b6c3f085490a6613bc2758a3d1c92030c46f875311c627ec453888d82ee02b446247e181aa05bc0c8805b00ae1f8429f8753111a22544a1834512460dcc0a0830311a2258c49d488d81aa05bc0c887e10a7e143c27e850d0ea6223446f88a7124622be02d8057027a238c0bb87430fad22362ef86db111a2884497488d8db60d1402d805712460dcc0a0870d06062234356889f0fae02c4457492f925e25fe356870c925f0bfc1a286db00b6015c491837302821c34181868d0d7e21a43c5882111b6258c4758dfb11dd236e4dc8a3111b51f8636d8e490e520cac1a8834f11be24bc3f08753114d24be3a989428fc3033c18088a30ea6177c4c48a0703ee1a443f048df8ea62452462c05b00b232d4681814f19dd1f8616e86bf0fc21f064418868832305bc3e081910a92151451e80d50e8a24bc462805900ae3a8a3e0c0d50f131d143a98a128eab0bfc3aa459f8922084a14bc8610f81064606a8191052e1d144bf4297868a1e240c8816f01aa0f8446f8629134e257c52e81750a7e1cac31e8745052e177c2cf8a9303f23aca52eca3d0e8a015c497817f169e09145e54a4d8e8a293246fc7890322237c0b74a31815a1f5a46fc25f11be154c1568e6491bf0d140f1805b00ae28c40a088de947b016c02c850f02d528c602b8a258312017c5a748df845e237a0f1c05b03c51e263c480d493a31d14480496381561f5a0c8c0d50f1206444afc74512c51e263a288c48323035417f834513a2064c0b7801f001e1e241818373035e14fc0d4872912be269c33f81f7066a0b2c061847f144238240c84a2181a2033c4904789934e07dc3c487450b3d274602c82a504fa0b841b849a78e8a269a3c4c2ff0326257c19a82dd0fc21e2c43482ff0e8a177c4e884278d2a1afa0c8c2ff02ea03aa0b7c0d502de06444f9899912e60c8436d828312a61c3c386868d0d5e1e2421349f38ea203522cfc0d1019e298c2cf892e89b702c426d80ff19ed27be3f9886d90de21b24ccc7450ea229da4afc74513dd064606a816f0ea20642491c01f001e1b6c38686ad0d5e031a451c6ab0e190c8639c8a7a8323254c39c87450bbe29ec53b81910db6277c4e0416f81aa0f7c02d8059003e003c0b784f509e60c8409a80c71ca2228c15d830306e60d141a1834112be22dc491899902fe27960378b6a92bf1cec4f9822f1355228e15d83750ea2254c51e89730d261e223e9c06f0fa50c8606a86b702de12ac1ef84f500b6015c09d83df09e613d41eb88a30e2a1cec1908a3d116e068449185171d2e02bc4e089578d5e0c6a451c751116e29ec2cf8923019e28f4349895305fe22dc0ba85df109f1afc075818b9ce221ca0b7c0d508ba116c0b7818a86431cec39e8a028327016c190416f82de0aec18d87510472008400781e912a622dc4e081c91a0e064c05584f111e505be3a88973109e05bc27881ba909f254c02b831b13821a543c4825b084e1d1453b478985fe0a24152899903ee177c3aac2130e9f1afc248c7c110c221c2213c0570042003c12b862303dd0c6e18182ca83170f7c02d8057027613dc0c5875100b6015c09d89c1116e23cc0558e748317016c72880570276016416582df05c60c0c0b48751116e23cc4f28a031246062c07f8d2c85771d44141c7531405064e0c985df0321064e4e0874713a1064617f86950392063635f82bd02fb2964435416f82de29dc3a48a0282df1d1c3aa8a1281ab016c02b895701aa06444e6842702de05f40c6819308ba04ea0c9c05b00ae007c00780c7027506364ab80d503222734213816f02fa0f7c1eb805b00b2015c0118017031a064c09d845d09e61514250848b145a0e9c7458e5704130234750419387be008c007845909e612841c9418d81aa016c0b7895703222734213817d00ae04ec05384f114921a8427784d305e20a0c15f87df0f0e2074225843914be123c0c6417d85e2015c0ba854914e6064c0cf81ab1256283c3a7833105362a6c2788a490d420d5c3f887810fb20af40e381c902f9064e2a48a7302ea134c178805b00b2015c4608193015e29242788a9b0e9e283c0d0892b019e2d545d280eb16e2020c0a787a70a5e1e244224193826a2e2a0bec1cd12f62a0c311825c82df109c4ab80d503220a0c1ef88fd02fa05bc0ba854909ea13dc0c988c1139a02ac178805b1ca227ac68c8cf10bc20c6c516848114be0344073879d0f3e1e2c3c087e10fb20b7410482ba8327109c1ef819102fa05bc2a484f501aa255c141849b031b28b42f08a2d14e60f5c451417d803e003c22e80c882df035447e842703222734141805b00b212440b78459109e29cc0c6817d032623044958a0f01ae218e1a18168909f0f5c0118017092e124c23f88c1145a0e9c0558e7e82df23f41ef805b00b213d4299816b02f224aa0b5c16b05ce05ba248c0d5084e064414189cd11fa33ec1eb805b00ae008c00b80b1015629244608459090a126c1d38a2d0922046463e8c85076231ea248cd371a5e0ec4698442781aa06444e6805b00ae109c2488863027a23f43eb80ab1182125c539884f0e871d0c092811b18d1213e02d80570a56257a3ebc05b00ae213c3eb4863884e016c02b814101aa0644213849110c60f7c1eb805b00b2007c00788fd0182) (ReplayFast.packedGroup 6 0x1d0c06a830b07c20f5c1a2872706e20a9c15486430c4e05be2ae868a81ab03543a8816e83231a4c6fd86bf0f8220820b7c193032205bc06a828306421cde18686c7868a0dca141c0d503220a0a0c9c19101aa064c4f9828289b7034c6fd44d993aa02c4528419382de06ac0c880d503261d44479419382de1cdc0c880d5032639843a14193832605bc0d281ab0e6e03dc4ab819107be0f5c242848f09ea10bc26d84d91cc9136e02d8953129624ec48484db127d13661b0873702de06ac0c883df090a13d4387848f09b203dc4ab80f301f6035435b85df0e7a188c30086c68e871d44190473d8e1e0f84010800f055a07a431386ab0e1a1a142cd82eb040617fa39bc1911332035226cc023001e12142478392834f13643eb419182de03540c881ad034e1cda0f1c34b03c5069e02d81ad00b21cf40b5848b0942125c05380bb034e1a4c34a89b8834f069c00780230726016c3a1894b128e253c484843901a61e243c0882310d637ec23786bf07622e9c0a58bbe8f13016c02b881b0896134c0a04743834e1d0c02d80570282134c27787890872112c40d878110d6177c35f47898e8a298a3a1c05b00ae05042778a4c8e7b06b402d80570a6605020d3c2ff05ea24ea0c8c16f0916128424b80d50322234447588e711de0bfc34985e30d7e21a43c58821034e13f429f8dfb14ba034c46641a78f121d0c0b78497032223ac24588ef01aa1a4c46882ff0942239c2f186bf10d21e2c41081a701ee29dc4e841a7891623bc24b88eb0e7a069a3c4c0d50322234417f816f092e23ac34984a111ce178c35f88690f16208424588ef01f60c3453b88948e7b033407980d71bf623344c488c4834f03f474b81a7119906463a1816f0e7a03dc0c8473d8e8605bc24584a1092e035400f800f0f12235c48e80c90e7a237c490881892871b6c392492187ae10c240cc00f00460e4c1eb8017074e016402b855909a605e440c8a1f1d163a844de4819801e008c1c980d312421b6c394872506560d3c317895f1032251c4fb89431319257e4a589fb1322250e17f829b03ee1f4a40cc0d300b601643498439089620643c5882108de28845148d2f075e34ca490c0d3134e1a4c21c844b1032206c3c58781104221ac6fd850512ce28d417f8a3091bf051c35783d707be14cc74185188e7b05bc06a84970942122c00780230726248429d894311be143c4d3895f13fe1cf453349a794a21cf44fd49439212250c287873d12cd257e27e83d7002e008c1d388df0a1e257c51a873d13ed257e17f84390d26016c02b85e30d7e21a4435878b0f02208440d846b089a0ebc72b8bab022a2f0a490c05b00b205ac46f491d80b6016448e48d78e8605bc24584a1092e035402d805911ae24763eb84d30a6605ac4af82ff0f4a247448c86930bc61afc435887d124210e440d844a9313016c02c814d029632ca4afc05b00b21f5c299816b0f4a242246bc789003e003c0b7849701920c3435782c906e60d041a283750326128406a88d70a8a262246bc70f04a21ce473e47898e8605bc24b80d507be13e452680d50f1203540b787d712be122c25088d70e721a4c17f8aa3146a299c26e85e308721afc225886b10fa206a46bc0d502de03c407c895f068a0bac1bb8693051207d42ef87548e8705bc3a189a711a11d0e0b7848b0942125c06a82ff0e86269c47588e711de1a4c2f186bf10d21e2c4108a770a7e154c0d880fb01e6238c39e829b1cca24143aa8e9503ee235a53bca5d119a034c6fd84fd0a0a241436d8e490ea6238a52ec05b00b205ac06b850f02d224141a1873d11c528a6069814f1bf5288666283af198526f663e8c7b075e31fa4d3c497001e008c250839309160f5c00b83a700b6016402b89a709b21514299816b137a044c08c8c5718fa31ec6418c7f029e28824dec05b134e016426c853302d6151424b800f004612841c9848b07ae005c1d38057137a31a463b8c5518e231cc637814d14430ebc48c49bd934e016c08f8b9e934f152402d805712022d74487c11b16992406092811917591d0e0b7849701aa1d0c0d88788912b24043a488e28e870f7c27c89d109b3029c02d80570e86016c02b890e8323016c02b8e7917062d2c2a484d882df03540c8816f112a1d1455148958e7203520b7c19101aa05bc39c88c890c702c43d2c179118905de27781af137905be06a8301112a05bc00f800f0f4a269c5378177014e030406180e9060611fc1b98343144105de0b7889501aa0c043d289a714de016c02c895702ee03a406680cf1cf2218c466417782de225406a83010f4a269c53781771452284e1a18372921f047c089812118e905de1808177119a033c0bf80ea82ef02ac48780cf02ee03aa4d3c175035e06a407680eb014e033c4ab88cd0156243a3d2c0d5060206443d2878710e6269c34986bf0e72177c4b349a7912a05bc4d38a1314ba29be27789bc94bb007c00780c311d6255c4dc80ab1cf1284e4d38a130f4a1e1c43980d5060222540c8816f0d6e1ab42758493137a1ce42ef89050d7e1b1c34a860113aa0c0c16485870e1d28c62f186be9427064406a873912cd269e0b78553032203544d3873914a1269e24989898e723a324b1c739146924be02d8057015a050c47148958322035444a875301a9248e02d8057003e003c0a080c2912b1ce450b47e1803e)) (q (ReplayFast.packedGroup 6 0xeb42fc84a30186255c224839b0c6605ea224c99f1392291445e8637015e10de1c48d1e83030a9c140417b80b6015c6518dcf1a9a34841c4811911d504f60bd819301aa0f841eb8023002e003c0c0813d122a37e450b8739141e17dc2f68495091217cc4fb83a70726282c31f89fb13fe281c1cd86330712373a09ec18102f6064c06a83e107be0f5c0118021003e005c0078147027a283c2fb85ed092a12242f989f7074e0e4c50589fb13fe1d0c503839b142e14641c485051b9904f60c0817b0326035439c8a170db604f40f1c6ad0bb504f636d85c313f6078c4ff80d3027a13f4299819105ea277c4d843578aee1a2a09ec9fb03c627fc21c8023003e0f7c22186930d6e170c02d80570f0e1e242f485ef0d5e281c4fb84ad13620e2417a86bf10d61e0440d8449089a134c05380b111c606b409e41e38d261b6c2e18487091614344fb88a70e52250c3c3830105ce16bc2f486bf08fa281c435843707121e0440d8449089a134c053892e830305ec0c980d50046007c0078709141e1ce450b86db1bf224540c086810d1a1ab435786ab13f626c41cb8a0705ea174c35f88690f1620840f187290f0e0b942de839906ae27fc243848b13ee229c0638389015e34721abc0d3087211ba0f1c4fd0a1a136c4ff41819bf224540f189d90db61c24507805b0046003c0c089f70bba1f5c394878705ca1fc41ca8e83140e13bc27588e313f603fc1c48d48852705f415f41818926128445381810a6614fc49188ae8303124c2508e830a9213bc3f0417b832603543a985750db6078c1ab870913d60cb40bd84930942121c52488c114be0be406884390f421ca43c382e506a20d3c49589a303021f6414986810b7a0e6444c846e8f43016c02b85330a7e248c3d047d98e122304524801f001e3a0c2a484ef11fa030c446417b86ae1c2436d87d903fe05ec2a4853f0e520d4449587df0e191fc61eb8023002e157452a868b08e60e9a3efca2d00b60164011800f0d5a1aac5248393150617541c48d4919c6053c6e9417b8fb228b40f189eb0db60f5c011801f002e003c51e892b02f639041d3894308fe122c23985b51492230434581810d5e273406380af118905ee02d8a551506175453788fd02f603fc69b47d98f0e14fc286850f0b951c26189895a8b97005c1eb83a900b601645168a8f14be24ac2e5839b1aee352c0a48ce686af1b6c1ef805b00ae008c00f83570d5617cc2f487870a6614fc28687090aee1a2c22184530f43069c45b43578db6016c02b8357093e124c25085ef149223043c385330a7e1f5c491813d0d5e1e8446d47878db60f841eb889486af0f841ef83d70046008400f80170e8617b451683571c8216bc4a1435783c627ac1968a83001e008c1ca86db10321a04341868d0d5a1abc6f98a49139a268c1c482930f0e0d5c2a484ef147a23f46b1817b12551e1e286872905ce11f21abc2ef1492016c02b8a5f095a10e442387d90fbe1e043c387f1103a0d5c224844d02ea048405388b7827a23f2423c2ef00b6015c15f80b111fa06b40a048198db6176c54186db07be016c02c8023003e29241c487d70e521e241a884431256122c46081810e1a15246618d2f029e35c23ebc5330e191e2636d89430b561a2a3a1c6db0ace17e435184950912110c34545758e821d4c0c980d507c20f5c0118017001e2a7c18986a30da217dc2f684a3092a12242df85c3072a28d41d4863f152e23245288a671516156c34e8439073603441c4846f1b9e2084326878b108e15d239ec1fd054e09f22dfc5f30da10c86227868a831b0bd40c642bb83fa0a1a141c6870e19064e06a8193060a1abc16481e103b60b2c1f083df0c4e1c3c385845d0db613d43a180bb026a0a0c15d85bf11810a0e1eb81990bee10b4141419381aa0f841ef83d70046008400f81930e7a0c4c35186d10bee17cc19083d7085a1f5c40c878886430c4c35186d10bda1b6c190844308e22256394894310470d3c321481980ae0aa414182568faf003c011839307c2008431381f10e16206436d873f13062a2c51a8a510c360e246df473d80b6394406a82bb06161cf453989eb0e7e2a7c1a2837105520a9c4bd822f13451cf606a82bb0616064c010800f0e8622541a28371055207c439e42bb85763a0239ec19301aa0f841eb87d7112a29cc740873f06162a7c39e86db068a208c47e48958d5603541f083df07ae1d0c3a987510db6280c38684f506160d14411c72706e20dcc15381ab0c8612c425581ff0bd20e8c52a47d790321d441f08627139a2a0c3eb897a90330f8431389c114d625cc3ebc1cf0c3636520c9c6ad032613c4386870f0db61f5c3a189e28faf03541f083d700ae0c4c24c86d10be610b4313828304ae0aa43c4cea71d56280a141c21f1cc9064e35680d507c2008c010819305061b6c386844f064223f439eca7307ae015c740830b068a0dc4154843312f610ac02f8c9686430c4c36885ed0be6159c345428381aa007c00782831c760c4c24c849d09061b4406085ed06421cfc3a08a02850703541eb8023002e0c2c14189e30932127424186d1074e17b4190873f138223cc45b8e9f01563452190c3d7002e008c1d389d5120a299c51a88c9152e02ac1cd8d148507007c00780c1093a278a0c9c6ad03260a0c3864193889e064c141c6db0e85064e35682bb0e16) (ReplayFast.packedGroup 6 0x219c405477f90ee1dfa3bbc8770eed204643b8836879f204c1e7480f90220f3a406c80f079d1f9640a83ce8eff20341e742dd8fca0b72005c77f00151dee3bd800a8ef31de400547778eee002a4a9c12900cd1f5e19d87d68b7f0c4c2df44a98bca12a2389c05b0e25253e17f8aee8217016c085410780b6041a086c05b0219043e02d810e87570e041d543a587020e9203ac05900e901f602c807c8213016c08444438706110a035c05700d5019602b806492971a7c6f743a787020e9a2b3c3850acd0e461bf8390872f0dfc1cb439586fe0e5203bc05900ed251e02c8dfc80cf015c0334079884201e23f8c37f0fe1005e39780168fc70dfc3f144378232026421b8060927f16dc10248478a92211a49dc41907c52416261890492670f4c27a492f84de0baa2c4c5790b121a2a495c37f08b20e5a491c42104ee190a490c04103d9207602b881c923b09e45aa491980ae392a13cc08317fd07ce2a5843283d70884175401383e6004c0f5407980b2013c13c8078922b1aac388490986060c34060490589821a2a40cc8190c3d1f9e16e87f90fcd229e3b888a70ee51eae43c87aa91fb0c2c1b748f78c0217fc2ae85c087270dfc1c9417b82f631e46368117193105ee0bd8115024635020bdc17b1acd23ce0ef822691df0e0c1f148eb86fe01141ca485b9b761bcc6e0482180b62082418c83110b62002471c6e50e51237e2ab88db879210d245bc54d08651f1e45b87c691af031c0a148bd917a03f2468c08b16bd23361a4832490df14ac271484d90de2132432c1b7036a0c341b8467d90ca19f2464c03b025a027406448c580ae38fa460c01d07c522f6173836e91770eb421747a98f5222de43b87fa8f0f12fc3c348b387c622be30986110d1501ee02c807a8a87150c21948ab8d021a1438848a78d461c4244fc6e1064522661c2868a912b0c341b7488d8a3e138a440c4650185218e716885290b3150421947958fda1e52423c45909e91ec642d87b0905b21e4416483b8d5a1c2a410c09d0996042240ec13700cd206e2d786428f5b216c3d648198fbe20ca40bc5af07760ea23fec45d09551fc6021846507251fa60ac815d05d51f860fc85a48fbf20ec42c47db87aa0f7428a47d9869627723ebc6d50e6618dc38c47c181761e9618382ca8f43152427b478b80b601643c4c2e305be05ca3c3c53909ed1e0e40b83ce8f030d141b847438aae10ca39ec7c111011a1e6d482be8bb703fc18e45cb910622022bac3130da1146625e814f020113660d78374889321e43fe4437820238043c643d78f2a1fb440241a790de1f6a0c9c0af057d060644187e882f704745cf41778a0a05fc5e3413d83fe16f206ac01f001e03dc0614017832603541f08059003e003c09e8177002e1254356849709d6124c741870d0e1e1a1c0c080c102f60d0439e41818616112416481db0c4d05ee02d8e5102ee13ac3568023001e255c2338783072a1ce43118e7c802f035409e830b0326005c36d83451c9214fc1b9401781aa04f4185819302ee0f841eb805b0046007c00b800f02f61c240c086af12ae112472882c90186076c250848b0362189c1d3837506e61c2c153821706861a142de8e7d0e72172a0c0c1770e86016c02c801f001e03240c085490a6605ac0d3873909b21e9449941a780b601640b58a49139a218c4954181803e003c0bb80c90e86069c0d88783035206c42a9853f003e003c0bb80c907c20f5c39c8a51086e1364499866b0cda176c68882a70c8905ee0c9813d02ee03541f083d7003e003c2e1817b0be617a431f8449019214640c087830e7210da0c0c05b1ca2016406a8181032605dc2a4853306ea05ac1548e7d0e7215d4495474391fa1ce4482451981aa04f40c981b1061611361b982e701f91126355830b03c20b220bdc5c301aa04f4185819302ee008c00f800f072e05ec39c890514a22a2c21b84a10362258c1c4844901921abc164821f06e9112602d805712ae136467e8c61022a33ca21bca510d26241400f800f018623244ab8301015a275414986be82f705dc1f083df07ae016400f800f086e051c224863f089a060406189570aea17dc24485190e86176c5208a51143605ec51c474387ae0f8431f817711ee239c482817b11dd176e02d87430f4a05d42a987810bb633d432c8cf88bb7053c2ed47819a4e19646914743815a02c444f45db80b2015c65a8c530a92047465d4575803e003c061805b00b22a7c52488fd11821e842ba80ad19f232f40a78d268893008c007839702ee016c02c801f0bda17bc5248a8311fa28b41c48449018623043d080ad1a3633cc0a78cb888932a7c0a383df07ae016c02b848b0362297c28c85051a8e328408a8d70886f016c02c84370bda24ac0d4834302d605a406b87a0886f008c007839702ee0f841eb8059003e18fc0c0844d0186255c2ed89ab119227545288a8b152e18d405784370891176e0bb801f001e1134061895707ae005c2ba8449075a0ea42fc84890bb605ec4e28a7f148222ec0578e768bb7007c00780c300460e5c45988ef1472399c0568d1e8aeb18dc319899e889b128c25085f8889305dc02d8059003e003c06189570892127c49587a1035205aa224c01f001e030c02d8057136a286c4738919115602bc0d48d0518ce045467c417b87ae008c00b84690756003c1cb8177003e)))) (q (q (q (ReplayFast.packedGroup 6 0x38262aa836d0d921dd40dc87730df605740af872c9b7f15246df4e0387ba189a6ffc12b098a13d26dfc36d0d921c143ba46e59b7e1b926fec04d1c8537be35d89ef06b137ae227845b1545373e01f82530b0a373a6e9c13718ad373e032839709e218b2079c0fb01e60baa6e6c6ef09ed275620e89d4904312ec25a8ba51806049c41044df879e389426f4dc1824e055c4af4a9f8c5a189c36e8a9e9b7f0f1c5fd4da9843e09441594779848206fc03087790f1d36762c28e149b37107c0af80768dd3107c3744d4f8c1e183423184550d1534ce1b682b28dcb1b94602400b813212ec00546e587961b945f38d33145a301a372cbff0dca00345aa8be71a9e30126b8c08d1779353e0418b7112b6353a372cc05079634d45aa8bff011a2ffc5de8be7180e020c5b886e51a9f1954604492b8e0a13ca2c8c5911255353644f810e8dcb01643724a7b837e0742372c60b084229ec53f892b0dc929ee305842104ee01e453d4d4b8cc230126a4c15f10f9117e0af845e9a8f2d540468bfe9a6b3014699c66117fd34c60418b5491670e044594d2f87de388a659ccb307c5349e3058644904305944104d0d8d663432692c09b05d5348e70d81d09507101454149eb93d60e3268dc4c9098e33ba68ac0390ae60e3a688c6070efd202e405880e9a1f00ec0968066812f0e3c22280969a1b07941644d098e3e18fa661c461198522ce20c88b29a0b04c4033452b87da111c518883113e5139e379852b09cd340e17a86ba9a031efc10947c78f8e0e3267cc4bf08ea33e41f18561075533e623a8cf90b760eaa67ec3c110ed33e61c083c1104d328604c8ca08dcf1b9c1a5872699ef0d240864a31806e28c267ac2531c5d33ce26784cd19dd1ba60b284cb00ee01ec1f1801904e61ba40874cef8afa16343454ce788b2330e1dc8392897300fc40b431d837e181c11a82330efe0cd425c831c997b1aac2cb4cbb88121dfa497c077125e38ca577caef00c132e61a38322925f0d344974cb5828e01da4f9c52113e532ce08686e98dd20c8a655c4bf09e50ad61c983950af2114204bc097000a032415a81d2994707640154ca18296325e25e81009907151c2794c818c1208ca63ec42100ed31ee026804f05d5258e202896298ef043c63ac34b0dce0c8a639c461072531c649488298f76084a07cc0f901e20baa3f3c7e71051316e1c08c5a90f704bc43d4c6f80aa0baa634c4710885319e30589a380b6268a632c5911491318e0fe827e90ef106443b4c618b0a1f8a62ec5af0bf9316e305893a98af094c0354c5588ba0312629c54f09ed256e210895a95df0f5c1c64aa38c1e2a7e306868a9537030406186b505912a5e04c81190a312a4e3828628951f09044c1c609037e260a545c9050d16183c1f14a878c121dfa2bdc0590842182c2c3857a950718244064a7f86fe0f8a2d1c4050b4529ee52a864294ef11cc221481b8c16206a539c47314df027c22149218b2223aa065c921059503160658011018915ee2bd8a5094d7014420d88671c6609bc3f4836714cf03ec0dd4a638dfe1a2a310c62107c5297e266868a94bb21f413b807902ba05643f48ded06ce0ac2528c62511df1c1c37f890511de1a2a4c4c153131129361a3889e8dcb1084305887d04ee01e40af81530c8619142de86e50d121342524c60b1c0528c61f68a30948b106c7194a41876228d251ec7010d1528e63828624946b15c41c64a31888e0e2a516c2531c7928a636485550ee928862aa8a1f8eea1dcc50dc6db0e59285e1a586e70e590d5e2c18356941f1d643864a0b87aa189a503c7e900ee01ec026827305d5280e03b804d05d527fe230839693f71eb41e749f78ad2189a22fc41f0a2d1146228845f0d1527ce25a84e08b4715c41d885a293d7201c3fd49e388f203822d1c38d0b461fec40383a093bf161c31349b5936a27424eec03d13b3093c03248638ae606fc30f8863046510f621e80a493ab1c7c28949d18132046c08047b98ae602641f7837b0c0e06fc1e78783101e1eb43dc87ff0202074c058838e939b036c06e802a8f43227c3d049c980e637fc11949c5826e01aa4e0c03b00c926f6358846693731ac42ce49b58f52259a4d8c1bf046526ae2d783a4934f1fec25d877e93471074708499f8d62165a3e4c475074900263e4860704c2203400482328017181c0df800b0f05266611987cf0f05264601f8066931b0f7431f457b838615ea4c4c12712bd260e13582328dd70f4c375807b04e60c8a4bdc36d056125ce092802f00c1164e093887a8b0316042c9868a92cf111c1c740079c0212ec08080070efd258e2d183a092bf0274084495b84ee38ca3f8c3bb0fe1206e20c881a910712f421b40ef81de03d4175457b8af616ac2b3487d84ee108403d487b813a030a43cc5b1040921de2d783a88007000c03948678836014403b4437805e10da0c6c69503192186209874290b3107442c48438aa210ca41bc23b1925209e20b8e40902f015c71a438b86f60e2a1c7c37b071d0e361bd838c873b0df41ce43a186fa0e821cfc37d073d1fe61968dea8fdb106440b47d58ff21f523e2c7f90f891e9e3fc87a680171fb400547cf8fda1f3a3dcc7ed0f711ebe3f687ae901b21e440648159086209a3ccc8610f3119f643e867c902721f443d47eb90fa1faa3e8c8830fa11de643387789017) (ReplayFast.packedGroup 6 0x1acc2ca48278702209a411c8230c7d3cde0aa8361036d39b62a28e6c8a5704842954f35875e3882799c10907a601da798c5531cd93cbe23a83c113553cb60288cfc9e5712d427148998706226265ac41519670ef42184ca1808e32d20b1c011002a1c4c0b18cb28227044c650462b84aa18aa794c40f076e10c2475c3c50b17162c4754f2786fa12d4201877e93ff010c4ff4dc189963702423c4c50256211a792c4b509c93c8e20784309a47348c1c64f21807e11641c94f1f882210ca78ec3c308613c6e25a8cba8c8f069475346418c8e0f54320417d9e0a05f46814107813a041a23bc4770a293c6628084da9e2f07ec31a85a49e2b1a442ec8f1385fe1aea788c2ff0bbe1b02787c34d050d3c3631787189de70ce47794f0b81a203aa784c55308651dee3db877a9e0f1a3c2ef86ba857f1a6c15f4f058d2a0af2781c30319c31abc1644c9d99c2020c64e46bd8d2a1af2780c6370e821b646804eff8daa1c6a750c1fb1d413bf61a386449df71fbc77cc5cb0e31002e01a800a92d725ac0724881801e007c4404ef785d20a1a77ac6d90e353bce36c85030e3521de1df88769de30c241654eef86121aa416443e187c23bb612886289dd7097c1584ee98d6a02fc18d48638486182413588629dcf172c3dd4ee5848a0fdc030480f8ffe203a3c0c30f0ebe1e0245ec30d035622f2707c1bf1c1d3b8e23c85b705d53a061c08e808a13106c0288867074e051c23485089dc3154c2174edf860e0b1a3e4c4170f9139f61f38e7c9dbb01244b14edb84ee233276cc55d0b712086207882081c7038c28d81b89daf02840a881089dab014443b4ed38b1e15fc3454ed19862021c5be420d85fa08322d3c1f90ab6169a767c60b0dae238c1f14ceb8a7633aa766c3f100660e2a765c3c708b20e42764c27304de03cc3f481b89d8f103c2a288209d8b14d42174ec381e606e2760c55108693afe2c3862c9d7b054c4334ebb876e0e4a410c3bd085d0b560af886681db0bcc41040e581da0b5407246bd85ea1af2637c05318dd3ae6207841108f93ade01f83969d6b1d3c1074eaf841e33dc1604eab8bb21d5249dc38112753aa6028841b074d26ae20c89aa9d4f0c341b94ceb882210ba226c30d089933960be82c086930434084834906450e7e203839e8a33026428c4ce3882a01da66ac6930d79334e28783510e55333e6718ccf19a615b466a4ce399c615c42b98cea99c733942b78ce28b03160402283969cc709443ef4b7581a6064257dcb7515f6398a751c2471b293a8619d89289d3f116c4824e978092101c0394e69876a0ecc6064afb811239a22eac5d515f53a3e1058be0991709246454d038d2a340a746c86d10b934962f38a5495fb010469280c28bab17742f085d516012bee57d85d70bbe2cf257dcafd0ba62bea1d1c47d074612c2745c41308593a1630283ff0efd3a0602888269cff11245184e7d896a0ff44064e7980920e8273bc6e102091ba60b286e9003a01da73ac4c50262019c27b80111c23043470881089cdb10542174e6b8e2e142a733c31104510e7e024839e9cc3154c21a4e4b848a220a4e8c4bb13a120d63d788349c931e340304e3581ea0d9c0dd4e2d871620c42704e1d882a054c03b42358c0e08d270dc545085d385e34886b89c13080c2dd45e38bc61d526d4c6db0a1a3922697c4cb02151b7e1018e168dbb1b7436f83e29987010c6614d0186761c625bacb4916de023c5ba427b84f6057403d4a45826e13d2192c33f064927660d78372919b0144522488d8daa1c6243fc6af0f81208605780e6820b041446647eb8d92155425547df8c1618a237ac6db0e511b9625a888c8daf12fc20e83e28b23241437f84f2857301142c84139875a2ffc372838707962ff45f38821027200e40b3c81717a504e609c8c0100ae0fec5f385c307ca0dec0b388030ff620043db877d1c4a205c5e982b9180e094c717806b002a00ec0888b8b088e386c25d84b5174a300c09486e9063b2ef40438b70857306fc1bd86070ae6090c3bf8e1d03a208cc25d82f103ee084c18e87eb0f79059e5188b8b0076205c7178bd304a634bc603413997ce059c016803700722e2c5e9813913b1059e1f28be707f636a45de84d300ae170c70488030ff61f7c3db877d1c02021c40b88c516e22f4c5c582b9180e094c717806b001a00540888131174a328460184bf083e0f8c71980770c1609cc0b38c091bda24bc15983691b990ae60df83e506f6181c2b982430efe387430f81d10466199415c82b70dae1bd40fb8d0110fd38261f2838d0ad2205c5e98d2f180e094c70a862d18121c146e6c659181536a61bd8549026e207440b806b18ae00b45e982391b9a301a410cbff17fa0e1c1e583ad16aa38d46008d711c5a301c5ff83fb07ca0dec70487fb100a1e5413c8b7114ba302430486590efe302c410836d171636a44b98e4184822f4a704ce2d180e2ffc5188b8b01ee09e45b88a5d181219647048c0a9c7f0d443964e3596aa2ffc71a8d709c77110c54f492b8a8e24aa71ac38707962d547168c071b7e302c5ff827916e2297432c8c089c5b2ffc6b88bff04f22dc452e8e238c9e302270dc77f09ca180c37786289b9b181c697857310061fec3ef877f0c3e12cc6e64817807a205a3edc3d50fb6144c1a8872699ef0a5c3ee495f99ee257a708c349113d)) (q (ReplayFast.packedGroup 6 0x39840ac43a398960ec46144159875a185c5578c2f0d8a106c43380511f9a0ea40ac84730b760bac07986810d0a0d9c3968c350aaa1b3453583a30ede13c43884aaf876a193c6244a1f91be09cc13b8aaf06da15543648ec3143d2c3e20d8f74955f3f7446f82771fee30d43278c508d97237c36584211e1234d446f86cb10fa05640a982771eb6233413d8079155e0db44bd8245161e08741754b0f80660fc41bd86071c422c3c6d28d3b1b3e368c7e4838c961f19845ef4aaf91be1b2c13b887d00f22abc7fe87e905612abe46f8ff70d96091469a8277119a0e1c1e5807910fa05d4144861700660fc41bc8dab071a2c3c402879500c23ff41588b2504520c441828313065e0bb45578b17167a0d7434a80ab0d0d34d646f8a5d0d97237c3658d35082a1d0a69acd351fee3142365cd35186634d4365866118911b2e69a8ff70d96400410f897b18a11b2e69a8ff711be09cc628836d1d861b2c46f8d351fee3b2462850019a6a09147fb803318a20db47108be28fd308743f44ffd86ce1fa269acff711be34d420a8743181534d67fe8d349fff13441f14ffd9fba28863278bfe8d971b2c5104ec986da15547644ffb86da0aba7fbc8df1fee3fe620a8f089fef19945ff4ff583f23ad617f8eb49fe7300c761cd9b02be14fc20f8f5b009e09cc761836714053fc62b988549b5715cc2b68daa87af0fc44b983d712cd11d60ab84749fdf102c3bf4fed81062dc27f5c08316d93fa62b98bde9fcf38942724fdf80320e9a4d3c9a71461237e7ef88df1816197c6024fe58ae615b45ef4fe187a610c27efcfdd04f13d9e25a8c0284f309e45b84eeb80223d9a710c5731c42200c3db877d1f323bac53d4fdd8792398262ec3c118b9237e7ef8fdd11bd3b8e63783a71dc60ea246fc8df180a15b47f382451fc13f8e7f281ba9fc33f642ab803307e20e34402879506da018408881bb1fc61bbc7f04fe79fbe2ffa7f2c0d7036d3f8e30388549fc312943ba4fdf8106237c3308b7a9fbb0eb47ec8bfe9fb7297c0874fd98aae10d27ebc6c9143d1dc644f8c750ee1237e5b888df04f111d623a84170a293f567e986ab0c013f4e30085ff0aba16727e8c0ef15f93bae1038eea9f9f0f44219432188b60c827e6c051074d21be379886e9f971b243004cab8a6a32aa724c1191f7a3922795c5211e553f267e387fa9e970fc4019856d1e9513ee2a4845d09f50c5e36783169f8f100c7b44fc581162f0a7e1c6510cc6378a6d2c5730ada36927e0c6ab0b393efe0468bba9f6f0c0c1754d238ae2348a4dac4bb13693cce7db8bfe92a73ccc4a94fbd88123da2407c4b5101e28c231ec63d0bf520d67dc883513a13eee51888311f713cce006801102a604a479941b380ee0064060830303653ee625d844702361382062c2c301893ede5f38669180d3ed61318609037e26627b7c57104763dba72ec75d1cb93ece1a083709f630d0413f4faf9f4a2ffa42ac3ef071a215430f4fad8c0a10144064fab9f4a2d6a7d4c3450e553e9e2298fa69f4b3e945f345b78b6e0eaa7d3c09f18d111c623889d49f4b02445de4fa39c4200e42b982491005212e28e8bc68fc316bc1d5467d8cfa212c3f04fa18ae6348a7cfc34306dd356e2b9856d1ab5124624886ba9f3b128424d84f2946b00e451a4f9b81ae0baa7ccc607048626c27cbc6610c9e36da7cac65d0cde37a21a3c34704fd092612486071f253d8620f81651ec2043a7c9c77d0f6e29ec14789b09f0f3e1c5e441eb843207aa7c8c0a1021d3e3e2d881c093f712f44fd811293e7048422389f29f1b1b147c5c3b5075e308a7c4c12d020d3e1e0488bf29d3f13dc74f84fa9f0b0f4c27c849309ed328e139807b06860aba0f3c1e719453e0e009895705653d5e0a28f5702813e0671380609eff0f743144a07940e3df6174804f125d3dd6028886702b224ba67dc2510b0e3dd23d0cd670e27049467d410b82a6131409587130216006403a87a09ef701841eb838a80eb09cc0ae80749ef312ec25a8bae8f5328c43d489d09eef0db46054f7594163dd4137827314060d9c11182b29eeb38cc03d82ad009a05746f64f7394620f5c4b94f718a1e14442554f6f837e348a640c1bf19013db609189f29ed718941ee84f29ed312f43bf4c2f875a30bc1d88e81183932ee25a86091975058603b8161125d3d9e44f810c8fa31eec3e8826c9ecb107c0b280769ec704ac0a987131ec3006403b4f5f882a22da7aec3ad1e61297e2678a5e9eb7107c0af807a9eb3005401481e89eaf02740874f55867e227a164c6b305913d4e33f86850b35280e3f48a029ea3037c1754f4f882a39ca7a6c2ad055e0c2c1144f4b87620e327a4c36705653d1e355859a9e2f035c4974d238072348a3bcc0310ef10ad61e382b4936b00dc4da4009847e0022431c3ef10c53a161f48e848b4700e42d1417d85ea05f2783c7451e0d276618189d8948300e452049df84a2277a4b3c03712cd191e1a186469e0b171478b4ef585ea3c1273cc4071cf1171e19c8ef48b4f171c2d34d1587de3452213c2f5084d09ee210827a98d3131c634497387ea25ca3f0c5c70fc13d1601f83928b7f1a942df4f4387aa18a2065c0cb00253c8e1d6843492c70ec44b143bf877e3c8a7a0c5450869150e20885429967103c6594f3f90a6187a79ec51f1cd53cee2a988209e73) (ReplayFast.packedGroup 6 0x19ec37c4a1b8ba6385a1afc343035205c21adc34f14350b461af82d106b5365634a82931a05324e1ac89ef1a0532266498c8884d3301c6ca826895170dfc2be8a8a9f8b30141058bd29f873fa46de483587da20d2533c55514cd0e3e1f8838e874708641d14fbf86fa3f1a334c6691f853eee1f68fba9f3f023c7e24f97811e3efa7cac6691f293db63348f969e0f06847cf4e0f87ea3db2541c37d150526d61f689b493ab14e44ea457f8476383a06dc57f01b5257e04e895e8c1b1a843064ebf84a23afa67cc2ff1e0d259e1f68966882f105c67c47b9806e1ee2374c05b0dd140a637183e29f27104c7844e8b8aa23a2a2c9c3b11f6d118611d8f928087010c07b84610b25275625f8a44931b1404601471f8b4211a438f89d5083a2632813c421201f01e413d8a0294cf0dac53348338a6a403a003c607106620ac3be800700de3e622bbc2591c79148e2bb852283870e3441884e281b7070c2da80da856b184c15a4f7798163ddc51450258266277258bc95b009a09dc6518b16938304cc4e0472192b609dc4668dfd009a0abc1588139043e37b412e87e30e4217a43204dfd92b601e46fe502382522642810c4151dc1407e3448596a03b09543134f6f84160fb47b7501b8c7e208c471501986aa302a80bc3d50c4940561d68ec0a027104c2194f638ff6201c4b14c73808631ca790c3c31e410e9623f83a49d4710547b1424b84963a8a714c1251c5225ca283c7150a0d0e3e019838f00c138de3c48e3698e70f0c63949f387da27ca770c3c31dc104be22e8545098a04bc27a463b8c76080c2274c538e0a314a27dce55026a315478184faa02309dc4bd44518aba11421a3c04f068e01ea762c4111d893ed67278599072d05be26384c907ba107438f87df0c4e18fc380816e9ecf08042b185bc921f08ec7da467d8bbe340a306c2f3015e0b022adc55b0cf910f664c890f18bd036e30685668173036c08180b908793d963328c0a9b9b302c3358dcc9ec338cc1a680769e6f1c143ef4eeb826213142a4881d09ee3cdc7754dcf882a10ca67bc345067e1bb2630c05108360ea262ac13501ee31525eec8071cf10f061e085af0bfd2e861058f6e9443182c36b49c98e5a1daa3cdc04913911a1e311859c8c630f1c63045bb84ee108430586428b17132c7b045378d0e1fe2291c58315150e76000839c8a173d9c60044b79e361e32236c3bb0b150f361e684f6889f15842dd43cd88fe13e21cec08d16b10af667b82bc80032ef46a3800117fe00ec67a82b78c9e301a134c24316a108de1d786c480032ef45ff8001046d099e32a8b96846f19546024001a0162884000850b1c7a2fea000cb8b17fe0ebc1f28a21089e404480580370a4614dc0908529088e3eec0008e2c816b00347174001824228c4400879b096e12cc1e687fb100e200c3be852b088e06fc000823706322e947b08c02800300dc20282670c6a09a41d0839d0002012c05a82b708d914de2278c008a470f945f08bdb04a614a42958e2f1f762f740068f651741113e8058bff089e0f941f48522889f113c5c54523980e373c5fd444f9442402c227806b0a17094c603444fa01628845ff813100b219642858c071816300c1298705152612fc29b8e2f0c5a113c279450b8a462e94202837d13f618c4285444f802a15dc2c1844f1515404640b900aa01f3d9409f438f871e1e3a7b5c64f0caa311a6f5c5470e0a3dac6f58624a01b1c14316450b8296044c25e850aa0172ffc804cd7116a9401e0468bcaa00b0f1c2c28390a007287c60550018d8a2d520b1c0591a0a131409881629ffb14ec219400b87e6002a7fbc2ff041d30d665d882b1e551f9e0178c34856f0adc3f3483d8f5e20f2549c3d5152525b64b681cd12f1376e34787549bb3090c53d4c81990237841d88dd899030ebc1da8dda8f5715a4505450b8f5620e428547c780721f1c640438f8ffe0e3a54dc0d715350a0e34182829fbf0db42a781ba9f9b1c2c34086149b2b09146ca4fc9821e050a22bc5411e3d027e22b809f01853ee65d28119171536561208d949f6f1b146034f8f8092168a3d4c21d042e0baa071c53b1e3d02ce51888011c4a1e6c22387a901323ee40a380e3016537366e68dca9f1737c42ff4f7584a23dd26d5c62d0e0e189c55183c108e63f7c6d54f838e0a153c7b54f75843e161c7c18ebe850f0b841434d7b810601fc6bd4f4180fe2f2213ccb7104f23f7478bc07f17790a1e16f82869d931a8c3864273810609ca735c5351e3d2abe5578bbd04f238ee7ee8c049c433f745e54dab9c0638ea6d2c40d097a053c7354d35868a1912365c2710d9530d608f80608d9709d417546c587e200cc36586c51a6a15b41c688050f2a0914030807f186a367c5b84d359a6a3012366c04d06861b326d1cf1700ed367e20a8a6a9a6b34d47a786ca9a77048c08f8b929a6b2abc3624c3582463002617c4130c892cf61e48f40964b10545358c00962f37b41564aaf80fe2dc2535c5450865287e1e48ec091bf0f24675476f87923812366cfb703dd08d60df82348d972ffc04686c582b22ef21d1c04f1f1d09ce03f8bc282b3237c0ac88cd0d960eb47fb82731f161b147ec83a284e73f7446f8159119a1b2c7fb861700ba09cc1b682b1043e0db412e82ae84e730d41d78c2882b3287c46f827304ee09bc36583ad1fee))) (q (q (ReplayFast.packedGroup 6 0x3fc2003c09500e200ec03381111a1e231467a88171c8a001a0e2c67f0d0a167206ec029038a1a2434285651ffd001e50f8e7307f2104c20a8c0b01ba001c3268c06800f301c6018d451b2e372466f83f3000e3caa06ecd6d02d633041358ac10c9a34e204ac0711a1e391404a80dd0d9239cc46f83c90826105421a8e9b0946302c0b5874115662bb40ca8e9881bb00ec71782a3054a037204ac03b1c5e0a8c152809501bb0f2406e41778d261d5206ec3bf1c0a1804565855d0bfd0256038803b1c5e0a941518af9102e0a240538eef162a0254218841100e200ec71782a505462be40538289102e3bbc58a80950862105421a8e051a1e39140b58adf143e3a6c59d84a309122aac0bb8b26812b0bc42e185f10bd62cc459b869f1d5d01c601d8d0f1c5e231467a88171c8a1c3c22b80950f46037450f806d02d622ac38782391c9e01c411684a508660fe4209840f0b7215843ae82a90eca0d6c5818b448ac32b6c0378b0a894b1d9c3b184a4845b1c3c4558e4f00e2168432085a10e1e22ac7278071047208b43ae87670eca10cc1fc840f06b617143fa435b80da05ac5698bde845b393c036816b051208b42e28bdf06b61296586806f15b90d6e036816b0e1e1cbc21187590ec610cc21a88a7104212941fc86d315522b440cb8ac315ad08b6584806f15b101c63978e5104720a2421182a50546218c1ad80710ac21d8c777843307f2103c116806d02d62f7c5638ad08ac32ce458d822d0ac1218e39784230c5e104c21987630eb62ce458d8af7165e1b6419c85d7110d01c6036816b1c122cd457a8b2d15b61d8c2eb8ac300e210cc5ef840f15a1037601d8cf5118a22ac3d180950e1e115c7178d0f102e037415282a3156e393c43188c11c122cd457a8b2d0ec6175c219841519b92306209827704e210cc46085bd0ec62cd2431ce4f051208b4431827719b9218e387872f1ca2108c1ad8cdd082a10cc3b18b39163615863198ac8845b17342e28af281bb1e8c04a88c5007633d455b803b19ea2314455870f08ae343c40b8e451c9e037443188c1045a404c2dc422d8ece1d6c158813d045a15846174863902e00ec67a88c50e1e3914687845701ba218c320c4130c821d6c21948c1881e3ca42198ccf0ece1d8c59740dd882a01ec4a3843301ba1d9c55d816c90c7205c462803b19ea393c38784571c5e343c722816b19ba218c6398cce90c71fd43ac87650ec62ccc5848ad9165218dc0c38cca8feb2cbc5a282a90b9a2c023d1c095118a00ec67a870f08ae38bc68788171c8a108c02b8ac51c9e2b3c3fa87111f6a1a0c34686810d5e134430a8af10b72218c3d188c1199e337455682a90b922cb2460c4151182251a3d1c6b7054a0d6c3d148639c9e1c3c397828900da05ac55f82a505462b84556894f1b0635cc4318bde957f01b40b58e4f15aa2afc5ef8d831b0a218c6b94af1870240ea55fcad5157e372a570c2a505462ab45ef8ac795862ae456c81cd158d2afe3878ad515862afc3ae8abd0c6a2b6a56acaad055217242e98b2c8feb2b3c40b88c5007633d45628e4f0e1e115c71782391a1e391434286db0fea0a943b382a908660fe420a840f02d616e45568bdf19ba2b4e5688abf9586372c1358abe958705340a48d50957f2b0c3198abe95a3360c6bf8d371b0a35dc303814f037e1e6e135879a8feb1b6c462803b19ea1adc3fa4acf918a00ec67a870f159b104c421494f929e1be42ef85d315e51be637c86ba955b177c2e485d315fd2aa65568aa91c7240c2565cf8b05612b2619c86d9110d025604a8ac5918a00ec67a8ab7943e1c3a04ac0950d6e0d4c462803b19ea1c3c55b87110db61e8a55bc0950d6e0d4c462803b19ea1c3c40b867f156e3c7c219877308261cb41ad8abb85ca0b7c11482b0956f00ec67a88c50aa21c3a29bcd571aba15c46ba4095918a00ec67a870f1a1e38bc72280a7012a1c4456987631e3e10cc20a8af1014e391401d8e2f1a1e39444628cf50e1e1cbc38886850da61b6c3b18f1f086a10cc2098415081e205c81c853702d63bbc1448423159a2b1456483390d9216e456585c5206d14de0b5828915e22adc29b869f0d4212645704ab785de0a245688acf15aa1a7c0cd833306ba1fcc3f781a70b960b0438c81cd0c6e2adc1518aba95e3061474c4ad38db60d4c462803b19ea1fd638787a38aa21dca3ccc7990f45150620a816a812b394438786830d1a19fc35586a30d5e2c645898b21012a066c2a88b1e812b0bbc1a9870f0e5e0a24211805d163a229c591854106660d743f987f5034e1e641608095039a01b4578816b05462b4c0378b04963b1d6c78f8433163e104c20a872d06b638fc1738b0515a63ae40378cc716392c6658c870e998f14046634d399a72053c6c0503b881e0f8a6abc56d0ade355a58cc6ab0d5a3adc35786a30d1a1cbc40b8289180e14dc2a884331632104c20a819b198235546b188631ad914de17785369ad3140c6b450398e221a1472783c50b3917b62f6813ca06f18cc4435035910e40ce3178df0a06318dc443c7190cee217c44345638402158c0e24eaf839a07e4757502f85ca0b7c112502d8c16107453f502b8c8a18fc7f4c2030b793f1e1a1837088eb14fc26584749c2f0f0c675400b8092002a670c84d10b91be67468676851b07dc1468212860b0c1467046f78dee) (ReplayFast.packedGroup 6 0x92c64445db829e20d219bc3370bb5216e14f8be690af239c474802a906718dc6804819969e3e7c7cb8d5e8feb177c78947c78c4a301a3d6c7c70f5a2f9a3e3cbff0f8e1f960448be68f8f32dc08d8cbe8f6302045f347ad96ee0224615417f97ce05fc5ff47a384fa31f413f46f1875617ec1e545b7834a0d0c0b6405580aa10642db46e58de235ec37246f1999235ec64244f587b213d221ec43d12021bc23cdc1f71d691d3e0fb8ff705fe1a4c3a744db8a0a136a3cccbff041308245aa477b980e3d945ff46e98ad2174c3744721994e021c62c46e992c2175c54246e5810e3292320cb611af62dea027c04f19c50c9637083248bab0fcc1fb8c9e885f10bc57d42c983ce0b222cbc03d00cd113e25a851d089d15960df877b14f5139e1f984e68ac30eb467544a58de61b92227c12507d600bc1d784471c5910961de8cea882f00f440e43f990461bd2182c3f107190ad65578c9a850b182c03c82770b76349403d86451bf2189211bcbfb17fe08dc7349000846f36f46e28237193508ce0ed830483a71a442e986ba82c70dec1f68cba820707f414240a980b2108470f400580b202a46038cf504a6003400a803f12b62fec604837b0c12040c5ff83f907ca0014259816303a600045fe841b10ce23347548c611ec20f8c1378f51089e088c159830f0c02160c2398aa283a7040c5ff83f90152301c67a803f17f60dec006895b181218241f280051ba6366c285416382062ffc1fc80a9180e33d401f8bfb06f600344ad8c090c120f9400282890272058c6e982d50a15058e08180a9180e0a2409c88cd04de106c5ff83f919ea00fc5fd837b001a256c604860907ca001401d8b8b04a601ac00a8bbd02c6142c374813e82c7106c604860906f601640b18ba513f6105c60141038152301c67a803f17f600ec5c5825300d6003420a8433086201dc0d183ad177a20cc601852b164902a60818817082a06745e98bfb048615cc1f780a917fa0144466895b04be30243e381bd875a10c2081c6070c2e0a2402c8bff07f20fa40de8bfd06fa02a40028bfb09660dfc01f84b902720e541c98bd30d62040c252825f04660004604842103a60f8c3088596846724647ad850a83a70dfc02c8421056a0f8a081c7cb0ffe040a0decbff00a2256c711419d882a3c72054c37d037a200c3fd88010f6e1df43d88233000e205c20a8b8b17a600d40df82430ae63e646ec81d304be081c4a3807b056210cc0068047028e0d4c0d4851b00ce1ddc5de811101520672119c1bd10061df41f78bff075e205c5e981bf04863e847cc864f040e097c6048665056237f460541bd837a2ffc79a8166837b0fbc40b841517a629047398c04800b1dfc3fd8bff000a059c081cbfd0206301c5ff82891e6a2fec3278c090cca198460587211809040e5ff8cf5001a00ec01f895b17162fec60483af000228c46e98c00800b0f3c3d687e50efa1dfc3fd880d107201641c080510836219c466825f094a2fec0028239102e2f4c1218c0719ea00ec5c58103075a3a0460184250a11040e01c8a31146a0e2c1c68c01180a11142b48daa800b051c4d8823317a600140de89dd007a00ac088810302022e92252ce3d097208e44d88bd287f30ffc1fd8c091db62ff21dfc3c51c0905fe0448b70829713bc3874073877a3812003c007007638bc11c8d0f118a33d440b8e45180e052c6aa8d671a5a181c0df83f309761bcc6058457180605fc1df83f9082610542078d6d19823594541804904d61e5c03943bf9ace1bcc4218c0a82ff051c74c841500f6219c12f8d6506fa100c4cc414b918a05fc01d8e2f0472343c0038cf5180e15942b08dc70c0e205c6c981bf077e370c73988df07f2104c20a8c031b92336c0a5879a82ff00ec4628d0f000e33d460385650ac205fc40b8e450de6302c22b8c030296148450f8c730aa20de4252456f878a384a2b0cd430ac235022b2c03b19ea301c0038d0f118a15946a086f318161544219864b082635122b2c5c302fe00ec67a8c07000e343c46288171c8a31cc1bc8c010de6302c22b8c03029614842a884a48a6f3c9c3fd44a5894a2b8a0bfc03b19ea301c40b85370ada05fa29bc03b19ea301c00388c5102e14dc1c385731f86364c2b0c6f3200514de01d8cf5180e001c462881718e6216c50f8fc282ff15bc6398d9080e30b8c1738372800f05fc0388007007633d440b8c730a6d15062a08b2b030a2b9a2a0c19b030e2b7a29bcc17182a15bc5ea435b8a6e35ca0bfc17f00e200ec03381111c5e08e468788c519ea31cc6038d3f1b76181c25d83f310320fcc79584e31806146c78f422d8d121a14268417f800e00ec67a881702fe31cc1bc417f80e200ec03381111c5e08e468788c519ea39146038d671a5a358c30383f309763adc30f84451fce215a038ce4500e22ef2049c3871ab614dc6c14071800e00ec67a8817070e0de40388d0f1c8a029c116835b167e05fc0498aea82ff061c0bf8b4309422ac2049c28900ba024c252c4331e3e1502049c4230a76127c24384a102d62d1c5a08ab100da0c0406880e90f32024a1adc007007633d440b835a845b001c01d8cf5102e0e1c1bc80711a1e3914116835b9fca2f842b88c46845b0eb47178e1319d605ac5758185030e05fc5988b4315620a9415484a3162217540378cdc800f237c00340958072)) (q (ReplayFast.packedGroup 6 0xe141bf8dd89bfb1d5c53c4dd98d4a16724f2c18513c921e61ec8029003a0f44013851501c23a541758ded10f1371e1668a789b8b12540614dc39816005401380c1019206c424e8ce09b7b0f447398798991300a400a86ab191136ee4ad87989a6b0f6c1e883411a6936ae1528e2f0f31365e46f8fa892f318644bc4d95802a019a6c9c74512f9364671987988fb3143c3ec4d89802a009c0608497019131f61e889959f9e127c218473186ea302c00a8067103a136438787308e6b0f6c1c283d107023544321873506e51d1e4b28a33151226544e946e98dd231f239ac2e10b791cc639a874714fa1cc453c47478e761d1c5524735953a2a8439a8a74956700741e88ab28d37033c34d42d38e722a1210ac9cf0e72275a108c21505a608424b6c96d0392072c4e34d85942a302c1c08cc109521d2c5068a05073612245004d8387b60e1401183d10dc223bc7644d818542262a6bfc3db07a2190c2f486249af72bec7e783751816005401381b109b2030421e89070e7223fa6bbc53f0de935766ae89649aeb20fc4fc4d65869e318a6aec74512c1356e1c28381141a04f44a24d579522174c5404d5187b60e141e88381166d353e18583709a8b1b6c44c4d438d4a166a6a0c3cb129134fe2df81e89a732a4439c8a989a6f26943a289a89a5f0f6c31482a519812a7e1c2837f07063d642cd8a9e9a5b28bc2ef89489a370dfc5fd4cf787b60f641878cf706e5338e00e83d1054a38ca670ccdb14ea1d1453c4cdd87b2009c0cf8fc899b71d2c3a88a9c999f288c3a58a329997261439c897c998b33143a087531541332639c89ac998f1d043a68aa4998b286439c8a109983330450a8745142133063a9874d153932de3a98a74994b334c03b437786160dda64fc8fb073623c2648c5c3070a0dfc64f895d0bae177c5408c911521327e1c2837f0b9217342e289611922256264cc5c90b9a2582648c6a51669322e0ff85c099131abc0f74c85802a33d41ba4c7d92b2177c5424c7b87b6161c80e4c6b85fe124218bc0f3062d31a627e847c98bf1a4c35c4c3d88b20ee41c84c2f80b6131462d4ba982ae34ba1a4cba906912f5627980bf09ed298e07b845d026a298a391c7231a4d2ea60518ed282a305447c84b478b0e326a5a2c04912c52d0e61e8b7712b62fba239cb1314aa18fa221c00d002211cc22183d3074d2d063b28814967f0c846344a979bfe2a5c5d44b3b96c2194c5b34b3985662bea59bc2e50b7a208a4b5c2f912d60d7259ac59b04a21652282c3110a09251e36d86a30eb21c2a480c901128e324219dc33b052a40c24bfc4f112fd074e17a81d2857f02bc15f4b338dc21c4253dc2451af91e863d08d3b14f632623d0c7a118f1124624882149663179c76c4b2f85fa1a442ec86be81d7065c075437786820a9c1bb469b85e602ac34d8e90903f207c3d380e4844b0a9c112420d81ca3ac41064b2d830e01bc6624b2b8e9a0a741ac4b2981a203b2168c18f05a124563118914964f06540724b2589e21662148c291065e0d72591c30b05520dc244ac1ab11292c8618582a906dd2c7e181836e963b0d04152836e93df0b4c16b835d13de3c5258dc2fb06ba27bc0e94b198c6a3c146708676962f31bc1d5407d98f601f215fc2f3057d2c5605880ad1141234e46988dd039a23e2589c63f0406191253dc12118bd08067b385bd070a00aa0e0c2eb0f52070410081e891d3182c31f45b781ae16da41bc03914f5092e474824b106e323a474c24b11d12c461ef80a88a0b07f42824b0d89861b7427c4b0b814e3ee2584c3d308652c1669f8b0382b2301a2c4c5891d95159e26084c30b120e4423183d307ba24142d6856700360ea222ac90508aa22bc53f4b0185c60b7c0b84aff81ae0d446fb4a63920a027c53184f887bf13041ef83d30a452be668d902c95ef0bd46ca47018df61c0444c4af5893e27e247ed02f11f92bce35782ca90771b7441d4af185ca0b7c11541c387da18a431386ef0ad2070a53dc57114f50a3e0fb828f1fed2bb63488eaa95d702ec76f4a73868605c226fc4b50812137a4fbc0db14e61a2a417c44706f61384415882f0efe1ffc30189f712cd2ba625a8fee95cf132c0844ae19a9e28e256fc75f0e4d089618581fd04492b764738b52898f104426383e284ff3d8413f4adb8786248256ac3b912412b4e7b0816c8bf3077c2fc4ad188422c5a567c3b10d891b361f885a2850b104c6e78e1304ee233414243a384ee0e8c210821f12b601ec158800d00361b32026ce33009a0ab465187a8956b0a7c1508ab48317062c35e4acb8eb21bd2444c76703c5205618786d08a0b0d347cd44db8c1a3964076433d8a0a0cf426d8eff102a2222564c6a91de12b1e15483748653034421c80af08de0ca40744a93952607ca562c3ad1c092b0e1298a0a958312642498774957f051c7254abb8aa62ade1e18434956706a403b47178e2e14945744ab19f7e1e324d5c7c510ea3c4a3f6c7f310da1b02005c37d080e002a21dc7ed001a0eec4d5861307260e5421d8588955b190c3934aab9e8610ca554cbef16a604945c44a418dda22624fdcfd306f126c61bf86290b39253e0fc8212928f046c63548e999163222443c88717dd239e7cb8f9f17d923060e58bde91572f1403f8b76910f2f140458b5c90c736347f28d88906b0f7c1ec802a8497) (ReplayFast.packedGroup 6 0x276463a837313a627c41878231153a30c45ec86950bc60252237c0ad06be26a400e895b035a0a7450a8d1b181619942148fb708de36540d78ed1179511be62c872100de321c225c1a912610d7e056829d142a346c6058015054a38bc5ff86650852072e7db8b62835b02b414e8a1518160f6c00a8a7919b606b415382a5130218a47178fcf0856072c352835f0be220521afc37f070228cc72d8e56839726044b28029002a2a240f6861b0396369a0d6c289181602b453c8cdb07b60f4432182ed070212a431289a91f9e06b2176c385070217b20d6c0ad08560e042548a89053a28541878d1b06a62a941a2896503ee175c0d685eb0b6228cc1758389019a293c24e88c7032e3aca0d6cd1b005200540cc8de103de3f92056cc0b035a02b467040d1815e291a065c1cd151902b623b846f181606b428a8d3701960d4c225834509da02b41ed83d107020344312837305c234943218a910c6a3022068c289181606b428a8d3709da0d4c225848714c2032c1a280ad002a0d7c7178373158e3a9c1768d5d118631d40fb80d113da0cd460389290cbe20a21afc4ed075a346c00e851507a238cc7db81ad181634dc1a9844b01960f6c1c2838109ee170c32f865318b232c40378643125a16f428782e906bd13de27683ad1a36007428a83d11c663edc0d68c0b06a6112c06583db09ee1bcc32686190cca2a142b586430bce326a2b5cfa9195214d46564515835a302c1a9844b01960e1400a801d07a20e046f98a9108de0a9c1528d2f1932364c717861d09ee256c65244f9803a0f441868da289ef2abc5b144ed88ee06b451783d10f0911de3a28c0a88df032c056837488971d1455041ad835a1254065830f015a0d4c68d8cf706e60d1444c86a504d3127c74c425d92da256449e81cf126d06b6065830f015a0d4c60586c70d4d064e7178d9081970a746058e911c720a7406589b315ea0a742448a01092a27f468d8389141216fc6c2894509460bc419488a88197032c71c40ff86fe0e0c05f84ed0d69032e14e8d1b18160e040cc85c30e96281424a84890946127c4fe8a01115227e41c4843901a228242df84a91b0a2514506846f05fa07e4412856b052e16a432d8212815b0a7460580cb1d220a7406580ff091228040568549003a0f440d18077035a125468d8c0b07b600540138381032604cc06381991dde127c2a98afb13f2277c27b4193892a27f40d688a90d3205d456489b305e62ca43cf8a59032502b6065829d01fe12544fe8699091228040ba88e509ba128c47289fd087222a4056881f0895032e07f83d9019612540d784f9035e009c00a81b10186019c1ec81a9021210f456488dd11da223c102c0af1715032e1a983d907060f441c080cb05ce0d141a18a7d126a145c23e898d14d1032e06580ff061e0dc2065c0ff061e0d4c68d8c0b07b20dfc00a83d107020d8435380cb1b2a04dc67a81ab03423f3c27b8ccf0796123428a40cb98160d4c353836101fe0c3c1348adf0e5619fc40a8d9702b637b417580cb08ee20541878d1b18160f640148015003a0e04152825d040a12a42f581ef199e0b2c5ea84f688ef0f6c014801d070218a431282a5095208120adc3d907a2056c23b426981fe0f6c1e8838104d20a9432184a90c4a03fc1c083db07a209a41528643095200a4154830f07b2005412e81ef0d520b2c5ea887884d303fc18780cb819609a243ccd1b18160f6c014801507a20e0415282a90c863f3c12e84a909ee07bc66785eb03311a9e3a58a7c81970f6c31480ff1a36302c1ec8029070234fc0cc86a90596087c7ee80cb17aa17c466784f7980e2ffc37983af183d09a61ed862906c203fc187835307b20f440138eef04d231d427b81ab0342043c46a86a70906205428ac51510f23ea246ac3d9002a009c4c244f786a60f6c31480ff1dde09a463a83d909ee370c46a4985818e13cc0a1426984d2261246ac3d9004e0434134843d11a903fe605874501fd1bb626984668d37154c57d40ff86a60a745088aa1068a1a6c1818371053a284460586ed053a28441a98aa118160dfc47f8d9519c206a455987d9125a37d44f680ff197e31b40378b051a5e34da376c1af19c11a6e4e7829d1422302c34d8ce086a7302c1a986ec8d3705d40d481b1035e24b4461869b11fd1d361ed83d9067e2902399c29705191bb639c873315390d4e38a8c0b06a631c424a8cc10dda331c4e98d1b0702122424f84a314ca28cc463838905e62a24254874d15291bb624a86ec998f1ccc6054cc18e66293a638c7330e7e29e23a6c39b06511bb61ed83d9002a009c25186a911321bb419f89d91cb10d4e14e8c0b0e66285214ecc0b053a1c54663429d86a6302c660874d154a302c1c2838307023a6c2df86a5095225944bb8a951bfa0bdc14e81f913e2173424484a3065a299446380d118e13a6e3a68d1b18162a246fe849f14660e2424a8a4e8e9b1d346054e99946e2a341c48a529d2b0e2453646b58d6a119a58ac9c3016228fa055cb15137602ac4584e4b8eae392a6e2c015004e128c6e24e918e962812740c6a31a8937f63a68dfc9cb3030c5644e5192b605aa3ecc3d9004e04343ec81089c9f0e141bf8f388eaf1d5c3a08a7c9a7f00a400a8d3f03e132de3ab8cb69c971cfc50c4e399982302a70fc38506fe07240e589d3151237fe359859c9bb3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f219ec09503020cdc0bb80ad01760db400a813b027e205c67a848a81770a241bf83d11ce613e406880ad0d920d8c1b683690b86005405380bd01e202ec3cc88c91c86205c67a8e2f02d207d4152833d1f9627ec163868d0bc629d44d2892d08522cb219ec3ad067903f607e813f01ae3e42245c6c907b20dfc6418f9d08b627ec7e5433d870203f40538139058f02b43978a2f15ee26da068c28906fe0f4473980ad0d920db42e18385002a0e043b0853d01a2128424584971f9617fc16b84f90b8217543cc81f5102e33d44fd868d015a1cbc6ed85a714c2292c19e892c81a302b43b083d11ce61b241b683690b860a242ec82d7015a1b242e18385070203445508ddb03ea07e42e08a9881a30bf405686c90b86034416342d787b6005400e83d112b636ac32242c7870a0e0416385c11be207d44d282131dce1f5a163ca9101d318cc60440d18daa0bf405686c90b861cbc1c283810d1e33e42488ddb10d221cc0e381f505ae0b6c0fc85cb1ce21c64074862f014e23dc2e082c7092603444e545d9815a0db43978289070a00541c088c3119633e443488710b96217c3eb889d054a38bc44d87990c3a09dc3398df10c6622fa2ebc89d1be222fa2eac0d714e5169e3aa8aa08b4b18d454c459f838e185c2ce41778b3e060404a80ad07020e14158876d1be617fc3ba83370b860e041c28df30512124c63a85a5142228344fe81f902ed169617b85a70fe6169416b832d1bb627b22d3c86d0f7e33e410981f91521169617b8b2a8b3f025405686c90301143e36480ac8a1b0c240564337812a0a240568381061204e45ff842912910cd630c8de48303060404a80ad041b0c240e5c37f070220fc6a04181812a02b4397828907b60e141bf83810396071c1068617030218942cd82030d1a0c2441f83cb145e0bfc7898871052e217c339862f0b72253c515420d8396071c04a8181015a0c241bf81c706f20e0441f83cb144e186462341ed86120f2a0e5c3db0052005410681cb03da07a43148e4e8397025405681cb061315447e741cb841a094440b837f070208dc1bf8381182e32040e5420d97be06062eb83db06fe06041068379192218a2106c5cd1501080e1c2837f1a85060604a80ad07b60e141bf801507a20e042de85b9040601e4322897b05621d843af8fcf0dd20de467a8798812b25940c08a89041a0c24448820d03022a2404a8a9d066a2592184c20d03022a2404a8a9d12ca0c2419ac1cd1dde274a184c3d11ce6083404a8a9d0612127c53c842b17b10c26106837f07a20e045198bd7086239ba16ec5c3042108360c08095153a25940148015038e07bc0f683090d520b2c16e80a705121b2414e8a15054a16c41b989a902ea03dc0fb820d118d0b7604a8a9d0052060400a81ef06121aa40f682cb102e071c5448965070a0e040cc8c7d0bae0cd450a82b105ba3fa454a43358ed20db46718a790dca10ac67442dd83f2029c14482f7041e1eec3e188491ce2169c2d28b27118e03dc00087988303025454e83db070a0dfc3528181166a08c631485948303060440b8095153a0f6c1bf801d07a20e042f889df0bca10c45198a95085230746078c31073608c453286cf00ee037c4974181812a2a74352838506fe0f442cd85f108623ab4519409592ca0a2417f85d5012a1cbc0c089a903ee0ac415685df06d234344e9859f0cf9060604a896505fe1adc14483850702177c0c082a50eda37cc54a81f90b3e25942ef872f05fe1b020c0c9650bbe025439785d505fe0a241ed8385130218a416e818113621a342484181812a0acc4b283db0c52260416e8d33002a38bc2ef872f05fe1adc1448f5903021dac19a8a4f0d26124219ac49701fe231c512890283031d847e78dc6812b17544b282ff0d6e0a241c28383003a0e04605829d06a628545528345012a0a946f98ce11a5e260454a85df03f20b747fb87bb0f8a060443a83351eb21acc4ec868b12ee240c3ec86d313e20cdc49881a90a1e3944669433587b60e144d8868d0d7d0b760e38e1e812b26a41a98aa5012a1b9c4f88335053a28541a2872b12ca07dc60582ff0d6e3384669850d0bbe24c453280d30e660b722eac96505122a242ea89a903ee2bb22eac9651512176435b8289070a0e042ea872f1e2a21c442f85ed03ea07e454a85c11be618bc3b68673054a186c4c045ed9512259435b85d90baa1cbc78a8871052e0bfc14482128bab2a244b28385005200541c0829d06a6285455282a51be617ec4c081ed118116fe1ee87da8b630d143a645a98a36392a188c31115fd131e1c184c6851f177c14744a587e612920adc53f02b50c1601983048ad70fbc2ea414b8ece052a28ac6a3168113de1a28e5c815b1bbc05640b3823602ca276c3d31e1106ce1f689a681eb03d40d9449d805e392223bc2430f7111be1f68e2c86bf0fd4714428d87e621ba0d6c37d1f590256056828907a20254218896507b626a432181f7035a17ac2f38a9d15da2a220d6c0ad053a285404a8f930e6902560568965053a285431783db06fe0f441c080950c2e18a431282a51352190c2548a9d05fe177c0d684291466179c1e541ad851219d442e87bf051902562378c31035a02b41af89a91a360ab42378095003a256c118c79902b22d6a04ac239015a25940fb8289053a28541a98aa5068a346c6ca8817035e) (ReplayFast.packedGroup 6 0x1e041bf8381107e17e4112426b81760f441ed826b03fa02541c283810c7e16f419a85e90862112e3128f3283db09ac05d81fd012a0f6c1e8844b03da18fc19a8a3306ef10a45f641ed87020e1405d8df3152a0d3c225809507a209ac0fe85b103da0ddc1858a0304f916c6317838507061cbc38e868b0d1a1b0c54e85c90d7221c442f86730c2e3cca225c3d107b609ac05d81fd1f9e10c419a8823090e0c241634335870a0e042f642c783fa007401381ed06ee0c2c0d881a91cf509ae04a80bb070a0e046f88a9504d618cc6b28aa484d702ec0fe809504d60a847d88a1484d702545fb40bb812a0f6c1e885d50c8a19d405d872f058e060413589a9152a2a2455282950c6e171458c8db7085217dc519426b87b60b1c0c0862507a217543228675012a09ac2f18335153226b431c8a8c866b02541e883db0baa191433a82c70302189413585e3066a02ec31b8db90c32112c1848db2889710a47b685f7144d0cd64d0899d0c6617ca135c3db0c4a02ec1e88645003a38cc04a87691f9e112c135899b13422674319842b0669112e1e883db0c8a29f433e89ac858f175405d83d107b6191433a801d1c6602543b6876b0b62189422582c7153226b454682950c7318d42f942c78e5e0f4400e8e33058e26844ce85550c6618646768db9010a361a163c6d5058e2a0414a86370be718646dc42c7858e22144268639052a3c1466c8a8500de1724493833b0352021c6b0444b81761cbc1e883db0c8a26a454a8a89154a0a5431985c516323364043806f089635822d8c3d107b617543228675003a38cc04a876b0b6226a454a85f3153916c62ea876b0e5e0f441ed86450cea0254338832b0b621acc34c868e8d4f01bc66c4699852a2f9a347c9ad134a26844c38633111a172439e8d028ce30c2c2aa836e8c8333646b0807f192917ce14a83d10c6a17246db8cd90bea01bc2188db30852021c48d81a91ac106062f9818084c734f46d98cd71b5a053c131890c8bab02541ed838507a20e042ea80ad0e5e19043b0875f1f9e1a3c31786430e3a07fc2de85c30bde17a46bf86970d320a544d2899d0c32286c74686708d3302b43978385070619dc6d8868b10ba1864346886d0d722a1234bc4290856288a347c5d5015a19043b08fcf0d1e0b344cd468f8cea09ae7e7868e84c709ac1318cd68d1f0f4400e8e33012a005414a867d14e218d46d98cd90106021c0378c951ac224940d080668cfb0a542158db304d6335a33ac3850702322a320c5e30b4d18760ff85ed8bde16f22f1c2951b01176614a89968bab26a414a85a7812a2f9a19bc2e3066d155e502899b13ca249227cc2f519ca1af2245c3830702037c23e435387b2009c0878f0702190cde174822a85db005444a8066858f18e4680429d853a06540cb8a04853b22a40cd88b884ff00741e8834306823d8449a8b2d135908c613f8280843738cc7b08c6283db0a740568a14817702b41a98aa4812b02541c283810176170c09e8d1b0436170c10f81ed0b9228bc0e28a9c843f0f441c0821e8437346c1c08385012a02ec2e1813d07a2060410d821f875a10c47c6421b8b8607b42e28a27038a2a220f6ca95145607160b080ac83030f6c1c2837f04061a940ef823082c30dfc1c081ec8177346c04a80bb038a060415182a9180a086c10f828902c20f6c1e88a89142a26a42b982c70c862a5431a8be282c302ec0e28181180a025410f82a905460a240b0857317a50586056872f07b61894504899d065e1b24542816105f637ba163c29d0e5e0e141c082ed0b8217bc54e862f14661a4417d826f88521be20e2c3db01761f1a0c0c18112f226020c0c61d0c362a220bbc5571f9d02ee04a83db070a0dfc1e8838101761cbc14e80ad06a6285455282a9054e0d143148177027a1654321867f0e4d05de1ed837f07a2087c2f481c51559034617d8c928177302c04a838506fe005400e83d101760c240c0821f0be617a42fa80fd01a238cc6de8cf51c5e16743468177085230c2068c09507b60a8c31480d083030f6c0c08629188d0606184809506fe005400e83d103be0aa4151837904061dd47198cf50aaa19020bbca2f14560a2415482a313f2263c17d86350d763a3433940bb9816185c04a837f07020c2405d82a301a20f2c41f8a330c3a25ba068c015012a0a8c71782a706fe087c2f980fd038a1db43ba8dbd069e14f413b872c81770c2430b8095002a00741e88e3301a217d407e8dbd1c5e02ec756898e81fb0db451440d187a20074719837f06f2205c0ef8ffb0c8102ee1e8801d1c66185c04a83db07b20e141bf8015004e077c15483790b3a07146ec876d14521dd42f485f51ce61acc2a3853d0c861e6450b8e3f00ce043c09f80a7017628544f2893081773ab41634095851200541e88095015a06042e1833702ee0da41b683630d9239cc06880bb01fa04ec40b8cf51c5e0a940b0826f059a22e2137c26f0eaa29d419ec42b05b7065c5e1426f85fa0b6c0fb899b134a065c4274161870a0dfc34686970d1e1674542413b803a0f443cc8e3300ee09bc0b08f5102761ff40a040fd851202b41b6801d07a20e046ca87991c6609dc137813911ed02ee0c08095015a05dc1e88e7306da005427c879900ce00540c083d11ce60254056817706da1b2419b80d10ed613e43cc836907b202ec19e8d0518ea)) (q (ReplayFast.packedGroup 6 0x32a2081c0e91f9e025416683d107b61a8c6a287650a2a040c31f838507061a2c3698a7d14e218cc09e85f10d2e30ca09eca710a2a081c2fe8a6d091a1a742ad843914ad040e68d8c0b088a0e0425485eb1d321cfc74a8a2281d302541ed8385002a00741e8838102061cbc0c9830b01d234d40f282a9054e256c71786450c8637dc37a813d0bde10c40ad879883cb34d46a740e98e5e025427b867501d207941018cc904361cbc07481e50d6e025427b8015045e38bc3988b2304aa40ba117c3d1003a097c71986b7012a13dc185872f07b60e14011822f199608cc591825b067e23bc1a98d7a84c73f3c57d422f8516336464a86411eaa01bc02f822f1226068447041e58d6e025427b82a9054e332c7aa8cc9045e1ce44fa40e9812a0794153867509ee098c4d680e91341098e33a84f71812086e31b85a484070d0463141e58cea025427b830b002a00741e88fb306e20dd4719834303ca1c2463e902f15f6207463d870e83cb2a4455089a5125a18cc14a86a683bf0f4421741938206064c4b481df12aa02543a88e8112c1077e04a819312d20d14081872f0dea14ec04a819312d237e44858da912a2034c1a281030e5e1bd427e81df0396170c250849f112e2584180819083bf02540c98969068a040c39786f50db6346c4a483890a66228c4ac41938206346c04a83810e7e255439c89610a2a31f4244849f12a225242148389183a25641cd85e512b9040e04a8c0b0eba1d9c3b282030b86040c4b4895512c210ac62f88731082064c0ba8531034b0794281890a8327025460587670406040c4aa85c308561d744b48fcf07b60f440c9863f12ba18cc619419398161d9c4aa876512c2317c438885f08561d744b483850702064c14486770c5e18dc6f889388327302c3b3895508561d744b483850702064c6f889390a1a18dc6d9419398161d9c4aa876512c2317c438885f08561d7422283db002a0f44013862f1a6a191433b8299126e2c7458f830d0baa225c0638197015e33fa081c09518161d9c3b2875d07b60f441858193020607fc33a85ef1a6a19141b7801d07a209f403b8d9b034a122c25741039816064c18580950ece3f3c3b2875d088a0f6c1ec801507a218fc10d817506ca098c0818afb00ce38bc1768f070466145c12c84450b860e0c1c081c703be12ac23e80cd04fe273c26d88c284ff317c434884904fe271c4e58f05130d09fe17a84db113a232c75088be84c70f4400e80771b36069424587ea84370254605875d07a20f6c31f81930436098a12cc70104b1086e00e83d10435098e04a8c0b0eba0f441ed863f03260c2c3b38fcf0eca11141ec801507060e043cc80671c5e3c1c58e8b21046623f428b82e7067e071c0ef806908fa0d4c25588bd014e02245368a7513861a4427c408987020e0c04a875d07b20f443b3851705ce11f47e7842b04c609fc2ec808909fe19446ef4193812a1d9c7e78015003a0f441b682a90325080e04a8c0b0ece3f3c3b2875d002a00741e8820306da0d8c15e8b2103270a9c0c942bd87020e1410085b912d22554225895d0c6610ac6f14203812a302c3b387650eba0e041c282010b723f3c605820304d6084c15e8daf0cd2378215ecf951eda36d2109c7010129080e04a838506fe1aac380859483db0bfc0fc85cf1356084a0f2c4fd09fe122c4a841c586fe0e041e58d7483030dfc1c08e86817707940c04095812a169a056ca750f36266a04ac09501760f6c1bb8303053e0a6449b8d0d0c4a256415e8c06812b02ec2d385d50a1e02b439781c50b86080c2e28d0310d6204c52c8377012a0e141bf8af702fa029c0e385e1053e14340f68897057e25342f68c0705ba26e44ac45ed815a1cbc1ed837f0706185c31285830dda1bda2f0c5d5015a1cbc0be81c705320a7c12b89368bab0a7c49e45c5853e25822d8c1b11c150cd60198aee838b02ec0e2850f066a02b2287c0bb053e2592286c29f052a24e20e2c09517e6071410185dd0a19071605d820312c22a742f081c51a59143605d8d2d0bbe07144b2444b993225742ef8a90866b0a7c10642dd857a073430c89d2857b18644b24089986202245be420381760f441018f59132a0b72101c0bb012a0f6c1bf83d1066a0b7421882030c4a112c4b289d315120af414f81cd10c5112e19a82dd1f9e02ec04a80ad0ed20ddc5f3420187b60054011801d07a2009c1c08b13040218fa101c5f104050dde14f82a112890b7605d809507b60b7431282030be2143c4b28a33053e0dda16ec0bb012a0dfc1c08dd908960f2c41f81cb05ba1d1a225cdd90a1e0af216eca27136e0a7c0e686191b190af605d896513a62a2414f82f10d3e073415e82dc866b02ec04a833510b6259219ac0bb005200540f786a5012a0e141bf80ad0a1e165412a8be706122ffc163c08f16a908c609e826a844b00741e882308177025405d8617058e3cca0f6c34105d906061c2837f1bfd02ee04a81ed07b6301c3128181044a02ec056876d069e18a41c18c630e3a0d5c4794225866a089405d433587b6112c0ef86290669112e1ed8625066b0b1c04a8f32858f14340f6426b9aae17142e48a8483db02ec0f682a1142a0d04135833508963f3c2438761058d112e19a8381012a0f6c1bf83cb0bea112a19ac381070a02ec1358df303da0a8450a829913020f4404a84311466) (ReplayFast.packedGroup 6 0x21cc7388193128206942e3419388561cfc1c28381053e177c33b862f0c6618dc0c981970bad064e6af80e5054a22720c5c2db1185060643685d10206230c0cb80e482071af4788893c819f0054717851b0196025405580cf01d61cbc3b28fcf149610ac074834301ce2c84442894d10da3c42074c7150a360f641e880e881e3146c06580ab012a0f641e8895701c226ec067871501d61cbc3b28fcf149610ac35e88690b96039c074c91f0a2e061c2818d7881cf39dc4f085c709fa13fc2458a3a819f032c04a80ab14a61d746058c850ea2251c52540cb812a02ac0d781a1019e39140708a3f0196247c51f83d907a21c5428b85031805038635680b0819f02540d081ab035e05d405580e9147e22e44928ee90d5a13c405880cf1386029c17980e70f3a1e9c43a80f10e1a1b8436d89e714fa0ce407081f5125103c639787650d7a29d2070c0ab147e0f4400e8077004e302c39c8a75061e120c24c80e103be0d8417540e9835e068406580e901d71cfc60540e987a2007403b8fcf06da2bea065c0ab012a032c77486af1a8a294a065c095034206ac0ba80ab01961cbc3ae876513ae03a40c58aa08197025405580cb1376275c36d897e8197302c0d78fcf034206ac0ba8095015610ac3a880cb0f4e03a436d897f1162247c06782f301d503a6529893511961ab405880cf05e60c52065c1a1035e05d4055809507b20f4442280cb0a2e294c5508935090629a42808c2c81971b6c1a286f512fe13f4525852f0d46134c38640b186fe0e0c2788466815b3f3c3cc40ab81d2111404a83d9070a00541c18027015a03c406586a309461a2c24f84890dc2040c06380b1028a019c086818101563ee45a54181840e00a400a801d004e234c47888dd10ae223c2f282f1193e0ca20a2c0950ece06bc277814b190a0512081c76707b6255c7818dc509b2277c0a540b1812a03a40568d1b01e2170c06584a318fa127c058829f04221f0c7388489088a005401380c7114226dc4df82fd085206047858bd91eea06240a588dc81630a7c10887bd14b20bc435081e5058222b405884470852223c2778c2a819703c42e180e9053e025405687670196040c0c989cf05e207240f288c303623a9a0f2c60d0fba0a5c10841c9870a0e04172832b068234d41a18345134a170449681f7043601bc3e8820e8327040c04a80ad088a0e1400e83d107021abc6a2818d05ca0d047b08d35068626942e0892d04363a220c6c9570ece005401389d91c5606c40614103812a03a4056829f0ece03c42e180cb1816111417f86930e72040c0c686af12ae3c0c1818d450e9e3ad466481f5068227647e88e2a831b1d9c4eb83450dea37e46d484fd0325040e04a80ad01d203c42e1818d01971d9c605838506fe071c781810301961aac2ce8d450c4608540e48cca8207071c1c2837f139e07340e48a8512fa1aac34340f181d2025405687671816081c28a813d01e2071c78181030d56032c4e781cd1509032e0e38f030ece302c17f873901960d1437a8df91b5213f40c981cd124e2dd452d419392222dd44df40cb81960852081c1c7070a0dfc6a2859b042a07341698a8c81e302540748207053e02b43b38515027a302c0788102827b0e141c1844b0dd205a43558ea4820702543b38d1b043e14546058bdf19123514550820102d234e43198db7102e32bc04a8d4504021d9c68d801d07a21b145578de91ec22acc6718e2b153d03c614f82070bbe1a4c5ef8c891a8a05a47fa8d38815b03a414f8095020603c42ef82ff0d2602b409e8193092105860b08a2a83270254074829f06fe040c07880ad032605a409e8693070a071c7818f47053e07b454081cd1395064e07480f10d26025414f837f020602b409e87f510e2217c2ef8385032610ac33c861703ca071c7e08103012a03a407885df053e02b409e8693032610ac10382ff0df218bc1c283810bf617040fa875483cb0a7c2ef869318d5064e07480f10d26025414f837f020602b409e87f510e2217c14b88690b960bfc2ef8207070a29f40c981e5040608bc53881f90c66083c2cf8672845f0e141c18381166237c4345869713361b4c19d420387b60f44317863f0cee179c34b41e5870a0e0c1c085fb0d161b4c370883313ce266c19c8f0d1be1064e07480f10d26025414f8fcf020602b409e87f510d62964438829705fe081c222838507021aac3578a6d0bf6270c0e6860d05820a3c45c8b15133623d41a08df103560b5c44a413d8e721d4453e40ad8d26177c103875d09ee351460586ab0d5e32243a88a6d138607345ef863d015903c608180e9053e3f3c1038445012a007453a842b01e21d741a284f70dea351435586af19121ba454289cf039a2f7c6c5863d12b62694668806f125a191c7b840f1820629d421580e9053e3f3c1038095070a0e0c550873f181604f40b485c301e2056c3e6860082d30e141c082010b7103c61d680e9053e0dfc7e7810314ea2a8439f8c0b012a081c215813d0e0211141c280150706009c2e185e7150a056c34587030d5e32244e781cd1b16369c6d08d9906da0d8c362861b088e3564646897d1a16061c67180c71a1e24b4078816882b70e141c086d30dc20cec4f689a5067240d209ecaa106fe02541ed838507a218fc2258a910c6636cc6f18dd10e0217fc2fd8de5075a1aac362859d102e))) (q (q (ReplayFast.packedGroup 6 0x2f601180cf0e2a02f460587731f9e008c36481c4828b0254387872f00461c4435186bd1421022636c83390e2a3bcc38d8089122d03a60118a05012a00540738067003a0f443708e77149a01dc48b898b030e01bc5b58129064d033e06789c3020a302c10982ef012a3f3c150814513ce0cb46038bff0cc2324c53a86a30eb21c440748a7c828b04146058213012a008c37088a700460d2c3b8410383fa0892074c6d301d1039e08180e706fe3f3c0828c0b0046084c3b98381180e1b2411b414193ae04ee1c2838110661c644c3862f0c6637c44e540e98ff22ffc60387ef0c9e3be2073c103051204146058023012a00741e887591a8a1aac357813b01ce29d44e18a6d05f6074c434887510921fdc3fc89e7149a38cc158899b05223c140ba829d14e20c442ab40e78276025408182891a8a1aac0828c0b04261b6c2cc8759033603a40738a4b14862c6c197832d132629344f040e982823f3c01180e9037203dc63a8cdc81d30f4400e80e882830f4400e80771f9e008c0db879881cf04ec0cd809502063f3c0828c0b04261b6c2cc8759003a0d44073872d12b605043cc801d012a1b6c1a8872d12b6008c1ec80271fc638440b9414189161e640cf84aa81cf04ec04a810305123f3c6a286af0d56041460582130db616643ac8511028a052c073814082970054013819f02ae235a0a2c4fd002a009c06481450f42055c21e414591fe23e447882fb0ba62c6c16c81908277025408182891f9e351435786ab0d1a0414605802304261b6c2cc8759140a28444fe8a09136610ac2e982f503a61be443488730c5e397c420810909fa351c298410987060e043968e3f05ce245c23e8f19140104160118095017a3a04055410381c2302c7e780950e023cca078c693137503ae199832d13e902c605f80b080bf0ccc43488750b961fdc38d835d0536017a070c02301c202ae65b80ab140903863978023012a1a8c74180bd8b521d5c50240ad8c5e18cc6f88a0c811313f4245808881571d445084089940213fc50c405f834a25a2011c015003a0f44044806700be008c7b0826300460f4400a808900ce017c055801d1ec21a6a055c089004600741e88f6100be0054033809506ea1d9c056402380be00540448067015602541ec802700461d9c1ba837103522acc18180e1021202f457d88ed0a9a10f2011c05f012a008c1ba87011f9e3cca011c05f0156008c51f80eb14a603c41b88177059903c61b5830f18161cec52540eb8112008c27a80ab11da017c04a801d0eba13dc37a837110ca366c0ab80e120261eb2011c023012a017c04480e106e21c0402f837102ee3cca070c015004e2422011c37f0706025435684671f9e025402f83db070a008c1e888ef1e65032e37e868a817b1ab41bf80150706009c2d884eb0182119a02fc095017a1d9c7e7836d002a02240338103012a02f43b3836d0eba0054044806701560f641e8802701c223d451f897500be31e40c481791172032c49240e1812a02f43b380cf9f9e0b32065c4850a2638442db40bd817a302c06780cb0e7e0382065c0bd019612647e7869717fd033e05e8fcf012a032c3568d45059a29f2065c0bd181602ac04a8a3f0e7e1d445298e81149502f600a808900ce02ac04a801d004e032c05e8a5311da0d1427b86f50fb206344ad80c9087a14d429c8798817b032c68d8089012a0f6c1bf838309d61ab42338d451b12124c78180bd146d032e6058739012a033c065870e819f02ac04a84eb149631f424f8ead1439032e04a83db070a008c1e888ef002a022403380ab012a0f6401380cb149623b42518d830186043421e40cb9a36022404a83db06fe0e0c24a86ad08ce124c6c48a2f1e06277c10f40bd843e277c3874089812a0f6400a83d1004e032c05e808909de052c0a28c85019e05044ec8ea7018e222437084931eae10c42ac80e782ca1e62044c0bd181602240658095015628fc35684f11a8a1c3c53e8c85019e0dcc18780e18e7229d205ec089012a02ac39787670eca28fc53a8ee90d5a02c405e89c3014e22e417986bd0d2a0a4a067c3db07b20e1401183d1067e0d0c4778f568113022407080ce8113038404480cb012a0f6407384f101d61d9418481051eae0d0c07883690a3604ea078c0950196039c04484f101d6060437d83d9020a3d5c1a180f100520c2477480e1002a0dbc18581e90496226c0cb88188303025407384f101d61c042cc4105812a032c04480eb061200741e886e1020a03a603b879881cf03ac05580e11162065c07889710112146c06580951f9e10ac63f870114f5038628d80cb012a02ac43f80bd1376038452981810e5e1d947e78a4b08561af407488690b96039a0c0ca530a360f641e886470a2e247c0c38d6881c31d7439b40bd817a0382078c0cb0112146c7e780f102060dd2078c0cb0112146c7e780f10207338c3cc40f1812a0224380825a819f0074044851b019602547e781810eba13dc6dd83748113146c0658095002a38bc07880a7118a343c0678ee91c8e1ab47e7818b064a02240818180811302540c9873f1816032c00a8e2f01e2343c00e83d106160aa45908b1d1e0e3d8469a87010111064e04a80cb01e2231406786ad0316146c7e78e470301062e3ae8e8283030cf446541038a36025439f8fcf18161d9439f842b0302221442e818b0206) (ReplayFast.packedGroup 6 0xf441ed875b0112168431f81030bc502c602f8333016202f4056805f06660bec044872f0b92324a05ec05f015a0bec044804b012a1d6c39789af0b9202f40a0867b0d7621d43fb835d031e061446e8e77122102f617d8885111621b43fb86bb06ba1a4c0ca89bb092e2282058c05f066602b404485a1009602543b1872f0db202f4058813a817b0bec1c2837f0ff2324c3f985c304d6069c355859b038e3bd2058c2fb110a222c43687f70ff20d740ca85c911421aec24b80f0815b022402f804b012a1d6c3b1872f15420a843198333015a273c05889ed0db23bec3fc40b180be012c04a8763015a273c177875b15420ccc044863305421684397838507061b8452689a503f61a2c355826b150a2c6478288510fee1f541ae808704d902b602580950eb61d8c55080890c66017c150872f070a0e0c35780ad13da1b8434540ad86661b6438c888b0fee0d6417c88c310fe0b4447f408980be012c04a875b0ec61cbc1c2838101122a8454882a1066605a42e180b10da61b840ad89ed085228bc2f7896105ee02b41ac40b1809602543b18089070a0e0c05889cf0d5e1a2a058c04b012a1d8c0448a9100be0a843ad8aa10e5e0e141c180b113da1a2c5268089009602543b186ab150a017c1508a910eb62a8401183db07a219144d286750c6e32241588961039a363a058c333070a0e043fc86d9015b1fbc2e58f010e3240cc4d2408980be012c04a875b0e5e022405880ad017a032c06680d713ae24f419980e1138e3c5458d8869031e06142e588dd1222050473b86d9135d03861e885e708623ab44db40d7819a032c02f82fb012a1cbc1c2837f07061a5468188750fee1fe406b86ab0e021a2c2ce86e1038e12444a040d78e5e033405e80d704ba05f206bc0cb00be1cbc68188750fee1fe434a82fb012a035c526894113d2073424840d7805200540f7809500460ac412c40cd817a032c02f804b012a1d6c39783db07a219d42f785e90c5e191406782fb019a1a5468186f910d610a452c8a27129625ba067c2a317cd03364e389b70d2209ba065c2a100bd02f602f82a1009602543ad805f0d5e0e141c1868b0dc203ac17d872f017621a443a85cb0fee0d74357838507061a2c37080eb0da60e040c78195030a02f443f88cb10661c64819889c817b1b4c483888f119e20cc18380d70dbe236205dc05f01570bec05540ad8112017c17d804b012a1d6c3978a9905420ccc06889cb015a1fb41ae40b18112017c17d804b012a1d6c397816915320a8419980d1139602ac43a87f706ba02b60c7819511f621fc45f40ab8e5e1b02044c04b012a1d6c2e185dd02d2058202fc04b012a1d8c0118a1100be170c2e485df1ab5017e011872f012a012c3ad8a190ec628441c2838301121a2c37089db00be221443686fd07b200540138d031366317c4fe80ff00ce2394086855502f50226011804b012a1d6c50c876314221cbc35586af141226cc0e988691092172c02f89db011228347828a4d131502263978023009602543b18a110d5e26cc3558a0903a621ac52c86ad13fa1d6c380837f02d2022464489451faa073430684a11151022604a804b0eb6008c3978a190ec6284435789b30d5628240e988690b96017c4ed83db07a219d4526864480bf1b6419c8385070220cc38c80ad1315012e082804b012a0e141c18c0b0e06032a025c023012a005407380671c5e012c357887f016208cc6a2829d01c2302c0448213166603ac02f88cb14a625a417c829b06ba25ac3f980a710da2b2466a8aa080bf022402580950d5e351400a80e71c5e019c0708c0b04262ccc07580bb10fe008c14e823300be22e44aa89e714da0a6c05e89ef15d9017e04a801501ce38bc033804b0d5e0384605808904261c443698d45166603ac05d887f00460a7411980b1019a0be4055805f13c2290c4a68b2f01790336452889705360bdc1ae87ef0b963bcc2e3889309fa13fc24588b48157025400a80e71c5e019c02586af01c2302c04482130e221b4c6a28b3301d621fc011829d04660be402f8cd5019a0a6c05e896b015627b2066c0e118160254025801501ce38bc11989610d92083205ec2f907060e0414d835d12d61fcc3f780a70ba2172c5798ac91e16171c1718c6914c10226070809500961abc6a2801501ce019c43f8023053a38bc11980b1140a03a445489fd128a28644ed82fd0112221443685d119aa039450880ab814e2b22025c0950046033c05e8a190296012c05587011815012e06684fd0046033c04a801501ce38bc03380bd1432052c50886db122a26cc502870f164a1cbc4fe86bd1f9e21a443888730856212472f885f108214c4296829d030e135c26a89170a22280421c8dfb08d6012c08484a7141228442e98679122e0dfc00e83d1075a03b420281ad10120e842d08f0513161414378410980460ddc28285e281db19dc06cc2891e65033601180cf012a00540738067017a28640a58a110db626cc1c1838102ee1c3c592872f13fa042435e80d908fa21cc24780cd1ce20a7407688a88213008c067801501ce38bc04a8067017a286436d89151412052c50881770e1e174c502842b164a27f439789b314020514434887110e6397c42f8e7102123c6431789170cee0ddc2f18505053a2ca445441778046033c04a80bd1432052c05582131815052e36d86a3141d)) (q (ReplayFast.packedGroup 6 0xe640ef83cb03ca015c1298dd31c2a1f7c7a986ab0e1a166c1b68d330d120abc4de82710452399c171831302de11f4256416f8c1610740b780e483cb2ffc0f1cfed16a9077e5ff8fed145a2d245168d30828b3d4c0a0872908e502c62b883f1066902ae05580690b0e02c40a28178816302ac03480b119f6033a058c0ab00d2077a055c0ab03c602c40b841e3a01602ac0588171015629740efc0b10b86075e5578b48815702ac7d741af81222f9a0bcc8e71f5502ae0558e45019f2ffc057c2c717cd02ae05580af12a605fa059cb89011e2d2a057c60b15f61084055815304ae09ec03b8019015e227c31440af821e133c266825706ae18b47018d4c815705fc0558bff0c622e2c5e9842100f209ec50180af006a2e945fd8c01019e02cc293836b181502ae0bf842106fa02ac0bc82c7171224045a983eb17462f445f78099048212ec0a5c14b0ef102ce1f383af016505e65f6817f084202ac1be8b9116b606bc11e8bd9175630ac4b981bf01320fd425d878d0eee052e65084368163182c5ff8087177a075c48e80571c8a094c67a80b118ae374c70a87df005a05e408881290ad2160c377814b17f60ebc1c68c03100238943fd8e0101962eb428c8b9283af1f945ff41d387ea3c920d7c031005e342a078c05904ee10842dd807904f6349c52a816101e102ee0a68e92815715ec05d409582a602aa025c42104ee349c30580a90b76016457c81af0282025452a88e305d20b84808804a839f3d4c0e541cd89a20374220802a839708b426886830b35072636d875b0e1907163ad86f48363190c411827c815b189407680ad0e1906be02d8cf301c906b67e28be683530374052c02b088202920a0c2e514aa208a04fc13501ee0114232809f1102152449981410b01069e5d2811d1801069608e8ba4833f08f45f341958c1e0c820c9c6fd1905064603c887d0fd240420c7ce7f101105b6307816c831b0f4c495418b8ad20c120c4c36d0aaa3f5a0c2c58515c23e0a0c0c42100b20e4c1ca84630af211520bec4690a0d05ee09489dc82f30f9c1f28c1082ef374c6034171800a2dc2062c0c515f9052e20e80d702961c342d58d0881af107406b416d899203920b4c09d18ea3f6a06bc4c90c26039205dc0bb01ad05863058a3882b740645f3414b883a03b40a540b584a602d20a5c41d1c3203920a2c3a30f31005600a862082830054586413d802a20ea09dc0151399042600a82c8815300540544107802a319a082c0151441040e00a852281ff00540f340f1802a3b3a076c0150db903ae00a86d681d300544d140e7802a075a072c01507c500ae00a802a817b09dc21080bc81c3380c70840d7802a02a41ef82571c05034e51a8d230ff617345ee40d1859e3bbc575845b0961033e1d78fba819b111c27040cb896a147427140bd84a20132057c0150c1602a42108057144202bc1ef85ab0c4a28e41fc88e8816b02d44ad40bb8b7616ac05740b184a63672057c0150c16108402c8b1114a102b634184d08157049c083409583fe17a452a408996022a6c0b8407d802a238c814872880bf00bc5858060809705b403e402987863a2a013c0c909360302011c3ff0802337a00ec3ed1869005600e80150b86017c6058023012a0e141c08cc51a8a04f43558230803b00542e1805f1a36012c04a83d10d46127c2ba84311a8a087c0e581690b9a28aa00acd1b0096008c01380151412007424a89fd07122bd200ec023011200544d980271412017c68d8c0b009602541ed83d1198a284436d8df905ea02ac48b89fd071227e42438a0101a6064427e842712861ca4434832b069e35444118929131617bc0fb8944802b009c044805f1a36302c02580950ea60a8405686db1bf2351405586a31496273c542892d07120bbc0c28331145e121c53080d3015e02c454880cb134a0d3c00a80bb039e033c4be401583fa00a400a81f1054600743d140bb812a351435183d1003a012c6fc807701762abc05e40cb83f618d43e940bd950a025436d805f002a0d3c15187271c5e25f470a861b191d02ee04a804b1bf2017c6a286a3125a0f4400e8077199a354c03789a5069e35da058c38507021872057c05f18161d4c04a804b0112009c0568df905423514351892d150a273c1e8801d00ee008c1c28381191225840e68bdf0bf637cc4d282b100de3332056c05f18161d0468d804b0046331424a8268804f022402f8c0b0096008c04a83db002a0f4401383810d5635146628495094612a4063863f015a1d044eb8a53040a232a056c015004e031c50c89b313fa22a450680af0c662e6a055c05f0096078c04a4089812a1abc6a2805f1a36302c02580230702331424a848918fa127c04487411d3229a451b84a908522a641cd8c1c8113012c02f84951a36008c1c089fd140227e42148389183a28241cd84a91419017e04a804b0ec6022405886af017a032c02f80ad05f61cbc05d833301560d6205ec5a1070a0dfc2e18c9904d607842cd40ab8fe621b402f80ab015902ee058805f015a0bec02580950eb61cbc15080bd017621d43fb835d031e0654483887f119502ee05680890b9202ea05ec09500be012c3ad832f01d629344d640b1815a022402f804b012a1d6c39780b113ae17241508d0310ea1fdc3fc89f501a20cc449a8e7705a2241a058c095009602c401183770512) (ReplayFast.packedGroup 6 0xd6a00fc13b02e5003e023800f17f9006e34086850e19006629f845e8027050403e8472801f00b400780131e5e106430585af104623a42c3881b01b61bd40e28acb0eba18f400c822103d611ec58b4013801e182c01685871d7e10642d78f2d0362086462e400f8026003c0828e650026003c082801f005a036c5248e630b1e1bfc057400f8036004c01680db0832182c060802d0026006c007860b017e18ac0bc401b801e004c08c8026801f00b4009860b01b6106400787070dfe23bc48280ad0d15003e0098549016e00b4524800f1c2a095406d801b1d3d003e01680b71492003c16f8e1504aa026a007c02d016e38540098a4902c230bc20c860b0a92003c0ed833703ba075462a80a11c6e05cc05180a503721bd44718f9c801f004c05b860b001e1c1c312400f8a9200b406d890518b6003c0108a6303de0b2c3d2878b0371030673288ee816f004c05b80bf805a163c06d89051cca316a05bc02d0b1e036c20c860b1cc61bfc47789051da602b6190801f14ed029620c8ee281472bc419b822b1bee07f43244013805a01a400940a180b2014405280a88037068400d409b8832403c57d4055836a3f1c0dd404b80663dea00dc86715f5004e00980ce80331dd438e8a3c802f0d441a6864480272ffc20c860b005a0944009802700aa163c00d81430082005c05b80bf03b207843e082c3009631bc084883507c227dc37d86db03322c4c17589e308f2068c2554017805a009c12880f1005a004c00d81430082009c1288019002e0d9c0d081ab18de278c36581c0802f00b412880130036050c00c804100aa009c76d82b3042e030407783e1018e026c37d80171939026e2298ed2803700b4013825101e2006a029cc05076a2fea00dcedb00a600b40138edb06da026c00d87a88137094459c4055949200b2029cc0b0cd60ad200dc36d0aaa3f8a00cc0410032009404d87a903d20b0c17586cb127d004e20c802d004e006c009805304a20b7c0258af303c218b2029c05504a218b4701895701460aca009c027083200b406d80a10026163c52f80ad005a106401380130142016c02980c1843a31bc0734053805a106401380a100a6094415982ad06ce06840d5827118de278c1754013814209443168e030026028c056c27502aa31dc69340a38f52227c0a840a184a2004401280a1014607a40f88ed3043a1ea4365872280a7009c01684190c16094406d80530b1e297c1a48ed7021a31d418f8b1305d61ea47a4401b883200b412880db013a049c00d805304ea05542c781691a4d0156128858f03c20c6c159405381c218b2025c27500a9009e76d8798803702740208251009603240608027090a0e9c00d80530f5207a202acd27068a0aaa025c09d00b60b141618a5f12be384463780ff0c5900b65ff80550096015c01681050832316c260811d015a040c0b0411d97a6012c08e802c829700fc673411d823230145f3814b076a04720a5c14b023b2fec48c8fa48233015c62d8419020a182c12987df1e6e23bc2da901a81bb048402640ad8832182c2d7901a805b00b402ac04717f900b6016817f00aa00b416a8fa480ab015401680ac819731d477e8322815b1f945b840558096015c08e8055007e04640654055823a3cb4025805718b6073c20c860b015a0474796804b00ae316c0e7805100aa380c03180dd1e5a00b47c3802d0cde2f9a08ec02d0096254c79681af177619bc5e4411980a2015c62d84191c8a409c03c82e30351037653390268197014420c807910ce02ac06e813a817b00ec0968064805b012c02b8c5b0832182c14482530c4e3dfc35580ed0e1a05bc62b8e2f1c7a00340658e2f005a003471e811100ae182c0b7862718b63dfc35586ef096618bc52f81290aba02f45a18087178902f620c83a9075a182c08c811d038620ac609881107fa02f208ec3e709c60466294884a819713440e5843f0fc102d61f380ca81671bbc0e9408f904602d2025cbff008e2ff45aa808f00962bea047cedb1fd9012e02580a91db6130c26080b3011e04745f440b3809602a42598edb185e10641bd808f15ba046427d80b2823b33bc61e40af967e1a2a025c04700962f5c5a881df16a23b6c7f5404b96aa020c5b8804b1db602ba05ec41911d205f41d540b599fa014c6378ded0d9e0f02025c047183e02f405a804b008e023c5f5404b808e012c6108d491ae1012e023804b184629746b8404b896a147413b8421008e170c120804b181a39a4058808d023a01ec5de81531749012e023860b009618944ff86ef06be2e3a05ec04716b102d60238b7316b102ae5698076809b0fb402640918ac60eaa02ac60b127610640e786250df60734268843f00a901364b388310199011e05e81f50842011c034817904a209dc026404797fe02f45de809117ce02f41cc8bbd011a02441fd81f500f202ac2dd895b016a2d442d08a55001a011c5b083b30742202422481f716ae0f9451a41f782720e520fac0bd063a2ffa05ec0bd17fd03c613a8361055d02f607881f500d202f405741f59fda03c40348b4901e201a469841ed8a3e12d40f3c447006e11ba0a5c3e5174104665d18b5317a2046404c83eb0482052a078cbff01e202ac5f3866f1809077e0478bd081e3077c03c80ab073216ec6a4887d01e216f40a9822d0151077e0bf8bff03be39140f141df8156)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c0008027026e27744628ba5180605dc0b88bd3171612f41fe8090804f00640058be70002108c0118b5503ca0e1c01380531b7e0332013c423001e30246018ba506f60f943048fbd0ff61e340198ecd060a11142b4802700c23ee4041854f0199009e211800f047239048068cfb1b9900660058be70032374c0bb80751c45002e5f3800107ca0dec211800b011e05c46038c01080200b42858c030a3a00fc5d2817b17a600e42b986071a22009c0df87b31332074412f820712f61dea01fc17106f6053c2ed8b8b00762704812813304722f4c2b986071a221e0c42987b30ff61ebc30f8d15012e137464b402d9802002c6038be7011e00040168ba502f604a46e0815717a62ea45c58ae70ae60c64008896700ca200c11c877d046900b65f3808f02e21004600800b180e00041f2838706f612ec3038d11105602ac5c5811b088e00b4272803f00a502ae5f3808f02e2100460084bb00020f941bd800b180e181c3c187cf1a221fec4e0902504722f4c33089831e6a30146048f2f17f9028e3038d111e7d023e0058be70002008e5818b5480172f9c000800b18ae3914094802302e2300c6008ba5171614742ed402397ce002c67a800d0002315c0948e450846003c6cd8c0918022e940118b8b0c1200b41d683af104e2ff2005c08f0002108c5f3800b075e079475e8bfc811f00045f380191802002c211808f03c9024e0578c9c811f3de41d783ad0846003c1bd8c0918062ff41ff851d0a12182473e88388033108c0498be68017078c00c800b16aa30040478ebd18062e2c2278bfc8033002c211801903c9002e60080a308460794601851d174a3eec5c58423001e302432a80cd00163012051c42301273b0c0f24091829e11da046c057083e05b40b2858b197201ea043c705201a151c3148f7f09e6157c0ca4083826a38d44998a0680eb04dc3c389d50d5a12fc02b841d01d6028c09e404380a2106c43380ab01be024409d400b86da06242aa80f702ba06e2000cbe717f60004600800b123200ae0158bbc801700040058c010846010c0078075177a020c04681088107020c4ad800d078e0602041c20900eb108c007807503c5010e005842303c6010c5de839d1d39010e60480010016020c60081e317fa2d5404380431ed60ae47618c03108e099c30483eb06fa19545ef8bb104821272043cc07030a0332041cc0103c60fa4761864f16ca309c6218607048a211c04180431735020e5da8ab100bd002e005800102963002015c08702e1009e1218bd28017002c76d81e2801700040418d31004e002c0498059083600aa049c0b70169002e0058027816a009c10480bf0126031c626866518a1031e3279006804f009c05f8b7f16f6192c5be4027804e2dc205acb4900b2106c05a802b16c502d6211861701f6009c082409f8132053c080883d1b49020e5ae83eb010630ec6618b93013e2ddc0468867178a051c0af8153186e2eb4441824115aa2f6a041cb5d07d6108c6618b9301062ddc6a38bc505aa3af461b8867157e2eb204fc08316b901d64ad800d00f2297422c8549072e295449183dd0c2618442798cbd0d5606443854043813e13ea015cce7077230f422c84430b1a2a2a013c3bb18c216b42d9841b00b2009c53f8ea90fe211b40288b0f00ea0d9c111861501da0f342a480d1062d002e22c8ce7077230f42a484430afa163422c859119dd00065f38bfb0056002c002800b0002402452e8d4b0846003c603400197fa002c211804300023a72021cbfd0016134c0218b55034e30247f983fb07ce18241be8ba509760f3c712851d016a138432a86ef088a301480280fd180e03063268c0a80872ff41be800b09a62d5400c8043048a023c604850b17163a14060408f82a6262437580948087002c00c837d07ce108c6048c07180632ec09c878d1242010c72089731715002e5b881e30846031c0078bfd011e12e40438bbd1c8a301c5c58ba500162f4a063c1e3145a388c603408fa0460c72015cbfb011e00ac5fd808f1db6031a07dcd47169d031e5fd80c7011d035e2698d3b0e25031e8048b0f1d7a219c0a3836705aa3de41f384d31986050c0638c0716aa2e945c58245086d031e26988cd01fe23341dc80fb18c206ec23f80d6811f040c0f18c09063a023c211800f09a6408c71e824f018d04265b181058cc22d82081c1e3145a0ada015c3b9005503fe20d805100b23aa41d583bb1c1218ec11680e481af4014718839080cf393415d403f8dde1bcc7bb40198996162c63a8018805731840288059007e12e47a280670ac600ac43340cd884602bc605408f883216bc21d808e818f015c1dc87e31e8a031c358899f019a0ee47a287e300ae1f2406b845081e3094c67a806b007604fa04bc039012d03be04c80370976045c0268967136a060c72940b99a221e34772402b817200aa073ce0712e5038673c871f073d028e05188ae81b70dec1f6890e819f00c41238060819303244e440cd845a22ca064c775068a1daa049c3bb19ce1164221845901261622063c683203d03063c68972817f0ee44668c3d1c62318205bc08d16d502be5ff86590159026e09289731c4e026a056c00f18110296395872505be19fc36840a38a7a11c2050c3d32035026e1f680cc80970fc402540938986064a023c3ed105d00b61bd81b2804f0eec2b340218126) (ReplayFast.packedGroup 6 0x1ec400140bd80fe0352041c0831f26034400140ab82b23edc1d68e611901022603f80028107002400181191f6e04341d88f40801300243b7804d800601740368afb00060344139800380063e4c000400380062efc042800317d2000c0268083000e2d5a041c0ab0007000c20e80831ffa003a039c60b1cc6041c039408381062f9c0428bbc8107020c02680070001020e001808300a621645b08b630cbe2d9a041c00311be014a00bc00f01ea151400b40739da6292200bc00f159a32cc04440098ede003a001c00300120134462806d002e182c007841300ae03941168acd0c16003c20980e5014203bc1e483bd00e5005e01d80bd04aa005a03ec22700da05ac03e815b0292016e0d68ab88013000c5a78083018e003c209810a80070dec026805b00022d54003800917962f1c5dd8bc507de102c25a8d0f0176000a004c04d000e04ca001c607047e098400489990f2e000a02dc12b00b501f6036816b175e2e8c5db80bb0a4a0d5456b405b809a2314029404d809a0264026800f08263c2403e804d001e032c0778acd19660f245df808900b5032e041804c80fb01f402680998132003a03ec04d0206013403e8083001e104c5c280cb02172b346598e73011101f603e804d0207003c070c55301e901f6026800f00fa026629d80f480fb0134007807d01c20264763810c81c301f4026800f0732020c03f808101de2b341e48089177501f6026800f00fa020c04cc0ef075a0ef46108bc10a56307a041c00f0a8a03d203ec04d001e104c305839901de03d456683c90a8a0224094805701ca004c0508625003601ce81585bd05ca01f2035c3ef02360e2a02dc08517d101360268c17015638141e48acd182a197c60d404d8106016c0264065810a2f2a02dc0e3017d01360418c41009a2fd40818083188201345fa8073184a02fc2098b9900b630ec0428bcb0aa621847ee8c4f188e22ec0f68a310222200c2cb806b0f6e2f847478239106d016e05f8bf5009200dc1bd85450ede311c73a8bb3013202145e58065138a082c2b882390ac901360398083184a02fc0268b630b2601fc7108c46809b02fc2098b99102e38147398be1075a10cc6238a6b0a3615c461d804d00b5020e070808101c201cc09a808302160384735813b1712164c46f8b96827701fc09d8bef11be2fcc1d882451ee504ee2c9815911be2f22041c08301c1042e070808101c201cc041810b026b2fac0ac810d80fe2f02085cbe702b23edc1d6811502b2101c209803307de0dec70d807f178e2f1425a81250171020e086808281c3042c00080e1026a237c42c86630273199c625413591be2fcc42c865f17f104ce0428be682170004070807302162fac3b7812d8cc6308a085c00101c2042c5c480cb170a3f7408ec663172d042e00080e10216101c209811d010a1dbc09683ef06f6181c3318c3f101e30e2096c3b11176154c5e4411d97e22fbc08e8f9317750476562852a821704ac00040e18002104c03980e1086614ec0958413086638141d6881702162e3c60f8c210a56016a085ce05075a205c20983ef02162e1c73980d3172d042e0958413086638141d6881700ae042c02dc5530aa2016c5e2410b82ea00dc203841308660fbc1bd8e730aa23f9408e838d0ff620044038e251cf2168405080e50c061dfc0858447096a04842738c4482170fbc0698c3881c32d645a5810b16be39ac5ae80e10a862d3a070c53b025a201c7918121088e28c4070880116ce3894273412d8a761fec7918a30821704ac5ae8607021504ae2098a6a80e701cc000411d97722f6c5f28121088e0472094cb53010a2d3a08ec967023720c427340b5810a02d208cc07f177d045603f8b84821b0344139410b87da0dec57487fb1056259c4f9856d169e3f745b041078d0a1b6c8154089801e104c3058107011104260848bee820f006c8158b370de9040e0408b62801b0f14209842d0b5e003202dcbcb170a2ee45e78607006e15cc12186f310a9005602d810300290276305800f0826015c04e80e4819702145c4409d89d203d2044c00f0826182c77681450c49005e305800f00b6104c07284cf020e027409680cb1f12005c044410981022d72069c243037e034a082c8c5011d040e26684cf1da6380a080cbcb01ff192c5e440558f12015207ec0491ec5010e02c8042801b0edc00640a187ba028207dc2e11ef903de142800e81eb404c00740ef9c0a003a075c049171d037606e8b8481cf192c60b40df80920fb42d140dd8482039c54740d981022fd206ac0811775034605f815901550336209800e801b103c1d483a5001a3aea063c08516a500060008bfe8187000465340bf800230c205bc0011af902d60008db0815f00046ee40ad800230b2055c001181d025e0008b90812700045d5409180023072047c0011855020e0008bec80ef0acc03382ae80eb314c1e988b680cb207401e8be080a700045ad404d896a0372020c4a5181500fe22380ee804f0b9c77b4025851215da00fc549026a395422e80f709f6010406a80c3036a21ec0128343003d0006013842301b20002016ca83101100ae03b800d01e9009e01384230159009e32e8000804704545d240198ae60132005c163105627ca000c00b000200ac5f3400ba01200065f38001001600647758023021613140958c530846024a00cc0190016)) (q (ReplayFast.packedGroup 6 0x40368545007a374c2a181371cea01d4024804d093610d2026c4ed1489012602a81b4807b00f4016800100da00640e380930c5e301c03f8be7008f151446d88c51e42094c62b8433010e2aac50580770e0e13c440a844d0b3612ac34480711d7100f601e8093003206fc01680010a8a15fc11d87cb0f6a383446d8bc8807b01fc01680011e422efc01e8093005a000403f8f21180e374c059403d80fe00b40008f21007a3f7460a403d805a00042a2807f1e42236c6b94039805a301c03f809d009900b60088c00803b0044084401997a6006400e8003018600f4717801917a6007401680b70006030c12780b4805b00645e98003003a030c0088417015d0076034891c80332f4c00c80690032205c0088c3b17ea105c032401980062d8c008800316ba00640018b53012200746f58657168d0076001801901222d4c32d8b66803302442a2800304a2029c0438b3a8023004403f816700cd004600080190022385c601401180220004049801d005a00e429d8821182e0fb46128f8f188d00e600e801900223102016c01d0032004400083c919d6310200ec001003a0f240008ceb0032300a00ec01d0c96024a00ec01d00320004049802d19d60eb460a800100fe019c00380930072011c3268d2a808f0124090844700d6312a016c64d1bcd007600c80010126115c50f864b187d0066000809300320f0c76080c10022301a00cc049029a0044000807f00ce001c049840d003212d45cc8b8d07e618142b9837b007220343bf88390ff600b41c69015173900660248521096a00440008093024200647608a1f075a079c0738c148033007402481210a4212d40088c4f0032306a013cdd50c96375a00ec0490242053425a8011012610340168839105a27cc1468c168023000403f8067000e024c2068a2d04a6315c088801d00222aac28d8551004e12d40408047182a194c60d4081972e194c5ce4011803a000403f8067001e01240ba84d300da0042013c01d000201fc0338cb301c628b40498c3f1826037c610401199ea004412980e3102e01dc7aa80f1004e0ab47a6830b1c9a0ba4040402781c6009c1438341010329cc1b9810f0aa22c2200ec00100fe019c67a801104a6038c007804902ea134c03683c91ce6287c21a8fe115863d0c28d86ef010202b425a806700fe000462b8111145a001c0498049017a007460d809f171900761bd801c817b2e9c0058b82815b228c370810f1602284c15782b303fa3c3a040c00101c6300a033c133009101762df851309921b8c0724049977a02b403f80011e76154c00784d300da012420584b500ba01a40338c09156e02cc30480bd01022faa05ec3ed06f61824487808117ad02ce32b8be880bb003c604864b180d012603f80011e76391402e800f18422e546218049017a2aec60940ad977a38ec00040679fba01a42a98a2d04a610cc5058aab0d563d4c3868d3300ce3fea055c37b06fa35ba053c3c9085a161c50540918006003c5b2408186fa10341f6880b168901fe0018b5480bb150c00040038002038c001402d896a3cf2001c00100fe00b40018cb3178100b60018f3b17f9007e00f8ec71781000e016800318e62fea001c02d000602445c6402d812601b40168aaf0156164c06c402d815a029c049806d00ba304c03f8bbf003e39847ee8c11075a30541fa84b5005a3b7202ecf170102017403680b31fba0ad2059c04901261b344b183b110121124182856917ce154c2198a0b04a22f4a056c0a70092024c0018b8d01022e2403f8b850aa639847ee8433075a2e5c1ea86cd1dba2e1c40482510892062c31340a7800631cc048c3c31cc20452001c091196601fc04880031782003c5e680b3014e2f2c0678bb9049a040405680cb177d02b630283f706fa237c5e380ad178a12dc4b940cf80fe000c0538bcb001e2f3404880cf177e23ac07f40cf800601fc0078bcd014e2f2c059809101973edc1d68ec10c9a2f3a053c07f00062f04059800f179a012404880a700da033c5dc8adb04a23dd40658bbf1792202405e83b1089222ac18287ab14d5033e0488003001e2f3402480a701a22efc3668bc90792033a068c0910006003c5e680a70786033e21a854501ba2f12065cadb1eea2efc4b18bc88167000c06a40ad8a8a2ada048c00304e501060208c02800702440014093801e3022001c00317f5024655d80008113003c7ee8c48800701b43d881590006022405f4003800201b40658aaf0006154c4108091088a3b343fd88071dba2ff2048c0930222154c219809112663002049c553086620842a1809101960fc40178093088a02b43c687fb00c20c1411c87aa815b01b455780031c02201c76e8c21152e307a049c5531042024403680cb155e000c766804b0ff608e44038edd183e2a4c3298c28812301b40658aaf0006111c0928f73146208e43fd8801100e389476e80910a86154c4108aab01663082048c06d01962abc0018a310ff6201c76e840d07e20dec0488a87097612d404984750159032e1d68e610001031e7ee8000817b258c1d8818e815703f47a54003870e000c60440898aa6208404440998c962fca044c2790155020e2bf8e07019d01364c88002801f000400183c31c09000e00180831e76003c026408381122ef2004c3b1188d000e041800f0132038404180090006005c05e40838106) (ReplayFast.packedGroup 6 0x3340098c651492398c01e802117f615a400a8ba5007e003c00b8fa7084a01ca00bc017000101a65f3801b009d01660458030803701a400040038002000c7a7801a8007006c2e18005000500c60028b54803700145aa801f000201640208c0107ea00c4709806b177a048c1e18bfb0482018400d81630f1901ae7fc800080b3000402c8bbd00d33fe400f4059803e000402080131c26300462483ad0246090405883c317f5004e07b80128037384c1d680b101c630fa009c069003e02a402c80cd0c1632cc07a8079159a14ec2a2801300361892034c3c9000a01a4709801880d30194033cfdd177901960458be6804b40845de4005803e0014012804180ca000201dcd9f0001009601d802517a63004603801f000232d42cb811100ba181c1f9841518062ff4793882b1086010202ec0e30001009602e8025007602fc032cd9f003d017602e80650002384c010406580ba00ec61d80010792018e3318c3880bb000401d802500b62fec1f68057075a0f245d08c4680b700041e180579c26007a01ac2490cc600d45cb4025803e00040128bfb009a3e8a012c03b038e009202ac03317f5014e0288876809f022c5de404d882a06f2024c3f51e55010e20a804f00f63ec40db403b803e00040ce801f00ae00ec3078001082a03b4312803b003e000420a80691ce63d4a01dc001003e367c0008043007630040248c0517ce01a45fd8bd30ac23dba024c01f011a150c078403b803e00ec6018c01009200160028be68093182c25a8069181210245e980db17f5010e000803b07aa39ca01dc001003e015c20a806901ca01243418689098e1334601805500ba2f9c6e78431075a016c032859b1c2a189414181c90ece1d0c81580530086089c01d8063156a013408b8cf080cb3d3c00f405b803e105402b80e50092133402a84311b9e0f2402d405d80ae007c20a80e50092133402a8be700ae007c20a80e5098e01a46e784310aa21a2434182831816189432d859b1b92179c050405580ae007c20a80e509da03c2024c01f082a39cc00f84150866012402a805b97ce1544605865b0cda372a02ac01f082a094c21986270c5215444514049803e03d402b841501ca012429d84d08093007c07b8be701de0eb420a805701ca01a407489531a1e300c024862506ae014c0268d131a2e341c7b78d1880a7358c6aa8d671ede35aa026cc010a562fea024c0e900f203bc65983c900372b3400d85bd0141011e4218bf8807b182c4ef4017882639cc00b403981f20312001c00303ad00de0018b7c805b000c5b740278006337a010c00316ed007e0018b70803b000c5b6401980062d22008c00316f1003e0018b68800f2e04001c0070006300a003c02d00fe015c00c800f0c2e14cc25f80010822115c76280e5002212040038caa80230174072400781da3f32001c0070022023c01088c50005001e0018021118a000c0108007003a00445f740038022000c5ae8021123a31cc2058019001e000c097854516ae2d945a6837b07de181425e880d10123b1c5ac8b4511b62d8200ec02100060074639805318e60044082401d8512008420584fd0032003c001806d004e00dc00e812f16ae2d945a6837b07de1814132814f097a203404287971d2e007a01bc91d004f009c0108e45002202145e24027918a0086026802d0042019400040218002009c0108a1f006e012404940378032003c04c8bf68043000401680270a96013421a83ad03e6103c1e98817007a102c00c800f0c2e3c8446d8039008e2e7c0558021177e0fbc01b838d0ff63da43028d6c808f04dc7ef849b148900e60268001005a3c84013854b11b600e402a80190c96305201cc04d000200b400c8817004e152c46d8435075a00f400783ef006e3f941c687fb1c02044c5d8864b1769009e0168001009a13f400c861700da00e4013838700b6205c032816b0176011c2a288db1fca0de4571819b032e2b642268aa680cb151473a405b8266011e01c8bbc804f00b40008b3d007200b4000804d09fa01b42a28f211cea05ac02a8027008e2efa02ac00f1831009e00c8617004d011e0a6800f008d00e6016804d000200e400c864b00a900e679d8417123200640078c1917c6309c04483ef007101567ee8019001e312c3268c48809b2474008800316ba013459e803d01223b1c760801900060eb41e18b6116b22d5c76e83ef006e15b44f5404d801e000c5b2800316ce193400c40478a4a13f438b8fa91286029456b85410e922b9201ec0031696013401e8817171100f65c38055012e00f4790804680ab00445c9403d807a151446d8ec700320fbc0758b8f0b462e5a01ec01907de003c2a28ec711b600f469040478a8a006400780471a3d01360078b9b0093194400c404791b6192c68e403d9a5200e61d880d2803300b40008545007200f40ba802d180e000403f8019038e01b40238019038e000403f8c07005a00e4026803d02ea0dd4024404d91b63c8438284571d8210cc1e9901712563d4c24c80c8809301fc01680490262301c01e8175000201b402a815b009a3c7c0b540558e0a3b042198ac10319013600088db0032071c113806d00720a0401e804d00de016a026cabd030e2c1a024c00100fe301c0168e7518ae00f40ba8019038e236c024870506ea39ac03e4049800200b421a8f85086500f60168c0700fe))) (q (q (ReplayFast.packedGroup 5 0x1e5400b8024805b116400c40258042006402f87e71d462ef2011c08b0011008600280208033001400c8021800e2d94001801b16c50066004804f000200645fd80030042408401b40218036001c000801917f60024013801d8116009200cc0071812001c60080010016000c002801b16c600dc00e8019000a000c00d8b63002e000c00d8001000a2d8c00484450096022c1d68e6117790076001801b18022e64304800500062d8c02e8c4107da0dec78d878d002e25ca00cc123034a00545de400f9802003c08880010016069406b81530aa6010a007c00500320494007401b8ca2002200ac415012a38740a983468013002c5f3400780022b340048007000600dc00586670059002620980091e3a2fea004c031002e00245de844500ba002c1f88033002a0eb4736801b17e22fbc0918f811c1d006e0188009009d005e005819e802b002c0258123023e008c0458bef025e2e22004c41300621114005827b1dc2154c03c8fdd17f603cc00a8e1d02a601440da8111033e000c025838f002e00246124017801615b409c8bf2802b00c42098ee117f611147ae80150016067c0d3804a802b1114005845d033e3ee402540138016000c0458bf48017000c6038005003e002c0098edb002a2d843258b64802b010400f800100263b6c60083f30016017400a8c49187e102425a8f2917f601541bd81590172048c5de4015803e00040098edb1e522fec36283ad086a192c2a8865f18a1004e0058c050062004c02d8bfa802700043628acf075a197c7608c288017000450f800500162d9c009864d16c9004e002804100162d745b386f300ba2d7c25a8001003e15bc5fd837b0ad63b6c5688b590472100c05185690ae60e8c5a8400b8002007c2b78bfb009a1b12001c03100362ef4005800304a20192001c003003a004c000400b8002000c005801d002710540098be31b9e39cc2a88bdf0ca62f92005c031001601a2008cbe7000a2342005c00100ae010400a8c0100ba005c5fd83ed06f6006c5de8001000a0eb41de80210dde00f430480110a42002c61a84df0222048c22280191696105407d8ca30071004600083c900ba004461f8dcf0aa2194c622403d87da006c5de800516ca310c61381230066148425a8049038620ac3018f26804300041de83ad00820054600805d002e2fec1f680050c5a18a42b4860300422d946218c270a6e0c12010c62d0b1e18a47bf804100ba005c5fd8c010042006c5de8001000a00645af8dcf1546002c249848714de2d2a010c0010c5a15a47a183c9075a010402e801717f6300418287fb0866058c2a88c450ca630fa00bcadb0001005600d8bbd0002) (ReplayFast.packedGroup 4 0x4475811c801b00040088bfb005200243038031002e25cc3c6879307ee00040088bfb000e01740058c4517f23c9c1e18c2907260e4400680450ad200d45f24009800200445fd80090061004601d8031002e000402e80030022310461d8b99096a3dcc04d83ad0a3610d2008c019002200ec00e4019818e0062008c0310042005c4b987911c4a3dcc1d6878d024a00641f8837b0002181c0088fd9004a3c6c2528f2718523b54628402580ba002c5f88667188900460108031002e25cc3c88e25177a27cc0084019804200c41f8803b002e017400c8bbd0fce1e447128025187227cc61f4025807600c400b800b006d00660008021006200cc1f8803b002e002c303802500c21e343c78e010ffe0064013805110ce38740a3802d006f15b433183d717dd00b661c89d11761006601883f1007601747a580191871009e005812d17d5009601080310076002c002812500c62aa2010c00b171200043318b9700ce002c02c8b88802301740058010803b002c002888680333c9c61f401380162fdc00980008013000c0058008802719340234009803a2fd2003c00100420064004808b177a3d7c0048013000e19440134013804200b45fd83f1000601542228037004a0e2c1d68f3100262ef2012c003003211745cc8037004200b45fd83f1100a)) (q (ReplayFast.packedGroup 3 0x1c0118bbc800f105400a8153024e00ac81340038006301c002800118e600c400381a50036302402e8f7907ea2fec02a837b0172000402e800b18062f9c201866317fa014c602400780763002002c03b0002002c002801117f6001c8108886800f00c400483f700222fec01d800b001a003c0038b89173600640418b86800f00240068607006200040088bfb002e001c01789730f260f0c1c98391008a15a400e800900021054009401d8ca211845f1400d801200c400b805d0016003400e812512e61e4471284a50cce2fc200ec00900222fec000800b17120efc08e400d80222fec000800d00522e7200cc00b1712) (ReplayFast.packedGroup 0 0x1f0062002c00080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28719 : (runProg 6 (evenMask 217) (s28719,get4 s28719 0) p28719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h30 h56 h68 h85 h94 h102 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5985 u4 4) u30 30) u68 68) u94 94)
  have u89 := (R (R (R (R Z5986 u4 4) u30 30) u68 68) u94 94)
  have u59 := (R (R (R (R Z5987 u4 4) u30 30) u68 68) u94 94)
  have u123 := (R (R (R (R Z5988 u4 4) u30 30) u68 68) u94 94)
  have u21 := (R (R (R (R (R Z6807 u4 4) u30 30) u68 68) u85 85) u94 94)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28719 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z4524,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),(R (R (R (R Z6833 u4 4) u30 30) u68 68) u94 94),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2699 u120 120)⟩,⟨⟨(R u8 Z356 8),Z3880,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1197 u85 85),Z4676,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2251 108),Z6940,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z640 u5 5),Z4182,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1404 27),Z5405,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z7196,Z2389,Z2389⟩,Z3195⟩,⟨⟨Z783,Z4364,Z783,Z783⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6747 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2577,Z7480,Z2577,Z2577⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z4562,Z1030,Z1030⟩,⟨(R u101 Z2000 101),(R (R Z6851 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2784⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4728,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u108 Z2267 108),Z6996,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z684,Z4222,Z684,Z684⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z5695,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨Z2439,Z7263,Z2439,Z2439⟩,Z3246⟩,⟨⟨Z806,Z4404,Z806,Z806⟩,⟨Z1788,(R (R Z6765 u4 4) u68 68),Z1788,Z1788⟩,⟨Z2594,Z7540,Z2594,Z2594⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1101 21),Z4598,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2109 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2854 u120 120)⟩,⟨⟨Z506,Z4110,Z506,Z506⟩,⟨(R Z1331 u25 25),Z5233,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u101 Z2307 101),(R (R Z7071 u30 30) u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨(R Z721 u94 94),Z4268,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1584 91),Z5826,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2469,(R (R Z7347 u30 30) u94 94),Z2469,Z2469⟩,(R u56 Z3273 56)⟩,⟨⟨(R u65 Z859 65),Z4442,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1852 108),(R (R Z6784 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2646 u123 123),(R (R Z7696 u30 30) u94 94),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3512⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3830,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1151 21),Z4640,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2158 108),Z6907,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u56 Z2871 56)⟩,⟨⟨Z560,Z4144,Z560,Z560⟩,⟨(R u91 Z1380 91),Z5279,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2351,(R (R Z7127 u30 30) u94 94),Z2351,Z2351⟩,(R u121 Z3138 121)⟩,⟨⟨Z761,Z4304,Z761,Z761⟩,⟨Z1640,(R (R Z6727 u4 4) u68 68),Z1640,Z1640⟩,⟨(R u121 Z2525 121),Z7432,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3300⟩,⟨⟨Z924,Z4480,Z924,Z924⟩,⟨(R u101 Z1903 101),(R (R Z6803 u4 4) u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2666 56),Z7812,(R u56 Z2666 56),(R u56 Z2666 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z993,Z4532,Z993,Z993⟩,⟨(R u37 Z1972 37),(R (R (R (R Z6837 u4 4) u30 30) u68 68) u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u8 Z363 8),Z3885,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1201,Z4688,Z1201,Z1201⟩,⟨(R u108 Z2255 108),Z6947,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z666,Z4190,Z666,Z666⟩,⟨(R u91 Z1424 91),Z5536,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z7205,Z2404,Z2404⟩,Z3205⟩,⟨⟨(R u8 Z788 8),Z4378,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1726,(R (R Z6752 u4 4) u68 68),Z1726,Z1726⟩,⟨Z2581,Z7502,Z2581,Z2581⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3724,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1039 u68 68),Z4570,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u56 (R u8 Z2030 8) 56),(R (R Z6855 u4 4) u68 68),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨Z462,Z4080,Z462,Z462⟩,⟨Z1238,Z4968,Z1238,Z1238⟩,⟨(R u108 Z2271 108),Z7014,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z699,Z4234,Z699,Z699⟩,⟨(R (R Z1499 u85 85) u89 89),Z5732,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2450,Z7288,Z2450,Z2450⟩,(R Z3260 u123 123)⟩,⟨⟨Z813,Z4416,Z813,Z813⟩,⟨Z1814,(R (R Z6770 u4 4) u68 68),Z1814,Z1814⟩,⟨(R Z2619 u59 59),Z7553,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z4610,Z1108,Z1108⟩,⟨(R Z2138 u44 44),(R (R Z6879 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2858⟩,⟨⟨Z510,Z4118,Z510,Z510⟩,⟨(R (R Z1355 u89 89) u94 94),Z5241,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u101 Z2316 101),Z7078,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u108 Z3095 108)⟩,⟨⟨Z726,Z4276,Z726,Z726⟩,⟨(R u91 Z1591 91),(R (R Z6713 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2474 108),Z7358,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3277⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u108 Z1861 108),(R (R Z6789 u4 4) u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2652 56),(R (R Z7721 u30 30) u94 94),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z3858,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 Z1163 21),Z4648,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2170,Z6917,Z2170,Z2170⟩,(R u56 Z2875 56)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4152,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1390 91),Z5297,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2359,Z7148,Z2359,Z2359⟩,(R u121 Z3149 121)⟩,⟨⟨Z771,Z4312,Z771,Z771⟩,⟨Z1650,(R (R Z6731 u4 4) u68 68),Z1650,Z1650⟩,⟨Z2541,(R (R Z7439 u30 30) u94 94),Z2541,Z2541⟩,Z3309⟩,⟨⟨Z930,Z4492,Z930,Z930⟩,⟨(R u37 Z1908 37),(R (R Z6819 u4 4) u68 68),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2677,Z7849,Z2677,Z2677⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1012 u4 4),Z4544,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1986 101),(R (R Z6842 u4 4) u68 68),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u8 Z373 8),Z4054,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1209 8),Z4700,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2259 108),Z6976,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨(R u91 Z1428 91),Z5575,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,Z7230,Z2427,Z2427⟩,(R Z3209 u94 94)⟩,⟨⟨(R u8 Z792 8),Z4386,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1759 u102 102),(R (R Z6756 u4 4) u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2586,(R (R Z7512 u30 30) u94 94),Z2586,Z2586⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1057 21),Z4582,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R Z6860 u4 4) u68 68),(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R (R Z2060 u72 72) u102 102) u120 120)⟩,(R u56 Z2808 56)⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,⟨(R (R Z1252 u72 72) u120 120),Z5045,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2275 108),Z7034,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z706,Z4248,Z706,Z706⟩,⟨(R u27 Z1559 27),Z5741,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2460 u44 44),Z7298,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3265⟩,⟨⟨Z822,Z4426,Z822,Z822⟩,⟨Z1821,(R (R Z6775 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2627,Z7664,Z2627,Z2627⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,Z4618,Z1134,Z1134⟩,⟨(R u108 Z2145 108),(R (R Z6883 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u56 Z2863 56)⟩,⟨⟨(R u27 Z522 27),Z4126,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1363 27),Z5252,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2325,Z7087,Z2325,Z2325⟩,(R Z3100 u123 123)⟩,⟨⟨Z751,Z4284,Z751,Z751⟩,⟨(R u91 Z1598 91),(R (R Z6717 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2478 108),Z7388,(R u108 Z2478 108),(R u108 Z2478 108)⟩,(R u56 Z3281 56)⟩,⟨⟨Z906,Z4462,Z906,Z906⟩,⟨(R u101 Z1894 101),(R (R Z6794 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2657,Z7746,Z2657,Z2657⟩,Z3536⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3862,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1181,Z4656,Z1181,Z1181⟩,⟨(R u108 Z2197 108),Z6923,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u56 Z2880 56)⟩,⟨⟨(R u108 Z595 108),Z4160,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1396 27),Z5360,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2374,(R (R Z7177 u30 30) u94 94),Z2374,Z2374⟩,Z3161⟩,⟨⟨Z775,Z4336,Z775,Z775⟩,⟨(R Z1654 u94 94),(R (R (R (R Z6737 u4 4) u30 30) u68 68) u94 94),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2557,Z7448,Z2557,Z2557⟩,(R Z3314 u120 120)⟩,⟨⟨Z934,Z4508,Z934,Z934⟩,⟨(R u37 Z1912 37),(R (R Z6824 u4 4) u68 68),(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2687,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4552,Z1019,Z1019⟩,⟨(R u101 Z1996 101),(R (R Z6846 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2764 56)⟩,⟨⟨(R u1 Z411 1),Z4062,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4708,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u108 Z2263 108),(R (R Z6986 u30 30) u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z676,Z4214,Z676,Z676⟩,⟨Z1447,Z5635,Z1447,Z1447⟩,⟨Z2434,(R (R Z7244 u30 30) u94 94),Z2434,Z2434⟩,(R Z3233 u59 59)⟩,⟨⟨Z796,Z4394,Z796,Z796⟩,⟨Z1765,(R (R Z6761 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2590,Z7523,Z2590,Z2590⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z4590,Z1095,Z1095⟩,⟨(R u57 Z2067 57),(R (R Z6870 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2824⟩,⟨⟨Z492,Z4096,Z492,Z492⟩,⟨Z1327,Z5197,Z1327,Z1327⟩,⟨(R u37 Z2284 37),Z7043,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z715,Z4260,Z715,Z715⟩,⟨(R u27 Z1566 27),Z5751,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2465,Z7304,Z2465,Z2465⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z828 u72 72),Z4434,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u108 Z1846 108),(R (R Z6779 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2641 u123 123),Z7685,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3496⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3816,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4626,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2154 108),Z6898,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u56 Z2867 56)⟩,⟨⟨(R u91 Z548 91),Z4136,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1372 27),Z5262,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2341,Z7116,Z2341,Z2341⟩,(R u57 Z3118 57)⟩,⟨⟨Z755,Z4292,Z755,Z755⟩,⟨(R Z1628 u30 30),(R (R Z6722 u4 4) u68 68),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2485,Z7403,Z2485,Z2485⟩,Z3291⟩,⟨⟨Z918,Z4470,Z918,Z918⟩,⟨(R u101 Z1898 101),(R (R Z6798 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2662,Z7773,Z2662,Z2662⟩,Z3564⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3868,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1193,Z4668,Z1193,Z1193⟩,⟨(R u108 Z2205 108),(R (R Z6935 u30 30) u94 94),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u108 Z607 108),Z4168,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1400 27),Z5371,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u102 102),Z7186,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u8 Z779 8),Z4348,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1658 u94 94),(R (R Z6743 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2570,Z7463,Z2570,Z2570⟩,Z3321⟩,⟨⟨(R u27 Z945 27),Z4516,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1958,(R (R Z6828 u4 4) u68 68),Z1958,Z1958⟩,(R Z2694 u120 120),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4526,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),(R (R (R (R Z6834 u4 4) u30 30) u68 68) u94 94),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2700⟩,⟨⟨(R u8 Z357 8),Z3881,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1198 u85 85),Z4682,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2252 108),Z6941,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z645,Z4184,Z645,Z645⟩,⟨(R u91 Z1421 91),Z5409,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z7197,Z2392,Z2392⟩,Z3196⟩,⟨⟨Z784,Z4366,Z784,Z784⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6748 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2578,Z7483,Z2578,Z2578⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1033,Z4564,Z1033,Z1033⟩,⟨Z2011,(R (R Z6852 u4 4) u68 68),Z2011,Z2011⟩,Z2797⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1228,Z4730,Z1228,Z1228⟩,⟨(R u108 Z2268 108),Z7007,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z686,Z4226,Z686,Z686⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5706,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨Z2444,Z7267,Z2444,Z2444⟩,Z3252⟩,⟨⟨Z807,Z4410,Z807,Z807⟩,⟨Z1799,(R (R Z6767 u4 4) u68 68),Z1799,Z1799⟩,⟨Z2600,Z7541,Z2600,Z2600⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1102 21),Z4600,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2112,(R (R Z6876 u4 4) u68 68),Z2112,Z2112⟩,(R Z2855 u120 120)⟩,⟨⟨Z507,Z4112,Z507,Z507⟩,⟨Z1347,Z5234,Z1347,Z1347⟩,⟨(R u101 Z2310 101),Z7072,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z722 u94 94),Z4270,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1585 91),Z5841,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2470,(R (R Z7349 u30 30) u94 94),Z2470,Z2470⟩,Z3274⟩,⟨⟨(R u65 Z866 65),Z4444,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1855 108),(R (R Z6785 u4 4) u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2647,(R (R Z7699 u30 30) u94 94),Z2647,Z2647⟩,Z3514⟩⟩,⟨⟨⟨Z290,Z3833,Z290,Z290⟩,⟨(R u21 Z1152 21),Z4642,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2160,Z6909,Z2160,Z2160⟩,(R u56 Z2872 56)⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,⟨(R u91 Z1381 91),Z5292,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2353,Z7133,Z2353,Z2353⟩,(R u121 Z3142 121)⟩,⟨⟨Z764,Z4306,Z764,Z764⟩,⟨Z1641,(R (R Z6728 u4 4) u68 68),Z1641,Z1641⟩,⟨(R u121 Z2529 121),(R (R Z7434 u30 30) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3302⟩,⟨⟨Z925,Z4482,Z925,Z925⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6804 u4 4) u68 68),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2667,Z7813,Z2667,Z2667⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1002,Z4534,Z1002,Z1002⟩,⟨(R u37 Z1973 37),(R (R (R (R Z6838 u4 4) u30 30) u68 68) u94 94),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u8 Z367 8),Z3886,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1204 8),Z4690,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2256 108),(R (R Z6948 u30 30) u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z668,Z4192,Z668,Z668⟩,⟨(R u91 Z1425 91),Z5537,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,Z7207,Z2406,Z2406⟩,(R Z3206 u94 94)⟩,⟨⟨Z789,Z4380,Z789,Z789⟩,⟨Z1734,(R (R (R (R Z6753 u4 4) u30 30) u68 68) u94 94),Z1734,Z1734⟩,⟨Z2583,Z7504,Z2583,Z2583⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u68 68),Z4572,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u56 (R u8 Z2031 8) 56),(R (R Z6857 u4 4) u68 68),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R Z2804 u102 102)⟩,⟨⟨Z471,Z4082,Z471,Z471⟩,⟨(R Z1249 u120 120),Z5010,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2272 108),Z7022,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z701,Z4242,Z701,Z701⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨Z2451,Z7289,Z2451,Z2451⟩,(R Z3262 u123 123)⟩,⟨⟨Z815,Z4418,Z815,Z815⟩,⟨Z1817,(R (R Z6771 u4 4) u68 68),Z1817,Z1817⟩,⟨Z2621,Z7563,Z2621,Z2621⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1111,Z4612,Z1111,Z1111⟩,⟨(R Z2140 u44 44),(R (R Z6880 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u56 Z2860 56)⟩,⟨⟨Z511,Z4120,Z511,Z511⟩,⟨(R (R Z1356 u89 89) u94 94),Z5242,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u101 Z2317 101),Z7080,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3096⟩,⟨⟨Z728,Z4278,Z728,Z728⟩,⟨(R u91 Z1592 91),(R (R Z6714 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2475,Z7366,Z2475,Z2475⟩,(R u56 Z3278 56)⟩,⟨⟨Z896,Z4452,Z896,Z896⟩,⟨(R Z1867 u68 68),(R (R Z6790 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2653 56),(R (R Z7728 u30 30) u94 94),(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z3859,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1164 21),Z4650,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2191 u44 44) u59 59),Z6920,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R u56 Z2876 56)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4154,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5301,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2367,Z7167,Z2367,Z2367⟩,(R u121 Z3150 121)⟩,⟨⟨Z772,Z4318,Z772,Z772⟩,⟨Z1651,(R (R Z6733 u4 4) u68 68),Z1651,Z1651⟩,⟨Z2544,(R (R Z7440 u30 30) u94 94),Z2544,Z2544⟩,(R Z3311 u120 120)⟩,⟨⟨Z931,Z4502,Z931,Z931⟩,⟨(R u37 Z1909 37),(R (R Z6820 u4 4) u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2681,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1014 u4 4),Z4546,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1987 101),(R (R Z6843 u4 4) u68 68),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z4056,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨(R u56 Z1210 56),Z4702,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2260 108),Z6979,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z672,Z4208,Z672,Z672⟩,⟨(R u91 Z1429 91),Z5595,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,(R (R Z7238 u30 30) u94 94),Z2429,Z2429⟩,(R Z3210 u94 94)⟩,⟨⟨Z793,Z4388,Z793,Z793⟩,⟨(R Z1760 u102 102),(R (R Z6758 u4 4) u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2587,(R (R Z7516 u30 30) u94 94),Z2587,Z2587⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4584,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R Z6861 u4 4) u68 68),(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R (R Z2061 u72 72) u102 102) u120 120)⟩,(R u56 Z2811 56)⟩,⟨⟨Z481,Z4090,Z481,Z481⟩,⟨(R (R Z1253 u72 72) u120 120),Z5056,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2276,Z7037,Z2276,Z2276⟩,(R u121 Z2981 121)⟩,⟨⟨Z708,Z4250,Z708,Z708⟩,⟨(R u27 Z1560 27),Z5742,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2462 108),Z7299,(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z824 u72 72),Z4428,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1824,(R (R Z6776 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2630,Z7665,Z2630,Z2630⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,Z4620,Z1137,Z1137⟩,⟨(R u108 Z2147 108),Z6884,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u56 Z2864 56)⟩,⟨⟨(R u27 Z531 27),Z4128,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1364 27),Z5255,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2329,Z7091,Z2329,Z2329⟩,Z3105⟩,⟨⟨Z752,Z4286,Z752,Z752⟩,⟨Z1606,(R (R Z6719 u4 4) u68 68),Z1606,Z1606⟩,⟨(R u108 Z2479 108),Z7399,(R u108 Z2479 108),(R u108 Z2479 108)⟩,(R u56 Z3282 56)⟩,⟨⟨Z908,Z4464,Z908,Z908⟩,⟨(R u101 Z1895 101),(R (R (R (R Z6795 u4 4) u30 30) u68 68) u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2658 56),Z7759,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3539⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3863,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1182,Z4662,Z1182,Z1182⟩,⟨(R u108 Z2198 108),Z6924,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u108 Z598 108),Z4162,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1397 27),Z5367,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2376 u102 102),Z7178,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3172⟩,⟨⟨Z776,Z4342,Z776,Z776⟩,⟨(R Z1655 u94 94),(R (R Z6739 u4 4) u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2560,Z7449,Z2560,Z2560⟩,(R Z3315 u120 120)⟩,⟨⟨Z935,Z4510,Z935,Z935⟩,⟨(R u37 Z1913 37),(R (R Z6825 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2688,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4554,Z1022,Z1022⟩,⟨(R u101 Z1997 101),(R (R Z6847 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 Z2766 56)⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1218 8),Z4722,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2264 108),(R (R Z6988 u30 30) u94 94),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z678,Z4216,Z678,Z678⟩,⟨(R u21 Z1461 21),Z5660,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2435,Z7252,Z2435,Z2435⟩,(R Z3234 u59 59)⟩,⟨⟨(R u8 Z797 8),Z4396,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1773,(R (R Z6762 u4 4) u68 68),Z1773,Z1773⟩,⟨Z2591,Z7525,Z2591,Z2591⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1096 21),Z4592,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2093 121),(R (R Z6871 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2845⟩,⟨⟨Z497,Z4098,Z497,Z497⟩,⟨(R (R Z1328 u25 25) u30 30),Z5223,(R (R Z1328 u25 25) u30 30),(R (R Z1328 u25 25) u30 30)⟩,⟨(R u37 Z2285 37),Z7047,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z718 u94 94),Z4262,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1571 27),Z5752,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2466 108),Z7312,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3270⟩,⟨⟨(R Z829 u72 72),Z4436,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1847,(R (R Z6781 u4 4) u68 68),Z1847,Z1847⟩,⟨(R Z2642 u123 123),(R (R Z7691 u30 30) u94 94),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3508⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4628,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2155 108),Z6901,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u91 Z550 91),Z4138,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1374 27),Z5263,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2342,(R (R Z7122 u30 30) u94 94),Z2342,Z2342⟩,(R u121 Z3132 121)⟩,⟨⟨Z757,Z4294,Z757,Z757⟩,⟨(R Z1630 u30 30),(R (R Z6723 u4 4) u68 68),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u57 Z2490 57),Z7407,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3293⟩,⟨⟨Z920,Z4472,Z920,Z920⟩,⟨(R u101 Z1899 101),(R (R Z6800 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2663,Z7791,Z2663,Z2663⟩,Z3566⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3874,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1194,Z4670,Z1194,Z1194⟩,⟨Z2211,Z6936,Z2211,Z2211⟩,(R u57 Z2915 57)⟩,⟨⟨(R u108 Z610 108),Z4172,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1401 27),Z5376,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),(R (R Z7191 u30 30) u94 94),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3186⟩,⟨⟨Z780,Z4358,Z780,Z780⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6744 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2571,Z7464,Z2571,Z2571⟩,Z3325⟩,⟨⟨(R u27 Z954 27),Z4518,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),(R (R (R (R Z6829 u4 4) u30 30) u68 68) u94 94),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2695 u120 120),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,Z4528,Z985,Z985⟩,⟨(R u37 Z1970 37),(R (R (R (R Z6835 u4 4) u30 30) u68 68) u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u8 Z361 8),Z3883,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1199,Z4684,Z1199,Z1199⟩,⟨(R u108 Z2253 108),Z6942,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z647,Z4186,Z647,Z647⟩,⟨(R u91 Z1422 91),Z5529,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z7200,Z2401,Z2401⟩,Z3198⟩,⟨⟨(R u8 Z785 8),Z4368,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6749 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2579,Z7484,Z2579,Z2579⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u68 68),Z4566,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u56 Z2028 56),(R (R Z6853 u4 4) u68 68),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨(R Z455 u89 89),Z4076,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1229,Z4732,Z1229,Z1229⟩,⟨(R u108 Z2269 108),Z7012,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z689,Z4228,Z689,Z689⟩,⟨(R (R Z1496 u89 89) u94 94),Z5711,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2445,Z7278,Z2445,Z2445⟩,(R Z3258 u123 123)⟩,⟨⟨Z809,Z4412,Z809,Z809⟩,⟨Z1812,(R (R (R (R Z6768 u4 4) u30 30) u68 68) u94 94),Z1812,Z1812⟩,⟨(R Z2616 u59 59),Z7542,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1105 21),Z4602,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2117,(R (R Z6877 u4 4) u68 68),Z2117,Z2117⟩,(R Z2856 u120 120)⟩,⟨⟨Z508,Z4114,Z508,Z508⟩,⟨Z1353,Z5235,Z1353,Z1353⟩,⟨(R u101 Z2311 101),Z7074,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z723 u94 94),Z4272,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1586 91),Z5854,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2472 108),(R (R Z7351 u30 30) u94 94),(R u108 Z2472 108),(R u108 Z2472 108)⟩,(R u56 Z3275 56)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4446,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1856,(R (R Z6787 u4 4) u68 68),Z1856,Z1856⟩,⟨(R u56 Z2648 56),(R (R Z7701 u30 30) u94 94),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3515⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3835,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1158,Z4644,Z1158,Z1158⟩,⟨Z2161,Z6911,Z2161,Z2161⟩,(R u56 Z2873 56)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4148,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1387 91),Z5295,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2354,Z7134,Z2354,Z2354⟩,(R u121 Z3143 121)⟩,⟨⟨Z765,Z4308,Z765,Z765⟩,⟨Z1642,(R (R Z6729 u4 4) u68 68),Z1642,Z1642⟩,⟨(R u121 Z2532 121),(R (R Z7435 u30 30) u94 94),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3303⟩,⟨⟨Z927,Z4486,Z927,Z927⟩,⟨(R u37 Z1906 37),(R (R Z6805 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2675,Z7815,Z2675,Z2675⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1010 u4 4),Z4536,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1974 37),(R (R Z6839 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u8 Z368 8),Z4050,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u8 Z1207 8),Z4692,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2257 108),Z6951,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z2946⟩,⟨⟨Z669,Z4200,Z669,Z669⟩,⟨(R u91 Z1426 91),Z5539,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z7209,Z2414,Z2414⟩,(R Z3207 u94 94)⟩,⟨⟨Z790,Z4382,Z790,Z790⟩,⟨Z1735,(R (R Z6754 u4 4) u68 68),Z1735,Z1735⟩,⟨Z2584,Z7509,Z2584,Z2584⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3743,Z35,Z35⟩,⟨(R Z1041 u68 68),Z4578,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z6858 u4 4) u68 68),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,⟨(R (R Z1250 u72 72) u120 120),Z5011,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2273 108),Z7025,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z702,Z4244,Z702,Z702⟩,⟨(R u27 Z1554 27),Z5738,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2456 u44 44),(R (R Z7296 u30 30) u94 94),(R Z2456 u44 44),(R Z2456 u44 44)⟩,(R Z3263 u123 123)⟩,⟨⟨Z816,Z4420,Z816,Z816⟩,⟨Z1818,(R (R Z6773 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2623,Z7662,Z2623,Z2623⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z4614,Z1114,Z1114⟩,⟨(R Z2141 u44 44),(R (R Z6881 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u56 Z2861 56)⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,⟨(R Z1357 u89 89),Z5246,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2320 101),Z7083,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u108 Z3097 108)⟩,⟨⟨Z733,Z4280,Z733,Z733⟩,⟨(R u91 Z1596 91),(R (R Z6715 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2476,Z7368,Z2476,Z2476⟩,(R u56 Z3279 56)⟩,⟨⟨Z898,Z4458,Z898,Z898⟩,⟨(R u37 Z1885 37),(R (R Z6791 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2654 56),Z7736,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3524⟩⟩,⟨⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1173,Z4652,Z1173,Z1173⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6921 u30 30) u94 94),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u56 Z2877 56)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4156,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨Z2368,Z7170,Z2368,Z2368⟩,Z3155⟩,⟨⟨Z773,Z4320,Z773,Z773⟩,⟨Z1652,(R (R Z6734 u4 4) u68 68),Z1652,Z1652⟩,⟨Z2553,(R (R Z7442 u30 30) u94 94),Z2553,Z2553⟩,(R Z3312 u120 120)⟩,⟨⟨Z932,Z4504,Z932,Z932⟩,⟨(R u37 Z1910 37),(R (R Z6821 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2682,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1015 u4 4),Z4548,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1988 101),(R (R Z6844 u4 4) u68 68),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u8 Z377 8),Z4058,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4704,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u108 Z2261 108),Z6980,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z673,Z4210,Z673,Z673⟩,⟨(R u91 Z1430 91),Z5606,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,(R (R Z7239 u30 30) u94 94),Z2430,Z2430⟩,Z3211⟩,⟨⟨(R u8 Z794 8),Z4390,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1761 u102 102),(R (R Z6759 u4 4) u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2588,(R (R Z7519 u30 30) u94 94),Z2588,Z2588⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4586,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z6862 u4 4) u68 68),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u56 Z2813 56)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z7038,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z710,Z4252,Z710,Z710⟩,⟨(R u27 Z1564 27),Z5744,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,Z7301,Z2463,Z2463⟩,Z3267⟩,⟨⟨(R Z825 u72 72),Z4430,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1830,(R (R Z6777 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2632,Z7682,Z2632,Z2632⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z4622,Z1140,Z1140⟩,⟨Z2148,Z6885,Z2148,Z2148⟩,(R u56 Z2865 56)⟩,⟨⟨(R u91 Z541 91),Z4132,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1365 27),Z5257,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2330,Z7092,Z2330,Z2330⟩,(R u57 Z3106 57)⟩,⟨⟨Z753,Z4288,Z753,Z753⟩,⟨Z1626,(R (R (R (R Z6720 u4 4) u30 30) u68 68) u94 94),Z1626,Z1626⟩,⟨(R u108 Z2480 108),(R (R Z7400 u30 30) u94 94),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3283⟩,⟨⟨Z910,Z4466,Z910,Z910⟩,⟨(R u101 Z1896 101),(R (R Z6796 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2659 56),Z7765,(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3543⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3864,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1183,Z4664,Z1183,Z1183⟩,⟨(R u108 Z2201 108),Z6926,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u56 Z2882 56)⟩,⟨⟨Z603,Z4164,Z603,Z603⟩,⟨(R u27 Z1398 27),Z5368,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2377 u102 102),Z7180,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3181 u30 30)⟩,⟨⟨Z777,Z4344,Z777,Z777⟩,⟨(R Z1656 u94 94),(R (R Z6740 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2562,Z7450,Z2562,Z2562⟩,(R Z3316 u120 120)⟩,⟨⟨Z936,Z4512,Z936,Z936⟩,⟨(R u37 Z1914 37),(R (R Z6826 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2689,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z4556,Z1026,Z1026⟩,⟨(R u101 Z1998 101),(R (R Z6848 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 Z2768 56)⟩,⟨⟨(R u65 Z437 65),Z4068,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1219 56),Z4724,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2265 108),(R (R Z6991 u30 30) u94 94),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z680,Z4218,Z680,Z680⟩,⟨(R (R Z1470 u25 25) u30 30),Z5684,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2437,Z7253,Z2437,Z2437⟩,Z3239⟩,⟨⟨Z800,Z4400,Z800,Z800⟩,⟨Z1786,(R (R Z6763 u4 4) u68 68),Z1786,Z1786⟩,⟨Z2592,Z7527,Z2592,Z2592⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1098 21),Z4594,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2100 121),(R (R Z6872 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2850⟩,⟨⟨Z498,Z4102,Z498,Z498⟩,⟨(R (R Z1329 u25 25) u30 30),Z5224,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u37 Z2291 37),Z7051,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z719,Z4264,Z719,Z719⟩,⟨(R u27 Z1572 27),Z5776,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2467 108),Z7335,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3271⟩,⟨⟨Z830,Z4438,Z830,Z830⟩,⟨(R u108 Z1849 108),(R (R (R (R Z6782 u4 4) u30 30) u68 68) u94 94),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2644 u123 123),(R (R Z7693 u30 30) u94 94),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3509⟩⟩,⟨⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R (R Z1146 u85 85) u94 94),Z4630,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2156 108),Z6902,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u91 Z555 91),Z4140,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5265,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2348,(R (R Z7124 u30 30) u94 94),Z2348,Z2348⟩,(R u121 Z3136 121)⟩,⟨⟨Z758,Z4296,Z758,Z758⟩,⟨Z1631,(R (R Z6725 u4 4) u68 68),Z1631,Z1631⟩,⟨(R u121 Z2516 121),Z7408,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3294⟩,⟨⟨Z921,Z4474,Z921,Z921⟩,⟨(R u101 Z1901 101),(R (R Z6801 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2664 56),Z7805,(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3568⟩⟩,⟨⟨⟨Z352,Z3875,Z352,Z352⟩,⟨(R Z1195 u85 85),Z4672,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2222 u123 123),Z6937,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z612 u68 68),Z4178,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1402 27),Z5379,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,Z7192,Z2382,Z2382⟩,Z3187⟩,⟨⟨Z781,Z4360,Z781,Z781⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6745 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2573,Z7465,Z2573,Z2573⟩,Z3326⟩,⟨⟨(R u91 Z967 91),Z4520,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z6830 u4 4) u30 30) u68 68) u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2696 u120 120),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z4530,Z989,Z989⟩,⟨(R u37 Z1971 37),(R (R (R (R Z6836 u4 4) u30 30) u68 68) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u8 Z362 8),Z3884,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1200 u85 85),Z4686,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2254 108),Z6943,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z665,Z4188,Z665,Z665⟩,⟨(R u91 Z1423 91),Z5535,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,(R (R Z7204 u30 30) u94 94),Z2403,Z2403⟩,Z3201⟩,⟨⟨(R u8 Z786 8),Z4372,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1712,(R (R Z6750 u4 4) u68 68),Z1712,Z1712⟩,⟨Z2580,Z7486,Z2580,Z2580⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u68 68),Z4568,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u8 Z2029 8),(R (R Z6854 u4 4) u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,⟨Z1232,Z4931,Z1232,Z1232⟩,⟨(R u108 Z2270 108),Z7013,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z698,Z4232,Z698,Z698⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5730,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨Z2449,Z7285,Z2449,Z2449⟩,(R Z3259 u123 123)⟩,⟨⟨Z810,Z4414,Z810,Z810⟩,⟨Z1813,(R (R Z6769 u4 4) u68 68),Z1813,Z1813⟩,⟨(R Z2618 u59 59),Z7543,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3439⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨Z2135,(R (R Z6878 u4 4) u68 68),Z2135,Z2135⟩,(R Z2857 u120 120)⟩,⟨⟨Z509,Z4116,Z509,Z509⟩,⟨(R (R Z1354 u89 89) u94 94),Z5236,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u101 Z2313 101),Z7077,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z724,Z4274,Z724,Z724⟩,⟨(R u91 Z1590 91),Z5860,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),Z7357,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3276⟩,⟨⟨Z883,Z4448,Z883,Z883⟩,⟨(R u108 Z1858 108),(R (R Z6788 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2651,(R (R Z7719 u30 30) u94 94),Z2651,Z2651⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z3854,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1161 21),Z4646,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2168,Z6915,Z2168,Z2168⟩,(R u56 Z2874 56)⟩,⟨⟨(R Z588 u44 44),Z4150,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1388 91),Z5296,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2355,Z7141,Z2355,Z2355⟩,(R u121 Z3144 121)⟩,⟨⟨Z768,Z4310,Z768,Z768⟩,⟨Z1649,(R (R Z6730 u4 4) u68 68),Z1649,Z1649⟩,⟨Z2537,(R (R Z7438 u30 30) u94 94),Z2537,Z2537⟩,Z3306⟩,⟨⟨Z929,Z4488,Z929,Z929⟩,⟨(R u37 Z1907 37),(R (R (R (R Z6818 u4 4) u30 30) u68 68) u94 94),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2676,Z7845,Z2676,Z2676⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1011,Z4542,Z1011,Z1011⟩,⟨(R u101 Z1985 101),(R (R Z6840 u4 4) u68 68),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u8 Z369 8),Z4052,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u56 Z1208 56),Z4698,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2258 108),Z6956,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z670,Z4202,Z670,Z670⟩,⟨(R u91 Z1427 91),Z5545,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,Z7211,Z2418,Z2418⟩,(R Z3208 u94 94)⟩,⟨⟨(R u8 Z791 8),Z4384,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1737,(R (R Z6755 u4 4) u68 68),Z1737,Z1737⟩,⟨Z2585,Z7510,Z2585,Z2585⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1044 21),Z4580,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z6859 u4 4) u68 68),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,Z2806⟩,⟨⟨Z475,Z4086,Z475,Z475⟩,⟨(R (R Z1251 u72 72) u120 120),Z5015,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2274 108),Z7032,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z704,Z4246,Z704,Z704⟩,⟨(R u27 Z1558 27),Z5740,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2457 u44 44),Z7297,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3264⟩,⟨⟨Z819,Z4424,Z819,Z819⟩,⟨Z1819,(R (R Z6774 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2626,Z7663,Z2626,Z2626⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z4616,Z1133,Z1133⟩,⟨(R u108 Z2144 108),(R (R Z6882 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u27 Z518 27),Z4124,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5251,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u101 Z2322 101),Z7085,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u108 Z3098 108)⟩,⟨⟨Z739,Z4282,Z739,Z739⟩,⟨(R u91 Z1597 91),(R (R Z6716 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,Z7383,Z2477,Z2477⟩,Z3280⟩,⟨⟨Z901,Z4460,Z901,Z901⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z6792 u4 4) u68 68),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2656,Z7739,Z2656,Z2656⟩,Z3525⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3861,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1180,Z4654,Z1180,Z1180⟩,⟨(R (R Z2194 u44 44) u59 59),Z6922,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u56 Z2878 56)⟩,⟨⟨Z592,Z4158,Z592,Z592⟩,⟨(R u27 Z1395 27),Z5341,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z7173,Z2371,Z2371⟩,Z3158⟩,⟨⟨Z774,Z4332,Z774,Z774⟩,⟨(R Z1653 u94 94),(R (R Z6736 u4 4) u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2554,Z7444,Z2554,Z2554⟩,Z3313⟩,⟨⟨Z933,Z4506,Z933,Z933⟩,⟨(R u37 Z1911 37),(R (R Z6823 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2683,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,Z4550,Z1016,Z1016⟩,⟨(R u101 Z1995 101),(R (R Z6845 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2753⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,⟨(R u56 Z1214 56),Z4706,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2262 108),(R (R Z6984 u30 30) u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z675,Z4212,Z675,Z675⟩,⟨Z1446,Z5611,Z1446,Z1446⟩,⟨Z2432,(R (R Z7242 u30 30) u94 94),Z2432,Z2432⟩,Z3219⟩,⟨⟨(R u8 Z795 8),Z4392,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1763 u102 102),(R (R Z6760 u4 4) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2589,(R (R Z7520 u30 30) u94 94),Z2589,Z2589⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4588,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2064,(R (R Z6869 u4 4) u68 68),Z2064,Z2064⟩,(R u56 Z2815 56)⟩,⟨⟨Z491,Z4094,Z491,Z491⟩,⟨Z1321,Z5196,Z1321,Z1321⟩,⟨(R u37 Z2281 37),(R (R Z7042 u30 30) u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3052⟩,⟨⟨Z712,Z4256,Z712,Z712⟩,⟨(R u27 Z1565 27),Z5745,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2464,Z7303,Z2464,Z2464⟩,Z3268⟩,⟨⟨(R Z827 u72 72),Z4432,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1845,(R (R Z6778 u4 4) u68 68),Z1845,Z1845⟩,⟨Z2639,Z7683,Z2639,Z2639⟩,Z3495⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3814,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4624,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2150,Z6886,Z2150,Z2150⟩,(R u56 Z2866 56)⟩,⟨⟨(R u91 Z544 91),Z4134,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1371 27),Z5261,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2340,Z7110,Z2340,Z2340⟩,(R u57 Z3111 57)⟩,⟨⟨Z754,Z4290,Z754,Z754⟩,⟨(R Z1627 u30 30),(R (R Z6721 u4 4) u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2481,Z7401,Z2481,Z2481⟩,(R u56 Z3284 56)⟩,⟨⟨Z913,Z4468,Z913,Z913⟩,⟨(R u101 Z1897 101),(R (R Z6797 u4 4) u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2660 56),Z7767,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3563⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3866,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1184,Z4666,Z1184,Z1184⟩,⟨(R u108 Z2203 108),Z6927,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u56 Z2884 56)⟩,⟨⟨(R u108 Z604 108),Z4166,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1399 27),Z5370,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2379 u102 102),Z7182,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3182 u30 30)⟩,⟨⟨Z778,Z4346,Z778,Z778⟩,⟨Z1657,(R (R Z6742 u4 4) u68 68),Z1657,Z1657⟩,⟨Z2568,Z7457,Z2568,Z2568⟩,Z3317⟩,⟨⟨(R u27 Z941 27),Z4514,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1915 37),(R (R Z6827 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2693,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,Z4558,Z1028,Z1028⟩,⟨(R u101 Z1999 101),(R (R Z6850 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2778⟩,⟨⟨(R u65 Z441 65),Z4070,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4726,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u108 Z2266 108),Z6995,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z682,Z4220,Z682,Z682⟩,⟨Z1489,Z5690,Z1489,Z1489⟩,⟨Z2438,Z7255,Z2438,Z2438⟩,Z3245⟩,⟨⟨Z804,Z4402,Z804,Z804⟩,⟨Z1787,(R (R Z6764 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2593,Z7531,Z2593,Z2593⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1099 21),Z4596,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2102 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2853 u120 120)⟩,⟨⟨Z504,Z4104,Z504,Z504⟩,⟨(R (R Z1330 u25 25) u30 30),Z5230,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u101 Z2304 101),(R (R Z7057 u30 30) u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R Z720 u94 94),Z4266,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1580 91),Z5777,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2468 108),(R (R Z7343 u30 30) u94 94),(R u108 Z2468 108),(R u108 Z2468 108)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4440,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1850,(R (R Z6783 u4 4) u68 68),Z1850,Z1850⟩,⟨(R Z2645 u123 123),(R (R Z7694 u30 30) u94 94),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3510⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3829,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1148,Z4638,Z1148,Z1148⟩,⟨(R u108 Z2157 108),(R (R Z6906 u30 30) u94 94),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u56 Z2870 56)⟩,⟨⟨(R u91 Z557 91),Z4142,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5266,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2350,(R (R Z7126 u30 30) u94 94),Z2350,Z2350⟩,(R u121 Z3137 121)⟩,⟨⟨Z759,Z4302,Z759,Z759⟩,⟨(R Z1632 u30 30),(R (R Z6726 u4 4) u68 68),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u121 Z2519 121),Z7426,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3297⟩,⟨⟨Z922,Z4478,Z922,Z922⟩,⟨(R u101 Z1902 101),(R (R Z6802 u4 4) u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2665 56),Z7810,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3569⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3876,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1196 u85 85),Z4674,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2250 108),Z6938,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z621,Z4180,Z621,Z621⟩,⟨(R u27 Z1403 27),Z5403,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z7194,Z2388,Z2388⟩,Z3192⟩,⟨⟨(R u8 Z782 8),Z4362,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6746 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2574,Z7479,Z2574,Z2574⟩,Z3327⟩,⟨⟨(R u91 Z971 91),Z4522,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1961 37),(R (R (R (R Z6831 u4 4) u30 30) u68 68) u94 94),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2698 u120 120),Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28719 ok28719)
