import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s29963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 109962840309806) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614601) (lf 14496981080) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 8781641055673546145818) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11544002692) (lf 3391845) (lf 11544002692) (lf 11544002692)) (node (lf 11879686309) (lf 7822257240352062128152) (lf 11879686309) (lf 11879686309)) (node (lf 9076798002144061472918) (lf 6493992579054663139336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248936145) (lf 8117459195324550135844) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715631349897) (lf 1116999920173121560) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 8265096200508301541416) (lf 1515699) (lf 1515699)) (node (lf 121510733455517) (lf 87970459942926) (lf 121510733455517) (lf 121510733455517)) (node (lf 113643749955258445950943320) (lf 8707836077074692112432) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122608365592719) (lf 1144037463741677664) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671697289372) (lf 806234502379896840) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 123709890961569) (lf 108861583835156) (lf 123709890961569) (lf 123709890961569)) (node (lf 70927023808577) (lf 9445804952201567518828) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 136352327729216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1925339) (lf 1044943977214443590) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 8707628902695739670560) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 7379454319987958022172) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426865737) (lf 8191120055436793167880) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153052362061512880) (lf 7674638261661448142890) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 102815008792731) (lf 1135014319756378152) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 9150368781461153497132) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932668993566) (lf 122055320911886) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 8389615675) (lf 129756331606096) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625612834976808796184) (lf 102264782405656) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 806237801317482510) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 8707836061681529323540) (lf 15772459235) (lf 15772459235)) (lf 17249050817))) (node (node (node (lf 4764852231) (lf 3162439) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034107016) (lf 136353804124246) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698569875) (lf 1112519965682810988) (lf 14698569875) (lf 14698569875)) (node (lf 15906726117) (lf 7674737335355692335136) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11215908654132681343016) (lf 7379454321087469649950) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136903762043033) (lf 122054918258696) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859763) (lf 7969930282029413957674) (lf 1859763) (lf 1859763))) (node (node (lf 10537361557) (lf 963877535123947578) (lf 10537361557) (lf 10537361557)) (node (lf 12416524441) (lf 9298167915131978907694) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 8781343814799604269076) (lf 70925010329693) (lf 70925010329693)) (node (lf 14020102025499227619420) (lf 130856782774366) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1008911880453079196) (lf 94568603549726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953526433) (lf 1062947929088426016) (lf 12953526433) (lf 12953526433)) (node (lf 134706081079461) (lf 7969732114849716273178) (lf 134706081079461) (lf 134706081079461)) (lf 3211529))) (node (node (node (lf 9740205152083657170950) (lf 3408215) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1053944579064422562) (lf 7822122132363240767512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1098997070630109332) (lf 6272586614173472079880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16040943791) (lf 8117333094534983532580) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 9297942731852075089960) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 8191327221019652587528) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 118759067680816) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454295) (lf 1117002671837872200) (lf 18144022454295) (lf 18144022454295)) (node (lf 12550840477) (lf 9150593976835685220424) (lf 12550840477) (lf 12550840477)) (node (lf 70925010214945) (lf 8117306064141126238228) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 9445804931310846591046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 936847140192911402) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394310) (lf 120956614574106) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424537)))) (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (node (lf 11342766215) (lf 126455514972206) (lf 11342766215) (lf 11342766215)) (node (lf 128107668971721) (lf 16577708126) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608659657) (lf 8781695098869074690074) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 148437156880390) (lf 3424615) (lf 148437156880390) (lf 148437156880390)) (node (lf 1417381) (lf 8265042148516679974936) (lf 1417381) (lf 1417381)) (node (lf 48934106603593) (lf 7969732104954111623176) (lf 48934106603593) (lf 48934106603593)) (node (lf 15906709713) (lf 8117540260117842952228) (lf 15906709713) (lf 15906709713))) (node (node (lf 6789122479188201341064) (lf 1144021518205829148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023609) (lf 8412724196293774934056) (lf 2023609) (lf 2023609)) (node (lf 1008927827197329564) (lf 7674584203072756809742) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 113643749955258445145505848) (lf 114362497499206) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104910) (lf 1144039662764933220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 891811141637423112) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441489) (lf 122055723565076) (lf 141302345441489) (lf 141302345441489)) (lf 70926889394241))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 123158724870216) (lf 92919941079177) (lf 92919941079177)) (node (lf 893021) (lf 1044949474772582480) (lf 893021) (lf 893021)) (node (lf 16846266603) (lf 8117360113933724549152) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384971407) (lf 9297915703657241051164) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526963769369) (lf 96766150443016) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007699) (lf 8707655929791062081578) (lf 1007699) (lf 1007699))) (node (node (lf 981871590655615122) (lf 954870335063883822) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 9150539918246993887276) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 140747018862606) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599003) (lf 122060286967896) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756967207516209176) (lf 117657945423896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 1044933529370951694) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 8707854076080038838292) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770506747171569856))) (node (node (node (lf 13355786375) (lf 3293511) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577880981547) (lf 136354475212896) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12544200349672429731860) (lf 78074452492296) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980484325) (lf 8117540257918819696672) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369129474381414440) (lf 6420241649148895789096) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 119311307448473) (lf 140746616209416) (lf 119311307448473) (lf 119311307448473)) (node (lf 8389599349) (lf 8191345254109859774506) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345243) (lf 1135014320964337722) (lf 14832345243) (lf 14832345243)) (node (lf 34638576050203) (lf 9371972905825460846638) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 87970862596116) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980599005) (lf 140753058660456) (lf 16980599005) (lf 16980599005))) (node (node (lf 2885984291) (lf 123155906297886) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933327044768) (lf 12013830180) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867797004452) (lf 7969759136447480545306) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326217))) (node (node (node (lf 110512261243017) (lf 3277145) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 6346436649659320827928) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232775721031) (lf 7674539163777948139528) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773485287) (lf 7969786163542802956324) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 48929945329673) (lf 15436636262) (lf 48929945329673) (lf 48929945329673)) (node (lf 11363716797751741530148) (lf 8412553059507934543912) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846151899) (lf 8191345235418162102280) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 129754184122416) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 1008922877850550356) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953493677) (lf 8265105231896812109908) (lf 12953493677) (lf 12953493677)) (node (lf 123710025212121) (lf 6494019607249497178132) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304358756543) (lf 8707854113463434182744) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517413531813) (lf 95669054717996) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852103) (lf 1153019922307088426) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 130852219371546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 117659824472116) (lf 11745419399) (lf 11745419399)) (node (lf 1044953874766045382) (lf 15839158380) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16712016101) (lf 7674584212968361459744) (lf 16712016101) (lf 16712016101))) (node (node (lf 11678113926) (lf 3195245) (lf 11678113926) (lf 11678113926)) (node (lf 1433647) (lf 8412670144302153367576) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 8781388844198808289288) (lf 66526963769431) (lf 66526963769431)) (node (lf 15906513073) (lf 8191345250811324891172) (lf 15906513073) (lf 15906513073))) (node (node (lf 7969822190145161576584) (lf 1144021518340046878) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564839) (lf 8486529186987256873000) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 8117333082440355627022) (lf 1826911) (lf 1826911)) (node (lf 141303956054201) (lf 127556637229126) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 35736342749213) (lf 1135043458626453624) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 1112507864343838728) (lf 8523341883) (lf 8523341883)) (node (lf 8302034753247350751392) (lf 140747421515796) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 141304359002305))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 139651399532616) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206729) (lf 1044956071842349148) (lf 15101206729) (lf 15101206729)) (node (lf 16040943787) (lf 114359947362336) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980732527781374738436) (lf 3506553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 7895981168451274506268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509781) (lf 8117360100739585015816) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007251) (lf 120957688315946) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 9372062976718496792620) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479638) (lf 8560226076996030562318) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16846250171) (lf 140751984918616) (lf 16846250171) (lf 16846250171))) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 16577101844) (lf 70922862469153) (lf 70922862469153)) (node (lf 64328745918501) (lf 8781650059574266019860) (lf 64328745918501) (lf 64328745918501)) (lf 3227907))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330785941) (lf 6051198663690790535176) (lf 121510330785941) (lf 121510330785941)) (node (lf 1957999) (lf 9445705831228323332128) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 13087522846) (lf 5838725143) (lf 5838725143)) (node (lf 11879686313) (lf 8412490009113151242280) (lf 11879686313) (lf 11879686313)) (node (lf 136904298930329) (lf 8191246156226359771144) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566565) (lf 8560289142783976652842) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319069) (lf 1008913531800387648) (lf 1319069) (lf 1319069)) (node (lf 12819325099) (lf 9371972909123995729972) (lf 12819325099) (lf 12819325099)) (node (lf 53332555800657) (lf 8560009907512451268628) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050845) (lf 7969930297422576746566) (lf 17249050845) (lf 17249050845))) (node (node (lf 15235063971) (lf 98967321215016) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 972875936809287716) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 96767358402586) (lf 61029942616135) (lf 61029942616135)) (lf 3260687))) (node (node (node (lf 7379454317793297612932) (lf 3293535) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686315) (lf 8412471985918548705304) (lf 11879686315) (lf 11879686315)) (node (lf 119311441748167) (lf 6272613635771236352008) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144045712696983726) (lf 114360215797796) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84628054252200188107210760) (lf 878297595049787416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12148056213) (lf 8412580081105698816040) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029675162) (lf 8560289124092278980616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974951) (lf 7969885249331675054128) (lf 974951) (lf 974951))) (node (node (lf 88521357582479) (lf 1035945575126450262) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980123805) (lf 9371954913417183887446) (lf 16980123805) (lf 16980123805)) (node (lf 123710025179345) (lf 8707628896098669903892) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445881521099733975230) (lf 8781650099156684619868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6641602578041397330052) (lf 117659287601196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964745) (lf 936847140595564592) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498665) (lf 8560181047596826542106) (lf 57731273498665) (lf 57731273498665)) (lf 3326235)))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 117660629778496) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 17181335680) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 93469226123296) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812111379) (lf 3260783) (lf 1812111379) (lf 1812111379)) (node (lf 61026049810447) (lf 8265105198911463276568) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526426882073) (lf 7305676339897124077576) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248690353) (lf 8781650068370359042084) (lf 17248690353) (lf 17248690353))) (node (node (lf 1270046982769180699) (lf 1008913530189774888) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2023591) (lf 9298275998224501112872) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 108861181181966) (lf 69825364418591) (lf 69825364418591)) (node (lf 9187586568371679461560) (lf 118761215164496) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 35736342732825) (lf 92369177608216) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 1062947927477813256) (lf 12953575599) (lf 12953575599)) (node (lf 9445746396616225063072) (lf 8191291198819703324692) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 17249050873))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 136353669906516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 1062977067421630568) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 127554087092256) (lf 1941613) (lf 1941613))) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 8264925057125391384604) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 108860778528776) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056419) (lf 130853293113386) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521685) (lf 1035935128759353396) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 8412616113201252728878) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915530088606) (lf 8781695092272004923406) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889607277) (lf 130856648556636) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454617) (lf 95667980976156) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806492703664302850080) (lf 16577200160) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 130307766132963) (lf 6272631660065350516762) (lf 130307766132963) (lf 130307766132963)) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 3391829) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 134705007206549) (lf 7969660047360073564168) (lf 134705007206549) (lf 134705007206549)) (node (lf 201219084509230) (lf 8707908125872637149216) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 14429659287) (lf 13087703092) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 8264925063722461151272) (lf 434227) (lf 434227)) (node (lf 9150593986187843240088) (lf 8117504215927661133832) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 7852564533) (lf 8781713122063677227050) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345237) (lf 954873085252239432) (lf 14832345237) (lf 14832345237)) (node (lf 9224227823600260169882) (lf 9371954901322555981888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555735073) (lf 90169885884436) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980484317) (lf 8560289158177139441734) (lf 16980484317) (lf 16980484317))) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (node (lf 1468229558448218118) (lf 1062947929356861476) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108608643271) (lf 8707655920994969059354) (lf 128108608643271) (lf 128108608643271)) (lf 3195157))) (node (node (node (lf 11544002692) (lf 3440993) (lf 11544002692) (lf 11544002692)) (node (lf 130303739125925) (lf 9150359763266782461976) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609976631495) (lf 8117288043145546956808) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040960177) (lf 127554355527716) (lf 16040960177) (lf 16040960177))) (node (node (lf 119307280507017) (lf 954870333587488792) (lf 119307280507017) (lf 119307280507017)) (node (lf 466967) (lf 8265042157312772997160) (lf 466967) (lf 466967)) (node (lf 68725987057693) (lf 9445804897225986129928) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023655) (lf 8560226095687728234544) (lf 2023655) (lf 2023655))) (node (node (lf 122608365609119) (lf 1026943873429831776) (lf 122608365609119) (lf 122608365609119)) (node (lf 16979959965) (lf 9372063005305799114848) (lf 16979959965) (lf 16979959965)) (node (lf 123710025113761) (lf 7674638249566820237332) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023841401) (lf 9445804943405474496604) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 13959299123) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 8117540254620284813338) (lf 66527500738633) (lf 66527500738633)) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 116559910174766) (lf 6912598055) (lf 6912598055)) (node (lf 128107668906183) (lf 16577658968) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196222757367775272) (lf 9445723842328297963546) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1171471) (lf 3457381) (lf 1171471) (lf 1171471)) (node (lf 11879686309) (lf 7822284261949826400280) (lf 11879686309) (lf 11879686309)) (node (lf 9076798001593970114710) (lf 90169080578056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248936113) (lf 8781541981979301953572) (lf 17248936113) (lf 17248936113))) (node (node (lf 119307817394313) (lf 878297595318222876) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564857) (lf 8412670153098246389800) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 8117288046444081840142) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 8560280138883256778800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7010483411371519295630) (lf 1035953271707844708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1135009372759752860) (lf 806241099449761800) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 141302345474257) (lf 114359142055956) (lf 141302345474257) (lf 141302345474257)) (lf 70927023611969))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 138551351017536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15705260226) (lf 1112516664597741638) (lf 15705260226) (lf 15705260226)) (node (lf 9150634525732254580904) (lf 9445498665645463912480) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 7822176177757792567324) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526426865689) (lf 8707628889501600137224) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153051262549885104) (lf 7969786166841337839658) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 120407194837147) (lf 1144021519011135528) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639465) (lf 8265006130714777223212) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 127552879132686) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523833403) (lf 130855843250256) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756950164884652056) (lf 105563317338136) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 12013649934) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 8781623037976501747732) (lf 15772475619) (lf 15772475619)) (lf 17249018081))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 1153051258992459884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980484331) (lf 7969885240535582031904) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369121227842879528) (lf 7822203200455068467230) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123709622493385) (lf 127552476479496) (lf 123709622493385) (lf 123709622493385)) (node (lf 1728691) (lf 8117504234619358806058) (lf 1728691) (lf 1728691))) (node (node (lf 10537361557) (lf 1008913531397734458) (lf 10537361557) (lf 10537361557)) (node (lf 16711622825) (lf 9371954891426951331886) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 6051252713483388846100) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768221) (lf 140752387571806) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079192) (lf 95668115193886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17248559265) (lf 1112518861070893088) (lf 17248559265) (lf 17248559265)) (node (lf 1099008067021611234) (lf 8117306067439661121562) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227913))) (node (node (node (lf 9740205152083657170948) (lf 3490135) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 6198817661073102192664) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 6493947543058389352456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114718439) (lf 96768029491236) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 9371729708147047514152) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 8560262102494514708488) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 120958090969136) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 1135017070347386952) (lf 18144022454287) (lf 18144022454287)) (node (lf 12550774941) (lf 8486529204579442917448) (lf 12550774941) (lf 12550774941)) (node (lf 106390194929471084095537184) (lf 8707601874500905631764) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138711704186634616894) (lf 8560262142076933308496) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 1044933531249999914) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 122056126218266) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490073)))) (node (node (node (node (lf 1161947396767268868) (lf 3162411) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15503532199) (lf 136351119769646) (lf 15503532199) (lf 15503532199)) (node (lf 119311039013001) (lf 15570722920) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712016103) (lf 8781713113267584204826) (lf 16712016103) (lf 16712016103))) (node (node (lf 148437157003279) (lf 3178857) (lf 148437157003279) (lf 148437157003279)) (node (lf 15906218149) (lf 9150485864056349065240) (lf 15906218149) (lf 15906218149)) (node (lf 66526426882133) (lf 8117306057544056471560) (lf 66526426882133) (lf 66526426882133)) (node (lf 15906709681) (lf 8191327236412815376420) (lf 15906709681) (lf 15906709681))) (node (node (lf 7969714099905612644488) (lf 878297595452440606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564851) (lf 8486511172588747358248) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520860) (lf 8117306060842591354894) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141303956283609) (lf 118760544075846) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8191210140627843072142) (lf 1117019164512288870) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 1112497968739041288) (lf 4362592287) (lf 4362592287)) (node (lf 123709622460577) (lf 127553281785876) (lf 123709622460577) (lf 123709622460577)) (lf 70926620958785))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 125357748158536) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 1062963873282097232) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 8560081971703559094304) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384938639) (lf 6420241642551826022428) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426767385) (lf 7305703361494888349704) (lf 66526426767385) (lf 66526426767385)) (node (lf 111830139851395718072385586) (lf 108863060230186) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952629915) (lf 1008913530592428078) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543129) (lf 9150593961442522431532) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 7674737325460087685134) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 127557845188696) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357631641) (lf 123155503644696) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581121) (lf 1062947927880466446) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8781641052375011262484) (lf 1876069) (lf 1876069)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 1342104577746755618) (lf 138553498501216) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 102762974726248130400632852) (lf 7674485120582419595272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906676909) (lf 8560262115688654241824) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 3309953) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 7379472340983537303592) (lf 11879702701) (lf 11879702701)) (node (lf 136903762026649) (lf 7674737322161552801800) (lf 136903762026649) (lf 136903762026649)) (node (lf 8121131109) (lf 8707854088174666743850) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345243) (lf 1144021520219095098) (lf 14832345243) (lf 14832345243)) (node (lf 67623924883483) (lf 9150620984139798331438) (lf 67623924883483) (lf 67623924883483)) (node (lf 70925010329681) (lf 7305631310497920057364) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 130857722298476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2886000675) (lf 125354929586206) (lf 2886000675) (lf 2886000675)) (node (lf 1630403) (lf 16577232932) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 8117333089037425393690) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162383))) (node (node (node (lf 756688309476966532) (lf 3162463) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416805) (lf 7379454317788934766616) (lf 59926672416805) (lf 59926672416805)) (node (lf 103367511432038939215151174) (lf 7969687068957837836296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 131407411994799) (lf 8117360116132747804708) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48930482233353) (lf 16644595832) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363716797751741530132) (lf 9371783751342576058408) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967070875) (lf 8560280116893024223240) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 130853695766576) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550765582) (lf 1135023667417153620) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953493661) (lf 9150548947436481200212) (lf 12953493661) (lf 12953493661)) (node (lf 123710025212113) (lf 93468420816916) (lf 123710025212113) (lf 123710025212113)) (node (lf 140203773386943) (lf 8781641089758406606936) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692598437) (lf 98967589650476) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 12013928496) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 140747824168986) (lf 1908841) (lf 1908841)) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 126455917625396) (lf 15503581351) (lf 15503581351)) (node (lf 972891882211819656) (lf 15838666860) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15638241481) (lf 8117306070738196004896) (lf 15638241481) (lf 15638241481))) (node (node (lf 11678236815) (lf 3162479) (lf 11678236815) (lf 11678236815)) (node (lf 26941189349391) (lf 9150539907251877609496) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332287348761) (lf 9445471630853560107016) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248886993) (lf 8707854084876131860516) (lf 17248886993) (lf 17248886993))) (node (node (lf 7969822190145161560200) (lf 878307491728326696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564823) (lf 9150611973642008690728) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 8560054940210190172174) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445854497302812360920) (lf 129755660517446) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 53328528793629) (lf 1144050657881211000) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 990890333439754248) (lf 8523341871) (lf 8523341871)) (node (lf 9445746397716005191840) (lf 8117459186528457113620) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249067257))) (node (node (node (lf 1351813) (lf 3522875) (lf 1351813) (lf 1351813)) (node (lf 128104447385737) (lf 117661971955796) (lf 128104447385737) (lf 128104447385737)) (node (lf 15034097864) (lf 1112516666208354398) (lf 15034097864) (lf 15034097864)) (node (lf 15772442795) (lf 118757993938976) (lf 15772442795) (lf 15772442795))) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781442908838841073806) (lf 8264916049926136627228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441764553) (lf 8191147077034557440008) (lf 119311441764553) (lf 119311441764553)) (node (lf 2007219) (lf 122057199960106) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 900827139937992756) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 8265006131814288850990) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 8117540248023215046670) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16846119099) (lf 122060555403356) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705568816) (lf 1062947928685772826) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13134604257418583777378) (lf 8781713109969049321492) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260675))) (node (node (node (lf 13356032135) (lf 3260753) (lf 13356032135) (lf 13356032135)) (node (lf 129204361732267) (lf 136354877866086) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007239381) (lf 6493920521460625080328) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438291503) (lf 8191345248612301635616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 13087604776) (lf 10268893331) (lf 10268893331)) (node (lf 12953460909) (lf 9297933724652820332584) (lf 12953460909) (lf 12953460909)) (node (lf 136903761928345) (lf 8560181037701221892104) (lf 136903761928345) (lf 136903761928345)) (node (lf 8389566549) (lf 8781650071668893925418) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832378013) (lf 1035935129564659776) (lf 14832378013) (lf 14832378013)) (node (lf 12550758555) (lf 8265042170506912530496) (lf 12550758555) (lf 12550758555)) (node (lf 70925010313305) (lf 8707583860102396117012) (lf 70925010313305) (lf 70925010313305)) (node (lf 139104664527069) (lf 8560226107782356140102) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 990890335318802468) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 7674638252865355120666) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293455))) (node (node (node (lf 900812294652502150) (lf 3318163) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577771) (lf 6420241640352802766872) (lf 130304007577771) (lf 130304007577771)) (node (lf 122610110881991) (lf 87970057289736) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040960233) (lf 118758262374436) (lf 16040960233) (lf 16040960233))) (node (node (lf 88520954929301) (lf 878304192119652376) (lf 88520954929301) (lf 88520954929301)) (node (lf 16443154581) (lf 9150449844055423057960) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 8781650052977196253192) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 8117459201921619902512) (lf 974935) (lf 974935))) (node (node (lf 122606352326807) (lf 1117010368419266646) (lf 122606352326807) (lf 122606352326807)) (node (lf 12148121757) (lf 9150612004428334268512) (lf 12148121757) (lf 12148121757)) (node (lf 141302345490649) (lf 8781415872393642328084) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881518900173848766) (lf 9445732885811436437596) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412526040113757855906) (lf 123156845821996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 1112507867028193328) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 7969930273233320935450) (lf 66527500755017) (lf 66527500755017)) (lf 3359007)))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 123158187999296) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874766045320) (lf 17181892736) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16712016073) (lf 7305676353091263610912) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 97318524510351) (lf 9150548914451132366872) (lf 97318524510351) (lf 97318524510351)) (node (lf 53332287332425) (lf 7674611221371986198536) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153052362330144944) (lf 8781713118765142343716) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1270046982634954770) (lf 1026927928699289640) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 2023575) (lf 9372080988917983051816) (lf 2023575) (lf 2023575)) (node (lf 1576329145255452758) (lf 114358739402766) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 9445854497302006923448) (lf 120960238452816) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 53328528777241) (lf 94568200896536) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 1071955126732570632) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 8560226080294565445652) (lf 1859683) (lf 1859683)) (lf 141304224751841))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 8560081976655523119240) (lf 123159664394326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14698586323) (lf 1071984266676387944) (lf 14698586323) (lf 14698586323)) (node (lf 8389501029) (lf 129753110380576) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 8265006121918684200988) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622509721) (lf 114358336749576) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056403) (lf 140748897910826) (lf 2056403) (lf 2056403))) (node (node (lf 10805813403) (lf 1116999922052169780) (lf 10805813403) (lf 10805813403)) (node (lf 12953526441) (lf 8486403089496225153070) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 84672327663636) (lf 1843297) (lf 1843297)) (node (lf 70926889492573) (lf 140752253354076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 864779649745649816) (lf 109961632350236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575585) (lf 1112497970349654048) (lf 12953575585) (lf 12953575585)) (node (lf 128108474425509) (lf 6493992588950267789338) (lf 128108474425509) (lf 128108474425509)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053937981860438178) (lf 5829873772398985314328) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1098999269854716114) (lf 8117233999950018412552) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1648386740300070958) (lf 6494019616045590200356) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10671546515) (lf 13087752250) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 8412499016312405999656) (lf 483379) (lf 483379)) (node (lf 9150593986187843141784) (lf 8191291192222633558024) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980582645) (lf 9445804915917683802154) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345237) (lf 963880284506996808) (lf 14832345237) (lf 14832345237)) (node (lf 12953542829) (lf 8265105225299742343240) (lf 12953542829) (lf 12953542829)) (node (lf 70925010313249) (lf 7305649324896429572116) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131228) (lf 9445732873716808532038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468229559387742214) (lf 1071955128611618852) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 131407277777095) (lf 108861986488346) (lf 131407277777095) (lf 131407277777095)) (lf 3227925))) (node (node (node (lf 1278084) (lf 3490145) (lf 1278084) (lf 1278084)) (node (lf 1417387) (lf 7084333434206809341976) (lf 1417387) (lf 1417387)) (node (lf 9076798002144061571270) (lf 8560009900915381501960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248936169) (lf 129753378816036) (lf 17248936169) (lf 17248936169))) (node (node (lf 101715631349909) (lf 963877532842246168) (lf 101715631349909) (lf 101715631349909)) (node (lf 516135) (lf 8412616109902717845544) (lf 516135) (lf 516135)) (node (lf 68725718556701) (lf 81373390077966) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023639) (lf 8117540266714912718896) (lf 2023639) (lf 2023639))) (node (node (lf 87421577519247) (lf 1035951072684589152) (lf 87421577519247) (lf 87421577519247)) (node (lf 864793395117523100) (lf 9372081019704308629600) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 141302345490593) (lf 7969786154746709934100) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 9445777922907221852254) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113757855876) (lf 138550008840236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57730333745161) (lf 13960110160) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 8707836064980064206874) (lf 66527500738601) (lf 66527500738601)) (lf 3277089))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 123156980039726) (lf 11342766243) (lf 11342766243)) (node (lf 119310502125705) (lf 14765416540) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196222757233557544) (lf 8560289133987883630618) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1215997190170861574) (lf 3539301) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1450157) (lf 7822320290746845429784) (lf 1450157) (lf 1450157)) (node (lf 1777753) (lf 7305649318299359805448) (lf 1777753) (lf 1777753)) (node (lf 16040730801) (lf 7969930278730879074340) (lf 16040730801) (lf 16040730801))) (node (node (lf 119309428072601) (lf 963877533110681628) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515687) (lf 9298113868637915480104) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 8560009904213916385294) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950812216) (lf 8781641067768174051376) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191075032088930599054) (lf 1117018065000661092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135012671294636188) (lf 12013600776) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 123709890896033) (lf 118757188632596) (lf 123709890896033) (lf 123709890896033)) (lf 70926889590881))) (node (node (node (lf 1409359877) (lf 3473717) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826474012186542088) (lf 139650862661696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 761937) (lf 1062958375723958342) (lf 761937) (lf 761937)) (node (lf 16040960235) (lf 96767761055776) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769417) (lf 8781415865796572561416) (lf 66526963769417) (lf 66526963769417)) (node (lf 958547) (lf 8117360119431282688042) (lf 958547) (lf 958547))) (node (node (lf 102814874558611) (lf 1035935128222482476) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639449) (lf 8265042159511796252716) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 129751902421006) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114833147) (lf 140751448047696) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 109961363914776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 16577052686) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 9445705824631253565460) (lf 15504007331) (lf 15504007331)) (lf 17249018049))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 125359358771296) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 1153052358504087662) (lf 1744981) (lf 1744981)) (node (lf 15906726061) (lf 7969930276531855818784) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381430828) (lf 8265006123018195828766) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709622493337) (lf 129751499767816) (lf 123709622493337) (lf 123709622493337)) (node (lf 9224480056518695862450) (lf 8560262121186212380714) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230805) (lf 1035935129162006586) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622809) (lf 8486529190285791756334) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 6272613642368306118676) (lf 53332690018385) (lf 53332690018385)) (node (lf 139105067180253) (lf 129757942218856) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453062808) (lf 116558836432926) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 806237802793877540) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041039229092) (lf 6494019610548032061466) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260681))) (node (node (node (lf 92919001325703) (lf 3178841) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131685) (lf 6420178589958019465240) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269854716052) (lf 84671522357256) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16040911023) (lf 7305703376888051138596) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619751945) (lf 15033983072) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 8707836055084459556872) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 122057602613296) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 1144024269602144328) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980074669) (lf 9150611991234194735176) (lf 16980074669) (lf 16980074669)) (node (lf 106390194929471083827036192) (lf 8781388850795878055956) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304358985951) (lf 8191345279398627213400) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 1062947929759514666) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 127553684439066) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522841)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 139649654702126) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035209) (lf 16577790056) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 6493992592248802672672) (lf 15638257865) (lf 15638257865))) (node (node (lf 1215997190170861574) (lf 3211625) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15906218149) (lf 7896161310237346398232) (lf 15906218149) (lf 15906218149)) (node (lf 48934106603545) (lf 8191093033839028895752) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248919761) (lf 8707836070477622345764) (lf 17248919761) (lf 17248919761))) (node (node (lf 7969822190145161576596) (lf 1008913529518686238) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466535) (lf 9150593959243499175976) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703452) (lf 93468018163726) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 136905641238745) (lf 120959567364166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140077751713934) (lf 1135033563021803622) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 936847137911209992) (lf 8523358271) (lf 8523358271)) (node (lf 141302345441441) (lf 129752305074196) (lf 141302345441441) (lf 141302345441441)) (lf 14167680481138641207360))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 126457259802696) (lf 97318121808009) (lf 97318121808009)) (node (lf 6510223433) (lf 990910677290549336) (lf 6510223433) (lf 6510223433)) (node (lf 16040943843) (lf 8781442900588476366880) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458745999) (lf 7379472334386467536924) (lf 131404458745999) (lf 131404458745999)) (node (lf 103971162662587912732344344) (lf 7674638242969750470664) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056437) (lf 114360618450986) (lf 2056437) (lf 2056437))) (node (node (lf 981886983818403986) (lf 1035935128356700206) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120705081) (lf 8486529189186280128556) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 8117459183229922230286) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 129756868477016) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910173) (lf 125354526933016) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 1071955127135223822) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520101) (lf 9445723839029763080212) (lf 59930162520101) (lf 59930162520101)) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880973346) (lf 139653010145376) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 12544308438262711230484) (lf 8117206978352254140424) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16980484269) (lf 8707836068278599090208) (lf 16980484269) (lf 16980484269))) (node (node (lf 2080579607) (lf 13087473688) (lf 2080579607) (lf 2080579607)) (node (lf 11879702697) (lf 7822194198753371848744) (lf 11879702697) (lf 11879702697)) (node (lf 136904298930377) (lf 7969885227341442498568) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131093) (lf 8781641064469639168042) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813397) (lf 900827140743299136) (lf 10805813397) (lf 10805813397)) (node (lf 11585104751532957909034) (lf 8412724202890844700724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689952801) (lf 7674566191972782178324) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224653533) (lf 140753327095916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11208532131) (lf 94569274638376) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 891811143516471332) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 8560054946807259938842) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211535))) (node (node (node (lf 900803497552822404) (lf 3211615) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 7822176175558769311768) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 8117261021547782684680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 8191147092427720228900) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252200188107210772) (lf 16913031292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568007182266614972436) (lf 7379562412976084877352) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 8781641045777941495816) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 140749300564016) (lf 991351) (lf 991351))) (node (node (lf 88521357615247) (lf 1008923977362178134) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953428125) (lf 9150593983432754987092) (lf 12953428125) (lf 12953428125)) (node (lf 141302345490653) (lf 7969759133148945661972) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 8707908156658962727000) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229469349) (lf 105564659515436) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 16577331248) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 7674737332057157451802) (lf 66527500755045) (lf 66527500755045)) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 109964048269376) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747592) (lf 16577822828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241449) (lf 8707601881097975398432) (lf 15638241449) (lf 15638241449))) (node (node (lf 95668115988614) (lf 3211631) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026184060971) (lf 9298113859841822457880) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526426882121) (lf 6494019600652427411464) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248886961) (lf 8781641061171104284708) (lf 17248886961) (lf 17248886961))) (node (node (lf 1269787) (lf 900827139132686376) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 9371972902526925963304) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 96766553096206) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445854497302812360888) (lf 130855172161606) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528793625) (lf 85772107743256) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 1044933528968298504) (lf 8523341855) (lf 8523341855)) (node (lf 9445746397716005126304) (lf 8781541973183208931348) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249067233))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 123159530176596) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 1062971569863491678) (lf 1728595) (lf 1728595)) (node (lf 16846250155) (lf 120957017227296) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651726) (lf 8486276978811053899804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441764505) (lf 8707655911099364409352) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056439) (lf 127554758180906) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 963877534721294388) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 8412580084404233699374) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479582) (lf 8560280120191559106574) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9372081034554964132026) (lf 127558113624156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123708011454623) (lf 92369446043676) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705568800) (lf 806234503990509600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 107598678076773038304280612) (lf 9445804903823055896596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293443))) (node (node (node (lf 1122313) (lf 3293521) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 138555109113976) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510599237781) (lf 81372987424776) (lf 121510599237781) (lf 121510599237781)) (node (lf 201219084509286) (lf 8560280130087163756576) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 10671562903) (lf 13087637548) (lf 10671562903) (lf 10671562903)) (node (lf 12953460905) (lf 6641611585233067819048) (lf 12953460905) (lf 12953460905)) (node (lf 9150593986187843240136) (lf 9445624753240890982408) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 8389566517) (lf 8781695107665167712298) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378013) (lf 1116999922857476160) (lf 14832378013) (lf 14832378013)) (node (lf 16845856939) (lf 9150593972437638709312) (lf 16845856939) (lf 16845856939)) (node (lf 53332555800609) (lf 8781370836397368541204) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980549869) (lf 8117540278809540624454) (lf 16980549869) (lf 16980549869))) (node (node (lf 15235113123) (lf 105564391079976) (lf 15235113123) (lf 15235113123)) (node (lf 1468229559387750471) (lf 990882085961695268) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 108203214755541699262988326) (lf 7969786158045244817434) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326223))) (node (node (node (lf 900812294652502148) (lf 3342687) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11611234469) (lf 7822194189957278826520) (lf 11611234469) (lf 11611234469)) (node (lf 122610110881943) (lf 7305631303900850290696) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248936173) (lf 120957285662756) (lf 17248936173) (lf 17248936173))) (node (node (lf 88520954929289) (lf 878307490654584856) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 9371810772940340330536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057749) (lf 8781695088973470040072) (lf 68725987057749) (lf 68725987057749)) (node (lf 2040055) (lf 7969930285327948841008) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282383) (lf 1135024766928781398) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980025517) (lf 9150621011627589025888) (lf 16980025517) (lf 16980025517)) (node (lf 123710025179297) (lf 9445498659048394145812) (lf 123710025179297) (lf 123710025179297)) (node (lf 9408965512754617893054) (lf 8781695135152958406748) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412490009117514285188) (lf 125355869110316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 1112511165563125808) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500754985) (lf 8117504225823265783834) (lf 66527500754985) (lf 66527500754985)) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 125357211287616) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 936857586157355078) (lf 1794243) (lf 1794243)) (node (lf 16712016041) (lf 8117333092335960277024) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221931) (lf 9150593950447406153752) (lf 131403519221931) (lf 131403519221931)) (node (lf 66526963769429) (lf 7969759126551875895304) (lf 66526963769429) (lf 66526963769429)) (node (lf 1071986469257216176) (lf 9445795905419894161444) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1270046982769172498) (lf 1035935127954047016) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 9076653869361316282518) (lf 7379481350381815316524) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1576312652513853470) (lf 118756785979406) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 2056315) (lf 122059750096976) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293661) (lf 95667712540696) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 1153019920025387016) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 8117540251321749930004) (lf 6913040483) (lf 6913040483)) (lf 141304224751809))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 125358687682646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14698602707) (lf 1153049059969204328) (lf 14698602707) (lf 14698602707)) (node (lf 68726792429613) (lf 130852622024736) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 9298167905236374257692) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762043081) (lf 118756383326216) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056371) (lf 8117459198623085019178) (lf 2056371) (lf 2056371))) (node (node (lf 10805813403) (lf 1135014320561684532) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 9150485876150976970798) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051161) (lf 7674539170375017906196) (lf 53332690051161) (lf 53332690051161)) (node (lf 68727329366109) (lf 127558247841886) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1008894837821505688) (lf 123155772080156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115691323553) (lf 990890335050367008) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497681061) (lf 90170288537626) (lf 130307497681061) (lf 130307497681061)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053944579064430763) (lf 6346382606463792283672) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 990910679573217428) (lf 8707529810309797806088) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16040943847) (lf 93469494558756) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 8486285992607378423848) (lf 1482931) (lf 1482931)) (node (lf 9150593986187708924056) (lf 8560226073697495678984) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114405) (lf 108863462883376) (lf 16712114405) (lf 16712114405))) (node (node (lf 1810589) (lf 1026930679290298440) (lf 1810589) (lf 1810589)) (node (lf 12953542813) (lf 9150548940839411433544) (lf 12953542813) (lf 12953542813)) (node (lf 53332287299617) (lf 7674584206371291693076) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 9445777909713082318918) (lf 2089087) (lf 2089087))) (node (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575462789314) (lf 1153019921904435236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407143526599) (lf 114359544709146) (lf 131407143526599) (lf 131407143526599)) (lf 3277077))) (node (node (node (lf 1409156) (lf 3514795) (lf 1409156) (lf 1409156)) (node (lf 15906218155) (lf 7822203197156533583896) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061571222) (lf 8707583853505326350344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040927441) (lf 130852890460196) (lf 16040927441) (lf 16040927441))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 101715094446217) (lf 101715094446217)) (node (lf 516119) (lf 8486403086197690269736) (lf 516119) (lf 516119)) (node (lf 123709890978005) (lf 8117234003248553295886) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 8191327243009885143088) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 1117015865977405536) (lf 122606218076303) (lf 122606218076303)) (node (lf 1135012671697354924) (lf 9150621013826612281444) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 123709890961617) (lf 8117360107336654782484) (lf 123709890961617) (lf 123709890961617)) (node (lf 70927023841345) (lf 8781713150650979549278) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 13959618640) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731139051561) (lf 8191345245313766752282) (lf 57731139051561) (lf 57731139051561)) (lf 3326241))))) (node (node (node (node (node (lf 286727) (lf 3457321) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 125356003328046) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 14899634270) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257893) (lf 8781650062872800903194) (lf 15638257893) (lf 15638257893))) (node (node (lf 148436083138566) (lf 3359079) (lf 148436083138566) (lf 148436083138566)) (node (lf 15906250925) (lf 7896107267041817853976) (lf 15906250925) (lf 15906250925)) (node (lf 53332287348821) (lf 7674584199774221926408) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248919785) (lf 8117504231320823922724) (lf 17248919785) (lf 17248919785))) (node (node (lf 119309428007049) (lf 1008913529384468508) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515671) (lf 8412679160297501147176) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520916) (lf 90169483231246) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 113643491687329514818043960) (lf 8781650074967428808752) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843104918) (lf 1135032463510175844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 16577003528) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 120956211920916) (lf 141302345474209) (lf 141302345474209)) (lf 70926889590849))) (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826477860678582280) (lf 117661166649416) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 893009) (lf 1153030368271532102) (lf 893009) (lf 893009)) (node (lf 15906726115) (lf 7969786161343779700768) (lf 15906726115) (lf 15906726115))) (node (node (lf 29138736029715) (lf 3375481) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015105904783) (lf 8412471988117571960860) (lf 105015105904783) (lf 105015105904783)) (node (lf 53332287234073) (lf 9445498652451324379144) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007715) (lf 8560081977201117233194) (lf 1007715) (lf 1007715))) (node (node (lf 837756402579759250) (lf 1116999921515298860) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639541) (lf 8265096202707324796972) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 130851414065166) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599019) (lf 120960775323736) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516225560) (lf 116558433779736) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325167) (lf 936847138313863182) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 8560280123490093989908) (lf 15772442787) (lf 15772442787)) (lf 17248821441))) (node (node (node (lf 11208302727) (lf 3260743) (lf 11208302727) (lf 11208302727)) (node (lf 1342097980676988962) (lf 126458870415456) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 51133264076821) (lf 5460875831733246869512) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104127639725) (lf 8191291205416773091360) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369129474381430824) (lf 8265096195010743402526) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 136903762026697) (lf 130851011411976) (lf 136903762026697) (lf 136903762026697)) (node (lf 2007157) (lf 8707836073776157229098) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 1116999922454822970) (lf 1286299) (lf 1286299)) (node (lf 1531963) (lf 9150611976940543574062) (lf 1531963) (lf 1531963)) (node (lf 70925010329689) (lf 6493974571253223391252) (lf 70925010329689) (lf 70925010329689)) (node (lf 16980599021) (lf 130857453863016) (lf 16980599021) (lf 16980599021))) (node (node (lf 1335331) (lf 117658348077086) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 806241101328810020) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062977070778040484) (lf 93468823470106) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293449))) (node (node (node (lf 92919001325701) (lf 3227993) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416811) (lf 7822131139562495524888) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 7305604282303086018568) (lf 1761367) (lf 1761367)) (node (lf 17114718383) (lf 7674638258362913259556) (lf 17114718383) (lf 17114718383))) (node (node (lf 48930482233365) (lf 15302418532) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339638464533) (lf 8412526037910170271784) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967070931) (lf 8781623031379431981064) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 127555160834096) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165839) (lf 963886881576763476) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980074653) (lf 9150620998433449492552) (lf 16980074653) (lf 16980074653)) (node (lf 106390194929469984315408416) (lf 9445471637450629873684) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 141304358887647) (lf 8560280160873489334360) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 95119098552483) (lf 139649252048936) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 1071955129014272042) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 129752707727386) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 109963242962996) (lf 15503515811) (lf 15503515811)) (node (lf 128107668906121) (lf 15838576691) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257833) (lf 90170691190816) (lf 15638257833) (lf 15638257833))) (node (node (lf 10604372102) (lf 3309929) (lf 10604372102) (lf 10604372102)) (node (lf 1941677) (lf 8265096191712208519192) (lf 1941677) (lf 1941677)) (node (lf 53332287348809) (lf 8707601867903835865096) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248919729) (lf 8781623046772594769956) (lf 17248919729) (lf 17248919729))) (node (node (lf 7969822186296669536392) (lf 1135014319085289502) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466519) (lf 9298167911833444024360) (lf 1466519) (lf 1466519)) (node (lf 1135030266232471708) (lf 7674611224670521081870) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141303956185305) (lf 122059079008326) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1318945) (lf 1144040762276560998) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 972875934930239496) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 130851816718356) (lf 141302345375905) (lf 141302345375905)) (lf 17249067261))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 136352864600136) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580936) (lf 1112510068735836248) (lf 184724396580936) (lf 184724396580936)) (node (lf 16846282987) (lf 108862389141536) (lf 16846282987) (lf 16846282987))) (node (node (lf 83417800140907063963435012) (lf 3473785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010555477762724118670) (lf 7822194192156302082076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103972048137830297584074776) (lf 7969786148149640167432) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007267) (lf 118758665027626) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952621714) (lf 1116999921649516590) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639529) (lf 9150611975841031946284) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 8117504219226196017166) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 130856380121176) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954589) (lf 136349643374616) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737953509409) (lf 1153019920428040206) (lf 35737953509409) (lf 35737953509409)) (node (lf 59930430971941) (lf 8560289130689348747284) (lf 59930430971941) (lf 59930430971941)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (node (lf 96218878664867) (lf 126459138850916) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510599237843) (lf 5903624711100845686792) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135037413930598572) (lf 8781623044573571514400) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838675991) (lf 13087506460) (lf 5838675991) (lf 5838675991)) (node (lf 12953460911) (lf 8264916056523206393896) (lf 12953460911) (lf 12953460911)) (node (lf 123709622395033) (lf 8117459179931387346952) (lf 123709622395033) (lf 123709622395033)) (node (lf 8121131061) (lf 9445723851124390985770) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805813397) (lf 963877535526600768) (lf 10805813397) (lf 10805813397)) (node (lf 11585104751532957909018) (lf 9150611980239078457396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329633) (lf 8117288049742616723476) (lf 70925010329633) (lf 70925010329633)) (node (lf 17249050861) (lf 140753461313646) (lf 17249050861) (lf 17249050861))) (node (node (lf 11476967587) (lf 95668786282536) (lf 11476967587) (lf 11476967587)) (node (lf 1859779) (lf 936847139790258212) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 8781415875692177211418) (lf 1892455) (lf 1892455)) (lf 3244303))) (node (node (node (lf 900812293645844612) (lf 3277151) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879686315) (lf 8264898033328603856920) (lf 11879686315) (lf 11879686315)) (node (lf 122610110882003) (lf 8781343808202534502408) (lf 122610110882003) (lf 122610110882003)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84628054252196339615170568) (lf 17047249022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416622757) (lf 8265006128515753967656) (lf 12416622757) (lf 12416622757)) (node (lf 16846119067) (lf 9445723832432693313544) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 7674737344151785357360) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326811) (lf 1026938375871692886) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980123821) (lf 9150593984532266614870) (lf 16980123821) (lf 16980123821)) (node (lf 123710025212065) (lf 8117333085738890510356) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099734106302) (lf 8560289170271767347292) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 1112497971423395888) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 7969885237237047148570) (lf 57731273498697) (lf 57731273498697)) (lf 3293467)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258696) (lf 15973376110) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835899593) (lf 6494019613846566944800) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 9371900836136794882072) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106505241) (lf 93467615510536) (lf 48934106505241) (lf 48934106505241)) (node (lf 15638077617) (lf 9445723847825856102436) (lf 15638077617) (lf 15638077617))) (node (node (lf 1270031589472165906) (lf 963877533915988008) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1368215) (lf 9150620980841263448104) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 7674638246268285353998) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445854497302812229816) (lf 140750776959046) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 53330676293663) (lf 86871619387416) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 1112516660436992008) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397715736690848) (lf 7969930269934786052116) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249067201))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 6789194545579406164104) (lf 125358553464916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839167571) (lf 1112519964743286878) (lf 5839167571) (lf 5839167571)) (node (lf 9224444023324234498218) (lf 122056528871456) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781505959783715618958) (lf 7822203199355556839452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622509769) (lf 8781442887394336833544) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023603) (lf 129753781469226) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069845) (lf 1008913530995081268) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622745) (lf 9150449847353957941294) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621446814) (lf 9445723835731228196878) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 94568469331996) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806492703664705503264) (lf 12013797408) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13134604255219359170596) (lf 87971265249306) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 139654620758136) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704738771093) (lf 7674512142180183867400) (lf 134704738771093) (lf 134704738771093)) (node (lf 201218077802542) (lf 8707854082677108604960) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 10268893319) (lf 13087653934) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 7379481348182792060968) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8265118743802991411352) (lf 7969930263337716285448) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 7852564565) (lf 9445777894319919530026) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286293) (lf 1135014321366990912) (lf 1286293) (lf 1286293)) (node (lf 16845856923) (lf 9298167925027583557696) (lf 16845856923) (lf 16845856923)) (node (lf 70925010313297) (lf 9445453623052120358932) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980549853) (lf 8191345269503022563398) (lf 16980549853) (lf 16980549853))) (node (node (lf 8338730055520019054755) (lf 109962437656616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468220762355195910) (lf 999897534573559844) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 131407277777123) (lf 8117360110635189665818) (lf 131407277777123) (lf 131407277777123)) (lf 3178773))) (node (node (node (lf 11611119749) (lf 3375457) (lf 11611119749) (lf 11611119749)) (node (lf 11611234469) (lf 8264916047727113371672) (lf 11611234469) (lf 11611234469)) (node (lf 119311441649815) (lf 7674566185375712411656) (lf 119311441649815) (lf 119311441649815)) (node (lf 16040960209) (lf 122056797306916) (lf 16040960209) (lf 16040960209))) (node (node (lf 119307817394327) (lf 900827138058944536) (lf 119307817394327) (lf 119307817394327)) (node (lf 516153) (lf 7822320299542938452008) (lf 516153) (lf 516153)) (node (lf 53332555767837) (lf 8781713103371979554824) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089207) (lf 8191291214212866113584) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326799) (lf 1144031966183538774) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980025501) (lf 9298276029010826690656) (lf 16980025501) (lf 16980025501)) (node (lf 141302345490641) (lf 96766955749396) (lf 141302345490641) (lf 141302345490641)) (node (lf 2105473) (lf 9445777921807710224476) (lf 2105473) (lf 2105473))) (node (node (lf 8412526037914533249156) (lf 126455380754476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852041) (lf 13289021510) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273269289) (lf 8191291202118238208026) (lf 57731273269289) (lf 57731273269289)) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 126456722931776) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925315) (lf 1112510067527876678) (lf 1925315) (lf 1925315)) (node (lf 15638012073) (lf 8560054950105794822176) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (node (lf 97318524477583) (lf 6346436651858344083484) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287332377) (lf 8117333079141820743688) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153052362329948336) (lf 96768432144426) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 87421711769747) (lf 1116999921246863400) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 8486285994806401679404) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452702) (lf 120955809267726) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 8523849851) (lf 127557308317776) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 806234502782550030) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 8560262109091584475156) (lf 15504023779) (lf 15504023779)) (lf 17249050849))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034123400) (lf 126458199326806) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430134419) (lf 1071986465699643500) (lf 14430134419) (lf 14430134419)) (node (lf 1639378441399468076) (lf 140748226822176) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215908654132681343016) (lf 9371954881531346681884) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441666201) (lf 120955406614536) (lf 119311441666201) (lf 119311441666201)) (node (lf 1859795) (lf 8781541985277836836906) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 1144021519816441908) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 9150593962542034059310) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 7969687075554907602964) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020102025499227619436) (lf 129757271130206) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8265006124671624773784) (lf 92369580261406) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 1044933530578911264) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081112293) (lf 7305649328194964455450) (lf 134706081112293) (lf 134706081112293)) (lf 3178761))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944578930204834) (lf 6420169582758764707864) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9003002018649834406036) (lf 8781316786604770230280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718443) (lf 7969759141945038684196) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 9150368779262130241576) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 9445669789237164769288) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 114361021104176) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 1035937878545055816) (lf 1302559) (lf 1302559)) (node (lf 12550840493) (lf 9371909869724328706120) (lf 12550840493) (lf 12550840493)) (node (lf 70925010280481) (lf 7969732111551181389844) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023726687) (lf 8781713137456840015942) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 16577282090) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407143297191) (lf 118757591285786) (lf 131407143297191) (lf 131407143297191)) (lf 3375385))) (node (node (node (lf 1409180) (lf 3539297) (lf 1409180) (lf 1409180)) (node (lf 15906218155) (lf 8264925054926368129048) (lf 15906218155) (lf 15906218155)) (node (lf 9076770979996205891734) (lf 9445453616455050592264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16040927409) (lf 140748495257636) (lf 16040927409) (lf 16040927409))) (node (node (lf 119307280490633) (lf 1035935126880305176) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123072213014) (lf 9150485872852442087464) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890977949) (lf 84671925010446) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926621024345) (lf 8560262124484747264048) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 122606218043535) (lf 1135030264486920288) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671697354908) (lf 806222407751811080) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 141302345474265) (lf 8707655917696434176020) (lf 141302345474265) (lf 141302345474265)) (node (lf 70927023808609) (lf 9445804944504986124382) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3154452519) (lf 105564793733166) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 16577593424) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 8560280126788628873242) (lf 66527500509225) (lf 66527500509225)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p29963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41aa3ccc799202d2bd625a8af49fdb09e47f650e58cb2147c44cc89910df226c43750e384da3faa85ac4e32169438601781cf00410a7e14f831c913b21cc44e50df8ebe196286ec7c10f9a016c04380e302be06f2022c045008e0c7286dc02501d2016a86ac1530f9300ac03d4075906a1f22039c073001a01d27d1c631053a096a355c03f21a907ee17f86ab1f4620b20f9c1fb002207ca155c04d0556024221dc43b09e142d627086c48fcf1f9c45a87f503491fa645b87e88ff742d43fd50d189d605f486850d987621cec51150d7879a108a86ac0eb07e2016a869c4df0a11434609490cf802a023a58dc72d0ee12c6658c8b0f0efe2c6a866c2a70639432e075805aa193289450d877f144111fe37d8439096611fa863c6fb08fd43163629097079e108a861c6fb079a11fa860c8c5034142fe3f380b1116a1f5a85ec4390d8942ee2b484550a1142e610f8fc69147228c35550b78282026c06350a7a14e017a85ac89b0f8942ce06a905ca16310c450a50af843e42b60758060a157006421150a98162429e3e087d9916e1f623e1c81b00c722943e1806180c6000403050a585921f0c452881a8fb722943ed50a3879e18cc21150a18342427e3f388b50fe942760218090a097137c825509b808600ac03747fd906a1ff284cc423212f18bc31686c4a1270fe484950958b0a10ca849c21f00b9020601982770101424621183cf0d89423e318904ca11b18c4211508b81c60162826c2771fd5202e02f904d1015422607e831ca10f0f9c219508584ee3f7a841c033039e420613b81f0918b226c3fd48ad901622d440b4889911222b4462507fa0e20034047507d89be14d283dc09b1fa141e6021808ea0ef18c41305075813641ce2758128a0e3054c03d506f8df61bdc29c506d8df61bdc298506b861a1b042f147ed91361fb2834c5af1ce50efe1df83c70639419e17182e10041419633387a8a0c71c4426c481f90e6207a830c00f010101c6038822b063901c611a80fd00e1417e3158422a0bb01bc03683410219416e0b88175063941662108532a0af197c211505581ba11f23b8c6f70ee1414e1a1823ea0a3021c827c05b0f971f2c826c8b50f7d412e2b7850aa0931bd42668464a08f22943e1471b8dea0cfc30d871aa02b1bd438d48bfa02a22fa448c8b711213eae37a8faa9ff73fec1755045868a3eaa821c61d207541061ce879707910d3e16d834ea07f0c1c1818182a07b230445f503b8dea0d0c38a503982d2045a81bc313079111963108464a06b0c5c0c15033908a22943e75031810e001408b483d907a20fc45e482f918220ba817c207055e0c0c11c502d874a0aba815c60f204d40a60b48db6a04f082c2f248238a323c3a3dcc7b9104540962dc86c4a047402417546198dea186438a4ff58dea3fd2810c40b0865407e2398532a03b113c362501b87360f22805c6ed064e402a80cc10300d9405e37a83430db6187438a48298c3a3ff2411c2d910451ef63de882885d70b64175485991762162077d01301dd405646088a6a0230cbc3769010900f2284403483b907622ae45688aaa0271eec4585011844e1c1c807c807114222ba806c32f0dda0b6436781db20171c1c17490099ff222a2803c3a90305062622a80c6830b06141898188a00b1ef441e50038afa1422800c57d0a0d1f8645687e09fff02940764ffd8dea1b8419c87149047208c1754ffb90723fe645d8822906f20dc443c8c1110d3fde10986650bcd3fd636d87149fe71af418e47e38dd20bd23ddc7bb0fc53fc616f86f70e5e1b1217ac2dd05e93fbe390834d85b60d3242fc40f00dd1c96460885e856b1c943b742b385660c4415a4fed8c563fae0e7825a94f329e424e8a748fbb226c3ee4fe9887211827e8c4e502512bd637d80d9087211f2579c6f51fa1173637c820f0b4a178a2e3c6ad0d76117a089c5c70d5e1732085c113060e042a577caf515de1dfc5794fe78dce170a7f2c341047d0446088810f029b05347f1c03100f5223e23983de8f6f1edc4474fe1851a3f7e019807c9fbb00c40ac807a94df2c3437a8a6f1fa62c321f0c3cb07c13f6e37a846586861c6a22ec45d0d6211927ecc0d90221090610585e6847708ec18282409faf0d0c38c4fcf9f9e2a4c54d848715393f5605d84609fa70d1438d4fd1868a1c627e7ca8d1532122c5474a8d892212745464fcd8af214da7e5c2130b3e178a7e4c6dd0e253e36047809100de01b407083a506823e327e3c3f31f5d047e1e5804f07be0084219807b0122023c06d811f074a14a40d78186901b22d440547af8f5e20341234fc5850601f27e1c1630082021a7e0c027043a0172409c7b710253efe3128422900b21cc4024fbd9f22091a7ddc8b710193ee601c80889f6f01047dac29701113ece0448f919f2220327d8c4eb08453ebe01f805c9f5b0a541234fab8db61c5a7d4c0111f4f09fc03e4fa5868208e27d1c8bb11453e863ff8841916a21027cfc801116e1f02415c2ff104223044154f9d81ca068a7cdc04101113e6645a87ca81eb03d418e4f978f7e3e5645a87e69f271fa47c8c8b70f99200e45288029f1f13d4369874090f721f443d446d886e11b205bc0b3016e00827c6c6f904160c72337c6f70cde3e2e10985e89f13082c2f14f87897e3e1606c847c9f070c841d945d38b3a174a380c6ed0e01) (ReplayFast.packedGroup 6 0x440688087bea40305dc04751ff8522024a8fec1c90f5947ee3ea8856a3f301d442b51f789be14c28fac7670a6d47ce3a68506a3e307240f251ef8586022c8f6cf99102d47ae2b6850aa3d30a4c7cc880d1f6a001c8e75099879642628f3c4eb031522d61338039116a0a4c40987d3010943a613390e8a0eb05f483a51e3843a478a8f2c2910491478e01385af22ae3e7c0f250eb87e243aa8f0c29f02ff05fc04740c5802a03128efc01704b5477627486350845476e3f48fbb0012045a85dc4df02b242ea8ecc7d522c9464e0759192a3af41e41d2909ca3ab060483c51d38a3a119c1ef51d1852e022a8e7c267048d473614982468ec701241f0876307bd472e02483cb080a223a004c009048d47261938702a38f0a647cd51c58f9a1fa408b51c38b460f928e0c4732372178c1f251bba37602c28dfc50b0a121b9439386c4a37b100c45151bb800a016a8dcc3cb0806223a8dbc09923011cbe39783a30edd46d61d0812ca3670a647d9cfb3201546c60a4807aa35f05f483c51ad850e01f23fdc7fb034546ae14c8fbca353059c2a19170a34f09c403e51a5807e00941f98f8d221645428d1c29920163e447cd51a1813243fa8cfc08b233b195c8cdc89d0fa54666012803922a21efc7cc9168a247152423487e9224542ce859806ca32f058c07d5195a2da022a8c9c03922e5464642287eaa31f0164172821703e142462b48506820f038424040f9820e03e418e474589be15a4284850b08a6113c3a2913921210a7e047829f012146362289138a19b0a94866518b82fe060418e429f874a0a7a8c4c43f218d461e04d812ca1d71aac01f846921d5461626f8506a3070c0c0c3518182ca045a8bfc57f0a0d45f6025804d063945ee0b1811722f3427c0d150ff82c643fc08b5163888e458a8bbcf91011545d61e58fbea2e7059c2a49171a2ca45be0d1916d918a1f428b5c053063945a60b18086a2cf0264058516582ce021a8b1c0e7016145862378442a2bf0a64045515d8ea61164286515b8c4a3ec28acc1d50b51455e10e8fc6a2ab03ac8a9c03900b54546072805aa29f081c158514d84b6097c103914b873e0ada87bc29301110d2e87b825a8693204c3da41fb86920d2c0fd40a7839209940f180a70f614526146803300f1451e143807ea28b1f6c3f551438dc20ce438b514188d20f5289fc169011544f60bb9078a277161c28543d58ba20f5289cc6290c4e1b1289bc81f058544d623483d6a017072480540c98192078a899d0b50d8a18a421151318c9e1d34350512fa1ce44b63e58058a25708ec4eb5129a0663e6a064c2e50187032400780c284e718ac139825aa24f13b436250d78ea61d1485a90d70d8944962df85b9216a142c28487452039448e436851ca24311a4513511da23a0b2288fc00707b144761d581c2a2370e8c3978774a04b16fc81251198b3e178a88bc2931f353ee614c8fb8a22b013c14d8090a227023c025831c820310e423e40f5820203d2888c1cf04bd443e28e910d90de211a885c8410f7d4426019828300f1441e024806ca20b026409b8116a207036c06f8020a2033e6404350ff8fda1f4404350fd8132045a7decfbd011943ee3738462a1f309c47d190f7802201e287ac1c9048d3e8e1388fa2a1e7176c1ee50f180920082877c47307b943b604c811b052202243e687e90f5a3f540e3834704bd046e12d825d038e0d1c3d887eb023543ae3df884107ad43a61498fb311690116022806aa1cf00e47da45bb83a216ea805c299048d23260e68020906720cc4644fd58132046a7c6c5d107b13e0e32b8a8d913a2122465c5cf0eba1952460c09b0251175e151809081f700e404340f381e603ec18e45bb8b76175c2d448bb8546024a45cc83d0e8122de0278094916b0a4c12448a5852e1962451c5db07c12286123889b800e023243ec04f011d20fe7cc808880e300b4038476380863e32382c6cf20151bce3758fd48de312a454645d38de2174a2eac6f10ba911ae379846a88db1bcc23646ed8dda1c12384c6ed0e111c0e37687028e0f1bb438346ef8dde1d8a3b0c6ef0ec10ba616c82e885db0b641764835870e3e0a419c83f1065202641f88088fcb20fc3f24815906a20523f8c8350fe11f5641a87d48f5b22dc3d64801916e2002431c87d10c5217643e885c9107228444148939176228a440c8bb117121ce45d8880906322ec41847f391821fca435c873119521a644d88688f6322943d84867914a219a422c8a510891eae45a87aa905b22d444947b3916a21aa17fc82d05fd002e3d9800a8f5b1eb400547b58f6a002a3d8c7b100151eae3d5800aa0d704ec03d50458dea411238dc7a50e35119637a8464a04f1be4813502b8df240aa82ac43f20a90ad637b82b48c330d0c30c4ff78df23fda7e9c6f51fa53f2637a8fc89faf1bd47eb4fcb8df23f2a120c6f904810f961e583e487bb0f2c1ee476d8dee1db21acc2df06b11dd637b87748edf1bdc3b74443879a110a38cc6f50e311c5637a87148e271bd438947738dee1dca051c2e301451c5e37a87168bcb1be42f24f8b8df23e2a2f4c6f90bd1178637c85e09f131be47c445e38df2178a2f3c6f90bcd0f8e1e583e287bf0f2c1ef45a9879e16a20ebc2e103ad3e1e37d8f869f0b1bec7c2447b8df611ea241c6fb090511f637d847c89031bec24050178d6e)) (q (ReplayFast.packedGroup 6 0x1a147a59305213a349401591a71f8a40ec75b8e7b04c60a64805889f8cae205640a889ea60b173c2e893039e264c0620092ff80920f8297ec4311491167e2cf85e0a5f7162c21952f990ea1f540434241848238ec16892f782a201fa97ac6ff145d4a7e885805e9f130f9c84a4a1fa53a3cda414cf13253e3d12120c2411e420b4416ac42500fe057479b411982c60462120c2d505a20b3410b86970d321a147a28f4d1e963e2478982410ba2287c4fb92f3198a08b473d8113149e0784509882914a61e2c2fc8a47086228b2979cfc7004601f2978c00d00f94bbe84e8d24a07700ac03e4f89a46234947a58f4525de331411684010092044c1f08f890b9a1abc2d1903b04b63adc14c8a01140e17e450552ef9e9648c4692821700724bbc03e800f004600c488092df00ba36348cc815f1e7e1efc6f38f9909d604bc044835305323ada977c0391e963d347a283e707f63cb496a8f3f22ca153c3af816725db1f44437851e9f8f00fc1f98fc722163e32975c1490f914ba62128f36a5cf3f746c6807d253a00ac71d80e5198946560b1919503494b9617881f0a5c7013c4515075828641d2966c28b0c564b322e0c5c10b7a1b12872c08f0122057c14890e48f672154426889d0f66147c28d815f08ce02541f282910b9e196a970c299209d17562ce85d4a5bf059c88052dd8056469a96dc35304b909e613c9110a5b30a6c03e800d01214b5e147807ea167010c8599078a3b3498c02091d91095443e1f8803f08d2443c1eb52d58ae210ca916c40b005648b492e52d3826a045a968c02b04f601f28ffc15f23fd4b3e021909d20f2475c93851d38f663e642a1916502ce00dc8e9527d90823e640209261010e119c93e52cd839e0d4c12f52cb8842190c28652c98afa4b1e1fe8432a58b00fc1ec52c38ad610ca960c3b10abe06a21dfc08f0386012c02683be896312c423e505d80da0f7c06c905ca57f1afc3578462a3e715741fb80eb16c74acc21746a582ee21f2236c4df0ada47ca226c4df20bd112622686a508910c961928b6281a3034423652bd864e1bb28b5c05122d5484e0a49212a57710dc22552b99e5a33141fb8f20a3f347e421752b78796108a95ac0e503514ace8fc8060a563013c1ef52af81b2431a956c03f22694aae267810aa55321cc45452a783e639ea176c2530845031680482ec805b00b4062806aa54b039c4d352a38c3e08ea950c16901f54a7e30783e0a53b054c03f40c382b6030a94dc4a30d9a1bb2822c4d120894a661d48772a52f341c69285af1a454a560ae8078a4b3121423e86f0a20300e4880805c83130b7417181889e1705541c0450187ee0fc478444a79e160fb478c43858ea22a2c5ae850124b2020405d83c3070902ee05d84a6a4b32a2c19b833d16ba14041c2c27b070943861f88f1081a7035c0698020a09f00e48278088973f19941f04b6f973e00e45c04b61884e30425aec15525252d6e0a9850e9537107487048538fda214a54ccee502d23452545c15524b12a262dc90b4950f1bc460044a78dd60bd2247c48f094e2a1c544849115152a1e24c849316c1129e2478b5b150e12a45ae448f891e129c54c84a51535129e25584a716dd123e2478495092e2a72949c7510a1d4a46289846ca51f40f443b528d8b5e2bea945c04101194a269448cbb07e63c22944c3eb07f232e2943cf1d02d2346a8e4c6cf239132ae020803919554a16013928380720172940c42100f249fe008825e9ea301441f04ccd999a3d441f783f319ad3d466668f5107f6332a666c3eb07f20fd466641ef83de044a7e7c5af17912db616291ed1f352dae89f8b699f2640e2378cfcf0de22da4249848d16d92da65b5849f16dd1bc625186f109322da293ec15f0a6549ee027888ea4f300ac0365277888a49d629d850ea4e701041ec489b84ce0a4c1628819102e3eec7cc889b239d037e06f80d500d93e96036806f040e3e92938c06d00de42cc10380f8a4df00ac8d6526d8ebe147a935c15d24d30a1403f5267801e01ea932c13f1fa1498e234926180820f5a92fc62b04bd49762008432a4b7163492cc3c30389495e0bc81c2a4ab05b4047525382da41e2261c4c30821494601f83d6a49f0394099809901621f5c7cc9196a49b003400a84e5029204b403c83650a15492e04d924986a604b27ebc1f103ea18447fe46218c42131c7eb52478d961c02922c6652487084c2f1487f81e215943f2887ea48313ac095523f8042419c106831c896b10e425a90c68e4f1c9c3948422a47b0e4c3b04175855a05d4049523b880e0124451523982a6142291bc6cf0e0d48d6391834ea4671b4c27d8740a463013c048522f8e3e1d82916c04907be12ec036478f8f1e0e9c33382b4a0271b3425180ed20261bb2915c77d24530e341da522787160ed25b3d0570edd2d9624e86ec96c702ac0764afd96c62bfc57e85ed15f52d8e5b285fb0bea2d8a5b2cb670be22d92912c38b10771e1c19686ed10760ed2911c4df084548862e8921f8c021edc424521d87521dd290dc14900fd3f160198fc4a433416429883a90edd46d64038824918346d4460521782ee070a90ac4df0a65484e2728508a4231084284520f812e3f42906c03102b201e28a8c02522a1482e275920982822302355d0470d55481e0a99146a40b0d1c901c4e5025903de08280f70639) (ReplayFast.packedGroup 6 0x3cdc7cc884121ce43dc7a58eb70c62274479f851502d249846f38f1309ca0f2c84649d189be488c93e83cb1e2520de0af817d1bce08d609990fc835b0eb41208055254629bc73d83e704823ba410c81ad1c76277c11a80610f821f1c3f4881f106e27540cb819d136a05740ab81471e6e36348828de6906f090477483ab0592098c0f0807f06d6274211ac2411dd238ec10c819b01ca08d44da41ad8a760f9c01382411dd208640a687b91b1a20dc07180e91e5a0ff42048f131e8a00fc5458d25035a29a40e281531e6d2a2e013821922ae44043e3815f103e4472534c0e30a7606b40e1815f02da05dc6f38f3f0a8244147a687eb0d0221147c68f4a835b0eac5348091012600340d6807a94d3090477482910582206440b881b100221047c68f4b0552029c75b483784823ba43dc853b07ce009c10c8055106e29a497a8d2515160ff42048f131e8a00fc02f87c70f7e207c4208f8d1e961a047a693071e6e150479f817701262b340e15307a0e2054c00681c501222b361d5829105812a2e29d8f2d26163d3434984170d4a3cfc29e8a8b1e6d20de0a68d8d04823ba43dc8219106e3cb4983929d1e6e11742238acca60f3cb41208ee90f720f9c10c805525ea3494983930b1e9a1a4c20b923110fa0e940b88111060a4c3613d82b0a617151c2a98f3f1e6e4c260bb907ea60f3cb4340867d1e9a105c2a386a51e7d4bd61208ee900c21f1c40f82c3052649ce13d8eb6906f0f9c01382191822305426983fd08123c4c7a2803f00be1efc4208f8d1e9620dc692927313be17b44f14837855605d407b43ad848201549518a6f075a39ea3dcc26325ed0ebe0ab8078875b0f9c01382411dd208644ee89df08623c84217885510a2207c823805d00c200e401e803f1a4a3c4c9188291058e4bcc1958eb705521a7434f85eb080618343cf87951e5a27844f289e701d6175441b922a85ff009c10c842f109e21544288801103e411c164805d00c20ebc1d68007007600f407281e303ca0bfc36c87b8a5e708649794a1384823ba413182890586086473d48678262068c3b1c0e5046b055c6c640f5809e09046088c15246221f41d280f5080a0f7c1f084770cca084c18e80f900e608d434d869d0b1210ca07ad23110fa0e940af8291009e09046088c151e5a1d8c1f3840708023d14790869d05520aac3328eb707ca119c070831d25ea4c1c73d802f00d6038c07a833701fa38ec6c6855d085e214442b88670ffa12bc25681a3015a27442fa8a12a60f0904774826504361eba97aceb704823ba410b822f1cf64bce13287af83920b0c3d788188ec730440158762a5db15dc21947b3809e1eca3c7c78f01114b6623991f6a54f003c09651a7809201ba871d26b1e6d3f5e018807c85ab111c501424184820b547904a6f8c26044a16ac28505a9287e0ae92e8940f04c4934488d854648c2424c75f1e990ef613892d881ff03fc03942d3884a3c82136c4d11fa5090634b86990d0a3d147a68f4b234e33141de8a0704da090469282a105a6223479686ff109215e471d80eb145e3f4c4d248499e9a21247a5488d9e963d3496a88499e7e1dcc3af8a3085a714ec1f983fb1e263cb402792d51e7e1d7c8724241940e14ec1de91a7198a1a147a586991e9a1a5c7a2803904820fec796858b25aa38ec4468f3e8483469c66280390d0a3d2c13682cb05220ef434c86971e8a09044eb8089043a1f4c3e78e7b113a21147c68f130caa275c7a68f450cae19642fa875f145e212479f426d940e0ef48d38cc50d0a3d2c34c8f4d0d2e3d141208a6f04da0b4c50f8d2514023f5c4eb82991e26087475b86551cf6096c12c8635072e1dbc518875f1e7e15c442492f51e593f5e7a58f4507a21744962884b0faa4bcc51691c7043a178475b8e7b0b46438a50fcf4b1e8a48c40488f13009a174450f4a6f8a760fcc1fd8f131e5a48c42c592d51a4a38ec79f8039111909b616b8f4b1e8a29bc78992311a4a275c500821d053209b2537c2d71e963d141e885d1258a212c3ea8a6f1a4a275c8e3821d04db3adc1368e7a94df02440268a1f8bce28b2503c3bd086522360b3875f25da4592424c3cb1ffa3f5c0f9800d111e3f223c7c7d3113a196232ac0170b9a0f822cfc849113a19521ded1a7198a1a147a586991e9a1a5c7a283e7077a1bfc79683fd1e2617449628849113a167c32a4603804e455a2cfc2410d2e1a1434c8f4d08620ef47a286ff1e5a0ff47a58f130ba21dfc4ee85fb148e167c52243bd8862469c66286851e961a6434b8f450482180c2e88f1307fa0ef416582cf1e9a3d14445878f043a3ff47e492a68f1f292451087830f12295c3c78a54877b1a5c7a286851e96180c2e88f1307fa3cb41e584310d323d3412092311a4a223416b871b260e29245058e3b0aa6151c14c8653077a3cdc79f8eb714ae137c8ee8b66911b1a5c7a286851e96180c2e88f13246234948d38cc507fa10c434c8f4d04820b4c445821d0be239ec1368eb70532281c7e48a0a9117278c4ee89d50e261e2436d89e48c0710c41f391a7198a1a147a586971e8a1a641208fc51cf60874301888d11163eec42092c51e260ff450f826304e20b2c75b92312016349250fc07d143e00c46c64a1f9e9a3cb40748a6f0abe154c50f8e3a9f073e0c96253078abe29228d3d1a7059640ea8d3c6971e8a))) (q (q (ReplayFast.packedGroup 6 0x16ce07485b28a7f156c1d892b485ff050c925423185de08c40f841ad8ad614d2042c2411dd20bfc6928039010a379c0d68e3b0b763d2c3c6881710363e6482380890a7e39ec10c802700b203946c6882982823f8a3c6c5bb1e9602146f382ff1a4a0904774878d05220a4c75b863104f64b6a3c6c0851bce284c3b1c14700fd16ee12082ff035a38ec69280391dd2439c14b87d30f9e207c8238a1300fa008c01880331b1a39ec072821900b10d2e0198289069516ce1fd80608a7f0a44149908f1d6d0d2e0a38078835b02146f382411dd20bfc692813b069601ec03f803304c639ec10c81ad1e9610b68738297037d06b61208ee91cf608640d680550cfa10cc7a2823b0b16275c1fd8f2c86970bfc692803904823ba4790842d0696439c04490f71e960a4475b8631209a39ec10c802713a247e402e434b885a0d2c79f8f21010a379c09d8f99109a10942178f370a76152c272850b0ea23d32216cf21010a379c09d824100aa304460a92b907da3c4c21684251e6e160428585090dca113c84c87510d3d10b60428de709ca4ba21a5c0851bce05bc09d924105fe34941208ee906a63adc14992f3159a39ea08dc03320e1021617f8d250072090477480851e6e05745668e7b0432046c018807904c609ec75b82d3852643dc0dfd1ed0585046e08d824105fe34940428f37037e057456681ad212a1a7c6088c151b1a0d2c0af81691e7e412c3a487570ade137c284853305a63fa21a5c2ff1a4a03ec01282411dd2021479b815d159a39ec10c81bf05fe349401c87cf208e016407180e906963cb41d5858103890d2e01287cf208e090477482ff1a4a00e40428f3702ba2b3473d821900b21f4c40f80851e6e038c0748f2d06964b9c131827b141e3ada1a5c1bf010a3cdc2c08f99109a1f44437811b1e9a05741208c11182a3c8434f86a30696142c287904b0842138427184531e7e1b142a585bb0a3a10bc0d6846707da43cc789434b9f3221343e8886f0fa621ac6088c150e6e1d243ab82d31e7e152c28e878d085e119c37e83e709b50b4e26f8509089e1b1484b83cf244506fe08d8f4d010a3cdc1208ee905fe349471d816307623f746c680e5026606848b680fa8237021479b815d05fe34943a8811b1c76058c07d87d1118a06fc7ee8d8c837f058c01280e50266493c93b81a28237021479b875105fe34940ae82411dd20f0c8258f3f02d203ec3e687d30fd2207c7ee8d8d013204741a38f0b04c60a2413d8e7b1d6e086414982c2810b0bfc692842d05a60bfc69282411dd200e40128099026e0214873808921ee3d2c1488eb704f618c408d40858a7e38ec04283c304823ba417f8d25085a00e42d9834b02be05a40718f3f0af606fa1a5c137013200943e687cf0fb21fa482380af1faa0164172834704320dec1448e7a810b0bfc692842d010a04dc169cfe31b1902167a6853f1c760bfc692842d010a05a479f834b05a615e44de434b8aae154c7908f2d25aa01ec01981ac810b14fc71d82411dd20bfc69285b3085a00e4873808506963d2a2d9c7cd0fd244140a68d8c86970a441498eb704f618c41a5453f84823ba417f8d25085a058c09a853f1e9a156c1d89195034a0a4414982970fee3adc7a587e904f618c408c834704b914fe09a82ff1a4a058c01c80fb21fe1f4c04c881f1b1a00c416982411dd20bfc692868100f23d2c14b8a12885b00e4098815102ae38ec8d08d8c85ff0bfc0ae8a2b0ec50bfe17f8e3b21fa10b412090710b0216147ee80331b1a06b42d942ff959a43f403f826304823ba40c7842d00aa39ec0d68219004e01ec7f1800d1b1a039417f8f210afa15ac796853f02163cfc87583fb1052266217fc2411dd239ec10c81ad0a76304c607842b05fe20dc1f688671e2543f63b18acd806601ea545c3cb24f529a609c8f9c885b10b4515c033051201f2507c2411dd20b24162821f052a3d1433e8f4a8e0f174414a8f8289ab0b4c79b442d84823ba473d81ad0ec608647ee8d8d08663c842d984d51e26013c91883e10cca1a7430789d7085a27722d9cee91cf6086402a8f2d01d24ae429fc9a50a7e275a26ace7b004e09047748219035a13542198f2089ab121401f805507da275c02e823b0c3a18543df85eb0c1e28bc5158841145a1b2c2ce92510b66119c43984db09aa22a41a0870701760c9c50748379e42015429d857f257247e441b48678d3e4b8c351483780aa3cb495c90ac8ec7090477488371c763cdc0d68e7b004e08649748f21086614ec5348f13007e1d8c0068031011e36340af80e502721fec02c47638a76090471d807b00fa1d8c3e387c5103e231450991ff10cd1d8e01f8ee91c76009c10c876300b129a629d804f246221f41ef829102be119c2948f3f0a3a21c443a881f0ffa284c433807e906f3cdc1698f37035a09047748e7b04320154219814d0b16363422e8f2d01d2111c41b83f107f63c4c7a2804f10fa0f840d9860f14d920de5428af70a7f0d040888317046d0eb62bc8432835b39ec1208ee9043201541f392a3075a06b479089d11a4a14fc79f92e90a760f9c7ee8d8d261238ec2ae80e51e5a01844cc87c1097e1fa441b92148a7f0f9c4e88d250a9a14fc71d8f3720e24a740068a688f431e840e24a6984823ba4048829125e649ca4e8c2411dd214ec01382190072440402e84250f7e) (ReplayFast.packedGroup 6 0xa3c03e52bd800a1fdc3ec80b0a56b1524234851ca53741e484e927b874a0ac280cc043203149de07381a2a4e71574217505d80560124200922d20b949c61388078a4c309fc03c524b9006203a86ec03921b946f602791bca49300e48b251ff809e46e208fc07d07fa013c918811f10fa0f8410683a50596093c33282b0a36f04cc8db51ab8c6209728b3c13322cd468636f8712919711cc87788cb0a6d467e10c89cca32b18ac12d5177843200e40139171a23a0172785c1670a863c2a8abc03100f144763df8f9921ed43f60d9806ca1d70fcc7c65009839246aa607c16722e120ce14b8c0e8ec30e44391834d10661d8254dca9b2012472284cc09b024d23261e580531191423e3368422a1131c843a045158a2a0342825c63d0e7d1b2e36585fb1fdf0cbc3814fcd86624a6a120c39104813f2e36486ec9e7f20bc7f74805873e0aba310c6df0c411ed640287b4907b1b5417543b5865a1b2439083b5107a1cfa60ac61d1fb52a6e36782e8948f05542c74a3b8d9e4af251bc6db0e250d3e390834e8ee70e9c3b94a298efa280638f86ee91470e7c1ac488b826a4652424d177201520ee364883a8b1f1d4428543d98e461bba156c3350dd207b417a42418e46145c377420b87fe228a07ec6e106721c6207ac3cb079a4aba042c8e5004101c61d2806d00de037c93880fd040e0c72016c867010a33141058d25213a41e41d2804301ea00b41208c11182a00ac156869b081a4b3c84d80df00e1082e1208ee9005a38ec07a8f4d0762219c0428cc50106082c75b8293005601ec03e836d04c627fc16282b30cca205c7cc911726050f56131903a841702149688cc481eb219c3408f4b010a33141208ee901ea0a4414b92ee81eb219c3408f4b010a33143498f45260a09041ec8f3f0aee03d45028a47248a3f2c7fb86af148a472c200820b15e6212451440f590ce0f6479f85770d023d2c0428cc50d263d14982802d1c76163c69280f5213a3c4c7fb888b07ce102c79685551e6e137c32b8897108a0f5423384910a621e4c529488b87b23cfc97688668b1f219c1ec8f3f0aee1a0454d43d990ce0214662802d1c760f6429d854920423cb21ecc8670d023d2c0428cc50d263d1498283d91a4a03d484e8ff7148e10c42c48a011e590f6643386811e96021466286931e8a4c140168e3b02ce467a016c8670b1e3cfc2bc843320960f64333829110ce1a047a6867d1e8a0214662858f1e7e44f4692857907ce10042058f131e5a3e6c37f87cd0f9e1fa4422926108ce14c47e684df09d6057c79b8de72112154c8828a491b1a1c4c7fe8fd30dbe00b21ecc86720961a047a6867d1e8a163c79f8579010a33141208ee907b2137c2198f370816422479686ff0aa6281452489dd05761c6c50d43d990ce412c3408f4d0cfa3d140428cc50b1e3cfc89e8d250af228ec1f3840108163c4c79680410dfe423c299853102be021c3e7884524c20f644458fd311d6415a445cf451e9a219c0428cc508163cb437f90990e361c4c2328ffd1f921b7c36d888b005a141c2f88d8d1e6e111c51b50999492124c4d7508f90ce19f47a286811e9a0214662840b1e5a1bfc2008f1307ce0904774846724c2212c3ea91171d6e423400c83cd002623ac957846500d542267a68f451e5a3f6c37f85531491412e0428cc50b1e3cfc89e8d2510ce15e454dcf4b153610ca819c213056d3e163b481790a6928067a28f1307de28047fb8a2c9537219c0428cc504823ba41f38401081a3c4c7a28a3f9f6e01048198f8c9477163c79f83ad10cd289e20592d48b1f219c0428cc50b1e226620592fa841728a4039804907c201b4105802f022608e45228343109317e4524458f90ce02146628a3f212a3cdc796853d0a2209047748849009203d41ef83e11a4a119c2e78a271e960a5c44c875f1e9a1a4c2c78a05248a084c35f82b7062611f244cc65b1132146a513cc15010a331402483df20aa03d469283e107963cb443382411dd219f434086650bbe19747a28f4d0dfe289c505829308463adc21e8a9b08fa3e141838a2f847201ca513cfd31fb601ca424c867147e425479b8f2d0a7a14441208ee91e2611a451d8d25008221247da8f4b0cfa1a047a28f4d07de1bfc5138a2f09020c1c80a484988d2219c3e787d1108a21bc931851b07de3d1433e869310923d2a785d2f90a39304e3ea8874947702146628043011e05c42408a3b035e1f2251fcf2d0a22219c0428cc507ce1004218840d1e263d142348a3f24c60f541eb8d251e9600dc04781710d0212047a68547147528fe7968085198a219c2008f1308d210347a2851104823ba442587d51826151c7a686811e964c147db8d250086023c84e81711fee120451f4c13908e21bc7968085198a219c2008f1308d210c42888c151476304c82a848108f6379c070843d027a04a2609c085198a14740af816920f23492607c16920723e4c94542ad810a3314433909d055a010c04782ab182230543e4802b02a2303c21892cf01be42240364c0f8482219c3408085198a1f2481d815106da3ba47a68e3b076200ac021867d1e8a10cc2058f2d0abe1bfc5aa84651fa601aa50fc08b23da0b12509c02b141f057403d486790ce3c824e8c15d159921ae0a4807890cf02146628a1f0f9120de0e48fac8f1b139492445bb8eae1b120d6c4df0359)) (q (ReplayFast.packedGroup 6 0x487e23492ad0ebe211c437851a9f0713ac0be81289e434f4465d8f831e423e843458f1e9f43009c9fa4f839f06487c9e88fa11fba1a5c9f284291f1a3cd29fac21d1f8d4b162148e34a43f3f749f643af80620eba7d0cfdd27f13e0e9e88f831c1e31cc71886971c723e362e883f3043a16bc90f92c49f074f449fd83bd0d2e3e0c9fe8c551ad6362c01f802707e608742d78f8d1f424f2a7c1d3d1190639e42e883f31f060a449fa8090a7fb1a5c014926b27fa039494f93da8ec70a143b1529f87e64a7a9fed26b27a24f9294fc03f043a4a7c7c653fba4d64fe62148f1aa7ef0cbc11153f5801a4f3a9f9c577151d4fc62148f26a7df10a46c353ed885239d29f5c4291d614fa622e93e7888e269a9f2c429197d447e2238a60912f0f4487083ef1985091e32b8895112e3eec422911f048d4f8e3f48234a24746dc0b29122a6834d048db53e188523d2a290c75f0a8e11a429052e9884e4ba29efcf1b08523c829eec42700594f6e2148f34a7b31a4473d53d78d2200b29a0d3410fe31fc443a53d580d60c14912514187de450244fc89f21e94f4e87a85d1113d2cb62d78b2ca7a300ac9e7c28500f915462ae85511c694f3606c8480875f0a141d753cb84d247c29e4c5d10cad4c6e2a390e4965f00bc9d9451f8fd221b428f4b2d965a2b442fa8b2e9883102c9774bc3987e310418e4bc197822f0c18e4ff38fc60df255fc0d5030d2af63ac939a8e931d449cd45bb8e9216ea2acc55926352aee55d8abd0efa2afa35ac6b51fe54f1e26f906ca78b1abc31b53c3807245428f3d1e70259110e2278442a783137c80f529388aa4a4a801c45520054efe024840107bd4ef618b83050219084691f821106392cae251849f16552dc623485470ebe2dc29ddc4210a1909860e98260a1a715ac86953b982c64b4a9dbc7590c9d49b60b4926ca5971d6496553b58742062a9d9c2dd05c207c207fc40b01fd469e20091a68f1b052c3c653b1843a47c29d7cfab0e2e1b7c28653ad81aa04229d5c75d21921e043c18a48a7534d34928d24b23e121064209250a42f0b7c1708260878b13c421142a1a6260a842ba81772706480402680f722260f1490b46238b96188a9d3c017002201b29d2c6bb0eb52e5e2ec9158972b2e5c5ca831ca74716142855051807241429d0c01b0022031a9cfd19b21bd05be0b7813d06a64902265c6df09962bca9ced317025d4076229901ca73713940a5850aa733010c84e807180e241e260fd325183d46162b591848193001c06453978a924d42949c15b25254e561cf825105614e4e0aa850aa723087c7e3538f876206a29c6c54f0762069a8fac57323e94e2e1548094a713139409753878dc6172a947c6ef251e158a9c2c561085d495602783e120d748c4109927a9ae335c48354ecb81d204dc0584d71801a49526b1cd6304ca35c2749ce9304ca3b2a9c1c6fb0dee14da9c0c35b06c607123c8c79105694dfe82a83e4a6fb081c11c537b8dea13628c0c7e9230142860b290a1236d4de630483e4a6ef03ac0728d96a6eb10e48635373918a20729b8c46f0d894dbe2ef83e4a6d700c413d83ae9fb34dac20d40c1a0aa031c06083371fb14db60e885a8a6b700cc9ad51eb89be47aa9b5c47307c94da62ed83e4a30f05048c3536788060f82177c1cf04ea0bbc0fc536586e607da9b1c313062e0ac29b0c38710754d7e1d88561034d4d7616e82e103ed4d6e14483aea6b30b7417086b30d82170c0fb5357845e08a418e5355868e09329a9c2a90121050e0a1812ca6a311a49a0534f81aa0c729a6c26921e94d2e1549230a6930e7c158410181c204029a3c52f0f51433e0be90cf025d4cfe99f863ea68b0ec42a781a4a68715a426f815d0a1100d61448034a17f03948db8133013242fa9a0c1650a394cfe99f82c8a54f09ec1a9814725024a9c03c533f9122206299ec14902571394095533b8afe4cca93dc87d24f648c299cc2950cad4cde0a38186a133050484c5335a66614243ab90b48e974ccc3a590b4a667142c287845321694cc6021804f082d4cbe0728060a65b14ac1f2532b9f160ffc2f1417f809605fa994c3cb082a237a14fc04d053d4c9e1508092a64b1be437d804f07c94b2e965864ea6471be41f244b1887212c2990c2cd01214c7e16e82df07054c7617182df02594c6e2a685611ee54c660be808e827f04fc0b690cf1fa14c5e2779126a62b1084327531382ee024a988c2ef03e54a4635686b90b91444e82d911283771bec070831c829f053c07981ba8f571eac3df522581aa043287fc13521fd45ee09a917aa0971b448254849853221221dac7870769404e19890129f0b1b249124a9b864e2a6a08cc135023114062bd8f84894f140425350e187f64382927c487252148de012924e870b161c1c24b658d9a2d92382c2d90e091456243851494530e3451443d987220f625aec58716b948d61939236a2c30e4491a504589ce45827eac1371fa909e631582788f371e6c82251598c66456205dc337017512d606c84b4a0ab1bec82a46198dba1862987cf9302394c2e52b8a250f0e2962983c3b105894c161cc82b6a6071d6497652f98a8249b2447c3cb111d4b962009094806b00d4972400b8fba002a97ac02b00f102be07280aea5e70fdc86d507b828a41ea977c57d0865424626f9090a5db13940a5850ca5cf) (ReplayFast.packedGroup 6 0x7360e681f481a3146406851e7a8163c7a5beccc31e220fb478f4127824e060a57ecafd162f2df42f785fd0bf22c5a5becb7d0be617dc5894b7d962217fc5be4127a3ce049a807c04d0121300e9fb86c9201e1c021facc0317fe0fd46064f87809a023a104cf8707c2120a102c20904093b2e01284471d9547c693e87be8f6b07243da91f08207040c024840524f149de7ca87f524ed4af633382b08cdb108429c90590cda0e9c2bb876ea2e7059c8b992bd24ed2e7e0278b9f246152c601c8f0aa30315248c051ab82ce474214ec29d235552be03483410c3e0b3411f54ad88621042102c205004152ae395876ca3ef081c15b46eb8dd607e280fc74d0a1d401e2b484df08e6223c80f91f700a2401aa54c769074a14d2240c87d011e012c24054a78c560972a52c02700b15036a518e6b281a322aa51d4a31e06086467554a38436087465854a18b5e3cd29a8c589258d46060b283ef26a2443443680052301527e1e58416a0d341a47955499a93238e2a4ec529020d526e35f86b909e1169e01393b0878b007c0eb86bf0d72169c1e250aba1560242a4cce3b0b5e383a870cf2b21c2330aa4bc5fd03be39e2a4ac6990d2e40528abc15722ad524e1888303046d52461499437a1ee0994a1b548d8af205dc0bf809328ca5234863500b84d2402a933d2671fa142462299090a2af0a3c8ab548f82be4412a46c6bb09ce46d429a54658a6614dc27491b4a3931b9c23186bf1fcd408e2fd81df1535182610394648773182488c43b787720bdc1db4ffb86423fec91446cf8d9e408c8e4515381ca454a7d7c02704323ebaa3ec219281b087c73c517982ca45e25abc78116ad502ea05940ca17f009485f532b84264caa1dac387076951a62b7947c906f099441b48c181362302a23c391288d028627680a0a6cf013c9b35189801a46c2876c0e128d1037606e918898572cbc61542db826e43b20fdc2db03f546ee01291baa59f00ac96751bf884246faa45c72b084546768738297233952263db87c6a90f026409b8b6aa55b0fc49564c21984220daa42c3ef147d520e14990f4a9034c04015860f234d4a7e013929ea8ff039495a547d89be48e2a3dc2ab02ea444a8bcd1b70a9a04cc0729178a8f3162c963547787fa2a2aa3ac00121ed51ce3f49104a8e3009c10c805ca81f16e4a07528584324a12a37c26b03c93e7e02f8f9f2761117e35f86af08bd51b610f9100a8d7102497753e3a7c61f32860d0c10fa1027e028809f07be03847e854698a5212c2888c27522210cd616e833520b543f683c804321f92a3654693c895332a646e85365a6ca07d28dac667074e1dba191c3232369519e159839f04bd51961d281ba96af1de43bf8b56837f06fc044537d859a4df25f3c29317ce43da93bc54924ed46a609c91a8a56b059c828529987e200fc956910ba216436a89ac54f0ebe272494c8a4c828b11542be81448cd70f040e2414589ca051428444ef8cd6084ca04414389de050a886d135221a4ad289dc74d2275518e09d87c8a8c3120c26c47678ce21d9c351545f852e0b12a2ec14728b74184094545989d64ada7c8cf910499515e1479294a8ab207c1625453828e43429a4d31902fa433c02693490125226e1d8889aa18721f42198529256116962b584df02fe427462086670cc214c48619222841f083c2d285e495371e1c54d51b585d246d411254518c223f2206bc0d501ae023aa27c779144551369d58a4ca897189c2d451fba3f610baa24c091074a023aa23c723069951166c684471e59000e01c816321fe000c828538f8ab64e3aa21c43f01ba028aa20c57f0b1d50fe5978bfaa87b1d6c1be543b80860c3418582df04f20ac40485439809e0f82a1bcf9121e950d610c9170a86705448a45171807245c25c1c21d04362e0aa18c2e105ba00cca17c28d03e150b60a892d6a857189491154298436277aa13c3f7004a03a48274fc187f23f0290bc62b242d3eb67d68c21852a2eb645682c2974303944cc4067975a0a5414b8ba080cb019c0328020979b308410d8bcc97cf47b415f4bad975a0a4c5f354258eb2137c286525f85c20b7c92f542380825042119c02b0d821acc17082dd051207e40f882330b85508601592e6a83f3e449a6541d8fda4412a0dc30d06160b8416f825904be18c415b541987da45425b0c62b16c14e2614989ce96c30b8416f827f04bd2cbe5978b60a63f0b7c1719388845b0a0c11650f1805643c2597c425263e3012116c22d165d505e2148b92a1e30b8417183cb21e1433e27590ce906b0c847fd8834a63b052c98e50898daa4222a0ac1571fc5504e1478078a823026487f531d89ca4c7298fc15d0eb20a3c98f540f8b7e44caa06ccbd07ea330aa05c3f907ee3caa3fdc21d00c10d5e3fd80608287026c1ab81428163038423e4009801202c2a04c5a30bc53c860858a5c814311c40504a898b7e2a22221cf21006246b47ee92e90885501e44185b68b3f1744875875f0b3d1aae355880e9e43110c790926b2807109471a4f219f8a110c1de926b1e42500c9e89405884a32faa01d403084a361aa01c3ed007e00948a887c1084a39d475881c90f5a02646f08f372803051c96b4f21884e110e7e28f211ce102860508442a7ff05f404a53fd89d605f429950eb807e43aa28fc1650a3e46da9fdd091208a16ea9fad0551fa1)))) (q (q (q (ReplayFast.packedGroup 6 0xc3431182b10122003403d8093060201f41b686bd0d8218dc85581230262057c93d8beb0c1e1acc1878b99187e2ecc5f28c25052a476c421889521d6196461c86931886437c61a817709be14945e0875b08662d5c1d8861b166d188e0d7806717d6183c1868301210a08dc13d8bc9233e2e12307c30d06164274986903a8bf33f3c60545e989be061a033c06717d50b1632593b280cf0c3418581af056e50fc35e86b306020c3c16280670bd62e8c2f486230bf22f0c346876f0e2a20fc62245f98c4606bca1f860f058a019c2fc9301174617a4186830b056e2fdc2f586b30602174456e8b1f04361d84346864b0e2a2d142fd8b4a8ec317ac6028bd88c4706bca1f860f058a019c2fc9301174617a42f5830d06160adc31c8623005622943b09359179922962e88a088c4718e42f5830d06160adc60286390bd61b0435985c517b6086c2d78ada8bf30b1403385eb0c1e0c3418581af056e50fc35e86b30602188c4528bab16fe1a3490b821f0ede1c545d7864d15c617e456f84310efe2b62452c623058a019c307830d061606bc15b8301061e229410f80390bca2f0c90b864d139d229631182c500ce17ac186830b035e0adca1f86bd0d660c045cd8b99052e1a343b78715173a20fe2fc8431140a282c3bf8a0c8c470b1403385eb035e18e4307830d06160adc36086b30c46170ca0f46238bd606bc5c08ba30c4616bc5ed8b6f0bc9188e0d78ba30c7217ac35986c10b8a2e0456d85e9852e305a162cba3035e0c3436085e921e22e1418581af287e405c34986890c1e0c3415b82c5182d019e307943f035e0c341858301061e188c033869318762ea45ca8297007206fc5288b80858b00e414b85e5107e0b1410c88a480cf2e8c0d78b1d00ce09eca0d4b1d8c462e14307830d061606bc15b943f18161a2441f82c50586086460b88a5a1ce1f4c44e8a5117ba2f641d88429114a2ed45e987830b0a2812528c03314a120fe01c883f102d188e307943f163a302c2068073081a10cc3448693081a1b0435986230d660c042688716967305443e44b21906e204c3e98fb6901320244598fee963b183c0178a5185124eca326c06717d517e62fc864d163a2cf432585ed167119362f785f31642192c5a345f996762c7c5a5864b0bf22d12307c1af287e085c3268301061a08fc307930114a119360d78c1717d606bc307861f0c9a0f8401b82170bca2e8a326cbeb042e1932570c7790ef62cfa528cbeb182e19365d1864d17ed183e3079016915b20dc45682c08c9b01042f2c297037d0abe27c8740845b06bc186830b04860a5441b82b115922b8c406864d102e2b843be82c0835f1b04359830d0602449c0d7822d0c7219e433b867516c22cbc5c68fe1047e2fc438a8be118522e045e782af0bca307430187c11002169c2d586b6855f08b40d78679224e0c04186823f286208b433b8639165e06bc33c8fe1179e449c5f88b81185219d418086b30e2a0c3411f8b8d16c20abc0278bb701210abe0138be117e20c341858ba720ee0abc528422d845a30425dbc6650d6d2946a1a8adb0bf22b7a116c22d0d0a50fa119c42717f508b60d79127045a0c04186823f0d821acc1198a2b0b8a2f1c5c189578b5e277a119c301061a08fc51586c10d662e042e28fcf13bd08b68938c0a835f06bc116868517d508b60d78bb71856109c0d78bb718561b04893830d21e21794359830117e230a4341822d0e2a17145e785af149e27d452882d10bea1ada0d7d0f1224e06bc041925904662cbc6148c1d20ee255c02081be8ec3235c0df803720cd08ce61586c10d66170c11993891816086c3b0538985720c04186823901060c2c4e689df04f63f3c157938917c549660d7808305721b04893830d21e21794359830b060219dc340903b0e2a170c119823904f60abc92c89cf0d6e0a4c5f15259a1e22f3492c8c3917c62df473c525984362f220d7d127165e2fec5d183010d661a0438a903b0f9219dc015909d035e010c1b686671886419c46e88ef0f0223aa8f6cf9b23da4c1a618c429186130160179358976f19e45978bf092af2cbc17082dd042e086c5e7802f285d1d862138bce8d6f278c4f085ed13bd0b8e5898b09162a1dfc3b041af8d0243c4185830f20f206bc97590d50b4a061a0d7c6b30f9240ec180836d0d6e0c3c18582e30056010c84e923f0e2a1af43ad81af176e30644ab8c04980317cc4c249578e760ec44ab41af8f921acc361830f029a226489e81af0356118c92c8c00971b2cbc5c6867717312e06a3e830d06160c041878b9504362e02a18c6c10d6650c42e4541f80664d72893c6730cfa30ac2139126a5130a4441f51278cfa2fea83bc2e105be0a4483b8ba705262f825bec293283e445a2abc5570ab638c2524ca4914961de45264b0f89d6461a582c40d02252aa63bc89e6871f0e6416783c8848b09141c7834c839b00bc0e64aa5a5122df2551c36906d601fa27bc4f7154a13e427a8aa289ef2c1458784f715512cc63c2877b16612c068c38143224d2a965808aa495d72bac1228ae2a97700ac94a41cd84520732947c62b05610a7e18c829e8a2f1c7c28b8395251d52e628b839514014fde366849d0efe4fdaa5bc429005952d62f585e515f952ce71a854d1e354fde38088bf07b12c0658084fb161d4dbe0d892798736061a0fac05326dd) (ReplayFast.packedGroup 6 0x279a575d333266a113c2dd47af85261eba574c6fb0df20f72573d10b21d52b8e3ac87510d352b7e3ac912526661764a25801707c12b765bc8b7b0f0e2d6256cc3070606062a56ac78509ea4222569c27b25292a1e009807c8d9f0c9c3674a5182ba291e13d807e945f074c15291948c9b09943264a0d8432009c28b4a0b8f96439a504c15d25951fee1fc87fa939f0c44181823e8ba7153c93640b18a5602c2104c2030ca6174a06cc0d90411065624f8194918f0e6c0c5422383fe0aec11148bd871220ea45cc36306b218ac32748a589be291a44fc569200e49348dc489581323b2a431d29d001a0b2c048485d84d620fe10c842c85c70504171483982d24c3c950483196d24a82415d2a102d202648e246238c464a0a413c46707b90b6e02082da8ec3139c2114707a8920ac2369c35304be075458046c3884245748c646c1843e10b235ec2970ebe196a359d449030d177e02985df07c11aa62e8864d852a227a324c27f2329091e2e88295048d188e3e580888c1f2eb441b45f984fe40ea28bc03925061f2c7da438b81a60432175c89d21bd0b6616c838b10560e520cac4f5032a1dec28b40ad89f2127405682ea8b8b0cb40c892268a3f12640cc883a8153066405484a30f0e20ec17e9012898f0cfc38a445b833a13e445c922a88970e949a743958daa0ba219cc4c7234103c606780f081a314641ca80d11402218c46342f58dc20ce417a4325893e03340ca832485d71b4c17588270f7a217445e844b0d521d02180c15d25ad0b8e0189260845b151c11642e1813245ea16ec3fd07c102e605c8108858b43c460e422d87e2487a088c75f0a3d019e1168beb0222019c13182dd24be2cbc162826517c61a245f042c585ba2cbc16281111cf21a245e742dd858a019c16e826b17910b76088822d00ce098c35e86b306160c0416f82dd185630e4349807f02ba05443ad83c906f90b167f082e3058a019c13182e105ba294430a803303f10b16116806704c60c34180823f05890b8e1ea806682db08b45f541118bd605b40888067045a098c1868301207608fc1628bc8822305b4171811100ce098c92f8fe117890b8e1168fe1178d04460b681110bd60c04359868d0e2a0c2c35e86770ede08b4033826324be0c3415882df207608fc7f08bdb17ba2e0414a8aeb15be1d7c37f877f17ae2f442b88ad882232cbc088416d845a019c13182e324be2cbc0b68bf104ca2f820b6c2e3285a17ac18082e30d1a0c2c35e86770ede08b4033826324be0c34158901703b208e416f82dd07920df4324816d08b619320b6c2dd02da07740f08ad488b717ac1718677202e08b4180830d03b208e4359868d0e2a0c2c033826324be0ac484e8b830d6d0b8e016822d00ce09ac5f542c58d821acc16e85c303e508b67e28bc9045a50fc34c86910d2e019c13186bd0d660b8416f82dd04d20b145f1825924d60b3ca1e42c5a87e1a5c03382631f8a08b42fc86910d661b042e2830d060240ec11e86990e2a0c2c35e86850ede405c16e8afd08620b1410e81db173a2d445a6877f169d0b16033822d04d250fc34b82631f8a17e434886b30d8217141868301207608f434c871506161af4342876f202e0ae416f82dd16262ba45738b11162a2c2419382e3288e0e44329877f10622b6c41c82cf07662bc2116d3d7287d06ce2b7817720f906be02792b10c1a0f920b6c3010d661c5456d8b35168e2d245a287810bea30f2033c067050a40ec597806702da1a5c5fd416d80ce06bc36086b3061a0c0480b8bfb18161a4434c8fc50b86304438a823d17920a1459641119fc22f3a033c067022206bc60b406780ce183c9184111861604440d78067061a05b4006845b012105b61858111035e019c186870706020c2ca1f81110d1a05b41e486890d661c5435e81af0ede405c5f5830d047e0b145c081b30862188c35b83010d661c545df8c3d07622bba0d9d43f02221a24180830d047e0c2c346816d07921acc38a82df05ba06cc325864906f906ce360830d107d05b6a1f81110d120c04359868d0e2a019c0d7830d06160b7c11681b3047e05b404982b104f222520b6c301061a1a240d9823f075a4254359868d0e2a1af4361816d09e21d8416288958d821acc18685c9107f52d46054761861a0c2c006801301224a3c21141b388660c341809079287606cc517422d80ce04440d7830d061608b4383c45b213908b6116943f02221a2420b462386020c34a1f81110d1208fc21883e70d661a3438a830b0d7a06bc3b78beb0c96192492f8acf15a62cc4311422d835e50fc033811108620f9c34483010d661a3438a901717d61b041869021047e183c90b8091001a188c1628b810b921adc18586bd035e50fc088868d0ede1a245f58be3045a39e2162c2c526b9188e5f48c3d184e1c1c5ce460f861a044418581af08b517a65778b190efa1e1c3c48b7888b72d84158411180ce06bc36086bd061a0c2c187860f0c460ac431b8091012642ac006807b02461d8408890710bd10446033830b035e0c3415880930122003403d81230d7a1b0c27881770a56149422d8111282d116e2148bbc822350fc0338433061606bc18682b10122003403d830100fa0db45f5830f022208fc618821f13aa27740cf8999282a0422088c6b306021b0c18784090c36116c0888a868ec3019ca1f830b035e)) (q (ReplayFast.packedGroup 6 0x24863c5878313250ba6174860b8dea037c19cc3cf079a2eda174c9390b5609b45cc893d06421b6419c896312ba24845d681df0bfa182c4c6859d0b6e22143de82e892bb2a1c06f433981be107419c892120921884283433981be077c19c861b1cf10ce620e85eb067225742834b9992722da42934a8796d2107430e8c1520861b7c283857d0d4626261688a86927309b406f88cf16d22d3c49c83cf0a0a26249c389790f1626124c4c3cf079a1bd45db49399272239a4aec3cb0c361334a56493996d22f04475891d969e246e136878711d9245e1d3866723ed18ee13090431fb61a8c36f90008a4f18ec01644b98b3a16da06fc0df04db2dfc46e4261803e004c308861d26c9037e4678bbf150e0dcc1b182610512037a130cb99169d037e5b48bc1169e1df43c48737079a0f2c016873b1e1a39d406f82611396182c30d826d03be149c48c891d122a0f4c25c891684db0f341e58937127e24e449983d3097224d2130c3cb1e1a0f344bc898912360984305861b130625741e984b912dd098600980191e6a09b410e806b197d037e5b4841f05a20d0c30e8c150d4608ec11c937d04c2037a5dfcbbf11d92f061e786dd0b952efe4678379150d2ef69f78d8c976f019c2dd4bb59c4a37440998d76976710a47744b8d879e0f2c5c64baf96f223a25d6c92112c6261ca4b893c87330e641584bab884a39d25d4c3cf079619947c54ba7840240425cec6130c22155a5cacb9513221e2c4bf4b9b93261df44c842b587520ad2594cb2917362c4c14c8e9e9737343414a8d1497331e1c4754b958f0e1e244be4b8d8cc617824c7c1f926f9248e1e783cb131e409c491452792421df449144b98972149c23d439586420e5248fc91f1802257248fc5ef123d17de2fa85f712c1244e489892096f32de4469494d89a601aa48fc5ed12c1186630c81f08ac315844c6491392261e1c48f456193161e1c4a94557929a25843c38962894f155c78d85611c690fa62538cb9197a0fa465d4b7b890a0f341e588eb0952124446692af11c52de62fa88ea80e3004c00c807096df107429a8539097603d25b4c01325cd2d3e5a7903b16d20a147764b6996d23c945a7903b0026006415c8b6f081601bc97392d10512037a5b7cf31169e1f24a0a8d9102ba2dbc79d4b4f802601ec0a38b691e4a2de46948019011e02446648c1b169e38fc1e58f17183250546c880e516f623347a4844b234a234c7a7821f0bae3bb25bdc0192892023c05280e5119a035c085818708124b525bcc3cb1e2e332401f8b4f1c7e2dec1f383f107e63cc47a48b791b222e346f58133013248dc41890ff088a3d0c9a18f3a971b2d3c71f8b791b2203941e58f17007e2da47928b8302923cec8d492d51e852e0e009807a97030d7c05f4b7996d23c9420e815720063cec3448b7896f733245a78e3f07963c5c01f8b7b1b220ebc7768b811bd63f0c3e7904728e24d6c73f4b81875e3bb41e58f17007e107400981412412461c03c815f068e03ec3e7904728e239fc14680811e9a43a475d4b7b99922d3c71f83cb1e2e2da4792841d003a02940129153233203943df8deb20a2057c0b381291e86052493e8f3b0ae23cc4085845d088e23e25b4cb7b0026515c5b44b7f802601f41b6807a96f7109c7a64b7988523d325b7c45d088e23825b4c4251e752d9e1e58aa526512d66033843308120f3400c83cb0122023c9008171054a112c829946096a317444744b4f80262d360a8807a969710242194b49879a0f2c254849111f24abc4b348658dc6170a077c0cf0662126407786ec90830c1c81b44ad895a21044324b4785324a2a3cec6911dc5131e3ce84c6968b502c59fccbb167b0fec78c4b299dd62c4c693444b8682112a17ec513207a1c9450082fd249d0abe364871f055d1de63bc871f24651a9e0ee863d0da217ec36588af1152220c44085b50d4e412a53cca79093e12a4594492f92621e1c497478587360e64049473f8d921e1437640d388521cfa032c34101a601940874b3b89be142a59bd16b07c92cd601c82d296630094a364b2da9162d9a58fd17d01292c562148ce4948b10c430984108e1b137426b870d26e1287606a936e88b3114422c90c493973cdca508e748f5f00fc074805e845707ac7f540df943a0f5410b889901be389470787af1c31037e1158a1d010640bc01689cb0d022264205903b0f92289c620836d01be2c7458a829327d52876016822b08162874021909d00563e9250ec4291882347a4e5c3d5042e2c444e58d071a1a349c6108d14939700b4588822b0d36044c1ea8217163e287451389ca943b22647128e191c7a38e49168e0f0d5238ba4e5c5891132102c1ea80df13ea1f241b68a1d1396065c5224b1f87aa2264a4c8a270f92057458f842929412c7e7318e771626059c8f74b19a4a220da188c2991d51037e56c823901be0c440c54b11a13a081c94d422b9132102c115867d0d264a6c81d87c906da4b540ab814702ba0614159802d16224b1458c8b1d88523b8a58ccb13162b27fc4e183b102ce3d0a589c293052e3ae2588cd291a4e34046908cfb19fe347c2a1811081bf0c5c06f802f04712c062148f0c9067026441946c38a6a120a225c2070895163e36193ba8b0f161c2c74a8d880a177497f45e7951a450210ac5e71fee0854048466ba22603dc3354aef8ebe) (ReplayFast.packedGroup 6 0x1b242f98b7b0e02229c81e84c7032e234446b86090896238c29885131865090606f87a70f4a0cec038871f0eee080c1e783cb2056019c00f80130032007420a8411045e015424288e911d6021446683310e7e229c458903d0f76131c0cb88d111ae1824471851301e20f640cd88db04130d7446741978ca648f2038c0df048201c406f8203079e0f2c815820911de1e4c3ca8377072208bc46e818f01be1ddc00f80130032007447488df11d6021446b832d0d9217cc0cb819d07121c0c46888cf114e0ea406a882f03060454090834f11b508be1e5822e8723007c0098019003a0ed2117c0690829082603888ef06ee037c3ca8793003e004c00c801d11d6237404288d716f622f2038c20300ce0bec00980190122023c1048071045e1bdc225806d16cd08be00c808f0122085c00983cb124625945528fa500da08bc225860907ea25dc80c83d3177501c6477818f0032024403386f700e22d9a104c2fb04060e4400c8091040e023c06f801f002600741e584c3082a104402a848511de1e4c3ca86670c161b6426c869d048618e4104827904720c7c1a68397076b2374042819f11990e5e1cb894f12e60ed44a0439781e223d447983b512010d3606f87770fbe1f9441788b31f96088e4aa834d128d082620f83cf079a3fc49ca82228407080c104839181be09063cb88ee8413080c47680df0cf61ddc12083970c2a17ac1e783cb20560bec38f839123ee23a447388d70412194c444923c8723090417d80130032024431e825100f9090630f82030676185430e85eb079e0f2c815806701be1ddc3d3879711de0e444c689631322261c4a4897f094a491c4538887207a08241ec82411262144c487860912e90e462f5861f0c3a1854101833b01be1e9c3cb88ef0eee1c7c1e783cb2056019c00f80130032007447488df11d6239c46d8085094a0e4492388a7110e40f410486ef098e235c28988d10c12238a31ec019012251248a7867b01bd080e009820300f9172e38382b2840718f406f867b0d0e1ddc30e82fb0032237410180912892081c8a79395048623b42f585cb0ba90d3639083870699175647588db065a1c0c1c38f3f114d080e46e863d01be19ec34387770c2a187430f85eb079e0f2c81582fb003e004c00c801d11da23a446f88eb11ce172c1968703114e221c417873911ae080c1c482090baa23bc1e9879511c6021436c8b7b11a2065c41d4739840e0ddc15b82b3073e23bc121944711b51c161039493056d1b6606f83cd0796038486384830ae64d1a31ec61d0bd618f40f488dd11da23640ec8a9b11d518f60ec86150c3a17ac1e783cb205616d606f877711da23a447588e711ba2354364832d0c7a167438192a90b691a562698069293d0bee4c4801300320f2c06f86d90d2a1c120ffc0df0eee0f3c1e582fb03fe080433788d711d223bc7c58651245d104e1e5841307d2237a382c69916ce104403746d981be1b6438288eb0dc61a645b346e380260064371470591da1b6424280df0d921bf446982b9079e0f2c34186990bc22d9c4748baf00aa2e9a371c94d00dd1b6634a80de8cdf0f3c1e581ff0402235c33788e88d9b121426484bf11c2238c27a85152576234405293ac8b970f3c36386d10d92172c4c2463b8026006442f43b3870e0eca30cc4212431140e28193988c23140c859460b874e4af22fbc49d16910bf63bd82fc8b6f4f44588458782aa161a2b0c28f1411155e1e687608a4f15b44524505854a403a281d0fd0865131e3bd94b88987081ca5744b98ad24f021d1c6db098d02c621e80b0873b0e743c84377859a245a053c803014d0ce609c9162815f0094057426d82664282130c1ff040224b2122c41d272508ae1e686df08c5088e373864e844314a40c3415b879a056a0fcc3cb0862130a0fbc3cf0796257c815891483d72b3417a415b898a1bca06fc0df02622e0a06fcb4f16fe233c06f826d02b609841bb81eb067217ac0ec801f00262e5428181f903ee2e74475878712d624f4250870483f317ac1e783cb0c2a187c81585570ac207e444288730f7a22a4110893b072a2642110c78712d624f4250923483f307e43c3896b130e167436685b683f326144c886d1097107ae1bb826102b6076413680df119e2dfc5b48b4f083e0f3c0fc85c30d5a1b8c5ca802d0a0a24ec4c88b9b06421ce41ca8b8d236a20844128561125e20bc4038221122607ac1158927048a251c1d1814b06b1088610183cb0576088c11085f700aa10c420a450596d22d3c0fc83cf0b861b8c48d41f986ee09840ad826d01be233c5bf8b69169e0f3c00f8013079607dc0fc90270a0a1e1c1bc8b950ac2261c16885ed0d463b9c2c283b11c7114161bb815b003e004c0fc88cf06f20f3c1e5815b00260ddc00f81f7204e09844c589850b3a24ec36c81f903b209b45b48b4f172a264416883950d4620942188883123e16da1bbcb4f04c2233c1bb826c85d30f3c36e86110b85098617488cf02b62da41e7801f00264d9436e82610b850ba60ad82e90a0a0a0430580df119e2da420e863a8a0b007c009861903f10ba6467815b04c23ff20adc0df119e0ba4282815b05e91416174826d119e2d3c1bbc8eb0f0e0ddc47642e996d224e41748505123a149c4c8491d923a14165a7826d05d2233c06f83398a0a248437b8338924324844c0878112f9))) (q (q (ReplayFast.packedGroup 6 0xf3c1e585eb027a2d9c47486810bc1056e06f86870d1a2d9a062c2fb079e0f2c06f80c50d261a3434085e111d23b9c09ec06911a617c45bc82e911cd031647680df0eee01a4469801f0026006400e841316ce12142f586870e1e23ac1978709114e22a4459903d110240140ff8c03027a0214062879711de131c468815b11b60f64077c5110a2603bc471415b91da037c3cb88ef0eee0abc10440c5803e00740098019010a01a446988eb065e037c3bb88dd0766236c1db819d119e03141b088d503b6236209ec0df05f615fc9748ede81e301a446940ed8dba004c00c806f00d61b8c30b8af281b3234c46c81df11cd033e00c85ca818b004c1b1807a8153037c3bb85d511b901c60388297052a343a038cd1705323a82034c8ed04060f3c1e5902b042e0f3406f80710d1a01a421887a30b12160c2bb847b015223ac47488df0be63caa054c0df0f4602a406288eb01be1e8c3bb83cf01b207dc4ad848b12b2056c7f3845d1266247c06740d981be1ddc24a84a112e2259c2f9815b08ba24d4067c0a50d9d03160098019079601b447f890111ee17cc87040a98152258424b897281531264255895a80d3037c038843300d202a424280cf018a1e4c5bd88e4819f033c31080d911f607e447c40d981b207e4249896881b325b424f8966819f033c06c896d095225ca067c8fd1202124447d40c5883a0f341e5847b0157431c0708534815301a40548b7f072102a60548071086602ac2058e3281570314034807101be1a3410182fb01be1ddc1e783cb205623a446e88cd06761e943cb823f015623ac477820706621bb438f80cf11ad031603480a900e210cc06f868104060f3c1e5902b05f6107400f8013003200741d5839101da102c4e780c50c421e4c25e90530a620c5c1038091031623bc466808511c2065446840ed8796392c7278b511c85031606f83ab040601c434680ab079e0f2c81582fb0476076406288e911b223ac0f681e911ce17b42da40c581be1ddc19083951ff222a40764069815201c421980df0d1a080c17d83cb06821a5403480ab0476105c7f281d9090a0c5c08480a5018a132406f8777003e004c00c801d010a238407888eb065a2d92078c8a711521c9442c86cc818b037c3bb88eb018a236455188dc818b0c9c0628a3a815301c421980df0d1a10ac10183cb01521a5426180690156105c24284c901e22374475818f027a3e1445e81ab121504f606f8777065a1bb4458887b117a037c3bb892b1252240c27d856681e30f0c06f40a981be0f0c05440ef879a0f2c0708482819f22fc0cb40ab879e1b1c36486d10b862612054c18f01be01c4340842b079e019c17d83cd0032070c05487a90db21bdc1d488e301561444900876523ee1b1436380df0eee03bc06c80f111d61bb4458887b0aca2392055c2fb00e2037c340818f01521ea40e186d911c610cc3468203079e487435685c3015603bc07880cf0d921b444c240f186620cac4aa40cf831e03bc06c80df0eee033c076c6ed11d5033e06c80cf03861b640c783cd079622c43dd80f101da0154052841709b2091423140ef91ea23f448088f1092222f2055c0df0d1a0f3c34081c3243a1ab42e1911b0dee063c1e5902b00ce081c1bb860b20b60cd418f80cb015623d447e890111e612449b040cb8daa1b2449d40ab831e03640678243069a03b405283cd08660f2c0788055082e2d6423184f30856037c3bb80ab0196159c4a840d98932124c4be40cb819e090c0c784330856037c3bb83cd07960d3407880ed00aa029411d841716b2076423184f30156159c4bd897d12f224dc2f68a9a8157037c3bb887910ee22ac41786ed044502a60c780710866037c34687770406019c17d841f083a0f3c1e683cb0dea0d0c310879305d2141c05487350d8a1b1c38586e101960c4c28090c70156238400f8013003200740fc88ef031a0212065c433293e070c0e2842b00ce032c09e80d8819701540e1818f01be1ddc11493570376032c07740ab92ee23ec4a78967126a02ac7fd41f9891a121c47e418d8a2613d47b240ef803e004c00c801d11ba23bc466808511c2238c195849f0a2621fa06cc41d079a00641e5823926fa0c5c04890c70a620632054c3430dea070c0e28067083e0f3c00f8013079a0e8409080a90d8a0d643709381131e096a054c343086610743568719081612f411f8531062e07e2038c0df0eee080c1e5801f0026006400e80710eba090406c8411090a02a40c7858d0f52188425e808511c2238c28980ee83f3006435a818d040e0242077c4f505fa21dc2b140a98406036411783cb08220904038875d01be107400f80130032007405487a9010a0e4431084bd0a0e2384471853109ea144c72940a980e2090446e838d0406036411788cd0796105402a841101be1ddc17d841f0f4612dc0fc88eb11c623843648fcd015203bc45388cf014a02ac81e88d9245e0dcc15686510c9e1a7206cc07104060f3c1e5902b00ce03621a7c2b3073e09e206cc75d083e004c00c83cb11d2237c5b3806d069e0364225867111ae194c7a38f1507d63c8a06cc8e90eba0f3400c83cb11a22dbc06c88e307a6208a1a7c3cb0df61bd447188eb07a617cc611424180e21c7c3ae80df0eee080c1e783cb2056019c20e801f0026006400e833b0f4a1e9c1208b6700da23a446f88eb010a) (ReplayFast.packedGroup 6 0x20dc40a90de871b455c6bb438b8ea642421c4c75902ba2cea07cc0f9274d049e09392e8870f0a140a392f486ef0104a48436b8c6e09121a6d2a7192d049e212812724de049c33c820108560d3479c8cbf1a3e0fb41b593850d1e3cea1b5c03f109a21447cc9047238e3f0c8a88eb11bc20b8c6c3434d88863ce21a1c21923e50cd6a118de484b70aa412d4127817a50840934331909e3eec79c8ee31cea20dc2fc8eb0824f08042128ee31cea32fc1f68127208e21449c2832f8d0e3cea196c35504bd004e0098b2c80cb004c032432b8026440a108c01304210ca6009838a840b004c102432780263efa191c01322b50c7e009942a85fb004ca0742fb802644ca176c013211d0ba6009844c8577004c84642af80261c9a156c01324450a9e009923e84c3004c8ee425d80263ec2128c01320ad09160098422816f004c05b402180260082120c351054e0972117c29927a508ae99d874b0e8640742844229874a40d415b4227802641e47df81230f910896009903b09be0bb484e42239fc238ea104cfa90c9108062138200840f4bc42eb4203850a4a52100d403060238ea0ffc0e91a9107f61338e3a83f3057c0be91051b6d07de14a821904ca183a0f6c3f10a7a11a422380e9095907a6009905e83b71b9c85e419d82b24834272809b0062461c09488c1031603545c041979dc23b8c2238d76832b1df43c08a54831b1314085415b8a22059c89a413d80262c6ca458770824f0fb47d7412187f210ba07ac21b190503c667a821b192103be009856b0846428c83691be81db109479c40df84f6097a06cc15d2881034e2128eb0815b1b2405640d1906e3862067c4251dc5032e2128f26818b109478640bd884a3cd205cc251056502b61968703117e28a2054ce4d01ca3682042c147282501a681f922480331bec9bd40138032004c03e837900f5007e2198693082d00761cd80d5024d006603488d300d202a400e8013003201bc03584c911c201a4054801d0c76004c00c806b00de133c26980df003e1ea45c684c9083a45fc476808509ea2ebc79a401f80d2004c00c80a900d601bc00e84bf09a6133c24288ed01be1ddc3cb8aa3019602e400f841d0a620cbc37688a7115220bc44080bd015a24d417e893e817b1074298896d130203444868a1d022a45843bc89430242241a056c0ad15aa02f44a0835d120902f6392851505fa24444a589090242287205cc06900260064054806b00de007426488e0810b01a4054801d00260064035806f099e239200fc06900260064054806b00de007426988ea803b037c0348013003202a4035806f00aa03d4042801f003a1e8c076861b01fa2bcc36380b9017a121c47140bd923225e449b82010be2077c19140b980d2004c00c80a900d601bc00e861b0996238200ec01d11d5007e00e806900260064054806f003e186c475401f9e56021406f806900260064054806f003e04f2042c06900260064054806f01be0314474401d80d2004c00c80a900de037c062806b01ea23b43bb805505f61b2405c801d01e202f40428ee0818b0f3c1e5860d0bc21a0420840bd865e08042fa8809044d02164bd849112e100760348013003202a403780df003e0074469401f87961a1c3468410803b0cbc06280b90dfa037c1d587a90cde01a415d88d717522ebc0548055003e00740098019010a23b403580f511c6124439f88af100e08940ec806f083a0f3453780d90de6238428380bc818b1bf446e80c50bd603bc06f40c580d2004c00c80a901be1bf403783cf0796104434085e1175e037c054832f11da1b243bb80551fde229c457903d100e03140ff8224818b037c0348013003202a403783cb08221a3405c806b03b22c1479588e501ea0f3424885f712de1bcc0ef8934817b13d479340b980d2004c00c80a900d603d406f806f07961e9c2188a45082217ac33d860d017a03c446e80df11da0cbc15e88e311ce235405c9023119e0dcc46c40bd80d2234c47686c901be1ddc054805505f60cbc7f788af1166201c802822703fa080413080cf12a6260c1d986a7128a094449240a981be056c034801f0026006400e877711a623b405487a30f261e94174808511de237447383290da2031446188811ff21c7c22d80bd119d03162638195145102f63a08f8f09e6238411580a5017a20f446c40a9818a01a446988ed032e235c0c68777003e004c00c801d11d60cbc3648703115222c4459888110f6401407788dd0152233c2e288d1074a1b6447180b9010a41943d48b7b033a13e43a085630e3a14443ba40b98eee1b2438188b3200a22a444083cd0f2a23bc38f838d0ef248a43a0851f11c204e446684c50d9e1bcc46c40a980d2234c0c688ed11d602a4472879511de1ddc364832f0e061c7c454888101a61d02054c06911a603140c688ed032e235c07788dd057a23543bb88eb0d920cbc38188a911020bec29d906506c62dec29d88dd11d61b2446d80a90e420e1c1218f8f1076033c9b188e1031e0e4418280b881df1ddc47588ed0d9201a4469832f0e06229c81e801f0026006400e87970f4e23bc04284c716f6234407783d911b60d6c46a86c9065e1c0c4548881201a0abc46c836b119d065e3bb801f0026006400e82bb11ba1e5c3d387a511de0214475839316f60cbc36486ed114e40f42638a01032b03bc468418d82b6)) (q (ReplayFast.packedGroup 6 0x28e33994210ab232ec2ac8e710ab2508433c851501464b9c00881f5004e171432482910c4507d6a1092e7001a500414791750ab20f9c1ef843d03ea223c31d41f58b1e13c4157931481475004306804f0cea0a3c2ac94210cf2145411d91750c4a096c1548241271600440ea94a7282607d41aa836708f60d7429685250b921b74051460d8ab219e4a168675051e508428a823b0c7a18348ba463d8b2a3ab476f8265159e129c792463b967a479a311cd1b0c4300e431145c59dbe171468d45e1a0c249922acc301175615642f0461d8eaa1b122acd421280a19cc21286791e6a0fe42ac92e700223b8c68f803922ee4a1475887bf251219222acc28f0cea156421286792842528c79a83f90c4a091427383f5165e4c94a16860f0b9e17743628755262a16ac30087b710aa10bc30bc4a71e751566a1085592809185607280392351156633a86730cf2455ca108425294650b479a85591b0e38d41fc812101ca4aca307c04f1fb250e2306c04f246221f4332932c8c1700c40a080788ab315642538e3e8473010c9e882ab04721826359808e8c070d641bf45f7a48a0f922fac7f70fea1fa47cc903083eb0a3c0fa9412878b10141ef41f58c4a4adc2c7864f055e0d9c278843d03ea0f941e28665294d17ce2aa80e705c117b61498167143d178619180c48473010ca24830701ae08e4022432d84fa0cb2102c2050471175e14593108bab026441c432386020c8a2e5c02b0109170e04b9204814f009c053456782ce40a2289c36d0a15124e1f883f31ec5029e10c90f7223a1f3c053805888af0ec42ad81a4864719cc19180f51e350c8e8ab84570a2603d41e8926f154a3c7c1918151228d0c8e02080f50926360c65d8e311ce200a4a08821d1bba4b7c1918f1c8927010407a80330925115e2b380f51dbd0bfe20a8aac85e70fbc8ec414385fe1b4c0a184eb08ae0bca2b3cfe1057203d41e885c30acd17168bb8eac8b8700ac7f085131f4e03d475683771ce1124e2498e3122ae02146c194111bb9089e11390f68a2718e428945b58d761ab423141bf852609940df458fa522163a051c5e91e49011e18b8305008e028c15343c589e20f1422080208b1f526c27886b10b910bce35882f3216e13c2289c513005916368a291048a3f0ec44ea45138cf2144c33b851e8acf105455285152255158e010853d8882028a28fc0f507a20a3c81d8415154a3f8411d8acb0a2b145465d45138a26098c7eb4515a8fa3be410e8e668a27098c28982070cf23492289c4fb01ea144c28a8d2501ea19dc68d4515807e098c28a867700fa01fc006802326a6023c0af853d1dd251f46b1851f1d2514f61f98f448a3f01743e087e9220a051c6f3451580aa08ec07a83d1082a2a9476f947d13ad144e289826320763122289c2630a2640ec03e800d26a619dc6478cb504ca328a289c263207632ea27dc2631fbd0bbe17790cd209913e61088b1e898b3f9c9d044a58e0e0242236c2bd1435113e227846c8943139412244598ae6006426c87112315104e31484128847189c9b6441d8c5609f496d43eb89ca0aea1e7c4550afe407a07ac0f507970c049ee43318a963b92113c7d30526515207ac3cb01ea0fb41f583cf084a128465f40f581ea4f4420e40f581ea108c2128d1f083a35c42138f37044e46bc100833108b23cca20ec0f5084610945d5841d1a3e35c410084271e6e32fc3018fa1208e3ce442883230cea1564217441d884603d41e78d71083911662a6842e8847108c2528201079e109c2128f37098a13e49378e7508b23ce48d28cbe89f33b8c51f8f38898b12942138201084a010407a8f370646113479944599b563e8422c44a581ea04ec252914725d1129625280f50276033c26292e924c2004432482911f361f3c8239285175513162128e7522ee3ac2252c0f528c6501207ac42701e9127e2c0866a874318b457541278056080a07ac0f524d6127a07ac0f51dd21294262812701ea3ba421180f51aee127c65491a507420c7c7754127898a13e40c78fc5024d13e6262818f024e03d4269cfe11dd1131610080f5093e49aca168ee888b709fc94e40f5884e03d44e8849e81eb03d4262805508560ae41e88127043e17ac11d845a81eb03d46328de7094b00aca2b849e81eb131424f84d313a203d21cac54d094a46da07ac39507a2049c2f5820102660ae4215945702ba00ac20a823b01ea2a82269c49f0846131e5098c54898b109ca16802c89873f0c0b193e2895b44dc3e344a590a610ba24fc427084a108c6c3849f04020f3c25284a9997e00ac9738f36894b00fc8d294191e72411c4288427270a3cdc33a8f3a8943109c01584931e6d127e2138425092f50b479b4495990616bc662449382a2504a241c02923f911ee1b388b888b710544eb44599b5249bc62d444da2ca15348fd43b38ade0eca225c1590062498464b44239fba455c974441f82264a3220ec4251a3d104e27482448823109c77443f589d218bc122434d869a31921e7c3cb024d0f361a58c6e87973f8497443b786360c540c1906e83434dcc0d043b58c5609f49db43b389be41b4156862f02b2116490843a19aee37448bc8ee4824f109c1cb8126873f09eca5d439b802221aa1cbc30100590e565098cc4865300ac8ea8fdd00864274158914f060a0834194806a8727191c2c74391852a) (ReplayFast.packedGroup 6 0xc8e215943f17da109c774848309723b9468a80391dd60c8c74f8b291f721e3c3e7875f208e3bb47e086871dcd0c8e77280271dd2345401c827f06463b9c1fc821d089a4404712815f1532054c2f043239dd209fc77286871dda0c8c339921b1ba112e63a281530141120e2138ee91a2a00e477083f709060ba413f8647241a35dc8fc92f289073454594942707190bb626f931305da06ca104c425041249ac65f418382924422050c0a1030511de4e88c8287770d1c8f243b782c621221d4c2ad07ea15a4316901d2425082621582090146109421390e28737483c241424b84d2092a141c0e501d6357a139c66907c90826212820924d61c02104c209084a49ac2138f37235a00c46c3828700fe3f1473a842b285a38d40728273028e11dc95883e708063cd434786170e8109ce6c38e3501ca10ac793810b07ee15444d289ab0836093634385988413109410483bb0e0210ac07a8f15084e3c4c3b68d81049a1a2c552424da40e0804072802501ea413c8cc92e1256a41441488ddb02be05241394209884a082493584271a3e3cdca168e35050620a46c3802501ca0e6c799824d25690e6e79c94590c563ac414c8fb925c21f4c1f3889d21de173c32b4283a85a38d46f091571b0e4664126c68b07f23cd2050c14909ca0284239856928b2493483691c3237d060e23984df076e12e43a98635048a40fc1d48b3703060c5ca044209884a109c104876d049a349468e8cfb240e0fdc0748d010aba274468387410d16348a126c76d0ee20a0c7978f2d1c663614143824d1ce600cc435839a849b0a1c1cd814920c2480c7e8834702be03ec3e68fbb0daa0a640e4824c8dab13940f48eae8737377c8cc868b28150a0e3b6839b004600943b28d49050644242bf855d10d604c469d81630da90e6e1fb876d073615fc95a9051209e057c0b182910ee60a646f48f4b02923f4414390608ee7057c3b981491fa209cc00792711d6d1dce6f3862305d2371a1cdc3f71c76352471e8287284e03a497090510522386417486490736188a3b8c42b240e41c494e8f4b1e5a4ae46c6802304e203a49708eb68edb00c410142099a3e3ce479b8f2707ee455c6c38025284e03a4970829104123ac23b3c16322de465a3b2c027004a35623b0c027004a358224fc027004a3592227c155093d0e2e26f838b09721d4c209824522720604227876e8eab013c17e847926f24ac23a9c56925b11d2e3728fe88e87120c4214741a3f21fea39fc50d066242d239cc56701f51cc682a847d09da04a236ac5f503451076398841c815302a407586d48b8f171c31b4477809e11dc239860884e70a1c03c9061002241cc1398eb28e6b057c534473384d246ca396c13b24d11c9e09b882a883b1ccc12243a584fa18ac327874f0d410c565b0827d0c5610741a9825f0036074c0ea82b7260a0c5418183a5273a1d547f9864e808f0c640234725843616bc01493a88e430264931919120711c7e017935700d51c7614c8d688e3305a404c926d0fe2045a388d0d50e11180e68982951a7102ee05d84e30c051c367a085451e5d1c2e01086bf03ad1c2601592e725d200ac97393de8d471e7c3d0466b8cd644fa350c6a301461a82383c29705263afa381c293052e3b321ddc0f51a310c761e083bb06391c0607a8f0c8dfb345c0b48dd28df7212c3ea928a8def427c53446f389ca091445b933d05220d1c12b824d1d3d1bbe5698e9e878b01241e246ed884e3b7a375ce27195e03946bd457f81ca1baa115c57f04551bae0758d848dcf39bc68c883f1e29135626a86e3a5d24fe21a1ce191cba0d0c75746e182662daa36ed4871b6d10fe21e843f02591b6662e8ce501ce31f236ac0e91aa51b4e027927b20d64dfc46445638ac609122d9c21b0b5e51ba083c107090109b6072826c8b1b163444a44ad843e12b42d943ed999a33741f68f528da30914367c4ef07c9170e3e590da84973eec0e484830b86092a064c0e301911b36073937719ad1b2656c92248d8f11148dd46b5a29a420a231d0fb0dd6118a359c57f2525061e10f8b34808b41e481d91d725d601140c34385870a0aea356d4ab0eda1cb412246a98a961d7c3d940c581ea0312353c21917cd196632c88368d2b0a5c01c878e8cf3028c076432182aa16041904659902a196233ad11b0ee6529a046c16924da304c0464673a54219ae609926c8c7729e431d434f81ea3b720fcc34f23ed03c6a3e80f081df137c07741b182ee07e200ec1b10039091e13382468c7b09943544635880619ca249cfc90c790fb61f6849283b71bec0ed40ad8f0202b22dec3f10cd50a7e186829e865b18d4196425b8c62096a211c5bd08450c862018ade8033006438642d986420b62339ca8b113d19c605187668cdf028c898466b804a1eba14fc317053d194e352948c86131094784423f86120c6411f40a39fc2028a18dc2011c810116021808f289200bc183831b01ae0cac0f380448c8f3b842a28ee48c7b3ff47ed81f28c7729dc5958b268c4718346908e3702c6378a306c5671a02059467f45d78676175a2e2d0c9275651343c58a56832b4c2c0ca944f144115664f28aa913c50e0e5a08ae116850e061d4813c86672b745ab8b770efa2d52198c6fb26450c8e1988eec8483013ca1c83e50966106a051c55906463c2418080a283eb0e0c1c083330fc5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ca095d3ff029605f41dd812a853b3c540208d2684df09bc1a8829c844b089419443218086023c0c08091229e4f5415842fd86060ac2178ce811d7a096e10d82fc841f125410d8b0884133c4431c8e6f0476107a100c631055219c4107825a83a300948548060806b0a2401a815705e2074426281f283eb4d6c6a840bd884e02f207ac057132902f607a80bd197202f407a8f1301ea02f421580a31e2a07d405e820901ea08047f08e6e840303d40fb8eab0c5609fc9068d81055a3c3c94e820122f2486c6ed41f5818a02f605e81f519890906277824483eb090405e83211fc2082421580a3198e3124641832f19820d0c661821b03ea0bf464b41f58412320c1a182b90856028c6638297048618ac13f844b0cde31540ae8759069a07d489f816901320d1c9874343841210ac0518cc7052e0d0c64b86590ebe1a1c6644343841210ac0518cc7052e090c3438cc90a9619ac1a6432f841210ac0518cc718920a5c15c82e909be0acc64b824504ca19144f44241817a090466242fd839209947d64241817a2cbc1908fe10856028c663820905fa325c14a82411982320c41b82650cb220343af881719920824161821b0d0e330a17ec241198210ac051932504120ae4121827f285a07a41d2844b145e31cc27284e105fa446462a8c6528720f9c1ca4321817a5012120c425197e274421580a3198e08242128cbf05d2325c14a86a518e60ae46418435106e0994664880d102e4c1a0edd3630c1106a610f81da8243180c14b82931da903b607680eb01d23552076cda301ca393a05eca2b0179032e1f392e2817b02f41048b2f019603b475b8e7b1a4a0a4c09040ed84120ae421580a3165203b46838e7d007202243e79047035251f473c85e52126098c7eb8764835303b4683842b014639f4104919d0b9e00e415c8b2901123e6442681a90d0e0cba0d4c1a91ce6100c87741a98856028c1fb927317560c8c70740ed841206a407681f71a1a3ad41fc8a0c83530ae421580a31652349c75c8121807250da076c20904320ae421580a3165207dc6868bdf00720224506842d0f9e0fdc13190471d5e3f5ca528d6b01ca386419080d2819702f459780cb005a0824a3e80ed035239e473b83f9285a383c2a6812110a2411c03080e5035f455c6ac41a9841210ac051947d03523d1c7a083f9285a38f42a6812110a2455c823932f1b1d06a610481f71d6a3acc1fc942d1c3215340d4874081db082421580a328fa4c9435280ed1c1e47cc739838b175503b6352842b014651f499281af1c7a47cc797838b01d906be352842b01464c940fb83430716034a0d4c0e522ae35aa065c0bd165e00b410482b90856028c065906b26cd032e065842b014606a473e8e731cee0fdc2a2842f0d521a1c73f41a98412032c21580a3043206bc1fb81a90856028c0d783f703ee3acc2a2842f0d0e1aa475d41af9d5e07dc79741a98e1a2d8c07480eb1b1e053471e40cb8856028c992808304120ae435291ff0686032c73e8e731c1e0a541fb80eb084a15749398e7510aa215c15684df086a207c3fe838d1cfe05746ac930726be0ec4131815f0352418409481331b79032e10c81f708e247cc71e40bd805a2cbc0d78fe10602032c05e41db804a145a05ec209085609fc7eb80a3017a0902065cfe104120ae4215827f1fae028c02980cb02ba1d641da81f50c0e184c2df85b906aa0f8c0ed873e865f341c73b8e7d04fb39fc3af8694819709fc7eb862b01964a9c973801104be0d1c2128f331a3e361c2ea8de084831d945d582190481032e10482b9085609fc7eb87650146014c8dc8479019609062128d1f0a2e3ce20d7c27f0856028c1048b2f05724c940278a2f03d206bc1d28a89223250e412083e5083612dc0ae87590a1d06be597832f0856082415c827d035d02f61fc80bc835f3f840f492a70b1e06ba197c42b04120ae419783e72872181c0d7432f84fa50b421580a3084a3ccc79c94b3085e1aa4197427d8856082415c827c81970fdc0654479841208645d544719a4e47fc79744538bb643cc7a8847c889b052493341998332267221ec29922be07247c8427da64a0a3c20980a3035e07a451784e7204a4464307405384fe014a0a1c62b04fa4b340a1831480a718ac00b805304be452c8ca432389be0914313841302a615bc89d861920da0c8a21ac0a30d0e41ac30743a5a64a18ac13f83a481930864a3880c900c10e96337864f172e435a0d7c62b04fa4c941d281e90c9e2e5c0d78729087a1872208c43508f90f3e0be887c87270a1497b438d82b20e4c906434f809e11cc8ff86cf116d050e0a1835324fd0bee07289ac84130bec1048ca885f7082421582fb01461042191c479237d0bee10482fb084e134a17dc209069e08247318323084a3b8c2138ee9071a10aca1f8bed07163b94775942d1c4a153417d8ee707f21d0421780e50d5235dc7768159079d0bee215943f17da4d9c20185d9256211c417e82fb08a615821c6c209084a3b8c2158ee107ee11347728647285a389407587411dce0e346e88abd0d0e165a1c6d179071911361048ee107ee0c8c2128ee326123894075855d085650fc5f687411dce1d541748e9f03924c24217884f10a21f647dd904702ba11340be86f2889b455c14792cb1aee2ed4363432384121094771834f084e3ba41918fe11cc5) (ReplayFast.packedGroup 6 0x7a40858c55198213940738167030a298a32bcca901d6009c1fd92b520a23b940b1856b157a3742323c6350c8e0c8c0318cc48c8f18d4089823b19523ba4322c21d12ad18d67318c8300c703aca3e90e707f6018a302c23b0a2a106c4eb85e5968a479a2dec3fb233111f614b939f2355116e3ae815f03590e362c1874886530a5c7db919b27910c8e10d826b064600042f2432384360a5c1358328845f15ac59d408d84d208ba03ac03921ce03ac01382192259018e03187ce803701d471a801b00ea0f8c1918d1f145639d404686891dc632fc42e8f36811b05343e49481081a518c09883ad071a10341d6946329021a4c7998f0d00823b8c6f0808d1e750e3677d8d9d1eaa3d944198df8811b0a5c2a3808c8647006c03a869707c501d600d8075064634041e59481071a1a24712842b93a2107e7078c7310ba38ea191c38d064634021fcd0d316761b947f482b48647107c719832307f1107e1e5841f25863f743e492eb026236dc7178e251a9220cc71b41f583ea38ba20fc40d07ce38cc1fccfdd07d338946a4841918e50e3634b83ca864738bc1f88c7283eb35243908e3680eb006c03a83e7212a07d42ea90d507d2481c1c683b5052e439c3e9889d0ca250fc343832301a6437c2ec438d82a6452490390d50ca22e1420f83f90d0e0c8c14b842b071a18120fad0d5257217541c5926b076a06f642e817393a2100a03ac01b21aa07d494e82630ca2054c0b9839d159a053493581bd1892345468382190ca233ec69086e71a3a01d495641bda53a098c0a9807b0046161422d829708fa00e487387cf208e016c07181bd038a057c1d58a1e88fb116c14b865102a605cc94e807b001e0e742c285bd197232f46608c6524c605a437d445b8ca2054c0b9926b253a098c03d800f073a2b342c28cab1cc6116c23e85bda4060d949cd447d9d3e2a64804445b84f64a720fac14d0baa0e2c0a98acd077628340fa841908690e363af865908b611f215ac38d0a6505ce1ce84df0d260ad40b94075909601d42de439d87fe425215ac58527460ad41ce81c0817b02f43664515817a1452038c0bd00e10b1605e82c48c4302f49bb461d817a4a1a30bc0bd1be5159605e85648c2702f477a4607817a391a302c0bd19b5180e05e8bf88bc302f45fe45d9817a3c722eac0bd1a35170e05e8d828b7f02f478c45b9817a2ffa2ccc0bd1b31158605e8c568abb02f46a64551817a365a2a6c0bd1e45152e05e8e448a8b02f46ee44d3817a34f2262c0bd1bed12e605e8df4896f02f46344497817a37b2241c0bd1d8111f605e8c9a88f302f47614471817a332a21ac0bd1d0910be05e8cd8885702f466f4427817a31da212c0bd19ad107e05e8cac880702f473843f9817a321a1fbc0bd1c210d4605e8e8683eb02f46ae405f817a34ba00dc05f003638d2036c06d0caa02da00dc05f1e6a017c00d8b39197e0fec793401b80be006c59c8f35029a07d41fc8d1f197e3b8c36081a9141a098c7ef8d6083eb05340fa8351199e364c69681a91de50d461a88a3f19fa34cc2018c4c86a335f477d8403196107d60a6869907ed017e02f81f5142638e463983fb1c6507d650983511a0a31ec20f80a503e9107e6828c7b0072392c6a8926b21b6282c715435194260d4490683af1a02098c71286c118e50d469358d011c4a31cc0d48d4883eb0ebc7158a0d03ea39e202fc01b1f12054c56690d500be39e41a88d23141a330a1a8c3511dcd017e1a8805f02a62b3486a823b253a098c8388011029a194420f86c1043e347467d84ad05222ca43248424883f19446248c83052e086c12d841f04fe325a02fc14d00bd0d460a682b900bf019c02f8350883300e42e190e6880700fc573401b817a3c6c1e5814d017a4354213801b1df2366c6988f6319ba439c01c87cf208e479c86d401b93a202f468d80bd21aa2cfc00d43ed817a32ea00dc0bd21aa109c28a815307da10ac1c5801b0a2e28340128d5c803702f432880671af23bd419180e9004a3bdc828862102be1bf4148807124ca006c32443298bca0b0c003832910310fb605e865108320fb420191490d39100e05e823b0a2a100c2178c4b1a5634c47d08d08885f02f428a842f1df233745068e78885f02f4215842f24c2008c7e385171ddd100e05e8651080510be05e8cad147e332a215c6510d39109e15c83ba884b00cc0f7929714a20acc5948ada883f00cc11d81ef092a2b6c52882b288070acc0388ad687f30b4471a86991e6a0fde7e28d871cea347c7938cbf1e7600a41fd80e900721bfc13c849685a300ac81d82d1234d0f8e05e8f1a80bf4b94838929d02a6161484a803324d60c041f38263004607bc11d8d771a2a3b9c6548ee11cc600b401c80e90b5e087413c805f161229c43e08491093a20045838b030b4e10e457a80ef1d3d0f2e05e8e30877749ac1dac0bd1dbd0e9605e8f1e872b02f4756438d856a14c21c5c0bd21aa32ea1a8d0d5082e425213cc21d0b5e017ca44860482e715ac26f81ad0a6205cc9ba946883f3435471940d3817a3c92067cf09017b4f747f080bc818b09e47f681cf06c207e40f840bd879602f4215867927b902f61e58bab06a2033c1c580c5017a01241c6840707c2173c32680d2871b109479a825b1d610e2e05e85f927b90d4605e926f27b90d0e2ba9256865f001c00083299002)) (q (ReplayFast.packedGroup 6 0x3f74217441982c618d21f4c1590f910ba67ee8ee28007015413886690d3a000c174841907d20fec3474419a2ae0ba6334800301061214366801a80070ba433890e708321f3c823915500461b64373800322ae1bba001c0eb0006455c0428d3a8dcf1b6437e86708db30ba433884190db21b9c9ad86ef93a2361a373c6d905d21a7407580550cd212142aa935b021619ba36cc6f30ce309c424280830ce23b8c33bc9d100e119c617480eb007201541388669090a13cc00186e71ba219c430586ef051a398a338c10b032e19da174c6fb0e0200cc8a481310ce2455c4e88d8705d202146f046718df61c048a4813100661b6487387d1118a03ac34e85550ce24e3c042868d1bd51c0637d86d90dfb03ac24d80550cd2121436a8e750aaa19c46de814722ae042c6ac845d0272447a37dc6fb0dfa4d6c4e88acd0696361c09882e91bc11bf637d86d921ce1f4446280eb0d3a0154334848509e61554338935b02161174566834b026234ec8c9938f088e378c9f98dea8df71b64379c0eb093639ec36a93ec8db31a741fd82711dce1a2436c46ef8ca2020c30582e304c62ca47d98e9e8db309c477486d90dce274477146e784e23ba436c80eb0aaa19c41a58dd08db309c458e86d5890a020c27980708d9f10a46ec469d8cd21a741e546cd885238ea363cfdd09a91aa621483e28d3b03ac02a82710cd20ed424d840313a24d6c32c468f8d1238e2339c691198919661f1848502164fa42e1425984be13bc12c42719f8a09c2168c4470b8509c6138869105a2196407580550cd2121433984f30aaa19c42a28829021611742e1868b888e04e40a38a608cb309c43488669079509c616880550cd212147e283af021609c4054865909e619e6a22867788ba269a32cc083090a01c479b427188520b4432c8485075e3f1401c808300e239d43998eb104e201fc0988d8705d24a9c6f046738106121403883e28ce304d43b3466f934a10c44d542d1875e3f14334848505a213cc9e8810b08ba31cc62a866b888e4a92168c083090a01c41f18cbf24de0b4496e8f0d1d6239d479b808d0d2e3cd2334d42d0cd200b232cc083090a1962334c429031e020c242801a8cb310a400d4657a4de191e21488668193009c0644279804e09e218ad2cd0629056e3bb815a8c4302a436c43a9a63a0ea214fc305053d184e33b80a282b719440ad4517a27a4b3a241cf35290a3c3222dc2af0eb511462a98332886b1a2479b438386664c141c14425a1a61144077440782be41ec2b343b78e220fb2101c5670c0d067673792991ced064ea3e85168323006c0c7807114260644101814909ca06749358e73254e064c65e90e709361f340728406832705246bd8caf1d4600e414c81928407284c0318203006248341318e730736455c569842510ba37ec1db8ec6884b31ac0b1865687370ebc77042038322080c0ae926b073631646bd885d0d123682203cfbb106e35b21cdc40707360a5c3288b8f172231ac0b18099026647445b587cd19c23eec26f856b21a620dc122850b193a18cc8df875108720ad2203ccaf1baa02640999237106211148698efc8737039424d42039b82357c6448099246e04cc41884451d16057486941918736185c7ee8149084a10d405e849b0c26080c953800f090606447e8439b884a058c8cb87cd1fba1fa411a85508323057c21e40718036018c0c78a1300e218840a484e503220676906819d230e15ac1b28b3a832301c4935818f0216101c0c8803901d6126c6bb92a70ca2052474f8b29032710f4044815f07361f320c8c07124d6063c08584070ca2064c95382b3052e052408a8c55069a039c132843d14e6297c0af8191267a0d6c53d41938292194462980e7254e325414c82b314be10f40b381930cb232ca21ec149109210f4131834710d6003c9014407880e191c01c8e63052e439c3e987d1113a23143498e7f0762157c86f878f034e116c73b4647880e194464092a70566191a32cc56b14fd191e14b899c8c43018c50980710c4200c490683af04c6191c32c80eb093619a40b188490ddd19a61d78dd08cb3018c50980710c4200c4323920d04c62b4c32b816318c9195e4248c968c8f483413183af1906398c14b90e70fa6207c98386931cfd188603886970c42191c075849b1aee063c6e88bb505d1191e0c7810b1952315414b815d0ca2039c632818f02c604cc52d822914bd18866418dbd1ab2158609982e88937009c01c8219225d0ba60759199093648da05cc623132d01c61748fdd0292063c328810b017a15848d8807f001e480c05c899d14a201c22b0c14904064a9c0078fd12406057c1a38403087a0e52174cfdd017a170c1f682e90a8a48dc099849b89361d9a05ec621017a1582203c0eb01ce31421cfc127073e100c1ca83b50c9a2df42e780cf080e4bfa31ac1670989018e4e88062889735dc65485bd1ba10ba62e1854523320fb2031d26b00c6348c68e8a130476341c68a821b1fba063c085899900eb03ac0738c4680c749ac50980631cf201d46718eff0072086442e802721ce3db43e687cf1f76411c41b80591d8a039413f920d1b3d01d677380751985018e03182e91ce63b8410d825b197a3abc01c802721ce09fc3e7920d208e15fc02c42e99ce63b841918f2c80c7181411d86470c6a195c10d806304b6063c64b844b05d2) (ReplayFast.packedGroup 6 0xade0b190c1232d02e60018cc68003505400040698802441a000c35b08ee02e41748003000201a46d58db31a8215540b181350bea068c076903b20ba4b441448d951ae62df46b24069800602e41ad80e70a460d6c00080b905d20ae42428083021601a415b92d10006121422e84ad138a280c0b182931b9d152609c81331c0109c6242845d095a2982000c35b01720ba4001848500024a9c0a3834b04ba09c43e480ed021615246b98d6505a6317a2a4c003095a0ae404182b314c229f409c87028a47121422e84ad134d00061ad80b905d2000c24292a7028e0d2c3e480ed021600046d584291b65000615c80830566000c29181390002297c1498ed28a4733b47668e950072029a256c4471e710d6e7ee847702ba02e4242835b0907137c241435b86b612140ae87c90216000c05c80ed0106123e0c2848f132d0d6e2428477017212b423b838d02ba0ba415c80830a462104463933d1fa20d6c00792948a470ba400180b908ee05743e480ed254e0e34242810b095f0ae404182b300062c4c53d83b11e9d12b61c6814b09ca0fe62b583f8891f058c0b38e06890715ac117875104e60ad223bc003017215321ebd25d26024efc291865d256d0b4e01c82d286d311dc64b40b9a82a02e2179c5af28510b561eb8432828319f420b92c2803b050404d836906b602fc00e909885a7086488e94a484a3087c0cec26705a502e605c8d8d27de02e40ce82e9090a137c15d8d6b14263154075843e833b067405c82e91b12094462a803901d649248c987cf0262411c5668d5904325292128c67d20ba0b520cec5c30173067405c80e7090a1174128810b27ce039c65f82f30abe1a0479d42f38cde0fec33e8f3484a302e4242845d01ce0ba43e4903b0cfa4174340836d04a2155422382e1142e0ec40a38dea84a33cd47868f3b07de0ec42af90b1143506760ce80b901ce0ba415c8485010611741f185550272111c1708545254e051c1ca8a6105264ef455b902d100a49020cec0b905d20674242810b01ce020c22e86f304a206143118a67088e3ccc6f081332325094607382510d163cca128c0250072039c00092490f9e411c02c834b043239d20cec0b901ce121422e819d0f9219f482e8251134e111c7868f3305e63cd2128c48501ce4f341288f330aaa0b840a38de284a3039c00084831e19067604185d907c6059c25740b9805a094433e80e714260944242810b0172067426f82bb05d210fc6e38eb50b7a325a21fc2ad02160a4c330899c84e7434c3a5822e833b0ba415c867d04e502e617480e7010602e424280830292139415d848f087e06747598c9725323aaa0cec267052611dc2568f0f16fa0672256c03902ce3ef40e4819d93a2067223bccb916fa11da247c4e50576039c2478eb3192e3ad42a483fb0cdd123e1338293089a330c79e803902ce27447de81c91cf11136133844b095a11da05cc185017109464338a1305d2094426f82bb0ac20fb41ca814923621134007815f24060d1c45a4251890a284c08580e705d20ae40418605029213948d8844d04a201fc0078ad90bb2123c33d80d3240615242cb93af06ca2922302c083083206144cb4483890a020c0b38469138e1b244d44453819e0e54069829323d9112e1338724844f099c11342e9800619c4775867105d219f41da42e9890619c433c845305d209cc2258ee685d313cc174427384e60ab2247cacd0c0909ce0a484850216137c4e886050ad6434c117924d0ea21b943898fe9091e14c4139841688a719c41da867d090619c433c89d119523b947738e6301d6009c1fd92b4887f0ffc22990f3013e10fc9da87308cf3284c2414677998e363c8cc8de88ce349ac24146699e82331c3b292b48c43000c2a6456187da170c2b0854480e311a403845a78b5e09a42d345c78dfe2a72241c4831dc62ecc241d3d1090512be24285910aaa170c22e80e7088e2a3c3648ac68907120c79b8483090a0ebc08586210cf1120e00186a908521a1479c445f855a197498043d78d02164a16acd8b1b120bcc6c0427188be171a076c48501da039c62f407187ae211c43484ae800701c40418485003619dc279848508ba19a432882710106000c159807109060a5c16a8d488007000c2fc86708cef455c338400380e2000c3348c7280db1f24018948108020124036467180e219a4366448380e209c43348e24873f4654a33903286270acc4dc4071890a020c33b831309e63f8403843138cd2000c33883130cee1b9c37780e7052e09c432880830df64174344839f09051bbe62a905d20763604146827f1ab22c846b546e78cee000c1389421195119de24280830dce13cc33b46e78dce0a5c1898671000609c4334865101061bbc07386fb20ba40ec131839f09063c343498b6d07623cea37dc0e70ca20e7c65f46f3997e000466046ef8ce22ef2373c00304e232a47748a1304e22c72189c00307da0c4c433802b0dce515c1f146e78626219c33885c301ce000c1f6855505c2172c2a2439f890a13cc223845d14060adc4d34313890a020c21483e300c610a41f1800307da27441cf4001888e04e407391a90002039c8b942b7a77a0adc1898303021919c68ab86708db3334c642825b19311b560c289c28d3b0ec4445468f8c564ada338c0030ce218d46624671a6b610a400186d5197e18d60ab87c8885f))) (q (q (ReplayFast.packedGroup 6 0x26bc1408492822f001c06f8183004a00e41628117180e30247728e371e7a039410f80590f7e1f147cc88c522d2378c0fc8f3302724e3c3408f42822f001c06f82c50306045c340824a822f001c06f81830afa062c34087390f9a1fa411f80830c1a0ba41288099022e0aec41c8131068e0c3a128c0390e721f343f4823f05d246dc71c82511c310ba66db81031bd508fe71291b71ba1062e01280550106062c25080f9273618b437c86f51772303411f8865162e51fa162c6850307009401c85d907960e9407292490c2a1f343e783e30fd2411c8db80590a8a087410f840303060ed206fc0df0cfa170a06fc0df0407000433e85be81bf080c003867d01be1aa213cc7270a89037e2ec80250072160493583b5058a151404c92a110721f3413c83470f5a0e540e3863101bd0b16a1f85b901f109e63e68fbb04ce520c0b9426fa54e0e52101c0070cfa080a125c4291dc63ccc71a81031e75080e01c85d90796492430a87cd07c61fa48db8545040617641da867b0206034a101c14921f244241ca824b080507e62be80f883af40749a1416f89be41b40a8405187fa223c02890ef0bba2ba4239857107ea019c331865d0a6e51642ab903f0d8a042426b86df09b5040e0728167249245b49c64007820633149f2810307da000465e867d0afa31540038cb903ae32a45c28b87198a03e463284c318e6054c8388acd0046320c119816e83af1a141f641bf826e08cc6db41518aea054c1d082ac820700b400381bf0206054400081d727e200040eb88992589075e62081f8820700040818a1327e1040e0a88c41144e1a0481d8263020610a49688eb0820710a47998f3b02063b8a0dfc0070d0a05460a880cf10ce00ac35483b510ce06fc5be8172837f2b4c1ca415187d6219a081c3b10bd903e6250814b074101a60b39344800f05440038049198a3154641867d00521a14089823b198632a42d7821b04d605bc13d8ad0809301a482e400782a20fb41e8800124760b142df88670b860e94201840523960f142d7802b020600a42ec8467079601241da821b05d20e5456983e31e16474c00387ff0b65012620285df151a03e40eb8048836f10641014049878a01240158021070e510a07cc4050bbe01241988fa304de03e20a8c151036e06fc0fac429198906fe0a881b713a232fa0dbc1b709e648b403481f4836f00049168f2700d203b20a8c64713a20f8a001ccbd00030004a16815100063d2c0db8151000600040a68d8f1e9606fc66380e902a62b3473e926b1dd60b4c1198eb8837f0544001800121aa06de2148f3882a3184c0a8802c82df325c661849504360ba20a8c42902a101a601587c900d206dc92e4151837e28ac0b7800102a22d3411987c9004609e433e82b9281a272c73a82e91d6109e60b7800102a21f2411982b91456053433e9095022608ec1f382791cba0bcc75a4279852609e48bb8cc30896315213cc2931cf211346ac41bf800206fc119c151148d06fe515816f00021a040a68151169a1f2403f8023050a3bb433e8ee3000242541f381bf1cb635a47538c950dfe00e40748278837f398c6548ee700720b540748d7682df00040df816f0dc608cc1d9416f87ba0d6c01c81bf00020f5c20185c3043203a4a5282d30f820e543ec863102de0ab42a2889507c50f5e0a8848507f211741f184030b860ed422382850e5a43e42a283d707290fe693586ec87bb274435443d7826e09a455741bf8d5206fc1eb835b07d619ec01c80830bb20ed42a2861d01a64a842a387cf0fa2443c823886f019e14742ed846707ba0f9ca388172837f1aa4953835b07d600e44e883b5072a100c10c81be87d749ac35443d78d5212141ad80550bca106c93589d1022608ec28a8afb07170e942d7840286b71aa41c58000861f09ec940409f84ce027a185c6b127490b562d7821d04d23e7a04fc29305a900060018001013e38f2174c26b03924f2c92591cc83fb00e410f829303fa0b0c40b881b1f32411ca3a805c813f184c04f42d58586205c40d8f99208e51d4941409f800238ec04f92c484e331fc0748d5683eb0f5c20082d48173111c6a4409f8006000471e8fdd00023524242809f03ea02e4342800100aa389426f82bb01d210fc70c41f58002284c639409f813e00041e5867d1c71027e7ee926b013e0fec00081f50106188c6a48b311c4907d61f58d491c4a3864012821f22e1027e00080b904e2027c63980b90f92056409892eb000236dc0fa827198e603b63e4815920b902e600083ca813f0fbc7174001813e455c000409f813e0ba407680b9000609c46c78003095a17cc91b8cec84e3000c6f440eda842000205cc15d05d2027c00184850f92042c05c80ed0a92363a076c2711b1d02e600182e90002027c31087c901da121408580830172123a138c0e704e102e626f868d07f1027e000915705d2000c242830b021603b404f85231b1d027e17480010c420d6c00182e906160004076809f01720c3c1f88f14861f000c0a491490cd1027e00182e906161214000810b01da18849358149229213943478abd0b060c3c1ff809f08ee3bac73e82d31d7111de04182b3000632dc6798b13095e059c4638a64861f000c663849f061e0fec7a3430f8072000c95a90cb1e0e4474769430b8b9600020c5c30f0616062c98f435b8ad62af2174c6130001) (ReplayFast.packedGroup 6 0x4a168e32837f034419a419388523df2068c3f90852034471d413b8d2209fc315864900a6519c16e40d181a2022c71240d18446383c16d83c50636001406883e7141a04ec63d40d181a20c6c16d82b904760f1414b819321ce1f347dd8837037e396470f9157254e1b746a841bf878a0c6c16d82b9047603440c990e70f9a3eec41b87d110de1f4c44e8219004e001c00286c12722098c71d81bf1c361a341898e22837f1a34288867515de38fa0c9c3c5052e0b6c18d8007000a020c63e8c7b0326455c34692a7189e31fc6db81bf05e5064e10d82b918e20acc326826515ae2b242f7864b15b5034618d80d118e504ee1f383fd147e31d2068ce37078a439c3e68fbb05b6009c0c9831b000e020c71d83e70572034409d8e2f00a6223a16dc6cd0d120012068c0d11c1d09de0e7827705b6444218dc429000a40ec44c828f1c750c4e3af86bd0a82173c413851a8613156c34e42798ab60ec459941fd9082104c2b8825d09d61864320846f0bae406c82086c283a71a3400241b78bea115a045c6910009022689490ea800b09e404483cb036e022c32b8004836f00040e985be8117170c1f686150bb102263238005006246b2002c64722ae10a41c383b5052e0004002808907f2152c2ae8db70116521c3034089800a10a41da808910ce4a9ca198387036e1f3487383b6836f3eec1ca844d070d0226a008e3a800b10a4002940110cd001621483090116063c1c383b5052e001c04181fd036e06148e887cd0fd20c4c6c684d30b322dac00289c301120aca189c4290116063c0db82350a890c261c383b5052e001c00080830aa204e40ea86170132058c9dc8f9323a10b6e1b086b483ab4a9c0a3831283a710a4045412d81ca463c057408b90ce04b41c38fe101160e5208cc0550b860ed407282c48117455c2e1827f0c56455c953811905b6001c2888309006e010418d8163046a1fb43e8808b23a20a4432481d503a6470476e926f08e10c6e1d0849686134a9c20c42db87f2109c1fb855d1b6e472c01482db063504661fc83cb00720226953862b04fe3ea4324825f05220d1c04487cd0fd204642a2412d87f204b421f91cb06120f2c020802b010a455c2a294110b85113641b8402887f0fb41c38299007202247f087cd1f76100c41b83b4825b001c2a6926f07da455c1fc83cb0b860a6401c80890f9a3eec21f84eb010a0d2c0a3800f080604b40e49354887f00e420cd4110a8910166f48de51ba2376c7e28f8d1b790fe6a1694b687eb0ff487743eb9c720ec47a4430f800e0c3a1eecdd11aee051477143d7a10e064a16ed03305b90f460038cc68223153c08843c5800e38f2034c06922da4592090c293010604843448ed887673df47698fed1d310ea670586891c110e8625b91cb09890e1e003854c870b001c79c435ba78e30da19ac0011e590cc60038eea861f000479742f38a821c62174d21d0f510b460038cf685030f9c96a40bd817a0f8a004c0090f8109362e88b0a817b16fc14080bc83fb04e40fe40bd8c8e0f2c8ab942105a211742aa810b017a2a3c12685e508362a12162c3ed057f100c0678219007e5292140c3e304f350b432342518806092e0fb839480131f647dd8008847f156c1d881630fce4412101c1470f9107f609a84d2833b51f4671821b1911062e0008dde8307184c016416f8146219a0a8c8990e2104ee63983f31c71045e10c82be800f505400340df90ce0f2c2ec8167076a1aa40188ad30d660e5444d80d2813f15c496340518a9e0ec456240078c2600b4003805101be170c3428d770cfa362c10f8039033a35ac31882ad27dd0146003800100a216fc33e818280a3014400380df022e1a1433e8067027610a41d683e71e6a3b8c10f809f04663ac209dc57502dd045e06f943f0b7205443544051800e009406f8039000204ec02885bf1c663b842bf81171e4e04e41018f2b043e01643e288c5271e1a047984117800e15fc00084df05763abc16989d11ce5014609d800701be015404181170ae219f4028818b258a009401c80e503fa08fc1258edd1bb63c3410f8163220a3e5c02c424b81ca0fcc9e191990d021f146e88de11bd6231409c938e847f3cd419a8f1083fb2c0427581d707e64f6a0ebd1f12785062e08b867d0ae2137c83682bb0752075c0c58e391c4a38bc70c83f303f9075e6f28dd11b8e376c10f83f3013d062e91b8445268504ee000813b0d0a037c08bc6a9287e16e415683f50c5a075a06fc1170b86037c6c58007007201543428d77043e06746b590851ab208ec0c3c11312ad045e06f8007022e060e0008f2b0072015409d8ee1043e067475790850476044c83489de82771a142df4117822e001c06f813b1e7a176401c86851dca087c0ce82331d6504ee08b81830b16001c01280df031608fc21983e704664f6c01c818702762c7410f819d220205a46e3418780aa2b3403f823b0226098c0c3423f8316045c0c1858b000e037c119929d04c642541f3811b0226015411d8153004a08fc0c3d0dd1002061c74f8e5d043e255a0c3c1871cc616bc9d8423f9dce39e48bb8eb483171a140c1c0df074a045c003803907d60ed410f819d072a060c1f192a704f1060e1c286a0822f001c01280df007201540008183022e38cc794810b1e5615fc924947f0f9e411c3408059043a087c2ff8e731dc2)) (q (ReplayFast.packedGroup 6 0x2e2c5c4855b0762222c633814306961b620c5c0050116289c2b894b7018a007414b80d1000e020c1fe847307ea195444781b70b9e04ec01b8fb50fa6227499c8ca7061231820b1c0bf000a022c2b880c5003a52dc14b80d1000e00e4873821f0fa6207c16383b122ae3c5c23981b71b2250446f540bf800a1a34a5b409b856627fa043c34b1cf101e696a84090d35007600e81bf000a022c0c58a2701a20664776855b00f204d40b184290bea32d45348d7e80f306fc03c92a70d9d01e60df86cf003a03440c784f303320014045818b0ae206fc5138eed0ab60314003808304ba13ac0db814708e632ac04d853502be021c3e888c5017e01e41d5901b034a0c1419f81390e3a0e0a05fc45b055e4f1203cc08b000e06640c580050ae206dc068814701363bb42ad80790665026e297872f248101e6002808b0316001c0cc857101a206fc0a3801d1dda156c0f5837f0e5e2aec09c84291afd00760688199000a022c0c58571037e289c776855b018a001c041803102ae4dac9ad807903a607540db920b01362c3c00e852f06ca0d7c19984c1017d07566318dd91b760b6c6e241d38106022c00380d1033200140c58571037e4dac15981571dda156c062813508520c4455c41bfa2ae4b5c0a38d77000a022c0c58a2701a23744a0880391951066621481d31dd1062e772811781a2059c2a18511018a022c003818f000a020c08b829723a21f44462818b0332162450289c905664a9c0c24199831e5054515819905661c1413d92a700fe061409889c1137e0af40d24199831e270c0c28ad9203607549d6819913fd062e0688117018a059c14b8511000e063c04187c925a20acc0a386d4822f062c74f8005022e40ec13180830116001c0c582b301a2059c2a180c5053228142c48eed25f221b443a8fbb0faa22820c5d2d1022f50540688ca90c2a35da062c0c5000e045c663926f27c1045e0c580a5000a022c08b857101a2015400392d5258e0f9c33b81bf1e29062e00380c5075e363a08bc0c5075e07f2062c331018a001c8ab93e0818b045c0628007000a3d3c3498f46818b03440c58121007250440038de9018a062c1f9812103fa06fe04580d1000a15c427581d68243001c6c74117831600e406880070762048430a924900d21f4c0988135103e35049538acd1ae635941498265022d04860038d8f01a203140c58039027203940129411271e1fd43fc8f99208e445c7cd90b900b208642148291000e001409083a907660974315802c818b062c01c80d1000e03140df8235047e156c1688db102720394012938f05c21fe4703904700b208641a58e9885a3062c06281bf046a08fc214803901a2022c00380050c2a52c40348db31b2a119c09883fd07be0034a09423f800e03447bf86151b6908d606280071e8200c421481bf031600e40688007046a0ec4034813100f2098c0c58039000e455c9b5935b1db21a9c74d4235a2ae3e020dfc429037d07f600380d11b1e18547a041bf800a001c0df40c5800e001421480c5037f1a347a540c58852001404585710316034415c8007031e020c062825d036e11cc7b08f5f22ae18ac6ca82b31d7e1c1c07282d304f207f474140c5800e37a406880c5000e3d3a0dbc25d09d6064e30c828d0a61062e0038cc7000a022c0db85890106001c15c818b05660344513868d037e0a4c5028543032506fe00281b70d1a062c00384291db106de041808b000e0ae40c582b301a200140df922d144e1f240988235036e3afa11ac7c901a240ec1b68007052627fc1d8942108523e020dfc083000e0ae40c582b301a233e4652855b076210a414982d111160a3c8ab8c6f079a317c0a38c910272099455541b780823b6c0348ed28317062c21480d1000e4b441688cf922ae4a9c62f8c6f027208fa0c5c429000a4b4434682d0818b04d40b181b681170c3c06293d10852022c0c580d1018a0ebc0008da1288a48dc672408b81160316068818b000210a40df80c51e0232bc01c941122ae35ea062c18b01a2058c09a85f5000a00048e884570f9a1fa411a80c522ae1a346d240c5831603440b191d10f9a1fa411a8fbb085203140008e8d1b4220dc9b58ec6837f062c0688163085200040df91d10f9a1fa411a9421282a36820dfd03b04c603440c5842902c603140008e691e0221242fc8ea283170b748ab818b037e03440c7800105e632bc37582e285e706fc00080c5031639a416e8005207617e402482631d46468c77842e381a200040df818b1af6375416e8651031e020c02a861502163bf427581e905663a8c14c899c83171d8c0c542dd88520cd216dc0390e6506fe00082dd037e10a46fd41bf85ba0b6c95381be85bb0b6c00082dd05e63abc15c865101060b8c18a42f398d617e46e442dd85b60b7406882b90ca2000424d80e505e6455c69f42f38002020c8ab83151ad90b7606280d10002370472f82e30c5617e46af825d1912185474542db818a000416d90e70f9a3eec41b8e7285b7000416d8b15018a001400087c9282a051c0248dc106ee37ba16dc001284232f2055c6bb09d20a340558530851b13a4395824484471afc31b8556818b10a40198fc501a2063c0008083000e0c3c7708f2d052e0a348a49157018a40ec6c282b3021632f4072899c837f00042148ec681a310a406881be80db01b402440d181a2) (ReplayFast.packedGroup 6 0x3ce41f48cc6809320a400ec0d9024200741c6804900d21f22024c0d90242012400e8041000e026c046929d023651e4349826318ca1014003947d085a37a2046c09b1b6e045c6328121011a00e4012924901ca1f3c8238059043227446de41178136050c6e8409b8286026c654808d01b2048400e80490136049c0b38297022e31ca0b3c09b07a1049e0a9810281370234012809902d2036409080490286007407d88310f9e04c40999047013604c42c18693159a0f5c5da81038b06496c5ae84c90865026e00383c502361a4c7758039000e03c4845925a80930364090801d061e1a4c04d401d803a040c0938121009227440adce7f1c1e11f4731401d8206049c09080d9000e3f1400e857d1cfe383c0ad8e7c8207050c09081671426040a0b3c1d9024e010431c80690f92059c42e841f08fa33220b3c121024e02347768e250222059c6e8843d254e3a7a034c15d0241012609380d9000e020c08187c9009204c471e8eeb053a01a47a74103824e02340038e3d1dd6331c0818f4e824f048406c80070002049c79781910082001c31c926b0d35049e02081270242046c0cc885d04f906660a1818f01b2020c002801b28f2049c0908eed1dba167c0c88ee6828749ac090412782424354093926b1951049e06c812121aa049c0c781431986064620490948287001c00280010106006c67341278572010400386390285048602080070c7206440938121028717ac34d4121832202fc0908007000a3ce40938041000a217434a875f14563a5a090c0d90242050c0d288990b1600145a58cea824f064409080d9024e06a451581988353001c00286931ee906660a1800503321a4c02080051e06217473c4199833222643498cea83331a4c72a4127832204840a180d9011a00145158199024e06a471a8005113232fa0d4c1430082001442e8f8d1c5251e477941a5800a048471a41998286001c0028e6b1d2a384c44c947919163a041f981a883230484002818b872638d20a1c007000a0004041801b1ed5048609080d90d3203640908fc5011a00140a18039004a039492487cf208e01645038c0f0d2e153c74b821d1eed050e0908143000e00149e88cec82874f44090808d000a33bc088876318d9048605f812701b20234020800508fa46ac14b87cf022e411c0908039004a039442e8059043e050c3498e79069637fa0a1ce0306963a5a093c00507090486090808d0082001465891ab052e1f3408b8fbb18da0d2c9538c8b2016327a090c0d9011a0104002903b00924b44101828902421f343f48fbb236e370c8058dca8243059c00291ab1de62d1c75240d9800a0f8c00085bf024e0484046838707960ed414b847d022e034c2a284e501b1049e0a1812707d9050e0468039024201041e592490f9a1fa41c391b70a8a052488484030e6609ba090c12102770eec0624121818a0e1c1db81bd0081045e04c86e0811b048408b81211aee170c09d808d1ab104860a1813b02422744020885d1ab1058e4e881908287131c09d408d8002361402080071b1e1a5c9648d8b1b0202347c68d6b25ba315209dc0051b0d045e7e28d7681a30a5c50f4041872e010400284a88083001c02040bf800a3b8a020c13b022e00b40688041000a050c10c82970936439c07287d3103e1a3416383b1017d050e01680d1000a1e7209dc0051e71045e002802d285a38d2068c8670602031600283e2808328ac02040bfa2ae36b204dc0050106021e031801a8083010420180871cf5022e26f8571075a054ca34822f0966132435182b4810f021c00280011d120c7c00e4087800a39d42b883888083100c9ec8e7b000a39d40038e7d000e00740208087011638347368c8128f21a247328e790d1a167c776408b8082021c003801d1fba4b243448e7919061d949c88e6e810f43547074041a84239dc0d78007003a15f47318c832356040c3e68e7f0fd21d348db939b1b790076002800101063a240c88e8e800b52dc0028691296e001434494b7000a1a34020801d018a03440438fb70fa2231414b811701163dec2ad83b111162db470282630c1640ec6d78cf1027214fa045c01d018a0ca40434041803a031406880871f6e1f3c42287d3113a010414b808b000e063c00280830ae2289c05f809b21d617441ed865b08ce1d740db8537045240fc80d82791991026e05f801d0136031414b80d1031e3d241f58de50ab6222a04dc09b017e0014a5b808b0ae2007406280d1010e3edc3e888c500820a5c27591570f1e1d747a48d8b0a6a156c39a409b800a022c5138cc2810f52dc002868d000a022c0a18a270136021c0c58cd2810f026c062801d052e034487387d3103e227409d8f5d0ab60ec444582c71be20864043413b800a022c0a18571013652dc062801d052e0344003808307fa11cc1fa8655036e173c09d93391dae0c246e64143813652dc062801d052e034408b808b000e00140418f59245a0ff43468cf10caa3dec873813b0ab60ec43e68ed111163eec41b80871c09026ea5b80050d1a050c062801d052e034408b809b21ce087c3e9881f058e0ec47a1409b828652dc062801d052e034408b808b000e0014041809b245a0ff432a813b1942096c7f08c8c813733447ad903b0f9217e41d8836d0135050e062801d296e0a5c068808b000e00142798083144e02fc0b1818b19aa)))) (q (q (q (ReplayFast.packedGroup 6 0x349a068c001189103160008d22817f284c38440b58166284c1f140b38146191a053cfe109a9029606e870b218d028650b8a210916286204dc09b147212644d3409b891a122c4d7408da4ee46da045c16507de4e5c886832f10d9022600085d481070414040c3c1038501a61f685d90b8642fc2a2405f80023402024c0011a41011e0008d1c8083000468c403980023492017c003005e00d60008d14805f310483c909d258610cc0af82910b063bb4017932517de2fd45f9852105d621c2017c0670056140a001c0031dc64f4465f402182ee194c2bc83ad26263e1ca3282b1073212fc1a1401d809e512443e92310c5609fc0f48fa9054a097c03f8123065a11ec88c932d0b1d00662188b5e800f427483c80430f9240ec0159253029a06ac0b8806b0b6e093c1298562800732fc003800307c600140218019005e18e415c8651213a512400e85b726c60ac40358319060a0a9c01080b300f500860219449213a0c6418282a70b6e01bc205806b021a494c02386bb0d7e11041b5401da10a006600082b90ca24b4400c805f1a1634441598b3920761f2414a825b1a060db469a89ff0d260ec469b4019a5a2006479a801d08f2096c1a8401d80323cd402192d10c720ae4328909d28920ac4109930102260bc42e889cb149d00669688651003210342db909a80334b4405e847906a2103c14a934d101a205c16182172135001e65f8003000e3cdc1f185f9000a010c15c8651213a16dca2493630562084c9808019003a27dc79a85d105e1007632586510572427402194490562084c98083050b6e1a3479a82f10ba2278452785fb0bfa294c516840b2029006684e8213041a0c3418c8043289200bc38f842300420a2c017830d063207c40e686410dd202d412293170a79001e21a83e2800b000468f400387aa32fa000c083000a010400380030002007415c8035007201240348409010233a45c98571075a1a4c0448c9f04c2022c131826b19162b349ad82770066073c30c8633046211d4237810908c60062045c01d0102001401c8035009200040348409000633a41d68c790d2633bc1d88571000e33b414b945f01a22db440b815f199e20b44654089803a02040028039006a012400080690812000c67483ad18f21a4c67783b10082001c676826723d2205ca2f4081806a00140038f39003a00d4020800510ba39d400e8001009201a420480350006001479983ad0d2638d479d83b1159a0d2c9ad81311bc2361c07282b680d300e401a8005197e00d400380051e7201a400280351e6901a600e919d0b9e0a5c02480350002000c00280891e660fd47864049806a031201cc005006a0f8c00e800102a200d40018007000a289c916903b1ee2394c7ab8263052e0ca45b68f6f07621a4c7b94035803a000402080070c7200d40248069144e022c2158035000215a403484df0082012400e80810d2a1d74298846f10ba00e40ae89d128822f2473f80ef0762089c72e4081800200d42b484df00d241b402080070116289c00e8083170a057457580a121460da2034c049006a137c000801d008205744e89441080609ac42e83ed076e00ac8e583cb15a6114a024c03509be00042b490bb003a000c003838706b6289c6c78c17198e05744e88aeb007239f485180a71d7100d601a800302ba1f2466040358006001c7a089d1003a000c020885d1ced0076034801d00063b9200ec01d24d60074000856909be04ec003808b144e012485d8d771c4a32a40eb83e7006901260248069a4d60072028c1930489012602086ed17d6000400e80070106022c0508edc806b4b0c00ec007000a3ce400e800503163b8a00ec005003a00ac9e78ee2803b001400e80350ec632c201ac01d0072051c9538041000a1d8c5668e6b0e663a9200ec001000601040038005003a37f425c8dd718da15c434b92c7080900760028cbf00a2000400180051b0e0f8c79982812331000600280011e4e020c0028163061d000e003800100923cbc0018083009200140b140038092007400180350082001c00280011ed621749ad8e888093001c00280491e7200d4001804110ba012400e800526b639d2024c01d009205340018035057202942888041000e0014000808302b2483422a81450afa101c1318739030a143c3e68737112201a414b885d233a1b0431f859d01020acc56184490dae501c42d4081803a01240a68003006a051439c87cd112211540ac857d0a1e1cdc020920d04c601a431f85ab233a173c42e803103120ae4040915902b62f2c1154069803a01240a68003006a051439c87cd1f7648341318031000e274473e948315a63ae2024c01d1fba031201ac035000600740528007000a01240a683af00d2101c07d87d110de38941ee8eeb0ba61acc7764069803a01461d780be809300141f180410dda1db400e403580020e6c00e4003800600741d7803502b21f246544035803a0ebc05f8003803a18d4001801d000a00d421782b9003a1444020863902a2037a01ac035003a05340248567010614440c2806902b248342be84550f92143c349836f18e601446644069803a01a414b814d0092159c0028cbf207603fc131821723dd00d600e814d0092159c0028069006a3cd465f922d06523c3201ac01d00d20a5c020863902b248343e48263198647bc1918217006a320a034c007000a) (ReplayFast.packedGroup 6 0x44c11d8aa714e204cc085818d01f21512030c5c301ca0ed40b7808900c21f043e287d91f7623148b391cf0a8a0a448c4812b012a176433d815f271a034a030c5c301ca022408c80cb00c1025e04b80af817e0fb204bc24b0a9902167ee915709a901d604280750a8902169e883ed004e003c22283cb075e170c07291670fae3e549358129291e0f8a03ac075075e170a03ac3cb27a20fb409680850bb1003e1e580bf07da025c2e1800f0bb201d41da8085a4d60f8c09c8089077a0e54142809d0a8a051c88492d7136e100c134886680eb0f2c05f83ed012e170c072800f0bb2022415c8075010a15140a392a7072a02bc1f181390182034c0618591016e297425d84cf15624ac455680cf02860f4c33d8ab50a9a0a54555936304260bf408440c38796025c2e180af07c604e400785d90a8602142a28147137903061e580970b8602bc1f18139001e17642a180850a8a051c05f80750eee165455980b7851e191a057c3cb001e176404b85c3010a151495380bf00ea0fb415c808926064bb490989d110ce1cdc3a885970806094406982190a9a0ec4164933f10360e2c82391bd0231021605f83ed01ca46dc0b2813304da02747ca83b107c61fd4069815d0ea249d40d1407587da176403a840304ca09ac1ca8867254e151404e830107c501d601989d107c602742a292a7010a01d41ca409d8a8646dc0b286f6812f027435483cb001e025c04e8157076a02fc1f6803101122b4c90689d1072a098c2018251043207242a680af05920ec4069867b0d660e942f2841b0182478c9588208815f02fc1f684030432009c04488191036200482381e503c603241c582e507ce030c97180e3058902768ab8866812f00c48d686c6801f003c04b83af0769025e05b800f826a0ed404b80af013a057400780bc815f02240be84eb28b901d61338866801f04d41da80af0796025c2e1809d00ea031c43380bf07da039420983b5017e0fb42dc943f1fc24b9c201800f00220864132904513320e5411d81e90c56097c8128367262904d62e183cb017e0fb40728089077a0a7c09681290a8a057c0998135132a05741f18659220a16fc7ca87f50346129c06986830a9a110c04480cf009e269c0c08511017e1784301943f090a46e42398a8b2382183c22c89a90772166c35c876f086e11ac4d683591366218436b89a10e46224a09ac097017e02240858135040e1532057c5c302b602bc0a2854c815f0f2c05f83ed01ca025c0b780c7076a19fc057899a82b7514c04441458b860f2c05f83ed01ca025c2a28133028a02f44cd8135812e0224057807523fe04d41da4145a68605747904129811222ec43e8128826b110c067412d811205f41e788bb0253033c221854c812f04b404b8075025104b605b83b5050e1b1a04bc09702530a141da4097879602fc1f685c301ca025c04e815d06f204d44d889a70cb20f8c1d884f50b7e034c2b989aa812f02fc1f680e5004a098c044817d09d6051c9208129068e005404b824527fe09541488365072a0924976880f06960f8c82387db057e0ce41a785be80eb02dc04482b9079602fc1f6810b00ea098c096817d09d6051c9208129068e005412293ff069e095414883950492203c1a59047023104b605b8075017e042c1e583ed011202741b6815d051e0a241bc83e310ce100c09d90d90432034c4ec89e50ae613d44ee40b7825a022203ac089016e05f4275945b016e02bc03a81490d5102de057809d018e01d2057c0af011202dc1da812da0ea055c04e40b7817e02242dc943f053e02dc06784430a9a0a8c049918b06820cf416b40b781120a7c2dc943f009e183c88a888d079e4784a2485e30b9a0cdc19e86b9016e0d641bd40af874a02fc1f680890796170c085812d076a0ef41ca817f053e042419b8341067a0b5c14882a30a9a110c0678a8b0c1e21f41e783e70b9e0ee4a04815f0a8a07cc15681330132100c1f1821d25a61fbc3f588130f6e1f6c87a860103c202ba096c0bf0216170c1d283ed01c602241e5821f025a11cc545860f07ce4aac03093fd0f821f143f488c5013a11cc04493fd0a8a026415c813102ba0f8c969938f1faa057c0698347116e14dc8fa83a70426173412c82b0825b0e941f682b90b86009404480cf154a10549c8854d02de08041ca826713dd01d64338131079602fc071808922ae051c0ae85c3021615141f1809923fe04b49c78074825b02fc1f680cf007e00943fb87f90fb21eb482381c7057e00cc096413b868205fc084413587960fb40ab85c301ca0224144836d080605fc4d1821902120d044ea40c7813a0574354409d8796151404e80c7026a04ea0a1caa505fd04ee1f180d30c8e0f8c15c80bf07da45243a780bd080615cc10c8687047613da09ac09d018e0f8c05f83ed076204d40b788670a9a4524a09828f22ae094420180110b8608648ca80e505224e3c9b982c6826b027435480c7817e0fb426f942513a24d0c2848867080616fc2b6821904d603ac06983b125824dcc164409d817e0fb42dc943f026204cc09a85c307c600c490684df055a2744569850d0eae0dd4063809d04a2425c2a640758d0e034a000c00100e9049e0009296824700045d24121800205aa08bc001174504160008cfe81ff000468640fb8002341a077c0011a69037e0008cfa81bb000469440d98002)) (q (ReplayFast.packedGroup 6 0xfb42be9121197901860308cc5170a2e1c06883ed00a2331c9f2817f055a15ac26f92c30c5a197c2988661246202440a0847f002a4fea030c0510c26331a028c01d0192014432883ed01a20184660856b09be05fc961801d02ba434c117875115c60ad403c83ff26e901862888095022a0fb406880511952194400e8a5102ba28ac64b807b190600341c8808700c2332204ac3ed01a201446548c6528a646c46608033071a320c1a683911991018634980b480a30fb434c83ed01a202fc0308691198a030c3288cc9018e31cc02894772462445434b8cbd1986157c37f82cd059e10a400182ad09be0254277801306662c345ba82af0be218dc2d08b72818f03441f680bf170a0a84329405181a219441f680bf00c233243488cc5018605fc214800309be4b0c0288697002611fc20b91850a1212f41b885c480c303441f680bf02fe19442bc856b0aee15c46398061000632f486783cf09d605f4397853926ea41d462a810b0cd502fe1f68699198233243af80bf0a76034406590e5198102fe1f680c718e63304328869908661ab466483e70ebe153c05f40cb801a49ac8d680c983ea000a063c3ed0ce60344214800310c641c2061c181264d01866328c7300c2000c060c429003a3312030c0610ad6160c7ee8cc11992044462a406d8ede060403640bf949a10c451840bb959a3f8c62840b787fa50e204bc429007101a603480388023090c09f8067016a0aac0ba929d20e2046c83f800d002207bc0b880910cca19842d4824509c22fb40aa8585063a16ec04b81c4816b05542c2869b15c6161c08191eb0786138c21980a305d20702059ceeb1dc232a41168edc8147055438d81c51fa6132c5ae409782aa16149d180bb16b501761d3813c803b0074314828f0e8e193c02e8fe10d124a4200ec3010039021e0ed809080db0e9c049401d8002017400e86250c5650b496b92e7028e0034048806d0c121a449b1406d803a000402e92e7001a023c31592d7028e024445194492842455ca16828f1fc2189c312851100da1a24a3b924308ba042c1f285290a5e1a4493d914f0c821a3432183052036405404385c51dd9021e04380970bd238fa04bc19d281a51f42288c7e810f021c0ce940d0c761554236408793a6279c35b89d913c64fdc4ee406d803a000402e92e7001a023c31592d7028e024445194492842455ca16828f1fc2189c31284211f16021c34884a5229e190418293ad0d1a1a243218013071e0df417a8097014601b407880b3076202d42f440b39b6a2e8467c40a39e0a028c716408780ba0004973800d0122007431592d7028e228c348800125ce003404886270c4a3e2c04794492842455ca16828f1fc218ac21084a5229e0c149d686410d1a1a243218013071e0df417a808700da028c0ca80b2816b10c457640b39e9202cca3e86b681673354649863d194d028e7768ee70ab62bf42188332812f0f9c58b92d521c1021e001940d1c6a2e842ac8dac803b007402ed42d001d0076122801d0d621afc2ab84ed00023f84147942d25ae4b9c00680110c120c5c34894490c261a2425285c908f6097a00ec2450c2600047f0942d22ae508496b92e70262051c006802309e2024404782910a4a14ac3488689003a3fdc02e8ee71dba38947758ca91aee039494f8e6280bb3f84348843325461a2434683e702be01b4043940d1e1a01740018cec80bb00fc4ee805d0f8e207c16383b1033e3de474b929f1eed021e34484331fc21a44951868d07ce021c6c08e6f19723c5c07282190ab60d5a043c087198e33246618c830ab6086c1264087a8fa00fc4ee805d0ab61f046c894731bd501b60008e351a9238e47178e3d18e606c48c890ea803b00047f0801d20d60f92000c61301b20224348800080a71a24a3e4001851e40ec0689157006a0a3c81d80890ca23f8404b85eb043e021ca16876500be3f1c020805301460f9c1fe806d008e042c0008004814718ac32a839f07c1021e147903b1fc2025c2f5823b006a087c32882b3165203fc04380fa812f022434480c4810f0994564406d89e6021a034c08900c710a400d405980c6011a00dc00513a203ec00d806d00b1018e020947900bd016603180d10bd60764031823b043a17ac0ec8639030d006e00d80050afa2d2c062401b80da018c00d8097000a034401a804703ee0864135802700c61a4c075818f022e03fc06e855f07620b2440d881d208e2314856805902ba069c1f38069006e0f7c051842504e5028e0af93f50c4501b6935800480d301a406840638112018c205805508524bbc001406380aa028c04487c90ca201b427981590292006c031840d2586011c020804901be448c08240a38852000a04bc08701dd00062aa80010cdd025651b91a1230901d628483710a0d01a61f8804080c3063c007c00f0806029c0078172805302cc1f1400f811200a41de802903b2003c22283cb01120ed413d92a70a8a01841f68027043201d443391570c56170c034813301ca0264156916703a202f43ee83e70f8a2a2c08c4075876a00a413d806107da08649538545001e11141e5808904d61aa40ae920d0b8601a409980e5153e04ec52e4061a84252ec26a402980ea0ed404b816f0d520f2c04285c3072a01d41da8029012e02d41f680e5043205bc05182650392076400784450b7250fc0ae80610716) (ReplayFast.packedGroup 6 0x10601280411c36387470b83f1112a08648534041813200940e483492699009e6a58d471a8a354c6a183f10432009c405934c80730a3c24280eb01d202a42148d4e806b00d400b805101d607fa01ac035090a117400b810b00b100d6000848500822b34219804900fe01ec00680910596023422e8017021605fc96b827b00722a3c5368a9100be0ffc33e861b006a431c3784041802e1214085845d008201664d38017090a14a40858431134a12244d440418002121422e8017003a28ac0c0810b0a2210cc5378039151e2a440248a6d00b2017c1ff867d0d26186c0558a930ede2a5c3bf804080bf52642aa940c80b3007451580170d320a1434b8a75293207742aa855f1d2d0126000861f25464cc499040418bf61b2c453903d07b22a041b3835d152a02b45414039800212140c08017021600e44d5849d135d00e600084331456005424280170c361c6c07e80390d320ef41428a37009a0df201cc10b00a2065c951947d13310056242801500720102023ce35017238ca020c001219e0d4c9a44039807213ac3308244807300040be8092802b010405e8001007205f404982a30d220a6c000817d09d60054097804b009e091420e8035218e19b2020c001219e4344092800102963e0a01cd319000100d635d82228053000422f85a4803700041428206800b10040284001808210a40028fdd0002006c00240018002025a011c099004a00fc3d590da8037006c011803901121a14040402381121a4400dc0df003600a4024808900be161401a8123022e000494e907121aa046c01c82630046014407d80630432036433e8681024e044c11d80dd1612151c023805903f200fc08280990f6a08cc07f401b80360106000803880370104062808909e619f400d80d88083022403180d9008201a4620805080d300a402480df022e02242be812301f204148db8f950fea04cc0c7862300d2153c34080dc80d33e7406f40418bd618e406f80290092063c02380e700820144085926b13a200d40938113047651f45384041831e022497587c901da04140989181008100a6034800109be022412280830ad61a1415d8a130c5a014408b8039006a037c07f826701ca1a0433e865f01ba03140d685310762087c0af8029059204c40d040838a22020a060c1130c82163c12240a78d7e1abc230408380be005c024408180c60362034c0d9000201a2032c3ff24a9013620e835880430aa49a9863104f6477a00fc4012185005e00b8001002e00e4214801f0a4e008200fc017000a137c2b7923902a6142c372929d003e0eb40a6836f038207140bc84c900263fa4298402989be41b48698439237d008600b8004803f022400bc17700ce007c2bc817f26264e0c02680170106433200bc04d0182007c00b80290041013600f80170ca5007e00b8029003e0a34036401f802e00a40d980bd0182007434f401780ce05dc00f801720fe02f200bc06502ee15ec9c18473002e12d41df4017818201942398485003e005c2bd8777227a05dc0c785110102013428a823b082a2a9457f8ac115f22bdc2b2887910ee22ac3f98b6505ee0be4090404d82ee15ec9c18065009a12fc1df404d803e013426f868709a90136040857b09ba05dc9c1850100990206060806508e6121400f801702ee15ec3bb913d031e144425e870f0982145411d8aa5158229ac57c8af7019a159443c88770fc21fcc192812115ca0bdc7ff82f480cb05dc2bd9383077e007c0bb857b242a02f429b87692706013607b804d2401007e0bb857b27061a940bf9313077e007ca5483a700ca14da00fc57b02ee4e0c7c383bf01ee15ec352913d003d005e0bb857b2706020405386a502fe019c1df80650a021a6400b406589ce10cc25f90c6802f480400b800d002a4c4c0bf81771f0e00a407b82b1042203cc03283372101029e98480a68183019c150408182ee15ec9c1913d242a14dc3b4808100ce480400a800d009e013402584f90182007c05e40c181ee418a040c0c101024802060c57b02ee485434c8067054202f2040c57b02ee14cc29b876909ce13a482c9215270600a4989804b009a005c00682b104ea097c16f831d22260bbc0a782310b824722014c2ed005205dc34085790ca610cc989938300ce519425f808128f502fe36d875a817713f487686d0814716bc7a6409580aa025407280eb1b4902561388e50811b192c537408ba10a00cc7e2811f0da501d6027887d25625124070822080c3059404640518116014466380d107da01d415584310cfa1a046648061170e2e1404a8c7302ea51ec09e844f0782028c2e2409580a2331c1f6868119920184660854f14560fb403a843100a2331c3428ca90cfa330c3098c83254629bc107408b818232fa03ac051198e060c03a93e4810f10a40c1407580a2331c1f686851952060c84a8c7300ea099c5288c9680eb0fb403a843309ca31941f68051198e1a0466480611982153c3428ca90cfa330c0c180d10afa13fc65e8b9f197211a40459341017501d61f68051198e1a04664868519520ec40308cc10a9e19f40688b87170a0914317862d0cba50e465c8075197a225c04340758afa4074575850700ea0de4591408781a2014466383ed048a1974a1c8cb90d0233243428ca907620184660854f012a15f4043949d090102565928b5306de144a043c0611982))) (q (q (ReplayFast.packedGroup 6 0x39c00a80510052011401592eb0229005600380c5019201d405e800b0d0203d4063855f0002026c02a801f02820302005c01d0196000404d80ad0016014400a80a31f1a28ac048401580ea02f40648fdd015a51ac00a815d090500560648075017a1a4c07a946b018e002c028800101360304083801180b60062005c001013601d405e80c900aa0384620802f081a0a4406380a30bce005406040078192002c3408693015a028c008800700a1004603a80bd003a032c000809b1f1a046c048400b80ea02f4061816d0016036406e811f019201d405e800b0cfa425400090d5082d002e07a80170182032403a80bd212a007400080cd081a51ac0594001800201d47ee80bc8003002c060804f019201d405e80010ea21d6407a80812592031c01c80ad0232082c050801100c1020600580c100ea02f4000875101ea032407180c50a9e02e496480c701ce027c20083ff0102042c0518a370b8d027e96480f901e203b482a878c810310c406440018016013c0648075017a00d400092ed2736020425880f107fe02ec06f4001819201d405e809f0b0a10c4000409f806a037c03a80bd01924b24005804f08660ffc0308b5b014e04042fb4061819201d405e92c9018e02a405c800b0182031408280608017032403a80bd013e0ab40278fdd0016037c27783e502ba09ca090cfdd017101d6214801d019501b612283270c560482000c075000101960368000804f009c03280008243009c2528000816f02dc00040b5804e02d2008c001004e0042045c08b000102ce01380b280f3009c03c402f804e00ba003c0070001041e0838000823f113c0004119a696000208bc027040901160228000822b08e4000410d8c120002010c021000104160138bb48207009c8a740ff804e210207ec785000103ee282800081f32e7c00040f78902000207ac0271dd9035e06b800081e7512400040f1a5620002077cc1f000103b60139255000103ae8de800081d3444c00040e3827e0002070d09d0001037e918800081bb05d400040d985560002068d07f00010336013869a8197009c77440c9804e0ed2063c0271dc103160138e248187009c5f640c1804e3b9205ec0271dc502e60138d76815b009c77540ab804e0ac2054c0271ba1029601383c88147009c77340a1804e3a7a04dc0271db9025e01382368087010c0004093804e08ea048c0271cc5023e0498000811b023c000408981220002041c171000102060bd8000809f013c0004071804e3bb46ba8db503ee359a034c9a3142a015c4ea4063843e4884875405d8b5e09ac568404b8002009c18b804b0949016e000838100ba024a02cc001256250e4918887d01620902013c01d005a0e4c000863900b20a7c3b193d1075e3f141de805b0d321a5c3429269004e39e4031843300ea08540348003279e0304020800d00ee08f4048944915fa0b3c026807080d3000434b86850ec610cc03a8215004e3f1414f93d10afa15ac0208113047a525457e40638c720a140008431004e1a1434b869900ce01f40068091059e00043b183bd00fa0034a24804d01223f141d7829f27a249ac001806300824eb40dd83e5082e01a426c807185ea3fd41be40698b6a4afc21d836a80c74cac2d1949b0489017e0748e3280b700041de80591f8a0ebc14f876327a2014434b802700b649ac0018041018208f43228eb480b749ac0008697075e1d8c9e8805100060a1403e800d01220a449a6880f1022200c3f685a71bca10a46d38e55236e3dba02cc393001d01269a6881107c650742e14041860e460a01cc001009e1d7c98d40379ae2000201ac87d0001009e000808f01260034165807c804726ec07a89b480331d7c1f8846900322dc200fc03f00e1006e072929e802b000400b93d100520892004cf490012028c74e40098b5e39fa001c01d296e000c004801525aa3c9a00ac4091e4d002e00083ff2185000e0008a2b0012005c001801f28ee01440858e491b3a3da4089906905f5000e000800900060f9c96a8c2d185e3d547b3851707e60142001c01500a23c3479a800b000500560048a271e4d000e00080031e7200843408017007e3cdc71a8d871e763b8c75891510762087c13390a48007005c0018e35234a361a005c01727a2006c0288e351b0e3c348d28f38801300040048043002e4174015848502fe1f2451592d127a20c8415580a50d02508481d837306f20db400084850c222c1422e8043002a01ac0058465013628cc2518a40802b121422e810d068a0d0405080151486276c5208a3d2046284200ac48508ba10c400a92fd090e28e200ac48b092228d2005c0010086121403589a908ca026a004c001002a121400b8051021600d40478093001a00dc148807b00fa04c41b1837906e60db4142826304f60a3c515803900160024a49823b0cfa453a004c001090a117443e80230cd6266479b800904323b8a011cd8d004615540138d5b07e219ba013c9a11362267c4d189990e7a1cec10c883480471d846c98d6f1ac21aac9a640098002009443e80231b7e370c6dc83f1088e002402d4023800221f42148e8117aa39841f889971362267c4d1802302c2072c16c400b8002005c00a8051006a21f40498291011e003403e8285007228ac147827b006e36dc01380250132010472b8e151c4222540e4800a8083005c02084291c25) (ReplayFast.packedGroup 6 0x13c455f804100ea009c71d826b1c1d009e000800f01121ddc1d8802700d900ce3dc8006805f00440ca402980de01ca003c017000d006600c8a2514461dec50d4019803229643c48a4c80331df43c18a4a802f0a3c13d8008802703fc0a39278800f003c00b89fd000e27b43be87830f0227ec4f989f90f321e6c2188012800f005c4fe8007001e1ddc00c8015067a0cfc00989f90efe10c44f940178eee0046008805a8027266c4e689ef00ae01ca008c0110ed6004c333852d011d001e3bb8017000e016c4fe4007804a003c00b875d005e27cc01480071e6619f43af8f38805f003c00b858b086227bc01789f90f0227b40dc81b5133603dc4e084ab13e21464794402f801e162c21889ef002e1ddc8a18c1528a227ac0f989cd13ea077ca4b8e770cfa1d7c73e40078eba003c00b853b0aa6150401480071e5100a64f989fd0efe1e0c3bd89f913da0e8c4fd4025803a2944004400f801e008e00e82330011007e34480590126405200dc33f003303f4052401581fa0062002d0850009002e07e83c701d1002605380050012003c005803320e21aa2005c01f001e00dc2a28099002e17640578025072a178400084030392086400580cf009e037c01a80f30522057c041844b269a01241d2880f102220340aa88030fda205c02693cb03c6047416085ad0b620b9417383ab06fe1d4406983910f62153401d803d01d600a420881fa8017072400f800f006e151404c80af004a00fc3d88429101e0f8c9a6907105220034044400990ce0016004867d0012002c00080050096006c00680310066022407980930206024400a802300220294017946b081238fc7078219007301a44f3877d0f0227944f182af017d00be0258091000200bc10c8e0e805f279c4cc89d5012a1e043be89e31f562792011c6930011005600486930012002c0008005003600c4025800d0112024c04880f3020600cc05280270762008c04a80151331008e004800b003600c4019800d011203cc08180050096024c04880a5004e00041d8807928d610240868147004601c409c8ba104323a5a013c00113aa268c034821908120a0a00dc009005a01ec00d802708521a4ca0a815d028e000c6b78ecd1d923b3c0888dca804f01ec0ae94b70012002c00d807b000228aca0a814700061a4c01780271b8500be0fb8f38804f3a4474a8e970222358200dca0f000a4b140164015843239fa005c04300b200ac03580f30cfa040c01c40098012002c0158a0e801728ac00080091fba001401680a728fa01440ae807b001a0224148800b0afa4bbc1f38015136a2774161819b0f8500567078e391a92112c70c400b80a20004a3e81130102002ca4c8a7100be3522005c051000251f42bf8998801300140048a2b282a000c00a800128fa0144005857f08ba044c02394991605002e0408998801300140168a2b282a000c005868100120056021802b011a03cc03d807d005e4cda004c001022651f402893ef002a2e844ef80d701220cf428f8008802b021c71a400b94565054002802d014603342c480a1086600043b283e7001635ac72e8e191d563ad400d8eb8801751f40058e6f1cf2091c73e400b801616bc21480611e71002e0fb8f46800b00b40a68005000e00040058a2b169a00340448291004e10a400a4027805a053400280070002002c5158b4d001a0224148802700ce027c05a4027981a2f2c2258bb0802b39d46c3844b1e69002e016800b02364faa005c005000e019c00580b517be027a005c037169a0014032800700a20004a3e8113029a00b47588d6b1cba371c75a813700ba16bc03b8aa6800b00b400593eb145600b40058005029a00dc00b801500562d3200ac0151cde35647398e7703da39d200ac4291e4e3ccc6f08d871e1a4ab404c803f0e8500160a68037004e037c01a80050522057c00a8055269a203c40185a71b163cd4795858d1bc901566ac8dbd1ce6163473a4015802e0054045400b829a005c01680a702ba41c408d858501a2425404d800d0056057c041805501120004349867d0522024c04281c50756002c05580ad015239dc04b8f40815b39cc04b8f2e815739bc04b8f1481534ab488788430a8e3eec9a68e7e8017041c7578eb31d763aac0058eb8814f098c7ef8001014e09ac1338e5c814f098c0008fdf1d6e099473d40a387fa03b2050c06f0865027e06e80d9023d026e1ce8015016900be18380db01aa0cac01781e7022d01b6122806d0cc2033204bc295043222b200ac0df006a199433080b70029024e1828303015501660218088800b001402c405580aa105a048c0550211021602a810e81030154085407580aa025a028c055012500e601c8050805f00bc028407380e60142037c40b00a101ae206805080cb0544028402b80560142021c04300a10126042804880bb086c02e406184ca2c62008c0110d5901168578000804f19f40134039808601ba017c04300d500a60279368803f02142e140198676029200ac04f07ca02c495b4011851a0192005c7770021001e20492fa80030324005867d0016007406580010136032403a80bd0146005462092ef00a20f9c01f80071fba008451580a101221d9416a4007819201d405e80151882014400380c501ca048200ac0a3019201d405e800b0d0203d406386ff0002026c1f78007018a030c0b68fdd0172)) (q (ReplayFast.packedGroup 4 0xa69a8800e804f0094077400380062bc2011c0251e71007e0128f3480370094793401980060b0200bc0251e19004e0128e74801b1a4c00740038006003a003c007004a3cea001d415004a004c00a8019031e000c000801d0012001407d8017254e01f400680f3011a010455f8075003651f44cc819f13ba16242bf401b8d2600660098019004a001c6c88f3b000600540a38f43013a37aa00cc01700fd004e011801d00250056015801700f9004e3668011804a38d2003c777001e001c00980a70c260044021805901e6040c017801f005213440504011801e001c1318011004a01f40188002802300043bb800f000e004c0538011004e00cc3dc8019002a006c0298558803300940008777001e001c00980a70022009c01987b9032a00642c984cd0d121344028947d00d227943be89e68027001c131807f028e00943bb800f000e009c01987b904c601fc03e800d011a00c400180130056000407980890022007407d8041157e01d401782f506fa095c1aa824509e21ac438b8715081201a415e8038805f00940038263001e01f40188003001a023401387b90eee01fc009802e806713ec0034027800e098c7ef8007004e00740534027804a00cc0038263001e1ddc07d807d00fe0074157800d005600c41b8830b011a03cc0008003254e) (ReplayFast.packedGroup 2 0x15001e10a400e8027001e18e40008007002e002400280df005203ec0098291003609ac10c80191036411c006801f0226009402883fb008a000c0058010803b007400f800d000d0076000800f0c7217ac1f98009000a008401280630045003e00e802c800b0014007400b80ce002a012c0251395))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29963 : (runProg 6 (evenMask 217) (s29963,get4 s29963 0) p29963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s29963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),(R (R Z4816 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1851,(R (R Z6542 u34 34) u98 98),Z1851,Z1851⟩,⟨(R Z2670 u56 56),Z7386,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3776,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u94 Z1132 94),Z4993,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2221,Z6794,Z2221,Z2221⟩,⟨(R u120 Z2893 120),Z7533,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z608,Z4112,Z608,Z608⟩,⟨(R u91 Z1378 91),Z5383,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2362,(R (R Z7072 u34 34) u98 98),Z2362,Z2362⟩,⟨Z3073,Z7670,Z3073,Z3073⟩⟩,⟨⟨Z770,Z4672,Z770,Z770⟩,⟨(R u94 Z1550 94),Z5974,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2474,(R (R Z7248 u34 34) u98 98),Z2474,Z2474⟩,⟨Z3271,Z7852,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1010,(R (R Z4856 u8 8) u72 72),Z1010,Z1010⟩,⟨(R u101 Z1901 101),Z6586,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,Z7420,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,Z5078,Z1182,Z1182⟩,⟨Z2237,Z6813,Z2237,Z2237⟩,⟨(R u120 Z2910 120),Z7570,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z647,Z4308,Z647,Z647⟩,⟨(R u27 Z1395 27),Z5428,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2407 u39 39),(R (R Z7132 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u57 Z3112 57),(R (R Z7745 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4739 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),Z6118,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),Z7275,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1041,(R (R Z4880 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u121 Z2109 121),Z6704,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2780 120),Z7453,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,⟨(R Z1223 u56 56),Z5198,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2259,(R (R Z6843 u34 34) u98 98),Z2259,Z2259⟩,⟨(R u121 Z2943 121),Z7605,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u70 Z702 70),Z4484,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1428 91),Z5570,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,Z7186,Z2438,Z2438⟩,⟨(R Z3181 u30 30),(R (R Z7761 u34 34) u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4769 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u94 Z1644 94),Z6338,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2585,Z7313,Z2585,Z2585⟩,Z3352⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3718,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1094 u69 69),Z4912,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z2167 u98 98),Z6766,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 Z2836 120),Z7495,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4016 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5338,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6864,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),(R (R Z7645 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z725,Z4580,Z725,Z725⟩,⟨(R u94 Z1532 94),Z5771,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2455,Z7209,Z2455,Z2455⟩,⟨Z3233,Z7796,Z3233,Z3233⟩⟩,⟨⟨Z901,(R (R Z4794 u8 8) u72 72),Z901,Z901⟩,⟨(R Z1814 u103 103),Z6418,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2641,(R (R Z7356 u34 34) u98 98),Z2641,Z2641⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),(R (R Z4821 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1861,(R (R Z6552 u34 34) u98 98),Z1861,Z1861⟩,⟨Z2676,Z7393,Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3787,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u94 (R u70 Z1138 70) 94),Z5014,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z2225,Z6799,Z2225,Z2225⟩,⟨(R u120 Z2897 120),Z7546,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z612,Z4188,Z612,Z612⟩,⟨(R u91 Z1382 91),Z5397,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2377 u102 102),Z7087,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3077,(R (R Z7733 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨(R u27 Z1558 27),Z5994,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2478,(R (R Z7252 u34 34) u98 98),Z2478,Z2478⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R (R Z4861 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6614,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u101 Z2734 101),Z7428,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨Z1190,Z5086,Z1190,Z1190⟩,⟨Z2242,(R (R Z6819 u34 34) u98 98),Z2242,Z2242⟩,⟨(R u57 Z2924 57),Z7575,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4388,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),Z5478,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R (R Z7136 u34 34) u98 98),Z2415,Z2415⟩,⟨(R u121 Z3137 121),(R (R Z7749 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4743 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),Z6154,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,Z7280,Z2537,Z2537⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4886 u8 8) u72 72),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z2139 u34 34),(R (R Z6738 u34 34) u98 98),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u120 Z2790 120),Z7468,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,⟨(R (R Z1227 u8 8) u56 56),Z5313,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2264,(R (R Z6847 u34 34) u98 98),Z2264,Z2264⟩,⟨(R u57 Z2947 57),Z7618,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u70 Z706 70),Z4508,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1461,Z5576,Z1461,Z1461⟩,⟨Z2442,(R (R Z7192 u34 34) u98 98),Z2442,Z2442⟩,⟨(R u94 Z3194 94),(R (R Z7765 u34 34) u98 98),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4777 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1657,(R (R Z6362 u34 34) u98 98),Z1657,Z1657⟩,⟨(R Z2591 u98 98),Z7325,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3359⟩⟩,⟨⟨⟨Z187,Z3729,Z187,Z187⟩,⟨Z1102,Z4937,Z1102,Z1102⟩,⟨Z2175,Z6771,Z2175,Z2175⟩,⟨Z2843,Z7505,Z2843,Z2843⟩⟩,⟨⟨Z580,(R (R Z4032 u8 8) u72 72),Z580,Z580⟩,⟨(R Z1329 u30 30),Z5357,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2316 101),Z6869,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z739,Z4596,Z739,Z739⟩,⟨(R u94 Z1537 94),Z5789,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2462,Z7215,Z2462,Z2462⟩,⟨Z3247,Z7820,Z3247,Z3247⟩⟩,⟨⟨Z920,(R (R Z4799 u8 8) u72 72),Z920,Z920⟩,⟨Z1823,Z6446,Z1823,Z1823⟩,⟨Z2646,(R (R Z7360 u34 34) u98 98),Z2646,Z2646⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R (R Z4830 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1865 u98 98),(R (R Z6558 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2684 120),Z7403,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3811,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1148,Z5023,Z1148,Z1148⟩,⟨Z2229,Z6804,Z2229,Z2229⟩,⟨(R u120 Z2901 120),Z7552,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z616,Z4252,Z616,Z616⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z7101,Z2382,Z2382⟩,⟨Z3097,(R (R Z7737 u34 34) u98 98),Z3097,Z3097⟩⟩,⟨⟨Z780,Z4724,Z780,Z780⟩,⟨(R u27 Z1566 27),Z6004,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2483,(R (R Z7256 u34 34) u98 98),Z2483,Z2483⟩,Z3294⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1030,(R (R Z4867 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u120 Z2054 120),Z6658,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u101 Z2742 101),(R (R Z7445 u34 34) u98 98),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z481,Z3863,Z481,Z481⟩,⟨Z1196,Z5094,Z1196,Z1196⟩,⟨Z2250,Z6823,Z2250,Z2250⟩,⟨(R u121 Z2933 121),(R (R Z7591 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨(R u27 Z1404 27),Z5507,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u103 103),Z7148,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3149 121),(R (R Z7753 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z809,(R (R Z4749 u8 8) u72 72),Z809,Z809⟩,⟨Z1626,(R (R Z6196 u34 34) u98 98),Z1626,Z1626⟩,⟨Z2559,Z7285,Z2559,Z2559⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1070,(R (R Z4891 u8 8) u72 72),Z1070,Z1070⟩,⟨Z2150,Z6750,Z2150,Z2150⟩,⟨Z2806,Z7473,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3984 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u120 Z1240 120),Z5321,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2268,Z6851,Z2268,Z2268⟩,⟨(R u57 Z2951 57),Z7623,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z4528,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u94 Z1475 94),Z5642,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2446,Z7198,Z2446,Z2446⟩,⟨(R u94 Z3200 94),Z7769,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4786 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z6374,Z1765,Z1765⟩,⟨Z2600,(R (R Z7333 u34 34) u98 98),Z2600,Z2600⟩,Z3386⟩⟩,⟨⟨⟨Z191,Z3755,Z191,Z191⟩,⟨(R u70 Z1124 70),Z4946,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2198,Z6780,Z2198,Z2198⟩,⟨(R Z2858 u103 103),(R (R Z7523 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z590,Z4068,Z590,Z590⟩,⟨(R u94 Z1350 94),Z5367,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2325,Z6874,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7653,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z755,Z4632,Z755,Z755⟩,⟨(R u94 Z1542 94),Z5822,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2466,Z7224,Z2466,Z2466⟩,⟨Z3260,Z7835,Z3260,Z3260⟩⟩,⟨⟨Z930,(R (R Z4805 u8 8) u72 72),Z930,Z930⟩,⟨Z1827,Z6462,Z1827,Z1827⟩,⟨Z2651,Z7366,Z2651,Z2651⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,(R (R Z4851 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1869,(R (R Z6566 u34 34) u98 98),Z1869,Z1869⟩,⟨Z2688,(R (R Z7413 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z411 1),Z3822,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1164,Z5029,Z1164,Z1164⟩,⟨Z2233,Z6809,Z2233,Z2233⟩,⟨(R u120 Z2905 120),Z7559,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4288,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),Z5415,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R (R Z7128 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3102,(R (R Z7741 u34 34) u98 98),Z3102,Z3102⟩⟩,⟨⟨Z789,(R (R Z4735 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1584 91),Z6018,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2487,Z7267,Z2487,Z2487⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1037,(R (R Z4873 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u121 Z2093 121),Z6690,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2753,(R (R Z7449 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z498,Z3874,Z498,Z498⟩,⟨Z1201,Z5108,Z1201,Z1201⟩,⟨Z2255,(R (R Z6839 u34 34) u98 98),Z2255,Z2255⟩,⟨(R u121 Z2939 121),(R (R Z7595 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z684,Z4452,Z684,Z684⟩,⟨(R u91 Z1424 91),Z5545,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2434 u103 103),Z7168,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3160,(R (R Z7757 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z822,(R (R Z4754 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1632 u30 30),(R (R Z6312 u34 34) u98 98),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2568,Z7307,Z2568,Z2568⟩,Z3331⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3708,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1089 u69 69),(R (R Z4903 u8 8) u72 72),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2162,Z6757,Z2162,Z2162⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),Z7483,(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4000 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5333,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2272,Z6857,Z2272,Z2272⟩,⟨(R u57 Z2955 57),Z7630,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u70 Z715 70),Z4556,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1499,Z5737,Z1499,Z1499⟩,⟨Z2450,(R (R Z7205 u34 34) u98 98),Z2450,Z2450⟩,⟨(R u94 Z3204 94),Z7787,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z883,(R (R Z4790 u8 8) u72 72),Z883,Z883⟩,⟨(R (R Z1788 u33 33) u39 39),Z6390,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2623,Z7340,Z2623,Z2623⟩,Z3413⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3760,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1128,Z4963,Z1128,Z1128⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,⟨(R u120 Z2889 120),(R (R Z7527 u34 34) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z600,Z4088,Z600,Z600⟩,⟨(R u27 Z1365 27),Z5375,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2345,Z6883,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7663,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z760,Z4652,Z760,Z760⟩,⟨(R u94 Z1546 94),Z5851,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2470,Z7230,Z2470,Z2470⟩,⟨Z3265,Z7842,Z3265,Z3265⟩⟩,⟨⟨Z934,(R (R Z4810 u8 8) u72 72),Z934,Z934⟩,⟨Z1837,(R (R Z6537 u34 34) u98 98),Z1837,Z1837⟩,⟨Z2661,Z7377,Z2661,Z2661⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),(R (R Z4817 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1852,(R (R Z6544 u34 34) u98 98),Z1852,Z1852⟩,⟨(R Z2672 u56 56),Z7387,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z300,Z3780,Z300,Z300⟩,⟨(R u70 Z1133 70),Z5003,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2222,(R (R Z6796 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u120 Z2894 120),Z7537,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z609,Z4136,Z609,Z609⟩,⟨(R u91 Z1379 91),Z5384,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,Z7076,Z2368,Z2368⟩,⟨Z3074,Z7674,Z3074,Z3074⟩⟩,⟨⟨Z771,Z4676,Z771,Z771⟩,⟨(R u94 Z1551 94),Z5982,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2475,(R (R Z7249 u34 34) u98 98),Z2475,Z2475⟩,Z3274⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z1011,(R (R Z4857 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6588,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2697,Z7422,Z2697,Z2697⟩⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,⟨Z1184,Z5079,Z1184,Z1184⟩,⟨Z2239,Z6815,Z2239,Z2239⟩,⟨(R u120 Z2911 120),Z7571,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z648,Z4312,Z648,Z648⟩,⟨(R u27 Z1396 27),Z5457,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,(R (R Z7133 u34 34) u98 98),Z2409,Z2409⟩,⟨(R u57 Z3118 57),(R (R Z7746 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4740 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z6130 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z7276,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R (R Z4881 u8 8) u72 72),Z1042,Z1042⟩,⟨Z2112,Z6706,Z2112,Z2112⟩,⟨(R u120 Z2781 120),Z7454,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z508,Z3882,Z508,Z508⟩,⟨(R (R Z1224 u8 8) u56 56),Z5226,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2260,(R (R Z6844 u34 34) u98 98),Z2260,Z2260⟩,⟨(R u121 Z2944 121),Z7606,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4488,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1429 91),Z5571,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,Z7188,Z2439,Z2439⟩,⟨Z3187,(R (R Z7762 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4770 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u94 Z1648 94),Z6340,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2588 u98 98),Z7314,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3353⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3722,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,Z4921,Z1095,Z1095⟩,⟨(R Z2168 u98 98),Z6767,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2837 120),(R (R Z7502 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z565,(R (R Z4020 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5339,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6865,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),(R (R Z7646 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,Z4584,Z726,Z726⟩,⟨(R u94 Z1534 94),Z5774,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2458,Z7212,Z2458,Z2458⟩,⟨Z3234,Z7799,Z3234,Z3234⟩⟩,⟨⟨Z904,(R (R Z4796 u8 8) u72 72),Z904,Z904⟩,⟨Z1815,Z6434,Z1815,Z1815⟩,⟨Z2642,(R (R Z7357 u34 34) u98 98),Z2642,Z2642⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3517,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z971 91),(R (R Z4823 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1862,(R (R Z6554 u34 34) u98 98),Z1862,Z1862⟩,⟨(R u120 Z2678 120),Z7395,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3793,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u94 Z1139 94),Z5018,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2226,Z6800,Z2226,Z2226⟩,⟨(R u120 Z2898 120),Z7547,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z613,Z4200,Z613,Z613⟩,⟨(R u91 Z1383 91),Z5398,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2379 u102 102),Z7089,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3090,(R (R Z7734 u34 34) u98 98),Z3090,Z3090⟩⟩,⟨⟨Z775,Z4700,Z775,Z775⟩,⟨(R u27 Z1559 27),Z5996,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2479,(R (R Z7253 u34 34) u98 98),Z2479,Z2479⟩,Z3283⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1025,(R (R Z4862 u8 8) u72 72),Z1025,Z1025⟩,⟨Z2011,Z6618,Z2011,Z2011⟩,⟨(R u101 Z2736 101),Z7430,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z475,Z3860,Z475,Z475⟩,⟨Z1193,Z5088,Z1193,Z1193⟩,⟨Z2243,Z6820,Z2243,Z2243⟩,⟨(R u57 Z2929 57),(R (R Z7588 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4396,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1400 27),Z5491,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,Z7137,Z2421,Z2421⟩,⟨(R u121 Z3142 121),(R (R Z7750 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z804,(R (R Z4744 u8 8) u72 72),Z804,Z804⟩,⟨Z1606,Z6158,Z1606,Z1606⟩,⟨Z2541,Z7281,Z2541,Z2541⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4887 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2140,Z6740,Z2140,Z2140⟩,⟨(R u120 Z2792 120),Z7470,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z512,Z3891,Z512,Z512⟩,⟨(R u120 Z1231 120),Z5317,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2265,Z6848,Z2265,Z2265⟩,⟨(R u57 Z2948 57),Z7620,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4512,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1467,Z5578,Z1467,Z1467⟩,⟨Z2443,Z7193,Z2443,Z2443⟩,⟨Z3196,(R (R Z7766 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z4778 u8 8) u72 72),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6364 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2592 u98 98),Z7326,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3382⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3750,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨Z2191,Z6772,Z2191,Z2191⟩,⟨Z2845,Z7506,Z2845,Z2845⟩⟩,⟨⟨Z583,(R (R Z4040 u8 8) u72 72),Z583,Z583⟩,⟨(R Z1330 u30 30),Z5362,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2317 101),Z6870,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z749,Z4616,Z749,Z749⟩,⟨(R u94 Z1538 94),Z5793,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2463,(R (R Z7217 u34 34) u98 98),Z2463,Z2463⟩,⟨Z3257,Z7821,Z3257,Z3257⟩⟩,⟨⟨Z922,(R (R Z4800 u8 8) u72 72),Z922,Z922⟩,⟨Z1824,(R (R Z6454 u34 34) u98 98),Z1824,Z1824⟩,⟨Z2647,(R (R Z7361 u34 34) u98 98),Z2647,Z2647⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R (R Z4833 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1866 u98 98),(R (R Z6559 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2685 120),Z7405,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3818,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1151,Z5026,Z1151,Z1151⟩,⟨Z2230,Z6805,Z2230,Z2230⟩,⟨(R u120 Z2902 120),Z7554,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z617,Z4272,Z617,Z617⟩,⟨(R u91 Z1388 91),Z5405,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z7103,Z2388,Z2388⟩,⟨Z3099,(R (R Z7738 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z781,Z4728,Z781,Z781⟩,⟨(R u27 Z1571 27),Z6006,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2484,Z7259,Z2484,Z2484⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3596,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1031,(R (R Z4868 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6676,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u101 Z2745 101),(R (R Z7446 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z486,Z3864,Z486,Z486⟩,⟨Z1197,Z5095,Z1197,Z1197⟩,⟨Z2251,Z6824,Z2251,Z2251⟩,⟨(R u121 Z2934 121),(R (R Z7592 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z672,Z4432,Z672,Z672⟩,⟨(R u91 Z1421 91),Z5535,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u103 103),Z7152,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3150 121),(R (R Z7754 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z810,(R (R Z4750 u8 8) u72 72),Z810,Z810⟩,⟨(R Z1628 u30 30),Z6282,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2562 u34 34),Z7290,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1072,(R (R Z4895 u8 8) u72 72),Z1072,Z1072⟩,⟨Z2155,Z6752,Z2155,Z2155⟩,⟨Z2824,Z7474,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3988 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u120 Z1242 120),Z5325,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2269,Z6852,Z2269,Z2269⟩,⟨(R u57 Z2952 57),Z7625,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u70 Z712 70),Z4536,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u94 Z1481 94),Z5710,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2447,Z7199,Z2447,Z2447⟩,⟨Z3201,Z7772,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4787 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1773,Z6378,Z1773,Z1773⟩,⟨Z2616,Z7335,Z2616,Z2616⟩,Z3388⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3756,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1125,Z4952,Z1125,Z1125⟩,⟨Z2201,(R (R Z6783 u34 34) u98 98),Z2201,Z2201⟩,⟨(R u120 Z2886 120),(R (R Z7524 u34 34) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z592,Z4076,Z592,Z592⟩,⟨(R u94 Z1352 94),Z5370,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2329,Z6876,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7654,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z757,Z4640,Z757,Z757⟩,⟨(R u94 Z1543 94),Z5840,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2467,Z7225,Z2467,Z2467⟩,⟨Z3262,Z7836,Z3262,Z3262⟩⟩,⟨⟨Z931,(R (R Z4806 u8 8) u72 72),Z931,Z931⟩,⟨Z1828,Z6468,Z1828,Z1828⟩,⟨Z2655,Z7370,Z2655,Z2655⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R (R Z4852 u8 8) u72 72),Z1002,Z1002⟩,⟨(R Z1870 u98 98),(R (R Z6568 u34 34) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2690 120),Z7414,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1177,Z5033,Z1177,Z1177⟩,⟨Z2234,Z6810,Z2234,Z2234⟩,⟨(R u120 Z2907 120),Z7564,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4292,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),Z5417,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z7129 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3103,(R (R Z7742 u34 34) u98 98),Z3103,Z3103⟩⟩,⟨⟨Z790,(R (R Z4736 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1585 91),Z6022,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,Z7268,Z2488,Z2488⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1038,(R (R Z4876 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u121 Z2096 121),Z6694,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u38 Z2770 38),(R (R Z7450 u34 34) u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,⟨Z1206,Z5141,Z1206,Z1206⟩,⟨Z2256,(R (R Z6840 u34 34) u98 98),Z2256,Z2256⟩,⟨(R u121 Z2940 121),(R (R Z7596 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u70 Z699 70),Z4460,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u91 Z1425 91),Z5546,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,(R (R Z7178 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3172,(R (R Z7758 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4758 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1635 94),Z6316,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2571,Z7308,Z2571,Z2571⟩,Z3337⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3712,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1091 u69 69),Z4904,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R Z2164 u98 98),Z6758,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7489,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4004 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5334,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2274,Z6858,Z2274,Z2274⟩,⟨(R u121 Z2973 121),Z7632,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u94 Z716 94),Z4560,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1528 94),Z5761,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2451,Z7206,Z2451,Z2451⟩,⟨Z3205,Z7790,Z3205,Z3205⟩⟩,⟨⟨Z894,(R (R Z4791 u8 8) u72 72),Z894,Z894⟩,⟨(R (R Z1791 u33 33) u39 39),Z6394,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2626,(R (R Z7353 u34 34) u98 98),Z2626,Z2626⟩,Z3415⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3762,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u94 (R u70 Z1129 70) 94),Z4968,(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨Z2217,Z6789,Z2217,Z2217⟩,⟨(R u120 Z2890 120),(R (R Z7528 u34 34) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z603,Z4092,Z603,Z603⟩,⟨(R u27 Z1371 27),Z5376,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2348,(R (R Z7043 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7667,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z761,Z4656,Z761,Z761⟩,⟨(R u94 Z1547 94),Z5852,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2471,Z7231,Z2471,Z2471⟩,⟨Z3267,Z7845,Z3267,Z3267⟩⟩,⟨⟨Z935,(R (R Z4811 u8 8) u72 72),Z935,Z935⟩,⟨Z1838,(R (R Z6538 u34 34) u98 98),Z1838,Z1838⟩,⟨Z2662,Z7380,Z2662,Z2662⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),(R (R Z4819 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1853,(R (R Z6546 u34 34) u98 98),Z1853,Z1853⟩,⟨(R Z2673 u56 56),Z7388,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3783,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u94 (R u70 Z1135 70) 94),Z5012,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z2223,Z6797,Z2223,Z2223⟩,⟨(R u120 Z2895 120),Z7539,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,⟨(R u91 Z1380 91),Z5388,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,Z7078,Z2371,Z2371⟩,⟨Z3075,Z7676,Z3075,Z3075⟩⟩,⟨⟨Z772,Z4684,Z772,Z772⟩,⟨(R u94 Z1552 94),(R (R Z5990 u34 34) u98 98),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2476,(R (R Z7250 u34 34) u98 98),Z2476,Z2476⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1013,(R (R Z4858 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6590,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u101 Z2729 101),(R (R Z7424 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1186,Z5081,Z1186,Z1186⟩,⟨Z2240,Z6816,Z2240,Z2240⟩,⟨(R u57 Z2917 57),Z7572,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z650,Z4352,Z650,Z650⟩,⟨(R u27 Z1397 27),Z5466,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R (R Z7134 u34 34) u98 98),Z2412,Z2412⟩,⟨(R u121 Z3132 121),(R (R Z7747 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4741 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),(R (R Z6132 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z7277,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,(R (R Z4883 u8 8) u72 72),Z1044,Z1044⟩,⟨Z2117,Z6710,Z2117,Z2117⟩,⟨(R u120 Z2783 120),Z7461,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z509,Z3883,Z509,Z509⟩,⟨(R (R Z1225 u8 8) u56 56),Z5261,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2262,(R (R Z6845 u34 34) u98 98),Z2262,Z2262⟩,⟨(R u121 Z2945 121),Z7614,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z704,Z4496,Z704,Z704⟩,⟨(R u91 Z1430 91),Z5572,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2440,Z7189,Z2440,Z2440⟩,⟨Z3192,(R (R Z7763 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4775 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,Z6350,Z1649,Z1649⟩,⟨Z2589,Z7320,Z2589,Z2589⟩,Z3355⟩⟩,⟨⟨⟨Z175,Z3725,Z175,Z175⟩,⟨Z1096,Z4923,Z1096,Z1096⟩,⟨(R Z2169 u98 98),(R (R Z6769 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 Z2839 120),Z7503,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z576,(R (R Z4024 u8 8) u72 72),Z576,Z576⟩,⟨Z1307,Z5342,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6866,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,Z4588,Z728,Z728⟩,⟨(R u94 Z1535 94),Z5776,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2460,Z7213,Z2460,Z2460⟩,⟨Z3240,Z7818,Z3240,Z3240⟩⟩,⟨⟨Z906,(R (R Z4797 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1817 u103 103),Z6438,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2644,(R (R Z7358 u34 34) u98 98),Z2644,Z2644⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R (R Z4825 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1863,(R (R Z6556 u34 34) u98 98),Z1863,Z1863⟩,⟨(R u120 Z2679 120),Z7399,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3794,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u70 Z1140 70),Z5021,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2227,Z6801,Z2227,Z2227⟩,⟨(R u120 Z2899 120),Z7549,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z614,Z4228,Z614,Z614⟩,⟨(R u91 Z1384 91),Z5400,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u102 102),(R (R Z7097 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3092,(R (R Z7735 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z776,Z4704,Z776,Z776⟩,⟨(R u27 Z1560 27),Z5998,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2480,(R (R Z7254 u34 34) u98 98),Z2480,Z2480⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R (R Z4863 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u38 Z2022 38),Z6630,(R u38 Z2022 38),(R u38 Z2022 38)⟩,⟨(R u101 Z2738 101),Z7432,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1194,Z5092,Z1194,Z1194⟩,⟨Z2245,Z6821,Z2245,Z2245⟩,⟨(R u121 Z2931 121),(R (R Z7589 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4404,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1401 27),Z5494,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,Z7139,Z2424,Z2424⟩,⟨(R u121 Z3143 121),(R (R Z7751 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z806,(R (R Z4745 u8 8) u72 72),Z806,Z806⟩,⟨Z1614,Z6162,Z1614,Z1614⟩,⟨Z2548,Z7282,Z2548,Z2548⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4888 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z2143 u34 34),Z6742,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u120 Z2794 120),Z7471,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3976 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 Z1234 120),Z5318,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2266,Z6849,Z2266,Z2266⟩,⟨(R u57 Z2949 57),Z7621,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u70 Z708 70),Z4516,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1469 u30 30),Z5632,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2444,Z7194,Z2444,Z2444⟩,⟨Z3198,(R (R Z7767 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4784 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6366,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2593 u98 98),Z7328,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3384⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3752,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1122,Z4943,Z1122,Z1122⟩,⟨Z2193,Z6773,Z2193,Z2193⟩,⟨Z2847,Z7507,Z2847,Z2847⟩⟩,⟨⟨Z588,(R (R Z4044 u8 8) u72 72),Z588,Z588⟩,⟨Z1331,Z5363,Z1331,Z1331⟩,⟨(R u101 Z2320 101),Z6872,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7651 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z752,Z4624,Z752,Z752⟩,⟨(R u94 Z1540 94),Z5799,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2464,Z7220,Z2464,Z2464⟩,⟨Z3258,Z7827,Z3258,Z3258⟩⟩,⟨⟨Z924,(R (R Z4802 u8 8) u72 72),Z924,Z924⟩,⟨Z1825,(R (R Z6456 u34 34) u98 98),Z1825,Z1825⟩,⟨Z2649,Z7362,Z2649,Z2649⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R (R Z4849 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1867 u98 98),(R (R Z6560 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2686 120),Z7408,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3820,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1152,Z5027,Z1152,Z1152⟩,⟨Z2231,Z6806,Z2231,Z2231⟩,⟨(R u120 Z2903 120),Z7555,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z618,Z4276,Z618,Z618⟩,⟨(R u91 Z1389 91),Z5407,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,(R (R Z7108 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3100,(R (R Z7739 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z784,(R (R Z4733 u8 8) u72 72),Z784,Z784⟩,⟨(R u27 Z1572 27),Z6014,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2485,Z7263,Z2485,Z2485⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,(R (R Z4869 u8 8) u72 72),Z1035,Z1035⟩,⟨Z2064,Z6678,Z2064,Z2064⟩,⟨(R u101 Z2746 101),(R (R Z7447 u34 34) u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,⟨Z1198,Z5097,Z1198,Z1198⟩,⟨Z2253,Z6826,Z2253,Z2253⟩,⟨(R u121 Z2935 121),(R (R Z7593 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,Z4440,Z675,Z675⟩,⟨(R u91 Z1422 91),Z5536,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2432 u103 103),Z7159,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3155,(R (R Z7755 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z813,(R (R Z4752 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1629 u30 30),Z6294,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2563,Z7292,Z2563,Z2563⟩,Z3325⟩⟩,⟨⟨⟨Z141,Z3694,Z141,Z141⟩,⟨Z1077,(R (R Z4901 u8 8) u72 72),Z1077,Z1077⟩,⟨Z2156,(R (R Z6754 u34 34) u98 98),Z2156,Z2156⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z7475,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3992 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 Z1245 120),Z5327,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2270,Z6855,Z2270,Z2270⟩,⟨(R u57 Z2953 57),Z7628,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4544,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1482 94),Z5735,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2448,Z7200,Z2448,Z2448⟩,⟨(R u94 Z3202 94),Z7776,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4788 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6379,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2618,Z7336,Z2618,Z2618⟩,Z3390⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3757,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1126 94),Z4957,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2203,Z6784,Z2203,Z2203⟩,⟨(R u120 Z2887 120),(R (R Z7525 u34 34) u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,⟨Z1357,Z5372,Z1357,Z1357⟩,⟨Z2341,Z6879,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7660,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u94 Z1544 94),Z5844,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2468,Z7226,Z2468,Z2468⟩,⟨Z3263,Z7838,Z3263,Z3263⟩⟩,⟨⟨Z932,(R (R Z4807 u8 8) u72 72),Z932,Z932⟩,⟨Z1835,Z6476,Z1835,Z1835⟩,⟨Z2656,Z7371,Z2656,Z2656⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R (R Z4853 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u101 Z1898 101),Z6570,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2691 120),Z7417,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1178,Z5039,Z1178,Z1178⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,⟨(R u120 Z2908 120),Z7565,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4296,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),Z5421,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7130 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3105,(R (R Z7743 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z793,(R (R Z4737 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1586 91),Z6026,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z7272,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1039,(R (R Z4877 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u121 Z2102 121),Z6698,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2771,(R (R Z7451 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨Z1212,Z5176,Z1212,Z1212⟩,⟨Z2257,(R (R Z6841 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u121 Z2941 121),Z7599,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4464,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1426 91),Z5548,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2436,Z7180,Z2436,Z2436⟩,⟨Z3175,(R (R Z7759 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4761 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1640,Z6326,Z1640,Z1640⟩,⟨Z2574,(R (R Z7310 u34 34) u98 98),Z2574,Z2574⟩,Z3339⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1092 u69 69),Z4906,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R Z2165 u98 98),Z6761,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u120 Z2833 120),(R (R Z7491 u34 34) u98 98),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4008 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5335,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2275,Z6859,Z2275,Z2275⟩,⟨(R u121 Z2974 121),(R (R Z7643 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z4568,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u94 Z1529 94),Z5765,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2453,Z7207,Z2453,Z2453⟩,⟨Z3211,Z7793,Z3211,Z3211⟩⟩,⟨⟨Z896,(R (R Z4792 u8 8) u72 72),Z896,Z896⟩,⟨(R Z1812 u103 103),Z6398,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2632,(R (R Z7354 u34 34) u98 98),Z2632,Z2632⟩,Z3417⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3763,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u94 Z1130 94),Z4970,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2219,Z6790,Z2219,Z2219⟩,⟨(R u120 Z2891 120),(R (R Z7529 u34 34) u98 98),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z605,Z4096,Z605,Z605⟩,⟨(R u27 Z1372 27),Z5377,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2356,Z7047,Z2356,Z2356⟩,⟨Z3052,Z7668,Z3052,Z3052⟩⟩,⟨⟨Z765,Z4664,Z765,Z765⟩,⟨(R u94 Z1548 94),Z5854,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2472,Z7232,Z2472,Z2472⟩,⟨Z3268,Z7846,Z3268,Z3268⟩⟩,⟨⟨Z936,(R (R Z4812 u8 8) u72 72),Z936,Z936⟩,⟨Z1849,(R (R Z6539 u34 34) u98 98),Z1849,Z1849⟩,⟨Z2663,Z7383,Z2663,Z2663⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3512,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R (R Z4820 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1854,(R (R Z6550 u34 34) u98 98),Z1854,Z1854⟩,⟨(R u120 Z2674 120),Z7390,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3784,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u70 Z1137 70),Z5013,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2224,Z6798,Z2224,Z2224⟩,⟨(R u120 Z2896 120),Z7540,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z611,Z4164,Z611,Z611⟩,⟨(R u91 Z1381 91),Z5391,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2376 u102 102),(R (R Z7085 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3076,Z7680,Z3076,Z3076⟩⟩,⟨⟨Z773,Z4688,Z773,Z773⟩,⟨(R u27 Z1554 27),(R (R Z5992 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,(R (R Z7251 u34 34) u98 98),Z2477,Z2477⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1014,(R (R Z4860 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6598,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u101 Z2732 101),Z7427,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z462,Z3858,Z462,Z462⟩,⟨Z1188,Z5082,Z1188,Z1188⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,⟨(R u57 Z2923 57),Z7574,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4360,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),Z5474,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R (R Z7135 u34 34) u98 98),Z2414,Z2414⟩,⟨(R u121 Z3136 121),(R (R Z7748 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4742 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1597 91),Z6138,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2532 121),Z7279,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4884 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2130,Z6731,Z2130,Z2130⟩,⟨Z2788,Z7463,Z2788,Z2788⟩⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,⟨(R (R Z1226 u8 8) u56 56),Z5278,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2263,(R (R Z6846 u34 34) u98 98),Z2263,Z2263⟩,⟨Z2946,Z7615,Z2946,Z2946⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z4504,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨Z1447,Z5574,Z1447,Z1447⟩,⟨Z2441,Z7190,Z2441,Z2441⟩,⟨(R u94 Z3193 94),(R (R Z7764 u34 34) u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z830,(R (R Z4776 u8 8) u72 72),Z830,Z830⟩,⟨Z1651,Z6354,Z1651,Z1651⟩,⟨(R Z2590 u98 98),(R (R Z7322 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3357⟩⟩,⟨⟨⟨Z181,Z3727,Z181,Z181⟩,⟨Z1099,Z4928,Z1099,Z1099⟩,⟨Z2170,Z6770,Z2170,Z2170⟩,⟨(R u120 Z2841 120),Z7504,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z578,(R (R Z4028 u8 8) u72 72),Z578,Z578⟩,⟨Z1321,Z5346,Z1321,Z1321⟩,⟨(R u101 Z2313 101),Z6867,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z733,Z4592,Z733,Z733⟩,⟨(R u94 Z1536 94),Z5780,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2461,Z7214,Z2461,Z2461⟩,⟨Z3245,Z7819,Z3245,Z3245⟩⟩,⟨⟨Z910,(R (R Z4798 u8 8) u72 72),Z910,Z910⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨Z2645,(R (R Z7359 u34 34) u98 98),Z2645,Z2645⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R (R Z4828 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1864,(R (R Z6557 u34 34) u98 98),Z1864,Z1864⟩,⟨(R u120 Z2680 120),(R (R Z7401 u34 34) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3799,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u94 (R u70 Z1141 70) 94),Z5022,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z2228,Z6803,Z2228,Z2228⟩,⟨(R u120 Z2900 120),Z7550,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z615,Z4248,Z615,Z615⟩,⟨(R u91 Z1385 91),Z5401,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2381 u102 102),Z7099,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3095,(R (R Z7736 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨Z777,Z4708,Z777,Z777⟩,⟨(R u27 Z1564 27),Z6002,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2481,(R (R Z7255 u34 34) u98 98),Z2481,Z2481⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R (R Z4865 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z6632,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u101 Z2740 101),(R (R Z7444 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z480,Z3862,Z480,Z480⟩,⟨Z1195,Z5093,Z1195,Z1195⟩,⟨Z2248,Z6822,Z2248,Z2248⟩,⟨(R u121 Z2932 121),(R (R Z7590 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4412,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1403 27),Z5496,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,Z7146,Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R (R Z7752 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z807,(R (R Z4748 u8 8) u72 72),Z807,Z807⟩,⟨Z1623,Z6166,Z1623,Z1623⟩,⟨Z2554,Z7283,Z2554,Z2554⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,(R (R Z4889 u8 8) u72 72),Z1069,Z1069⟩,⟨Z2144,Z6749,Z2144,Z2144⟩,⟨(R Z2804 u102 102),Z7472,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3980 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u120 Z1236 120),Z5320,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2267,Z6850,Z2267,Z2267⟩,⟨(R u57 Z2950 57),Z7622,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 Z709 94),Z4524,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1470 u30 30),Z5640,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2445,Z7196,Z2445,Z2445⟩,⟨(R u94 Z3199 94),(R (R Z7768 u34 34) u98 98),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u65 Z862 65),(R (R Z4785 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6370,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,Z7330,Z2594,Z2594⟩,Z3385⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3754,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u94 Z1123 94),Z4945,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2197,Z6777,Z2197,Z2197⟩,⟨Z2850,(R (R Z7522 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z589,(R (R Z4048 u8 8) u72 72),Z589,Z589⟩,⟨(R u94 Z1344 94),Z5366,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2322 101),Z6873,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7652,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z754,Z4628,Z754,Z754⟩,⟨(R u94 Z1541 94),Z5820,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2465,Z7221,Z2465,Z2465⟩,⟨Z3259,Z7833,Z3259,Z3259⟩⟩,⟨⟨Z928,(R (R Z4803 u8 8) u72 72),Z928,Z928⟩,⟨Z1826,Z6460,Z1826,Z1826⟩,⟨Z2650,Z7363,Z2650,Z2650⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z4850 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1868 u98 98),(R (R Z6562 u34 34) u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2687,Z7411,Z2687,Z2687⟩⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,⟨Z1158,Z5028,Z1158,Z1158⟩,⟨Z2232,(R (R Z6808 u34 34) u98 98),Z2232,Z2232⟩,⟨(R u120 Z2904 120),Z7556,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4284,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1390 91),Z5409,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z7110,Z2392,Z2392⟩,⟨Z3101,(R (R Z7740 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z787,(R (R Z4734 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1580 91),Z6016,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2486,Z7265,Z2486,Z2486⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z1036,(R (R Z4870 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u57 Z2067 57),Z6684,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2748,(R (R Z7448 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,⟨Z1199,Z5106,Z1199,Z1199⟩,⟨Z2254,Z6827,Z2254,Z2254⟩,⟨(R u121 Z2938 121),(R (R Z7594 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z678,Z4444,Z678,Z678⟩,⟨(R u91 Z1423 91),Z5539,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2433 u103 103),Z7162,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3158,(R (R Z7756 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z816,(R (R Z4753 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1630 u30 30),(R (R Z6310 u34 34) u98 98),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2565 u34 34),(R (R Z7297 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3326⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,⟨Z1083,(R (R Z4902 u8 8) u72 72),Z1083,Z1083⟩,⟨Z2159,Z6756,Z2159,Z2159⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7476,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3996 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1248 u72 72),Z5330,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2271,Z6856,Z2271,Z2271⟩,⟨(R u57 Z2954 57),Z7629,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z4548,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u94 Z1483 94),Z5736,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2449,Z7201,Z2449,Z2449⟩,⟨(R u94 Z3203 94),Z7782,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z878,(R (R Z4789 u8 8) u72 72),Z878,Z878⟩,⟨(R (R Z1787 u33 33) u39 39),Z6382,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2621,Z7337,Z2621,Z2621⟩,Z3412⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3758,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u70 Z1127 70),Z4959,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2205,Z6785,Z2205,Z2205⟩,⟨(R u120 Z2888 120),(R (R Z7526 u34 34) u98 98),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z598,Z4084,Z598,Z598⟩,⟨(R u27 Z1363 27),Z5373,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7662,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z759,Z4648,Z759,Z759⟩,⟨(R u94 Z1545 94),Z5850,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2469,(R (R Z7228 u34 34) u98 98),Z2469,Z2469⟩,⟨Z3264,Z7839,Z3264,Z3264⟩⟩,⟨⟨Z933,(R (R Z4808 u8 8) u72 72),Z933,Z933⟩,⟨Z1836,(R (R Z6534 u34 34) u98 98),Z1836,Z1836⟩,⟨Z2657,Z7372,Z2657,Z2657⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,(R (R Z4854 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1899 101),Z6580,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2692 120),Z7419,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3825,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1180,Z5073,Z1180,Z1180⟩,⟨Z2236,Z6812,Z2236,Z2236⟩,⟨(R u120 Z2909 120),(R (R Z7568 u34 34) u98 98),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z645,Z4304,Z645,Z645⟩,⟨Z1394,Z5426,Z1394,Z1394⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7131 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u57 Z3106 57),(R (R Z7744 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z796,(R (R Z4738 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1590 91),Z6114,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z7274,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1040,(R (R Z4878 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u121 Z2106 121),Z6702,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2775 u53 53) u56 56),(R (R Z7452 u34 34) u98 98),(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,⟨(R Z1222 u8 8),Z5177,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2258,(R (R Z6842 u34 34) u98 98),Z2258,Z2258⟩,⟨(R u121 Z2942 121),Z7603,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z701,Z4468,Z701,Z701⟩,⟨(R u91 Z1427 91),Z5569,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,Z7181,Z2437,Z2437⟩,⟨(R Z3180 u30 30),(R (R Z7760 u34 34) u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z826,(R (R Z4768 u8 8) u72 72),Z826,Z826⟩,⟨Z1642,Z6334,Z1642,Z1642⟩,⟨Z2578,Z7311,Z2578,Z2578⟩,Z3351⟩⟩,⟨⟨⟨Z165,Z3716,Z165,Z165⟩,⟨(R Z1093 u69 69),Z4907,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2166,Z6762,Z2166,Z2166⟩,⟨(R u120 Z2834 120),Z7494,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4012 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5337,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6862,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),(R (R Z7644 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨(R u94 Z1531 94),Z5767,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2454,Z7208,Z2454,Z2454⟩,⟨Z3219,Z7794,Z3219,Z3219⟩⟩,⟨⟨Z898,(R (R Z4793 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1813 u103 103),(R (R Z6412 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2639,(R (R Z7355 u34 34) u98 98),Z2639,Z2639⟩,Z3432⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3764,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u70 Z1131 70),Z4972,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2220,Z6792,Z2220,Z2220⟩,⟨(R u120 Z2892 120),(R (R Z7530 u34 34) u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z606,Z4104,Z606,Z606⟩,⟨(R u27 Z1377 27),Z5379,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2359,(R (R Z7058 u34 34) u98 98),Z2359,Z2359⟩,⟨Z3069,Z7669,Z3069,Z3069⟩⟩,⟨⟨Z768,Z4668,Z768,Z768⟩,⟨(R u94 Z1549 94),Z5958,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2473,Z7235,Z2473,Z2473⟩,⟨Z3270,Z7848,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4815 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1850,(R (R Z6540 u34 34) u98 98),Z1850,Z1850⟩,⟨Z2667,Z7384,Z2667,Z2667⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29963 ok29963)
