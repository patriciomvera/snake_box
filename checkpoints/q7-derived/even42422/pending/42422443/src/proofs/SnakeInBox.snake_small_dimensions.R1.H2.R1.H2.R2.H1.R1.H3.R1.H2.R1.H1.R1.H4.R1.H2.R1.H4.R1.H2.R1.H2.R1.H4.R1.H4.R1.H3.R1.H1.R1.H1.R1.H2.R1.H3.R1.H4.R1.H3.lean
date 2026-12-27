import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s39795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345000124) (lf 6051225688587089690638) (lf 57349)) (node (lf 55528894341157) (lf 1026927928028200990) (lf 990899676335603760) (lf 55528894341157)) (node (lf 17114325151) (lf 7379454321087469649950) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 13959618640) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9740205152083657170948) (lf 3449251) (lf 8191048004439824875540) (lf 9740205152083657170948)) (node (lf 59927477723173) (lf 1008905281906409524) (lf 9445795929609149972560) (lf 59927477723173)) (node (lf 13490512009) (lf 9371846803936382615596) (lf 13490512009) (lf 13490512009)) (node (lf 7449927719) (lf 1153057310131617900) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309060) (lf 3260741) (lf 10335158298) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 963886877818667092) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 7449927727) (lf 882780298319101960) (lf 7449927727) (lf 7449927727))) (node (node (lf 121506572230805) (lf 3441023) (lf 8117450188125295378468) (lf 121506572230805)) (node (lf 35738222026781) (lf 7379562404179991855128) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711950489) (lf 12013699092) (lf 16711950489) (lf 16711950489)) (node (lf 16712114357) (lf 90169349013516) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 103363622961166) (lf 1204363)) (node (lf 125906229469349) (lf 954870334661230632) (lf 1071977664975962160) (lf 125906229469349)) (node (lf 581699) (lf 7084324435803647606824) (lf 581699) (lf 581699)) (node (lf 17248821471) (lf 135804450734128) (lf 17248821471) (lf 17248821471))) (node (node (lf 11610988677) (lf 3244303) (lf 120956211920916) (lf 11610988677)) (node (lf 11142328850567662002214) (lf 954865384912748602) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695883) (lf 7822320306140008218676) (lf 1695883) (lf 1695883)) (node (lf 843849) (lf 6051171642093026263048) (lf 843849) (lf 843849))) (node (node (lf 13745439023113) (lf 3375445) (lf 1071941381091885082) (lf 13745439023113)) (node (lf 2023609) (lf 1026938372113596502) (lf 2023609) (lf 2023609)) (node (lf 14832804051) (lf 135798813229064) (lf 14832804051) (lf 14832804051)) (node (lf 909393) (lf 9445615746041636225032) (lf 909393) (lf 909393))) (node (node (lf 17044242358287) (lf 1026904287253135384) (lf 8781650068370359042084) (lf 17044242358287)) (node (lf 68723570810909) (lf 7084306414808068325404) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853147) (lf 1112511163684077588) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 846753699786522636) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 8658067577) (lf 7231970431693979353102) (lf 4630683653)) (node (lf 11342766243) (lf 864785695783780396) (lf 8191291225207982391364) (lf 11342766243)) (node (lf 8412634141899923931268) (lf 9298059825442386935848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 936856486645727300) (lf 15504023779) (lf 15504023779))) (node (node (lf 1712265) (lf 3457315) (lf 7674728321559367811092) (lf 1712265)) (node (lf 3288703017) (lf 954868683447631936) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 8486403099391829803072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960547) (lf 7305577260705321746440) (lf 7449960547) (lf 7449960547))) (node (node (lf 12416393353) (lf 3375457) (lf 8191291202118238208026) (lf 12416393353)) (node (lf 4362543129) (lf 1135030264486920288) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 12013633548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958547) (lf 8707863076682223829000) (lf 958547) (lf 958547))) (node (node (lf 122606218076303) (lf 837755301926486044) (lf 120958896275516) (lf 122606218076303)) (node (lf 139101174472885) (lf 9297933718055750565916) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839492372788973043740) (lf 891797393312735258) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 8707745985290935238668) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9597689991) (lf 141304224751841) (lf 8117504219226196017166) (lf 9597689991)) (node (lf 3288670217) (lf 954870335063883822) (lf 8707800060372300988486) (lf 3288670217)) (node (lf 8486466157489704943750) (lf 6862999537914772619308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497681061) (lf 999907975236206643) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 46732801155093) (lf 3522871) (lf 8707854076080038838292) (lf 46732801155093)) (node (lf 64325255864341) (lf 954873085252239432) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966972615) (lf 9371909869724328706120) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845590572) (lf 738665108900970504) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944730714125) (lf 3375481) (lf 114360215797796) (lf 15944730714125)) (node (lf 34638710399003) (lf 1135043458626453624) (lf 34638710399003) (lf 34638710399003)) (node (lf 14430150857) (lf 9529876494) (lf 14430150857) (lf 14430150857)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 15101075609) (lf 1134992877333479452) (lf 122059750096976) (lf 15101075609)) (node (lf 4362592287) (lf 7822320292945868685340) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034775) (lf 936838887815667748) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224768189) (lf 8781641047976964751372) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 286727) (lf 2089087) (lf 7231817309306648477710) (lf 286727)) (node (lf 88255274414891845003001860) (lf 1116999920575774750) (lf 1153029265336860720) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241712) (lf 8264916051025648255006) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 14898937907) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 3178761) (lf 738671705970737172) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 1035926879670681652) (lf 8781713149551467921500) (lf 130304812884133)) (node (lf 936859236700815496) (lf 9371909854331165917228) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 127008828350631) (lf 6051162634893771505672) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5838659591) (lf 3211591) (lf 114359544709146) (lf 5838659591)) (node (lf 9002857884217955877012) (lf 1026937272601968724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 135803645329459) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452495) (lf 999873890375565320) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10537312397) (lf 878294296514854936) (lf 9445615761434799013924) (lf 10537312397)) (node (lf 68723570860085) (lf 8265042148516679974936) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867253227672) (lf 846758097833058324) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547861) (lf 7674584201973245181964) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 120955809267726) (lf 1597587)) (node (lf 125905692565637) (lf 1026913083346157608) (lf 8117450201319434911804) (lf 125905692565637)) (node (lf 1859779) (lf 7379508369780556333096) (lf 1859779) (lf 1859779)) (node (lf 17248821471) (lf 129750358917168) (lf 17248821471) (lf 17248821471))) (node (node (lf 25840603750407) (lf 3227925) (lf 882786895388868628) (lf 25840603750407)) (node (lf 130854635823270) (lf 1008913531397734458) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794187) (lf 9371846808334429126708) (lf 1794187) (lf 1794187)) (node (lf 991333) (lf 7231763262812585050120) (lf 991333) (lf 991333))) (node (node (lf 10330428896601853558792) (lf 3408215) (lf 8781496940485470027802) (lf 10330428896601853558792)) (node (lf 1564839) (lf 1117010364661170262) (lf 1564839) (lf 1564839)) (node (lf 121510330785941) (lf 891787497708085256) (lf 121510330785941) (lf 121510330785941)) (node (lf 7449747505) (lf 8707754990291166740488) (lf 7449747505) (lf 7449747505))) (node (node (lf 52231030431759) (lf 1116976279800709144) (lf 12616958000) (lf 52231030431759)) (node (lf 95509714830349899919687708) (lf 8264898035527627112476) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 14698569883) (lf 1153002877057654804) (lf 14698569883) (lf 14698569883)) (node (lf 17249018041) (lf 990868890009862156) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 11074084997) (lf 8658067521) (lf 7305793436785970806798) (lf 11074084997)) (node (lf 15503515811) (lf 1008913530458210348) (lf 8191345268403510935620) (lf 15503515811)) (node (lf 56630687899719) (lf 9298113868637915480104) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 1112510067393658948) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 82814444134824463330082835) (lf 3359023) (lf 8781532965983954173972) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 1008911878976176192) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 9371900858127027437632) (lf 7449747535) (lf 7449747535)) (node (lf 15906726115) (lf 8781316786604770230280) (lf 15906726115) (lf 15906726115))) (node (node (lf 85231410240267290920763402) (lf 3441003) (lf 8191345245313766752282) (lf 85231410240267290920763402)) (node (lf 8120639513) (lf 1035953271707844708) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856248672278) (lf 882803942651101196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023669) (lf 78074720927756) (lf 2023669) (lf 2023669))) (node (node (lf 12953313437) (lf 900805696709787676) (lf 140750105870396) (lf 12953313437)) (node (lf 139100905971885) (lf 8264952078723155656732) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766813) (lf 990876586591281178) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 8117459182130410602508) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 1157564759124410592) (lf 9445669792535699652622) (lf 10134610055)) (node (lf 101166412513444) (lf 1035935128356700206) (lf 8781641079862801956934) (lf 101166412513444)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497435301) (lf 1112510068198965328) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 83418980840616371454885892) (lf 3277117) (lf 9445732846229017837588) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 1008916277022687304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966972559) (lf 9298167929425630068808) (lf 14966972559) (lf 14966972559)) (node (lf 130307497500845) (lf 8117306057544056471560) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 51129237069837) (lf 3506553) (lf 130852890460196) (lf 51129237069837)) (node (lf 105016045559963) (lf 1144052856904466556) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950551) (lf 891811142040076302) (lf 16711950551) (lf 16711950551)) (node (lf 8389599349) (lf 8781316788803793485836) (lf 8389599349) (lf 8389599349))) (node (node (lf 6644080675) (lf 878294296917508126) (lf 129757136912476) (lf 6644080675)) (node (lf 4228243487) (lf 9150485866255372320796) (lf 4228243487) (lf 4228243487)) (node (lf 69825498701855) (lf 1112519960850972708) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719085) (lf 9445732841830971326476) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138821) (lf 141304358985967) (lf 8707556835206096961550) (lf 1138821)) (node (lf 99517145063587) (lf 1144021518340046878) (lf 1062958370958917680) (lf 99517145063587)) (node (lf 11806492703664571351088) (lf 8264979101420431556638) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 70925010313297) (lf 107764152565808) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1155211) (lf 3178765) (lf 8191093040436098662420) (lf 1155211)) (node (lf 129754989961380) (lf 1135006071473012788) (lf 9445804952201567518828) (lf 129754989961380)) (node (lf 1695949) (lf 9372062976718496792620) (lf 1695949) (lf 1695949)) (node (lf 1108012517094375590) (lf 7305541231908302716936) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14429659287) (lf 3195211) (lf 140747824168986) (lf 14429659287)) (node (lf 516147) (lf 1117009265149542484) (lf 516147) (lf 516147)) (node (lf 46734814781461) (lf 806225706286743560) (lf 46734814781461) (lf 46734814781461)) (node (lf 1076488969238724782) (lf 7305757404690416893960) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14832345229) (lf 864774700667502616) (lf 8781541981979301953572) (lf 14832345229)) (node (lf 35738221977645) (lf 9298167903037351002136) (lf 35738221977645) (lf 35738221977645)) (node (lf 1794139) (lf 891794094777851924) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 107761535320076) (lf 991351) (lf 991351)))) (node (node (node (lf 872488965) (lf 70927023841377) (lf 140747018862606) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1116999921246863400) (lf 8781641074365243818044) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 8265006128515753967656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345474257) (lf 1112496872717058108) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 81605370723245044522893318) (lf 3424537) (lf 999880487445331988) (lf 81605370723245044522893318)) (node (lf 1071961176664227982) (lf 1116994971498381370) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832771277) (lf 8265006138411358617658) (lf 14832771277) (lf 14832771277)) (node (lf 6778593321) (lf 8781289765007005958152) (lf 6778593321) (lf 6778593321))) (node (node (lf 84122774184073) (lf 3178845) (lf 8707745992987516633114) (lf 84122774184073)) (node (lf 2023591) (lf 1144031962425442390) (lf 2023591) (lf 2023591)) (node (lf 14832803989) (lf 990866690986631176) (lf 14832803989) (lf 14832803989)) (node (lf 8657936465) (lf 8191291192222633558024) (lf 8657936465) (lf 8657936465))) (node (node (lf 10671579279) (lf 1144021517937393688) (lf 14764703792) (lf 10671579279)) (node (lf 106115557187757) (lf 9297915703657241051164) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555817045) (lf 10335182874) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 1152998479011119116) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221601413) (lf 70926620958785) (lf 8707745986390446866446) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1116987274916986924) (lf 8707863109667572662340) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9298167911833444024360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 1071964475467087940) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403111059) (lf 3424565) (lf 8191246162823429537812) (lf 10403111059)) (node (lf 417811) (lf 1035935129564659776) (lf 417811) (lf 417811)) (node (lf 5302181903) (lf 9298276011418640646208) (lf 5302181903) (lf 5302181903)) (node (lf 1126030764565946594) (lf 6936669400828223897608) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 120407060603027) (lf 3482023) (lf 8707863086577828479002) (lf 120407060603027)) (node (lf 16711622837) (lf 1135032463510175844) (lf 16711622837) (lf 16711622837)) (node (lf 14430134471) (lf 990890333708189708) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 7674485122781442850828) (lf 2007219) (lf 2007219))) (node (node (lf 1843359) (lf 963877533110681628) (lf 129755526299716) (lf 1843359)) (node (lf 9298023808194401697964) (lf 7084387479601361141788) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139103053717661) (lf 1071941381696372762) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 9445624755439914237964) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13356032135) (lf 1157564758855778496) (lf 9445795893325266255886) (lf 13356032135)) (node (lf 1417261) (lf 1144021519413788718) (lf 9445795924111591833670) (lf 1417261)) (node (lf 5436416069) (lf 7379562415175108132908) (lf 5436416069) (lf 5436416069)) (node (lf 1062975421309026468) (lf 1071971072536854608) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 117110136283283) (lf 3375425) (lf 738675004505620506) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 1035937874786959432) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223433) (lf 9371972920119112007752) (lf 6510223433) (lf 6510223433)) (node (lf 1067481769849749676) (lf 107761266884616) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 51131384569877) (lf 3375485) (lf 936838887815643172) (lf 51131384569877)) (node (lf 855787295844221082) (lf 9297861658262689251352) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101239497) (lf 936826795805245454) (lf 15101239497) (lf 15101239497)) (node (lf 8389566549) (lf 7231817308207136849932) (lf 8389566549) (lf 8389566549))) (node (node (lf 15235080355) (lf 864777999202385950) (lf 140752387571806) (lf 15235080355)) (node (lf 12953575599) (lf 8265105201110486532124) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 974896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 666610813397794830) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138823) (lf 141304358887615) (lf 7305649321597894688782) (lf 1138823)) (node (lf 125906229436579) (lf 878304193193394216) (lf 1062963868517138480) (lf 125906229436579)) (node (lf 17248559293) (lf 9371846796239801221150) (lf 17248559293) (lf 17248559293)) (node (lf 123710025212113) (lf 135802974158896) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1206980094170578948) (lf 3293453) (lf 9932505108) (lf 1206980094170578948)) (node (lf 1062952877763625100) (lf 864793392365174842) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679499) (lf 7379562419573154644020) (lf 1679499) (lf 1679499)) (node (lf 8121016421) (lf 8707493781512778776584) (lf 8121016421) (lf 8121016421))) (node (node (lf 14429708439) (lf 3211601) (lf 936833390257504282) (lf 14429708439)) (node (lf 1515699) (lf 1144030862913814612) (lf 1515699) (lf 1515699)) (node (lf 64327135043605) (lf 738665109102297096) (lf 64327135043605) (lf 64327135043605)) (node (lf 909421) (lf 8117450172732132589576) (lf 909421) (lf 909421))) (node (node (lf 121508719730837) (lf 954870333587488792) (lf 9445669804630327558180) (lf 121508719730837)) (node (lf 68723839311917) (lf 9371657643955939688476) (lf 68723839311917) (lf 68723839311917)) (node (lf 6376087579) (lf 936830094340128788) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 122055186694156) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409392645) (lf 70927023808577) (lf 990869989521489934) (lf 1409392645)) (node (lf 1368103) (lf 1144021519011135528) (lf 8707755023276515573828) (lf 1368103)) (node (lf 125908377215173) (lf 8265042157312772997160) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843409) (lf 1112519962461585468) (lf 1843409) (lf 1843409))) (node (node (lf 1171593) (lf 3195163) (lf 7305757411287486660628) (lf 1171593)) (node (lf 35737416622121) (lf 1144016569262653498) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758931085) (lf 9298167921729048674362) (lf 13758931085) (lf 13758931085)) (node (lf 8120770601) (lf 81372987424776) (lf 8120770601) (lf 8120770601))) (node (node (lf 12416393365) (lf 3342685) (lf 8117459189826991996954) (lf 12416393365)) (node (lf 3825639465) (lf 1035951072684589152) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206597) (lf 806225706555179020) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056817) (lf 8191345235418162102280) (lf 1056817) (lf 1056817))) (node (node (lf 14966579351) (lf 878294296783290396) (lf 17180917808) (lf 14966579351)) (node (lf 103916399599773) (lf 7084324429206577840156) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 846775146571595802) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 7305793435686459179020) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1105927) (lf 141304359002305) (lf 8117459183229922230286) (lf 1105927)) (node (lf 26940786647049) (lf 1144021519279570988) (lf 9445795923012080205892) (lf 26940786647049)) (node (lf 8486466157489772093634) (lf 9150620980841263448104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6778560549) (lf 936857579513495603) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3408183) (lf 8191291198819703324692) (lf 1220629)) (node (lf 1466515) (lf 1135014321366990912) (lf 1466515) (lf 1466515)) (node (lf 14027448519) (lf 8486457146985404858440) (lf 14027448519) (lf 14027448519)) (node (lf 68726792478765) (lf 8117261021547782684680) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 8043618172539944263818) (lf 3539315) (lf 11006246948) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 1117019164512288870) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 1112519959240359948) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419))) (node (node (lf 1843357) (lf 1026927927893983260) (lf 120959567364166) (lf 1843357)) (node (lf 9298023808193998979228) (lf 7822284264148849655836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298167940976811278492) (lf 12013830180) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672121417788) (lf 8781587004781436207116) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740061028098481635332) (lf 3227907) (lf 7231817312605183361044) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 900818890849321012) (lf 9445723872015111913552) (lf 33538393350157)) (node (lf 114912455614661) (lf 9371810775139363586092) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1062971569863491678) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 8191093043734633545754) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 1135017066589290568) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 122054918258696) (lf 1957999) (lf 1957999))) (node (node (lf 12684861595) (lf 3539325) (lf 1071946878650023972) (lf 12684861595)) (node (lf 1126004372998078618) (lf 9297933715856727310360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14295834777) (lf 693635709898276884) (lf 14295834777) (lf 14295834777)) (node (lf 112434676557187076642734132) (lf 8191048000041778364428) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 55528088969251) (lf 963877533244899358) (lf 990895278289027120) (lf 55528088969251)) (node (lf 12819325087) (lf 9371954881531346681884) (lf 12819325087) (lf 12819325087)) (node (lf 123710025097375) (lf 13154803780) (lf 123710025097375) (lf 123710025097375)) (node (lf 139104664395965) (lf 8191020979543525720078) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 155653) (lf 9445872513899808129212) (lf 84671925010446) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1035914785042776094) (lf 999906875724562480) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 6641602572536254922782) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 16577593424) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 11342651529) (lf 3514795) (lf 8707556838504631844884) (lf 11342651529)) (node (lf 59926403915789) (lf 1008913530995081268) (lf 9445804936808404729936) (lf 59926403915789)) (node (lf 14027399365) (lf 8265096202707324796972) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 1153052358504087662) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080579607) (lf 3293509) (lf 103364428267546) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 963886881576763476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 9372081032898448162936) (lf 14295916691) (lf 14295916691)) (node (lf 8523735087) (lf 891787497708060680) (lf 8523735087) (lf 8523735087))) (node (node (lf 103914386186381) (lf 3539327) (lf 8191237164420267802660) (lf 103914386186381)) (node (lf 68723839311931) (lf 7822284261949826400280) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711753881) (lf 81367283400724) (lf 16711753881) (lf 16711753881)) (node (lf 16980549861) (lf 738667307924226060) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 9445881521099734106334) (lf 107761669537806) (lf 1335435)) (node (lf 125905424130181) (lf 963877533915988008) (lf 1062971565098647600) (lf 125905424130181)) (node (lf 1614019) (lf 7379472340983537303592) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 122052099334192) (lf 1843423) (lf 1843423))) (node (node (lf 11611119757) (lf 3326223) (lf 129752305074196) (lf 11611119757)) (node (lf 131403384938639) (lf 954870335869190202) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 8265042163909842763828) (lf 1794243) (lf 1794243)) (node (lf 843817) (lf 78074452492296) (lf 843817) (lf 843817))) (node (node (lf 31337759285257) (lf 3391829) (lf 7231970438291049119770) (lf 31337759285257)) (node (lf 1564851) (lf 1026938375871692886) (lf 1564851) (lf 1564851)) (node (lf 14295916741) (lf 846751500763291656) (lf 14295916741) (lf 14295916741)) (node (lf 909361) (lf 7674737322161552801800) (lf 909361) (lf 909361))) (node (node (lf 34636696870927) (lf 1026927927625547800) (lf 9445732855025110859812) (lf 34636696870927)) (node (lf 68723570745373) (lf 7379454319987958022172) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070931) (lf 1062930883168067604) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 882782497342357516) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4630814725) (lf 70926889590881) (lf 7305757407988951777294) (lf 4630814725)) (node (lf 11745435815) (lf 878307491996762156) (lf 8707800059272789360708) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 9371846801737359360040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 1112503470323793988) (lf 15772475619) (lf 15772475619))) (node (node (lf 114358739894408) (lf 3195173) (lf 8117450179329202356244) (lf 114358739894408)) (node (lf 4362477613) (lf 954870336271843392) (lf 4362477613) (lf 4362477613)) (node (lf 1695823) (lf 9371846814931498893376) (lf 1695823) (lf 1695823)) (node (lf 8255299691) (lf 7674512142180183867400) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253513) (lf 3440993) (lf 8707800036183045177370) (lf 1253513)) (node (lf 8120705081) (lf 1144037459983581280) (lf 8120705081) (lf 8120705081)) (node (lf 1761367) (lf 16577036300) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 9445732839631948070920) (lf 958515) (lf 958515))) (node (node (lf 122608365592719) (lf 878304192388087836) (lf 122058407919676) (lf 122608365592719)) (node (lf 106115557073053) (lf 6862999529118679597084) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839492374438441811996) (lf 936833390257528858) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 8781532961585907662860) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 141304224751809) (lf 8191291195521168441358) (lf 10134560903)) (node (lf 92919941079177) (lf 963865987097739310) (lf 8781587036667273412678) (lf 92919941079177)) (node (lf 1646665) (lf 7084360466799689891884) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 1153057307581481030) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46732801187861) (lf 3359035) (lf 8781641052375011262484) (lf 46732801187861)) (node (lf 33538661720085) (lf 963880280748900424) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714439) (lf 8412724213885960978504) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639781) (lf 6936714436824497684488) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 33537051025429) (lf 3408249) (lf 120957285662756) (lf 33537051025429)) (node (lf 67624059232283) (lf 1144050654123114616) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711868629) (lf 12013649934) (lf 16711868629) (lf 16711868629)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 1843393) (lf 1135014318951071772) (lf 129756331606096) (lf 1843393)) (node (lf 8523358271) (lf 8265042150715703230492) (lf 8523358271) (lf 8523358271)) (node (lf 53332690034719) (lf 936847139790258212) (lf 53332690034719) (lf 53332690034719)) (node (lf 139105067180253) (lf 9445723834631716569100) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 286739) (lf 70927023726687) (lf 7305604285601620901902) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1134993976845107230) (lf 936857579513495600) (lf 88255274414894044026257412)) (node (lf 11806492703664705601592) (lf 9297933719155262193694) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332690051153) (lf 15972810803) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 106507) (lf 3211529) (lf 7231862348601457147924) (lf 106507)) (node (lf 130303739076749) (lf 1035935128759353396) (lf 9445795936206219739228) (lf 130303739076749)) (node (lf 745551) (lf 9150593961442522431532) (lf 745551) (lf 745551)) (node (lf 131407143297191) (lf 76974940848136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268893331) (lf 3227975) (lf 120956614574106) (lf 10268893331)) (node (lf 466995) (lf 1026937276360065108) (lf 466995) (lf 466995)) (node (lf 8043744303020015894674) (lf 806221308240166920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 1062924286098276360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684861589) (lf 774702708119928856) (lf 7674737337554715590692) (lf 12684861589)) (node (lf 33539064438813) (lf 8412616101106624823320) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117010369560772760) (lf 1112492471986126868) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16443547829) (lf 9445471633052583362572) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597603) (lf 2105473) (lf 122055320911886) (lf 1597603)) (node (lf 125906229436549) (lf 1026927928699289640) (lf 8781532987974186729532) (lf 125906229436549)) (node (lf 1613893) (lf 8486313014205142695976) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 135805524607024) (lf 15101305041) (lf 15101305041))) (node (node (lf 9961593097067773902854) (lf 3277077) (lf 891794094777827348) (lf 9961593097067773902854)) (node (lf 130853629116558) (lf 1026922978950807610) (lf 130853629116558) (lf 130853629116558)) (node (lf 1925259) (lf 8265105214304626065460) (lf 1925259) (lf 1925259)) (node (lf 827465) (lf 7674485120582419595272) (lf 827465) (lf 827465))) (node (node (lf 1261038683667218440) (lf 3424599) (lf 7305793443383040573466) (lf 1261038683667218440)) (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 117112149942421) (lf 936823494652878856) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056877) (lf 8781541966586139164680) (lf 1056877) (lf 1056877))) (node (node (lf 10551960982613777399830) (lf 1116999920173121560) (lf 13153894448) (lf 10551960982613777399830)) (node (lf 95509714816837451367415836) (lf 8412471988117571960860) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846119067) (lf 1153019920830693396) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 999876089398820876) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 13221568645) (lf 70926889394241) (lf 7674728318260832927758) (lf 13221568645)) (node (lf 11745419399) (lf 1026915282369413164) (lf 8707854102468317904964) (lf 11745419399)) (node (lf 98531217821735768226848834) (lf 8265105207707556298792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 1112511166905303108) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3309873) (lf 9445615752638705991700) (lf 10134659219)) (node (lf 434227) (lf 1008913531800387648) (lf 434227) (lf 434227)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (node (lf 16846266603) (lf 9445399573259522048008) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590831888008332066826) (lf 3539307) (lf 8707854079378573721626) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1117018061242564708) (lf 12953526453) (lf 12953526453)) (node (lf 12618104419007622332438) (lf 1112496869495832588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 639588116121894924) (lf 2056437) (lf 2056437))) (node (node (lf 1302681) (lf 900827138327379996) (lf 108864805060676) (lf 1302681)) (node (lf 139100905971869) (lf 8412526031313100505116) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103322218709) (lf 999883785980239898) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889607261) (lf 8191246158425383026700) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 11208351879) (lf 1157564759124410560) (lf 8707854072781503954958) (lf 11208351879)) (node (lf 92919873962120) (lf 1116988374428614702) (lf 9445723866517553774662) (lf 92919873962120)) (node (lf 5436416071) (lf 9371756731943835041836) (lf 5436416071) (lf 5436416071)) (node (lf 134705543946405) (lf 999913472794427443) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 99516071190675) (lf 3309885) (lf 8781713109969049321492) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 1008916280780783688) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040714383) (lf 9371954905720602493000) (lf 16040714383) (lf 16040714383)) (node (lf 139104127393965) (lf 8707601867903835865096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51131384569883) (lf 3539321) (lf 140748495257636) (lf 51131384569883)) (node (lf 138001528627387) (lf 6346382606463792283672) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711868617) (lf 1112497969141694478) (lf 16711868617) (lf 16711868617)) (node (lf 8121131093) (lf 9445399575458545303564) (lf 8121131093) (lf 8121131093))) (node (node (lf 10699552943005363372067) (lf 878297595452440606) (lf 130856648556636) (lf 10699552943005363372067)) (node (lf 8523341871) (lf 9298059818845317169180) (lf 8523341871) (lf 8523341871)) (node (lf 52232909938719) (lf 1153057305299779620) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224719069) (lf 9445804899425009385484) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204357) (lf 141304358985951) (lf 9445426598155821203470) (lf 1204357)) (node (lf 125905424130211) (lf 878296496611885096) (lf 1071965570347876400) (lf 125905424130211)) (node (lf 12953575613) (lf 7379562407478526738462) (lf 12953575613) (lf 12953575613)) (node (lf 1585337444088922204) (lf 135802839924784) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 1171595) (lf 3195149) (lf 8707601874500905631764) (lf 1171595)) (node (lf 129753983254668) (lf 1135014320561684532) (lf 129753983254668) (lf 129753983254668)) (node (lf 1679555) (lf 7084387492795500675124) (lf 1679555) (lf 1679555)) (node (lf 1108016365720617126) (lf 7674476113383164837896) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10671546515) (lf 3244363) (lf 846761396367917082) (lf 10671546515)) (node (lf 417815) (lf 1117009268907638868) (lf 417815) (lf 417815)) (node (lf 64327672045637) (lf 666607519627640840) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144045712696787118) (lf 8117414143935113560072) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14832607389) (lf 878307490654584856) (lf 8117504231320823922724) (lf 14832607389)) (node (lf 35738221977629) (lf 6198817663272125448220) (lf 35738221977629) (lf 35738221977629)) (node (lf 6376104027) (lf 1112497969544347668) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 108861046964236) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1409359877) (lf 70927023841345) (lf 882783596853985294) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 1134999474403246120) (lf 7674737355146901635140) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 8486367057400671240232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101305041) (lf 891816085010481203) (lf 15101305041) (lf 15101305041))) (node (node (lf 11745353871) (lf 3490073) (lf 1062930883168043028) (lf 11745353871)) (node (lf 26941189365801) (lf 1116999922454822970) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906513101) (lf 9298023806540972556346) (lf 15906513101) (lf 15906513101)) (node (lf 991305) (lf 9445372551661757775880) (lf 991305) (lf 991305))) (node (node (lf 10268893321) (lf 3195229) (lf 8781532969282489057306) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 1144031966183538774) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443416773) (lf 999873890375589896) (lf 16443416773) (lf 16443416773)) (node (lf 8657936433) (lf 8707800026287440527368) (lf 8657936433) (lf 8657936433))) (node (node (lf 12819095707) (lf 711654512359882780) (lf 14898937904) (lf 12819095707)) (node (lf 139101174472891) (lf 9371702679952213475356) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057749) (lf 84665818284058) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 7231970430594467725324) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074183301) (lf 8657838145) (lf 8781532962685419290638) (lf 11074183301)) (node (lf 1384489) (lf 1116999921515298860) (lf 8781650085962545086532) (lf 1384489)) (node (lf 127007486189767) (lf 9371954888128416448552) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693605) (lf 1112519962998456388) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161207443) (lf 3506485) (lf 8781541973183208931348) (lf 14161207443)) (node (lf 1482931) (lf 1116998270033264704) (lf 1482931) (lf 1482931)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 7231817306008113594376) (lf 1941613) (lf 1941613))) (node (node (lf 120409073901723) (lf 3359091) (lf 8781650062872800903194) (lf 120409073901723)) (node (lf 12953526441) (lf 1144039659006836836) (lf 12953526441) (lf 12953526441)) (node (lf 14967038151) (lf 1112510063635562508) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 8190993956846249820172) (lf 2056439) (lf 2056439))) (node (node (lf 1286297) (lf 1008892087766876188) (lf 130855037943876) (lf 1286297)) (node (lf 9298023808194401697948) (lf 8264979100320919928860) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976811344076) (lf 1153006175592538138) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419804) (lf 8117504218126684389388) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7305658333200028598407) (lf 1157563659344150720) (lf 6051225691885624573972) (lf 7305658333200028598407)) (node (lf 33538393350181) (lf 878304193998700596) (lf 9445804931310846591046) (lf 33538393350181)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099004218327990436) (lf 1071971068510322768) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 99516339658901) (lf 3408193) (lf 7231862351899992031258) (lf 99516339658901)) (node (lf 103916265447589) (lf 1035937878545055816) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256791076936) (lf 9150620998433449492552) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1135037413930401964) (lf 108860778528776) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51131384569869) (lf 3391869) (lf 990882084149395492) (lf 51131384569869)) (node (lf 1126004373065261234) (lf 8264852997332330070040) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711950549) (lf 1062947927880466446) (lf 16711950549) (lf 16711950549)) (node (lf 8389566517) (lf 7305604284502109274124) (lf 8389566517) (lf 8389566517))) (node (node (lf 1017911383462019235) (lf 878307491057238046) (lf 130857722298476) (lf 1017911383462019235)) (node (lf 12953575583) (lf 9371909845535072895004) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195735) (lf 2023472) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224522429) (lf 7231790287708884205582) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1204359) (lf 141304358756543) (lf 7674584203072756809742) (lf 1204359)) (node (lf 99517413531813) (lf 864783496760524840) (lf 1071971067906097200) (lf 99517413531813)) (node (lf 17248559289) (lf 9298167906335885885470) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490653) (lf 114354578415664) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206988890263601156) (lf 3326221) (lf 103364025614356) (lf 1206988890263601156)) (node (lf 1433647) (lf 878307492936286266) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 7822284277342989189172) (lf 1695939) (lf 1695939)) (node (lf 6913040457) (lf 8781280757807751200776) (lf 6913040457) (lf 6913040457))) (node (node (lf 14429642887) (lf 3244369) (lf 990876586591256602) (lf 14429642887)) (node (lf 1564857) (lf 1144030866671910996) (lf 1564857) (lf 1564857)) (node (lf 12544308438262509879364) (lf 806234502379896840) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7449976913) (lf 8191237149027105013768) (lf 7449976913) (lf 7449976913))) (node (node (lf 121508719730829) (lf 963853892469833752) (lf 8707854084876131860516) (lf 121508719730829)) (node (lf 68723839311901) (lf 6346436651858344083484) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967087323) (lf 990873288056397844) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 129751768203276) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483134469) (lf 8658083937) (lf 999877188910448654) (lf 2483134469)) (node (lf 3154452519) (lf 810742500255236140) (lf 8781541999571487998020) (lf 3154452519)) (node (lf 125908377247941) (lf 8412616109902717845544) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105569) (lf 891820483057057843) (lf 2105569) (lf 2105569))) (node (node (lf 1712271) (lf 3244315) (lf 8117414150532183326740) (lf 1712271)) (node (lf 3288719401) (lf 1144021520219095098) (lf 3288719401) (lf 3288719401)) (node (lf 15906611405) (lf 9371954898024021098554) (lf 15906611405) (lf 15906611405)) (node (lf 1925227) (lf 666607514862911496) (lf 1925227) (lf 1925227))) (node (node (lf 1253525) (lf 3162463) (lf 8781541976481743814682) (lf 1253525)) (node (lf 3825639449) (lf 1117015862219309152) (lf 3825639449) (lf 3825639449)) (node (lf 121510330671253) (lf 1112470481216372748) (lf 121510330671253) (lf 121510330671253)) (node (lf 663601) (lf 8707854069482969071624) (lf 663601) (lf 663601))) (node (node (lf 12819095695) (lf 783712106397941788) (lf 107764756545596) (lf 12819095695)) (node (lf 139100906021037) (lf 7379472334386467536924) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492374438441861204) (lf 1112492472388780058) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 7674728317161321299980) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1006706695) (lf 141304358969569) (lf 8191246159524894654478) (lf 1006706695)) (node (lf 3288670245) (lf 878307492130979886) (lf 9445804930211334963268) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9371981909726180720680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162274341) (lf 936857586157355078) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 46730922074131) (lf 3424567) (lf 8781587009179482718228) (lf 46730922074131)) (node (lf 1482805) (lf 1144019867797536832) (lf 1482805) (lf 1482805)) (node (lf 14966989007) (lf 9150539933640156676168) (lf 14966989007) (lf 14966989007)) (node (lf 8389501029) (lf 8707556831907562078216) (lf 8389501029) (lf 8389501029))) (node (node (lf 8043618171440365453450) (lf 3195253) (lf 103365099356196) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 1135033563021803622) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 1153019920293822476) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 666609713886167052) (lf 2056403) (lf 2056403))) (node (node (lf 15101075613) (lf 1035935127148740636) (lf 130855172161606) (lf 15101075613)) (node (lf 1564735) (lf 8412580074508629049372) (lf 1564735) (lf 1564735)) (node (lf 9298154428528259072156) (lf 135800692277284) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792886373586534460) (lf 9445669791436188024844) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 7305604288900155785236) (lf 9740205143286557491204)) (node (lf 59927477755949) (lf 900827139937992756) (lf 8781650092559614853200) (lf 59927477755949)) (node (lf 13490512069) (lf 7822320301741961707564) (lf 13490512069) (lf 13490512069)) (node (lf 7449927779) (lf 1112518865231642718) (lf 7449927779) (lf 7449927779))) (node (node (lf 7822230220957885309074) (lf 3178821) (lf 8707601877799440515098) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 1135017070347386952) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008921229322191048) (lf 9372081013107238862932) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523735147) (lf 129751499767816) (lf 8523735147) (lf 8523735147))) (node (node (lf 14832345243) (lf 3359103) (lf 7305757420083579682852) (lf 14832345243)) (node (lf 1548349) (lf 7084360455804573614104) (lf 1548349) (lf 1548349)) (node (lf 16711852185) (lf 1112473780288176148) (lf 16711852185) (lf 16711852185)) (node (lf 16980582645) (lf 8707556834106585333772) (lf 16980582645) (lf 16980582645))) (node (node (lf 29140078370853) (lf 1008893187278503966) (lf 1062952873400696880) (lf 29140078370853)) (node (lf 17114325179) (lf 9150611967044938924060) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 13288128563) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 8707529813608332689422) (lf 139104127525053) (lf 139104127525053)))))) (node (node (node (node (node (lf 286725) (lf 9335178535360133824700) (lf 693632411162066958) (lf 286725)) (node (lf 88255274414894044227608610) (lf 1035935127282958366) (lf 1062957271447273520) (lf 88255274414894044227608610)) (node (lf 70922862567473) (lf 7084324430306089467934) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371954918371161129118) (lf 14764703795) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 13490135177) (lf 3547567) (lf 8781343814799604269076) (lf 13490135177)) (node (lf 59927477723149) (lf 1026919680415924276) (lf 8707863122861712195676) (lf 59927477723149)) (node (lf 13490495625) (lf 9298113870836938735660) (lf 13490495625) (lf 13490495625)) (node (lf 131407143526599) (lf 1153057310265835630) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5838675991) (lf 3342661) (lf 107762474844186) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 1008922874092453972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 135798813253640) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 936823494652854280) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506572230797) (lf 702645114081869848) (lf 8707745998485074772004) (lf 121506572230797)) (node (lf 33539064504365) (lf 8265006119719660945432) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867253227720) (lf 81371846803476) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549845) (lf 7231862344203410636812) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597579) (lf 9445881521099734106302) (lf 108861181181966) (lf 1597579)) (node (lf 99517413499013) (lf 1008898684836642856) (lf 1071978764487606320) (lf 99517413499013)) (node (lf 1630403) (lf 7822194198753371848744) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 122053777408048) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046286980775231620) (lf 3391763) (lf 130851816718356) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 963872584167505978) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 8486403092794760036404) (lf 1925315) (lf 1925315)) (node (lf 8121016393) (lf 639585917098639368) (lf 8121016393) (lf 8121016393))) (node (node (lf 1261021641035644936) (lf 3539285) (lf 7305757414586021543962) (lf 1261021641035644936)) (node (lf 1466535) (lf 1035945571368353878) (lf 1466535) (lf 1466535)) (node (lf 14295916693) (lf 882803942382665736) (lf 14295916693) (lf 14295916693)) (node (lf 8657952849) (lf 8117459179931387346952) (lf 8657952849) (lf 8657952849))) (node (node (lf 52228882915343) (lf 1035911486507892760) (lf 8781713118765142343716) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 7822176177757792567324) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846151899) (lf 1071955127537877012) (lf 16846151899) (lf 16846151899)) (node (lf 17249018101) (lf 891789696731316236) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 9463472261) (lf 70926889590849) (lf 8117414147233648443406) (lf 9463472261)) (node (lf 15503532199) (lf 900827139401121836) (lf 8781587035567761784900) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 990899676335603763) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 3227941) (lf 8191237155624174780436) (lf 1204243)) (node (lf 4362477609) (lf 963875882702389312) (lf 4362477609) (lf 4362477609)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 13355992209000642732130) (lf 8117233999950018412552) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1515673) (lf 3514795) (lf 8781587012478017601562) (lf 1515673)) (node (lf 3825541145) (lf 1144037463741677664) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470535) (lf 135799081664524) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007667) (lf 9445795890026731372552) (lf 1007667) (lf 1007667))) (node (node (lf 8191210140077751713934) (lf 864776899690758172) (lf 129754989428796) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 7084360458003596869660) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218715) (lf 936847139119169562) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 9445615748240659480588) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208302727) (lf 141304224555201) (lf 8707800029585975410702) (lf 11208302727)) (node (lf 101716168319113) (lf 1026916381881040942) (lf 8191345269503022563398) (lf 101716168319113)) (node (lf 44535120453701) (lf 7822230229749414133804) (lf 44535120453701) (lf 44535120453701)) (node (lf 134706081079493) (lf 990906273405468723) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 9445723839029763080212) (lf 83417800140907063963435012)) (node (lf 64325524299797) (lf 963880284506996808) (lf 64325524299797) (lf 64325524299797)) (node (lf 13893165199) (lf 8486511190180933402696) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590605) (lf 7231862342004387381256) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 51129237069845) (lf 3424633) (lf 122056797306916) (lf 51129237069845)) (node (lf 11585104751533025091634) (lf 1144050657881211000) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14430150809) (lf 1112492471583473678) (lf 14430150809) (lf 14430150809)) (node (lf 9224480056518695862450) (lf 8117234002149041668108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1008911880251736216) (lf 1144000076588236828) (lf 130855843250256) (lf 1008911880251736216)) (node (lf 4228341791) (lf 8412616103305648078876) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701911) (lf 1062939679261089828) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180221) (lf 8707863078881247084556) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634747966) (lf 7674539167076483022862) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 1135014319085289502) (lf 990900775847247920) (lf 88255274414894044227608580)) (node (lf 11806492703664705601584) (lf 9371720695450234617886) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 70925010329693) (lf 15972884590) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 122891) (lf 3227913) (lf 7674584206371291693076) (lf 122891)) (node (lf 130304812884109) (lf 1116991672963498036) (lf 9445804943405474496604) (lf 130304812884109)) (node (lf 876635) (lf 9298167914032467279916) (lf 876635) (lf 876635)) (node (lf 1108016365720846534) (lf 630578717843881992) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10671562903) (lf 3342663) (lf 129752707727386) (lf 10671562903)) (node (lf 516153) (lf 1035944471856726100) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 806222407751811080) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983758) (lf 1071931485487235080) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14832345237) (lf 810731505138958360) (lf 8117459195324550135844) (lf 14832345237)) (node (lf 68723570860077) (lf 8486403077401597247512) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867253129368) (lf 882803943187972116) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16443416757) (lf 9395634188) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7158066364012550996100) (lf 70927023841401) (lf 129751902421006) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1035935127954047016) (lf 8117459208518689669180) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 7379535391378320605224) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821469) (lf 135805658841136) (lf 17248821469) (lf 17248821469))) (node (node (lf 9961593105863866925062) (lf 3375385) (lf 936830091722620948) (lf 9961593105863866925062)) (node (lf 130854635823246) (lf 1026927929907249210) (lf 130854635823246) (lf 130854635823246)) (node (lf 8634058124478226382986) (lf 9298167918430513791028) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 827433) (lf 8117206978352254140424) (lf 827433) (lf 827433))) (node (node (lf 1261038683667202056) (lf 3490135) (lf 7674728324857902694426) (lf 1261038683667202056)) (node (lf 2023615) (lf 1135024763170685014) (lf 2023615) (lf 2023615)) (node (lf 14832804037) (lf 936847137911209992) (lf 14832804037) (lf 14832804037)) (node (lf 893009) (lf 9445624753240890982408) (lf 893009) (lf 893009))) (node (node (lf 10551960982613777367054) (lf 1134990678310223896) (lf 13288128560) (lf 10551960982613777367054)) (node (lf 95509714830349899516968988) (lf 8486258964412544385052) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9224371956933029675162) (lf 1153057304226037780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1062926485121531916) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 8658034785) (lf 8117450176030667472910) (lf 10000375941)) (node (lf 15503581351) (lf 1026927928967725100) (lf 8781641078763290329156) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 8486466136592473571368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806341) (lf 1062957276212330564) (lf 6778806341) (lf 6778806341))) (node (node (lf 10403094675) (lf 3375413) (lf 7674737328758622568468) (lf 10403094675)) (node (lf 483379) (lf 1026926277485690944) (lf 483379) (lf 483379)) (node (lf 6375989319) (lf 9298167925027583557696) (lf 6375989319) (lf 6375989319)) (node (lf 16040943843) (lf 84671522357256) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957988797898440714) (lf 3309933) (lf 8781641055673546145818) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 1117018065000661092) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856248573974) (lf 936847138179645452) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007267) (lf 7231763265011608305676) (lf 2007267) (lf 2007267))) (node (node (lf 12953313433) (lf 954848892238331932) (lf 114362363281476) (lf 12953313433)) (node (lf 139100905906333) (lf 9150395794262824747036) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218701) (lf 1062947928685772826) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492573) (lf 8707754992490189996044) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355835527) (lf 9482770506747171569856) (lf 8781641049076476379150) (lf 13355835527)) (node (lf 101166412513416) (lf 1116999921649516590) (lf 8781650087062056714310) (lf 101166412513416)) (node (lf 44535120453641) (lf 7084387488397454164012) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820260036) (lf 999913478498795600) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 99516339626131) (lf 3326269) (lf 9445804903823055896596) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 1026930675532202056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125265038) (lf 8486529204579442917448) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930598604) (lf 9127198728) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 33537050976269) (lf 3187075) (lf 882795691481890852) (lf 33537050976269)) (node (lf 138001394393243) (lf 7084252369413516525592) (lf 138001394393243) (lf 138001394393243)) (node (lf 14430052505) (lf 936826793187762190) (lf 14430052505) (lf 14430052505)) (node (lf 8121131061) (lf 693631311650439180) (lf 8121131061) (lf 8121131061))) (node (node (lf 11208532131) (lf 810734803673841694) (lf 140752253354076) (lf 11208532131)) (node (lf 8523341855) (lf 9371846795140289593372) (lf 8523341855) (lf 8523341855)) (node (lf 69825364418591) (lf 417840) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719037) (lf 5682263785514463297550) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1335429) (lf 141304358985919) (lf 738668407435853838) (lf 1335429)) (node (lf 99517413499043) (lf 878297596123529256) (lf 990906273405468720) (lf 99517413499043)) (node (lf 17248559295) (lf 8265006123018195828766) (lf 17248559295) (lf 17248559295)) (node (lf 1585337444088922192) (lf 108856349188144) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 1269899) (lf 3244301) (lf 8781388850795878055956) (lf 1269899)) (node (lf 129754989961356) (lf 1144013270727770164) (lf 129754989961356) (lf 129754989961356)) (node (lf 1794253) (lf 8264979113515059462196) (lf 1794253) (lf 1794253)) (node (lf 9076870067985174806694) (lf 8117197971152999383048) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429642899) (lf 3342667) (lf 882790193923751962) (lf 14429642899)) (node (lf 516119) (lf 1135023663659057236) (lf 516119) (lf 516119)) (node (lf 51132995510293) (lf 1112470480947937288) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712428351662) (lf 7305793433487435923464) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 103914386137229) (lf 900803497686532120) (lf 8191291207615796346916) (lf 103914386137229)) (node (lf 68723839311925) (lf 7895918118056491204636) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241869907) (lf 936830091722645524) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 114358605185036) (lf 974951) (lf 974951)))) (node (node (node (lf 2483101701) (lf 8658083961) (lf 891790796242944014) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1135014319756378152) (lf 8117459212916736180292) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9371810772940340330536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821469) (lf 990895278289027123) (lf 17248821469) (lf 17248821469))) (node (node (lf 7600842271574514024582) (lf 3522841) (lf 1071938082557001748) (lf 7600842271574514024582)) (node (lf 35737416622125) (lf 1135009370007896122) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 9371846811632964010042) (lf 14832738501) (lf 14832738501)) (node (lf 991273) (lf 5682263782215928414216) (lf 991273) (lf 991273))) (node (node (lf 1253527) (lf 3277149) (lf 9445615755937240875034) (lf 1253527)) (node (lf 1515577) (lf 1026943869671735392) (lf 1515577) (lf 1515577)) (node (lf 14295802005) (lf 1153019920025387016) (lf 14295802005) (lf 14295802005)) (node (lf 7315529777) (lf 8781587002582412951560) (lf 7315529777) (lf 7315529777))) (node (node (lf 14966579355) (lf 878288799225069596) (lf 15838576688) (lf 14966579355)) (node (lf 103916399665325) (lf 6641602571436743295004) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555767837) (lf 98416625844250) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 7305757406889440149516) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221666949) (lf 141304359002361) (lf 9445615749340171108366) (lf 13221666949)) (node (lf 22542605918217) (lf 1135001673426501676) (lf 9445732872617296904260) (lf 22542605918217)) (node (lf 127008023060679) (lf 8486529186987256873000) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1153029268759904324) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161240211) (lf 3522869) (lf 9445624759837960749076) (lf 14161240211)) (node (lf 1532083) (lf 1116999922857476160) (lf 1532083) (lf 1532083)) (node (lf 6375989263) (lf 9372081002112122585152) (lf 6375989263) (lf 6375989263)) (node (lf 68726792478821) (lf 7305604282303086018568) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6862900449933387776138) (lf 3391859) (lf 9445732849527552720922) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 1144039662764933220) (lf 12953526425) (lf 12953526425)) (node (lf 14967038103) (lf 1112511163147206668) (lf 14967038103) (lf 14967038103)) (node (lf 2023651) (lf 8781289767206029213708) (lf 2023651) (lf 2023651))) (node (node (lf 12953297049) (lf 1008913529384468508) (lf 140750642741316) (lf 12953297049)) (node (lf 9298023808194401632412) (lf 9297996768450533867548) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265136760400524181660) (lf 1153057304628690970) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658419772) (lf 8191291194421656813580) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1122313) (lf 3162371) (lf 693635709696950292) (lf 1122313)) (node (lf 26941055082509) (lf 864790093830291508) (lf 8191345275000580702288) (lf 26941055082509)) (node (lf 4899512329) (lf 8265006130714777223212) (lf 4899512329) (lf 4899512329)) (node (lf 9003074083391570215076) (lf 1112519963803762768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117110136348821) (lf 3440961) (lf 7305649328194964455450) (lf 117110136348821)) (node (lf 103916265447573) (lf 1117002668079775816) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448521) (lf 9371981927318366765128) (lf 14027448521) (lf 14027448521)) (node (lf 9298226494919463764140) (lf 114358336749576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537361557) (lf 3416479) (lf 999889283538354212) (lf 10537361557)) (node (lf 9224227824150620029082) (lf 7379454317788934766616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101239449) (lf 1071955127135223822) (lf 15101239449) (lf 15101239449)) (node (lf 7852564565) (lf 7674539165976971395084) (lf 7852564565) (lf 7852564565))) (node (node (lf 1351717) (lf 900827138461597726) (lf 140753327095916) (lf 1351717)) (node (lf 17114341567) (lf 9150593952646429409308) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862875) (lf 12616958003) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527069) (lf 7305577264003856629774) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1335431) (lf 140204578824415) (lf 8707601871202370748430) (lf 1335431)) (node (lf 95119098552453) (lf 878307491728326696) (lf 999920069864292400) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 6641602578033813061672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321437) (lf 135803645329456) (lf 15101321437) (lf 15101321437))) (node (node (lf 1206988891270258698) (lf 3162383) (lf 108861583835156) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 900822189384204346) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794255) (lf 8265006135112823734324) (lf 1794255) (lf 1794255)) (node (lf 6913040425) (lf 9445363544462503018504) (lf 6913040425) (lf 6913040425))) (node (node (lf 7895918115861830975622) (lf 3260753) (lf 999883785980215322) (lf 7895918115861830975622)) (node (lf 1515687) (lf 1008923973604081750) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879316) (lf 9127223304) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7449976881) (lf 8707745983091911983112) (lf 7449976881) (lf 7449976881))) (node (node (lf 8117414155484147122316) (lf 1008889888743620632) (lf 8781641061171104284708) (lf 8117414155484147122316)) (node (lf 33538661785629) (lf 6641584557038233780252) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853203) (lf 990890334245060628) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 130851279847436) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630618117) (lf 8658083905) (lf 1062927584633159694) (lf 4630618117)) (node (lf 6912548903) (lf 878300894926897196) (lf 9445624786226239815748) (lf 6912548903)) (node (lf 8412670172896167502018) (lf 8486403086197690269736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821457) (lf 891820490371940420) (lf 17248821457) (lf 17248821457))) (node (node (lf 1155209) (lf 3359007) (lf 8781496937186935144468) (lf 1155209)) (node (lf 4362477615) (lf 900825487919087680) (lf 4362477615) (lf 4362477615)) (node (lf 14832738445) (lf 7822320312737077985344) (lf 14832738445) (lf 14832738445)) (node (lf 7449976939) (lf 6936642379230459625480) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094446217) (lf 3211615) (lf 9445624763136495632410) (lf 101715094446217)) (node (lf 8120639541) (lf 1117015865977405536) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206549) (lf 1112473779751305228) (lf 134705007206549) (lf 134705007206549)) (node (lf 8657707057) (lf 8781641045777941495816) (lf 8657707057) (lf 8657707057))) (node (node (lf 14966579343) (lf 810733704162213916) (lf 108864268189756) (lf 14966579343)) (node (lf 106115557138605) (lf 8264916049926136627228) (lf 106115557138605) (lf 106115557138605)) (node (lf 12839366271999406669852) (lf 882803943590625306) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 8117450174931155845132) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4764803079) (lf 141304358969537) (lf 8707754993589701623822) (lf 4764803079)) (node (lf 31338833158153) (lf 900827139535339566) (lf 8117504250012521594950) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 9372080988917983051816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 64328208785445) (lf 936857582130823238) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 29139004497941) (lf 3473719) (lf 9445669795834234535956) (lf 29139004497941)) (node (lf 33538930286629) (lf 1144021520621748288) (lf 33538930286629) (lf 33538930286629)) (node (lf 16040730831) (lf 9298113886230101524552) (lf 16040730831) (lf 16040730831)) (node (lf 7315693613) (lf 9445426594857286320136) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043618172539877081226) (lf 3309941) (lf 107763145932836) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 1144040762276560998) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 806229005224329230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 6936642381429482881036) (lf 2056371) (lf 2056371))) (node (node (lf 1581209) (lf 1116978478823964700) (lf 140750776959046) (lf 1581209)) (node (lf 4362592315) (lf 9150449837458353291292) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976408625308) (lf 882803944261713956) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768237) (lf 8191345237617185357836) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 9740205152082650513412) (lf 3326211) (lf 7674539170375017906196) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 954870335466537012) (lf 9445732879214366670928) (lf 59926672416781)) (node (lf 110514274869385) (lf 8265042159511796252716) (lf 110514274869385) (lf 110514274869385)) (node (lf 6913024071) (lf 1112519964743286878) (lf 6913024071) (lf 6913024071))) (node (node (lf 7822230218758660702340) (lf 3195205) (lf 8781388854094412939290) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 1144024265844047944) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 9298276029010826690656) (lf 5839167571) (lf 5839167571)) (node (lf 7449960495) (lf 130851011411976) (lf 7449960495) (lf 7449960495))) (node (node (lf 86322065875085) (lf 3383707) (lf 8707709969688055742500) (lf 86322065875085)) (node (lf 35738222026805) (lf 7379508360984463310872) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950537) (lf 738671706172063764) (lf 16711950537) (lf 16711950537)) (node (lf 16712114405) (lf 8781343810401557757964) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528357437477) (lf 1008913529518686238) (lf 891820483057057840) (lf 55528357437477)) (node (lf 12819226783) (lf 9150620974244193681436) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 13959299123) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131228) (lf 8781316789903305113614) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 155655) (lf 9445872510601273245884) (lf 6936669404126758780942) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1116979578335592478) (lf 1071964470836232240) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 7895981169550786134046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9371954918370892693662) (lf 14765416540) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 13490266249) (lf 3383707) (lf 9445426601454356086804) (lf 13490266249)) (node (lf 103915460010125) (lf 1026927929504596020) (lf 8781650099156684619868) (lf 103915460010125)) (node (lf 14027399305) (lf 8265105209906579554348) (lf 14027399305) (lf 14027399305)) (node (lf 131407143526567) (lf 5460866824533992112136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5838725143) (lf 3162439) (lf 108861986488346) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 1008922877850550356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 135802974158899) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 990866690986606600) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 121508719730843) (lf 878287699444989976) (lf 8781532974780047196196) (lf 121508719730843)) (node (lf 33539064504349) (lf 9298023787849274884120) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008923978503880856) (lf 135799618535444) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549813) (lf 7305649320498383061004) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 9445881521099733975230) (lf 114358739402766) (lf 1335443)) (node (lf 125906229502117) (lf 1008913530189774888) (lf 1071986461069115440) (lf 125906229502117)) (node (lf 1728707) (lf 8486276985408123666472) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 129749620252720) (lf 15101321425) (lf 15101321425))) (node (node (lf 1171471) (lf 3195157) (lf 140747421515796) (lf 1171471)) (node (lf 104465350049934) (lf 1008908580441292858) (lf 104465350049934) (lf 104465350049934)) (node (lf 1925339) (lf 9298059832039456702516) (lf 1925339) (lf 1925339)) (node (lf 6912811049) (lf 6936615357632695353352) (lf 6912811049) (lf 6912811049))) (node (node (lf 1261038683667218452) (lf 3359063) (lf 8117414153830718210074) (lf 1261038683667218452)) (node (lf 1466519) (lf 1035945575126450262) (lf 1466519) (lf 1466519)) (node (lf 121510330785989) (lf 1112496869227397128) (lf 121510330785989) (lf 121510330785989)) (node (lf 8657952817) (lf 8191246156226359771144) (lf 8657952817) (lf 8657952817))) (node (node (lf 52228882882575) (lf 1035935126880305176) (lf 9445795905419894161444) (lf 52228882882575)) (node (lf 95509714830349899919687724) (lf 7895963154052764991516) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14967070875) (lf 1112519959777230868) (lf 14967070875) (lf 14967070875)) (node (lf 16712114361) (lf 936825693676109836) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 10000343173) (lf 8658067553) (lf 8781496933888400261134) (lf 10000343173)) (node (lf 11745419427) (lf 954870334929666092) (lf 9445669822222513602628) (lf 11745419427)) (node (lf 1630279) (lf 8486457129393218813992) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 990899682174271556) (lf 15772442787) (lf 15772442787))) (node (node (lf 1812111379) (lf 3309861) (lf 8707745989688981749780) (lf 1812111379)) (node (lf 11215908654132681343016) (lf 963877535526600768) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376005711) (lf 9298113881832055013440) (lf 6376005711) (lf 6376005711)) (node (lf 16040960235) (lf 8191020976244990836744) (lf 16040960235) (lf 16040960235))) (node (node (lf 32437673631771) (lf 3539297) (lf 9445669799132769419290) (lf 32437673631771)) (node (lf 8120639529) (lf 1035953267949748324) (lf 8120639529) (lf 8120639529)) (node (lf 52232641372183) (lf 1112492471449255948) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 9445804897225986129928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302685) (lf 878307490923020316) (lf 130854501072956) (lf 1302685)) (node (lf 103915996946589) (lf 7379508363183486566428) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053766869) (lf 1112503467505221658) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 7674737324360576057356) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13355786375) (lf 141303956119745) (lf 8781587005880947834894) (lf 13355786375)) (node (lf 828755251310133384) (lf 1026927929101942830) (lf 8707854103567829532742) (lf 828755251310133384)) (node (lf 4899528773) (lf 8264952087519248678956) (lf 4899528773) (lf 4899528773)) (node (lf 134706081079461) (lf 990906279244038224) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 83418980732527781374738436) (lf 3440955) (lf 8781650059574266019860) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 1008916274136809483) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040845519) (lf 9150593976835685220424) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 7305649318299359805448) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537051025421) (lf 3449251) (lf 129753378816036) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 1144052853146370172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101255881) (lf 882803942785318926) (lf 15101255881) (lf 15101255881)) (node (lf 2007157) (lf 8191020978444014092300) (lf 2007157) (lf 2007157))) (node (node (lf 2617548835) (lf 1144021518205829148) (lf 140751448047696) (lf 2617548835)) (node (lf 8523341883) (lf 8486403079600620503068) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001951) (lf 1112518861339328548) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067049149) (lf 8781650055176219508748) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634616894) (lf 8117261024846317568014) (lf 1106053)) (node (lf 95119098552483) (lf 1144001176099864606) (lf 999907975236206640) (lf 95119098552483)) (node (lf 11806492703664705568816) (lf 7379508364282998194206) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010329681) (lf 17180917811) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 221195) (lf 3326217) (lf 8117306064141126238228) (lf 221195)) (node (lf 103365704188044) (lf 1116999922052169780) (lf 8781713150650979549278) (lf 103365704188044)) (node (lf 12175328519692063621130) (lf 9371954890327439704108) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1108016365720846502) (lf 7231754255613330292744) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10268893319) (lf 3162443) (lf 130852219371546) (lf 10268893319)) (node (lf 466967) (lf 1035944475614822484) (lf 466967) (lf 466967)) (node (lf 51132995625029) (lf 666607515064238088) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144045712696983726) (lf 7231970428395444469768) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12684861581) (lf 878300893584719896) (lf 8707755005684329529380) (lf 12684861581)) (node (lf 68723570860061) (lf 9371846792941266337816) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117015867118911640) (lf 1112496870032703508) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9298276040562678857908) (lf 103363488743436) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1089541) (lf 8658083965) (lf 130851414065166) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1116985075893731368) (lf 8781541995173441486908) (lf 8412526040113757855906)) (node (lf 11953940565910847266882) (lf 7379562412976084877352) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1843421) (lf 882808893070671932) (lf 1843421) (lf 1843421))) (node (node (lf 9961593105864873598986) (lf 3408153) (lf 990873288056373268) (lf 9961593105864873598986)) (node (lf 1071961176664227982) (lf 1035935129162006586) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432133) (lf 9371954894725486215220) (lf 14027432133) (lf 14027432133)) (node (lf 8121000009) (lf 8707502788712033533960) (lf 8121000009) (lf 8121000009))) (node (node (lf 10268893333) (lf 3539287) (lf 8117450182627737239578) (lf 10268893333)) (node (lf 1368215) (lf 1135024766928781398) (lf 1368215) (lf 1368215)) (node (lf 16443482325) (lf 1112503466297262088) (lf 16443482325) (lf 16443482325)) (node (lf 892977) (lf 8117504215927661133832) (lf 892977) (lf 892977))) (node (node (lf 10671579287) (lf 1135014318682636312) (lf 13959299120) (lf 10671579287)) (node (lf 106115557187765) (lf 9150341751067296202780) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810525) (lf 738675004706947098) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1071933684510490636) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074117765) (lf 8658034753) (lf 8191237152325639897102) (lf 11074117765)) (node (lf 15503515783) (lf 1035935128222482476) (lf 9445723865418042146884) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 8486511172588747358248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 1071964470836232243) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161191059) (lf 3391797) (lf 8117459186528457113620) (lf 14161191059)) (node (lf 417827) (lf 1026927930309902400) (lf 417827) (lf 417827)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (node (lf 16846282987) (lf 693629112627183624) (lf 16846282987) (lf 16846282987))) (node (node (lf 102814874558611) (lf 3285391) (lf 9445723842328297963546) (lf 102814874558611)) (node (lf 12416622745) (lf 1135032459752079460) (lf 12416622745) (lf 12416622745)) (node (lf 14967038163) (lf 1112503466565697548) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 7305550241306580729868) (lf 2007251) (lf 2007251))) (node (node (lf 1581215) (lf 954870333855924252) (lf 120959433146436) (lf 1581215)) (node (lf 7084401006900703232156) (lf 9297969746852769595420) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139103322218653) (lf 1112518860668239898) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 8781541968785162420236) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13355901063) (lf 1157564759124213952) (lf 9445723835731228196878) (lf 13355901063)) (node (lf 101166412497032) (lf 1135014320159031342) (lf 8781713137456840015942) (lf 101166412497032)) (node (lf 4899528713) (lf 9297996777246626889772) (lf 4899528713) (lf 4899528713)) (node (lf 1099008066820260004) (lf 1062963873282097232) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 117108525670547) (lf 3350935) (lf 90170288537626) (lf 117108525670547)) (node (lf 93091568007182266614972436) (lf 1026930679290298440) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 9150611991234194735176) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 103363220307976) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 51129237020685) (lf 3219847) (lf 891802890870849572) (lf 51129237020685)) (node (lf 138001528610971) (lf 7379400274593406222360) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711868569) (lf 936847138313863182) (lf 16711868569) (lf 16711868569)) (node (lf 8389566565) (lf 6936669403027247153164) (lf 8389566565) (lf 8389566565))) (node (node (lf 15235063971) (lf 878300893987373086) (lf 130856782774366) (lf 15235063971)) (node (lf 12953575611) (lf 9298113862040845713436) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664186958) (lf 1466416) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 81373390077966) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597573) (lf 141304358887647) (lf 6936714440123032567822) (lf 1597573)) (node (lf 125905692565667) (lf 878300894658461736) (lf 999913472794427440) (lf 125905692565667)) (node (lf 12953559225) (lf 9298023791147809767454) (lf 12953559225) (lf 12953559225)) (node (lf 15101321437) (lf 108859637678128) (lf 15101321437) (lf 15101321437))) (node (node (lf 1155085) (lf 3260685) (lf 9445471637450629873684) (lf 1155085)) (node (lf 1062952877763625100) (lf 1144021519816441908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925325) (lf 9297996781644673400884) (lf 1925325) (lf 1925325)) (node (lf 843877) (lf 8190984947447971807240) (lf 843877) (lf 843877))) (node (node (lf 10671546503) (lf 3178833) (lf 891797393312710682) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 1135023667417153620) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 64327672045589) (lf 693629112828510216) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372022478413690945710) (lf 7674728314962298044424) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506572181645) (lf 900827138058944536) (lf 8781587017975575740452) (lf 121506572181645)) (node (lf 35738221912093) (lf 8264852999531353325596) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241869851) (lf 936847138716516372) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 120955675049996) (lf 974935) (lf 974935)))) (node (node (node (lf 4630585349) (lf 70927023808609) (lf 936826793187737614) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 1144006673658003496) (lf 8191246189211708604484) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 7822320299542938452008) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17248821457) (lf 1112510066856788028) (lf 17248821457) (lf 17248821457))) (node (node (lf 1171597) (lf 3162395) (lf 7231970434992514236436) (lf 1171597)) (node (lf 3288719405) (lf 1135014320964337722) (lf 3288719405) (lf 3288719405)) (node (lf 15906480325) (lf 8265105217603160948794) (lf 15906480325) (lf 15906480325)) (node (lf 598057) (lf 6051198663690790535176) (lf 598057) (lf 598057))) (node (node (lf 10268876937) (lf 3293533) (lf 7674737332057157451802) (lf 10268876937)) (node (lf 4362543157) (lf 1026943873429831776) (lf 4362543157) (lf 4362543157)) (node (lf 16443416725) (lf 1153057303420731400) (lf 16443416725) (lf 16443416725)) (node (lf 1056849) (lf 9445669789237164769288) (lf 1056849) (lf 1056849))) (node (node (lf 10671546511) (lf 756690508633669660) (lf 15972810800) (lf 10671546511)) (node (lf 139100906021045) (lf 6862963500321660567580) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 846761396367941658) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 8117414146134136815628) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221798021) (lf 141304359002337) (lf 7674737325460087685134) (lf 13221798021)) (node (lf 2751782921) (lf 1135014320024813612) (lf 8781713136357328388164) (lf 2751782921)) (node (lf 127007083520135) (lf 9150611973642008690728) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 1153057307447263300) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 8117504222524730900500) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1135012668542779456) (lf 1466531) (lf 1466531)) (node (lf 7449731087) (lf 8265096218100487585864) (lf 7449731087) (lf 7449731087)) (node (lf 59930565189677) (lf 7674539163777948139528) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 8043492070650799079562) (lf 3424627) (lf 9445795899922336022554) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 1117019160754192486) (lf 16711688377) (lf 16711688377)) (node (lf 14430036119) (lf 1071955127001006092) (lf 14430036119) (lf 14430036119)) (node (lf 2023603) (lf 9445372553860781031436) (lf 2023603) (lf 2023603))) (node (node (lf 1581213) (lf 1026906486276390940) (lf 114362497499206) (lf 1581213)) (node (lf 9298010295745849426076) (lf 7379562406379015110684) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298167940976811344028) (lf 11006271524) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 8707800028486463782924) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 6936669407425293664276) (lf 40134926082057)) (node (lf 59926672416805) (lf 878307492533633076) (lf 8781641085360360095824) (lf 59926672416805)) (node (lf 5436416009) (lf 9298023798844391161900) (lf 5436416009) (lf 5436416009)) (node (lf 1099008066820014244) (lf 1153035862406725683) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 7674584209669826576410) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 1117002671837872200) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206735) (lf 9298276015816687157320) (lf 15101206735) (lf 15101206735)) (node (lf 1135037413527748780) (lf 120955406614536) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10537361549) (lf 3441021) (lf 1062939679261065252) (lf 10537361549)) (node (lf 1126003273486450842) (lf 8264916047727113371672) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711852233) (lf 1153057303823384590) (lf 16711852233) (lf 16711852233)) (node (lf 7852433461) (lf 8117261023746805940236) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139809902627) (lf 954870333990141982) (lf 140753461313646) (lf 29139809902627)) (node (lf 12819325103) (lf 9298167905236374257692) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862863) (lf 12617932860) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527037) (lf 7674512145478718750734) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597575) (lf 140204578824383) (lf 9529851918) (lf 1597575)) (node (lf 125905692598437) (lf 900827139132686376) (lf 1062970465587003440) (lf 125905692598437)) (node (lf 565315) (lf 6862963506918730334248) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 120952453488688) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887652997285959254020) (lf 3211535) (lf 114359142055956) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 900827140340645946) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925327) (lf 9298023803242437673012) (lf 1925327) (lf 1925327)) (node (lf 991335) (lf 5460875831733246869512) (lf 991335) (lf 991335))) (node (node (lf 1253401) (lf 3342673) (lf 1062934181702926362) (lf 1253401)) (node (lf 1515671) (lf 1008923977362178134) (lf 1515671) (lf 1515671)) (node (lf 12544308434414017740820) (lf 12013600776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1056879) (lf 8781532959386884407304) (lf 1056879) (lf 1056879))) (node (node (lf 1302559) (lf 1008913529116033048) (lf 9445723847825856102436) (lf 1302559)) (node (lf 68723570810925) (lf 6862945485923151052828) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846135515) (lf 1112510064172433428) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 140746884644876) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2483200005) (lf 70927023611969) (lf 1071934784022118414) (lf 2483200005)) (node (lf 6912598055) (lf 878304193461829676) (lf 8117504248913009967172) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 9150485872852442087464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 1112497972765573188) (lf 6913040483) (lf 6913040483))) (node (node (lf 1712269) (lf 3440927) (lf 7305793440084505690132) (lf 1712269)) (node (lf 35737416605737) (lf 900827140743299136) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480269) (lf 8265042170506912530496) (lf 15906480269) (lf 15906480269)) (node (lf 7315742819) (lf 7231790284410349322248) (lf 7315742819) (lf 7315742819))) (node (node (lf 10268876937) (lf 3318163) (lf 8117504225823265783834) (lf 10268876937)) (node (lf 4362543145) (lf 1135030260728823904) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 1112479277309526028) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007733) (lf 9445723832432693313544) (lf 1007733) (lf 1007733))) (node (node (lf 14966841503) (lf 878300893853155356) (lf 114361826410556) (lf 14966841503)) (node (lf 106115557138589) (lf 9150359765465805717532) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839492374438441861148) (lf 1112496870435356698) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 8191237151226128269324) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4764852231) (lf 141304358772929) (lf 9445624756539425865742) (lf 4764852231)) (node (lf 2751766537) (lf 954858787842981934) (lf 8191291226307494019142) (lf 2751766537)) (node (lf 8486466154191170060422) (lf 7379481350381815316524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497681093) (lf 990900775847247923) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 46731190542357) (lf 3506487) (lf 8191345242015231868948) (lf 46731190542357)) (node (lf 31339638464533) (lf 954873081494143048) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448463) (lf 9371900862525073948744) (lf 14027448463) (lf 14027448463)) (node (lf 8389500973) (lf 90169080578056) (lf 8389500973) (lf 8389500973))) (node (node (lf 1286173) (lf 3252619) (lf 108862657576996) (lf 1286173)) (node (lf 9150449853405299277976) (lf 1135043454868357240) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101255893) (lf 1112473779885522958) (lf 15101255893) (lf 15101255893)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 1843353) (lf 1116999920441557020) (lf 120960238452816) (lf 1843353)) (node (lf 4362592303) (lf 9298023790048298139676) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 891802890870874148) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 8707854071681992327180) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 9740205152083657170950) (lf 3416479) (lf 8117261028144852451348) (lf 9740205152083657170950)) (node (lf 33538124849165) (lf 963869285632622644) (lf 8781713142954398154832) (lf 33538124849165)) (node (lf 14027399367) (lf 8486403088396713525292) (lf 14027399367) (lf 14027399367)) (node (lf 7449927751) (lf 1153057309192093790) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 9445471640749164757018) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 1144024269602144328) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 9372063005305799114848) (lf 14430150867) (lf 14430150867)) (node (lf 8523735143) (lf 140746616209416) (lf 8523735143) (lf 8523735143))) (node (node (lf 103914386186389) (lf 3408255) (lf 7674728330355460833316) (lf 103914386186389)) (node (lf 35738222026797) (lf 9150395792063801491480) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101141145) (lf 9932529684) (lf 15101141145) (lf 15101141145)) (node (lf 16712114389) (lf 9445426597056309575692) (lf 16712114389) (lf 16712114389))) (node (node (lf 55528894308389) (lf 1026907585788018718) (lf 936856480001851440) (lf 55528894308389)) (node (lf 17114325167) (lf 9298275991627431346204) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 13960110160) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345131196) (lf 9445399576558056931342) (lf 9445872513900345131196) (lf 9445872513900345131196)))))))
set_option maxRecDepth 524288 in
private def p39795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x297e35688531669262e1ab8a2f14be15cc35b898a94c719043484a5f855a150c00c801106ba02242c38093012218e406149f191e627b64ba88ce934b1f04413499b847a08ec5868a5f0d261c2c41e8b18931b0ce4165825f04ae4afc17742b1910e235c18b42ad8f3228bc2508499004a008400c8011055a1eac1ae8351056215cc2b4857d01fa10fc5808a7f1336116c57180891107038499c42b18f320ab43d58357056215ac44142b18f320ab43d582b106ba0d5c5178019002202244c68563110526363cc87ab06a20d7418f831b0932025404980250042004407e8587087e26345408b05133a2ba4070810300ee3afc4d289fa931b1e643d5835d0b0e0d441ab831f0636025404989f114ea263441f8103152a4c644f649f180221264012843f00421e643d5835106ba03f41ab831f0636025404988531582264455e80e1020601dc53189f0934b26940e24a63838a3afc4d2c553266d265658a884b15810ab6517877d0f020ab453f8a850ad61ac453c42ad80461e04008877d04661dfc3bd8a2f095212640108019134a15ac2b4856f0112174c07e82ad132a280e58486b115bd26564ca81ff13422d3c57680e10b6601dc7624995940626843588994940703848478eb70b6601dc57c49a58ef628bc59689a5108e2c724d2c77d164207fc3bf8b0100461e040088233004200642c0857d01fa266c0448ae301c201dc75b42b186ae0ac42b1857311072b144298b1c8563220c1ab82b116022b042b488531609220e1a8835714ea29fc2b4885315010ac6010801106a20d7407e8357145e00643bb82b1154a0384441856b0ad20224689807713172af44298ae891070b2c19a8ac51106280a33bc8cf10fe22bc09342b186ae0c7418d8a2f0126262c4d28ac5140619dc11d8a6305621c2c41e8b30934b28bc1ab856b134a1adc55e49a5802200641ae856b011215a4517898b154a0384010835101fa0c7c18e831b0f32128404a8093004a2bc43ac869125da07144298ae9265227ea4c5c98b004200441a8835d01fa0c7c18d809501262a740e289a495e30c6c18c809506f215a455280e10eee0cd45788b25107a2d0a592c2cb107e2ae4441c12706fa22cc176888311a52bc618d8319002200641ae856b011215a41a887a70f3228bc01188270a9e1d94320823310a60ab2552c35d06ae26444cd85691467214c4ce498b847a262c33b8a3314070c6c18c8095154a0de43e087bb166220cc59649a5803200444d28b25140603842b5808915e24ca603b9328953b0084008835106ba03f424c802500322a744d28b2501c215ac2a98089087e2bc499cc0771d7e4cde2338ec0953b08f44c5867714660c6c18c84a90942025455283790f82188c2ff4a3386360c6404a856b0ad21a9c5748a9d107e0de43e08afc93170d5c562856b0d4e2af233bc77705960d743d38357066a1264012801107ba0df418b88d7110e233417682eb01c207d40fd81ff1336262c4d0856b0ad210fc98986e70ced28be5198a2ea57b049c18b92bd115928de458896711e928ce3cc9337144a188c99c8a1b06ae1eac3a5877b25e228cc4178a36a6731e64424883d146628dc3bd87b50f560c6c41353378f32214c4238a1b14660d5c99ac77b0f554cb69968826a6671d741995331804200642aa81b902394cbe3da8764a65b12a425081cd0c014cae3c58306a65302540498e9f1d8e069475a532782860222156c49900220094220899d160a2cd45408ae9085a07fc1565325a64a214c4238ad6a64b2b244248b3ea6472b4c4298b3aa6430474199531f8892434a98ec88311654c6e5af930115614c662fe81c4a54f0b54953531785aa1e6c3e0876486070b4c181430785a60c1a98ac5630c014c4e4ce89ad10962642988c13f01114c3e048930da2b246d41418f8ca6170a148d44365859a0d92953c7c1254d4c264258b5ea60f024c048814301854c164be8926a6071ed441242ad80ee3b92155c2ab06520ab2455c94f1155201e2d081569007201c3a58802a6030b543dd8376a5ff1e0c40292fd8eb219ba97dc2d506e14be63c28804a5ef103c18b92bd11e119c6338874d0ced4bd60c6853b0ba94bce3c4866ca5e3217c1fa8826a5df0d6413652ed8aa6116a47fc95f11fd4bae1a9826d065210722a6c7970a994a7e028929ea5d3259c46d445d884a1172137cb63167620fc569426b84d60c7413752e78c4e181a972c24d0c821a3a963c46f258d4b8e20f8651006e10ca43dc09b112a21ec47f8432a5c316fc96fc89725bb253c49a52db8a021d9296cc03504be01f296bc6c709594b5609b80f6a5a7240c463c93f118d4b462d18764a59f1b1c37852cd853e02b2965c5a709594ac601d92b10137022c04d52c98086096423492c780ba01f2056c08d01594b16021825b0cb2081a494c5490e8e24a4961c97512a9241e4b68906a583230c4b7888aa57f0c5c46692bd92fa235a95dc05f01594ae644892b792da2272099c13306654ad64b688b6a56722e44b7889ea563081c957c895118b257c46252ad8b661dc43eb52ab89fa1522954c79d048a0cca953c3fb06f14a961fd87c106e94a8e27580b4a543084c111802ca53f12e4220529d849a1a5294dc6970d5a316294cc2450d1d04462ae81110b1d4a5e12284550d214a5619b837d08114a4e107821d00592dfe19b834116fd) (ReplayFast.packedGroup 6 0x233e4cd8128839b233c0f181cc94370b4c1e0834b0f0e0c120e6c1cd109e286c0e6883515b52a263ce8a62943707344678a890c461ed43cd92f10d6a213c50d4a8995120734420884f15ad2a6604a8a9585aa1f041bc4a8983c6233a528c0e30b6a051c83f4a2f91ea25964b38964944b28945a1882d167d2896421883716cd281e3c18800933b20d45a1499ba63a25a2184c2d30611233e0e6884d119d263604a82d51339262e3da87fe919f1ad4512487f909a213c56442e985a60d2c18242ad93da258a137c26f167e2114564426f9086214456b41cd945e0ab40e68a8d13160ba40e9862f167626a413780e11622174443f426f8c5e2cec137887f96be212c0eb8ad284df26a40c9862f06720b2c04a80910ba24c04588858915621ddc1378a070206049c457887f119e0bb4177838503ea07fc5288b4b0dce0a5a174c98b145e0ab40e68a8d067212a424c89dd151218bc2ea85d9133626a406e8a9505d2233c43f88af024e04b40828077131a2ca254aca8d01ba02549808ab1070e426a4cdc98b093212a431785d5055a28bc2bc899a95130084008853101fd262e4c582ad145e073454481dd2645262e1568a2f039a2a244c589dd03ae4c8a4c6c56115e909be0e4826e931726a4546833902be03744c582e9119e21fc4578127020a040c5948a07039e09be137840113190ba61bd833905960ba417681fb0ee629445af83c526452a265468339059607644ee81df135203744c5837b151222bc43f88cf05d20bb40fa81fb03fe1d9c3b98a5116962d7c37392fd0ff92a26096812700ee041457a85671651262e4ee8a8d012a262c1d083872635262e4ee8a8d012a02440108011135203dc06e8f5d125f41dc0b490ba839b0ab404a8091039a2774497898b033a0f2c1df8b5f15a6212c0ec8b3a931724bc15681cd13ba262c16984a9093218bc0c985d30f0e0c141a59322925f0ab40e689dd031a0ab40e689dd031607640eb892e95031e1c400492f96762b4c137884b16be1e1c3da8800924f24bc20388b1910a23da0e6c98b004200440af81cd110f04ec07c41cd82be262c2548499039a0ace31785d4839b0ab45408af513162c4451781cd0b6a2cec2bf856713522ca41a280df020a049c45688b1110e220449388f5056507361568a8115ea262c5888a89135215fc2b68a95039a4c8a54acb29167612a425080950122281c30085e721be45240b08fdc9513037c85042b3868a16d42dc8b3b16be159c31181e303a21e1c5948ad3140e1e5c08283e1255617b45b1879b0f6a2004413837b07920ffc2038a51056629aa540c6b7145d29e631585d494eb19043364a33946e04aa501c967116126761f783709317262c51782ad0ae2266e35b8af4931b025404981192631262e1568b3b0f1a0b4c423883b26462d7c5b1834b07821ed41828531100119de06c8126855b19dc1568a2f13161f2c5408799131a1eac1ab885314e926363bd88471521262e3e585430942009400c857d08b629e43538a8911061ac454248838f321df4531831d0f551f2e3cc878106a21eaa33bc2ad0a861e6451784a109320094010801900220b6c4c587ab0efa1dfc22286770b0215f407e808908b6280c35689a111062bb233bc02305b600443cc898b0f561df4119877f0ef61d9c51782ad0f9619dc4238b148cef28bc156879913161eac3b3877d0ef61dfc01182db002208cc3e586770e9626344238b4e931b126425485d30a861e64358898d0b062be44188afd07ea4cb24c6c1ff06720b6c010801101fa263442389ac931b0b2c3cb810501c20bbc84788cd0c1a221c54a47cb893212a42e980250022111419c82db05961e5c0108b05166a2cfc27e81ff0d622ba42c180fd133a0384177908f211623343e5864d12a519de19c82cb131a19dc5828b35167e07fc1ca82eb119e21fc45786b115d2160c9898105132b03840934677931a0ce44258995169e07fc33b93130b061ac457c467785960414070867705dd26464ba88ae931b126425485d3004a004422282db00422b045648acd15ae07fc2d99181085a2af42c180fd26260384847498b945e0ce416d82ad0f2e1e64010801106320c6c1ab87a706ba262c2be857701fa266c5198ac1159226443bb80e1020a2a8454c898d15b62a943da88270bbe4aac4938887115a049a552cac1159212a424c85d315ae16cc850498d8f2e0f9c4c64aa1812a0de43dd87c115ae20c456d4a338a86009401084a90a160c6c18c8797146604144298b050eee0384552875915422a9c3dd9317167e20cc5a14aa18eee1e5c5504aa5812a0de45538aa187ba26324a9c88712a61d1a54ac9272555297e98288ac93370ab42a18025131615dc2be835d06ae28bc19c87990942006452f8461152a28cc18e831b06320ce41658797012a04145528b051336265441f812b163222b43da888706f2235c55083dd062d2a9608282cb0f2e025427e877701c204a445688af110e21fc49388cf12464aac176851d06f60df430692fb154d2a563cb8ac11592264427e877701c2041409488ad115e221c43f892712464aac306851c94bf262c2bb857d06ba1e9c1ab831d145e0ce416d82cb055a1e6454a8a5f15822644566877701c204140ff812905de2a764f688ae952b008c0088a630c8211ec339866d045a1b9c9924a7f863a0c6c41287590d1d)) (q (ReplayFast.packedGroup 6 0x257c45448b7916e25b447d492b92ce24aa9adc24305514d6616a8372935b166c4d653578c5a17629aac4ad26a71b3c3668764a6a306f46da534f801e007414a8230a69b108c02584850881134e4c8926309a6497a4c8c4c9098e49b2491c9911245262e2cd9325131618129a5c02909594d2608f80f89b6b18a46da5347904218129a2c8170e254d0e4da81cf138d20163bd8804a5eb12d497a53418f760dca99fc4290ec94cf630685bea6770b6c10653398a7603e299bc353083923a64a788e8913723bc44d53358a5a1752499c96f12654cb6130807ca653166c30253258b36205c30d8604a6471e143ff531b812a4c660668806a62700c404d5309892a124495fc79f0f3617fa955c3250ec21a3a8fcc79b0f5229fa847c03100f93e860e9858e9b6b205c3024b67809602223f6c7e10fda1d925afc06708fa117259fc2a70e2d2cee3d4858c965b09341544b1582762be629a80f895a704ec29a80cd00aa03e255ac41508360cca553c49309322a6616c82d700592a4612c8202944b1e943b24a0f8f521622465c93f1195282e01e8af88377015425a853b087d06de0db81bb0665253649f894c8c0f12e405246038c0e127430149fb893e129c30049a58f360fec4d248278f36209a4f2c3bb0f761ffa4f0c04b090a110a4eec35b04d927363d78793105e1c0c40649c185a603cc1a7830486e30b541b849bd90d615cc43749bb80f6227644e896d111109be569826f26122cea4d9c31f063607124d6c61d0bb1245648a848e931b23f448c4985807a25a604d88d789e6226c477891e916718bc2ec437187f20dc23d5c4a9093202440f181d70bb21eac45988d712d205ac0b48fa092d33ea40b391f891af025404892aa91671eac4c681cf03ba075c0f1809313c226144d989c102060b341f289ad2372105420d89bd10ba27743c8876906921e8c4b0896912fa251446b88b3062e04ac11c8075054e26ec11d826d136d26f64d989d30952128430289e50bd246ca4d6c9e110564afc8478357117d1eae24c81e30952075c2ec81dd0022008420c841723721eac4e989e1153226144ee8ac90efe1e0407c89cd137a16cc07090ae8f571eac20c91b90826105c24c81e30952075c2ec81cf03ba02542508a0f0f3627ec8d885b50c1a16dc58a89ad14162ad40a38db5223a4cc430083330ac608e45968b5e93f702544fd9313154d283e3d58419237212640f184a903ae17640e781dd012a02440088021144a2a4450789fb16762a9c0a38f6d223605bc83a8ab98f9603da507c095106216dc5078ab9028e446a548c1e3094212a40e78605012a2cfc5058ab516ce051c2f4911c8f5710648dc8413082e12640f184a903ae17640e781dd012a0044250802105aa23541bc83af0c0a28943a9874b01ee4c643d58b3f13c226b4548860d01ba42c23d5d1b9211e16dc3d58b3aa6330254048809320723ea488d921d215e06940b089b2a627051c88052f181364ba644a807d111b257c44652bf95322772955d1131eda05cc88d5181854e093438649279056249a84dc9f105d9423e4e9883113c941e63bf8ad686cf0b340a38366a0ef0b341b34eb791e225ee4be897a9a2727c42044ad384de2b4a5b1c599034a052a5a1cadf01352cc644f88fd92de23f2594c14b16234ad44484af995f2026257ec5310ba92be62188adf913623bc4824adb9216257c4504abd89de030a47bc8f711f225e2468c96711a12ac607082ec91c725f44714a8d84860a9c18d826894d70ff41534a6382d241e2473c095076e4c02440c8d106ca2204473499d848a1a42443c0210022221a493c99d03c6249a4d4c3f11661249e493899d039a2c04569883515b626a43c186a9159926a63da879b13520c6c311882693532c0456989a90d662af24d4c6230ae2009401084a90ace142c3da879b095612644138b4315f1249e4ce81cd09520094010884f15be1e6c3da88d515fa2ac41ee8a630ae215fc2b38b1113522ca42858341020a1e5c27e8623104e2be419483ff14d62d8c15e874d0f0e1a44546844706fa249c2a54b638f361ed42558499104e2be418d8b4386460ca43b286410c5e1ed44008d130ff9298e3cd8afd0f6a12ac24c8b43048a18bc311882706360c8c5b188010ffa298c689c6f1051209a2531c4a1004a00643208a630eca154422d4b6395ea1e0c3558b4a96af0f343784b4395ea1a845ab4af98f6a1e6c25584a115f12b7e41e884f039a2c045b1499d839a2674580887e933b07341a9899d0f062b2456f835309561284049802500321e6c3da83f5104e4c0c5988711048a298c976848104d92cc612182a695d321344ee499d95d207341e280110782008c11a8353133a09a2562c7992669267625584a106520cc412182450e224c0c4ce933515892cb616683e5028e1e441a4810303552c962a98600963b050c0f24b198a421d92586c02100222b02582c18d0ba92ba60e68ae916031e6457ec35b26692be64138aa115e30ffc3884ae9839a21fc1a98ae9167620ec45f8b6295d3073443f8353117e267243fc87f26452b8e194831b04d92b7e4ce8ac495af1e641ad87aa95931e643d54ac5967620ec5b14ac1827603da4cec84d133922fe1fa841c835706ac18b92e9117d2a960b88f769533274c42189e091ab0fec54c4885910a2352176c2cb05d92a863cd87b51045) (q (ReplayFast.packedGroup 6 0x506e0189414a8332154400536f899e4dbaa0bc535088950569be809ea79f135c9e75413883e0174234887d120a10c2a08c26108ea01f49d88430a81f13a4302540d8d961b24a05c5230a661d92a04c597029904ce0a08132a80f226c04c53fb8cb2119c9fd5405920e23eaa01c5570239500632c847508654ffe01e846927224ff60fe8432a7f710cc33f88fb120e113a9fcc4b70cca1bd43c28444a7c3012c29a93e0a7ef24244498098a7eb1e1440053f3920e22229f3d3e727d94fc623d929ea7df205c2ff53ed818e05940a541178226045c01653eba56e02aa9f4c0c702951b863e486e0a743014425e93a08db31e242a046d58daa170236bc51500821b6436b85c1126a4ee29f3c8b727714f9647d859711b14b2e27392caa7c70a6c05653e1890a10fa9efc03f041a03a4325850d08894f76033802ca7b7154c22c53d9a76210ca9ebc0f90f16089c9eac34f06054f4e2348430a7a324c42de53cf80b64b329e6c6ab0d5a01f29e5c17526a14f263118600a78f19e4228c54308a14f162c98914a78707b4016452b8a561d929e0c16f0072027a9dfc05508894ef60ba8b628cd7198c3358764a777169c4ab53b98a2a10da9dbc77d0c8219ba9d9c05327654e762cb9371818e05329b7c67f089d4d460668156a68f00c404c53458a86180a9a0c4b500aa14ec222532580b602aa98cc27d26254bb6097813906654b9e271845aa52b016c0564db589ca01b405a4b63819a03e2594c59d0b3e198c3b24a7f8c0a282e3e083fb26b1264614f92ba931706944a58007015525f601380f692eb016c4488973a56e02b24b7c2d526dd25b6273898a92cf022c505487b807a21ea088c79f0221257e01c8b28914f107c453495d883e4e724adc4eb26e12566273934492af139c6da495589d64d424a8c4e7268d252e0478b6292931e6c53f480f89c24bb23d1c4db25cd10c620f8430886b107c21a4437883e10da217c41f085d10ce20f84328a931e5c2a447918f221e8a2a5c7970a951e4e3c9880e901b1e4c4064451884211420a4c08f02910536047814c88971084225444f8842113a0a5c08f029502be04680ae85e30b2c17842eb85960baa177c2cb05dd02c604680b081570234055444d884211324a2c3dd252902660458098813b022c04e409f8116027a49fc175263123e616a934089a7134c262899091df139c99248b591f222d246fc96711bd22964b388a490fb23bc43e48ed91de23b2451c8ef1145243e4b7890e91b725bc46d400d92de0032461c96f118524b64a2892c83d725440f5493b92ea2552064c9750191244e4ba897291cb25d447248c992fa232245ec97d11791de649f877891d724fc475487992be21e2485c95f121523664b688d890eb25b443a491192da24ea3bcc95d0ef1243e4ad87788e8f25643a348df92ae1d1a362c94b0d8923764a486c4891f244c24748db9222123a46cc90f091d0c5e46f83169183237418b48a591b60c5a43bc8d9062d07ae46081ea81932294064400d90ee003243ec87d001921e643c800c90eb21d400652bb89a2023495d5331809611024f0c42313c1181e0488606939b0fac4e6499d8f3a2672981c79b26054b9609a9330900f025440352e38f3a4b920acc09502b1055604a815482b702540ad415d812a0572955c47525c51186212846088b3109422c52a381264a8a05ac0930169208e3cd882296ff0d0c5bf437985aa0de21bbc2d506ed20a63cd8828904b1e6c4124157812a055a285c4270a15029604880a4887f108c21f40d785b2035a182c2d306091a463ce8690a53b1e7494e46958f3a1a52346c79d0d194a663ce92988d1f1e7434746938f3a1a4a22fc42508bd116e212845a8c9310a4324443d884610f2222c4230889110e21184428883108c22041f385ae07ca94bc79f252d15763cf855c8a73108c29c47578eae4aaa0ddc4230375073641581cca53f108c94f53b58a1a1752594c08b02c2031c594809ea7670ccc09c82f701ed4ec647e888aa75f168499a453980ae12d429c866b08894cd63179334a75b138c256538f8b3e4e3a9d5c2530c9608c299ac4b526694ea630e93a789c22c9298cc09326314e96248849d0ba94e8e25a93a1884614b4222539f809612d4211852d090a10fa9cec03d0506196c43d539b80c60194199539989ce166c30e8600911f23bc44753978506456a9cac7830ffd4e4e21184b50a5a015c21f539180ba423a961c62110e108de18b874725862362117c237002a08ba1aac34b06aa03da9c7c59d0ec9134e26984cd099e49ea470c31711f22382402c86f100a21c245cc96f11714e3601380fca7171cbc8f15389884612bc21f538784c200029c2c88b112725bc4495383843e09aa9c0c42709594dfe13e91c4a6fb224c4b7888b26ed4dee30f84faa6f3108c02b8440a6ef00c49b352a585aa4a924a7cacb15ba20dc56a4935926a253c48053758b3617521b9c2d50b560dca8a4d1491fba05ac7bc514982ce05cc8a4531983624c629b9c7bf104d4dc640c82a50e254dbe9a085d886eb0b541ba536d84f23e6a9b5c261006e4b1a9b4c4ff0ec92bf630b8afca6cf0984963495592aa1d1a9b2c04d02fa033407f5363803a08c2453c03d0ca221ea040c933123101fe4b788a680030204000807ea6c3016c99645278a72149c9a9535f890613ea9aec0e91153) (ReplayFast.packedGroup 6 0x377632886531bb902be05795aba566252aa87c05301f603e4169950eab531acc35b86ab18ad569e9cd8088ab4b569435686b519dd569661f86a91875568e448809aab43157422a858eab3f137427d559d80b64fae9f58890ab37067c30055998316565e20c81e4ab2b05a42cb814aab2705bcac092df0b79564648c88fd2859563e2b1845aab1b225444988ff123210c4279850d0c12175a2eec05f089d175e2eb84950bb9201e0bd8806ab17017c22655898b4e06d4300539da73a03a41c485c0a7db165c9f65587926a1702476c8ed1271561621889350b79560e17a80f6ab0300e40b78098aaff0174226557d82d255ee01e80988dab107c01e851502de02644488895112e236447f92dd0daa10da37bc481011215bc22d46ef8dde125c37b5579849a1a3a4a3c8b5128d4c16082833b024e22b4457930513da15243a082ecaaef169c0ac5575805a2a6412383328f6f1edc3dc84acaae719cc33794b580aa11eca5a557187d62032ab7c00f003a08d2ab6c46509e555ae25e81910ba955a63d99076aacf1dc41a083951561266e3b5812713361e42ab2c83307c6102aab1c3e1081527063c389c0aac3040c4ca4a2f908a0d0c3c88a2f0815557e36386f2aabb1ed4413555b896613ea99ec5932679245604681a50b32245405555598b36555e27384acaaab4e3c3f185d2aaa700ecaa8c283013553f621094fcaa9f100441455278c5a549aaa6c6bb0f921bcaaa5c49f2a9327ec2ff954788022092a76d4ed26a154962cd9524aa8b129c378554382f655062d085d4aa7f129c2ea553d8c364fbaa9dc04d032e029229fc5210a5e51e2295c53f0a5554e60be9350aa6f54ac2794135828a04d419953ef89ce4fbaa9ad3eb111154ce0b485970b7954c60ba81b526a151de37b86f10f6e51daa97c879112954b69f58916923f228c48f54fda6de1af4a7e552b911e247a064c00d019221daa94c8170c055466a8c844eaa471314a9155278fde174aa8fc8f902b951ee262803128f6017444589092a3d54962748600aa47017404c952191222254483888d2a3f113c3519390aa3b165c46d540f837a503aa8dc0390135546634e92c6a6ab10949aa551780360222a8ac22701f5544e3638712aa2323ec9a44915914624529ebc05127ad53e63c594f8aa1f032c199550d8866240c48288c7111e081c004807ca5834b04103550b911e01f2a84d4050865541e00d80fcaa0b23f421955038c821d92a80c5a50b46539a32dc0430cb610daa7fc05f09a202aaa7ec90b091d53ee2ab845aa69300dc218807b0a1a4d22a62c95329892bf62cd819715f94f5e066936527ae181aa7cc2270605538629a94e0a6ab138c9aa549b82b6526c0ab54f780ce1094240880ea59b135c96654f5853e4aec450890b26dd53ce19782a8a9e3154c3478460a9df143421843fb8f820fec41254ed87f2056aa16c041285953ae038868f08b153a62d585a929cf197c3328764a9cb2224483936ea9c714b4a70c47b087d537e124864503e5537630b85d2a99b012c21184b7266210fc32f940d299a502a9e8d2b527a1536e3c1866ea9b30d3c18254d7a8fa027aa6ac42d159d534e15182a5066553462cd94cf8c2e1752a66c5ab0959532e256815b0f864d62a64c59b0ba5531e4458893268d53164b887d4a987026444a888d2931530610c802ca97f097c00054bd8c5a174aa5dc06900d60ccaa5cd479095952de02a94b5896e14d421f54b3803a08caa58d353259552be0298302a91f1094a474b63827e2d8a988c047262152b60988332a95701c419954a9819a529e0238531027e03e2a52c54f0a15528e2339494a94302ac95c80988a7b12ec3fa853d0bb5527e36392cb812a4b2aa4ec5db02b6526e1fc88f8a8c7518c3b2549984be4b1aa4bc05b00f5525601e8651292751f404c5491897e0a2c02780a4a91f1b1c9d6548d95be4ee2a45c275013552260d2895e815f13540d280aea90f025406680f7042200b2a42c0f70f1a03e2a41c4cf0cfe112aa40c03d04ea1964a3fc09b28fb2b7c219547b9126026aa3cc6cb28ef1b243b2547581ee03e43c68302a8e71bcc25687c90b221702a38c0c702c2252aa37c22d0462199c182546d889e0a6c33c8710a6771434216933b01f551ae9c787650d9612b2a34c423096e12b29fdc4cf27f50ace28682b2a8cf135494a546588ea515257cc05515f14de625b9378a87b1354a1e5463819e142aa30c02704614de63349378a8bf113c080cadb257503ee080801301f5517613a945b84b251669899385211d515e00492b0a8ab00c412f94012762423aa24c4bb0cce1984a245453836202d2a28c4b70cbe199421c938f0bb61b8c256544f84ea4c4aa26c5a90ec94e063fa87e3271e4e043b2544b83624f2aa24d38f0bb217543f18b18a5e30964978544787ee23e2a22c275288351049bb53e982c24fa2a21c275259251069c29312a87f05bc28a8966a7ff227c450889311fa22349ff9312962b015458a543d834a02aa9d1c0570cd24e8aa1dc441087e12b432f86650a0216943b248df86b609a246ec8df11b950e6233942ea86f1fa43b25435897650ce3f786eca86312dc23e8669266150be32c8432a85b1454218542b8c7621caa14c891013d509e02b866908895096439887128471ed44145421838e02d2a0fc3fb0f8220a2a0ec6410d1d)))) (q (q (ReplayFast.packedGroup 6 0xdec1e183b9079a1b4c5668aab169e0f743b987b10faa571c1b25551812a44440488f9f22d6292c254849923ea0f1c1e489d702d222cc8f6488183ea45ac52591f506f60a241da8aab2aa22a14b5d89d707860f345668b4f07ba0cdc3b987b111020baa466c8e311995aee04a911101223e7c0af8161161a429aaa8c095222202447cf916b14960f1c17d96baa3eb02447cf91b9012a44448b58a4b2392059c4eb81d7159a55445429683058a28a28b5c4ab093202540488023002209c47cf91112d7e45ac11a91b904f209f48e491f505f65af437a56bf81223e7c13884ab09320a0c37891f4ad7b0f2cb5dd0a702c2275ab53d07502d23d6aaa8c37d2d4d0ed646a8b532d2e2d3c048829505260dec1d883b503ea2b3454283e3066e1dccaa8568f81225a3ab5cc73f06c95ade19b840aaae31ecc1ee80932ae15ad61a1876907061ec4b59c40b11ef23dc3ea56b19162102ab57c8f112f655c6ab8880d14ca1be415556ad8eda0baab55c34b2d531e1c18156a7872a2aacb4b8b4ead4b0a0c8b056a383265a42b50c76d2c4d5a7e0a389d6aae31c0c41e87b32ae15a760488e8aaaa35544175569b90921042b4cc3f70e255676ace9346ad2f02541dd9300ad2b25ec40656939d6e558aaa8c9ed11e6102a51bca370249196e01e955115be196a517c769145d594e2cb965316220272b48c7f30bb14ce6008802126711d063d987928a931d042a454c78062016ca63807cad1f0ef414a568d8c96524a245c48b02955a2e1a88304ad130d443c08302a8db1344a3656878792176ab42c09f11d30eac47488968917122c055568389561264048834d04360a5c181878b0f0e1bb2b40c78d01ea0ba2b3fc7fb0de522fe1ab885d117d59f640d81bf0c0959ee3be8ad6acf3066cb34567784f205cc04e56758076522ab39c7f90ec959be2cd84db2cdd59c6036802cacdf1864302566d8aae1a2c19955ff89aa57fab34c04f2cd159ae3b2935308525562b34c287014925be4b7815a84cf0d6413353db89c24f6ab0dc5532c35599e02f936e810302042df5619a52a08ec02d80ab006201ec08183e92c315996252802caa6b54d403d566386ba2b129b1c00f26c5526601a9498acc3019c22e565f8c821a32a72c05d08de5394963565d91265602b2dc0d1035e055ab2cc2fb0459595e0c5841907b1595613181ed0459594e0b4814aaca3199c3308764ac9f074405a5545892a5512b26c04b0885592e0f693b2ac9313ac03696478d0a1172b22c0371232245c48d88fd120e2234a8c8432ac870764a48534b812a16ac1b6934aac771344b1d564189661fec31981930dea17643338661271d51b602f92b7120e51b4056563f806e11cc218563d807a10c2b1dc907256e017cac580ab0a86566ab1cc4b10c5613eab1bc47500b65152227c05d089d58d613e809aa76b057c9da5633886224d42dd5631a5c610f2a03c5bf280e24e2b17c42508f6203ab16c8ff085d58ae212880eac531fc437755278b36265625d9526825b0cec4ca4125825a0c3c0925627867a1e42a55c06f295552be07d80cd0f020d44a5780f8ac4b12e421f5541830a5502b11c32f04d958864c58890ac3f136426d855cac3b07040ae561b8b3613842ff5619868a4af2b0bc167131558560288444ac27016c2659537aa6e01eab08c13f0b1d04460888584ac070174234807a889b133c226538d80a64e3411a53ad898e583264dc0a305292dee48e84f296db580c5b680df16f5235e46b809896f7037464d4b6d96f62db25c1c42527592dee5bd80e317052f6e03684e508b52f665eb8bd9085a2f6a9a5d34b02b5583e23d843cac1b11cc27954b3801e52ca156c2ad05dd582e25a8444a803010ca00560980a603f4b03c02704655816268958aac072db45e280e117b1580626584f2abff069499255fd82da0262afdc27f013d57e625a843cabef066407d55f58ed61e423fec5cb0f0a1ff2af9c4bd03360292ae2c66b00ae11121cbc397073a0e2c6494c6198c2318c5da837d1771318e6308381070e318a61ed5c5187e1a7c61e55f180b654d403e4c6f85a631bcaf88c69071e2ed2630cbb718c20e4c63655f198de0e241c38bc098df0b541698c6f18c20e845db55df85aa0b4caef4c7798ee32143b98c6498ef1ddc3b88c68821f043c63b8c6906fa31ba087c10f18da0e24631410f87060e54630410b821e042c01655ef8866263427955ed92be365aaf5c03d013557a626580acabcf132c4ddc05b137602b2af2d5cd2b9e3c5aaf1c1932bc31fcc2eb55df832610643f983d293174ad495b84d51315577612d82e3041923161a480e1133522ee46288baabb7016c02f8e90abb34ec49635493807a524aaebc115005957563428460a3f71cbc39d9242a2fb45f48fd827f22ed45f613c827522f9574e4bd8940aba3017c26880b0ab9f11d42379232ab9b11c423584771e29338e67186ad1871572e13c95c2ab53010421855a5ab525692ad6d1152b5a031c85455c984fa570a4bcc4a7092a1bb2442c88512f1571e4718970ab8b1ad43518cf298b31a8435986b718b1570e01e8b4308615706253849d2b7f1e743cd870cab7b017c02d8f02ab77016c03e55b982ce0272adbc05301ed56d606580f6a82300dca0855b3883e05b44b355b1807a504243dc41f10f556be7a588a7206556b690180af2065) (q (ReplayFast.packedGroup 6 0xb3c6fe95712c7a14342da96011232003402f8d912b16011c5b1557188c6023416882cf11f623fc43a891b00be47d46c8958b019a120471994271cc134ae0b9816902de057c231803d083e023416882cf2ae221d4448888911f6245c04d963d086616d4b008d951b8634ac066934900fa014c0fe8de0aae3118c01e805b1a56343c68b8d2314ca34cc09d91f5123223f4b1e84330a1a196407d82fb1a31259e231841f011a259ca97957b2a62016c44888931a56343c95a891923ea560c6998a651a2d259eab88463083e259cabd95310a1a224495a95832b16571c6c8c4811b21571e02381372779562e2408dc0ab070b441669408aae3107c046805f2a5f0b44167803d2a5e55ea578caf10e194a663209298aad34bb4ac1556589024c42a98c03d05a20b2cac085152a6155460299658a91b00f4a469580aa8311c48fa5539859e0b2c01d820aaa6305bc9aed35d11294ed6b1e93b52af5542e20f89668c0f014430354fd88fa4cc2548c2cf05962a42a7ac2cf059600ec10154e3898a11b422754dd8b365372a4ec5a1030e176aa23c17906d206cc0aa5427836a169c0bc8156a82f164cac953c39272226cac0536188ce524a99fc05f29e94cb626d963888a319e42288600a63f2b7c9e0530fa57257fa2e2c5c509594ab644a888d265947d6263860b09e5460628695c2a2d711d483bc27d114d3ade213933e969f11d45a74b7b88ea4d825a9c69d089d2d3e13088e725552d2e25e8197019a1684a4e9538968f038c5be4b3582fa03349a44b2185161bd2584d46d1111081e004820695db01b4b174acd80624ddc9c29634955711bca7e4a8580aa505a532c5a72a61292e2d0817b266928a62c985c093ff16f426392dd16f5275e25b9426939b012c23e843e938312d4a7142bb91f6241495b888f015a0aec03e49a9897a55024d0c4692b15260e028852d2c4926062a9858692ff135405548f7809a0292473d50b12092396237936e910309d404f47d78776511a38ac4e109ce1a32387c715093e1c3a3d5c4bf01491c1606681548877109403893c287d705bc0b68f12876b19cc25b866e86cb10ec33684bb0a810d1e3d788f72ac90ade3d887d6856b0254382882b056e2d3c15a837b26022aac1a38a4b06fe0e141c58acd150a275c43183652d0227045a58981161226844b283492be90d1e15a837b056e2d3c382882b068e2b344318b4b06ca26044b286b514525a0cb508a8486cb025415b8b4f056a0dec98083eb15550d1e15b8b4f056a0dec04a930115560df4542838113ae27044d083412d0628a41a38b5307ce1c1441582c5081e23c44bd9570868f025415b8b4f056a0dec9808aab0e0a20ac42c8855159a2d2c1bf83dd06fa22041a18a4b150a25acb4188b114520b1420742b5868e1eac56682b515560f741da88f111c60d941a387ab159a0ad455583b511e2238c47a896507ba1c1415b8b4f105621545a583432d721e421a3c7ab159a0adc5a78705105602549808aab07ba0d1c5a9885511022d2c4b583432d610d1e3d58acd012a0adc5a7930115560f74382882b01261ecc47296af068d23963d58acd012a0adc5a7930115560f74382882b05860b145258a292ae25a0c4c18a8511625ada1b2cb530f660d92440c2b7169e1c1441584ab093221543da8b4b06861e443b3876d0ed61ad45428b0914520d3418296830a621bc497c47ab8e0a0adc5a7885916a61eac55583e707d625fc4729569039e075cb4f89fe8f5702541d9930087d71c1415b8b4f10b22d4c41583e70f66105440682ab0e0629921dac3dd056e2d3c382882b076a102c19b8a8507920b0c52542b5856e2d3c382809500460044b4b88e726021eec1bc8a4b046a1fc41fb930f056a29921dac70510560f742064347812a0adc5a7930115561c1441583dd08120ed41a1834116960fac4d042b78e0a20ac15b879b0f562b341fa885d16961da44d4888112ee25943c8962706920d1c34f8a85134228a45a382d3048a04d24d4c4ab0f92126415b86ed11aa2aac048837b071a0a545254881856e1c143d58acd10ba2d2c3b484ab0f921264376885f166a235455587b1105602443eb87d50b6e1b7c4eb8a4b07860a523d5c3b5166a1f2425484990022006425087ab110226842bd856f0b06050c2228b090ba6116c57684fb0b6613c491f925d08d23cba440c3b5166a126415b87050f56235455583dd07061ec44158011003212841a0840b11ea23cc5018913255a2c242b185771642116c2208aed09f6041427895cf02551eae1da84030f9221cc38243eb966a1264250858315da13ec27891be856f0adc3e4870510de0ed631d870485e33adc3c942b785e20adc53242f187e20aae25584a10126460415542b796a61ebc3e48705105612ac24c809107d61bb44e6897f13da239448987ab056e292c1da968f052a0f0c1498aab150a0dec4eb81f50ee61f5c83b816505e11c162558011003212840108093110207344938b4f22d62d4c419882d10622b345a58b3513520d4c3e585810afa15cc2b48a65150a2b244d08aed161203f4590845b0e9a03844ce8b470e2e1c1498f516b9102249c46a8aab22d62d3c2548499012a075c0e781e313ae27fc59a85d9028e16dc885516b9102249c5a78849159928ce08183411466558a440d5512d76275c542888122d6292c04891f50526) (ReplayFast.packedGroup 6 0x52963548bcca91712ec3fd8193135952262338432a90f1e0c339547b886626364c691f4906700346b0434790660d1aa2ac03f2bb9245626a8914a82700dca0953e780824f9aa1fc1692ca5318e42296b4872f0e5c63146f780ce1bdaa1cc59929114fee018952293370d244cd53d7867655829ddd3d710f14ee602193faa7571384a7846d7891a1b5a548c0351521268626889a0a75318a4b3e5397808257f2985c2852b71316613e930a987b316461e536f850a4e5a9aec46f28f54c6e0219438a58b107ca1f41eb859e07aa730c0412771397e19e96ac8e830124b2a45dd89a217721f3c3e70e8138ce27195d49c2b18d4af14dfb8b46529257ec4bd15f9379602a94e09bbf06d49dd41c389d2070c1ff80b49b8312f4a9d4d31897a59e2691c3c12d553416028962490f312e4b0a430b893e1bca031c4b309763992006c03d083e023416882cf10f20034138809b1a3a224402d8874801b21e4006803d083e0c2c25d87fb1a3a016c031955f1c1521e6006803d10f209c4144809b1132231c1678ded258a375a43cc00d06161fec25d86f30d8e348a031c0631bd917c601e8d04875312ecb3f400d9bea00f420f808d05a20b3c6f682790136224443a85f1001a21e46fd84bb075236c404a85a1291e348e70587211a45039620283a6801b37d41d4800d007a107c04682d1059e372470f82790136224443a805f00b6397c698820b01c936be2d08b829b23119c9b74d29931a10ca43ccdf5075200f420f808d05a20b3c02f84d110f254bc450815f02da02ac6bf819f263636c268cc18129510ea61d481671be90ea616882cd2af6224495a898b029205340cf85910752382400693a91c090ea616882cd2af6224495a814d0b2205240cf898b113223ac046841f2a5e016c02f800d059638cc72f8d291cc212ec30e8d191afe04dc0c681e50bb2100c3e483a89a330b44166957b11224ad40a68591113223ac1658d0f0a1a174c3e483ab04f23852474c4712b1903966bf807501ca36c40bc830b09763462185c00d1c090396369800d007a0c4c18582d10e8a1d0c16682cb1b2223a471a80e51c3d23a625d862f11d2368e2d0817b0bb1364601e831306160b443a28743059a0b2c6d98db701cb57f40b682791132225447588a9074a0eac072840502561f4c48988ae91d300f416682cb0f9236446d98db72bfa05b413c88e89b2318bc25d85a102f617542868d0f02da37d2695c17b056716841594d23818237f268cc5a10ff622ca687c03d05a20b2c9ae957a9a0b522c13a8899118e54e22f8c05b1a3901962c985f080c7023416882cf00c5003600680c100c900360068b63aa6235fa407c6fd015900364078065001a382c01e841f011a0b441678b631cb2017c43c88a1259a386a5b1c9670416370a407c00d0e42382a105c06709024c442128047012a0334016824116c501960068e0b007a107c04682d1059e347402d887911424f3c6f6406390f22284966400d92ce54c400684dd083e0234032952f00b2017c02d8063292619644078d2908fe3412031c0652af62264463808d083e54bc02d805f00b2259ca98800d09ba118c031820b018234161648d291a0a345c6878d1908b60254066855700a610ec0ba86390276341c9d9420b807a0b3c165865904fe082a683c17503661c141f781e480c7118c032808d083e54bc02d805f12ce54c4006880f1a2e348c687817f00c5203e060800c80cb54c4006808d02be05cc407846308ce11d46c8806392ce13741648063018234a46828d171a46116c22e80cd288e04ec2ab868b06664ecc20b82f501f6158c135835e80c7259c01e841f05a20b3c00d800f00b221d447d8063086e143407f80f9069e04dc00d82c91a52341468b8d23288e52aa031c03d083e0b44167805910ea224404d82710c9619640318d231a320becab740638036259c164806700ca018c6838dc11c66377ca2393b2901f05cca98800d007a203c20f808d05a20b3c6c48d2b086623ec43a805b1b2303046874d7d8f1619b2695c64b0ca219646d18d7d0d8e12cc14486f0901f057c4b3800d007a107c04682d1059e03046c88d2b1a2e016ca2a880f10ea36bc0138891111223ec04d807d086609c49d54d91807a107c04682d1059e014c68e805b28aa21d444888fb013610cc95582710c9637946bcc4b3259d34ae066815f007a3474407c41f011a0b44167805b10ea2224a88400d807a0034a9889671bfa34aca438d911b8235e42128067101e04fc6e5847123ea246444988fd2af610c4219815f02e6143432c80fb1b6e0bec6d74d91aa6236446bf5487899600f420f808d05a20b3c02f846510ea54bc47d8917086216d42794d919a5637f401e95c714ca1434238843111fe246c699d1f50e76388a695cdfd1a66259ca988d0f1a56345a699c4cb007a107c04682d1059e016c43a952f11f6245cb1f85b52c1934ae6fe841f011a299469581732a5e55ec02d88931a662464aa04d2b9bfa003401e8d2b02ea2994066805b1b22511c6914d9189960b2402c805f00b634a46828d3309c6116c305845d0aae11c434593b309e6346448c86592a0934ae53284cb083e023416882cf10ea245c68e8e090c1658325b1c047019a04dc0ba808901ee0d34a43826892cf05a4abe8b112b0500364b38d2b02e605a40b7815f08c600f420f808d05a2))) (q (ReplayFast.packedGroup 6 0xb541e756e382da05cc872558b82760634298958b2d794ece06693b2ab07560caa856e18b3658eab6fc28520415b7628693bca8ff192ca3f56db8f321e6c438566d89c621cc43787a9103252ac22d966d08b95b66a55962aadaf15dc43956d5920a226caf556d380a64ef2b68cd9b02b95b3e47c8a0b10dd5b3609d897cad97553c0f256c982d2531ab63c89311fa4ed258cc52f16315b1601e85d30bb214340af88b2830f16840c385d89b630bec6d854c989621864a6456c382c20262af0c24313b906660cc95e0a91300f43289488abc75a5caf191aead8318ec4374daf82f636bab5fc41902f2079211bc3dd046d578eaf1803d2d2e02e48f19635112a23fc9558ef4ad7b18bc29885d6ad770fbc1d988f89a4704ec317818d0bae079469180faad73032c2ae5625827614c4b1256b788d24e4206dc0db00f50c4e2668312ad6b0984a7256b184fa1944233887aad5f10a40f7802cad5b0b4c07e55298c4254a2b55c46724c55a7e1268692aba71e0c33a47938f26574c30956978e765a3e39691b4ad0f241ca7156858326175ab41c275231d5a0644a88ff1c1d59fe3909226acfb150c34b844aa2cf09d48b353e78b2e4f9ab3cc2f501f559ae30e859b12a1578e05b95e2acb313a40de80b4abc7578c7ca55d9806e4aac13095d880cb150c0cf8064acab0bdc07d55e3816e578ab29d20d0cfe4882b13c79f0f36180aafbc06d2bed58960c680f8ac2b04ecafec18b05f603eaa8cc05d2a3157de2a981bd0c46180c230870b0169578e3968f9aaa3300dca8c55dd956a0792aeac8592605573e1f8841cab731e642c6558bad5203eaac1c0272b6d24a6289850f125154c629295309ba714c46e9557185361c3a3f5c7df0fd659aaab0c5d32a83158c434553b8d161182a98c0cf1bf5544644588fd280153ce1e480faa98307bc324546b8a9e4fbaa30c06d289b154c230531f903a1f1a961c64b085d3c8e07f8e77804e08d206dc0db10e9399627e82369bdb04f46f64e35865653ca711c2d305ae08ca70fc6bd236d386e40b92c29c1f010ca174e0985a60b5c3a887610cda08ca702c0470262032c07c4df584ca098c1994ded85ee56da6f0c3f7055117f62fe886c9b6701241328db29baf009c1164dd385f657da6e5c2a51b6925c627289709a6711c46994dc988ce396a5a5d36502fa12f42d08dc12d0e2d2a6e1c531169536de068815c9b670bdc1164db1819a05fcadb4daf8b4205626d4c62d1a2d0c4e04783129aff169ca884d6188ce11d47914d3388ce3f1a695c4bd1b5d1fe668b85d50ff24e3a68ecd170fd64e3a68bc5d90bae14bc9c74061812601840248a989a1f08aca604d09802651825b1c2d305ae08d25a9d2df013d2a4624a84a70de525c63ce879f00da118249fc1b102b123ae475816702e64532475d12902d248c245bc16702da3ad2459c09f15be10c2419d42d116e4fb23e9c4c9098e4a1a3a2d31f28591d0e3ce84608be312eca3543ab89761bb425385d28617124418543a7899e55fa1d2c05d2c890c4e2cc88d8862311d479842c9912a22344488907099a2d4c9c8414d8b2e164c8a0414985a60b541eb410d85b20b540ad406382260434adb400d906602ec2f88ded1bfa018c138803d0136226447588b3001a37d43f787c9059a0b2c6d983ab074e05b4202893f1b5100360318271007a026c1688891256a226447588b3097616bc00683130e8a0c443a182cd05961b4c5488df507560e9420287d312e222f41648db1029a05242cc81ac859305ec1644a91807a018c138809b116612ec0af89ad1bea059c1648dcb098e563405c84731a2d259e30784f291d311c4ae145f18be2018c144827111d117c645987fb00c612ec1388e1b032626b471184c7007a17c2459c0bb1bda018c13882cd059600f404d889911d62a444598e65237e259ca988e0f02e6370c6ca87cf074a04ec0d881751cee100c31d81e49167018c1388e051b6e54c401e809b1126246405c8d7f1a3a29944594a9180c609c46f6828911d300f404d8899118e02e46eb8a911a3922ce2398d328be323a404d42c98b4222ca031c00d1ac202ec03140e58c6e13ea031c2c9007a03943258b631a56386c68491bf0be209e46f0809b0cce198444c88951b9223ac47f80631cca10dc687938f0a1a36cc2ed81d90ba534ae5b18d2b01c92d8e5b18dfc9b93342416489672a62370c6ca944b1b3716aca264b6381ca192c01e8b6309761fec0c989ad1b36131c7044b6388e20394325803d086623fc48d8b631b6f36c44b38e0496c72d8c5328d331c09366e23887fb097610cc47f891b09e618241d484a70bb134ae3258471007a10cc482889b1b35343e49f8d951a5605b46874db384f20b3416587c90fde0eac1d38167080a374a6cdcdc901352d8e5b18e049b13125425386f481cb551437787c92a7603946cd89672a6236cc7078d89289636da707c2cd059600f47074db39b66512c6c14e0f84f205ccb4240e58dde1f2416682cb007a1fbc6e4809b113223ac6f68df501ca383a6e4cded04f237d26cdc2cd059600f471a8e1f04f2026c44c88eb075605b40b38d9b28963722a9dd5452a76259ca988db1289635faa9dc6ef0ff63812a9cc5510ec954be00b802b0459548e179822eaa2303340ae55058e961d6433954f186f20f3aa70c79f02320ccaa54c7f12ab9) (q (ReplayFast.packedGroup 6 0x5f6624397d78c6e556abeac46928d95f0e331940aad070154be15387a79e22749c349838906260a9c3c475270d0e9623483a4a5c31194b1e4cfb84fa5a0a664d2e11992212467d52e1905e20f4663516784fa459a92cc16f25c24f02904d20924b21ce490252098e5e1cac90457d395b65812be8d077241917be40485eeaf9f445490181a520655f3694e824d0ec20cca681c84f1a055f2e41a883d105e3342be4c3fd055d340e4248d02af8f0a0c13e916caf87120cbe153ed834a4fb495994feaf8b016c03e92bd292d5f0e29a9388ad8701c4bac53e98b4206042ea47078e0e0934bac4b1180724fa458896c2a6af1fbc9ab40db8066036a4cac52d0756199432f938f13295f06320845caf7f139c38857bdabc6030aa1dc423001e0064a1d577baef61bb2af9c28d2be5533604a94ccaf7714eca675561801e01c4a0e84408fd7186c2cd93ef102e153c3f59560af7358bc00789c0af6f00c444997a6838307043025503827626022fbc5a30b4a129c27388172abe1bc438687e92a05149e29385f6af6b0a34bd7c7f12abd3ede312959e98c305a49a34bd38062027a0c1c1832cd1191612486450d210bbe19d80e105dd2f4625986f2872f31841cb8bd117860dfc5e24bd187220e145e84bc997a62f2267fcfb72f5e332c41e8cfeaf6709fc8d457b184e6043abd7c83b10a6334a7dbc84f109a20d46674f6f80a60bec11a4f5d9f6e3d740b28f6e97a70e141ce8bd2af5b1b24324558f8aee563abd5c467267d17de21184b52ab117d62fb85f509595ea625d87ef2abd5e9e0b48098af4b059c13c809e822b141c08a80d6ad2318b4b48497f80b625fabd1c6c723a55e8603684e508b95e5e0c6813b2f2d5e7e45c814aae23011c16982d9026e5c42bc8c325063209b4bc8579d831e5242bcdc2d305b22b02bccc04725a95e5e29880fa9a5334a4b0657858b4e0b5416c9784af2b1fecb42579385ae0b4c0298232af230b5c169804f051608b2bbec2892ef95e3e13c8deeace3024c16b82d9084a59c2bc6c17b2ebd5e2e36384bb2ab15dfe16a82d92efd5e26192831904da5e2268dc25b1a355e2616b82d30cd208cabb7c32506320b5cbb7578780b602b4450888d2f055e160da815caf0711dc96c578185aa0b640d8977f82f20552bbec2d505a61fec0c983d6aef71fc4147577985c63072bbbcdef04ea3762bbac73b1bdd505e3059416aee723f4ad4558d807a524c04d815f2b1937de6a082791bed5dc63738674aedf0b4c136822c808b0244022576d8a6a3412022c04527b95dae02889c09c1f026c44a88ff08e2383abb4c4bb291d3506192832306320c9c6a05767902e188443748d78072235a9eec2d705b210949ee4945866e0df484d894497bf2f7c1c48bd0aecb011c09f96acaec71dcc15b5761851a1eaabafc5a102195d762388f1a8dc3192c37085d2aeb7015c4e057598c861a3ababc78b0ec95d563348a84aea71eec40057518cd212dc542497d80620bec029805d272201ec129811f12fa5542ba7d40511c9552624f86170a9e552229fc03100f64e14a8d43ab8c5a1fbc25d83ab0a7e1bb20c3c4bb030d5d3632583aa91cb01744724aab811e165c267c05d099e2aaaba3c0352e8d5d2e01a825f29c95d2602e8d91280a4aaaba3c2832e8b026cba1c895111a5262ba0d4792e1d5cfe211804b153157ee01d95faae7b45741418f90ae7728f40ff8a4cae7311c4233918a9a8711c423392609a83350c6a08332a90f10a424984a50de6521c378512782c2449ab9bc79f0b1124be497816702e641faa4ec7fb09765272b92c03d11fa5c92a4ed49d0ae2061ab9ac62d0fde21bab99c531132959ceac6809aa6df05740ab817926b1061e3fd8186a6671fcc0c347e78fce59ca3a9c753266545f61ca8bc09e474dbc8be4adf95be365a768c18b05f60f3a294c529019e03e275ec2fb1e452c1625d8b04916f22dc76881611d795cc644f88a111fa22349e684329e47014c791572f83161fecb5e53b5aa12599a30cc4b12dc2186444888fb27695cb608f84d72a690da62cd93a6836706cc1b48dae9e4710cc218864b0a1a3c8ab95c13b1ba506662988198ae5312c42d08a798a6229e2b93c47f13015c9621997238c961bbaab6c4c52ad9092eaba824b06655c863f7863507555c5625d86ef15225c542ec571f81be10c2b8ec16913155c6e033848101122b5c2c7570189b25c029eac0ff27aa03e2b70c4db0c325b8295ec34500b64a54055823b2579518e066817502b514f625d853d0bb61f8ca3154cf8b360634a674b53807a05cc5a997198f9e4cf24c0c623130154662629518964b187c26c8b24a57b040c1f492bcae2f212465f571582be5a329bac61926e95c4e066971182ea03dab87c7fb09761bd2618cc53107a30c2ab2c0672ac955c633c9570ae1b0fd438956ad85b25ab20bfc17f26a15c2e1bc83d0ae130b4c16b822cae0f067ca7f570389b25c0ab82c15b01aa1d92b81c47f2c715c0623f84faadff18849f74dc988e23722b7ec4752df7119c79656f982e6059c89f56f78b5a12b29d9c17527655bd623f845c95bf4f0456f8e60ade706d49d356f189aa2362b77c4751e6d52bea57858ea9b31e2ca6c56ed8a16006c22d53e5a7ca50b2b75c63309621762a9ac05b2a695ba680681611fed560e17d9582adcf18bcb4256e585a6) (ReplayFast.packedGroup 6 0x61a60248e22af330b4c16c9798b0cf5dd46ff46a58d4a2d3268dc2611a35619614d95e8ac3b0b5416c85910b2e58746e2586387d2040c15854b98cca52e2746cf071d1a05bc75d5861b0c22ebc35b8be8b0c31ad43598ba2b0bf46ac13e8f90968700f45a1843697eb109c21184930bb215025f5d85f17d62fd2c2fc84d108e2ffac2ec7c71d6d19d621184930de619d2c2dd1b104ea458ac2cc3f5104d615e02f8d90b0ab09f48d858538f7e4b42af2cf712a6b3ef40b28f5e9f634924862816f1f7d312e7d887cd1f59312662585ed18a52f866248be0a61b3584af24ce988ea3cba66ec4cb08e654d2628c1651ed909de98682771f01312662485b90b6a33a2624ccdd0b6e335a622c4e109112ec6af19204974b2ec462285b70b662e925d8cc4918a216d45d84c45988a2ea2b32c4ab2cc95cf6b9e91d0a1cb459c9864f839d1a097c7c147af8f5e05a40b28f6a8f5f3f8c0b090e48f2712dc22243ed82b204521f2c7af0bd20fb43c9436787ca0d9a4e4c9c9139600b25d9cbb30bd22e4a4bdc4b7277d0f9e4bd83e697572eac3548bae99df1ab45fd4ced933a33bc6765851897e1bb2c27c49909521752c15d1bf02e205ac83e4ed99db23a540b38f12988b31142dc8c50aa77124424a8604a29345248e15127a392470c30791be9ebb01c4271953a97d721045f54aa58926128c2ea492f954a3d74497816f224d3d765528f5ca53748a47d9816f216d2fde3cc879b10d12fae5ff884d17ed2f865f08beb0b662f8a7b2c4230cd93d663518c3897fb10ec3474bad97fa1ad434f8bac97fb2ebc3518bfc9a03180c5ca91c299e710943484cef8d2e1aac3548cf298af192c3548c56954b33bc5528f5902d63d92552c163154933be0b6892e99db33b435086b31a0133b6677869f19d9315e51886ad1699315662a929b18ae34025f9c5b90b6e2c1a5f8c6f30cd92e6614287d117812e5e251982a972b2e545cb8bf10bda2fe25cbc5e90bce2fca5cacb97172a17945cc584db09a481c38d91feb09b1cd438e9244af93090c05997c8ac3300dc26a94c7258a026444a888d11224adcb0c584b82de4feac24c5930c1660ca9e8c5971296182c9e858478d9e12b2c22c5a73087119cb1d54efb06e53bac20c59b03224cd2c15c49530552c460d28b10b07f1fbc8e452e1b06e4b82acdc08d256e236405585912b350b26abd82c9292560f626896052fee150c25393ee8c33166c30c564580ba59148fa583b8d464b1ac1cc5a1305951f601b947d2625517e02f84d128bd60de26588fb11fe4adc483891b29fe58142f384f28fb7086c3ed58358f7a208abacc4bb0b361fbca9385d90a1a057ca85543b89c258bc23d943b00e25d649ed56118a6a5842c19c5152b2560c601e817329ad54fe12182aea5af024c27592d6841b18d43f785d6840b125ca9f4005841a00141024ee9b06245cc1308ee8b063096c12f8f06a5fb1d2c97e582f995a0df466656f78ebe1d642d64647805607cc3af87590c8e5bda62bc6a318ad60b6212982c98ab1ad434f86a918a960b626c84ac91ef11247954195832a23dac15d2fb26b203342d594cab0530694af8582780b62d3e01b8b4ea973108ca8094b8b04b00f4bfa97a6b04753fc48f956c9aff14c4a674a7f88ea542a0bfc5a71afe05fc53f53f780624fdc2ee58218d8e139ca34581f8e261c341268690969714c45a5581d8f96163ac0dd4052c794acea3892b32bfd5bce0b788d6ad03188c2d396f2aa6f0174a9b55fbac76129ca364bc789b613ea5b7c4df2c712d1e5b780df168d2dbe5b780e1178d5446bfa8098a8475a04afd46d58116164c26a86d4a5ef14bca6e52a3854a4a8a47bc4bf051a23da64bd7a702d25882649d5112b7532263c485410ebe4bca3edc34d2d511f663ec873f0fb5104638592e2847b1e5419f823d25ed1036169834d06650e8e1ff9422873b2154550438d88220c34206438b87160e141cf839d17a90e2e1c58bc30746325a1c5c38d07162f3a643c39f071a324a606c4df09f5301e6038c87181217b46474c079912301c2f28c0c9913179c2f48c88b0330dfc1cc8391192d605e0369658af7712d4bdd5815809611f403380889dc7098412d8ee2af6712ec9ab578980ae5e22bb1c3892ec5558e1a09562abef09d4bd954878846521a189c42106254eee27095f69a4714c46914d6188e23582695c0951a55318e1ee8c6282fb05f49dd57ff8c3a5ffabf5c6612fd553b606694ec85df1ddc17757b5897e5ed2b35c1bf2cd55af60c696bc9cdf5dd473754cb812a532a99dc043267551462119450ac830a24b20564588ea5912c09c7bd09595c5eb8b8ce8b023120c9c9580f88ea4b12c06c8912af5602e2869410b0131434c03c05b28216016408870cb00711dc8fa53fb88da4feac00c055027614d49de57ff8b3655aabfec04d27795fee0cf8156aa5b132c02d952d2c195fe62f391c2afef017c40b84e728bf1c4c386829b0cf2517abfac891112a241c47f85dd0d2e10cabf9c471237d5fc601a825900f95d5625f9754afdf10cc49a85beafdb1a8ca7157eb83de1a14bd657e98fde2a449ab57e787d20d1411d812103554ff601b888d11fe4ff4add52c1806a4b04add5537898a11b4a9b57e58ebe19ba2e1c5150b855f8e57882a6afc31c345789372afbf11a458457dd8ad22f6abedc63d2b3d))))) (q (q (q (ReplayFast.packedGroup 6 0x48340b290aa8a9b1dfcc3f43178f2e0c5c496854ca0ff008400880f69eef41fc1418f76847f08fc456812aa97752ec05a55b981c6037c4c7423f8f2a08fcc31497792ee2594b50538786960ef420e52f18f3a093419952ad8e1a09343895157896e19a43784ce598721a8c67251519ee211ec7b95143807609fc04d513f896e10fa322c6450d2210a4016512983025ca253cc4b114f1440e26d84d9246d439687291aa87cf0f9c4a050e5853e474a13bc27721ca3e6a877c389176909de8728276a0f3161c83c858ca0231e7cadc4ed78fe20bec144965696534d0497a85391651373e01e96349b730a24ba04d5f8b3e1edc2ed48b7837a07923aac52d2dcd0a0e14181610a7e1d5406c88b71baa057c6dc87fb1dae5b9c2968d5f1da536e676b872d1db51d5629f81611b7244643aa872f22851d5629f8db902c2057c6ea816d237e4e7c896862f1b8e371425d87fb0eaa17643fc96e7093a14346e7900b1b9a44da805c4810d0a59826e7c7fb2dce143431784bb0bb2129c24e8dc71b8a1fe43aa939f225a373489b84812cc21a24a0e86ec9b9b119cae14db99b9a373cc4081611b7244326e7cdcd1b7237540b0939f315537366dc81610e5a447a6dfc4192ecd36f639291b89b73057c0b681611baa36e49cf91049b73440c6afc4713161357606c850d168e575c2c7453f850605840608ecc8507058401c816d02be2d3c29f82831aba02ec8034d5d896218cc6dc80bb1abe357480887f9200a58d444a88ff159a4aac805900909b2270423f852d001e4544afc4db98c661fecb7596850a1a129c29680bb1abe357480290092c82400413a8dba850714fc5a7828302c205b406c815f2dd246fc3178db90ff65a14286852d225a1d546ddc4752b851d566e38dc504e21d54c524db9a2864464af1912d0a5a385439991468a7f0a0c0b0853f22111d5625d87fb289236242ec453f82da1d548d4816102be05b45a790ef30221d548918db91b7618cc02d847520ee4ab48e280df28924e1c29f912904e235e23aac15f02c22d3c8779811096218cc03a8dcd1b9e455c6df8dbd0eaa44fc978847520ee4432978d12b159a44c2956c05b2b6136f602d8dbd0ff21e7c3cc980b0b0936fe18c83250ea21d84aef977d04da2b24348866d18a936f66de8dbf0ff3345c3fc85210fcd455eb818b4ea20f12c4b804dcf82c244026e6c1612202118c0b08b4f21de6044319805b220e37348ab8dbf1b9e50443fd850d2d093736bbe8dcca2af057c0b08b4f21de118c883913f2219441e02d8039255a58d2877c16121de2d3c0b08039220e016c880827525e1441e8ab846f220d455e23184b10c66136427d51518c825bd28a6d0e5262544fe3fd9641094e5baa807c79f0f3a11625a7c16f02c20a0c89f8b4f0176403a5a7c16102de0a0c89f8639223600e402d8261169e452c2599701227261b4237914d09ba1b1c5174b4f959a2d3c89c912f095e5c02889d63525724b326eac16f02c2442a141c161050605bc885428382c200e40b6815f0506375489184732226471439b91512392131cbac91c2a2271cd488951518e5a1c8439b91c522524724bd487ef04e259ca6eac62f0a5a175c3968737307e4712141c1610072057cc568477266a14b42cd859d0b3e3854b7397750ff614b4141872d22a2455c263860f12d10a0e25a98b30e620a0c6ea95c521fd62ce3fd910cb15b11dc0b0815f315a62c439d9114b1631fec25d862f0bb2129cc4b58af923209c4b9258ad82c213bc03a8097018613bcaf1911531571cd489858a981c60bb21acc35906b61632c53c6e30dca12b2c52d11904ea43dac10d5013041628e2d49650b143626c379547f807a51fac4fc2891edd62763ee87e91d6d626e3f287f71d6d543623980372a1962663c38304a73b031c2cb8515285a23ec48092b511564b749ce54bf88ee52fa991c7b726455fbe37986f10f92192cbf75897807a1fec1d498958dda51fe138947e98fb31f46518391197d624e257843cad47166cb51554d9266236caa685beb123164c2e657ed806e0174bf6807c93ff182c2c989fe923b4b7448e91f4ae431fbcb8a82712b865c84ac6551988e6241ca8c588f8f620d9ac46c36b079d5e7eaff81a50b32031cbcf889eb1171d9406a96d0b113136c2d184acb10f1414b28588589064de2bacc61b2eb14ff6239805b27fa2284af457c3a53e5f0c68255a3807a568a9ecc03727b256eac41c0710d161172c40c47120ed568ea3695a2afbf5f7cadd54358c9650d2ba2c05b2b76227496656f180765d1254ec283262528be02e8b0900f9266ebf696b6908b00f40b485972b09173604696f087cb16cc41883e48b8b17342e2434386861dac9eb8a9d15610c5606f8845145e0c544cd587f86ae2b22c3ed5d700a65a22c3dc773072a0baa177c2ef153a04b2b45c5a50bfd575e3c0968a94bf1e041a883068237046caeb4129820a04a22a5c10509fa03842a58a5f02515c86286864b2e4101166a680451cb54dee26d937ab0f3164c3059406b0ef4ae44bf5875a56e57fab32c817100958762bb857110e539b6b0e85931cd93826286950a864f0c9418c826d1c1101ce3b0832505ae0c9c16c869100e659943885873af96340c66a4d41817e3502c38c4e90c3a06f4994586f88f65e824bac975262561b601896b4b0d700c404d93852d6d) (ReplayFast.packedGroup 6 0x130cabf965d1211306663d8ca1072232f25c5c79d002e004433086e30dca1c5425687b716df168cb2845c79902116a2e2c5a52ca10dd661b86b519b502c637283750c5e088c0588c3d06ba1e743f1866130ce2c647d0944886bb13ec26c84dd2cbd0ae658c8dfa855f32446478835191502c631785c506ea1f8c3f7839d0456014c0248223009e005c01780110026198433486e30dca1b9c3c1864b0f322b1418c831d06ba51249c796511632161c2568dfb0aa21a443f78ac5063a61fc3fd85c709ba02c408082af239236cc38f8467245d0abe35b812d8d4230cc1c88c2a82031adc3508c2681631fec3f7987f158a0c7418d85c709ba130c0af80b11b663d54080812d04f20abc62f412daa8656b2080d543020240cc90190a91e024acc88a4101996a09e415c8c7081631fbc562831d18a20d742c3854302be61fca4980b1038e2e2c080883b0e063faa080ccc3025a3062058c0b10e3e3d5c7e88e9d020226822e3c15f261a13b4628870f0536171c8e694931f29171e2e38b6f0c1e381c7df4b6f9f8a3c849fd923c8b8f10cc47d92b729261cdc6ad8fd08b8b0dd400b80110dc61b945b78df9095a1714c3385c70cc21e0c640938f1f1f1e642c24df986ea2dbc3f182230cc213ac272965f30ce37e458c8f7d8f3230f26fcc4eb09ca597c334837516de012498684e9093a1f8c3f78223009e004c3728c3d0f322b14b28831d0a1615a42ea8c5102be37e47be8fdb0e423faa7becf7d0e6e3f527bec71f0c1e3f627aacfc30e3e3f126fccb6f00925a347038df91e4248f49fd92469c0f490478d93fb246d37e638f860f248936ce8e4871f245531b68e4827923710dd61ba864b0cd2013c02984630ff631b48d44d818e3e394a058ce9b1fce3f3c7aa805b2c0a243445180b1034a550c7be4d5b9fd23d5cae881a52a863dfa6accd4f0e4235626abd301072d324641d884d192131b67c691ab213205b4a4943758dca1b8c3348011002e013c02483750b421c2625685cf0beb13d406145cf89be139424443758026192c3c186e70dc619a402485f518da1fec1ba9301065a1c242e74c6d8fc619843c187990aee59449c78c218ad6142a1bac7fb0fc60dd437386e30c961e0c33480490bea1fbc2e7841d06421c2631781d72891173e3fd86e70dc61b943348011002e013c024822b0fde0e7411185cf239218bc67f45cf872e17242e788290e1209e43918f9c8e1333fc77f870904c230741be8c208e13307c1628c6c8beb118c384439d8cd21b8c37387830c960e742fa8c4588c630923b1cd250ec637ba612c0490e1337bc3b18d1e8beb0e7423187b50f3608ac02980490446013c00b802f0022003c33086690dc61b9437387830c9659442fa8709105212742d48c2526e62bc41948401254631145444d51809e19a47e287391f45338e0278fe30e723ea2622c049009e11fc0614c258f921fc43f78859033a24bc952839723862bd485b912324523ecc78792b330f2410405d91be95eb24bca498f8e905312b45c184dd09111c263da879b00a6013c0098d571542553c414941f0fe21fbcb688af5033a24bc5d645f58f36614cc448c4509590e7611186610bea1c2442b885910aa0e746a89424873b1c2442b80530092013c33486e30dca1b9c325959f073a5dd46a68e411a5a37bc23a8ce2873b1b942fa87b50f36088c33086e30f060e72384c5f50f6a1e6c11186610dc61b943c1882706460e761ce96508beb1ed40298049009e005c008800f0cc219a437186e50dce1e0c32585f50e12139c41088172ab612b461285fb2eea3534720845b1a5a37bc6b08ce28e131b8c37282230cc21e0c3848c3d1aaf2154562831b26051c263cd801700221d5c38a985309590e763da8709073a2a844148d5195ea30f2384c053009e005c0088cf11aa21fc43f78855187a1c2425685a9033a24bcc304d518f6a3094194831b0d222b1461e4cf986521a445784cf18022003c271845b0a0a523a612d55d002e00443cd882530a6555a3b1c07506320c94bc8826d2e12014c67882610ec637dc3f887391ab51d8e6a48d390ec61c8c39c8d571ab65ea42a08d510a2a3092678cdf919c751f46fb8d81075252347034cb598460b0c6174c818f3e1ee4c434a37b04212dc220440f868228dc2074b8b96ea1ab43518b8b15122e32628cce31512339257ac32910321a3a15ac2b50d561aa457a4bed80ce093c3484b8f8066145423a958493cb05dc7ed492b8f6a1dec42a87fe924737546288fa883ff211c0ff4287850e181a457c77d0cd917466d980271bd907062d384e90381123eb16848e8a93426c1c642b182060f84158451f89fa04a4491851e880f1da44218790857f0efc174425790c661fa0ffc5b30fb104b63e58ca906760b2c5c7819f07c204b466f877f0ae6158c56b8ceb19c2180c62187970bce07fc67c83951096558c51988f504ae22920ffc33b03fe4c148e180dd17da0f3464081fb057e101c47a88d11256152417541ff86f60e4c1be8bed196a1744ba9412d8f9632a419d877705de04b445789ed1562559c1c8837d19f2320465a877b1602279462186e703fe33c25c7c103020e2e3c2b78ce092ef25dcbb156858f1a163ab39c10505dd595e31d87ca8fb70f243ed564187be10222ebc52d0bad2d9e2428b66abbf075c0e78b94847f040c19d823e925b)) (q (ReplayFast.packedGroup 6 0x1b9c23b873f11b63efc7af8fb90b26182c26391f5084254dc5738ca312320374aa648db88ee13bc46d860b098e47d467296f3122e19e4b4390be91b73ec470347798f3a3df2170c0110dc61b945c195c105c11cfe23b977506ea014c017864b086623ec48288ff120e223c48d91f50df61cfca4690d11b420b8239fc375009e35541708fca8df711dcbf64375873a1b8c5c58374867304040ea8053009e00bc00786690f92192c19c84770e421bec21988fb120a23fc483888f123647d439f8fe72c565fb47e7473f88ee47d4a46899b21ce58ac86946fb9f864324c25816f247661e4b1592528a333a3c75f8f1b06bb05bcc3c4339820207540298049009e19a432587211d363c7ca468ec883ab040405880530092013c334864b03aa0ce423b87370e42438c9268fe1251a524c3f8816d24610ce63908f3c83ab0404bba80b1073a08ac02980490446013c01780130cc219a40fa86e30dce1e0c32581d50cf21e745c582e12b9a1a44956849d09d6473c21988fb120a4adc483889b06ba538c7e490cf24ca41649a3897f02be5fec5a741d58f9230f4386870f0f42095c26184e709c613ac14d95cd19ca0ce40ea8fbd1e32430c91a904d2bce4fec94a80dd01be243c44f41d5886623ec48292b7120e223c0ea835d9d5a3c94c1b8f3883ab5fb494a9058820302c41ce8049005e19a4371864b020207541ae870d0e1e130c27184eb09ba0a6c9869061247e3cbc2198b3125290d760ea81010162012401786690dca192c33c879d06ba399c91f8f2f171611d4219927511f6241c170925d099a113a170c0110dc61b946788b830f7259420eac10101620e7411580530092088c017866903ea1b9437381d52e02477a0eac7830c96597c61e825703aa48fc78c924d246a30349bd88e50cfe11bc8269249121a33d467288a30bd225fa0eac1d50a323cbc93b925d261a0b8228ccc0d09f64dec26185191d5a3c9479e84672769146623a8ce50672146421a8a2911f6150427f92b7120e1bec93290590ef225fa37dc8e52afe41b494385e712fd075686190d71d8a13ecb8084dd08ea10cc867974f21c504061ce80530092013c33486e5020207542c9873f21823d7c75f84fb2e020d7426e808b098642fc864842108de239433f890919ea1bec46d473f82020754058839d0456014c0248223005e19a40fa86e50dce1e0c3258517181a13ecb80835d09ba30f412b873f08ce11d4760473f8866339419c88fb0a264adc4838a290a8213fc3bc873f1d823a7cb338ec88e7f25fc39f47798bce17a4670473f9fea23947fe451780a6427a172cd991b2a130c27597c51fed07561ce8053009200bc00786690dc61b9432581d505ca365c76190d908ea10ccb158b8b11f6433448388e521b60dd6273870c85cb13ecb80937b09ba434476390e708ce0b86ba7843283ab43049bd90c4820302c41ce80530092013c00b8011001e19a437186e50f0607542a0850109fe12b408082e105ca0dd4606937b09ba440c7d88fbf1e36413c178925286eb49047dd8f1709c213a4273816f2466412c92282f18cfe4fda172c64b1cc223ec48382e505e2139c1ba42f18c96398447d890705e22f6c2748f3124f6239492f42f18c960bc4b158375a91a3f52178c64b09da180c0cf93e7258a06d47ba42e5981a5c049bd84dd258a3f2c7f396671ea50b8608080110dc6005c37280530f0619a405881d50a821404256850d073a08ac111804f005e07d437387c90c96164c1708c0d2e020d7426e8c3d19ca1e842bd82570c1a0ce41728e610622240c3bc80dd16ea1a8c5c642e58f920b94178816f0b810bc67a68fc31f724cfc7d142e58f9224dc49c877911360b94ac08fb30fe23f12170c5930a1a1f24170860d05e21fc48df817106223eec9e185c08623561c73042f1a48e3f6c730816f2b0d0b8661c8ca319d61ad4673857b04ae2e2465f8c7d01ba20f48df97ef0fe2491a080c6e500a61e0c33480b103aa150427f839d04560124111804f03ea1b9c080835d261a2f6c061412d86224902080cc3d0202311c12b8c190e7e1adc350812d185630cc62d8c4d05c2214c16183e30bca0bc420441d5873a08ac11181f50dca1b9c3c1837506ba309c0808c430a2e311c60c85b503a9311e35b86a1189d310e35b86a1188d306635b86a1025a30ac6198c5b066e214c1618c18984f339451485170b6a075419ccc430d4631fc6528cf519820b0419c8c269887308c6148c2f196a310c19b8c2790a60e4460cc3e31a260baa514ccd90d4630da1bac39d04560124111804f001e19a437387c90c96309c28a8e6112024b745149867186e335c66f83750d4620ec66c8c5111061fc44318c19237d31463cc804f0c96317cb2887dd291a3f6a514c515261a11d4b158e931e6205bc5144c278092088c027802f001e19a43c18e411c863eec0b781d5184e4c34b15924118be59443ee8c5098bf003c00985510a16127422d4c518b263eec3e492470c1a501a0eac2570b1e0754c304c278cd2012478b804f1f76390c720801700221b8c3728c51237e1fc43f29651184e161cb31858498a319a40248f171c863904058822b00a6013c00b80110026198437186e50dce1e0c1bd8c7d18a259443ee87bb248e0e5c306819d248206d4b684c5186f63eec613850b0b5206746ab4c278a8614142a884ad2466) (q (ReplayFast.packedGroup 6 0x4437186e5121d0b960ea812d01620e740298049005e19a437186e50c960b948f6948d214d0b96865924f1e4205bc04c88912e02241c27b923d11ca496a0eac0b100a6013c01786690f9217cc0ea82e5248e493c1ae8fc485cb17cc334804f0162014c01787c90e6e49047dd923f0c1a0b922e3c7b9314507562f9810108c602c4029804f005e1f242e381d50e6e3f547e98f630b26183428a96328e2b131c4b341d59fd23f6c7b581d51fc517e686e860d21b117ce33480490202619c244800f09c2154c5c584608b8f0404231864b30ce014ca4985c702de427c08084630c9600bc21988ff1236014c390873723ea42941ba90e88b8f02c422992790e724852229c73b06731cdc8dc412d8202118c05880530092005c01780110cd21b8c37286e70f06192c304812d188a0ce43ce85c70912114c25687b70b2259442d485f30866241447f889b123617e438a8dd50e7e05a486b90df275a3b1239fd07d1d6a4eb484047158be60404231864b005e171c058804f00921e0c37386e50dc619a462283390912005c0088453095a164430480530f92338cb1985151ed61cdc7b145f98202118c058802f0dc61b94373957b2fde338a2f9c04f0092192c3c186e70dca1b8c33480b1020204b462283390b8e122400b801108a61edc256879d2ca216a42c884470c12118c029802f0f9217cc2fc94072186501c17288d7098e49222fcc669009e171c7dd87371f8917ce28c953522a114666ea85188b8f192c3c186e70dc619a40808c4506720e7433084c388fe130a28cca632185130e27b868c8673040427c81010162014c024804f001e004c33484890ae2159c23084c3093a138c28583390a3224bc3f296511ab237546cf81691af514660af81010cd215c42b380130a1602c4304846300a6013c017864b02b61eecb288d590a2e10cc47f891b09e6380a28bce4902de363a19cc1010afa088c0ec8bac825b04042318049001e19a437186e70f06192c6128b8b0c3e1224270944c8203088c00b8011001e198437186e5020204b4314833906320c945628c3d0e2a2a2425685f308b50ce619c87e5044604040968779002659445c58c3d0ae637ea19cc04f0446014c0588101025a18a43bc8049002e004400986610cd21b943c188010eba1edc3dd8b8b09c2136c2fc96d1261a24bc0ce8be70d462e8a096c1010c7604b2170c15f125e16a4a4d412d80a60124170812d0a2e0ce423a84671a22171c760433980a601243348ebf1b1a11bc2e390be825b0b84024804f0cd204b419c85191d1e352423785c71f711466024804f08ea119c68585c71d210ce609682e1073a0124371833908ea119c68f85c709ee3cb438f8f2a867304b4170839d009219a4371851909ee0ce42378f210e3e3c7a28cc1010c1202c401780110cd21b8c37287c90b8e60b4723859111b50ce627b923d0e3e48ea096c2e10a32040430480b100a60124027802f0cd21f24325812d0e7e0b9423a83391e5d1cfe74984751f750b8628c81010c1202c4027802f0cd21b8c37387830f92192c17087d3184a1cfc7dd8fd31faa14542c996328e7f04043718223073a08ac33085c709ee1a340ec873e8fa70e740298049009e00bc33486e30c963d8c7af8e871a7210cc2e388fb1ec213dc48385bb91ca3da228bc5190a2d0b8628c81010c1202c4029802f0cd21f2417082e50c720402172d23f2182240c92042e18a320404058839d04560124111802f0cd21b8c37387830c9610cca498c2511f6057c48382e50b761cfc33c87d305c2170c27b84c31e5e113c92e47d38a3202c4330868d0b8e477a39fcc3d0ae616045a38a288b7702c41ce805300921b8c86b8ec50b8e433c47290e309ef13742e142e58c96524c0b48173291a00bc2198905111e23ec48392b702be1e0c37386e30cd2309428c8101073a014c02485bb05c213dc2e184dd05c9170e9568a890e1913de7618ec109ee02eca2f8e9e8b77014c02485c30b761c7c76545bb8a321c7c2dd45c384461de40808053002642f449c90848b77014c86e90ed0b8e239486a45198202014c024804f005e19a43e4864b0fa616ec28c89330b865234390873f0e6e43b2499c63b0201170e39b835da4aa0d7486545198c121f2428c84710866240447f92dd123647d4763816f0b8516ee3e981010c12014c024804f005e19a43e485bb1d2e3a1c74785930a2a11c4b1945bb8fa60404304822b00a6013c33487c908ee266c7df8f5f0b2647d448c89330b7616fc07180df03be2df24cdc4770fa6013c017864b086623fc48d872130061cfc7f347d3820218240588049009e00bc334864b0fa63f747de8e95098e11c469447d3820218240588049005e19a432587d31e723c6426384712bdd1f4ebba82230ef2040430480b100a6004c33484770fa6430c92484c711ae057c5a7816d245224e63f296510b5224de0e881568fa711dcbba81010c1202c4017864b086623ec48288ff120e223c48d97ed2c1a131c3e982e124c9243ec4484db0f6e59422e3c011001e1b8c372982d09b2171a481c59311b705bca03433982de14542c9831083ab14542c9860b2c65040608080490cd25dd419c82e12b9a0dd40ea8053009e00bc3e4864b11b6146421988ff123647d4763948d1d2d236e080977506720b841ba81d5016208ac02980490446013c01786690dca) (ReplayFast.packedGroup 6 0x1e343bf89bf13be5a844b189ed121e397a49cc423002e00a409d80f705f64624487c0c108463c840188425298648f2472c4231cae395425284930936057c0b781692196243c89a47d38ef2025c28680c1094600a421288e502be24e43e9926b08d258f447d92b7128e1ebc8a781570176067ca7f906e928f10949358017005204ec07b82fb233e510c8dc47d382be005c014842502de05a44a387d3227a04ec07b91b905f6510c87f49478a1a12942518493093600a4212810d02ae02ec9a5819f128e43547ff846929fe2cc4b1e49478052509c212813b0a6e36c475b8e631cfe37ac6bb805d099a4ffc055493982be1294249849b1e7e34dc69a816f02d23b2c76e890f8a6e4d2c75b48e58a1a29fc472950a8ef314340608425239224e43b1890f01761de49358f3f08d2542a487d1c90ec6243a49cc15f0a1a243c499c03d18da027c44a88ff14fe2394b1e490f8182108c212923d1e4200c48dc8c6d2829240e14287d1013e4b7c2e048e581821094b7d48db80824e72467c7830cd91f4e29f90868ef31d8c1bd8423237231b406091d5013a22544468425007a1de482f93671d651de604e889511fe223400b8029084a1de4796805b08ea4b149a490d48ef3119c01e97f501391d8e1bd84a3084600a4212816d02ce05cc05d87630ef2055c0cf87d3249e49ac02f84d1237200f413c93eb01351f4e01484a302da059c0b9877902b6043424980172dd618cc3dd85d50f0a3adcb128dac8ef3005c014914f2c4a421a3b1c4a3092600a48378fff202618cca76896e8e7f13a404985a5308d1c2625b94b88dc7097c23a8c9284f709ec8d7463d842a089401645f5820a0d2446787908be7204443845cf9eea3d8c0b28fd28b8f1cc439292268b772f7c1be839517a9145e5da917d177113d625a852d2c1d130e04a85a12ed10fae309839d928e04921bac8ff123655b2170c1b52aed088e01b847328f5075640986230b4a4ea4b4585550ad637d4ad3412daa0e4c42080c2d901aa5942058c1af1b6d00061ba81d7025a0dd443180010fe202c40298223009e04043ce8d531a76351c0b88bac820304b41ba88630c961e0c37386e30cd202c40808463184a004400b86e505c213d425687f1073a014c111804f0cc2171c49781d486eb192c3c186e70dc619a4058810108c600046128011002e1b9417084f5095a13e409687f10456014c02796db0b8e0674980839715ea3eca170c12d0c760404024804f002e004433486e30dca1c241708049020219a4244864b0f061b9c3718463184a04b43ee800f093a3204230879d2ca214041ba42e18be60404334864b0f061b9c37180b108c60004612812d0fba1fc41ce822b00a6013c00988712db615dc2b596510a16171c497819d26020b841cb8af485cb1454c0342e19f763efc7de8fb30c162f245de400180221b8c00b86e50cd2012408080010b9e12b42c882e5025a1f743f880b10456014c027802f00261b9c3e480bb0912619c2f989712ca232042e3850105c20674980940706ea0e5c8df860b23850dd631d886306bb07742c441d589862eb2000c3eb06ea0b9409687f10202118c058822b00a60124111804f002e00bc00886690dc61b9437380c30bea18f428b81730132225444b888d25ba51cc0008def1c260d740ea92028003098413c94c7000230740708ff28a2f4a6c82091a909ef0984a6343eb86ea04b43f880b100a601243348ebf07d604b43f880490cd23c3c6938d250202013c06185f509f20d740ea8f1a86eb0b940808463258a192c08084632926192c08084630f061b9c371866901623094172812d0fe2014c027801302be05cc4978d8b0b8e526a172c12d0fba1fc408084630162014c02780130cd2192c1728d9f1b3a430cb2882e129250b960588669239e0404231864b2926192c08084630f061b9c37186690162309409687dd0fe2014c027801302da38dc170965083ab004437180170dca12b409687dd0fe202c41ce822b00a6013c37396510b521414980819d2bbe0e5a096c78301621b9400b801103aa040427a864b0dce1b8c3348463025a309425684f729260b94029873906ea145c71085c68a2f14fc857437580221b8c00b86e5020213d425684630c96524c3c186e70cd23094029816f02d20dd42e3907486eb05bc6c3412d825a075417284f706ea04040588053002e00bc00886690dc61b943e484f5095a1cfc2c88e490a2e1ce42dd473f8202118c00b80110cd21b8c37286e70f06192c256873f184a171a39fc66900a602c427b85190dca005c00886e3095a16440ea812d05ca0dd401787c90e7248042ddd4070c1a480a1bac10108c602c402980490446005c00886690dc61b9437387830c96136c25685a706ea14642dd876306b916ee3ce87992c4e071c5d6437580221b8c00b86e509b612b42d3810108c6014c024802f001e19a437387830c963094219949317160dd41ae8c8111f614fc23089071a2a364c4728da689ef0754096810108c602c4029804f002e004433486e30dca1b9c3c1864b184a13dc26d835d095a589c6a98d3b1a96169c0cf93e71a7913de6a880b119c60404231802f0c9654240ea812d073a014c024804f0dc61b9439f8e872e0213dc2dd8f608e7f0b940808463009e00bc3e485150e7e1ce47d5473f8b261834b1942e5809e0b947cf435d802e)))) (q (q (ReplayFast.packedGroup 6 0x314429f41db968e14fc40481db106e112441681e315a9112629f81db101220dc5a381e315b10cb625284a3065a0fbcc2e41db901214fc65f8ce30ae633940ed854b15260ec421285690afa16045978afb135e10b419d8b512cf6220c51a844916b5076e2b982d303b5152e417853e889301dc224854a99cb20bc58b4ce3905e20ec5a041db8f3212942518017005216043c08eb70f8e0ebc0ed80f92bad32fe5a3853f105e2b62645cb17085a2d425a3cb471916109465f967b110628d43518b5a997f322c1d8853f16a232fc2be8afb085a15cc58b4b5595fe2d542168b1a99bf108c212930c948f29342168a4693ef280421689f6968f2d1c29f4cdb885a2cda541ca8301c62c1a06ed5b914fa03744cc4c19983220ec56e4cd998322b2a66bc77b19872f7c3524cc18946124c2ec85730bb532fe42488531681253e52f96692bad20fe41f894e996b108c8d54ca5969e14fa649c429084635f2648c429084622ba60cc853107a2d1259fc02b002e306411a485190a62cfa41fc83f168a20e459e483f90a220fc5b24c8b909214fa640c4291ec931fe251877f17e9078629f8017005203dc07f81e10af62e2a63ec3f12e1931ee36d8a4c98e3005c00f81dd011107f6249801703f9316e08182ee9087278c4ef884313a9315e00b802901ee15d407f43b18762108c904493398ae24ca60ed85f23a1146628c95e4906f307441b8b45105a2d0241bc83710862da260ecb6116ca20c459e41fd83ae02920fdd73b03f607f45434c0d894a124c21484230de61bb41448c24976b10049814b31a1ca408a57ad7751c811ae60e780b48d631ac435c8b4c8f4f10a42128b49133a28aa1d8cc0d0a7e129421484230936109460e87390e3e384490383b117ce0c741ab87a70d223adc3868ad10f6a21245ad43b1884614fc39c8e11183a3034214842507622d3c5be989b176a2b9c4ce8c5715ea2b3a573cb590d522d221d8c4230a7e1ce438f920715ce1cdc8ff8c1d181a10a421283b1063a0d4c348896792ce2d62573c4a50852126c2128cf88763108c708853f0946005c014841d017e626c5738fa317164e1c1d883c316620784319815b01ee1462628c1e31715303634b853f183a3034628896f0cf21294211849b0e721a7c7088c3315aa2d34578871106a610741218ae7043e09a260ec4a5093656fc60e4c5197ce316c1ab86a31439303629f8c510f321f2c5ef8be718b61e9c60686970d46212451586e71469314634b8af5880614fc6288af498b70d6c5f34af58846109c5a78b4d0e722df43738e111c262bd2628c84f0a7d1a963cd87b51d6d1a6e19b987a8d331a643528aee8d331a6c34c4c4f950e2c2c4d18b230676147e070851e989b16cc4ea4c4783ae0f5a622c423084a021c2444c438846109471f867f1ca530ce2118425240e19fc8fe4c2b884610947dc867f1f85309e2118425239619fc8e94c258efa19ca34cc69915ed30762118d80983359ec1164c0d892610a421184272a5e19cca3b4be7894a124c5628ac90efa1bb25efc3190ea22b225eacaf717931ad450f4bb5894a124c214802509364e043da8a06971b56fc7294b8b97162cf44208b409717211c4268b60971304ec07e4b7d96fa20f44278b6496fb2b7441a8ad4969f2d1c56c884115a92d1e427884916c12cfe4278b3c96632cc4420884913be076c56a4b3193c62d840ed884f15b12bd6a4387b52ca12b9e25284933141298e40e85c294532c1c27c8ae09377275427c89ca933700c44dd496f8d3e1a8c51849678d6a28b24b1c69715a1251e53b8389153524e6a6a8ac2926728ac35a8b4c91cb2394521838514ed23961bf837d1479236e3ce832d06621e6c59f47e78582290a34ed4c727ee1a74a4942038016080a3e9c465007a544229fc53f0ec71cec8dc453fa3ce1d8c0608425017e46e429f88db0fce1f4c7f547e79d3a5ad47e8453fa37202ec3b186390a7e0304212803d0fce23942318939126646e4252849330da3a1474195d904c24a44c358271314231b249ccf2d1d664cfc7a348e5818214fc31c876301761f9c8dc842511ca3cb475997ab1e8d239631c80c10a7e1d8c05d91b90fce00f4212847511ca24ce82f9273121f0984ba248e5884a030429f86390ec602ec3f384290d1a11d4579867f23ed1f9e8dc842511ca243cb7e803d084a2b844998aeb1272222c3f34939807a128c24988932d8e58d4abd85b52515243e01e84a5093610942318933121e222c44488932c6a49c4bea9070926741dc7a248e5a372126caad846311ca222c77f890f807a10943f3c2610fcd239601e889311fa57ac21982710c9635e23f3d5bb2722417a29fd1b9018214fc3b188db084a1f9c05f8fd11d3a5ad47f548db806e02fc74e47e78ec614fc3e9c0c1094a126c21280bb017e3d5c7e88e9d08d200dc13097de8ef3058c46d47638846475229fc50d002e00a43bc96250a7e47243e991b90182108c7908425247a1d8c13c941a8fa700a400b96250a7e4724499876382be1d8a29fd1b90946064cb7587d30ff603042148427084a14fc3f38e631a6e3a0423495c88a7f128c0c996eb0fa60304baf8d351b5614fc53f47d38852108c2138e551cae1f9a3bcc0c1084610943bc87d3247a3c8492788e50316432cac08895111a4ddc8dc48e58ef21f4c211924f11ca0dec21389390a82) (q (ReplayFast.packedGroup 6 0x20362148427262e1e242c747b3828e1ecc3598a8e8f6710a4211878b0f66089c33947d78d662d823d9c78b094a124c214842317e11da63c48bf4878f0f1c64d43e3954610b4556438f939e10b44ec425184a204ca1c6c7830d4907fe4fa8d4715c9051e0a38abf17922bac252849b10a614fc0ff886f15fe0f8c1c682c5057a0b0c50f8a5d148a0fcc4b087d70fb61c3454f8a7b2f921ecc6d3833713ea5a4c406438d97922bac0a38abf10a614fc0ff886f10e21dec57f83e32db6126c24984fb0852109c6f7989d0fda1d943d687bb153e0e3c577838d1b4e2f521c7c77b190107fe0a38bc915d62afc429853f2db6129424984290056005c213801f00520e3c57d88730ed2238c45786d30dda31ec3be8a1f262e1d9419f8a9f0f5a0e0c69488f312261f540ff87d90ee62b842d785b714f607f407a89c8915f051c5e48aeb157e214c29f838f10e610a421188af15de28945eac6ad143d28961f9869715e5238e1c78769028e2f245758abf10a614fc43996db0936124c27d84a50852109c16282bd143e297463d83ff0dda578ca9f881114491da60a38bc915d62afc429853f10e62bec24d849309f612946f782c5143e31ec57786ed0db639ba1c7c38f028e2afc5e48aeb10a614fc42a8d570d490e3e5e48aeb028e2afc429853f10aa2bdc6f782c50d3d051e5e48aeb092600ac00b801f093600a41c788e307ea216429f84fb0ed20b5418c8def153e107439e81cf03ae5dfc6e289f5028e272234fc69f143d238e1c78aff17922bac41d853f10c6238c5ea49618852109437c86ff253a2bca471c83b0a7e218c6d9476990b21a9429f877b109a2bda1c7cafb17ce335c42e8af70ed220ac6d081dd132e34f44b088e3094600ac00b801f0052073c0eb89f51392055c1c792a5153d368657d841917cd335e66b8da1143d375669b8af299af2bec5f38bc910d20fcc63d8cd715e5369e1be837f14f61f6c5224bc99792369c6d9caf70d3f10a4212869f133a2bca6d6c21f0de5369e5e4835b1b4e2bec6d5c8611589369e5e483f315e61f2463d8cd78d2e2bba5e4ca1f17922bdc66b8afb17ce216c6d0cd370d462bca66bcbc915ee218429f8cd715fe20f412b8abe969b2c4c57b842d1699367e4cb842d1345355e21484250ea21e0c6ab8d8c98af087cbb84b5796ae315a6cec2d31b331e1c3b24a3f872228fa478c7992e6d1c6e3da877b28310e368df838d238a23c438d969494b32aec1bf8a5899b30f8c1ee8aba90a32144565884d15a9306660c8cd893d327a451c4d95802e00a44e780f9125d0d5600b802906a92b062118017084e00a45608540906b20ec41a8b3c9b271e143524d8d8852109c4b389330f3a34dc3c1932e9b0320d44268b449a6f10a42128d590d191c0e3818d3693d336042f489e89b170cc4192989c9b03177c2f28d47144535f62ef85e51a8e2c9a6bdc6db162d35de25284930dda53e43794d1f807a535a3b6c76d0559113e483844e946b347c51a496792de259a100c20112de28b26adcb51150e0e545674d59894a005c012801f093600a421292ad0c8a1c326abc99d15cd355634f8a529aa7129421486dd04421e2c33a4d518852109c1699756867b264c53b8ad5158e0cf45614a439416251a51eca43072a28f24a3cd35128d352e3cc879b10d52b9e5738d498d2e1a7c5a64cf3885233ca2fac31f2c450cf607085f4855b0cf415696a09a8f109c21281190ab934f61a487909a7748ec235924496d31a643d38af30d5e2d622fecb47084e109408c855d0c4217f25a3cb4717ce2b620edcbe703b62da263dc4a5092610a42118c250efa087c5f846dd8dba31ec52b46dd8dbe1b745a84d398bce2cca69bc70116b929a637f8a689a6b0e541c18a729a530f741c184089a3f285c1ca8a1c9a3b1a8c5a44c258852108c61242018d6a0802492c59d12493456253954a865b0fd41964c198c123062689c0372c05171e39e85c69a23064cb484d0b8eee62a2558c42731110e6e30d96a286770cec558431587360c52590c4bf1641340e242961099f312ccb80477f89de1dfa643c399190d33d641e8d0299e300f42194ce589c6402a671c4d92de90e3e1c7988e86d3185c1b44cdb89ba556a65fc4b126e9095e3bd8256994b138cc414c5187ea57525f3c7c902492cfe23b973095075b6cb364a4989a25fda509c4951a39275623397f48bef12542fb49258eb6552245ac48529991dfe36995e28bb712ecbf445b98f3a5f3228ec4712d550d963c48364889309cca2a43f3885210944ce4201885210944b7869116b107ee0fd8a2b142e080450941e199b62c1a092cb4703c214fc0928847159504960ec81e1168e11242b98ac30ee215a456383b10946124c4e385db0b72077c4e38ac309fa005c0148425132603e406f90cf0a3a24942be88b5157e11a409241e183c611240ed84a3084e126c21281e106560c8c1fa83f307de0cb42098b451576284430287810aba2a5c59983892ff10f0e070930483fb108c213877f0a81078622481e103fa14fc1e184a509261bcc59f82768787211c52441e188920d5c20e84a309260f0c9c385d903c231fc1ab853f30fe2f9c3be884713aa2a0c59b8bf30db6438259fc7cb167d20de2518493002e00a407e85d3033911262248ca4905b078c0eb89d49013087c338454b87de0d2c1d7841c8893) (ReplayFast.packedGroup 6 0x46a40b590ae85db07542b880dd04021eec3d681e305620bb2198c1d50052005c07b857101ba08043dd87ad07be078c158834306ce0cc2176c57d05d90d9e3f087df3056435a1a1c1d50052005c07b857101ba08041ef873d0e6a14fc3f087dd0fbe420c8e2816b21c10cc62be853f05db0cc417681d10cb90bb61768ad514ee2a6c4c9876b070e0d9c466833a85db0b2c5bf82ed10722a5c1a189b085db2a3c559877705da23341b3465d941227cc41c8a108403075400b8029040215fc07b8571085a037428ed7751b2d10b6014801701ee273c4df89872eea03846cb433196362c4c41c8ac284030ac46ac83b903aa108c212820106623adc3c1848903aa021c4994201884a075421184890852109434a83b903aa021c10043eb8f0610a4211802b002e19b433987f10dce51ba1efc4a3005224da1dcc7990ef63ada1c7c8e5153628fc53943818926005cbde80a5831e0292181c4290846574a165c2bd137e0e0453942bd87260df44e142b7aeea378a158c1d5188a08e411f838d126508fe00b8025003e00a421283250c8a080211cc77b10aa330a0eac425028e099c3bd81d51b921a920eac147084a35841dc8267094a005c00f849b028602241f9835b0e1a07520fec1cf0c090756133877b0f32051c2128ac90a3a627438c8d428257099c1818b47057a005c00f81d503a602240ec8799028e10a421384251b921e943b281fd02560e3cb44818b14bd04ae0ea815f06062d1c15e80bd084a051c699957b1132231c13387990f4a10a42138dc90eca1eb400b801f03a602241ad83f304a6071c03a882b07d63094b9c82690472090c11f82b7056204ac3ca8b5b151628141ca8a32856f0f841ef89ea82570ac41a0812b141a28044f7876f0ca20e54b5942b1934626bc4c782b70ca2197419b96b282570d04519810304fe04aca7a82b1115908fe4c98a7714b62b444f982cb047d0fae0fe8303168e0af4212814704ce1e643d28429084e37243b28017003e07540e9808903b20e3e6fa881510dd0ade4d78395131d07f61338303168e051c15e8017003e07540e9808906b6071c03a882b00520cbc08e82690ac607f41c787d5028e27dc49c8a33056d0e3e3eb821f191624e46ad8395085a29f20fec147084a099c0ea81c703a6007c014811d0ac60c0c5a382bd002e02241ad832f04d202f46998075105612942498221043627dc49c82b70dea28cc6a18285148d075615e8017003e051c21281430112099c0ea80bd094a124c63d86ed1a86354c10d829283c3128c24d88130bfd075615e814306062d1c15e80751056099c3cc81470852005c213801f093600a421280f7198207f4044835b1b921e9431d85870eca07946a385df03aa30941c78c8b056e078406e8bf307d50c0e0a38423002e00a421281dd03ae1f6420c830301ee4c340eb826703c631fc2518029039e055c24985d9028e31c405e8c7b125e0e3a181c4150832073c0eb81dd04ce0d5c3cc8147002e007c014842505a61e04181830501f2158c08e8d611bea31c23ecc4a30052075c0e7815703c607741338be703b628343e58b4113c6128c24985d904ce10a400b8427005203dc5498c7f0fb22c5c98b8a51156d1f6613381470ef61df464547d598f6099a34dc7730d3622143ea47d78fae2b644e48a768faf1f5c549839114ad1f5e1cc8a3c8f671aac53346b1828e24e441e8b548d5f0b143f3469993720b144e345fd9926108c015801712c1172e21184250c6e4c32133c267028e34dc35986a116b1152641a8d8116c9102642888710a7d0f8e21484250d621a645b487a7133a1abc51843c585b62d1469c8a1085b70b6c4fe85e513f10b6e2f485ed163d0ade6cf899884cf0b6c15b82670852109467642b789260adc24d84fb171614fc4398147084a31c46b042db856e051c31d88ae857b337c0a342b784ce1e6c25284930846109c3da83a1057a215c15b87850b961ff44008b570a810ade15e88570a7e0adc133884f16990af615b840304ce1e6c0a384930852109c24d84fb10a214fc16d82bd1b261fb40f084f1237e0df450583e28773051c2128dc885b71e6c3da83a104ce051c2128a87085a29f46e48d92856f0adc16d43a18852109c6ce42db84ce1294249849b169a2b546c983f510b20c646f7853f0e66078c20e84fb078a1bc47374267828e1acc133838d1bde0b6c56a81e305790b6e3c1842908460b141618a3118ae294a15ec1470926126c21284fb1b91099e0a38429084e1ecc16d83a111c6287c13382b716261e2498b81d907a50ade359814684cf051c1d088e304ce1acc56a42678f66051c1d088e3143e1f5c5a782670d660cdc3bb837b057a26ac20488f511e6234448982ed1a1614544ef82b70fb22acc1dc89f4881310241f081cb14110af619b877701c21522133c1470f660e844718a1f0fae2d3c15e82c505861acc5298a6d1462090c10f8267135617f44f8956684cf020c13345fd8a1a0dec4d59563141217f42c54a25857a590250fc1470f660e844718b47144a2b6450f837d14162ada512c8e3168e0b6c5218a1f88e218dc8df49f58dbe294a4e4c2db073e28f24b0c22d0ce1238e42f88af97ce1f5a1d0c1470fae2e2c29f88730832051c23883a0901b1064439476989461da21d0cb8b0a7e21cc24d849309f61ecc8df83a10712077440681d71385))) (q (ReplayFast.packedGroup 6 0x31ec606828b044e4c5c19dc33b070320dc0e3815c867700a400b80fd00ee128c0ad8d95125e0cec34c94931eb5099e0398077168e10a4211849b04ce04ac3d297d70cd90d56211842925e601cc03b8b4709360d54beb86372dad0d560398077168e5874095407783ae01dc1c082390af201cc2148423002e00a41c687890ed203dc1aa83c31aee4bca1e1c4a508520ef417d8674871b0e0411c82010aee01da11cc0730926126c11c438180ee15cc2b8826686cf273c19dc0dd130e03844df43218db6268a176c5fd040108fe121871083b7076c58b89e30b6a2d020edcbf3189a273a092c0f9243e1c8c94440f98e5e1c64910407780e6128c24980170052078c0ee81d70ba603e403b841917ce2c5c4d789e31682037c2da90a080ef075c2518029039e055c00b81dd01f201cc24981e30ba6076c03b8403024a099c11f892f10864d0c4c389df02060bb43548c9313b104960eb84a30052073c0ab92a5002e077407c81e310ba575c092832083b701dc03981db181a22fa0edc493094a01cc25181db0dda075c01481cf02ae005c0ee80f903c6174c2018267171614fc20c841b29f208fc4979343130e040c176423f8846109405f823e8643128c01481570926174c58b89e3156e2d045068a511525076e24984a50de501de03981db00ee219c13384f9188a0c0e69b896680ef01cc249849b00ee08e627d812a80ef108c212823900ee02142444077847201cc25184930ba6108c00b8029084a075c07c807709110bb64ef8987139e23144df42bd8c0a38d42ae407783b6100c2518029017a10640eb81cf02ae24bc6ca882d00ee4d0a14bc799094a128c00b802905a61e0475b87c7075e575c0eb80f8847b3474515423980e6128c24985d308c6076c2518017005202fc0ee841903ae073c07c8157125e36544da89bb00ef279c1f289e280e701dc0398129040310a42128ae7133a24ca0eac0e10ed904a62148423119d01de12b82390252129400b801f093610940ea853f183213e42c085730ad2051c35888832cf61c340448201107a28744c98ac715a201dc37f88f6840328e43538b5c83ab07541a1879900e604a4214842710c21fb46f783250632124c24d84fb105613bc2518423002e15ac2438d371ab209b42ff8327052e346c51c89e9057907561a1877b00e604a42778493093624ac100882b10c213ec640856b0b0634dc15881d515ba2aec5998b5d136233641be8a59059a041454b87db14720b1411e41d59ab234dc0ea8b370d2e2ce20eac4a3093617fc15e83c50bca075434b8b22857b0af437f8aaf07ce185215ed2250e5e4a3a158d1c50e5e46a214bcacb058a289a100c073100614fc49581290c5630620eacd7d167101ce094807309f2099c3cc877b10c20d0c29f857303aa1a94c4d829706a20d5c1ad86b10dce08041c791a8852f04a403984f91b56099a100c6af147220f450e41d5825201cc27c826710c22f7a039c1d50472080429f81d50f3604a442883f518a201cc1c6989b266e24ca039c0170936109419280bb01820a9c039420183aa1e6c0948493093621546c5989d09f6121c00b8029003e00942128645063209b44b341d58252124c00b849b03aa1f7427d8d8b04021e64431834307720e8418c8def090e15dc2b5858313ba5ab41f58e231a36289c50c8a23143a285c510898913d20df41e14201825207546c58493093613ec69b8297313a0c6410042979a6e124c24d84fb064208064b381fb810e09b20eac53f0a920af429f4129856204a417681d5183214fa0eac2ed040204a415881d508c61024b6d833b06620d0c0fd87ef0fba62741d09775237e399c1c785772eca028c6cb92c51a9907ee09482b105da10240ea8331010e1dec100802b002e07ec6408233078e08c20fdc12905620bb4204834303aa0cc4043833b04020c0cb448297071e07ec8ad429781460a5a1a1c2d50f760ee219dc2ed02525b6c158840904020754214802b002e109c1e683cb0fe21fb464882350702021c0fd8dd885db075c10042bd84ae3062100c423084a0754100823f817a1222100c12903aa08045528577040204a415e81d50562128c249823f0a9214fc68881d5056204a42a4853f0fde021c552878508c600ac00b8029294e0bb419083eb313208cc14a81fb1a7e376c83b8de685db3adc3ef85490a7d08fe043823e857b0cc40ea420182520ac40ea82010a7e0af40ee8583107d0af609482b104020af40f2853f04ae152215ec53f039e3062100c12905621294251849b057a08043ee87f10fd20bb420481dd039e181419d989d0f3e1e74adf83c5229239f44f386ff13b50cee00b82d32f362b04497842c85db005c3cc83b907425dd4bcd8ac11b2e399c4978515139d0af62518029021a056c0ab87bb039e0ee4204420183aa0ac4bde8201010e10a42118d37057a28b434b896f14561dec33642bd83aa5ef40438085056234dc0ea84230852005c213802912ce1e643bd85770cda03e468e892f0ca239bc3f64201810e26e469b86a313b504a60ea857d025200a40ec81d50afe005c2b880f914360ac45be863b0a7d04a60ec81d50afe078c10082ed0f7615c44e789bf138e261c3bb82bd066e0cec07088d3263a0cc403a81290ace2742198c423084a1222176c20107be075400b802901ee15c406e833105da14fc3f087df20ea) (q (ReplayFast.packedGroup 6 0xd4c13682430e22309a072c7a51d6d02d621180732399020e59892ba80ef01dc05a80e5057e020c03b8073076212942518423002e007c01484250f321e943d485810ad2216c4308eb7261a34dc6ac87c7011208e40ff82432f920fdc99040b58852109435986a10d6e2d644ce8a308107124c24d84fb03fa01cc1d882bd057e04ac16687a51d6e020c40a832d10dd020e214842503fa0af4249849b09f60afc095807307620b343d28eb704ce1a3403b823908464c3400b801f064207fc40980830b0e02246a38c7b016a2cc43d942518e42490a041c02b003e020c128432183fa0af4249849b09f60afc03983b1059a1e9475b8267084a108c03b930d002e007c190813326b60222190c493093613ec212842300ee4c3400b801f04864c9a166c493093613ec03b8073076207f425182bd057e04aca5e86b300e6108c1e38b3d067648fa15fc07700e6108c2128e3d08d6390215ec79f1f1d04ae03b812b1d6e0ee43c183e28257109c03983b108526274249849b09f601dc0fe84a30846005c00f84250e961ed4986866d1ab234dc0958587011208e40ff97c9057908e60398423084a34ea0ffc70314d229c2095c42508464c34041823c80ef01cc1d880770c760afa03bc0e500ee01cc1d8823902566274352812903fd0afe57582390256039403b8eb703fa2b8403983b10946124c2118afb297a16cc15f41ff83fe2bba11cc07307621e941e241ff8d2e37520fec07307620e340fe87a50f122bdc3548aee83fb0e340fe8573078907f611c838d01ca01dc75b807308462bac1668d9315fe07f419092410bca17a40ff432180e60fac1d841fd871a08e407280771d6e0b3403983b1313a2bac0fe860b06420fae0f08563078b2bdc35a869e864301cc211872d24a10b361c68aeb0472039403b8eb703fa01cc2118267059a0c84305872124a50c8611c838d01ca01dc75b8423084e07f42d7854115d62bec2db89cb01ea01cc1d881d702ea062c55f886f254a34d48df42cd80e60ec40f088132a81039603983b10926126c07241fd80e60ec431d80730926108c24d84fb03fa0afe91f80730846099c390924c83fb0e3457581fd00e60ec44158429084e109429887df15f6099c15f857b0ac61a344cb8ae503c22bcc3cb810506422bfc42e9317157e2a7c1a082cd07ba0e0c20588f50d062292190c0730846179437f9252857f0e3457d84a317ea01cc1d8882b0852109c57b887310d20afc98b8a7b12ee2a7a0fec23900e6108c24d84251c7a3adc0fe92352c7248cc1338721247507f611c8073084a108c71e8eb7071a0ec4251849309360c8427d8aeb2466182c91b81e11026158c0fe8408871b01cc2128423071a124c24d83c509f60f9e91983df8e7647f21e2c42500e6108c1c68e3d04720ec42148017003e15cc31b857507c64c34044878925e60f1475b43c789e22cf21c6c4230926126c1c6857509f610940a1930c871b124c211849b084a0c8427d930d08d60e321e2c07307621294249842908461f7437986ed043e19ca1c6c017003e0224249849b064213ec11c80730762129421484231c820e3429b8eb7078a4bcc33987dd1b590f16211849309360c8427d80731c8208e41c685371d6e0ec41e28d93313a490c6ac807308461c6492243c58926126c27d8073094a108c3769243309a099e039826707610e36211849309360c8427d80731c82005c00f808904721294860838d017a02e47dd91ff209600e41e286ed248658d438e8891248a4adc95d829b07e61c421e2c07307621da463d81d710e50e3603983b10846109c3c285410fbe3ada190c0730c760ec2133c8111ab108e603983b10846109471f812b0472404431b846b1c8508e621184270e9208e42a0812b084a01cc71f8493093615d409f84fb1a4e11b4721423980e60ec431696db03ba40420a3c321135d04ae03984a50846126c3ce879b2b7e2bcc57f86ff1ca501de039842315e901ce0398077168e0e340a380870255051e0398077168e099c0a385cb0471099e1c6807300ee2d1c252849b08c60fcc1e28873066215dc2b583c72bc20f9c13387110b660f7a133c26700e62d4434b8b5a87cf099c5858697161d0f7e1ef807300ee2d1c1c683c510e615dc2518493297a094c25282670dda109494492691e7a1944aec96530f4d0f7e1c6807300ee2d1c1e288732bc2118c1f983310aee15ac1e384a3092652f41ef83eb0b6603e41f343eb961e1c0453043df80e60f7a1f3c07300ee2d1c1c683c510e615dc2518493297a094c25282670dda10949338f3b006e53921efcb5b0e0229ba1e3c42900ee01cc5a3886f084e21cc3d2931704ce20ac59b8acb16822ce45148b1f15521dbc36d87950c7e13f416687b1070653121e2c38d09f231121e1c60b30450e36133838d028e0f0c2be8932878701cc03b8b471a96099c214842510e621bc3d2823d0d221a3419288111d6d08f611e86970d5a28b21c6c07300ee2d1c231812b825618dc11c435589f221ca133c07300ee2d1c1338c252855099e133807300ee50ac5a3433b962616cc5b0426784ce0e34622857d0b0601cc03b8b470f521e94640846306aa128c24994bd0c9612942148427005221bc60686f3262e53e4145833a871b099c2be858300e601dc5a387a51902118c1aa84a3092652f432584a50852109c0148bd110de) (ReplayFast.packedGroup 6 0x21540128d371ab202940158e50814b007c201801700e60ec405a83430f3210a4213989d0fda02943ed82b119360b2a052c0b500e60ec442a8d370806009411e4017804a02d403983b10f3212942498429084e1bc405287ed00e60ec405a84a5004a124c378885500ee108c69b8d59002e495c015c23d03fe021caf04017816a01cc1d888551a6e009403b802b002e038411880872bc204a2070c0b500e60ec442a8d590686108cb44838f0e3248aa052c0730846005c7268b631bba02945264025816a1dec1a1879900e60ec464087dd03fa1b9c1d0838e803f007c16980b50f321e0475b87ad080601dc03983b10852109c2be856b10de0784133931700ee02d42bb857d0ad600943cb8429084a1a3425184930ba6118c039842301c2493491d8e4f24a6076c2a2854702be03943059245090e02fc05d8f1f1f86414c27b920681cb2ce455486830cfa08da070c077016a15dc2be856b004a1e5c21484250d1a128c24985d30b0601cc21180e10cfe19ec3408e3b246e48d40ed815f01ca2aa44cf8b0707ba041473240e580ee118c0398423084a182c9198487017e02ec78a8c2b209213dc61940e18946124c2e980b500e6108c5ad8b39161e2abc38c85b30706492c6069228804b10a4212868d0946124c2e9807308462cbc5818b1f164e16cc91a867f2499007e05a807700e6129424984230056005c24d8425004a039400f86f31922038436e8235010e578491c8f1d230a1c44ba5925681cb100c05a807701ca1df46408c0d0aee15f42c1802881cb007c13880b500ee1294249849b0dda03840438583188a15dcaf0871109f2037407c815f0146039207cc0b500ee128c249857d0ad6174c58f8b2f160616cc07c40e1803e08f2012c403016a01dc03983b10852108c2138425004a01d424484f90aee160c3d2801f10de037498b815f005230341e88c8104e2028c070823d01cb01cc21181fb1f810386039872f196900a6214842700e60ec44379317094a124c01486f30fae320436e91c48053037401484a301460e0206ec029002e03f425184930ba601cc21182ec804b150c20180b500ee01cc1d884a5092610a4213801f004a30343768c7b184a1df40fa85770afa160c437931701ba100c35182c516b6251c8d440dd9312285cb398a20804b007c01280dd00ee02d43a58c8100e6108c00b8029084a15dc2c180fd189e08f40438f1d1e3e3c5475f81471af619fc0708a8a81bb01cc1d884a509366012012c0b50f3201dc03983b108461e946408eb71a4a021c11e401f816a1e6403983b10852005c012801f0052109469b86450d1a0c9440880e4816b01dc03983b1105612942498423084a02d406e8239050204ac3ce82010afe13e4376886b2cbe159c40884891d6e354403a85710ece0cf45bf82db060626ac547851f16250c0e095879d0926129405a82390dda01cc1d880dd10d6109403b965f10223544100857f1056108c27c8571091201d42b382811d6e1d9c19e8b7f08220fcc3c8896b11621ad450a8a3514490b6e03b82010ace04ac1f98a230d6a2caa100c23901ba01cc43983b0825708e406e8073076221cc0958b5901ba2b4411c8b5b00ee15fc4d38571161e0c5410042818472037403b80730762108c1aa8af48473037405a812b03fa0b6c568823905a60b54545837d155d08e609582db04722ce405a807307621fa4251842309366274352879f257e2d7459385e51c9508e606e80b500e60ec403b842309f22bd4c4e82810e4208e216dc0b500e60ec46c58cf281bb02d403983b1084a03746c582db07e62a2449942db80e60ec406e84a510b2126c386812b16ba02d4432842305b662746f787231ca10b6e03984a30846126c3cf92bf1c96073c16d40dd816a01dc25284930de61bb406e836712cd03761818493016a01cc1d8835d10be1e6c25184290846005c012801f00521094346864510220c9475b83210ba6075c0ed833b2186077406e435d8696129424986f3077a35da181c35d06060ee21aec07700e60ec427c8868860701dc043830285db03740ed90c2859b02e4819420183b2276a094c4a509361c34039842303fe474a05ac0b505da02d4095807700e60ec425184930852108c212899d188a293c27c8b39040204a49798b5b297a2c3c36f85b3249502d62138425059a34dc03983b108521a3440b80170052007c0128645065e1574192842300ee0fcc05a84f904023634979835d10e50b3657382cd12cd02d605a872d00e6108c1e2d1fb24090ee62118425091201da1c6ca4923ea480a0fdc423084a01cc91c807708c6094c0438f1d00ba00c49748bd2825707ec0398423025647420fdcd4900ee07ec4b78367810e4e0a19dc077002e00a4196c0ff0af203da190c4a509261e143c486ec81bb03741b342cd88462022095cd490da604ac211896f0ce2087c6aa42bf806228ba140c073094a108c24d8b8c847301dc03983b10846390c27c96da825704ac6a440a580e6108c11c91bb04e2124c00b807308460294b9e423980e6108c140915c83fb01cc1d887f1084638bc718989c825709c409581fb80e60ec425284930852108c213849b12de1bcca4387830fe208840fd95bf1ab2627442c9317071e38ba0fdc0730762362c03b8c43313a0c640fd412b84e219e403b80730762129424d81290bfa021c622863710e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5eec91195ff11422234bcb9499044e45da338c2cb016e1cec0cb903d00ba00dc57e9223167e57fa336c0bd0c7d065e1658197009a5244af98dc3097a02dc31ecd7f0be3348c4d9958a8b9723eca1642cb88d60b2a29fc0b7203d0b2e31e82cb067b1cec8d842cb817a1cb40c4833d0be20b2c33687210e76489c29f960123ea1cdc2e5453f898a108448c8917256e241c95d85dd053619e4338922314ca5efc29f911e8ce3017ca1e8ad3221919b639691d0859717c4165865d8e761cb48bb42cb80be1c842f8873b0cba1cb48fa87371e16488c8dc978311120b2c913465d92362234a4c8eec8be30cf405e85f10c8b0624a4845f18e76017c3909775032a12fc04885f122da376c8bc8a85304245d48fa89170a6a4adc0be943d21e117c639d84bf01221c84bba91ab1dda37cc8db8a85006a608416d85f0867b02f419e86450e761cb490f4645867a13bcaf186450e761cb481e464facaa543a322c33d098a1c8431f83a5006e1cec39687372ada47d4371922722ee172e91191b90c12172a31fc73b1dd90a5e2738296867b0cf431ec0b70c371cec80f45fd867e16cc400433d831252442fe833d1dee00dc39d86e322e517f63908efd006e1cec3719178867b1b1c19e84e7067e51b448b956d0c221d8a19ec6c703120cf439d85f1a3ea46ca19ec4c5122e0e9495b946d29fe1274273819f26a23be419e8ecc8bd33a94af18f008bcb596c9d945cb8312292440b8497094e1b3cb348957039e20122dfc46508da3c622d9c4e70b6516de2d283f28a7f1aec29f45b38b4a1b3c1f94583abc6492a2c0c6c728650eae3f78bf7075515fe364842e8af712242c345758fea4bda225c7950f2e112a211c0cd29da108a2b9c4e72b824afa2b4c0132a2d152627384290a8d04f67028333027a59e22a3c4e72b7e4b441f943ad84e60b8c3e783ac8a8b5ff49b2834f2d5114fe047951c8a3f11c4a17451b89ce298a00bc0170c7913f600b873e89f3005c41444ad802e629a252c0171abd128e00b9322822f005c08b424b802e092a08dc0170235042e00b810a8937005c96b4493802e527a23cc0172f15116600b8d0e80c3005c030442f802e17c2216c017153110a600b87b6884f005caac4425802e55d2211c0172995104600b94b08817005ca394409802e4b2a1fdc01725410fce00b84ac87d7005c949402d802e00b21f1c48526f10f1e3fd83bc878751b447d43bd898a0ef413895c3130a563428686092e990ef6b9289192ada1824b8a43b9ae46524a1d8c0d32ca10e8648488fd19e10e3e14786f08703561c2174377ab5650f21b3cda914261f7c58c85d486bb4be42c743558a2a16f21a1c91f23e90d064c58916867f1b1c52440818f9e18440409600867b06941e1433b8f8a0dda19bc5930c1616fa198c05d0b3623bc30d93ef033e150c0558adb2afd0b2e40b82ca81b700d448c8917123623f44468433086201f40fc80da8643058cbcf43158bce55fa181c0350dc50bb63f985d685b7245c48d8907111a60eca7142d187ea2164aae42cf8c165bca165c05d256e241caf4957129c50ac647d8905120e223c37d4297902e170a140c4ab092e1faa133c59b2a790916138824484a346e43169720849f26548dc424984be5432122d7a9237108f698d93b1293108e6a9591f4846f1d3c2d642318fba50da100c58f01f216320ffc017019a015401641fd8e160e8a0fdc1750e09078616782d110e9076e1228a88828f129ca1a412b834a13540b494a082531e3417441058a0a141ca478bfc81f31e249b440e5806e10da070c01707f65e2c4d240dd802e0924127802c816b215498140a5987a4b8cad24085802e4dccc09882680ef1df4299964c80e700e4141809e805712bc24197da805311ac35185dc804b1364257847908b6558422c401f872a1a6a00bc0170ece01cc00f86d31902009469b8d5900522d243978c328053007c3278016804b005c3b38077016a007c3698c8100e60ec442e88552c3a005c0128b510eea2c5a012c0170ee21dbc585401f816a01cc1d88025003e21546ac401f804a005c3b380b50f3201cc25284930846007c3768e4d04ce3ada00fc0b500e60ec4252849b084a170c42d801e804b02d43cc807700e60ec425284930846009492b8e51313a1bb42be801e804b00a405a80730762215421484250d1a07fc015802500ee121caf0823c805300ac0128017016a01dc03984a5092610a421184250dda48e42bb868d0cfe2d6c3b88b0e804b01dc27c801f816a009400b876700ee3204606801f00e60ec42bb87a91aee00a2012c0b500e60ec44318024805701dc05a8331010a005c3b384a5092600ac0528c0d0de61bb461282270aee15f4014c0dd03ae00a2052c07308460942015c42300e62bd405a8799076262741284017816a01cc1d88017005621544318025159e34dc4b1402b816a01dc03983b1003e00ac433885d0aee0a5c0eb80dc8057005c56c80b50f3201dc03983b10946124c2148423084e10942bb857d0f4a15ac2e98ac3159621bc56384fd0b664c5c3cb851b246a391c7228a9b12423adc3d8895304ce19f43468ad0803f02d42c18076802f02d403b8403003e0cfc1a08337002e00ac1f9858318f6268c34b89a6805702d403b85831311005e05a8077002e160c4c487db131d007e20180b500ee01cc1d88423003e) (ReplayFast.packedGroup 6 0x58f23ced08b21e629948c146798c961a04678451b897614c49f4863c84a3197439d82cd04a245ca185c6790f3a0c2c16687a7059a111c242804b0cba12dc363913f296e5dd4998873b0a1a148c8448ddb29ce505c28d91748f3b0b34185879d0f4f1cec770479d859a4e7c3ccc73b22e51d56c1b86df8c9633c2185c7370cf2197436382cd08d61e6413887550dbe1cec77091b90fe258a4185864b19e223ec05c946d20291b7e36f91588f330b343aa803d0e7657ac77089d5017240523aac2cd0e1f1cec8b642518e6e094236fc27922b50946166846b098a1cec128916c8cbb0b3432e4679859a1c8439d9178859b1c84396873b059a4d74138827f0e6e19e48d491b9236e46d425b97ae8cf30b3402e94650db50e363058968859b0b3439d838d0dbe3bb439d8721090a012c0a187552d2e12dc89f93310a4619e4138827f23521cdcbd791b88cf31314235873b2eea00ec04d896911221cdc30492b7120e46e480892bb0bba539c14d867910221c3a3aac04b090a017c262846b0e761cb4bba803b244238b491384b7296e44fc99890b50a1a148c0b7958111ae505ca7394a111221cdc3049225033e241c8dc960510264d1236fc38d08560b34235873b0e5a5dd401d8721032e111c3ce87a7096e224c48c873723721b7c7838d211e1a3a948fa86c709363c24a80977b0bed1b7e25b80b9090a40e481f933123ea1b1c14b903a871b0b3439d87210dbe3bb4262846b0e760e3413f91a902861d5498d87d311f623fc0af92b712361cdca7f84f32372067c30495968eab11ac39d92070f3248044488893256e241c48c94ff2c0a1cdc8fa819f0a8646e4a949202871b11ac39d803b0e5a026c449873713aa24648dc9207240a4804bd1838c8dbf1cec776873b0eaa02e4235873b207240cc98d865911fe524c48d81690e6e47d480286df23711d5605c903e8e7f1fec3aa42cd8e5a0b349cf97750e761cdc690824f1e150b3639082cd032e1cfc13a827f235246ac1e382768e7f00ec235872d098a026c4b488910e76275495b8907240a481cbd194ff2c0a1cfc2f39202859b1cb427782cd04ea09fc35791a9078e46aa166c03b0136225439d88ff26360b3478047a7acea02643cc879d096e1e9c05c8e8d1e0e04ec29a80552f4e4ef476747a79d4a40e49f095811fe11e7681e80b91e151e66b3a91aa8f2b539c542479184a607323c6c4e72bf50c5695b8907062a53fa3c0c13326411dd60c987f888a31144388477189d6139c82691f5209d0f1e23283c68edf031c1bb476d8d8e0e3a3b5c187235119f600292b105be079c0f4867c8ed32cc405647678fba21aa3b1cd1909765cbc05c863c8e93292c14143a7a7e60e9a2f7c5430bdd1cfe273805f256e241c05694ff0536067c38893c727311c0e44895808e0305ccb8c46dd8d8e256233ac419051d0cc648c891b1126223498982c1211d0ac633a8faa832f11ac05b81970e760cc4293423dae9642220cbc73b066208f415881850b4212f40cb84c50dba1c04249849b20763fc481993572372183c31784f30baa246428697728e031b7427783310e761bfe39686ae86630cc4158823d0e7606142d097b306710cc605e823d056206142d084bd032e131437f8d310e5a428c36e873b240a3c2c020869b066218bc91194ef0ba91bfe39686dd0e761bfc90283031e151b7611e82b1030a4eba2c1c58320d508f611e833c8db71cec8d5453f81aa057211ec72d047a11ac29f817729221a3639d91b4847b11ac11e868d016e40a2346c23d017a02dc396868d05621b6c39d84bf1d4a149c24986dc8d1b02dc34646ff8e7645da36fcddf20751b76a4c888d0e76246c8fa903a8db71cec81e468d8e764052336d0952126124c848423d8e5a08f439d868c847b0ac40cb866d047a12e439d86db2166487c019873705b646e48fa8ddf24451b6e158849322b2017c26280352f06097caf8888905b6241c27996050bce46ca11ec23d0e7648141819176847b01d41588197097e124c39d823d0066131436d917322da59148ba46db8dc6480490182db23e91b164448d1285631cec15891008d6f1b3458c46b18e424892351c6cd0ff10ac639682b08663064425e80912ffe139c19884a313591a3639091b68a4f1c8481f423da15208f475d42b1aeea1cec351819105624e8429385392922198c715938f2669149e05b8051203e149c8d495f32369149e3468163018e02f49d0977501220ddc3588f0b22ee38ac911974b0a4e5ffa358c0c702c60ddc0c88607097a1b9c4d691b28a4f149c91342b18e7602dc80f82b1017a1cec8d58eed06064562346c19721310ac63518191017a1cec0cb9491016e3c2c8599205207a1a3491197ff0a1a0ac4ad446af976240f21b3c62f06cd1a9e78d948b1e1d1a962d996648d4714fc19e46a18e764802143c18f050d14fe39d91010e7614fcb47469b8e5a59fa29fc69b0e761c8439b91b90a7e4fb48d9833f236d080e01f817104e60b8c101827305c64f7a34fc18f2ec11a6e0cb873b21310d061a091f48d331c8491046958e4242d2346c0c7006e0ddcc1b81a52c7e037c66e468191f62414483888f2fd919f647086c48cf71cec859423d847a42221bbc05f06ed19d619f91b88ce356448fa42cb8a525ae20cbc2cb16961cb4336873b032e0b2c6e080b7223e40f433892052682)) (q (ReplayFast.packedGroup 6 0x1ab41d04331871a1f9c19882ed03760e9439d87b6874b0e343f38331106d0e3640a81390eaa3bc417684650fa605cc96287551d7220d47774331874a0bb43ef84650d0104e63aa82ed098a04e41c6858302be17a4900904d24523c642df827902da059c02e803112d21ca4861912f0c12493419880cd0362512c09d8d070ee22e5c0aa45e985da04e42c181730b6b1cec8d4458385da4fec3fe838d82720bb41c685830e6a1dfc8d481732071160e2f4838d02720bb427785b50b0605cc8e245b585da16d433c873b235240e40b68167215e446ca2595450c3709c49ae45b588ca0bb42628173100a0e948d482c10b6a5adc9d8963c8bd30e3409c82ed0eaa1f840b98eee871b0e34176957b11262464ab68609098a119444889072926542c286875509de04ec22384892cfa161a1c6c2ed27f61f6c40a413985da06ec09c838d0c3617a40b787eb0e6a1ede09d87b68fd71cd485445e985da04e41c693fb0bd1186e39a92008bd31d5439a8f00871b04e4369875505da13bc23295e30e6a17a481c92c50fbe20d47f841398fd6202441b91cf02be5dd43aa82ed0376065c2628169027211b401888390c36494460e838c907311b417681bb098a0a2476b897d111a246c2798611105a44d209cc0531d52349c76980930362512c0668db1093a511c09781390497092ca5d48378d420bb40b7873b215120263f5815f0eaa0bb40dd84ef08ca00f440488350b060a2475e8905111e25f43f0483585da00f4232815f0eaa06ec2628169100a09c475e8905111e25f4766882d827636c2404c7eb037613bc40485830512205433c88298dde1fc4229467988ca19e417648158eaa3bda404c2ed0eaa11949628eb9074a1a062da8680874b13141d2956c900b570c2da89848fd71fac17693fb0ffb1d5439d8f008fd70bb40dd84652a161434b0a81bb05da1d5423294930c9613bc3fe87db0b060a2437787f126ba1faa3fec2ed0eaa1194a49864b09de09c43ed85830dde1fc43f387eb9e0e1cf479f47e7a7f60bb23f0c73b1e0d1f7e23282ed2af6224444a888d2a32524a3edc2ed08ca4b14abd8891112a2234a4987552a321cec75d47b782e605a43db47d984e246023ebc2fb031656da2b4c4850a6a2be43eb89e1044215a21b5c36b0f8d1d5639682da8d1b05cc8d442db8e420b6c3aa868c8faf14d409f80fa8eab0f8c0dd46db8506235a30dc16f02d2431c5329130867f09e48e3433984f2470216dc6db0672186c19f82ed0fa61cec91382db238a05b40b3875485b70bb4232873723720b6c70a92230a1a4b823aad11f1a3242ca30dc3390fae0cfe23282ed077a1fbc22943398db6186c19c873b05da1f4c23281bb243e60949628173223e0cfc859433985da1f4c23281bb06721cec9109825258a05cc89090b5067f46a409b8db086731cec8d8833903760bb43e9817323520a2423292c5067e3b5cb14875521611f5e27795e32059186e05c861a8fab057cabd47b7a22a36c48d442b985721d923d9c7df29791ec6144970e8f4f1b1c386479da6f215c44eb478da8162074b4547499bea07322c0c4bb0b011446288816326e20d8c46e46c98c5e5af4bcb85310fde1fd417b8ac90b111a0eb1d866d91124d9a2dbc81d28bd0bb639d82ec88d714d4afe41db83b62fb45b343758fca0f621b6c2fb031656dc07d80270a1a4b0cc4f431582f20db40ac42b18026581a150c6cb0b6d093e36494c08377093c0dd81971f01093e0cb81bb05420c54235824f29322224446891b098a13cc30482b10f1a3e6218ac2a12932222412784c508d6223448d831509e5093e39681bb032e093c39d8fac849f0a84a4c888b11fa50040dd8197049e0c2e39d8fa2849f0c2cbba81bb032e1cec39b8fa91a8a093a185c2b1054211ac26294991112241cabf8543111a246c0dd81970e6e47d439d91b91f563d2c0de9528856306ec150974b0e910a860dd81971d160a841858683056219b2150c66d06ea11ac15091f5122e4adca7f819f00be50f4025830b096e5dd40dd8197090a4f8429e913f0cbe14344ff873b02be35147b68f5b281616ac0b8815906da46a23a4c1971f390dd6336868306ea0c2c158c737037611ac0cb873b05611a0e0dd81970cb90dd6150860b06ea1d22309d4e708790dd61ba931a859b11e449394dc8543065c15081bb1d150a8639b873b0e4219b40dd8197059a11ac262931b11f623fcc1b92b7120e246ca7f92bb0bba13cc1f486830c26250446482a08e9306ec0cb8f908cdb06ec0cb873b01723d2a32ec7210e763eba29ec4b726990c2e396819703763e6a176c1971f190b6e4778267033e150cbe994fe859b3ea49cf8fa284a312dc20441bb88d61c84166830b00624d749fd873b04e2057c6f782510376612c0b482ed0cba1b4c25b86c72abe4b3c3c1865f05b647d429e853500aa04ec44393bd0a9243e229ec66d20e50bb684a980121f906ee166830b04a20bb4390879d0e764fec6f7815f26ba09c403a826b1bb645cc29697a90e9246e484481cd03764d04a28865f093a14f49d2479d896e1cec9fd8def02be37a48ce852d0e9242540dd93410cca197c9c785d50a7b159c29e47498e924fea176c25106164fec0af935d059a1cb439b919b234e18b41768f2284a30c2c9fd8031059a11ac2628251309605a416d84f323ea16d43ce86818d02) (q (ReplayFast.packedGroup 6 0x1b1c1d491e1221250e484f46818e724372204c2e708da01fc9cf8680875309c413c83a880231edc173846d00fe025c014948b237e09e4008828f0052522c8df82790c3a1b1c25d966b084e4e7c9728d7f239a139c2cd92bf0d8e12ec2048427005257ac44898430bfa1d243f5c64b0b011d266b7874920d10046b3586c70976522c8df84270022006430e97a923ce101452081dd039e075c99b9399309e158404447b7817211b22fec0292dd24d8227ec28f2f510ea61d491be88db00a42fe8f0509fa47fc223807f0c5e1e54856846d272e55ec8df8187050511b6237803100ba225444688ff08d913f603f80290bfa111c9d1917109fa222c44993a322e23c1431787950a5a292c8569795050646fc13f8bd28bfb1edc13a85fd00fe00a43f58f171a5a34bc4ca87391e6d1fae02e87b704ea00ec0fa807f0052111c317826b0f2a1fac2968a4b2f2a46fc40284632fe2222c4498bd32f4a05b483e4805805246fc2968259007607d425d843d0cca0c2423793771852222c17188932f4a41f23f5c7b704ea01fc25d8097005243049bb80c31116126c44985a10fd51ede01487b71de91ff631796bd2f2e04ec29887ef30391ede3db807f0ffa2014404c0970185201625d80290936168484f828326fa55ea3fec0292e5e46fc13c94408f6f00c403f80290c5e1edc29689d714965e5487b91bf26ee4e14bd247eb85062f4a3cac62f097614c4b5e979702762c1447887e30fde0b4c2ce87cb0b1e1e5424447e785121f5c0138f6e8fbf06c40fd47db837e25422a3c5b30a8d19f63068fda81bf037cb1e45fdadaa4c6a2cac031025513f601494991e0911b69e68cf086db282ca8942e7805246ba03fc02900fe46ba16fc4891775039e23392c480ff00a48ef80e7012217f41b684b709fa017c014807f032a4f84bb68535150a118c0be916105be228444692d91de90b7e0148dff1c063bd488498212bfe478203fc36d01ce01442fe84b7005202f42df846d0d3e46fc014909f1dea01fc4459498853b01fc84f40e789fa13142fe836d0df212dc02f84d1011a1b4c01484210fbe510477a8dfd1c0638046ff91610096121429e93e104b600ecb3a913f0c96197c84f88991122225428692b1281605bc46392b71152002c3d694a12576039c14e8103000a0b7c17392b103d2079c33e887711b2165449d45fd86da13f43ed97550d8e0a2c02b93f90cd22c84a48809126f2118c25b828702ee17f4014909f22124fb48f047db898a0db4ba883e30fcd0db601491df0fb613141b686818f6e119c34047b780524732340c0290d010db627e87db098a00a41b691bf04f205cc04e91cd007a27521b6c4fd0fb6131401487b7014e030c01491cd258a427c09f8db1221255f444a88ff06d91f6e3ed84fd017a00a42368ef5006a1b8c8e647db8052477ca48804f0052111c05e930d0d3e06240bb91bf0fa747348848779213d1ede23391cc8d0352048b044fd89fa00a4813846f01721a0227ec4fd0fa61edc3ed84fd2ea21f9e014909f1dea477c9be95808fa713f43db87d30fb700a43ed80290fbf09d48b047d38f6e13f401487d3237e09e43edd4411de91f4e0148ef523be47349bb92c51116427c47e813b06d91ede01480b9204d1dfe2dd8bdd0f962f123b8d5050ee1191e2d686470a1200b22c1c58327ea275a3b8d6f70b5a1d3c33947558a76096c7444729924e07349c1955e8df7033c06685ac8d231ed442b88008b9751b42e542038d221ab203fc07f1186080a356d7e30e2113f635684fd017e1bea11bc429046e200237dc029204d1ab627e8f488d2f0254a7483f28d2b3b8c8d444fd816e13f2340c0291de919ee323802d0cf3142406b45bf8b7e3bd230dc51508ce561ca1645e98cb211922edc27322c116fe130825f22e114ee1308f8289fb02ec262c0291f29129624d84fd16dd11b6014916088cb00dc473843285db0ca45448af083771454a0841259fae58a47ed40298e5a5dd401481bb024a0bb4198c18d0276015c25a853b0a524ce431788f1274a1294ae242ed8e760bb4236921e85db1194092c73b066200a417685db0b7e049425a84c502da0a0c8e285a11a221c8439b9290824b11b409245db88da00a40dd93a30d310cc639d846d066200a417681bb0bb6428c9fd82831496487a2edd3a30b0642bc8d4816d27f5160e363828922ad11b6396858308d916fe39090ea88db0bb4262816f08da1cec34a446d8e5a11b42c1c2ed005206ecba884c502e611ac8e244c58fce0cc2236c33105da612c0dd82ed00520cc433d86c70c36455a235c13b08d5119601497510375113e39d8f08877b3b340b48ed8832f05a4766413982723bb2014c72d032e0cc41de802923a10ef6176805d08da1314a90402980520bb419893472626057c13885db032e1cdc8ea43a589761b1cbd484eb2fc2126a0cbc72d074a029c3aa819715790e961d2833105da13bc2c18893089e57ac232833108da0bb42c188932bd600a41de87ef18da1cf439291b68b07222c48486fa889f0e9417684ef112657ac2278465a38a09e4357444f866211b417688fd19e2192c44995eb04e200a41e3c4bb259d0e961768029078e13bc39d86ae8743192c7b7438d8e423bf2198c7550c7d04e613c8eee805304e41c68331239e11b417684c500525adc9ec88890d2e113a014c2ed0052) (ReplayFast.packedGroup 6 0x377c82f42519e4e377c79641f9802207e4792963720b107e601d82b683b7004436381db23fa094490741db80223c0c81a920d0353016c11c41a79e9e3f240ed8e9081b70694305952c819311cc20f803500b6023430591f52a5a246448d80db034e06a447e888d2c7e10ccadd850f04ba09540fc80c883b7016c2659783047222240ed8fcb256e4f8c36e4239af0611dc11c407f817201fa27cd2e7194a155c33d436182ce5884abd43558c5a2a0a003c0072941010e02182b788e2263428f42698aca4b9a0f3cc09058630520edc7371fa101fe05e807e827b191c2d685051eb901fe36381db03ce0d84a7b8ce5027a12ec261876300fe1fec40287510ce61bb203fd1bf09fa20d403f84f9007a0b2c13c809f11221a0480d9195131643da03fd171206e3e9c90b90ad00fe446209ec1e700ce120497385510aae138c8078ca519ca53dc1b0801104d220f415b8231027a20fc1aa91932332465442a908c86ab20e41aa48558b261834c194839807a59d444a88ff10710d568dc9215242e42b430686590b2605bc730893506a920f61b081db239909a60f3806709024b9c2a88557194a138cb308ce529ee0d840ed8011237e20f415b8231107e09a48c9919922e2465413c8b5284d315442ab814329ee09fc32c88430d0255941348b4306b60d3428695a110a3076407d46818cb2450c44c88c708921a02421d1b9242a2d4c90b483f9f4e1ce47ed42b78632399c02282b72eee09a432c956515bd20f672091ff04621ce492348398cb210dc8ef8515213d0c4628a831086c73eec91f924706c6430241ad2470e7247fa402c19309c618bc2408ce5201e1fe209ed4f702791f3e0b48513ac4255f21efcf5d066504f6ab2818b041609a418d8417136604f42af8b1c86c71f3c92c4361aeea079c033848119ca4b9c2ab855105bb114c118c4e3201e329431d8ab504622a0a0f9c1f3093200b20f3c1e70022076c16e920b23163f1c91982750cb257ac5a188990a1a1d8c31788c72f2a433422491be85bb079c00881db100a472c41b80110c5e12ec16e948b03261fecb73972f030e1764286859111d209d481a90ab241e2c4488b42dd807a57dc70741e9851e1bba0f3c01103b60f7c905918b1cb2397482b8fc724ba48cca40827504b61964af5948d16864ac40a188991122433428685130a1e002c0f381e9118e4ad402393bd000a4cec89b815f03165024aca97f306c60d840d082dc87bf00440ed880507be20d441bc73b22dd20d60088815807a11c432c851f2902524c47f920d02de05a448d90ab222e47d4532920e900b1cec7d241dba73e076c23e80672c56076c40284b7139a11f403392e729fa197c33284e3201e329402586c70aca605446f8269063e0c6418d83530abe1a5c07c81c52ae607940ce87e5102a21cc1378fdb233243748dc906924fa451c13a9438900b12dca7e865f0cca273428684e308fa403c652806725ce012c36397750d2e03e4a7b95732b1e050c2ab8b670abe094c1348353136607940af819d0fca21cc40a826f23da21cc8dc864b100a20d48d19417212d20d613a96752562224400492b7222240c4a1e91f0902b138c3638814900b1cec40248158cf62e0a402cf4b1f563db47ad80c727a1076e00891d700224764bba804b0d8e20142738143090a14f4311913f0cbe076c808940b146e207400c8717151a2d9a402c011009612dc3a4848527c244fc286873b0f6f483ca0b90aa8f2b09d48d6474980223e4a3a3c1690681148e02584850a4644fa097c05305f6062c09795b4859b12ec16646c99a663eea32ac17302d2401a326d50505da209c2e145fd8cb2347a2ccc7f11b7d14460b5894a89f33d447c48f751faa3d8c32c8163018e112445d894a898b0a24a91446d8dd610a454044358dde5514a8f43ada00a40e47f8877923510ea67338e6d2bda37121c9c171080a1f3c99e88ed07590dde28a8ff6830b0ddc4c58003285101fe13f9438802306140089491032201fa1c3c13b0fcd0b9e0b58f748023004426242dd8e8e0b74470418580fe00440c284c5005202dc8134185805246bc0088029088e0b9c1d48409030a16fc13585a1012a12ec363862f0f2a55ac52581870bb214bc27c930d237e0c246148ba307260e1c61796bb1859102605380c2875302f468c939f00523e247dd8f6308ce196402184bb0c5e550c0c3850d237e10d4969844885cf029c25d86c707520b9c21383138122030a173c02923c20ea400884470c5e00a43ca82e708120c4c30385d70dce4e82204c0291f123a4c7ba9499113a57fa1d4c4bb002200a436383a9084e02447ca43a9888e00a4008805f273e029c25d862f017a3e247ea8f751f76010ca1e8d330cb2227c46188fd086a1434bca91bf0c7a11247b143138052478401491cd00be00a4189943d114222348b0802925923bd2189c02922110b9e0af81911d263dd4bcf8f6285970a0c0b3907c802311b4204804900221edc173807f097600a422386c70df24e7c317814305960ea4825906308ce0c4caa181870a1a572c8df43138052119c6b88d6d1fee1b4c80696e90bfa1664abd950b0c96195432688910f624ad41898511237d0ea6223846d00fe0044204804902860b2c317939f05ce12ec01483a92a86061c28691bf04f237348e642cb831a589416586c8875301fc00882e70052)))) (q (q (ReplayFast.packedGroup 6 0x131caf89041056e411215cc4bf09c61b1c13586f304e20924356825f1eba32942b38561174a473a152c0092eea138c36395bf012212fca479851067a09ce05b8008840f138c36395bf0012024425f948f0b56169c2c8977500fe081c3788a910c961e0c3e48a0704d6366c3208af10e221c3414d871b10b20df415c82a504924ff4822827320710df60369649054638cc2b0856d0aae1514199830906bd081e27186c72b7e002404884bf291e5dd403f8271040e0df4325938307021a146cd878b0f124d9412480a3071f097c5ce873b23520b8c854438189c61ab47ae8ca50ad605dc5d6437d840e002427186c72b7e024425f948f2eea614419ec1f106fa366a0f8c4e30d0a19240f886ac840f002404884bf291e5dd436380a3040e1b9c19e837d8fd2114a19ec4e32b7e16ac4008d9b12b61a1432488f90e22009c0598154840f002404884bf291e09c436398510c96092435084770b4e192c1248035067a47d448c88c304be081c11c433d8e76480a19bc47b1a090ae636395bf2eea1a5c6cd86410e220a6c15c84cb2f0d0ae6826904f08ee247419b42a5806a11cc219890125ba1f241c083370a1a14542a286e31ff1026623a95ba8013002404c916080130264008800923ad076e6cd948e801301fc06180990012076c6ff84bb093616742cf897106790916834898b24f9002615c807f01860264152800904890c2e0c59568854b09d48d74009801202648ef4009854a076c03f826b013216fc18591af096e126c57696f70012026e39c91e6801300ec04d8895111a1b1c3f886ed0c964ac40048dff2fe2118c2fb430b813246fc0b9828f173652d40ce42a580fe076c13580990b7e0a94bc0825c858f01b4a2942a58076026c44c88c7119612dc24d85ab00da138c04c91bf28a60a6c1529359051e307c25b86c706160b1c378864b06fa0012185c4b712e2138c3638def0d2e0e3a0edc09903b6473215cc0991f29097623d84b709c61b1cadf80950d2e51a43768441087a003c3c2845d0d0a366a0edc0991f2a076c122c07f01323bd20edc0992802241444d9675235d026600881db106e076c04c8f8083ff00dc59f409983b601fc76f81db013201fc0ff80c30976126c2ce859f12e25dd412294e70e1d091625d86c709e507fe03f8099018611dcbba809308f225c427184bb0d8e625c1db864b19e2241444d95eb04e21bcc1d286852701076e03f81ff00223bcc0ff81db00fe030c04984e3048a118c80780992eea12ec36396492702126c2cf825d0dda118c5ed900f2eea03e4b73425d8126138c1228463201e0264bba84bb0d8e59249c0828f0de5091603f80c30132130c0ff84bb00fe024c4b8849b08f2167c2ce844f048a131cbba873b1e02539c2c0934123723aec30786da848b026403f81ff098612ec12286c704ba1964a498167312e46a212ec4bb0d8e09d443d864b312e0eda122c73b1d9d07fe15c874908ee0c2c12281ff01320ae427186c72b7e131c26180352eea097c29d89950bde1c5448d888d04b917be7ab98291efd14ee7a698291ee113f600a8648861702644b897750976126c2cf859d067a0ae4185824583fe0ae404c807f0a76500447f891b0e2a196439d82452a1907fe23b84fd05720264bba825f1e92132c02d80352b76222495b80ad053607fc7cc44fd8572026404984791f310ae623b8099057209c4bd484528573097c15c87eb08a513ce37687fb076f12ec3b6433da9ce13d215cd45728b107fe23c802109c61b1cadf84bb2a261c4440e86850aea0ae20d4c05b0156067c1b4409980fe026476f809922c602647c081a9013200448af41a980fe030c19e809908ee06a4263860b0b2647d41678919122e224c4888c61098e01b404985ef29be1cec8b6908903fe43c219ec031013211cc19e84c70c1647d44b4891904e2224c47e9347086605cc32588290b690cf603f80c303534eec8b2409981320cf20d3c73b2439026603f80c300fe18fc27e860b098e069c4b881a90076138cbba86c7056e1cec23b82cf12d213cc13895f71232246c449888d2f4e0264a5f815f023e42648d5910100aa512c3ef80cd096e1a5c07b83b71b1117de5ed850f8aa2155c11844fd834e1cec9dd91b283533e5c0ed81a700fe11dc12f826b0352182c28784fc8bdf138c3d385ef08c1166622a870b1891143e23d8c390c76114a27ec1db035200d415b830a835306a40d393bb0e763eaa0d4c1db09fa06a401a86e31e9106a67a681a91f7e016c23b92d90e6e22247e292b730ca1b7227ec1db034e138c36395bf2eea13f423b850e8a3f539c4bd450f8a1e09447a9450f84be00d427186c72b7e5dd4265805b2b761cdc44492b7015a0a6c28782511fd1143e36e8f9889fb076c23b81db23ea246c446803504be0976add8f4884ab05c4b8c4251ac5e11ec0078019146d07e60b5898a83b701fc74541a7834e00448ec41a78e92004440a81db0e92069c27580932eea00440fc86110e7613ac04986c71c3247f490791b928d2166414785f683f300ec39d977500221b1c70c91fd241e12dca349821092616445429117125a501c3e486ec83b71d2403f81db0022182c263803b08ee1e544b441db80221cec78141a78e760044906807f0022069c0ed801103f211dc12f90352d92445a0fcc0111e05076e0ed81f900221cdc128963720b6) (q (ReplayFast.packedGroup 6 0xc6c194805304da113eb66823287fb10041fe871288070024bba84e30d8e56fc029813b2b6e03ec00d80270196033c1198df507ae0e961d281e50ae2157c97343a589c6563c1d243ef8ae2116a1ebd5bf266e106c55a823fa55208fa1d2d77509c61b1cadf80092fd6030c0e781d10166544c1d2887308a50ae61eb82b91fc50f5e0b98167229d0ede43991a90e7a47221d2c785265d0e7e4398beb23920e662dd8bcd178a2f3c6318bc280c7032c2ab813100c604721c8cfdb24f24374a469246871f0e3c7e981711ec50e3e0b9816d21ad0b9eb7c82e71fa50e2e0ce815f237e075c0e381d92da2028cb67838186960e0491f92410c1a491a1c0d49319d252342fc434b9fa619f47ea433d819e149407e43378a4a594216ec47708e23c3a167c38b178243bc5db42b982d63dfa15bcbab0d6a33ba139c0531cee09ca14ec05308760ccca55855725da0472139c0532b6e55bc07f8565065a116a12ed6e31ed605c47f140438086043c6438c9f070a32ca124c737032b0654a499255249e432c26382ce833711dc2388f20832b3fa47e28fe31d3a00dca3d4163af9661cc67a884119a5028e0518163195a0e44666407f80fe183c305924f29263f8a03fc07f1fba524c9244163873e0e6464e40a398ce32341ca8c7480ff18448748fe9291a4952021c4033032043a005d4e129564b9a004c0430022475c004800b012212fca47859f0d8e34ac03f8195051a066c3fd970f01460de4051831b07de4cac1ec40a387ae0f541a5932a80ff010c03f8ef50086002400586c71a56024423c8273237e09240b180a28493058c8849027213e5e7c8f04163897e18f2051d10902c6427a005c07f00863bd4021800900160654124919322e24234139901b0d3e016c02880a284930024005804304e61a7c0288248841311d4a1640e388ea1de2051c1bb22fd002e02191610572002412e805104e6010c03f85bf0122138c36388db0016028c2318dff146d028e0048051006a010c8df84bf204e56ec44591df053a46ba005c009012212fca4782b7067601fc12e805104e60ae402191bf0b7e138cb7b93f10c961994184800b08c6329468280e30a0201bc2d6875d0f7e10a411880a30c0e075cbd891ae81471994021807f0b7e09ac00486c70146477c38986b330560a9c5d7831b1591002e01a91bf204e56ec44588b91186002c10492c105c6176c85642b9a96a0972005c00b23be442428891e0856f09cc12e80431bfe1b1c271800911b6024425f82b7291d09760218273049102b602d84d52b7622740564249a39a0c0c81340438e76010c00891ac8087010c39d915880871cec03f80431dd907c62b08460808709cc00480910d8e010c695847904ba1cec23b825f006a07c4124425d80125dac0214249a0665f3c26595f083e300d4371901e808700240f8804281031fdc37a40438022010c040915e82a71f149ac4081808601fc76f804322c6010c1398009049211dc04884bf291e124c2c8977502a61cec8d49015010243c2124c249008601fc76f42498086458c0048249008611dca5a873b04b90adea7493f084bb46a48ba908904b705c44ff850d066d092602187990012010c04884bf291e1644124870f04ba182c39d825a84bb1cec8ba425ba352096c844424984e6002404884bf291e138c026818904ba1dc4124897884bb12fc048948f2eea1b1c19e425b82e22e3a021c009008607c6bda84528087004402180c98e7646b2050c0db0191010e13980430142138cbba86c711b6094209ec1c70c05028602185531eba01fc0508273001212fc24985b50122523c2c88ef7027a1cec7678ea5056e02068dc816b0101010e004804303e2024425f948f2eea5bdc23d8d050a0252d402880e300de0b720f8c07f01423bdc39d82b880875dd412e807f0142096c03f80a104e616d400481f10fc20ae439e8f2100863d0a1beca0b2d324d620f8c4e30d8e56fc31d817704d6024425f948f0b525dd419e837d1dee0e0437387e903e2366a1c0c9790db22e921bec4e30d8e56fc2d5955f0fd2366c184868515e21c349ac8859072d0cf627195bf02ee0134066813b290a51d46cd831d0d0a1ab212dcee904b60ae678080431e110ade2388f008143002413980a12eea054c22942a5837e2084301415389c61b1cadf8091097e523c2d185b30dba205c38692ad0d0a0a9c3b283f10fd221ac3be9850827b1b74535952881c7138c27c40a1801212fc0a9827301420144a5a86c72eea0244a4796f709c6038c03780710d5a115c682850105b9038e271813d0f7e11ec38692ad25ce537c08d867a81430a9427186c72b7e09cc0a98009012212fca47977500fe09ac3b898512a8a10a498082370b5a20ac3f485050a020c247ae86ad014204f4051806f08ae2ad412f82b708ee30ec6178c29186e30b439d865701c6251215bc38f08e62e8a152c1530012024425f948f09c61b1c026818904921dc4c284249885208dc2d686fb0fd214049ea413d89c604f2103c1770c0d054e004977504ba1b1c25f807f040e0a94325826b02a61e0c3c486f304e2114c124825f239e057c31d8ba482a709cc0048091097e523c27186c72b7e5dd4152864b04ba081c0af85a7006a01fc6cd864115e21c3404282b90dce216434887ab001e0134719845d061215b423181e5033e054c1cb91c30d2a) (ReplayFast.packedGroup 6 0x5a6497d434b89c6019c062965b0c7621bc40c8a0b1bea0ac40ad421b84360be6240808883e337d415841d58cf2126a094cbc1176e2efc6318bb881ab47348ef834b258a17e2068c009018625c40368093013a5fac27186c70dda1bbc24a81d505a6575c00b821b075204a40f8819d284203440a780d529a60be43b287c70e1631521f6c5b519fa213c66641f1abae07c45f5892f036224fc2a581e48253575c439886903ae04a40e78a0b07da16221d4c06d09c607640f181d12c9e18ec0f8816314161c2c0ac811508c107c68e4825d056d075637782710d8e1bb425b80c300da024c04e800909c607c40ea819d03ae071c0ec94210a8a0facaf0814f075233fc3859461055a03cc0d3834b0e7216ee42191fe8b6b212442388411995151603692a30d8e1bb424a809d033a1bbc13884b7001207d4158815d26de282c3ad874b0a820ea466484f90a8a159c2b6c853107633522b3cb9118b6306a2a2c2ad072a14ee4178847199d13e627c8cad10a6327a27cc82f108e32ba1d4c19d23720abc1abc73b13ca491c93c874521b90ae65c08c1318b632f210ec21d194d0abe0cd96ef248d08766548c0f19460f9465041d583e21b1c37684950012030c04e81d5043a073c9758db50562573c0ab8357125e0ada10ec0c309c61b1c36981e5016606c4388892f06e21a2c1cf87a113ba087415685bb0efe21245e742ada37e1cf48d4421da37247242dd877f058a2e720eac1f10d8e1bb425b84950dde0024061806d0126027427186d303c60744b2792a3043a0facaf081d525f6045415c84610e16058a0eac6c70dda12dc24a800903ea24fc06a8a0b06fa058c3a591c90a8209740ea82af07521dcc5b682ad17b907565e78bef17fe07545b843a9872a0abea528bca843b0ac40ab80e300da13e4a0192f106be15f4bee41f18d8e1bb424a8009018601b404e84e312b607c40ce81d7038e0764a1088732d9e5784158815c83e31b1c061895b0dde0024036809309c618ec15783eb0bea087416c81f107ae277443942af8012027406186ef0d8e1bb424a84b70c7609c44b8806d0752073c20d8db50562055c15780e3aeea2bd46968dc51b2e46fc0718e6687531b1c061897109c621cc0f2819f016606c4388868b075214963d481b687535dd41d48d4c8a23030c0e58dca89f311842b3845c89e732ec60885ed196d0ce630786111fba0ce490e444f98da3e7a1f8c03d11650e668a39279108a3f6a191c0530466009c5c442458b4a4c7a0d3c60f0c22069a108c53701f5083e013964a8263014c04a80cd08764eca062c79f0e85002e240800a815f138c4b888da813b002406286c700ce02bc0298211018a019c098808725ce027427f80090ac602bc36384e3041e076418d84f92b7e0c8cbf5850f0a6e1d9440f8244813b03140338131010e02bc36384e3041e0ff495181d902ea0c6c27c813700120c8c0af938d04e20272122c45319fe479a04ec06725ce0024a1897eb09c61b1ca7b850f0b1e2b5c580874b06fa0e24079845306964734421809d0e72224412291468713114c8df421181da08421c1c06709c656fc35684550f01083e004805309c61b1cadf80c500ce04c41318265010e4b9c2ab833327ba5d942b182b48263559406240f381e660bc65c40f381e60e541c48cb081e732541c18c9c81e316d48df40c589c61b1c1cc80c481970dbc1be40c5801203ac05784e30d8e56fc09880c505ee03b407994ab09c61b1cadf80c3055e5082062c00901d6138c3638053027607c406589dd018a5822065c00900a603ac057813b0262032c07780f083e30c740f6823f046503c600484e30d8e56fc06181d703b2024c0369421005a03c438583f1041e07c21f8c06d06be0abea0194d283e321c40f891bf235e479c15782791f2907c6438845281e301b40f897a08197002402980af01d604ec07e96090196033c36384e3047e0d4c00497eb03b21624078870d2b424a5c4c040f189c61b1cadf80092fd603c404dc453013646ba075c32501d50ca695682a70e2504c60e380ae81e321cc408943681d70c641369792818b2774a59958e815f138c36395bf00125fac19482d3060204c41fe8dcb089e50c427980c5019a033c07880eb0eca207c389829b07e20794b2b87672aca021c057845305cd02bea818453237e47348d78bd9080a41a48a380af24f913ce00483290d8e113c033805304235594108821b005a1264378444f82621b1c201c4e307330ff46e580c28263002419484e30d8e56fc1cc81312ac90b9e17391be82630bdc16994ab00a608446fa821b02621bc424c80cb022e500a1ccc00906520bdc16980c3053b138c36395bf00120a74065833329a61a2c388429d8126014c21d81b7053908fe2fa823f04d90ca600480532fd60e6419183288733002427186c72b7e13cc22785f5080646fc02997eb0da65e6c09d971320fe56dc07d82e70036009c067958f25f608d41eb83990dd61e142148764889f0024029844e89e7014c279826304ca018c19982d925a9018e033806289e7014c7118233004e07b407b8ded2959100e00480532fd65dd42018329865204dcadb8027019e08cc04384f289f31054ae783f52a2513ce09b823101f50cae0b182b9a3920ae41cc423180ce4b9c36384e307fa0c6c19595bf046214dc2af8765163a207cae787128653))) (q (ReplayFast.packedGroup 6 0xd4c11f406184ba0024005866709c61b1c36980c3012601b40f8820f02b603441d4892f00c2575c18294d905d2116418f811501ae1d6c2848503095a16249dd81290c76113c413816280c3083c004800b04ba030c0ad80d1125e1b1c27183a9012656fc33397eb00c207740ab86e5095a152412b842906da08da0abc1e309c61b1cadf80090cce2a441678157239261fc5f54157839e36d415181e300da138c4aa8ab52386155c230870b2bbd0186107800900160974061815b01a224bc36384e3075207c404995bf0cd25fac369839723520b740db93bb00c21b942568429046e594431d85511eba04d41b6852503c901861c480c300c2055a0dbcbd705862eea0abc63b073e07943d4856b1eba06da068c09309c61b1cadf86672fd6366c0d8893f095a596c0ab8a0b01a2004c013829d2bae0884174816310d646e40e4844f17360b145dc429d845a0d6c1a9816310d6072422785172391083e36380c303e20024036825d09c656fc029979b053a04ec18f82f72e2603dc07d820f0752033c1168353072e0e948df425d8d8e138c00497eb0016199cadf86e90da6192c3348271046a076c1d486e70452089c10b821f0186024c03681f10936129401685090b5a1efc38980b304ba045406b86d925ce0c7c23182a71592107419542a7925e19a4325863b10de577c68082a724923c6c901826117490a9e68f8f791fba1de47b3425d81861b1c271800b0dd2126c0048217012608a4036802d0a125fac33395bf0c9619a4138823503b612942d687bf255a07c4113821f053a04ec327958f06be106c04d41db812a076a11ad77515ea353469681df88ea51f20eac38f237d072612e91c881a30df43e0836f255a1d4a065c9dd013b21cc43481c9141605746db82d91569002e00581430d8e138cadf809d00160024061851102b6072c6da82a30269018627180c303be072c0368db510de21cc385856f08c1002e04e8061033a02540e3800b00121b1c0ea804900ce02e406580d104ca5514c4c8235004e0a9a0eac4e30d8e56fc0ea809d00c207640e3819d0016002406182c700da07c415188f9056a17d420680d1086a0d360098e7681a3025436386eb01a20faa15ac009013a056c27186c72b7e0254bf582b50f0e11b468496d0856b002404e815b09c61b1cadf97eb045e0ac437596d102ba124c3a787850ef65f842c485572b41075604e8061033a02540ec81c703ae002c00497eb2db61fa43ee81d50092019c15a808727ba0f9215ad7eb09c61b1cc348d9b0eca0df429f41d583b2075cb6d81c7033a0024bf586c7018607c4b67988b02b75e24bba8af51a9a34b46cb980f1ccd01860ad800b00c20754043809d072a2c0415a86b30d562fea0eac00b02b6018404e84e300121b1c0618ae30bea4bac03688f906ae07548ab80e3047e0d341cb838886af002457188f925d61f2404e893f03621644aa287b90b4e079413885830c120e241ab845306c6151439c85bb1f4d15167ed9279007a501a1cac38906af114c1c742dd85ba46fa15acbe50d522fa2030c15b00160024bf584e30d8e1fa43ee835700ce021c131966125ce018415a871b04ae21843898a6b03c90ad6004804900ce4b9cbf582b527ba143a030c26509c656fc03081f10eca156c95443578016138c363815b013a0024bf580c315c617d403688f906ae07548ab80e3047e0d341a9839701e1075604986eb03aa0faa1abc39503620b640aa415b8012056c1ab43958d8e56fc3f487dd1b360df4b82435789c61b1cadf800b013a0024bf580c303e223e41ab892f072a1bac11795d7056d13c6286858887cb143c97343958186024c00584e30d8e10a41ca871b04ae1dec3898801016621840f243958126138c21486c71706027400497eb2b7e07c447c835706da4eec11b436d8fd20db4bc492db13ad0db607187650c761414280858886af06c449f81550b521ee416c8d9905610d2e64e8c15198a316c5c24151843605448938b7718ce302462d8c8282a3028c0a88c0518e60f9463c421b98d22de46428c5b181505461ca8c6b18060f9463240d182a22e0a065c0670012012417c400b81a2019c00480492862027436386ed0dde126424a8271001602e4065819d038e0764153821b033a053c0eb806703ea0ac404392e706ae158c1a5836d055a0f5e4298847170e305c6638c5b193d0ab607982ac86970d2cb8b8853057232621abc35706da0fb42da8383909a214c668436da39203cc27886ab07210d5e1a583ed0b6a213467b434b833a0d5c8dc42a789c610ec0ae8a0b06fa1c4c1b782a68197002437780d100ce012410d80d101720024377804900ce1b1c3768aa7092a126404e80cb07ae0024068815b8092019c17c40cb89c6019c06280490d8e596c0ad82b11bea0ff4065815882b7138c0ab815b087629ac1b641f189c60ff46e5400b8012034402480670d8e1bb4553849509c6031404e800b033a075c0e381d910e621bcaeb8819141620449b780b103e1002e00486ef01a2012403386c70dda2a9c24a8499013a002c20a841b0436073c05c806709c60d2c1c183d787d6021c08a92e68707019c0248089056210ec1c1434bacb6055c1eb82b08017027400595d72855002e06897670172002402480670d8e1bb4553849509c603141a5863b10de079440c81c513660cbc00543a99416) (q (ReplayFast.packedGroup 6 0xd642c484630a1a026c8dc873b024a542c92340b199fe46e405882af01aa4a5c278873b0732491a06ac6a919cd034e1fc8dca81972b8c2fa826d2552090c38b409b834e0352031c045092a1264004800b05125fac27186c72b7e1bbc333806305a60bcc10c822b01360ebc1df8c7d03ba52ac01680cb01a66164c3f875b06ca078c2c48115039e0562065c6c72b7e4ab43e383b10665026e004800b05121bbc031822b04320bcc169864b09c61b1cadf8045096e12fc24a84990136032c069c81110325944a55802d01a6141c1ef40cb8d8e002c0048289092a12fc25b80450dde192c03182f3043208ac04d82d32fd626943e583d502f2076427195bf08061264a558827005a1d6c08a836501ae042c2c4409b89c656fc9568713013621bcb2b886a81370b4c3e581630136057c3d783d507220fdc199965b0a323ddc76e822322a9028e06585190f5e3ddc7bf948d210d018e004800b05121bbc32584e30d8e011425b84bf02b6018c0688ae3047e0f641e8835b02be026ca1589a4813721ac07140638012002c1448129097e01140ad86c700c6104c20b841901362694623409b89c656fc956870d066652ac04d8455026a073c08e409b89c60182031c00900160a2409486ef0cce1254bf583d100c6026cb0e863b10de21cc6109316813712dc03184630016002414483d902be0f4437786670c96138c36395bf008a12fc4d292ad0e26032c0b18ac90afa056c14483d107ee04d44d2846307b21bbc325837b03ea1b4c19a835f0aee057c065809b00ff01fc1c0409b838e026a031c00b00120a241ec817907a2018c95396c080c73294005800905120f640bc815f07a212fc02286ef0cce192c27186c72b7e12dc4d2871307ee028c0318ac901c7058c05840a38db21d6c1bc406385120f640ec833505120f441fb89a507b2056c377864b06f607d436981350146057c0e380628147057c0e380a30136038c1c0409b89f233243bb82eb13da23cc618809b0ace0b04b4d853a81c711dc307975c813731dc10d8c8f068e31d2031c21d01960ae4b8b884b0ad90186a5594fb06650116005818b008a002c00482fb0512138c3728272808b138c363800b00120bec144814907b20344076400b801602f400486c700160a2c25f8091291e52440bb8045031202bc33480e303a6590c27186f308525944282850100c2575c2c4406180121b1c005828b097e0244a47949102ee0cec05b84e3009e0624022866901c6199c05786f308525944284843b0d5a140428297eb0a8e074c0e3964303ae162438d89dd0e2608b400e845b08c6018403187d323bd018e231829b02be026c39d95ad00c60eb407f860b22363c1c080c05b03fe57fa07fc4f3070a0dfc64e409b980e1cec031d5ad223a48743bc90b080c3118c14d91bf2352470c60380610c1642ec78990452452010413080ac80c3079c1608598808b002c25f800905164b3a005c04500120184024800b09c61b1c63e81dd00c622fc389848105564f7404d406380c600240058061008a07740f1866901e7019c240858f25ce13fc36c404580c6018403380090092002c022822129b20be2022c0610286018c271806100ce031400480490016199c334864b2fd60044363848125ce02242ab8551043e1b64022850f1bea5944b3d971b103e076438983f7072e47240b186e5124e10a2022d7751bde011457a8e671bee2b7a067c1330137138c03380c5009202249738213023637d2031c0610012002c067809b09c6018403380c500121b1c63e81dd03ae018cadb956505b237d204dc09b00c2002400580cf8442559200fca41003e295204dc09b00c204dc00484e300ce031400580cf0fba03ccc33965081e7012419e40cf81fe0764030813701e6138c03380c500120124005955f10de21cc55388112ca2033cac780fc81e7018400480f3001503fe0058061001203fc3a085d102020b54bba8397237d0406004806309c6019c06297eb0d8e0ccc1fe81372b6e03ec0f280cf0ae208c207fc00901e7087cab240ed8252027602980ff065a56dc65292ef045a0074134406180c2075c04e40cb832a0e42058c39103360652051c19b07210276030815f09c61b1cadf80090016199c334864b2fd6030c0ec809300da508415180ed02b606746cd84ad0146575c22c809d029e040412287c70e165e84231824907220e041f640a38016030c04984e300125fac36395bf01da056c3338061033a366c25681db03e201b4a1081d303b2071c07986690c9607d40ab80a30162053c505837d2d9e54ec3ad838b06ca054419c844e8163028c6cd82a32da202c4087812929a6321c1ad80cb0706113a0abc00b0186024c27180092fd61b1cadf80ed02b6199c030819d1b3612b40f8806d284207640e380f3237e055cb67838882af199c6cd96d1016204a40ab94d281db030c036809300c2002c004820f01da1162107c6c709c60024061806102ea0ea407980532ede024c0e9800b0392010c07841c98012014c27186c72b7e199cbf586e5095a152421486fb066e03f20abc35b076d03ce03081d700c20024bf5800b0cce138c36395bf0c9619a413882350dd2076c1d4819d0dce08a4113821703ea030c0e381d903a6024c036849b094a00b437d80ef0f7e21bc0ab80f307ae06de22991e682af472489382ac8253004c6eb40d195c6) (ReplayFast.packedGroup 6 0x2a08bc13f0ad104562cf87b2821f12ec2ba40e191aa038203bc48500ed042e31b8cf8820b198412740ff89764e0207cc4bb312d03ce128943a81db1e5c49440eb88de1a72071c41f27c903560b98b98819f045c0e24011819e05cc06a400180220004064c0c923ad03560b58f7281a7074c10040d18e9a1d6440040cf9f6a44940b4922c819706f49e440c582ce05b483d40b39f4a1a349064087856256da03fc07f1f923d840b28f7280ff0a0c84e4063a4163e943db920c804746f401191ac80931e6c3df87650a0a14042c5402384f23e4a00fc5070013046c2ae4001b0ce138c0318067018a002400084bb2fd61b1c00f807f0fea1f8c9c0938f0eca008c03380490976075c0ee81e30baa14a427f8a1b08b6021c11986e70459028e0eb81e30bb101fe00084bb0012138c0318067018a007cbf581d703c6345a00fc4e300c6019c0628001003e1fd400497eb0fc6028c3f780490c5e4c1c58c971a803f0004031801f09020d5200fc00109761b1c37680090cce028c059806300025fac27186d30122019c062804903ea18bc0a1807f2e36563c1378221043e2c642278a3b0f5a007a051c00900c6138c03380c5000212ec36397eb27022e0c2cf859d2ca21bd426180a307d6021c97396bd022902ce031800109762012057cc7d0651018e0048063019e0a2c00084bb0b021b1c3d884c3015e0c6419297751a9a03ac5ef826d0dda46fc16580b30b920ada059c009051612ec05940af8002018c00480cf0d8e0a2c25d80af0fea1bb2057c009015e12ecbf580ca819f0f1c00040cba71e02ce24d80c280c7018c057c4e30d8e56fa031c063001219a43258001015e5e446f78df7046902be31780090cce12ecbf5938f2892126c0c880c280c70024000977d1a62199cbf5862f03261fec25d85d9271e25c4061400b85fa1fdc3c7400180020024005828900c601242718067018a02bc5b197eb010e4b9c37787f70fca54e2057c0090002028e024807f80ce12049934063800253dc0058063000201fc00484e30172104c051406180ce0314240806081470a2436380d50de501fe004800b0512138c0008067018a012403f848102864b9c0ec80890aae1544b7282211bea6234b28407f8012002c14480632f5e000433384e300fe2b2403380c5009250c414497eb0902050cb8d80f325ce0bec0c5979906ea03e203fc04904ca1bdc13282f3082e05041af40638012000400580630092019c55386e5092a138c06286c70902329403092e70aa2594440f836a80c70004004831b063a01240338aa70932138c0628481019d000603186230001018e004800b05121b1c03186f100160024bce80090016018c000807f0012138c36395bf094a030a04ec5a30b89018e004800b00c612fc03f80012612125414497eb09c61bbc3fb87e50eca156430081bd0185018e004800b097e01fc0009309092a138c0318821103a59442ac8f5d0c0206e419984170016002400084bf00fe018c4109309103a59442ac8f5d09c6125430081b906660bccac486e505125c2a031c49509c61b1c956953b0e26503c535400180c6078c0004081806e010401e8e86808b138c652900f00c10006004800b2f3a018c004800b05120114bd784e30d8e01fc00086f50fca0f04c2c8081045d0006004800b00fe018c14480452f5e5fac27186c70cce61fc05987e500020f04c2c95bf18fa034411692ad0e1a1d941948023020a126c28081350b1102061a980ca80c700240058289008a1b1c37880630012002c14480452f5e1e74b2180810c96027405780a302763b443eb87c50df5027600486670016018c14480452c8601fc04097eb09c61b1c05987e5124e56fca4787650a12030c03681d903e21164a784063808a002400582890d8e1bc4004800b05120114bd7808100c6192c33480af01a61f9400085ad0a121a7c05182fb03160272069c00b00125e74004800b051201140408063015e5ebc334864b0186028c17d83d10f8a034c1bc40af808a1b1c5c1849b06250206004800b05125fac36380950306523c05785a90b5601fc6cd9651010101fe14482d706320c940ad826d2aa1018e004800b0512011436386f10012002c14480452f5e138c363864b0cd2018c05987e500025dbcadf87292ca2523c284843b01c601b40f883fb08b252a41bc83cf00fe4bb40e4407f85121a7c0af807f186203b416082c518e903b62298fa7242a42b496291fe81c70024000869f01850356a54832880c700240058289008a5ebc2718463201e02cc3f280012ede5944394948f0a0a140423180632cc6161a059c0450012002c144955e81470abc051409b82761f5a031c4630b090116004800b0512138c36380630fca1b943f880450782616411792ad06a609b2022c00b00c61fc425f86c7008a100caae404589c61b1c03195bf00161b943f287f7008a12fc24a800905125fac956815b0eca026c2a880b30bea2b8c206956f08b615c41a6850a81671254684936307de142a058c7cb15ae08ba04dc00b00c61fdc27186c72b7e1f9400497eb097e01140ad87650e261b9424a82890136032c1178d0926c60f2c2a8845b0a1615e40f280b30185026e03186e50012002c14484e30d8e4ab426292ef0fe22c043fb95bf0fca5fac25f804502b61d943868713096e1b4c06180b303ca057c0bc80b10aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x19d443940d3896e4f849cf800109da034c6f7920b242a40dc8569217116a4fb488c40d38e46000427684b727c24e7c833926324ee49ec86d8e7127da22d48a24089a3721cec044406180c246e439d806123720224024406180920004080865d0092018408097750902050c31d90110212034c25d87ef0ffa046c6d180b90c96044c28685210a5e51e437982711686480c854903328724452069c1010002034c0808001022a1c8485a92253092488208ac0b90e4240fc0ad922482271fbc25d84812022174c2c7849d095216743d296610c8210ba084c0490e7604068d780ed80021c8c8f240d38e42481a030c04900c21cec00080d301cf1c8490940d38da60b6a030c04900c246e4044c0010e464a0a030c1430002018404484bb0c76344420c81930b3e5b2cb9a408980c247348d791bf1f2a18ec25d87ef1b465af400082cb04f2034c05c84670111034e3f784bb2d8a051c68f40618c76018408980ed08321fc4439886f0f4a1ea48e680010202034c073410181720422069c0ed0002507c08a815f017200040698089a0ae022492f40d381a6119c13883b881db46fc49780ed248202e4080411380c218ec0a18001022610640bc87f1042e21bc3d287a9283e04561e983d505120c1a089c061239a03b600080ec821334cc7ec8fc71ea23f4c7b1942d280a599a076c1d5237e02e40768d331f4e3f647e3933f1ea103b607680e7a416485407390ac81db09e4069872324c5034eabd8891256e119c1f880d313220502069c37720c1018631d800109a6050c030811301a6485c920927b1faa497c93a9141029a05a407691bf1dae465423382750bf903b60b4803d0116107c92f8e6b04f2027c448890711b21b0436184671b22520c1f8810901d9044e6a78dc71c8639a470e8bf711e240440b487f10a1a118c8df827907e1034e03080010172044c0af818b01a646fa089c0610c76050cbcc80b9008e000408a84190fe23b5c0f2886f1366553c200939b0eb21b2ca8281c50dda0cbc08981f2822b46fc17380d381a604068ff8fbb246644b482582790309034e1739027011234cc7d38fd9267e3f1a044d57b11224adc4c59119226e26448a240618002018473a87231c390186b88863b0286341cae380cd008e5c4c04a800100c2073c0d7942506a215dc9cd83330112090401640619a0e03340ba815526a25afc0a940498372084c8dc822d00c2486402480d300a200a44e0921081a7012490c8def0d5e48140149211017a3c2c0c884bd0c6a38ac1b3818f2352034c85981010642447a080c74d0ebe00a4908841f00b612f404884c71c5616844d493550a1a489cb1f88fb11fe4adc0a7891b0156178cb0640d3817a3c2c6e18101223d012690c921f017a3c2c027802900924842032c5ab094e033402880911c5605f429582910cc65abc0f7929f08ae1922024c0510972182c2c980910c7611ec6f2929f1a0a42cc3c4850d009240f402d80d3235205c42de8065126205dc0fc911e81a70a1c11c917680cb11ec305847717c5013e78592190c16131c7138e290d5e481405080db08e6583401b9177223e2464b09804f11fa047ca16963f2dba42ca030c22d042646e40dc8061243237bc014921100ca4e7c0694065a4323eb435792052f7a481401492110c6a019c2388115235201941b0911e80cb12040a1820b02f642cc8d48d5d2b6501860dc8213237208b41189219243e182c7d684c71bde00a4908847b00c23c2c061806d09ca045ca298065223e5edc49e411788f62f6c2ab97a10c7638ac1268ab503e21a6a030c029242246e431d860b1c5601d40a180b9302a40f40cd90b327c214d41058d03039212444f0911f0f5207d408b82630442069403081c703ae0d2c1ed840f16e5066e0a1847b0c76182c2c9803902de505ca03850d0d361f242c38ca50336155c55a4231a4321abc90297bd243e48147d685930c1660cc85980292422082c88f84710e8d078e0148051138246b20edc0292359063e20c818f0c76078c70a41159c2a076cac78491093a3442069c4b50c6a14b423d84f5057a04549c980c32f4219049db80d306cd07c6a6987a903e108be237957e845b084c39691ae84574c3c98c422984fa546a113d61711224c2a0f1c1db0fe612f4b0e8531150626f44a781e284473074989421f87864c6a10ec13b1b62471210dc87307ea21a210cc6072a2a21e210bc871284a10040f242138e764e2a107d0d3019a44ea0e4c535039101965ed80651b690806a7685e483fb062c58a41f190e607f443841e7a55e1122024c9712ce201220f1d41f07a5076e31a87f3101907663a797e483932784242804b087e12445af8641028655cc0e4878b10a2340a024c4e500da2f6cbd0958f0abe159432080490401072602589cd088612449db8b5e803f009c00f41b9a3661cec8f041a789ea4b8cbd040498852157c43487bd00920fca0ccc62d0331066e23e8a82832b60d441187bf07e5060e239898482c7016c3b4415b80524884909820b0f9e44820abd87726250546317851a829f135c95b880f0b99052604592b711b21bf494a413380021cdc0994141a4ee145486d413f88a604ca09bd6510dd904ce38f8739243504a60a992fb012a0fca092c62128d5032e2a780ca823b025c1de411b8c5a0eaa071c08f01c5032e27480ca803f004c00f400b8cce) (q (ReplayFast.packedGroup 6 0x7844468431086657a4add850d0cb208ec1f4834505de0c5c09a85890f9632aa0b8c05b099605c4a9441a989de10ac37f41098052039c048801308e613bc00084bf016e0424390921309c25a0489081a9216a50b428a877902ca038c48091a90d764b74146840a835313bc000903f002619140d3c30322f1039e22984ef034e000432e81a709de000434c8013034e039c0d4803708e64b1439084ef000242d49128ed728f619648bc41a99f1a46a400981a701ce13bc000869908e605ccabd8893123247d4358419b8992131c91240e7957a00a427781a7000206f431481a90fe2039c2748001302e4e9ca308495049a066a0d4c629157a06f4274802909de069c00081c5035206c490641c58c5206f4274802909de00047d281b180da154cc0b860308c2206c59641a9a35218a455e81bd005213bc0d38001002611cc6f781732a16524c286864b03621324909855313f606a20d8c013235205ccabd8893123211cca49864b2a16143444881a701162af401484ef0002107c6f7960d0b62236435d80e7035318a40de962709d201b42a99817274e180c23084951036093437681350e361622059c0b32c31069e00984ef2f79060e3f784732e421824b0698af0305066ea0e87070dd901de25e8191135a5ffc3c2861d0b3602442738427257e01dc251418f976a53720b8c19f03fe4c920a6c1ff03510136446804d1669050e2c991f5029e245a009ceed2356063c0cd8013029a076cbad84ef0002050c23b917704d609dc149825f08f6308a0a1c4ef00022bb40a1414d83b6004cbad80130336053401480e6829b25c425a8def09ea05c423d8db52f4207440e38641029a536c68b419b957a063e0f18012830b064ca684013802646c20bec6172c3505c623d81a682d706d46d74155832618bc15e87f9274a5f020a6c52d138211ec27a8c5f0c5e052e32f86650a5a12dc15e955529cd004e0098eec80a3015cae2866b0ac21102009c1db235601440098aed09de000439b8048828f16bc49196a68157091c1544013816e1cb4009967f15da13940368971012616bc6f780ab08f652d4bd08bdb26f2154406994692dee16b4347874b0fca1f1418e9579060e508435c83d281a712dc365940d0c2502ae27280930b5e46a423d94b52f424de40ce828f028e13940368db50d72593c0e58371072e575cb42830880271a6c576801280cb18a4069401389ca01b4a2989710b5e37bc009847b2f422f6c9bc957925c609340a5855703d21d64ac7855f27ea0e8c55a8870802712dc272806d28a606c40bc986f25c609346f08155002611ec220405180a2407c0328def025a053427780011bde447c23b80ab02b70d0caff414d89de00040a14065957a081c6f7812d09de0004032814389de1cc402440659bde0194055c12d2445019623b805b099608e48fa9177122e0a1c95b91a90156067c032825b216501966f780652795014680f869b157a01446f7869f23520534880814302d611dc1a0414d957a081c145814d00b608e48ac414d9bde050e09691b28213132c08440cf87fa033a096c12d0285051eabc8707028d052e25b9630828f5bdca344129a6b21f0c094414388f61384b1785530c464f6c807800f00e2507434784410eb212549d385ff037e2094b6c8135167503ce25b847b01e5050697f887881e7138480780f2825b139c096847b201d04b623d8ca509c6188c2a993db054a1a1409a878d130104961299582822f00048e841158c464e9a002c6530009044e45197068213132481f40e984f24dfa054c27d1685023e063808f01d2052c0fb80a910f9040655a886c81ab0274256404781aa04cc02340ed853e476a06ac0d5008e20ac22940d5a35e478c3998046817b0a7c8f54061ab024802023c0bd008e018401494f72359034e0da96be800f105c2098332800705a4a1f8003000d02f639d8046811319441884047817a46bc076804680cf12d4370960a8097194468f4047808e012c02391e50e3a478a025d21b0e324862023c0610c4602e42738573008e479c6ff881723be59ac1408328808f0184311857309ce53dc05c804723ce205c02584191c365d9c3d287c91bfe02241948067052e0ff44a882a502be54ec2c8856b2662034c7a88fc70d922922069d581112e4b742e08515239902262538077824a4d4a025c06123ce377c02380d90b5e067414a91bf0b5e018402592811fb6200c06a404b852a46fc2d786230ae6139c05c881700ce1b3c3668077092e012c242843f28164be46a6978f18dd01de31180b909ce205c03384a712ae12ac2d784c1039e1a92033c329015e0ff458e4047a13e16bc03094f714ca011c04492191f4e482c88c91ff02d2528a023c0470c4653dc0a1848527c214d46818443092e019c03b82971591022603095310c4615cc27381430172479c40b80890832062c58e979900c606fc9a98328811301848f384c114ca188c0a185df00ea0b9c8df829501a6022413d936c81a7188c0e381d712ae12a43524089977a2dac1ce861480cf011c1a8835b0259018e17f821080c302f4030403b80762202030c04900c2022424280b90286000431d901100ce012c242913f0a1a12dc9f0939f01a600a439d806280cf12140a1863b2022012c89f853d0cca197c29183e3096e6054033929908be59842b1849f09425cfc3b287dd0de6) (ReplayFast.packedGroup 6 0xbca1bbc345017e0d9c1b7d8271f190d7609a804508361ea41ae8a82868b0d141b3436386ce0ddc1b798271bde361c858834b06c50dbe1b3982706ee0d9c1b7837b050611d4a4a437b9bde37cc1a5437786de0dd61b3809700ea5ef21b7c367304e0d9c1b781f486e302fc7ad436f86de02fc6f78d4525560d2c47d98751ed90d8e955836320e90dbe05f8faa869718ac25884dd012a368caa182dd08521ada0c8c61f09ba58ec231829a80ef188c25e819100ee1a8c1a5436d88c651b21b5c0c1008d0da6c22914a8537187c26e937b092a125c02f84d1256e241ca7f92bb033e0a6c228436786ce3bec3978eec86cf03041a64365818202fc7454363b0ea23ea1b0d07724410d5e3ac87b5303d0d56068981e85db170c176808485a30b44057435382ea03ea1a6c04703ed0d2e04884bd084d0d1e0f88345b04e07d2185c00f00360c2ca55434389a2108404688d90d7651b21a0d211231e33eca2d433d84c260a219dd85f2625023e0478905006e016c03e94c71116057c449833b2625023e44d87d5011d0cee1388ebd01d1023e01b889b111e4c4cadd949704e2023c0744339806e016c44d888f26260b1cabd949700fa09c40af808f21310cdeb1d84a72fa90cd62588426865b445c8559471241d0cae018931904c24e14add411389ba205c312811286533164c1891a88637016c2ca4319812a0bbc2564317883e245218accf1060f09c418342dd812a16841f942ab85560b72189c2892b050c4600084b30d8e0b5c1e686ec8613000426e86c70612193414482da8613170c176955c860f192c16b430584c20afa156c4b10559013625884dd00990bfe13e812085fb0254c1c4113949260f4253890d0226181217cc6cf0b6d0bcec2a88a681c7136c07142ef8b5216acb289544808703d402142eb853e46ca174c27917a504968d886192359023e08f8124807f00fc04740518f3e0142065c5a301950b9e15a97ae85bb0acca8942db856a557a00fc021003d0b5e6bc800085ab336c00042d3856a124a167c41f091d08060ba8200802316bc00842cb8e3246d2163cc5926250b0e13e8264858316ac18a42bd892a13ea15cc46309f509be783871d1e7506ae0d5871d04dd0ade781871d1e510ad625980008567137400042af88ea243a156c6312665004e00982e683ab004c0ea42a7802616fa151c0130b9d0a7600996a4852f004c7394293802649fa146c0131a990a2e0098fd8850f004c7eb42818026396a13dc0131ce109de0098e9284e7004c30a426f80263cca134c01324c1099600991e284c7004c90c425d802647fa12dc0132435095e009921484a3004c733424f80263cc2124c0132095091e009909e848b004c86c42418026436a11fc01321ad08e60098ec2846f004c7b1423580264372119c013248908c6009927a845b004c79a4221802649da10bc0131c05084e009907c8423004c884420b802645120ffc0131b8907e6009911883ef004c77a41f5802646ba0f9c01323bd07c600991cc83d3004c81341e3802647920edc01324c50746009925e8397004c7e341c9802649720e2c013241506c60098f2e8357004c78241a9802646520d3c01322e1066e0099198831f004c8b041838026464a0c0c0131f1105f6009919682e3004c7dd415b80263e9a0a6c01320ad050e0098eaa827f004c832413389c2166c1f9412180263e52073d53b01cd004e00984ef008d039e30286030b46039a084c47b27b604b494f86850ea219ba073c5a500a1038e2d383f28053098401440db94ca4412014c0332e89004e014873500263bec2778001071a004e39d80128143205c0be404d8b42060421140299dda004e009802901c6036c8dc804d01421cb40c884bd006e11cc21584ef0d5e488c30796012a5a24640d288fd223e0acc21840e3809a166c6f7861d01c6139c95f80a1012212f4bff85b30d6e0fca071c0db237200a42e340db905613bc014804d0142012425e8def073601dc34d40a189de004cbde8029814200a4026801309de00040c894910e42069c29340a1816e00a627780010052066c026801301b63ebc0c180a081b700a402680131b7a13bc000819b03063e32050c133237100a602680290b3613bc00081912f6604fc8dc404f8b3612ec0be83692e6614c40c74029809a166c25d84ef000200a400984730c3a522c8d4804f01423ebc85a92132eb205b4a85850d0ba61f8c0be954706d102860268029002611cc05080db0992407c02d814c81430134014801308e613bcc3880a101b73e94bac8dbc814313a4000981707fe0aa41269460809f522c8d4859b097613bc0008473299e0634532850d2f6646e43928faf2242059ca85404da3620424073804d0e5a004c21584ef009e488a026c10901ce004c01b8473083e13bc000819b016e01340ad808d00b6036c071817729220284a1688fb120a23fc95b81e1111e246c99295e9292e56ec8fa823b07d2048c0908e25035502868588d851b06028484440e3883e44840a1911c81b7016c0cd847301b64894858942d01c623ec37e897282b740ec3388ff0809b004c239901f00b646cc8fa815b1232246c47e804d22010426009802902121a6c0b8872d242105c631180290bbe00dc239841f1bde154c7ae82a503520234265805b02e246e430885732c1a584ca968919122e246c08188fd256e))) (q (ReplayFast.packedGroup 6 0x1fc03b803f000212cc26e86c70c3e4decb808463018a078401f800101be031430f84b326f6118cb8082d300fe01dc141812300c213dc8fe4123818a00fc00084b301be187cb80937b08c601fc03b86c72916472c19a809709ba5b8408982bf1122094c5e981cd089d031601f800101be187c259937b08c65c0405f80c481bf01fc03b803f000212cc26e86c70c7202fc16a970108c6031409180df03c342a418290be81bf01fc03b803f000212cc26e86c72566037c16e8061246a47f40a3c16f09ed018603f8077007e000426e86c7057e51b4130889100c1048e01f800109ba02fc31c84b32e020b5423180c500fe01dc3639203060a48da06fc07f00ee00fc00084dd0d8e44ac1829114818b01fc03b803f000213743638f5f1f463ee4019812280ff00fc03f82d30bbe01dc00084b309ba1b1c30f937b2e02118c2438f151d7e3b4ca368891017e3c0474780392b025e943538f1880ff01dc01f800100fe030475f407f80ee00fc00084b309ba1b1c0f580c10c720b54b8084631e2a01fca3687031e3101fe16e970303f23b4c1418f150ede3c6a03bc03f03c2037c03b82d3000212cc26e86c70c3e4decb808463028e025c06281bb2faa01fc27b90aa8377224447d83152625051e000861f09665c0401b80bf1eb63d8407cc1a126cd01de01f80df03c201dc16982832af61b1c00084dd11225f54259861f26f65c0423192c5298e542c28680f904c2483207cc00109664dec231861f2e025d6416691dc80ef00fc06f81e100b60004259861f26f65c0423180bf0376000405f861f09665c04363859b066a01dc7c980010c3e00dc26e816080ef000430f84b326f6118cb80803700b63e9403b8113111246e43c8807c81bf051c06f81e1007e000425984dd0d8e18e416a970108c603e4858830521a103e623180c50d8e000426e95bf096603e413082bf213903e6006803700b637bc8578d8502565864b1b907502e6422404a91a907e60a2417740c5800212cc26e86c705ba03e411d8261298e0afc06290b8847741d485591a902ce03aa0a3c0df03c200dc01f8001096613743638639017e0b54b808f5b1ec2118c09140df83c20aec01f80010966051c31c82d52e02118c96291d900021374363946d047623ec06f80ea828f000425984dd0d8e0b74b819639028e0a0c231957b298e224495a826106590aee0f0803700b600fc00084b30c7202fc16a970108c60aec0ddc2f31f4a06ec7e442f3806e000426e86c728da222447d942d26ce3ea215dc0010966137436382dd05763f2c7d28f7309aa0cf215dc00109ba1b1ca3688892b760aec9b38faa8577000425984dd0d8e0b7403a93671eda3e0c15d83212f520a248d442bb84a6000425984dd0d8e0b7403a8f6d23723e0c19081cd23520bb43d8423b80021374363837683c3078401f823b000212cc26e86c7018218e416a970108c63b0414dd5a328da09c447d86df05ad08ee01f8001018202fc74341f9890e58e20f0c03f000212cc26e86c703f20b4c9bd80c108c6078414192c52af62244a36823b08fe3c9211dc00109664dec23184dd0d8e55ec448946d2a16143406086272eb200042599701059a3cb20f0c00101821b1c0f0969d066907e601f81f903d5068e28a92c50346564a0fcc1f90002030431c82d508c64b1477b41f9800212cc26e86c72c720b7423180c1050655ec448946d08fe3c9c4c58ed483d700fc1b2800083c3000425984dd0d8e030431c80bf2e020b5474a8e9108c6172a0d1c60908c60b520a3c00109661374363963905ba118c141946d301900fe01f814723a10686444819189ce064414d84a706d905862378682828f00fc39791aa82472c249b3403f807e428c0d08123007e0d9c31384dd006e016c23a81a3258a051c90f826100fa531c444828302c25a041b49266828f068c23a9703028e18640b084f72421068e05f803708ea068c7ef8515300e3eb20d1d703017e3f347d696e10cd9068601f90a3024600fc1b380bf1f36068473c8e7b08ea488c9628261250a531c1a5828283434acc23a92c523d2051e31c84b1028e05961309807298e1434aa18282828f37bc715834b223d048e01f8264811311a426a803700b60aea03bc4e708d20cda01fc077007e0dc203bc247007f01dc1b3803f304e194423a9495291a0a0c1bd82f280ef0d1c1b3403f807e0d1427383670c3e01dc2d7808908fe154cb158ca5201e02fc15298270ca211d46f794ab026a0d642c3858d19121ea41a88c3b2966097c3958f8a811302fc95588fb120e11d4c13861f09ce3e944d085432b123db40a385971066186c0cf9529189501de30f84e7304e37bc1b791b10b364afc03b403f868a0d9c091803f0aa65a0423a982703f2165c0b288330112067c3e69529237100fe1b383450246188c01f9827038900fe273803e824707cc31184e70b364afcc138def00ee048201fc469285a23ec48389a10a8613442258905111e2404455803700b6023420f81e1256a4adc28a85df2c7653fc95d8d132b760d8cacd85910346068411d8123018e059435f803f118207aca094363a9fe4aeca4b97e72b750d161b1834506e30d9c1b89827255658dc23a8905067242221b8d82706e10df6c13921c86c70d8c1b3982723650ddebea86c486c70d8c1b383770daa0bca1aec63908fe32941ae42f388ea) (q (ReplayFast.packedGroup 6 0x5d46838085011e011418f81311e4652bc2868dba8047029c01f8021001211fc31c82d5009a0304030802301523d0479d8edb032e144a054c03f00c2002401080c11df2008c06080a7009a02bc0548dcf11225c7476640af81823bda054cf091d9e1f3c7834023814e11fc31c82d5009a3294271900f018204ec0ba8d070046023c0228f411e763c2c18f81311dd659d444b92dd010a47143808f45156a0d743d485f2810b18e409d8d0709c611fc0ba808f201e011418f8131194a0304185841705ea03ec135958f06bd008e271847f0c7205d404780230109023e15e810c804718e409d8d0702ea11fc0228651004602a2042c6390276341c0ba847f09c6403c0608def008a0c7c0988ee10cb6008e28693bd01f6163c17a987c804300041ba8060802f520476d81f921f5004602380c28013018404786c7000213740978011001238f4692846f03ca0afa004c01123960044097808f0d8e000426e8061007e18e416a846328da2244444800905a60784778803100465e9c9b391148013023c00084dd0d8e018409780110c720b54231946d112200fcadf80a70012005c01082be80474d9c900402184c246aa00bcf011e3259d477281eb2cee3c3a008c08f0002137436380a700220c943b082028023048c097808f0d8e000426e95bf0966018404b803f014e04ec31c82d508c60044a9882d303c2005c02980d5004657acae188950a1a23fc678864b0dda0d5c01087e90eca1b7440b81050d0e02bc53588710ad654a2010c35701a22a04400981f01fa1dec01085890bf60fca00bc017010a520477390f504c25b22042cf032c6e45ba00bd20d29024632008c08f000218e416a846309ba00fc09d812300c2003409786c72b7e029c004808502a202cc0c88011002e0662008c097002205cc788980729021434b69917a802f55eca85949311221434325971d05ae13dc7888ed5284602540ba80cd277a3b9c07d800f002d064616a8463000213742598f2524ca48b40dd96372c2e46340d7913882a3000425986c70fe20b9ca3f86ec810b0b54231800d012e00fc07f80b302a202140088191033313dc79340858002137425986c7012a341c176808506aa1bb20c8c00109ba12cc363957b2a16524c44888970a1a192c96e86ed0f920d5c0cc8a8106a5054639c926a8167025c9078e17241a02cc78140ff861206443ec82d6801318e409d818d2f2e14c4b5e972f041a221c53c87cb01fe05442ce858903de014c0044191800212cc363830905ae1bb418894f28247023c0918060825f023c060800082471b1c00084dd08ce0a6a047c08f2396023c8e880610246023c1b58acd1de1048e053803f00c2025c047836b0186013426e95bd240a48048fe8f0108de048c901819111220cea091c061006200fc2c9812b068644544489313058e20b4be3408f80c200fc1b58123040a068410a84671df60984a20808f22cd013631c853103c212c402693e9025e17c210ac0a71e1658dc0759177009a487c0b48173043a447a026c13b03c2374c0264205840a03643978f0308ea4aacb1b8905067245ba102d6b109ba119ca4488fb256e241c0c8834329fe58142f591b28403025c20441a183423ca4908805b068207e6130808e834311d47944199ae3a4cf489e41138cb6257412c933a810f00f46e7955321e245cc095917480c300fc0e68639010e018423f80f9092a2f1a07cc47f2c56003c00d813b0c72154c2c68b252dfe071c55c406181f207340438639018202fc26e80610d8e0b542318199022607e401b95bb1116222447e819128023e1a089c1cd0c72018416a8463010e02fc06095db01f23a3c7c28fb903424b6207cc03f00a6021c0e68639018202fc09d857301f211fc2a98981194a4f6c16a962b054a163429b8a75064e0c2cb6c835b269d03e604381cd0c7215cc01f80c1017e137403080d51d1603e401b8f9081f302fc0608e8b1f2618e416a846309661b1c2b981e12a62137409d819105f2044c44495bb04a603e4b2881e584c237ba07cc6ed27ea2a04b0440d580a6062c14482fb070e5e6c16d8b0d01a901860e68087017e3e4405f836500c200dc1b780f91f5907860c68531197d021e0e68639018202fc26e808703c206640f28fc11d1e3e1436384b305aa00d4b8084632b762c247dc41e583c2073406080bf033218e426e81e50d8e12cc16a970108c6576c0fc80372b762224bea85e91f0d07e6744821f1d2107960e680bf010e3e6a0f0c1cd017e3e4401f8053010e073431c80c1017e13740f284b32e023e343638e8b006e3e4cbea866c835f1b1cadf805302ea033468381e12e26521409482ef05ee53e46cd81fb042a5eb434381af276507ae1c38ed70611079606080bf02763f947d68e9909aa00dc13084752be206947bd980927790136029863909ba04ec0c68531009a5af4b128205309e009c16880cf03c9021e0e680bf010e3e420ccc7551f0504be0c5863902765e5c2988a791a4606643e5859d0b12163c08c847f0ab9021e0e680c1017e07aa003c13b0fae0b6400d812f05f636c40c580630c72030426e847f201e11746528a75000e021c0f289b304d907ae1b78e8a83c356fc100946314164ab20e6c04702470004132834703ed037e18190f0818b192c129846480ff00dc5bd921e80ef107c9e240619f4a609c7e6403f81be) (ReplayFast.packedGroup 6 0x18e48838029012202248d6808323650226014800301221c8c044808323dd022600191da810711a430c4029811200a40418a4b2355022601484b10c72020caa1850d0122022415691a902da29fa044c089005212c431c80832a86148428685a102f6596c6d185df0006001c0488aa12372202c31c96392c3e11d420f805b2c7a338467588fb0bc2053a044c029000646da014c0832f1a1c8c014408381224acc00180830e46443a041c09125664402014c5df096218e40018091007216846d1817b2a86292cb2d850d0a5e14840548029030e1fbc3f18823011205b40588891256e25fc0cf880701062e52044c4b11c7248aca3c82fd245e02249e940a9896218e4aa185a102f6596c6d185df00060244114827d11224adc4bf819f1b5e201ca0f87bb01062e54603816d0776471a041c01b0a4212c43cf961f003e2c6416e864319c501ce2a8859d2dd900a600191f2800f020c0398463012218e4054832b0052120c00392568153020c23180910152000c241847f015e481a054c0a902be0a0c0b684b12a86368c2d091a9000606cc1569303237215dc67f81cf07660562054c0830152000c24192068153120c041846301220bc423f91ca810701cc23180910856001c04184b10c6602a416591b681530594048408388c64b14215800701060d84944408388c64b14014921f2e9211fcbe8407388c6024404184d701664b14054829f2362020c048846309ae02cc054829f08fe18e403980eb235902ce041847f0906118c26b80030122029c01491fd2cce24344518162816305b417440af805247f4900867f02de4fda041c4830006118c0488083015e4b148f540afa40e051c926408388fe120c31c8003012200e405380af2476481c9b38889256e020a057c00308c6024405880af08c65274bca82831c1102c6909807301d502be057833f288102be917826102da531a054c039252a266c44f889311fa5c7cabd4091869a03040018efd0e463bb2047c00303c5021e13780031e7902160018efc80e70a0c0b6876a80cf18e467c4045835608b2019c16f02d2084a010c72f05250046049824a8007001c00184dd095e120c31c84fa80130554088400589064e24c49858f0b0e003c0ec877d15924edc18f8ce30ab9000e0008265069a001c001803300c2619c0964003837200cc00180f1044e0212001c0090066001c2358047053a000c12781a900225bc40e84003810a069426a80070012011c23580050066004400180210361002600280330012011c1088045048a08e418d823e808b011c01981f7256606e2002c007273e0114bdd8033096a14b40c280f1050a00240398899129a53743178067048e08440638891256a4adc46394d102be07dc02d848b033e23bc395800480cf03c4142859b0002015c29c806712da12340cf821112be091a022c0070a5a18bc00480a7008a015409d92f5031a5894b56933911e2127425380271652033c6914045800e4e7c0198009008901ce0399313047101160fb81b904224acc12340338002001c02380450c46048425c9841006614d409d8189277e086430380fb27060a9c0438ba507920502043c72f04ad00ce02281210066001c00081093082023c042834d031e03242cb949908de021a019c0450242001cc20808f012212e42d98047001207dc108859703ea085c123986704c25f0c019812d08c60324add8087810e2222047c62309ce011c003823f04a2095c0d88033025a0724237816126ce129c584408789ce0d0a042c0090421004629a847b00aa110c09d8de509c6062c23581fd00c6006cb2383b48013029c008800880c307d456680c88023025c0084005846a066c171800480430724ba381828013001c52580010092139c3119785036a169cac486050a9e20740238009097205dc103802100a20b84153826b052214cc1dd8ba503e50026023804909ce188c2d39681000e600411b815b0396002413b404980020994022c001008a20ac024404583ea1ccc0db400584be001201fc89f12fe242444584d108de4b1c11785dd04a6179c7ac402189ce169c95f8410801300cc0b04007807e0024271813b000e54c43118553008a0732003c0070012138c030803f014e073423f863905aa0134010805b0062021c928924b09f61354095849522624f2c042819f238a05ccace4087800e023c0438061004200c402d80a7007e07340268007015204ac397911481534804115912e810f008401f81cd0c72002403080070276021468382c711224adc043808f8e5e480a043c97f033e07ec0a993ca804307340608ef1000f00fc09d800909c6001ca9886230aa60084022c47f01f2403ca8193db0b1a12542d285370d0a5f6c5ef8764804753dc02983270aa6188c09d950327b658ac2c696d90a6e29d418587a9052a02c2003c061001200fc01080c108fe18e416a8023008a001c043805b007a005c0958169244611d427b4017a23e11d400b4087814e11fc31c82d5009a4a148a595ff1142223403f40078046609c043803f00c2002401080a708fe18e416a8023008a11d43289495065205a400380de810f00fc03080090042029c0268023008a021c6e78891256e0df4aff910a810f00fc03080090042029c23f863905aa0134011804500b6446c90e95ff044e227c8d48893000e021a022c47f0c720b54271900f0276)))) (q (q (ReplayFast.packedGroup 6 0x5a0c85a8acd21a5008e04c8007214a0dac013808f08fe58ac007801b27b6154c30f813b2a06163429b802302161f2c56480f7129204f2011c36b004e023c23f962b00e24f6c30f855302761634a0e95030a1a136c807842b012e1d5c4ee802300de58dc8d2406f8cb6026a011c55302761634a81962b00de01c401194b3037e03d4aee87ca8137609c8bc4099800e429404c809b06d6009c8f580b114ca443a058c16901d5026e1b5802724d2484c532847504c25b2489d4099811e02361b581e1004d01de13c81f4807f0b0c0fa4029a226428a013c0770402001c01396832131009e03b91b3040202340138099225201dc8d88027013201dc01f805b005246a4416946522b100a62c9841f007e00a426b81732af60524448409980ee021a013c077004e4402046d1ab00ef1c8c0144027807e00c4014802700ee470c04693cf25725e92046c02700ee470c0b38201007e00a426b800721625a0c901957b11224adc175929480ef00fcaff889f112600c40038201004e00a40468c9701321c8c8d4807701364224b41916c813760448d5409980620264bd291b0813348a4b4190ba811b57fc44f8893058e23f40188c9700b6107c989957b122a057c0b386bb238a470431c827109661bc4325843719e2143423193a509f5009e01f8029004e224495b95ff279e46ca013c03f00625e9c003808d214200a401f80312f4e023404d889f11fa0804b4191cf027600fc989809904e258543eb850d004e0e84072409ba79e57fc90e4099807e616c989408d840218ac01f803100b600a40038193011a6044b95809901361fecbca82892efa5bac28685210b3e3624b288d872b62363a04dd0b3055e431a04cc03f0062016c01480070d7a444c85883172151023601f8029012e0234b97914c811b1c8c043c007213101de13f816717a500fe0fb80991de600fc0338efa807f001c75c8ef900521b4c01f809900ee5c0c15b40778d7a1b4c01e84d7011a021c03b8c97113657ac6e795531d9a31644168ee08133017c01480991142242c6c8803f807e3bc204cc02913223bb202ac0071d7100fe01480072d061c8c75d4029800600fc8f5800303c6000c8f78085000600a4894805502ae0694887405580aa09e48db4055a36e471c13e972f23e500fe0018007214a00fc04280031c1600c402a8231052e08cc64b820b08ea58dcb0c817d02e620b40784055800601548878085000600fc02a8099013602c401880b3017a030caa9963522f1030e8d29675244d02f631c841f1132224446392b7312225fc0cf93cb092a02f491391a528865c0493740bd82ea04ec8b48e1f04fa044a059c085000600fc02a8099013602c441680b3262655ec074868c816703340ba863900a6016c4488895256e223447f897f2692067c2319351093a0af2058c0310b26495c899813b0162461c029882d277a48ac2868173120502c60ba863900b62a7444892b712fe067c9a8849d092a481c15c945c815f1434b0a409b80ce026a056c6392e01026e042805b0132135402a803f0006001c04d923b2276083c0569465232102b631c813b1a0e05d43eb922f02e656740cf935106e61c1204dc08500b6026426a80550b5e00fc0018e0b013602b423480af1ba2586409d815f11d61f9c0628312815f11a47058e0d2c3220b40b991c6815b029c899882d240e2cc4915827912e9026e8e9963722d1026601f80850006016c92980ad00aa000c8a980cd013205cc04d91c281330214001803f24a6016cabd8895111a11d404c908e80ab0214001803100b604ac01f805524a502b6a3291a080ab00c402d812b00aa0266130922480ab00c4bd38895111a026201fc085000600c402d8007015a00fc09590e72d0608c201fc085000602b401880af2d060154118827b04422704aff81db114222349638331007d02be05680070482439c6d290e3090657fc31598110a5a227c45090952712624c449888d2aa643ac0a58c5f2932434a056c007015a082cb419084815b6004014c00721490066b158019005102a6a75845a812312bc241937a8113120c996403f84be05f201cc0390121001e0488007007301d41004029a7b658acb618132800f024400186390052022401f8723015202b4ac08891256e001ca3391ee800f022401f8723000647bc0038639012200a4044803f0e4602a40569581112a223401c80a7000623fc058816f11224adc959897f033e02bc9b380ec815f18e408580ae81634de41048b30815f1364259807504d6098405789b7175206545d940afa21e47dc8b481790726471a056c00300724a1c05e82610966000c056846f2e0249a2054c03f0e46000c8f9872f007f000c8db80b10122135cac0889725ba05bcace819f1126022431c8003000e00e48d992b3220202a438c91b5021600fc8d640a9a3720954306880b235205e4160882317f1022605780b30152000c0538b31011102ce054800323a602be00384af26f502a60548723005202bc04840b1805246c2057c475258a46c2054c02900060244054980f244102a6014800323d60b9404840898052024426b9295113e224cac087232401020e9038acd247500a6003932d2e0600a400180910106292cc0882830112489493691a104ea5d0c5e9408981066044b81802901221c8c907974b22e9020e04180290006480c39192528107) (q (ReplayFast.packedGroup 6 0x18a4a9284e90c02180c40d80b700d201ac03685a30b4a5624b1380b9156a0ccc09a88b70f5206742c680290911020e2d3936e80c3578c0f8403f82e2097456683e680670a8c1418033047d000601f80bb0002578c05b817101760004af180b9277600fc08b83e71de22b3412e403f816e02ec0008061007e020a030c0b70176000405c81f715da018414382692882098a030c061024102f605d80bc81b714b40a5843c807b18e401e40af88ce04e201ec467290241dc04380db01f24b1401e80fb09ba04440bb80b3029a0174a209411015e03a2088c4672902044c088813984c2510418381908227119c223811304e2510405e41138d8e56fc21582db05ae04cc32583190306524a01ec03d022503e601e80f902275ad405e40f981b6119ca409077088e10ac04380f92af657ac0af8271022603ec04d813385ce0c2416b411384f209c4089813301d205e40a1944905ad03e644a888d26ee02f206dc0bd0133119ca40907704c201749bb986d28820644a08888b04e2192c28688932af6057c65f80992afa03e49628a6501b503e614181830292585409c409981f20b5c0b24087810e137431c8099095e4d7a04cc0c11a8237bc04384dd0ec20c9405d8099029e11d483b817b0d8e0ad40568202835f02fc08640879bde02ec3918086835711fc24181ab01c906b639780e283570624075419f833e137c26c80df09be137407d80c109be02f4071819530da04320d4d3c1018905d60608174833f01c40cf80b70241067e02381f70352067c04581b900e209942c984eb09ca078c26780c8835307d402381f700e202dc27282b30242078c0d2d86d0191068623492c4833f13a426d8070833730d462e884b0c72314a0ccc4e90541065e05b8195817e01c20c9c0c100e1064602e8464831f09f4071418b895e04ba0c4c27d2882033203bc0770241061e98682de8007000cb6f4183800619520bfc0032b5d05ee0018d7282f3000c6b2417780063aba0bac0031d610596001906a82c7000c0d64161800641720acc00320a1055e001903c82a7000c7524151800609220a7c0031acd05360018ffa8293000c7f6414780063fc20a1c003208d05060019008827f000c801413d8006401209cc003200104ce00190448263000c810412f8006408a096c0031fe904ae0018d68824b000c6b541238006405208ec0031d4d044e00190168223000c750410d80063d22084c0031fe503f6001903e81f7000c81740f9800641b207bc003208503d6001904081e7000c82a40ed8006414a075c0031d510396001903281c7000c80f40df8006409206dc0031fdd0356001903a81a3000c81540cf800640d2066c0032091031e001905e818b000c74f40c3800640c205ec0031d4502ce001901c8163000c80c40a7800641c204dc003205902660018d0c812b000c0a6408f8006050a046c003027d021e0018d74810b000c6b1408382b60bfc143407b8e9e0ac418080d6804301ec391802080f7098c38c825a80e3000c0f4406f80ba00d4bf8888b1126513c031d4e50515017e31081bd0276566202dc0032051001e00383f280ab18acc08852d0906297cafc858f069e4caa027c727036d00e63178774804f249455840238ebe1d343308db8803311fc00c40079a2a17fc2d287bd07e5000e00180bf0045000e00180270e46001c7c64027800e3e72011c003002f078c39181f4801b11fc9ed400786d6009c011803900aa00c402f9683000e00349e7889f1126005cbd380da802f001c01c805f2d06005c1b58027096635fc8e7400d800e00e402f96832355001e0378def06d6009c02f953100aa00c401c861f002e12cc26d802308ea001cabd815f001a02542d380e302fe108c95f9479033e5cb4031400d800e015423a802300de00e402f8031002e0dac01386f900e246c40278124800f008c26b805511224adc23a803100b62254446807b010601bc00b800d000e37c495e408380720dac013805508ea531c0af805b211e222c47e963d0a1a32fc01184d7112600c4af8819f00de017c30f84db02fe46c4038d7a72201017e043805f00df015401882af0045017e00b836b004e00e402a80310966008c003805f04c25d14231937a80bf42a46f780f3310a08f4855405586d6015400b836b004e00e430f80230df2017c23f8553021658ac9ed95030276006c00785370b1a1f2c56480f723f2071c3d1405f804601c4041805f0a1a01bcc2b84673035020e046803880bf01c401e836b004e008c532805f2c2a047409c809f1122241cc2b806e80bf0dac011805f0e463c0a02fc05f00460dacc2b93b9121a3b8445192cc80e300e4b418070805314d428f4017810a00a413180850052005c1b58027000e12c46bf90b280ff61b413440298e46008a00bc02306d6029c041805b006200a404793cf2226228444688092d06005c03f924a802f00a4053836b004e008c041808f0062016c88993cf113e224c4049683012e5e9c53280170445023e8da80858e32008a014c0072132020c018802300b6001c01440838106008c1b5871d1df5020e1b580230e323c2a038c36b1de101be1b58ef2804b5e9c108402380060dac042802300b6023c1b58027000e009403790b51b4a4324096988521a64254237945c80df023cb4191d2804b0094875968324ad00960378553004a1cbc903406f8106) (ReplayFast.packedGroup 6 0x27437686f1051609c4144986b0e8a4fd454082530646091a009c0010c4600440de86030aa6076c05c81f702fa511405b828a8023013c005c09f017202ec00980110aa6177c0de882b0c5215942b0856300160a9c135801d261a14ccb1384e901960004049801b0042066438480d30eca110400780152cb25a7c324401d987e30045ba8c390692040c13989431282259450188bd2d42101c09381631852310406c83e1143630ba009c0110aa602ec0058629105602e40de85df00260074153826b09124c3461f8c01187230dc13989431282259445e95f5061a0c3c0b1401d802600442a980bb001606f43149627000202e427482a704d6007424a84b709724ea40fb80250b1e051405294ba804b150c23180290049007605d800b01720a9c00980110aa6032c2a181bd0c52589c00084e9012600740cb87090f2607dc21e802f08c600cc0168063039500ce12d817d00de076a016c02d0e460712016c3a7272100761538543003a118c05b8025008a00a602e8029006a018c03e888b1112224c4839553089a0a4a00ec26b087a597c61e40138022154c06580bb001606f431496271056000405c85df0ad615bc153826b00264c342748093003610f43848020803712dc010401398022dd461c8c37020609cc4a18941140622f49eb816318520c3433b8a5e802300040de86290c06206c0088db500da13a423095790d120aa2008c011037a18a4301881b09d218042d28001017627ecb1380b900265964a5d801d00d603e43d4858d0d26122421c86492815004e0de86292c4e13a400880b70c06206c30085a5000202ec05c89fb0016006c02f8013004202d41478a90803706f4314962709d20044301881b0c02168c2d28495000202eca9280b913f6024cb4f80130f4a02d43b2801b0b0e150401087090dd9006e2bb84890036539c0104029834e0604c36817c804b076c38c8268803713f42224013ad3e16242c684890872502c05586488023000405d81bd0c525494301881b09d218042d295890016589c41580b90bbe04ec0a294bb06f24d6c05b81d303ba00cc1538ba117522e7c5d38b9304e60f740838941117a058a005c0bb004a00a400580110036159400984ff037a18a4b13800109d2024c2aa8563005a1504c338053007e1f743b28105008622dc07780dd0d25010e20a841b0b7252ea01fc0010036004400584ff0052158cc338555037a18a4b1384e910d221cc10d881308361d94a5d85b9020900b6314859b09761fbc05188728053009400580110036159405b80130a1a02e40878537261a00b4014815b2a160972014c00b0022006c2b280b7004a043c29b802d0172004c98681f70a1a0004014828b02e2072c04096b48053542c014402d806601940ea4029846661b41f34025803602dc00980b92bc63bc401f83c48037154c0084013801614b40058011000215849bc85330aa602e40fb84ff037a18a4b1384e90036039c409881b00a219ac3b2849729825a7c349831d2975002e00881bd0c52589c00080b909d2002c4eb80cb0aa6004c0fb801b01ce204cae284b9004a0a1c131807f05250096012872f0389009638c825b159a0a2a00dd78504f607fc1288281155639ba009c00b037a18a4065805713ae589c27493292c16204c3358def0e5e39ba005c0b700c2549c05c800b00da006c314802503e207dc00981f2804b06f42d381c102ba509c505401383ea048401b8025112a22349b580c8801702e40f895e32a4e07dc005804304a1002e0088001016e07c4af195270aaa154c0659659037a18a4b1380b909d2002c24a953b2752204c0148013055100a60de86292c4e07c4af180cb001654ec40996512cb212540de93cb0c5254ec40984e9275200049ad80831a120ac414486eb2bae4d64016400b8022000405b81f12bc6549c2aa8553019659640de86292c4e02e42748093033200a42d383f3275251e43d287e9001604a4016c87303ae55da014c01305520ffc34981050eca1e943f48100802759440498243049a07b408287650f4a1fa403d800b0f1e00b40788013044a0c0403b819d030d00460de86292c4e000405c84e92b1254943008603092a16942d1881b0052027cae28011016e596405d806900a600cc154935b049a118498684890b0e16140e981dd016a2f5c5d18be1058a095a034c1bd0c5213a405c96270c021254301881b0052562404f85a30b4a571400880bb2cb2024c034832f063a0934212846101ae04ec2bd4069800206f431484e92c4e180c40d8029013e004415496588023006c007806b00d2004407cc135141d027e05d986680871d841928001012602dc21693ab051a015c029828115ea068428e40298c5206f427486010b465494049802900861d44216805700a61502021c043000206f43149525005202ec05c9659016e13a430085a30b4a164424a89fb2b12589c04f80f92f7a07c4335940b15da5a7ca6040f985125944378409f824214340fb801303e600c40788279013e225c96e85c10f921f4409b87230525010e05d81f4805318a40de84e90c02180c40d806900d601b42d189fb2c4e000405c80bb0052619c20c8333026a1ea42c6961d09121a4c3f68439298100a60de86290c06206c27495892c4e549430085a5016e2a5405d806900d603c4c338ab5026a00a445b829525f2010c0ce4029837a))) (q (ReplayFast.packedGroup 6 0x121c009813b01fd000e006800500e25a0c0608002801b019c038400b800a01c4b4181ad00220564085800b09ba5f64001c003019a065408680e5288200041388279026603d2005c00500e25a0c00881ad02b20034005819f2fb100460388009002200540d6809a802b01c426e863702165f64009c00305aa118c0ca810d001a000400980cf01aa46a40b982c8802701c40ca810d007a037a008c071003200440d68075001600dc23a809b00e212cc36387f1312a2f42007c071000a5a0c097400d800a01c402d800d009a1c6407d400d801a016c0028071017e0434bcb818d018214c4b4187cb041a05640ab9703007a0582006c05b000a01c40c68a790b3a04ec00085310c5616242c7847f003e1574b12811900a6348a002c0010009001e053865101e50016003812f00e2006400280d10b260654086800d001e001c00981a30029004e0968147015e004a00ac07500e200540148024802b05bc28a85930116033c0ab84670ca2012c26686d7059d0036038847f000a003c26e80bf0c72030408682d5001a000a009c109028e45ac0a6400d80e211fc0068475258a051c83b814c800b001402d4007800e003e03880098182002a003c07109ba10ac31c8483001900160008007002601c425880870c566044015852d090657e49c482d5000a4bf40ec800f03a605142eb8ac500124e52009c0fb0026001c03884830a5a604404386330962005405884d900e6036c38c80b2802b001c9cf800300e218cc00a8261302209ac241852d2bf2192c4c1810d14961c6413a801d025a0584141873f0076079c07b401d800e01c4241852d2712003cafc805513066044043863309621364039815501b6471414c97790299005603884830a5a021c25880cf0e32136403980db02ad004e003807101f660449cf898300060434c36974b0245001e0978071035e001c0098157002a007404b847502fd007600c80708027001c0088013002a01c4328801b83be006606080028027005403884b1002601c4a2080ad02c1005603881af002a09f404d401580e2055c05f8026800f038c0c98007032a043401e8070800f065408680710962005413a82790032049409580b1000e03da00ac193002a0066b818070802b000c0958195021a077c325811b0e72031a006c18b09f5002e07d8719000603ec0ca810d013601c4005810b0035002e06f986d01c5001e0118038800702f40fb40018002000c00584db0c4e00640038195021a007400a80210062098401780cd2d0211fc085962b0aa600340a082d501e60164054859702d25e9c3a68895112e223496e8079023e26042c690790a1a153456495330b822524016402f8002001c0ca810d0016006400a80210062007400196b526ee03b444582d311265e9c0a040158002001c0ca810d003a002c00a84b3007a02b406f402d8f9220c40cd401d8002038a003c01d00020064072800b0182054c05f810d08ea00740008157000600640728007027a063c0b4804b02ad001e0018001003a055c00c80e5001629940038147021a1454020802d2782225447f80c12d02054c9e980ce805b00040038027831e043200ec001003a001c0868a650032002c00180c12d0200a40ac8027029900a613e802d0052241444d9319035100b60c48020805319449558e610189009e00980258342058200ec01d000204fa00ec72f0039008606080ea803b0004005801902b2007423a8012803b000400c81590006002c00e80bf021a05a4010850d002604ec04c972702c100860ac80bf2a16043200ec00b000206bc00580010e5e000c00c8159029a603c00940198122002a00ac0c10015000e0058001035e005400186290002006400584b1003a1c6407e82672b3e009c2b08cbe803b0064000801d02ad00660008021004a0064009802501820064010801500060094258839b01d2000408e81e101120314778816d00961c642318fb702e90066010801500060094258839b01d20004014944102c2028400c4029a2d601d400a8025000206ac9964027802a000c0e388ee804b0004010808d008e023c00a9319112a23fc56692ab012a5ee40a84021800201c400ec0150006166cbd987ef2a4e18a426d81d7038e4c5443940158002016a001c00100b600040018011832a0432003c0bf0015000e008800b0002001c26d861d0b36000c30081c72dd6249c0614011a65a002a003c00b0962136c30e84fb000e000e00e800b002a0004008800308c61cbc04b817e800f002c26d84b10b360fcc00386cd0b66187495f80012732071c65f808516310076044800a802312c401240078c3a002c2588011178e136c2cd800707e60084368874d003a1ffc012c5610309008625884db085200762b094c8802b0004008809a802703040bb4011801618742cd80012916004c0b580c3027e038c098840502ce004400e80fb0fb6005415589d3138a22fc574401d8002006e07187270185005630e82d5038e075c9cc856b10fd004600584db0c3a166c95f84790021004e25884db01c204a41fc966e8023043c04384b109b6166c1f980270afd002e0388001817602dc090800103c607d405c81f7034a0004008800b037a01b40e188250b4a0452008c1f5000261c40de86230c06154ca0785a5094e54ecb1380cb017207dc04f800b002208840ed801300a208ccaf18469016e) (q (ReplayFast.packedGroup 1 0xc04d872b001e06540868003001600140389683014e46e4003827d0035000e03884b3015a01c431c800100060654086800b000a01c4b4182d508c6) (ReplayFast.packedGroup 0 0xc0008049002d000e05d80710012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39795 : (runProg 6 (evenMask 217) (s39795,get4 s39795 0) p39795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h80 h85 h88 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3207,Z7054,(R u1 Z3 1)⟩,⟨Z901,Z4232,(R Z7646 u88 88),Z901⟩,⟨(R u91 Z1598 91),Z5198,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,(R (R Z6419 u21 21) u85 85),Z2430,Z2430⟩⟩,⟨⟨(R Z167 u8 8),Z3333,Z7183,(R Z167 u8 8)⟩,⟨Z1113,Z4442,Z7816,Z1113⟩,⟨(R u108 Z1853 108),Z5472,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2601 52),Z6708,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z511,Z3637,(R (R (R Z7320 u21 21) u85 85) u88 88),Z511⟩,⟨Z1353,Z4590,Z1353,Z1353⟩,⟨(R u121 Z2096 121),Z5854,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2813 56),(R Z6819 u88 88),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z704,Z3883,Z7525,Z704⟩,⟨Z1503,Z5002,Z1503,Z1503⟩,⟨(R u108 Z2268 108),(R (R Z6182 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2976 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,(R (R Z7096 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z924,Z4280,(R Z7676 u88 88),Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5316,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2467 108),(R Z6472 u88 88),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u72 Z285 72),Z3385,(R (R Z7221 u21 21) u85 85),(R u72 Z285 72)⟩,⟨(R Z1170 u21 21),Z4478,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1897 101),Z5608,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 (R u52 Z2653 52) 56),Z6734,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨Z567,Z3707,(R Z7341 u88 88),Z567⟩,⟨(R u91 Z1382 91),Z4626,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2144 108),(R Z5984 u88 88),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6847,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z735,Z4098,Z7559,Z735⟩,⟨Z1519,Z5077,Z1519,Z1519⟩,⟨(R u101 Z2311 101),Z6216,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,(R Z6971 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z3275 56),Z7118,(R u1 Z44 1)⟩,⟨(R u91 Z964 91),Z4326,Z7743,(R u91 Z964 91)⟩,⟨Z1761,Z5380,Z1761,Z1761⟩,⟨(R u121 Z2516 121),Z6538,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3483,Z7249,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u56 Z1214 56),Z4518,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨(R u37 Z2712 37),Z6755,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u80 Z608 80),Z3758,Z7372,(R u80 Z608 80)⟩,⟨(R u27 Z1400 27),Z4668,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2168,(R (R Z6050 u21 21) u85 85),Z2168,Z2168⟩,⟨(R u57 Z2917 57),Z6875,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z765,Z4142,(R (R Z7582 u21 21) u85 85),Z765⟩,⟨Z1539,Z5100,Z1539,Z1539⟩,⟨(R Z2354 u38 38),Z6257,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),Z6998,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3302,Z7146,(R u65 Z115 65)⟩,⟨(R u52 Z1008 52),Z4388,Z7773,(R u52 Z1008 52)⟩,⟨Z1817,Z5431,Z1817,Z1817⟩,⟨Z2574,Z6581,Z2574,Z2574⟩⟩,⟨⟨Z475,Z3579,Z7280,Z475⟩,⟨Z1323,Z4556,Z1323,Z1323⟩,⟨(R u101 Z1995 101),Z5767,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2778 u38 38),(R Z6794 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z676,Z3858,(R (R Z7493 u21 21) u85 85),Z676⟩,⟨Z1450,Z4724,Z1450,Z1450⟩,⟨(R u108 Z2251 108),(R (R Z6117 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2943 121),Z6908,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4182,(R (R Z7607 u21 21) u85 85),(R u80 Z822 80)⟩,⟨(R u27 Z1559 27),Z5148,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2383,Z6369,Z2383,Z2383⟩,⟨Z3188,Z7025,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3211,Z7058,(R u1 Z10 1)⟩,⟨Z907,Z4244,(R Z7651 u88 88),Z907⟩,⟨Z1628,Z5215,Z1628,Z1628⟩,⟨Z2435,(R (R Z6429 u21 21) u85 85),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3351,(R Z7203 u88 88),Z191⟩,⟨Z1139,Z4450,Z7840,Z1139⟩,⟨(R Z1867 u116 116),Z5487,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2636,Z6717,Z2636,Z2636⟩⟩,⟨⟨(R u27 Z532 27),Z3644,(R (R Z7324 u21 21) u85 85),(R u27 Z532 27)⟩,⟨Z1358,Z4598,Z1358,Z1358⟩,⟨(R u121 Z2109 121),Z5922,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2849,(R Z6824 u88 88),Z2849,Z2849⟩⟩,⟨⟨(R u80 Z708 80),Z4060,Z7530,(R u80 Z708 80)⟩,⟨Z1507,Z5014,Z1507,Z1507⟩,⟨(R u108 Z2272 108),Z6189,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2980 121),Z6951,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R (R Z7101 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z928,Z4290,Z7691,Z928⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5342,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u80 Z2471 80),(R Z6483 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨Z317,Z3415,(R Z7228 u88 88),Z317⟩,⟨(R (R Z1196 u85 85) u88 88),Z4488,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1902 101),Z5616,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z6738,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R Z589 u44 44),Z3718,Z7351,(R Z589 u44 44)⟩,⟨(R u91 Z1387 91),Z4638,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2150,Z5993,Z2150,Z2150⟩,⟨(R u56 Z2869 56),Z6853,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z744,Z4110,(R (R (R Z7567 u21 21) u85 85) u88 88),Z744⟩,⟨Z1523,Z5081,Z1523,Z1523⟩,⟨(R u101 Z2320 101),Z6229,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u108 Z3097 108),(R Z6976 u88 88),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z3279 56),Z7128,(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z4344,Z7754,(R u91 Z977 91)⟩,⟨Z1773,Z5388,Z1773,Z1773⟩,⟨Z2537,Z6548,Z2537,Z2537⟩⟩,⟨⟨Z429,Z3536,Z7255,Z429⟩,⟨Z1254,Z4526,Z1254,Z1254⟩,⟨(R u37 Z1961 37),Z5724,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2732 101),Z6762,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z639,Z3805,Z7383,Z639⟩,⟨(R u27 Z1404 27),Z4676,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2193 u44 44),Z6062,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4150,(R (R Z7587 u21 21) u85 85),(R u80 Z806 80)⟩,⟨Z1544,Z5120,Z1544,Z1544⟩,⟨Z2365,Z6269,Z2365,Z2365⟩,⟨Z3158,Z7003,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3311 u120 120),Z7151,(R u65 Z125 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4404,Z7785,(R (R Z1037 u88 88) u116 116)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨Z2586,Z6608,Z2586,Z2586⟩⟩,⟨⟨Z484,Z3602,Z7286,Z484⟩,⟨Z1328,Z4562,Z1328,Z1328⟩,⟨(R u101 Z1999 101),Z5772,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2798,Z6800,Z2798,Z2798⟩⟩,⟨⟨Z680,Z3863,(R (R Z7499 u21 21) u85 85),Z680⟩,⟨Z1476,Z4732,Z1476,Z1476⟩,⟨(R u108 Z2255 108),Z6134,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2947 57),Z6915,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4192,(R (R Z7620 u21 21) u85 85),(R u1 Z840 1)⟩,⟨(R u27 Z1570 27),Z5154,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2392,Z6396,Z2392,Z2392⟩,⟨Z3195,Z7030,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3239,Z7065,(R u65 Z20 65)⟩,⟨Z911,Z4252,(R Z7657 u88 88),Z911⟩,⟨(R Z1632 u16 16),Z5251,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2449,(R Z6454 u88 88),Z2449,Z2449⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3372,Z7210,(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4462,Z7852,(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1889 101),Z5507,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2644 u116 116),Z6722,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3663,(R (R Z7331 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u27 Z1367 27),Z4610,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2126,Z5962,Z2126,Z2126⟩,⟨(R Z2855 u120 120),Z6830,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u80 Z712 80),Z4078,Z7537,(R u80 Z712 80)⟩,⟨Z1511,Z5040,Z1511,Z1511⟩,⟨Z2276,Z6197,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6961 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3267,(R (R Z7106 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z932,Z4304,Z7721,Z932⟩,⟨(R Z1734 u38 38),Z5366,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2475,Z6496,Z2475,Z2475⟩⟩,⟨⟨Z326,Z3434,(R Z7233 u88 88),Z326⟩,⟨(R Z1200 u85 85),Z4502,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1933 101),Z5656,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2663 52),Z6746,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z593,Z3742,Z7359,Z593⟩,⟨(R u91 Z1391 91),Z4646,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2156 108),Z6005,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u56 Z2873 56),Z6858,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u80 Z752 80),Z4120,(R (R (R Z7572 u21 21) u85 85) u88 88),(R u80 Z752 80)⟩,⟨Z1528,Z5086,Z1528,Z1528⟩,⟨Z2330,(R (R Z6241 u21 21) u85 85),Z2330,Z2330⟩,⟨(R u57 Z3112 57),(R Z6981 u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3283,Z7134,(R u65 Z68 65)⟩,⟨Z985,Z4358,Z7760,Z985⟩,⟨Z1791,Z5401,Z1791,Z1791⟩,⟨(R u52 Z2553 52),Z6562,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3566,Z7260,(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4536,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1971 37),Z5750,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2748 u85 85),Z6768,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z651,Z3830,Z7389,Z651⟩,⟨(R u91 Z1424 91),Z4688,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2198 108),Z6078,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2934 121),Z6893,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4160,(R (R Z7594 u21 21) u85 85),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1548,Z5127,Z1548,Z1548⟩,⟨Z2374,Z6287,Z2374,Z2374⟩,⟨Z3178,Z7008,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3315 u120 120),Z7171,(R u65 Z130 65)⟩,⟨Z1095,Z4420,Z7795,Z1095⟩,⟨(R u52 Z1830 52),Z5454,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2590 u116 116),Z6622,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z495,Z3614,(R Z7308 u88 88),Z495⟩,⟨Z1332,Z4570,Z1332,Z1332⟩,⟨(R u56 Z2028 56),Z5778,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R Z2802 u120 120),(R (R Z6808 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z690,Z3873,(R Z7504 u88 88),Z690⟩,⟨(R Z1494 u85 85),Z4919,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2260 108),Z6139,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2952 57),Z6922,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z872 65),Z4210,(R (R Z7626 u21 21) u85 85),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),Z5165,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,(R (R (R Z6403 u21 21) u85 85) u88 88),Z2404,Z2404⟩,⟨Z3199,(R Z7041 u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3246,Z7086,(R u65 Z24 65)⟩,⟨Z918,Z4268,(R Z7664 u88 88),Z918⟩,⟨(R u80 Z1648 80),Z5276,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2463,(R Z6460 u88 88),Z2463,Z2463⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3378,(R (R (R Z7215 u21 21) u85 85) u88 88),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1147 u88 88),Z4470,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1893 101),Z5598,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2649 52),Z6728,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3690,(R Z7335 u88 88),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z4618,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2137,Z5973,Z2137,Z2137⟩,⟨(R u56 (R u52 Z2860 52) 56),Z6842,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z716,Z4088,Z7545,Z716⟩,⟨Z1515,Z5072,Z1515,Z1515⟩,⟨(R u37 Z2291 37),Z6203,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6966 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3271,(R Z7112 u88 88),(R u1 Z40 1)⟩,⟨Z936,Z4312,Z7738,Z936⟩,⟨Z1752,Z5375,Z1752,Z1752⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6528,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3443,Z7239,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1206,Z4510,Z1206,Z1206⟩,⟨(R u101 Z1938 101),Z5691,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u52 Z2667 52),(R (R Z6751 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u80 Z603 80),Z3749,Z7364,(R u80 Z603 80)⟩,⟨(R u27 Z1396 27),Z4656,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2160,Z6034,Z2160,Z2160⟩,⟨(R u56 (R u52 Z2877 52) 56),Z6869,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R u80 Z757 80),Z4128,(R (R (R Z7577 u21 21) u85 85) u88 88),(R u80 Z757 80)⟩,⟨Z1534,Z5091,Z1534,Z1534⟩,⟨Z2348,Z6250,Z2348,Z2348⟩,⟨(R u121 Z3137 121),Z6992,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z88,Z3294,Z7139,Z88⟩,⟨Z1001,Z4368,Z7767,Z1001⟩,⟨Z1812,Z5409,Z1812,Z1812⟩,⟨(R u52 Z2557 52),Z6569,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨Z459,Z3574,Z7267,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4548,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1985 101),Z5756,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2762,Z6773,Z2762,Z2762⟩⟩,⟨⟨Z668,Z3841,(R (R (R Z7489 u21 21) u85 85) u88 88),Z668⟩,⟨(R u91 Z1428 91),Z4700,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2207,Z6096,Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4168,(R (R Z7599 u21 21) u85 85),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1552,Z5139,Z1552,Z1552⟩,⟨Z2379,(R (R Z6350 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3182,Z7014,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3321,Z7178,(R Z162 u8 8)⟩,⟨Z1109,Z4430,Z7807,Z1109⟩,⟨Z1845,Z5463,Z1845,Z1845⟩,⟨Z2594,Z6678,Z2594,Z2594⟩⟩,⟨⟨Z507,Z3620,Z7315,Z507⟩,⟨Z1348,Z4582,Z1348,Z1348⟩,⟨(R u72 Z2055 72),Z5788,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2806,(R (R Z6813 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u80 Z700 80),Z3879,(R Z7510 u88 88),(R u80 Z700 80)⟩,⟨(R Z1499 u85 85),Z4964,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2264 108),Z6169,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2972,Z6927,Z2972,Z2972⟩⟩,⟨⟨Z887,Z4224,(R Z7637 u88 88),Z887⟩,⟨(R u91 Z1591 91),Z5177,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2417,(R (R Z6410 u21 21) u85 85),Z2417,Z2417⟩,⟨Z3203,Z7048,Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3208,(R (R Z7055 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z904,Z4234,(R Z7647 u88 88),Z904⟩,⟨Z1606,Z5209,Z1606,Z1606⟩,⟨Z2431,(R (R Z6420 u21 21) u85 85),Z2431,Z2431⟩⟩,⟨⟨(R u72 Z184 72),Z3337,Z7185,(R u72 Z184 72)⟩,⟨Z1114,Z4444,Z7817,Z1114⟩,⟨(R u108 Z1855 108),Z5474,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2604 52),Z6710,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3639,(R (R Z7321 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1355,Z4592,Z1355,Z1355⟩,⟨(R u121 Z2100 121),Z5872,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2815 56),(R Z6820 u88 88),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z705,Z3886,Z7526,Z705⟩,⟨Z1504,Z5003,Z1504,Z1504⟩,⟨(R u108 Z2269 108),(R Z6185 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2977 121),(R Z6947 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3258,(R (R Z7097 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z925,Z4284,(R Z7679 u88 88),Z925⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5317,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6473 u88 88),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨(R u72 Z287 72),Z3390,(R (R Z7224 u21 21) u85 85),(R u72 Z287 72)⟩,⟨Z1193,Z4480,Z1193,Z1193⟩,⟨(R u101 Z1898 101),Z5610,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u52 Z2654 52) 56),(R (R Z6735 u21 21) u85 85),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨Z579,Z3708,Z7343,Z579⟩,⟨(R u91 Z1383 91),Z4628,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2145 108),Z5985,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z6848,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z738,Z4100,Z7560,Z738⟩,⟨Z1520,Z5078,Z1520,Z1520⟩,⟨(R u101 Z2313 101),Z6221,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3075 u44 44),(R Z6972 u88 88),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3276,Z7119,(R u1 Z45 1)⟩,⟨(R u91 Z967 91),Z4328,Z7745,(R u91 Z967 91)⟩,⟨Z1762,Z5381,Z1762,Z1762⟩,⟨(R u121 Z2525 121),Z6540,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3489,Z7251,(R (R u72 Z402 72) u88 88)⟩,⟨(R u56 Z1216 56),Z4520,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1958,Z5716,Z1958,Z1958⟩,⟨(R u37 Z2714 37),Z6756,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3760,Z7374,(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1401 27),Z4670,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2170,(R (R Z6052 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u57 Z2918 57),Z6877,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z770,Z4144,(R (R Z7583 u21 21) u85 85),Z770⟩,⟨Z1540,Z5115,Z1540,Z1540⟩,⟨(R Z2355 u38 38),Z6261,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),Z6999,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3303,Z7147,(R u65 Z116 65)⟩,⟨Z1018,Z4390,Z7774,Z1018⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨Z2577,Z6600,Z2577,Z2577⟩⟩,⟨⟨Z478,Z3589,Z7281,Z478⟩,⟨Z1324,Z4558,Z1324,Z1324⟩,⟨(R u101 Z1996 101),Z5768,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2784,Z6795,Z2784,Z2784⟩⟩,⟨⟨Z677,Z3859,(R (R Z7495 u21 21) u85 85),Z677⟩,⟨Z1457,Z4726,Z1457,Z1457⟩,⟨(R u108 Z2252 108),(R (R Z6118 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2944 121),Z6909,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4184,(R (R Z7609 u21 21) u85 85),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u27 Z1560 27),Z5150,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2386,Z6370,Z2386,Z2386⟩,⟨Z3192,Z7026,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3219,Z7059,(R u1 Z15 1)⟩,⟨Z908,Z4246,(R Z7652 u88 88),Z908⟩,⟨(R Z1629 u16 16),Z5220,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2437,(R (R Z6441 u21 21) u85 85),Z2437,Z2437⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3352,Z7205,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,Z4452,Z7841,Z1140⟩,⟨(R u37 Z1879 37),Z5491,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2639,(R (R Z6718 u21 21) u85 85),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z541 91),Z3645,(R (R Z7326 u21 21) u85 85),(R u91 Z541 91)⟩,⟨(R u27 Z1362 27),Z4600,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2112,Z5954,Z2112,Z2112⟩,⟨Z2850,(R Z6826 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z709 80),Z4062,Z7531,(R u80 Z709 80)⟩,⟨Z1508,Z5015,Z1508,Z1508⟩,⟨(R u108 Z2273 108),Z6192,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2981 121),Z6958,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3264,(R (R Z7102 u21 21) u85 85),(R u65 Z33 65)⟩,⟨Z929,Z4292,Z7695,Z929⟩,⟨Z1712,Z5347,Z1712,Z1712⟩,⟨(R u108 Z2472 108),(R Z6484 u88 88),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3417,(R Z7229 u88 88),(R Z322 u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4490,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1903 101),Z5625,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 (R u52 Z2659 52) 56),Z6740,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3719,Z7353,(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1388 91),Z4640,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2152,Z5997,Z2152,Z2152⟩,⟨(R u56 (R u52 Z2870 52) 56),Z6854,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R Z747 u16 16),Z4112,(R (R (R Z7568 u21 21) u85 85) u88 88),(R Z747 u16 16)⟩,⟨Z1525,Z5082,Z1525,Z1525⟩,⟨(R u101 Z2322 101),Z6230,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3100 u116 116),(R Z6977 u88 88),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3280,Z7129,(R u65 Z65 65)⟩,⟨(R u91 Z979 91),Z4346,Z7756,(R u91 Z979 91)⟩,⟨Z1786,Z5390,Z1786,Z1786⟩,⟨Z2541,Z6552,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z434 65),Z3550,Z7256,(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4528,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1962 37),Z5735,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2734 101),Z6763,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z640,Z3809,Z7385,Z640⟩,⟨(R u91 Z1421 91),Z4682,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2194 u44 44),Z6064,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2931 121),(R Z6889 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4152,(R (R Z7588 u21 21) u85 85),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1545,Z5121,Z1545,Z1545⟩,⟨Z2367,Z6273,Z2367,Z2367⟩,⟨Z3161,Z7004,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3312 u120 120),Z7160,(R u65 Z126 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4410,Z7786,(R (R Z1038 u88 88) u116 116)⟩,⟨(R u52 Z1824 52),Z5442,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2587,Z6609,Z2587,Z2587⟩⟩,⟨⟨Z488,Z3603,Z7290,Z488⟩,⟨Z1329,Z4564,Z1329,Z1329⟩,⟨(R u101 Z2000 101),Z5773,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2799,Z6803,Z2799,Z2799⟩⟩,⟨⟨Z681,Z3864,(R (R Z7500 u21 21) u85 85),Z681⟩,⟨Z1477,Z4906,Z1477,Z1477⟩,⟨(R u108 Z2257 108),Z6136,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2949 57),Z6916,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z852 u21 21),Z4200,(R (R Z7621 u21 21) u85 85),(R Z852 u21 21)⟩,⟨(R u27 Z1571 27),Z5155,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2395,Z6400,Z2395,Z2395⟩,⟨Z3196,Z7036,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3240,Z7067,(R u65 Z21 65)⟩,⟨Z913,Z4256,(R Z7658 u88 88),Z913⟩,⟨(R u80 Z1635 80),Z5258,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6456 u88 88),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3373,Z7212,(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4464,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1890 101),Z5587,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2645 u116 116),Z6723,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3665,(R Z7332 u88 88),(R u91 Z550 91)⟩,⟨(R u27 Z1369 27),Z4612,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2134,Z5963,Z2134,Z2134⟩,⟨(R Z2856 u120 120),Z6833,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u80 Z713 80),Z4080,Z7540,(R u80 Z713 80)⟩,⟨Z1512,Z5057,Z1512,Z1512⟩,⟨(R u37 Z2278 37),Z6200,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6962 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3268,(R Z7108 u88 88),(R u1 Z37 1)⟩,⟨Z933,Z4306,Z7733,Z933⟩,⟨(R Z1735 u38 38),Z5368,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u80 Z2476 80),Z6497,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u72 Z334 72),Z3437,(R Z7235 u88 88),(R u72 Z334 72)⟩,⟨Z1202,Z4504,Z1202,Z1202⟩,⟨(R u101 Z1934 101),Z5661,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u56 (R u52 Z2664 52) 56),Z6747,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u80 Z596 80),Z3743,Z7360,(R u80 Z596 80)⟩,⟨(R u91 Z1393 91),Z4648,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2157 108),Z6009,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u56 Z2874 56),Z6860,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u80 Z753 80),Z4122,(R (R (R Z7573 u21 21) u85 85) u88 88),(R u80 Z753 80)⟩,⟨Z1530,Z5087,Z1530,Z1530⟩,⟨Z2341,(R Z6245 u88 88),Z2341,Z2341⟩,⟨(R u57 Z3118 57),Z6982,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 Z3284 56),Z7135,(R u65 Z69 65)⟩,⟨Z989,Z4360,Z7761,Z989⟩,⟨Z1797,Z5402,Z1797,Z1797⟩,⟨(R u52 Z2554 52),Z6564,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3569,Z7263,(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4542,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1972 37),Z5751,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,Z6769,Z2753,Z2753⟩⟩,⟨⟨Z660,Z3833,Z7390,Z660⟩,⟨(R u91 Z1425 91),Z4690,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2201 108),Z6080,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2935 121),Z6896,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4162,(R (R Z7595 u21 21) u85 85),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1549,Z5131,Z1549,Z1549⟩,⟨Z2376,Z6289,Z2376,Z2376⟩,⟨Z3179,Z7010,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z139,(R Z3316 u120 120),Z7174,Z139⟩,⟨Z1106,Z4424,Z7796,Z1106⟩,⟨Z1831,Z5455,Z1831,Z1831⟩,⟨(R Z2591 u116 116),Z6623,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z497,Z3615,Z7310,Z497⟩,⟨Z1344,Z4572,Z1344,Z1344⟩,⟨(R (R Z2033 u8 8) u38 38),Z5780,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2803 u120 120),(R (R Z6809 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z691,Z3874,(R Z7506 u88 88),Z691⟩,⟨(R Z1495 u85 85),Z4930,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2261 108),Z6158,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2953 57),Z6923,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4212,(R (R Z7630 u21 21) u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),Z5171,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2409,(R (R (R Z6404 u21 21) u85 85) u88 88),Z2409,Z2409⟩,⟨Z3200,Z7043,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3247,Z7087,(R u65 Z25 65)⟩,⟨Z920,Z4270,(R Z7665 u88 88),Z920⟩,⟨(R u80 Z1651 80),Z5296,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2464,(R Z6461 u88 88),Z2464,Z2464⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3380,(R (R Z7216 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1148,Z4472,Z1148,Z1148⟩,⟨(R u101 Z1894 101),Z5599,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2650 52),Z6729,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3691,(R Z7337 u88 88),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),Z4620,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2138 u44 44),Z5974,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u56 Z2862 56),Z6843,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z717,Z4090,Z7554,Z717⟩,⟨Z1516,Z5073,Z1516,Z1516⟩,⟨(R u101 Z2304 101),Z6209,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6968 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z3272 56),(R Z7113 u88 88),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z4318,Z7739,(R u27 Z941 27)⟩,⟨Z1755,Z5376,Z1755,Z1755⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6533,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3445,Z7242,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u56 Z1208 56),Z4512,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1939 101),Z5692,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2700,(R Z6752 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3750,Z7368,(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1397 27),Z4662,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2161,Z6036,Z2161,Z2161⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6871,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u80 Z758 80),Z4134,(R (R Z7578 u21 21) u85 85),(R u80 Z758 80)⟩,⟨Z1535,Z5092,Z1535,Z1535⟩,⟨(R Z2350 u38 38),Z6252,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),Z6993,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3296,Z7140,(R u1 Z89 1)⟩,⟨(R u52 Z1002 52),Z4380,Z7768,(R u52 Z1002 52)⟩,⟨Z1813,Z5411,Z1813,Z1813⟩,⟨Z2560,Z6570,Z2560,Z2560⟩⟩,⟨⟨Z463,Z3575,Z7270,Z463⟩,⟨Z1307,Z4550,Z1307,Z1307⟩,⟨(R u101 Z1986 101),Z5758,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u56 Z2764 56),Z6776,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z669,Z3843,(R (R Z7490 u21 21) u85 85),Z669⟩,⟨(R u91 Z1429 91),Z4704,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2211,Z6098,Z2211,Z2211⟩,⟨(R u121 Z2940 121),(R Z6905 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4172,(R (R Z7603 u21 21) u85 85),(R u80 Z819 80)⟩,⟨Z1553,Z5142,Z1553,Z1553⟩,⟨Z2380,(R Z6356 u88 88),Z2380,Z2380⟩,⟨Z3184,Z7015,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3322,Z7179,(R Z163 u8 8)⟩,⟨Z1110,Z4432,Z7810,Z1110⟩,⟨(R u108 Z1846 108),Z5464,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2595 52),Z6680,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z508,Z3632,Z7317,Z508⟩,⟨Z1350,Z4584,Z1350,Z1350⟩,⟨(R Z2058 u120 120),Z5816,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u56 Z2808 56),(R (R Z6815 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u80 Z701 80),Z3880,Z7513,(R u80 Z701 80)⟩,⟨Z1500,Z4980,Z1500,Z1500⟩,⟨(R u108 Z2265 108),Z6172,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2973 121),Z6929,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z894,Z4226,(R Z7640 u88 88),Z894⟩,⟨(R u91 Z1592 91),Z5180,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2420,(R (R Z6413 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3204,Z7050,Z3204,Z3204⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3209,(R Z7056 u88 88),(R u1 Z6 1)⟩,⟨Z905,Z4236,(R Z7649 u88 88),Z905⟩,⟨Z1621,Z5211,Z1621,Z1621⟩,⟨Z2432,(R (R Z6425 u21 21) u85 85),Z2432,Z2432⟩⟩,⟨⟨(R u72 Z185 72),Z3339,Z7186,(R u72 Z185 72)⟩,⟨Z1115,Z4446,Z7834,Z1115⟩,⟨(R u108 Z1859 108),Z5479,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2632,Z6712,Z2632,Z2632⟩⟩,⟨⟨(R u27 Z522 27),Z3641,(R (R Z7322 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1356,Z4594,Z1356,Z1356⟩,⟨(R u121 Z2102 121),Z5874,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,(R Z6821 u88 88),Z2824,Z2824⟩⟩,⟨⟨Z706,Z4050,Z7528,Z706⟩,⟨Z1505,Z5005,Z1505,Z1505⟩,⟨(R u108 Z2270 108),(R Z6187 u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2978 121),Z6949,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3259,(R (R Z7098 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z926,Z4286,(R Z7680 u88 88),Z926⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5318,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2469,(R Z6475 u88 88),Z2469,Z2469⟩⟩,⟨⟨Z298,Z3403,(R (R Z7225 u21 21) u85 85),Z298⟩,⟨Z1194,Z4482,Z1194,Z1194⟩,⟨(R u101 Z1899 101),Z5612,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2655 52),(R Z6736 u88 88),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3715,Z7344,(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),Z4630,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2147 108),Z5990,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u56 Z2867 56),Z6850,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z739,Z4102,Z7564,Z739⟩,⟨Z1521,Z5079,Z1521,Z1521⟩,⟨(R u101 Z2316 101),Z6226,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3090 108),(R Z6973 u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3277,Z7122,(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4332,Z7746,(R u91 Z971 91)⟩,⟨Z1763,Z5383,Z1763,Z1763⟩,⟨(R u121 Z2529 121),Z6545,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z406,Z3491,Z7252,Z406⟩,⟨(R u56 Z1219 56),Z4522,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1959 37),Z5718,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2722 u21 21),Z6758,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3763,Z7375,(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1402 27),Z4672,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2181,(R Z6056 u88 88),Z2181,Z2181⟩,⟨(R u57 Z2925 57),Z6882,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z776,Z4146,(R (R Z7585 u21 21) u85 85),Z776⟩,⟨Z1541,Z5116,Z1541,Z1541⟩,⟨Z2358,Z6262,Z2358,Z2358⟩,⟨(R u121 Z3150 121),Z7000,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3306,Z7149,(R u65 Z117 65)⟩,⟨Z1029,Z4398,Z7782,Z1029⟩,⟨Z1819,Z5434,Z1819,Z1819⟩,⟨Z2584,Z6605,Z2584,Z2584⟩⟩,⟨⟨Z480,Z3591,Z7282,Z480⟩,⟨Z1326,Z4560,Z1326,Z1326⟩,⟨(R u101 Z1997 101),Z5769,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2796,Z6796,Z2796,Z2796⟩⟩,⟨⟨Z678,Z3860,(R (R Z7496 u21 21) u85 85),Z678⟩,⟨(R Z1469 u21 21),Z4728,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2253 108),Z6128,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2945 121),Z6911,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4186,(R (R Z7610 u21 21) u85 85),(R u80 Z826 80)⟩,⟨(R u27 Z1565 27),Z5151,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2388,Z6389,Z2388,Z2388⟩,⟨Z3193,Z7028,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3233,Z7060,(R u1 Z18 1)⟩,⟨Z909,Z4248,(R Z7654 u88 88),Z909⟩,⟨(R Z1630 u16 16),Z5221,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2438,(R (R Z6443 u21 21) u85 85),Z2438,Z2438⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3353,Z7207,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,Z4458,Z7842,Z1141⟩,⟨(R u37 Z1885 37),Z5492,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2641 u116 116),(R Z6719 u88 88),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3651,(R (R Z7329 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),Z4602,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z5958,Z2117,Z2117⟩,⟨(R Z2853 u120 120),(R Z6827 u88 88),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u80 Z710 80),Z4070,Z7533,(R u80 Z710 80)⟩,⟨Z1509,Z5016,Z1509,Z1509⟩,⟨(R u108 Z2274 108),Z6194,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z6959 u21 21) u85 85) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3265,(R (R Z7104 u21 21) u85 85),(R u65 Z34 65)⟩,⟨Z930,Z4296,Z7699,Z930⟩,⟨Z1726,Z5353,Z1726,Z1726⟩,⟨(R u108 Z2473 108),(R Z6488 u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3432,(R Z7230 u88 88),(R Z323 u8 8)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4492,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1904 101),Z5636,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z6742,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3722,Z7354,(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1389 91),Z4642,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2154 108),Z5998,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z6855,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R Z749 u16 16),Z4114,(R (R (R Z7569 u21 21) u85 85) u88 88),(R Z749 u16 16)⟩,⟨Z1526,Z5083,Z1526,Z1526⟩,⟨Z2325,Z6232,Z2325,Z2325⟩,⟨Z3105,(R Z6979 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u56 Z3281 56),Z7131,(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4348,Z7757,(R u91 Z980 91)⟩,⟨Z1787,Z5392,Z1787,Z1787⟩,⟨(R u52 Z2544 52),Z6558,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3563,Z7257,(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4530,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1969 37),Z5736,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2738 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z643,Z3816,Z7386,Z643⟩,⟨(R u91 Z1422 91),Z4684,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2195 u44 44),Z6070,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2932 121),Z6891,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4154,(R (R Z7589 u21 21) u85 85),(R u80 Z809 80)⟩,⟨Z1546,Z5124,Z1546,Z1546⟩,⟨Z2369,Z6282,Z2369,Z2369⟩,⟨Z3172,Z7006,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3313,Z7161,(R u65 Z127 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4412,Z7789,(R (R Z1040 u88 88) u116 116)⟩,⟨Z1825,Z5443,Z1825,Z1825⟩,⟨(R Z2588 u116 116),Z6610,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z491,Z3604,Z7292,Z491⟩,⟨Z1330,Z4566,Z1330,Z1330⟩,⟨Z2009,Z5774,Z2009,Z2009⟩,⟨(R Z2800 u120 120),(R (R (R Z6806 u21 21) u85 85) u88 88),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z688,Z3866,(R Z7502 u88 88),Z688⟩,⟨Z1483,Z4910,Z1483,Z1483⟩,⟨(R u108 Z2258 108),Z6137,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2950 57),(R Z6920 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4202,(R (R Z7622 u21 21) u85 85),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5156,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2401,(R (R (R Z6401 u21 21) u85 85) u88 88),Z2401,Z2401⟩,⟨Z3197,Z7037,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3241,(R Z7083 u88 88),(R u65 Z22 65)⟩,⟨Z914,Z4260,(R Z7661 u88 88),Z914⟩,⟨(R u80 Z1642 80),Z5261,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6457 u88 88),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3375,Z7213,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4466,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1891 101),Z5591,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2646,Z6725,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z554 91),Z3670,(R Z7333 u88 88),(R u91 Z554 91)⟩,⟨(R u27 Z1372 27),Z4614,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2135,Z5964,Z2135,Z2135⟩,⟨(R Z2857 u120 120),Z6839,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z714,Z4082,Z7541,Z714⟩,⟨Z1513,Z5065,Z1513,Z1513⟩,⟨(R u37 Z2281 37),Z6201,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6963 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z3269 56),(R Z7109 u88 88),(R u1 Z38 1)⟩,⟨Z934,Z4308,Z7735,Z934⟩,⟨Z1736,Z5372,Z1736,Z1736⟩,⟨(R u80 Z2477 80),Z6509,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z352,Z3439,(R Z7236 u88 88),Z352⟩,⟨Z1203,Z4506,Z1203,Z1203⟩,⟨(R u101 Z1936 101),Z5671,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z6748,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3746,Z7361,(R u108 (R u80 Z598 80) 108)⟩,⟨Z1394,Z4650,Z1394,Z1394⟩,⟨(R u108 Z2158 108),Z6026,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u56 Z2875 56),Z6861,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u80 Z754 80),Z4124,(R (R (R Z7575 u21 21) u85 85) u88 88),(R u80 Z754 80)⟩,⟨Z1531,Z5089,Z1531,Z1531⟩,⟨Z2342,(R Z6246 u88 88),Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z6983,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3291,Z7136,(R u65 Z70 65)⟩,⟨Z992,Z4362,Z7762,Z992⟩,⟨Z1799,Z5403,Z1799,Z1799⟩,⟨(R u52 Z2555 52),Z6566,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3570,Z7264,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4544,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1973 37),Z5752,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2758,Z6770,Z2758,Z2758⟩⟩,⟨⟨Z665,Z3835,Z7391,Z665⟩,⟨(R u91 Z1426 91),Z4692,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2203 108),Z6084,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2936 121),Z6899,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4164,(R (R Z7596 u21 21) u85 85),(R u80 Z815 80)⟩,⟨Z1550,Z5136,Z1550,Z1550⟩,⟨Z2377,Z6292,Z2377,Z2377⟩,⟨Z3180,Z7011,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z141,Z3317,(R Z7176 u88 88),Z141⟩,⟨Z1107,Z4426,Z7803,Z1107⟩,⟨(R u52 Z1834 52),Z5457,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2592,Z6624,Z2592,Z2592⟩⟩,⟨⟨Z504,Z3616,Z7311,Z504⟩,⟨Z1345,Z4578,Z1345,Z1345⟩,⟨(R u72 Z2044 72),Z5782,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2804,(R (R Z6810 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u80 Z698 80),Z3875,(R Z7507 u88 88),(R u80 Z698 80)⟩,⟨Z1496,Z4942,Z1496,Z1496⟩,⟨(R u108 Z2262 108),Z6162,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2954 57),Z6924,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z883,Z4216,(R (R Z7631 u21 21) u85 85),Z883⟩,⟨(R u91 Z1586 91),Z5175,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2411,(R (R Z6405 u21 21) u85 85),Z2411,Z2411⟩,⟨Z3201,Z7044,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3251,Z7092,(R u65 Z26 65)⟩,⟨Z921,Z4272,(R Z7673 u88 88),Z921⟩,⟨(R Z1654 u88 88),Z5314,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2465 80),(R Z6464 u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3382,(R (R Z7218 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1156,Z4474,Z1156,Z1156⟩,⟨(R u101 Z1895 101),Z5601,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2651 52),Z6730,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z560,Z3692,(R Z7338 u88 88),Z560⟩,⟨(R u91 Z1380 91),Z4622,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2140 u44 44),(R (R Z5977 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u56 Z2863 56),Z6845,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z722,Z4094,Z7555,Z722⟩,⟨Z1517,Z5075,Z1517,Z1517⟩,⟨(R u101 Z2307 101),Z6210,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6969 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3273 56),(R Z7115 u88 88),(R u1 Z42 1)⟩,⟨(R u27 Z945 27),Z4320,Z7740,(R u27 Z945 27)⟩,⟨Z1759,Z5377,Z1759,Z1759⟩,⟨(R u80 Z2481 80),Z6534,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3460,Z7246,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u56 Z1210 56),Z4514,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1940 101),Z5708,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2703 37),Z6753,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z605,Z3752,Z7369,Z605⟩,⟨(R u27 Z1398 27),Z4664,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2162,Z6040,Z2162,Z2162⟩,⟨(R u56 Z2879 56),Z6872,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u80 Z759 80),Z4138,(R (R Z7579 u21 21) u85 85),(R u80 Z759 80)⟩,⟨Z1537,Z5095,Z1537,Z1537⟩,⟨(R Z2351 u38 38),Z6254,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),Z6995,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3297,Z7142,(R u1 Z92 1)⟩,⟨Z1003,Z4384,Z7770,Z1003⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨Z2561,Z6571,Z2561,Z2561⟩⟩,⟨⟨Z471,Z3577,Z7271,Z471⟩,⟨Z1318,Z4552,Z1318,Z1318⟩,⟨(R u101 Z1987 101),Z5759,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u56 Z2766 56),Z6778,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z670,Z3848,(R (R Z7491 u21 21) u85 85),Z670⟩,⟨(R u91 Z1430 91),Z4708,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2222,Z6106,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6906,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4178,(R (R Z7604 u21 21) u85 85),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u27 Z1554 27),Z5145,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2381,Z6362,Z2381,Z2381⟩,⟨Z3186,Z7022,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3327,Z7180,(R Z164 u8 8)⟩,⟨Z1111,Z4436,Z7811,Z1111⟩,⟨Z1848,Z5466,Z1848,Z1848⟩,⟨(R u52 Z2597 52),Z6684,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z509,Z3633,Z7318,Z509⟩,⟨Z1351,Z4586,Z1351,Z1351⟩,⟨(R u57 Z2067 57),Z5850,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2810 56),(R (R Z6816 u21 21) u85 85),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z702,Z3881,Z7519,Z702⟩,⟨Z1501,Z4981,Z1501,Z1501⟩,⟨(R u108 Z2266 108),Z6177,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2974 121),Z6930,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z896,Z4228,(R Z7643 u88 88),Z896⟩,⟨(R u91 Z1596 91),Z5184,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,(R (R Z6417 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3205,Z7051,Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3210,Z7057,(R u1 Z9 1)⟩,⟨Z906,Z4242,(R Z7650 u88 88),Z906⟩,⟨(R Z1627 u16 16),Z5214,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2433,(R (R Z6426 u21 21) u85 85),Z2433,Z2433⟩⟩,⟨⟨(R u72 Z186 72),Z3341,Z7187,(R u72 Z186 72)⟩,⟨Z1138,Z4448,Z7835,Z1138⟩,⟨(R u108 Z1862 108),Z5481,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2633,Z6714,Z2633,Z2633⟩⟩,⟨⟨(R u27 Z531 27),Z3642,(R (R Z7323 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1357,Z4596,Z1357,Z1357⟩,⟨(R u121 Z2106 121),Z5918,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,(R Z6823 u88 88),Z2845,Z2845⟩⟩,⟨⟨Z707,Z4052,Z7529,Z707⟩,⟨Z1506,Z5010,Z1506,Z1506⟩,⟨(R u108 Z2271 108),(R Z6188 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2979 121),Z6950,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3260,(R (R Z7099 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z927,Z4288,(R Z7685 u88 88),Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5322,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u80 Z2470 80),(R Z6481 u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z300,Z3413,(R (R Z7226 u21 21) u85 85),Z300⟩,⟨(R (R Z1195 u85 85) u88 88),Z4486,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1901 101),Z5615,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2657 52),Z6737,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3716,Z7347,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1385 91),Z4632,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2148,Z5992,Z2148,Z2148⟩,⟨(R u56 Z2868 56),Z6851,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z742,Z4104,Z7565,Z742⟩,⟨Z1522,Z5080,Z1522,Z1522⟩,⟨(R u101 Z2317 101),Z6228,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3094 108),(R Z6974 u88 88),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 Z3278 56),Z7126,(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z4336,Z7747,(R u91 Z973 91)⟩,⟨Z1765,Z5385,Z1765,Z1765⟩,⟨(R u121 Z2532 121),Z6546,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3495,Z7254,(R u1 Z411 1)⟩,⟨(R Z1222 u8 8),Z4524,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1960 37),Z5723,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2729 101),Z6759,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z621,Z3764,Z7376,Z621⟩,⟨(R u27 Z1403 27),Z4674,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2188,Z6060,Z2188,Z2188⟩,⟨(R u57 Z2929 57),Z6883,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4148,(R (R Z7586 u21 21) u85 85),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1543,Z5117,Z1543,Z1543⟩,⟨Z2361,Z6264,Z2361,Z2361⟩,⟨Z3155,Z7001,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3309,Z7150,(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),Z4400,Z7784,(R Z1036 u88 88)⟩,⟨(R u52 Z1821 52),Z5436,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2585,Z6606,Z2585,Z2585⟩⟩,⟨⟨Z481,Z3593,Z7285,Z481⟩,⟨Z1327,Z4561,Z1327,Z1327⟩,⟨(R u101 Z1998 101),Z5771,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,Z6797,Z2797,Z2797⟩⟩,⟨⟨Z679,Z3861,(R (R Z7498 u21 21) u85 85),Z679⟩,⟨Z1470,Z4730,Z1470,Z1470⟩,⟨(R u108 Z2254 108),Z6130,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2946,Z6912,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z833 1),Z4188,(R (R Z7611 u21 21) u85 85),(R u1 Z833 1)⟩,⟨(R u27 Z1566 27),Z5152,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2389,Z6392,Z2389,Z2389⟩,⟨Z3194,Z7029,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3234,Z7062,(R u65 Z19 65)⟩,⟨Z910,Z4250,(R Z7655 u88 88),Z910⟩,⟨(R Z1631 u16 16),Z5237,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2443,(R (R Z6445 u21 21) u85 85),Z2443,Z2443⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3359,Z7209,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4460,Z7846,(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5493,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2642 u116 116),Z6721,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3661,(R (R Z7330 u21 21) u85 85),(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),Z4604,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2122,Z5961,Z2122,Z2122⟩,⟨(R Z2854 u120 120),Z6829,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u80 Z711 80),Z4072,Z7536,(R u80 Z711 80)⟩,⟨Z1510,Z5020,Z1510,Z1510⟩,⟨(R u108 Z2275 108),Z6196,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2998,(R (R Z6960 u21 21) u85 85),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3266 56),(R (R Z7105 u21 21) u85 85),Z35⟩,⟨Z931,Z4302,Z7703,Z931⟩,⟨(R Z1733 u38 38),Z5363,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6494,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨(R Z324 u8 8),Z3433,(R Z7232 u88 88),(R Z324 u8 8)⟩,⟨(R Z1199 u88 88),Z4496,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1932 101),Z5637,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u52 Z2661 52),Z6745,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u80 Z592 80),Z3724,Z7356,(R u80 Z592 80)⟩,⟨(R u91 Z1390 91),Z4644,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2155 108),Z6000,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z6857,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u80 Z751 80),Z4116,(R (R (R Z7570 u21 21) u85 85) u88 88),(R u80 Z751 80)⟩,⟨Z1527,Z5085,Z1527,Z1527⟩,⟨Z2329,Z6237,Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z6980 u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z3282 56),Z7132,(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z4352,Z7758,(R u91 Z982 91)⟩,⟨Z1788,Z5398,Z1788,Z1788⟩,⟨(R u52 Z2552 52),Z6561,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3564,Z7259,(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4532,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z1970 37),Z5737,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2740 101),(R Z6767 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z650,Z3823,Z7387,Z650⟩,⟨(R u91 Z1423 91),Z4686,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2197 108),Z6072,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),Z6892,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4156,(R (R Z7591 u21 21) u85 85),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1547,Z5125,Z1547,Z1547⟩,⟨Z2371,Z6284,Z2371,Z2371⟩,⟨Z3174,Z7007,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3314 u120 120),Z7162,(R u65 Z129 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4416,Z7794,(R (R Z1041 u88 88) u116 116)⟩,⟨(R u52 Z1828 52),Z5452,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2589 u116 116),Z6618,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z492,Z3613,(R (R Z7307 u21 21) u85 85),Z492⟩,⟨Z1331,Z4568,Z1331,Z1331⟩,⟨Z2011,Z5776,Z2011,Z2011⟩,⟨(R Z2801 u120 120),(R (R Z6807 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z689,Z3868,(R Z7503 u88 88),Z689⟩,⟨Z1489,Z4911,Z1489,Z1489⟩,⟨(R u108 Z2259 108),Z6138,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2951 57),Z6921,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4204,(R (R Z7625 u21 21) u85 85),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5163,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2403,(R (R (R Z6402 u21 21) u85 85) u88 88),Z2403,Z2403⟩,⟨Z3198,(R (R Z7040 u21 21) u85 85),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3245,Z7084,(R u65 Z23 65)⟩,⟨Z916,Z4264,(R Z7662 u88 88),Z916⟩,⟨(R u80 Z1644 80),Z5266,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u108 Z2462 108),(R Z6459 u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z247,Z3376,Z7214,Z247⟩,⟨(R Z1146 u85 85),Z4468,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1892 101),Z5596,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6726,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3689,(R Z7334 u88 88),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),Z4616,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2136,Z5965,Z2136,Z2136⟩,⟨Z2858,Z6840,Z2858,Z2858⟩⟩,⟨⟨Z715,Z4084,Z7544,Z715⟩,⟨Z1514,Z5066,Z1514,Z1514⟩,⟨(R u37 Z2285 37),Z6202,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6965 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3270,(R Z7110 u88 88),(R u1 Z39 1)⟩,⟨Z935,Z4310,Z7736,Z935⟩,⟨(R Z1737 u38 38),Z5373,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u108 Z2478 108),Z6512,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3441,Z7238,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u56 Z1205 56),Z4508,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1937 101),Z5680,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 (R u52 Z2666 52) 56),Z6750,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u80 Z602 80),Z3747,Z7362,(R u80 Z602 80)⟩,⟨(R u27 Z1395 27),Z4652,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2159 108),Z6028,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z6862,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R u80 Z755 80),Z4126,(R (R (R Z7576 u21 21) u85 85) u88 88),(R u80 Z755 80)⟩,⟨Z1533,Z5090,Z1533,Z1533⟩,⟨Z2345,Z6249,Z2345,Z2345⟩,⟨(R u121 Z3136 121),Z6986,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3293,Z7137,(R u65 Z71 65)⟩,⟨(R u52 Z999 52),Z4364,Z7766,(R u52 Z999 52)⟩,⟨Z1801,Z5405,Z1801,Z1801⟩,⟨(R u52 Z2556 52),Z6568,(R u52 Z2556 52),(R u52 Z2556 52)⟩⟩,⟨⟨Z455,Z3572,Z7266,Z455⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4546,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1974 37),Z5754,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2760,Z6771,Z2760,Z2760⟩⟩,⟨⟨Z666,Z3837,Z7396,Z666⟩,⟨(R u91 Z1427 91),Z4698,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2205 108),Z6094,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2938 121),Z6900,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4166,(R (R Z7597 u21 21) u85 85),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1551,Z5138,Z1551,Z1551⟩,⟨Z2378,(R (R Z6349 u21 21) u85 85),Z2378,Z2378⟩,⟨Z3181,Z7013,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z161,Z3319,Z7177,Z161⟩,⟨Z1108,Z4428,Z7806,Z1108⟩,⟨(R u52 Z1837 52),Z5462,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2593 u116 116),Z6625,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z506,Z3619,Z7312,Z506⟩,⟨Z1347,Z4580,Z1347,Z1347⟩,⟨(R u72 Z2046 72),Z5786,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2805 u120 120),(R (R Z6812 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u80 Z699 80),Z3876,(R Z7509 u88 88),(R u80 Z699 80)⟩,⟨(R Z1498 u85 85),Z4959,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2263 108),Z6168,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2956 57),Z6926,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z885,Z4220,(R (R Z7632 u21 21) u85 85),Z885⟩,⟨(R u91 Z1590 91),Z5176,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2416,(R (R Z6406 u21 21) u85 85),Z2416,Z2416⟩,⟨Z3202,Z7045,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3252,(R (R (R Z7095 u21 21) u85 85) u88 88),(R u65 Z27 65)⟩,⟨Z922,Z4276,(R Z7675 u88 88),Z922⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5315,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2466 108),(R Z6469 u88 88),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3384,(R (R Z7219 u21 21) u85 85),(R Z272 u38 38)⟩,⟨Z1158,Z4476,Z1158,Z1158⟩,⟨(R u101 Z1896 101),Z5606,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6731,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨Z565,Z3696,(R Z7340 u88 88),Z565⟩,⟨(R u91 Z1381 91),Z4624,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2141 u44 44),(R (R Z5978 u21 21) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z6846,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z724,Z4096,Z7556,Z724⟩,⟨Z1518,Z5076,Z1518,Z1518⟩,⟨(R u101 Z2310 101),Z6212,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6970 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3274,(R Z7116 u88 88),(R u1 Z43 1)⟩,⟨(R u27 Z954 27),Z4324,Z7742,(R u27 Z954 27)⟩,⟨Z1760,Z5379,Z1760,Z1760⟩,⟨(R u57 Z2490 57),Z6536,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3463,Z7248,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1212,Z4516,Z1212,Z1212⟩,⟨(R u101 Z1941 101),Z5710,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2706 37),Z6754,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u108 Z606 108),Z3756,Z7371,(R u108 Z606 108)⟩,⟨(R u27 Z1399 27),Z4666,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2163,Z6048,Z2163,Z2163⟩,⟨(R u57 Z2915 57),Z6873,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4140,(R (R Z7580 u21 21) u85 85),(R u80 Z760 80)⟩,⟨Z1538,Z5099,Z1538,Z1538⟩,⟨(R Z2353 u38 38),Z6256,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),Z6996,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3300,Z7144,(R u1 Z101 1)⟩,⟨(R u52 Z1005 52),Z4386,Z7771,(R u52 Z1005 52)⟩,⟨Z1815,Z5421,Z1815,Z1815⟩,⟨Z2573,Z6577,Z2573,Z2573⟩⟩,⟨⟨Z472,Z3578,Z7278,Z472⟩,⟨Z1321,Z4554,Z1321,Z1321⟩,⟨(R u101 Z1988 101),Z5760,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u56 Z2768 56),(R (R Z6793 u21 21) u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z671,Z3854,(R (R Z7492 u21 21) u85 85),Z671⟩,⟨Z1446,Z4722,Z1446,Z1446⟩,⟨(R u108 Z2250 108),Z6108,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2942 121),Z6907,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4180,(R (R Z7606 u21 21) u85 85),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u27 Z1558 27),Z5146,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2382,Z6365,Z2382,Z2382⟩,⟨Z3187,Z7024,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3331,Z7182,(R Z166 u8 8)⟩,⟨Z1112,Z4438,Z7815,Z1112⟩,⟨(R u108 Z1849 108),Z5468,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2600 52),Z6688,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z510,Z3635,Z7319,Z510⟩,⟨Z1352,Z4588,Z1352,Z1352⟩,⟨(R u121 Z2093 121),Z5851,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2811 56),(R (R Z6817 u21 21) u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z703,Z3882,Z7523,Z703⟩,⟨Z1502,Z4988,Z1502,Z1502⟩,⟨(R u108 Z2267 108),(R (R Z6181 u21 21) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2975 121),Z6931,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z898,Z4230,(R Z7644 u88 88),Z898⟩,⟨(R u91 Z1597 91),Z5190,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,(R (R Z6418 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3206,Z7052,Z3206,Z3206⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39795 ok39795)
