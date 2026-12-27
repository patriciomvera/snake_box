import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 129754989428796) (lf 57349)) (node (lf 99517413499013) (lf 1008916280780783688) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567473) (lf 9371846814931498893376) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273269289) (lf 846753699786473484) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1155085) (lf 3178813) (lf 1153052355081388120) (lf 1155085)) (node (lf 59926672416811) (lf 7379535382582227583000) (lf 59926672416811) (lf 59926672416811)) (node (lf 1941709) (lf 9372063005305799114848) (lf 1941709) (lf 1941709)) (node (lf 17114718443) (lf 103364025614356) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945329673) (lf 3244399) (lf 48929945329673) (lf 48929945329673)) (node (lf 864788446912544936) (lf 7379535391378320605224) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526426767385) (lf 1062947929088426016) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712114357) (lf 8117360113933724549152) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805829787) (lf 954870334661230632) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 9371810775139363586092) (lf 1531963) (lf 1531963)) (node (lf 70925010329689) (lf 1153052358504087662) (lf 70925010329689) (lf 70925010329689)) (node (lf 139104664527069) (lf 127554355527716) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597575) (lf 3326229) (lf 15972810840) (lf 1597575)) (node (lf 15503532199) (lf 1008923977362178134) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 9298194946625347829824) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15638241449) (lf 130851279847436) (lf 15638241449) (lf 15638241449))) (node (node (lf 149536802865164) (lf 3457353) (lf 149536802865164) (lf 149536802865164)) (node (lf 59927477723149) (lf 9298059816646293913624) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 98415418212360) (lf 14698602707) (lf 14698602707)) (node (lf 1941737) (lf 8781650059574266019860) (lf 1941737) (lf 1941737))) (node (node (lf 720660063086346376) (lf 3219847) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6936804533563976614036) (lf 9298059825442386935848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846119067) (lf 127555362160682) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 129753110380576) (lf 2039929) (lf 2039929))) (node (node (lf 6509830175) (lf 1008913530458210348) (lf 6509830175) (lf 6509830175)) (node (lf 35738221977645) (lf 9371909854331165917228) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304993) (lf 1152996279987814408) (lf 15101304993) (lf 15101304993)) (node (lf 141304358887647) (lf 96762929217578) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 140753461313646) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 1135032463510175844) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217785703672605851654) (lf 9150611991234194735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 8560280119092047478796) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3277145) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 12013633548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 811091) (lf 10335485978) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 878294296514854936) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564851) (lf 9371972902526925963304) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 16577511494) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 8191345248612301635616) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454617) (lf 1144021519413788718) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953559221) (lf 9150422825756193669166) (lf 12953559221) (lf 12953559221)) (node (lf 13134604257418583777378) (lf 1044909887320686600) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889590849) (lf 108857557303338) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4899282953) (lf 3211569) (lf 9445777909713082318918) (lf 4899282953)) (node (lf 8560118009301034123428) (lf 9150341748868272947224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876621) (lf 9371972926716181774420) (lf 876621) (lf 876621)) (node (lf 139104127639725) (lf 6051252713483388846100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 3375461) (lf 2080563219) (lf 2080563219)) (node (lf 4362477615) (lf 8412490009113151242280) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603545) (lf 12013748250) (lf 48934106603545) (lf 48934106603545)) (node (lf 1728691) (lf 8707601881097975398432) (lf 1728691) (lf 1728691))) (node (node (lf 14832377997) (lf 878296495940796446) (lf 14832377997) (lf 14832377997)) (node (lf 4362543129) (lf 9371756731943835041836) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195679) (lf 1044943977214443590) (lf 123710025195679) (lf 123710025195679)) (node (lf 68726792364093) (lf 11006197796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88253503491431971867082756) (lf 1026927929907249210) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 6493974566855176880140) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 127555160834096) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 8781695117560772362300) (lf 155655)) (node (lf 8412526040113757855906) (lf 1135017070347386952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288241712) (lf 9298113881832055013440) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500509225) (lf 1071933684510441484) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745353863) (lf 3350935) (lf 8707908158857985982556) (lf 11745353863)) (node (lf 33538124898317) (lf 7822284261949826400280) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906480269) (lf 9372063007504822370404) (lf 15906480269) (lf 15906480269)) (node (lf 17114718383) (lf 122055723565076) (lf 17114718383) (lf 17114718383))) (node (node (lf 84628054252200188107210772) (lf 3342703) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1532083) (lf 7822284270745919422504) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 806241101328810020) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 8781442900588476366880) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966595743) (lf 1035935127954047016) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844221082) (lf 8486403088396713525292) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555800609) (lf 84671522357256) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513900345131228) (lf 891802892078989348) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 873787397950718084) (lf 3490073) (lf 129757136912476) (lf 873787397950718084)) (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 9372081002112122585152) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712016041) (lf 8191246158425383026700) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 8412670144302153367576) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 1062947927477813256) (lf 1744981) (lf 1744981)) (node (lf 1941681) (lf 87971265249306) (lf 1941681) (lf 1941681))) (node (node (lf 828750302635262088) (lf 3441021) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857884217955877012) (lf 8412670153098246389800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105181121531399715726983244) (lf 12013928496) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 113643491687329514818043960) (lf 8117459193125526880288) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 53330676293657) (lf 1135014320024813612) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658630518499585720364) (lf 9298167914032467279916) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6913040483) (lf 103363220307976) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 990895278289027114) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122439) (lf 3408169) (lf 1062958370959065158) (lf 1122439)) (node (lf 97318121824393) (lf 1144040762276560998) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575395639430) (lf 9371981927318366765128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 8560289126291302236172) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268876933) (lf 3277149) (lf 10268876933) (lf 10268876933)) (node (lf 11879702695) (lf 9298194924635115274264) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1044933529236733964) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 129752707727386) (lf 2007267) (lf 2007267))) (node (node (lf 12684894363) (lf 878304192119652376) (lf 12684894363) (lf 12684894363)) (node (lf 1564823) (lf 9298275998224501112872) (lf 1564823) (lf 1564823)) (node (lf 53332690034775) (lf 16577691740) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114816747) (lf 9445723845626832846880) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 954870335466537012) (lf 11208532131) (lf 11208532131)) (node (lf 16980123837) (lf 9371810776238875213870) (lf 16980123837) (lf 16980123837)) (node (lf 13134604257418583777316) (lf 9445723832432693313544) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 14167680482238421270592) (lf 129749620555818) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 110511187370117) (lf 3391797) (lf 999920069864292440) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 7379472332187444281368) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679555) (lf 8486511197877514797142) (lf 1679555) (lf 1679555)) (node (lf 16980484269) (lf 87970862596116) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (node (lf 4362477609) (lf 9371720700947792756776) (lf 4362477609) (lf 4362477609)) (node (lf 66526426882121) (lf 98417028448288) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131109) (lf 846764694902751264) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832607381) (lf 878307491057238046) (lf 14832607381) (lf 14832607381)) (node (lf 8120639513) (lf 8264979109117012951084) (lf 8120639513) (lf 8120639513)) (node (lf 122610245099679) (lf 135804584968280) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792886373586534460) (lf 6936768495413189017636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414894044227608580) (lf 1144021520219095098) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 9298167918430513791028) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 720652912099065868) (lf 131407277777095) (lf 131407277777095)) (node (lf 17248821441) (lf 891809489148756016) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548899) (lf 3408145) (lf 127556637229126) (lf 548899)) (node (lf 8412526040113757855876) (lf 963886881576763476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228420168508112928) (lf 9298122889031309770816) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15638257893) (lf 8707655913298387664908) (lf 15638257893) (lf 15638257893))) (node (node (lf 1425566) (lf 3522881) (lf 9445804943405474496604) (lf 1425566)) (node (lf 26941055082509) (lf 9150449835259330035736) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173961) (lf 806221308240166920) (lf 15101173961) (lf 15101173961)) (node (lf 16040960233) (lf 140747421515796) (lf 16040960233) (lf 16040960233))) (node (node (lf 88520954929301) (lf 3375481) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661720085) (lf 8486367057400671240232) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967087323) (lf 98417297260580) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 8117414157129253093408) (lf 991351) (lf 991351))) (node (node (lf 14966579355) (lf 878297596391964716) (lf 14966579355) (lf 14966579355)) (node (lf 1126004372998078618) (lf 7896161321232462676012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471084095537184) (lf 9445453616455050592264) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9335178535360133824700) (lf 1071946878650351652) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 129757271130206) (lf 2483101701)) (node (lf 26940786663433) (lf 1035951072684589152) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 8486466154184659615816) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 9445624755439914237964) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 130303739076749) (lf 9371900836136794882072) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731860) (lf 1112473779751305228) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2105521) (lf 846761396367867930) (lf 2105521) (lf 2105521))) (node (node (lf 10404224882845061103626) (lf 3408255) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 516135) (lf 9150548923247225389096) (lf 516135) (lf 516135)) (node (lf 12839492374438441812044) (lf 1112511165563125808) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 9445854497302812360888) (lf 8781541979780278698016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12953329823) (lf 878307492130979886) (lf 12953329823) (lf 12953329823)) (node (lf 12953559227) (lf 9298185928430976794668) (lf 12953559227) (lf 12953559227)) (node (lf 15772475619) (lf 9127526408) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 13288128554) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1237127) (lf 3162411) (lf 8560280150977884684358) (lf 1237127)) (node (lf 128104984289445) (lf 7822131139562495524888) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 8265105231896812109908) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 8707908114877520871436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 9371846796239801221150) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951430) (lf 1153019920293822476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023651) (lf 9445795899922336022554) (lf 2023651) (lf 2023651))) (node (node (lf 14832328853) (lf 963877532842246168) (lf 14832328853) (lf 14832328853)) (node (lf 2023575) (lf 9150368781461153497132) (lf 2023575) (lf 2023575)) (node (lf 69825498701903) (lf 16577790056) (lf 69825498701903) (lf 69825498701903)) (node (lf 16846119099) (lf 8707908125872637149216) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139809902627) (lf 1035935128759353396) (lf 29139809902627) (lf 29139809902627)) (node (lf 16980091053) (lf 7084387492795500675124) (lf 16980091053) (lf 16980091053)) (node (lf 134705812644005) (lf 666609716570521612) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304359002337) (lf 1153049056546455594) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 900803497552822404) (lf 3522869) (lf 1044957166320730200) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 8412490000317058220056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925339) (lf 9150621006130030886998) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 8781370836397368541204) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 3309929) (lf 14429642899) (lf 14429642899)) (node (lf 11879702701) (lf 9297942731852075089960) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 16577200160) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566549) (lf 990879885126090784) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282853200020) (lf 1116999920575774750) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16711622837) (lf 7379562415175108132908) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708973726) (lf 1044957171353976926) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139105067180253) (lf 8707655926492527198244) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517413499043) (lf 1008913531800387648) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 9298023806540972556346) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266164902) (lf 9445453618654073847820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 1044931877553242160) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 14764703832) (lf 1335429)) (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171361) (lf 9298167925027583557696) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257833) (lf 120955675049996) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288604685) (lf 3227975) (lf 3288604685) (lf 3288604685)) (node (lf 59926672416781) (lf 7896107267041817853976) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034056904) (lf 98415417835528) (lf 15034056904) (lf 15034056904)) (node (lf 2105583) (lf 999880487445659668) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349909) (lf 3473785) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447589) (lf 7822320299542938452008) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 98418102239274) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 10738139168) (lf 2040055) (lf 2040055))) (node (node (lf 1318945) (lf 900827139401121836) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 9371900847131911159852) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 8117306057544056471560) (lf 17248821471) (lf 17248821471)) (node (lf 69826438225983) (lf 9445795905419894161444) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 130857453863016) (lf 9463472261)) (node (lf 57727649128457) (lf 1144037459110920259) (lf 57727649128457) (lf 57727649128457)) (node (lf 56630687899719) (lf 9150593976835685220424) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 1062926485121859596) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645284720658) (lf 3539285) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1062946280693858444) (lf 9298122867041077215256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262711230484) (lf 98415686270988) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 958547) (lf 96767358402586) (lf 958547) (lf 958547))) (node (node (lf 10671579283) (lf 3211649) (lf 10671579283) (lf 10671579283)) (node (lf 1564857) (lf 9298167911833444024360) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 12617441340) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 1044923081460219936) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454623) (lf 1026927929101942830) (lf 123708011454623) (lf 123708011454623)) (node (lf 12685107373) (lf 9371981911925203976236) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 15570108458) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 8560289158177139441734) (lf 13356032135)) (node (lf 101716705222793) (lf 7822176175558769311768) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512009) (lf 9298167936022699835476) (lf 13490512009) (lf 13490512009)) (node (lf 15906726117) (lf 9445795892225754628108) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 7084324435803647606824) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 1062947928283119636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 90170691190816) (lf 2056403) (lf 2056403))) (node (node (lf 10805747853) (lf 1116999920173121560) (lf 10805747853) (lf 10805747853)) (node (lf 3825639465) (lf 7822230229749414133804) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 16577839214) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889558125) (lf 9445795903220870905888) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 29139809902597) (lf 878307492936286266) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592303) (lf 7896071253637961613364) (lf 4362592303) (lf 4362592303)) (node (lf 1062977070778040484) (lf 8559982881516640485388) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 17249067201) (lf 108863462883376) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 900812294652502148) (lf 3359035) (lf 1071984262045827160) (lf 900812294652502148)) (node (lf 1417261) (lf 7379481339386699038744) (lf 1417261) (lf 1417261)) (node (lf 6241755149) (lf 9150621011627589025888) (lf 6241755149) (lf 6241755149)) (node (lf 13503584176538449985582) (lf 9932455956) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7895918115861830975622) (lf 3309933) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 8264952085320225423400) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426865689) (lf 990890335050367008) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852433461) (lf 1071944679626719264) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 8412580083304722071596) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 1071984266676387944) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 108862657576996) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125905692598437) (lf 1135014321366990912) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 9298185936127558189114) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498697) (lf 90169349013516) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326211) (lf 12617187388) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 130854501072956) (lf 155653)) (node (lf 125906229502117) (lf 1026930679290298440) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567457) (lf 8265096213702441074752) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500738633) (lf 9395585036) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887797121270128132100) (lf 3277117) (lf 8560289170271767347292) (lf 9887797121270128132100)) (node (lf 33538124898341) (lf 7822257240352062128152) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679501) (lf 9372081019704308629600) (lf 1679501) (lf 1679501)) (node (lf 16040943791) (lf 108861583835156) (lf 16040943791) (lf 16040943791))) (node (node (lf 48930482233353) (lf 3260783) (lf 48930482233353) (lf 48930482233353)) (node (lf 434227) (lf 8412553059507934543912) (lf 434227) (lf 434227)) (node (lf 103971162662587912732344344) (lf 1112518861070893088) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549861) (lf 8191147090228696973344) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326811) (lf 963877533915988008) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064422427) (lf 7822320301741961707564) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690018337) (lf 76974940848136) (lf 53332690018337) (lf 53332690018337)) (node (lf 139104664527037) (lf 129753378816036) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3375385) (lf 17180917848) (lf 1335443)) (node (lf 11745419427) (lf 1026938375871692886) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 9371981922920320254016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899593) (lf 140746884644876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511141) (lf 9371846792941266337816) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 990890333439754248) (lf 14430134419) (lf 14430134419)) (node (lf 15906709681) (lf 9445777882225291624468) (lf 15906709681) (lf 15906709681))) (node (node (lf 828750302635278484) (lf 3375485) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759972) (lf 9371846801737359360040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 129754385449002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621024345) (lf 130852622024736) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 53330676293663) (lf 1026927928967725100) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311925) (lf 8412724198492798189612) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 96766150443016) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358756543) (lf 990888681219162154) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 990900775847395398) (lf 11074183301)) (node (lf 89464347826477860678565896) (lf 1144039662764933220) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575462789314) (lf 9371972920119112007752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478821) (lf 8707854071681992327180) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 12147925139) (lf 3178845) (lf 12147925139) (lf 12147925139)) (node (lf 61026184060971) (lf 9298167903037351002136) (lf 61026184060971) (lf 61026184060971)) (node (lf 134154714497172) (lf 16577036300) (lf 134154714497172) (lf 134154714497172)) (node (lf 111830139851395718072385586) (lf 120956614574106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621714) (lf 878296495538143256) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466535) (lf 9150620980841263448104) (lf 1466535) (lf 1466535)) (node (lf 16980353229) (lf 1466456) (lf 16980353229) (lf 16980353229)) (node (lf 16980599019) (lf 8560280130087163756576) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079192) (lf 878304193998700596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139101174472885) (lf 7379562416274619760686) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304280612) (lf 1152996279988191240) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889394241) (lf 1044943972181000234) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 79791760605869319544422404) (lf 3309873) (lf 8781713137456840015942) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 9297915701458217795608) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 745539) (lf 9298276022413756923988) (lf 745539) (lf 745539)) (node (lf 16980484325) (lf 720657307058569236) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080563207) (lf 3391845) (lf 2080563207) (lf 2080563207)) (node (lf 35737416605737) (lf 8486276985408123666472) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348809) (lf 16577151002) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 8781388857392947822624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607393) (lf 878297595452440606) (lf 14832607393) (lf 14832607393)) (node (lf 8120705081) (lf 7084387488397454164012) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 1062958375723958342) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 90165859401764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414894044227608610) (lf 1035935129162006586) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 9150539922645040398388) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 6936696424625011425292) (lf 61029942616135) (lf 61029942616135)) (node (lf 17249050817) (lf 129754184122416) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 13288276038) (lf 286727)) (node (lf 8412490009117514285188) (lf 1144024264971190283) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288241696) (lf 9371900858127027437632) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004680) (lf 6936768482219049484300) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11678236806) (lf 3375425) (lf 9445777921807710224476) (lf 11678236806)) (node (lf 59927477723179) (lf 7896071238244798824472) (lf 59927477723179) (lf 59927477723179)) (node (lf 6375989319) (lf 9372081021903331885156) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 127553281785876) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84628054252196339615170568) (lf 3482023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466531) (lf 7896071247040891846696) (lf 1466531) (lf 1466531)) (node (lf 6376104027) (lf 846775147242684452) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 103364830920736) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 1116999921246863400) (lf 122608365609119) (lf 122608365609119)) (node (lf 1126004373065261234) (lf 9150485875051465343020) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010313249) (lf 6493974564656153624584) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345131196) (lf 9445624768634053771300) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3522841) (lf 130856648556636) (lf 1089541)) (node (lf 15503515783) (lf 1144031961552699403) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 7896161336625625464904) (lf 1597507) (lf 1597507)) (node (lf 15638012073) (lf 8560181039900245147660) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161191059) (lf 3293515) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577741) (lf 8486457120597125791768) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076883) (lf 1071955126732570632) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105577) (lf 9445453626350655242266) (lf 2105577) (lf 2105577))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 9150539916047970631720) (lf 516153) (lf 516153)) (node (lf 12839366271999406669900) (lf 16577331248) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 113643749955258445145505848) (lf 8191246169420499304480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6510092321) (lf 1144021519279570988) (lf 6510092321) (lf 6510092321)) (node (lf 11658900736126696767532) (lf 9371954890327439704108) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6778806307) (lf 7305757404690416893960) (lf 6778806307) (lf 6778806307)) (node (lf 9445881521099733975230) (lf 1044938474622779434) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 1071965570348023878) (lf 10134560903)) (node (lf 128104447402121) (lf 1135043458626453624) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 9298276015816687157320) (lf 1646665) (lf 1646665)) (node (lf 59930162339885) (lf 8707863078881247084556) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12147957909) (lf 3293533) (lf 12147957909) (lf 12147957909)) (node (lf 12819243183) (lf 9298275989428408090648) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1112516660705427468) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 130852219371546) (lf 2007251) (lf 2007251))) (node (node (lf 14832378011) (lf 878307490654584856) (lf 14832378011) (lf 14832378011)) (node (lf 2023615) (lf 9372062974519473537064) (lf 2023615) (lf 2023615)) (node (lf 69825498701915) (lf 14899634270) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816731) (lf 8560289137286418513952) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235063971) (lf 963877534721294388) (lf 15235063971) (lf 15235063971)) (node (lf 12685058221) (lf 9371846805035894243374) (lf 12685058221) (lf 12685058221)) (node (lf 128108474425509) (lf 8781695088973470040072) (lf 128108474425509) (lf 128108474425509)) (node (lf 14167680481138641207360) (lf 130849266401322) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 110512261111941) (lf 3424565) (lf 1044956066809086040) (lf 110512261111941)) (node (lf 32438747504683) (lf 7822194189957278826520) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794253) (lf 9150593984532266614870) (lf 1794253) (lf 1794253)) (node (lf 15906480301) (lf 7305631310497920057364) (lf 15906480301) (lf 15906480301))) (node (node (lf 10268893319) (lf 3408231) (lf 10268893319) (lf 10268893319)) (node (lf 11215908654132681343016) (lf 7084333443002902364200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48934106505241) (lf 1112485875721568288) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121131093) (lf 10737762336) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607373) (lf 900827138461597726) (lf 14832607373) (lf 14832607373)) (node (lf 12953526453) (lf 8412553061706957799468) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 127555362160728) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768237) (lf 96768029491236) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 95119098552483) (lf 900827140743299136) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 9150611980239078457396) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 8117288045344570212364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171569856) (lf 8117459201921619902512) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 129755660517446) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 8412724209487914467392) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835916005) (lf 103363488743436) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11678236806) (lf 3547567) (lf 8707908159957497610334) (lf 11678236806)) (node (lf 59926672416805) (lf 9298023787849274884120) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679561) (lf 806229004821676040) (lf 1679561) (lf 1679561)) (node (lf 17248936173) (lf 891794095985967124) (lf 17248936173) (lf 17248936173))) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337380) (lf 9150449844055423057960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 1062947929356861476) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 8560136014899087638560) (lf 1040503) (lf 1040503))) (node (node (lf 14966579351) (lf 878300894926897196) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 8265096202707324796972) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450662432) (lf 6936714436824497684488) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445872510601273245884) (lf 8707854084876131860516) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 130856782774366) (lf 1409392645)) (node (lf 26940786647049) (lf 1117015865977405536) (lf 26940786647049) (lf 26940786647049)) (node (lf 1859779) (lf 9150548940839411433544) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 990868890010189836) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304812884109) (lf 8265105198911463276568) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400632852) (lf 806232303625043980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153052362330144944) (lf 10335109146) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10404368998033136959498) (lf 3441023) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 516119) (lf 9298122875837170237480) (lf 516119) (lf 516119)) (node (lf 15101305051) (lf 1044933531652653104) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315284664) (lf 9445624766435030515744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15100813471) (lf 954870335063883822) (lf 15100813471) (lf 15100813471)) (node (lf 103916399665325) (lf 9371972904725949218860) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504007331) (lf 120955406614536) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 720938) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1368199) (lf 3195179) (lf 8707854103567829532742) (lf 1368199)) (node (lf 101716168319113) (lf 6346436649659320827928) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 9150548947436481200212) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788191944845393964) (lf 8781695091172493295628) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12147925125) (lf 3244383) (lf 12147925125) (lf 12147925125)) (node (lf 1071961176731410598) (lf 9298185920734395400222) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553951382) (lf 846775146168942612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 738678302637850656) (lf 2023635) (lf 2023635))) (node (node (lf 12684845197) (lf 1008913529116033048) (lf 12684845197) (lf 12684845197)) (node (lf 9076653869361316282518) (lf 6862999537914772619308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 15839158380) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 8781695102167609573408) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894275619) (lf 1116999922052169780) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401697964) (lf 8264979113515059462196) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079461) (lf 6051225687487578062860) (lf 134706081079461) (lf 134706081079461)) (node (lf 17249067257) (lf 1153051255569743914) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 900812293645844612) (lf 3359031) (lf 1062971565098647640) (lf 900812293645844612)) (node (lf 90068884532267570048622602) (lf 9150359763266782461976) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128657491853506) (lf 9371981935014948159574) (lf 128657491853506) (lf 128657491853506)) (node (lf 69826438291503) (lf 9445453623052120358932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546503) (lf 3178861) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783081) (lf 9371729708147047514152) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287332377) (lf 891811143248035872) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566517) (lf 999887084515049504) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853200012) (lf 1135014319085289502) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953526441) (lf 7822284272944942678060) (lf 12953526441) (lf 12953526441)) (node (lf 1144037465621479582) (lf 1112516666208354398) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180221) (lf 103365099356196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229436579) (lf 1026927930309902400) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 9298059835337991585850) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 738667307521572876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260675) (lf 8560280138883256778800) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 14898937944) (lf 1597573)) (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 106115557105825) (lf 9371954901322555981888) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915945) (lf 122055186694156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288604681) (lf 3260743) (lf 3288604681) (lf 3288604681)) (node (lf 33538124849165) (lf 8265042148516679974936) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 12013600776) (lf 5839167571) (lf 5839167571)) (node (lf 17248936113) (lf 1071938082557329428) (lf 17248936113) (lf 17248936113))) (node (node (lf 101715094446217) (lf 3506553) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 8412616109902717845544) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 103366105989162) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 120957017227296) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 954870334929666092) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 8265105209906579554348) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321377) (lf 8781388844198808289288) (lf 15101321377) (lf 15101321377)) (node (lf 115457138711704186634747966) (lf 9445804912619148918820) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 140753058660456) (lf 10000343173)) (node (lf 89464347826477860678582308) (lf 1144037463741677664) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 56629748359175) (lf 9298167929425630068808) (lf 56629748359175) (lf 56629748359175)) (node (lf 15906726115) (lf 1071933684510818316) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981059645284720644) (lf 3359063) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1062952877965025420) (lf 9371909843336049639448) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134705007206549) (lf 135799081615372) (lf 134705007206549) (lf 134705007206549)) (node (lf 958515) (lf 792718202718519322) (lf 958515) (lf 958515))) (node (node (lf 12550660251) (lf 3309953) (lf 12550660251) (lf 12550660251)) (node (lf 1515687) (lf 9371954888128416448552) (lf 1515687) (lf 1515687)) (node (lf 15101305045) (lf 1044938479656304700) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 1062937480238137376) (lf 8523849851) (lf 8523849851))) (node (node (lf 12953329817) (lf 1035935128356700206) (lf 12953329817) (lf 12953329817)) (node (lf 139100906021037) (lf 9298276000423524368428) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430972003) (lf 130851011411976) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023808577) (lf 15838576682) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122313) (lf 3326251) (lf 8707863110767084290118) (lf 1122313)) (node (lf 128104984289417) (lf 7895963151853741735960) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012041) (lf 9371954912317672259668) (lf 15638012041) (lf 15638012041)) (node (lf 16980484331) (lf 9445804899425009385484) (lf 16980484331) (lf 16980484331))) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (node (lf 3288719405) (lf 7379472340983537303592) (lf 3288719405) (lf 3288719405)) (node (lf 53332287348821) (lf 1112518860265586708) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 7305649331493499338784) (lf 2056371) (lf 2056371))) (node (node (lf 12684894357) (lf 1135014318682636312) (lf 12684894357) (lf 12684894357)) (node (lf 3825639449) (lf 8264952087519248678956) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 17181335680) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 9445804910420125663264) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 55528894308389) (lf 954870335869190202) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 1099005867797004452) (lf 8781343810401557757964) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 17249050873) (lf 11811881008) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 106507) (lf 3391803) (lf 1153049056546455640) (lf 106507)) (node (lf 26941055131685) (lf 7822230218754297856024) (lf 26941055131685) (lf 26941055131685)) (node (lf 7315496973) (lf 9298194964217533874272) (lf 7315496973) (lf 7315496973)) (node (lf 13503584176538181550126) (lf 1044916484390076436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 8412526037910170271784) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769417) (lf 1112511164489383968) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980582645) (lf 1153009474127347744) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022454295) (lf 878304193193394216) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622825) (lf 8486367059599694495788) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051161) (lf 1153049059969204328) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224719037) (lf 11006574628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517145063557) (lf 1144021520621748288) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 8486403099391829803072) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 8117306059743079727116) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 120958896275516) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 140750105870396) (lf 286725)) (node (lf 125906229436549) (lf 1035937878545055816) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 8412670166292385923136) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500738601) (lf 990868890009813004) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11610988677) (lf 3309885) (lf 8707863122861712195676) (lf 11610988677)) (node (lf 24741897609229) (lf 9297996766251510611992) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906611405) (lf 9150621013826612281444) (lf 15906611405) (lf 15906611405)) (node (lf 17114718439) (lf 9932832788) (lf 17114718439) (lf 17114718439))) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 483379) (lf 9297996775047603634216) (lf 483379) (lf 483379)) (node (lf 103972048137830297584074776) (lf 1071955128343183392) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549845) (lf 8560081971703559094304) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805829783) (lf 1008913530189774888) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665770) (lf 7896107278036934131756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329633) (lf 8117197971152999383048) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664395965) (lf 130852890460196) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3408153) (lf 122060555403356) (lf 1597587)) (node (lf 15503515811) (lf 1035945575126450262) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 9298276011418640646208) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899561) (lf 891789697939456012) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (node (lf 97318390243469) (lf 7896161310237346398232) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1044933528968298504) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 9445795896623801139220) (lf 2105581) (lf 2105581))) (node (node (lf 828746454143238280) (lf 3391869) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 7896161319033439420456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 140749501890602) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 140748226822176) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4362346521) (lf 1035935128222482476) (lf 4362346521) (lf 4362346521)) (node (lf 68723839311917) (lf 8486511174787770613804) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821409) (lf 792708307113869320) (lf 17248821409) (lf 17248821409)) (node (lf 140203773386943) (lf 1062946276330831914) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3326245) (lf 999907975236354118) (lf 1105927)) (node (lf 97318121824421) (lf 1117019164512288870) (lf 97318121824421) (lf 97318121824421)) (node (lf 963880284776317062) (lf 9150620998433449492552) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478765) (lf 8781641047976964751372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295408787) (lf 3195229) (lf 14295408787) (lf 14295408787)) (node (lf 11142112670088899674150) (lf 9371954879332323426328) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1098999269653364884) (lf 891811141905858572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 122056126218266) (lf 2023669) (lf 2023669))) (node (node (lf 10805797013) (lf 878297595049787416) (lf 10805797013) (lf 10805797013)) (node (lf 1466519) (lf 9298194933431208296488) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 2023512) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 8707854082677108604960) (lf 16980599003) (lf 16980599003))) (node (node (lf 1335331) (lf 878307492533633076) (lf 1335331) (lf 1335331)) (node (lf 12953559213) (lf 8486367060699206123566) (lf 12953559213) (lf 12953559213)) (node (lf 13134568226422340206628) (lf 8560280116893024223240) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 70926620958785) (lf 120952453791786) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 92919001325703) (lf 3326257) (lf 9445795924111591833670) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 9371702677753190219800) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876635) (lf 9372081013107238862932) (lf 876635) (lf 876635)) (node (lf 15906676909) (lf 6493974571253223391252) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838725143) (lf 3457381) (lf 5838725143) (lf 5838725143)) (node (lf 3288703017) (lf 9150359772062875484200) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769431) (lf 1044933530176258074) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 9445471644047699640352) (lf 2007157) (lf 2007157))) (node (node (lf 12684796045) (lf 878300893987373086) (lf 12684796045) (lf 12684796045)) (node (lf 3825541145) (lf 7822257251347178405932) (lf 3825541145) (lf 3825541145)) (node (lf 123710025162911) (lf 1071965574978715718) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 990882084149346340) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274378863047984037892) (lf 1116999922454822970) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 8265105214304626065460) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 87970325725196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249018081) (lf 130853695766576) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 120959567364166) (lf 286739)) (node (lf 8412526037914533249156) (lf 1144024264971190339) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288176160) (lf 8412679173491640680512) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282128667113555558440) (lf 96766418878476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1294470) (lf 3408193) (lf 8781713149551467921500) (lf 1294470)) (node (lf 59926403964941) (lf 8265006119719660945432) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731143) (lf 9372063008604333998182) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 129752305074196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252200188107210760) (lf 3359091) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1466515) (lf 8265006128515753967656) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 12013830180) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 7305757417884556427296) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671579287) (lf 1135014319756378152) (lf 10671579287) (lf 10671579287)) (node (lf 9224227824150620029082) (lf 9298059827641410191404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010280481) (lf 87970057289736) (lf 70925010280481) (lf 70925010280481)) (node (lf 9445872513900345000124) (lf 999889283538681892) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3162395) (lf 140752253354076) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1026943873429831776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 9371900862525073948744) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 8707754992490189996044) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161240211) (lf 3342667) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 9150539907251877609496) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133264076821) (lf 1153019920025387016) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248886961) (lf 90170288537626) (lf 17248886961) (lf 17248886961))) (node (node (lf 32437673615379) (lf 3359103) (lf 32437673615379) (lf 32437673615379)) (node (lf 466983) (lf 9298113868637915480104) (lf 466983) (lf 466983)) (node (lf 12839492374438441861196) (lf 1112497971423395888) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 136905641238713) (lf 8560181050895361425440) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625756967207516225560) (lf 878300895061114926) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11658900736126696718380) (lf 8486529189186280128556) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 15504023779) (lf 8560136001704948105224) (lf 15504023779) (lf 15504023779)) (node (lf 9445881518900173848766) (lf 1062952873400696874) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 1153030364848652358) (lf 11208302727)) (node (lf 101716705222821) (lf 1144050657881211000) (lf 101716705222821) (lf 101716705222821)) (node (lf 57730333745223) (lf 9372062992111659581512) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788191944845590604) (lf 8781650055176219508748) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14295441557) (lf 3342685) (lf 14295441557) (lf 14295441557)) (node (lf 16040468655) (lf 9372062965723380514840) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 1062947927746248716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 140747824168986) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 900827138058944536) (lf 10403094669) (lf 10403094669)) (node (lf 1368215) (lf 9372080988917983051816) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 16577708126) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 8707863089876363362336) (lf 17114816699) (lf 17114816699))) (node (node (lf 1017911383462019235) (lf 1008913530995081268) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905971885) (lf 9150620984139798331438) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 9445804897225986129928) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002361) (lf 999920069864292394) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 110512261243017) (lf 3473717) (lf 1071977664975962200) (lf 110512261243017)) (node (lf 32438613270563) (lf 7895981166252251250712) (lf 32438613270563) (lf 32438613270563)) (node (lf 1794243) (lf 9298167937122211463254) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 8560009907512451268628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429659287) (lf 3178857) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 8412499016312405999656) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426882073) (lf 846775146974248992) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131061) (lf 891800691847544864) (lf 8121131061) (lf 8121131061))) (node (node (lf 846764701211852940) (lf 1008913529518686238) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12416622761) (lf 8486340038001930223660) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 130853897093208) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 792723700276658212) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517145063587) (lf 954870336271843392) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575583) (lf 9371972909123995729972) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 8560009903114404757516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162371) (lf 990888681219489840) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 130855172161606) (lf 1106053)) (node (lf 3154452519) (lf 1026937276360065108) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744829) (lf 8486511185782886891584) (lf 141300197744829) (lf 141300197744829)) (node (lf 16712016103) (lf 108861046964236) (lf 16712016103) (lf 16712016103))) (node (node (lf 2214699017) (lf 3162439) (lf 8781713150650979549278) (lf 2214699017)) (node (lf 33538393350157) (lf 9371810764144247308312) (lf 33538393350157) (lf 33538393350157)) (node (lf 1843405) (lf 806232303356608520) (lf 1843405) (lf 1843405)) (node (lf 1958125) (lf 8191246162823429537812) (lf 1958125) (lf 1958125))) (node (node (lf 88520954929289) (lf 3424633) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337364) (lf 9298023796645367906344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846135515) (lf 1071955128611618852) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8781496943784004911136) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 878304193461829676) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026805) (lf 8412670155297269645356) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976316444704) (lf 90169080578056) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 2089087) (lf 9445723847825856102436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3293467) (lf 140752387571806) (lf 2483134469)) (node (lf 57727649128485) (lf 1135030264486920288) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 9371909869724328706120) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 999876089399148556) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182836929063844724740) (lf 3473749) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846773498580074636) (lf 8486466127796380549144) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544308436063486623764) (lf 1112477078286237708) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007733) (lf 1044919782924959770) (lf 1007733) (lf 1007733))) (node (node (lf 10404369013426501148682) (lf 3539327) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93696104730989123072213014) (lf 8412724196293774934056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766869) (lf 1112516663121346608) (lf 139103053766869) (lf 139103053766869)) (node (lf 1121531563521933496) (lf 990879885126467616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 106113677910169) (lf 963877534318641198) (lf 106113677910169) (lf 106113677910169)) (node (lf 12685107381) (lf 9150620983040286703660) (lf 12685107381) (lf 12685107381)) (node (lf 15772442787) (lf 122054918258696) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841377) (lf 14764703786) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1630343) (lf 3244331) (lf 8781641079862801956934) (lf 1630343)) (node (lf 128105521160357) (lf 7084306412609045069848) (lf 128105521160357) (lf 128105521160357)) (node (lf 1477237858288345096) (lf 8412724220483030745172) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 110016824868412175078228012) (lf 9445777877827245113356) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295670933) (lf 3277151) (lf 14295670933) (lf 14295670933)) (node (lf 1450033) (lf 6420241649148895789096) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 12013699092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 14832328845) (lf 1026927927625547800) (lf 14832328845) (lf 14832328845)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 16577822828) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072701) (lf 9445777888822361391136) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 1135014320561684532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611234) (lf 84671790792716) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358969537) (lf 103365904662576) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7379454317793297612932) (lf 3424567) (lf 1071978764487606360) (lf 7379454317793297612932)) (node (lf 90068884532266470469812234) (lf 9297933715856727310360) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679437) (lf 9150612004428334268512) (lf 1679437) (lf 1679437)) (node (lf 13503584176538450182222) (lf 90169885884436) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429708439) (lf 3195245) (lf 14429708439) (lf 14429708439)) (node (lf 11879702697) (lf 6862999535715749363752) (lf 11879702697) (lf 11879702697)) (node (lf 66526426865737) (lf 98417028825120) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852564565) (lf 1044923081459843104) (lf 7852564565) (lf 7852564565))) (node (node (lf 990895282450497676) (lf 878296496611885096) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953526425) (lf 7896071249239915102252) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621446814) (lf 1062971569863491678) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067049149) (lf 8117414159328276348964) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413531813) (lf 1035935129564659776) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 9371846811632964010042) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 6493992581253686394892) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 8781641067768174051376) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 15570108504) (lf 1204359)) (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 9298185939426093072448) (lf 141300197728417) (lf 141300197728417)) (node (lf 16712016101) (lf 127552744914956) (lf 16712016101) (lf 16712016101))) (node (node (lf 149535728959496) (lf 3293511) (lf 149535728959496) (lf 149535728959496)) (node (lf 59927477723173) (lf 8486403077401597247512) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 16577003528) (lf 14430150867) (lf 14430150867)) (node (lf 1958065) (lf 1153002877057957908) (lf 1958065) (lf 1958065))) (node (node (lf 101715631349897) (lf 3539321) (lf 101715631349897) (lf 101715631349897)) (node (lf 103915996881045) (lf 8486403086197690269736) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 1466410) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 122056528871456) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 963864884029186092) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 8412679162496524402732) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490593) (lf 9445471630853560107016) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634616894) (lf 846773490995822634) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3326241) (lf 130857722298476) (lf 11074084997)) (node (lf 89464347790445215167578120) (lf 1035953271707844708) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 98531217821735768226848834) (lf 9371954905720602493000) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 1152998479011446796) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 3424599) (lf 10268876947) (lf 10268876947)) (node (lf 1062952877763625100) (lf 8412724187497681911832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184283858) (lf 806241099718197260) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007715) (lf 103364428267546) (lf 1007715) (lf 1007715))) (node (node (lf 14698143899) (lf 107215269134347) (lf 14698143899) (lf 14698143899)) (node (lf 1515671) (lf 8486529186987256873000) (lf 1515671) (lf 1515671)) (node (lf 139103322218701) (lf 1071960077420576828) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615675) (lf 1071944679627096096) (lf 8389615675) (lf 8389615675))) (node (node (lf 15100813465) (lf 1116999921649516590) (lf 15100813465) (lf 15100813465)) (node (lf 16980091067) (lf 9372062976718496792620) (lf 16980091067) (lf 16980091067)) (node (lf 59930162520101) (lf 140746616209416) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023611969) (lf 15972810794) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2751668233) (lf 3359023) (lf 8707908146763358076998) (lf 2751668233)) (node (lf 128105521160329) (lf 8264898033328603856920) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839325832) (lf 9150611997831264501844) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726061) (lf 693635709294297108) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080579607) (lf 3490145) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 7822194198753371848744) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603593) (lf 806232304564568090) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859795) (lf 8117306070738196004896) (lf 1859795) (lf 1859795))) (node (node (lf 14832378005) (lf 1144021517937393688) (lf 14832378005) (lf 14832378005)) (node (lf 8120639541) (lf 9150395803058917769260) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 17181892736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 792723697592254500) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528894341157) (lf 963877535123947578) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 8412580087702768582708) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260004) (lf 9445426597056309575692) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224751841) (lf 120958090969136) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 221195) (lf 3473723) (lf 1071986461069115480) (lf 221195)) (node (lf 33538393350187) (lf 9150395792063801491480) (lf 33538393350187) (lf 33538393350187)) (node (lf 1495254456089550860) (lf 9371981940512506298464) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 110621361574202983892762670) (lf 96766955749396) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18143619751945) (lf 3162479) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953460909) (lf 9297969753449839362088) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 1044933530578911264) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114405) (lf 96767761055776) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165851) (lf 878307491728326696) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 9150449846254446313516) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 1071986465699643500) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653501) (lf 120957285662756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229469349) (lf 954873085252239432) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 9150485886046581620800) (lf 1581121) (lf 1581121)) (node (lf 66527500755017) (lf 8707601870102859120652) (lf 66527500755017) (lf 66527500755017)) (node (lf 3547567) (lf 122058407919676) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 8781641074365243818044) (lf 548869)) (node (lf 6641602578041397330052) (lf 1117002671837872200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96716463925156082222497824) (lf 9150539929242110165056) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 57731139051561) (lf 1062926485121482764) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112161729912964) (lf 3326269) (lf 8781650099156684619868) (lf 112161729912964)) (node (lf 59926403964965) (lf 7379562404179991855128) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832738445) (lf 9298276031209849946212) (lf 14832738445) (lf 14832738445)) (node (lf 16040911023) (lf 120956211920916) (lf 16040911023) (lf 16040911023))) (node (node (lf 84628054144109948558278664) (lf 3309935) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1482931) (lf 7379562412976084877352) (lf 1482931) (lf 1482931)) (node (lf 103972048137830297449857048) (lf 98417296883748) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549813) (lf 8707655924293503942688) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819112095) (lf 1026927928699289640) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665754) (lf 8412616112101741101100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313305) (lf 81372987424776) (lf 70925010313305) (lf 70925010313305)) (node (lf 139104127525053) (lf 140748495257636) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597603) (lf 3424537) (lf 127558113624156) (lf 1597603)) (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 9372062987713613070400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16712016073) (lf 8117459182130410602508) (lf 16712016073) (lf 16712016073))) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 8265096191712208519192) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 1112516660436992008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248919729) (lf 9445804903823055896596) (lf 17248919729) (lf 17248919729))) (node (node (lf 828750302635278472) (lf 3416479) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002839869819446395028) (lf 8265096200508301541416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057749) (lf 846775148047990832) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950812216) (lf 891800693055733792) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6509830169) (lf 1116999921515298860) (lf 6509830169) (lf 6509830169)) (node (lf 68723570810925) (lf 9150593961442522431532) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564941984) (lf 8117360100739585015816) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106334) (lf 12616957994) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3375401) (lf 1044943972181147718) (lf 4764803079)) (node (lf 92919941079177) (lf 1135033563021803622) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 9298194951023394340936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792429645) (lf 9445723834631716569100) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136283283) (lf 3244381) (lf 117110136283283) (lf 117110136283283)) (node (lf 11142328850567662002214) (lf 9150611964845915668504) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134155184283796) (lf 990890333708189708) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056437) (lf 127553684439066) (lf 2056437) (lf 2056437))) (node (node (lf 10805797005) (lf 878300893584719896) (lf 10805797005) (lf 10805797005)) (node (lf 1564839) (lf 9371981909726180720680) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 14765416540) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 8781641058972081029152) (lf 16980598971) (lf 16980598971))) (node (node (lf 2885984291) (lf 900827139937992756) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472877) (lf 9150449847353957941294) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604255219359170596) (lf 8707854069482969071624) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 14167680482238421467232) (lf 122052099637290) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 92919001325701) (lf 3375413) (lf 9445804931310846591046) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 7084324427007554584600) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99740291233317385855844362) (lf 8412724221582542372950) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16980484301) (lf 6936696429023057936404) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893331) (lf 3539301) (lf 10268893331) (lf 10268893331)) (node (lf 4362477613) (lf 9297933724652820332584) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348761) (lf 1062947928685772826) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389599349) (lf 792721498568998944) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832279693) (lf 878304192522305566) (lf 14832279693) (lf 14832279693)) (node (lf 8120639529) (lf 7896044227642150830124) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 1153030368271532102) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672121417788) (lf 1062939679261016100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88255274414894044026257412) (lf 1135014320964337722) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 8412724202890844700724) (lf 8523341855) (lf 8523341855)) (node (lf 108203214755541699262988326) (lf 7305631306099873546252) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 17249018049) (lf 140749300564016) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 548883) (lf 3375377) (lf 122059079008326) (lf 548883)) (node (lf 8412526040113556504708) (lf 1144024269602144328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268019740704) (lf 9150548936441364922432) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196222757367775272) (lf 8117360102938608271372) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1425542) (lf 3440961) (lf 9445795936206219739228) (lf 1425542)) (node (lf 33538393350181) (lf 8412580072309605793816) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 9372081032898448162936) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 130851816718356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84628054252200188107194376) (lf 3252619) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1482805) (lf 8412580081105698816040) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 16577232932) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 846764696781946912) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095707) (lf 1144021519011135528) (lf 12819095707) (lf 12819095707)) (node (lf 1126003273486450842) (lf 9371846803936382615596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12987084341976450695256) (lf 8117288043145546956808) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445872513899808129212) (lf 1062939679261392932) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 127558247841886) (lf 1409359877)) (node (lf 1384489) (lf 1035951066443415563) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 8265105225299742343240) (lf 1630403) (lf 1630403)) (node (lf 9150634525732254580904) (lf 8781541968785162420236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3391821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304812884133) (lf 9298113859841822457880) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262711230546) (lf 806229005090111500) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1908913) (lf 9445471640749164757018) (lf 1908913) (lf 1908913))) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 466967) (lf 8265105207707556298792) (lf 466967) (lf 466967)) (node (lf 12839492372788973043788) (lf 135801497911344) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1153058410315284712) (lf 8707755003485306273824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805829785) (lf 878304193596047406) (lf 10805829785) (lf 10805829785)) (node (lf 106115557187757) (lf 9150611975841031946284) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772459235) (lf 108860778528776) (lf 15772459235) (lf 15772459235)) (node (lf 9408965512754617893054) (lf 1071960072789655594) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3522857) (lf 8191345269503022563398) (lf 13355786375)) (node (lf 97318121808009) (lf 1144052856904466556) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933166964745) (lf 9372081006510169096264) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788191944845590572) (lf 9445732841830971326476) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108257235077) (lf 3162463) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 9372080980121890029592) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 1071955127001006092) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 8707854079378573721626) (lf 2056439) (lf 2056439))) (node (node (lf 12684845205) (lf 954870333587488792) (lf 12684845205) (lf 12684845205)) (node (lf 2023591) (lf 8412499018511429255212) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 15570722920) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 8781650066171335786528) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 1026927929504596020) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 9371981913024715604014) (lf 16980091061) (lf 16980091061)) (node (lf 130307766132901) (lf 81373255860236) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249067261) (lf 1062970465587003434) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 756688309476966532) (lf 3506485) (lf 1153042459476590680) (lf 756688309476966532)) (node (lf 90067113590792198824411146) (lf 8264916047727113371672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925315) (lf 9371954913417183887446) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 8707583860102396117012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 3228009) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 9150368779262130241576) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 12013797408) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566565) (lf 87966836146208) (lf 8389566565) (lf 8389566565))) (node (node (lf 990879889287708812) (lf 1035935127282958366) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12416622745) (lf 9297996777246626889772) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479638) (lf 1112511168515915868) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768189) (lf 8117360116132747804708) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125905424130211) (lf 963877535526600768) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 8265006138411358617658) (lf 17114341567) (lf 17114341567)) (node (lf 9076843046387410583718) (lf 8781370831999322030092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195139) (lf 999895880608448560) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 140750776959046) (lf 1204357)) (node (lf 6912548903) (lf 1035944475614822484) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 9150593972437638709312) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257865) (lf 9395961868) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288440841) (lf 3211591) (lf 9445804952201567518828) (lf 3288440841)) (node (lf 59927477755949) (lf 7822320290746845429784) (lf 59927477755949) (lf 59927477755949)) (node (lf 1843401) (lf 806234502379896840) (lf 1843401) (lf 1843401)) (node (lf 1958121) (lf 8781541973183208931348) (lf 1958121) (lf 1958121))) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568007182266614972436) (lf 9371810772940340330536) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853147) (lf 1153019921904435236) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 108862389141536) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 878307491996762156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026797) (lf 9150539918246993887276) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101321437) (lf 738665111585325064) (lf 15101321437) (lf 15101321437)) (node (lf 70927023726687) (lf 9445732855025110859812) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483200005) (lf 3326235) (lf 129757942218856) (lf 2483200005)) (node (lf 57727112224777) (lf 1144037459110920203) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630151028807) (lf 8486511190180933402696) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960491) (lf 1044912086343942156) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182981044251920580612) (lf 3490133) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1062952877965025444) (lf 9150548914451132366872) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12544308438262509879316) (lf 806234502648332300) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958563) (lf 1153006175592464410) (lf 958563) (lf 958563))) (node (node (lf 10404369013426299748362) (lf 3178881) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1515699) (lf 9150593959243499175976) (lf 1515699) (lf 1515699)) (node (lf 14832853205) (lf 1062947930162167856) (lf 14832853205) (lf 14832853205)) (node (lf 1153058410315186360) (lf 999887084515426336) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123705863954585) (lf 1008913530592428078) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021045) (lf 9298194935630231552044) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 127552476479496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841345) (lf 14898937898) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355901063) (lf 3260715) (lf 9445723866517553774662) (lf 13355901063)) (node (lf 128104447385737) (lf 7379454317788934766616) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012103) (lf 9150593983432754987092) (lf 15638012103) (lf 15638012103)) (node (lf 13429788191944442740780) (lf 8781713105571002810380) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117110136283269) (lf 3293535) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189365801) (lf 6641602578033813061672) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553853078) (lf 16577101844) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056419) (lf 6936714450018637217824) (lf 2056419) (lf 2056419))) (node (node (lf 14832607387) (lf 1035935126880305176) (lf 14832607387) (lf 14832607387)) (node (lf 4362543157) (lf 7379508371979579588652) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 15973376110) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607277) (lf 8781713116566119088160) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 55528357437477) (lf 1144021519816441908) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 7822284277342989189172) (lf 4362592315) (lf 4362592315)) (node (lf 9003074085041039229092) (lf 7305604284502109274124) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067233) (lf 8707709976285125509168) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 900812294652502150) (lf 3522871) (lf 1062977062656868440) (lf 900812294652502150)) (node (lf 90068884532267569981440010) (lf 9371720692151699734552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315628109) (lf 9371972933313251541088) (lf 7315628109) (lf 7315628109)) (node (lf 13503516619794991923246) (lf 9445471637450629873684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642887) (lf 3260781) (lf 14429642887) (lf 14429642887)) (node (lf 12953460911) (lf 7084360464600666636328) (lf 12953460911) (lf 12953460911)) (node (lf 48933972287513) (lf 135800424169504) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852564533) (lf 1062937480237760544) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282853150860) (lf 878297596123529256) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16711688377) (lf 8265006130714777223212) (lf 16711688377) (lf 16711688377)) (node (lf 1144036915530088606) (lf 1062977067421630568) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719085) (lf 8707709969688055742500) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95119098552453) (lf 1116999922857476160) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 9298167921729048674362) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 6936714439023520940044) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 108864268189756) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 15838576728) (lf 1335431)) (node (lf 11342766215) (lf 1008923970718318603) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 9150620994035402981440) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241481) (lf 129751768203276) (lf 15638241481) (lf 15638241481))) (node (node (lf 149536802701320) (lf 3342663) (lf 149536802701320) (lf 149536802701320)) (node (lf 59926403915789) (lf 9150485864056349065240) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 891811141637423112) (lf 14295916691) (lf 14295916691)) (node (lf 17248919785) (lf 8560280123490093989908) (lf 17248919785) (lf 17248919785))) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702859460773) (lf 9150485872852442087464) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 2023466) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 127554087092256) (lf 2023639) (lf 2023639))) (node (node (lf 4362346527) (lf 963877534184423468) (lf 4362346527) (lf 4362346527)) (node (lf 68723570860077) (lf 9150548925446248644652) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821469) (lf 9127149576) (lf 17248821469) (lf 17248821469)) (node (lf 115457138711701987074490430) (lf 11811553322) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 140753327095916) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 1117018065000661092) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 98530627489893313900199942) (lf 8486529204579442917448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764565946594) (lf 8191345237617185357836) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 99516071190675) (lf 3227993) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488437388) (lf 8486511163792654336024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120960574963860) (lf 846775145632071692) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007699) (lf 108861986488346) (lf 1007699) (lf 1007699))) (node (node (lf 14698373275) (lf 878288798956634136) (lf 14698373275) (lf 14698373275)) (node (lf 2023609) (lf 9150611973642008690728) (lf 2023609) (lf 2023609)) (node (lf 16980386013) (lf 13289021510) (lf 16980386013) (lf 16980386013)) (node (lf 8523833403) (lf 1153009474127724576) (lf 8523833403) (lf 8523833403))) (node (node (lf 15101075617) (lf 1135014320159031342) (lf 15101075617) (lf 15101075617)) (node (lf 106115557138605) (lf 9372080991117006307372) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971941) (lf 9445624753240890982408) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590881) (lf 17180917802) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4899151881) (lf 3178801) (lf 8781695123058330501190) (lf 4899151881)) (node (lf 6789194545579406164104) (lf 8412471985918548705304) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745549) (lf 9298185950421209350228) (lf 745549) (lf 745549)) (node (lf 139104127639781) (lf 84672327663636) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838675991) (lf 3514795) (lf 5838675991) (lf 5838675991)) (node (lf 3288719401) (lf 8264916056523206393896) (lf 3288719401) (lf 3288719401)) (node (lf 66526426882133) (lf 846775146571595802) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 8191093047033168429088) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 878294296917508126) (lf 12684894349) (lf 12684894349)) (node (lf 4362543145) (lf 9297969755648862617644) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424395685918) (lf 135802974306374) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 846766893926006820) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528894275589) (lf 1008913531397734458) (lf 55528894275589) (lf 55528894275589)) (node (lf 4228341807) (lf 9298023803242437673012) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611172) (lf 720652909012058124) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304224751809) (lf 122057602613296) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 352267) (lf 3522875) (lf 1153051255569743960) (lf 352267)) (node (lf 26941055131661) (lf 9297969744653746339864) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810637) (lf 9298276029010826690656) (lf 1810637) (lf 1810637)) (node (lf 16040943847) (lf 792714904183635988) (lf 16040943847) (lf 16040943847))) (node (node (lf 48930482233365) (lf 3211631) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953460905) (lf 7084387486198430908456) (lf 12953460905) (lf 12953460905)) (node (lf 66526963769369) (lf 1112516662047604768) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114389) (lf 792721501253402656) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551816850933027127318) (lf 900827139132686376) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9150449853405299277976) (lf 9298023798844391161900) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051105) (lf 1153051258992459884) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224522429) (lf 122056797306916) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905424130181) (lf 963880284506996808) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 9298059838636526469184) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500754985) (lf 792710503452721164) (lf 66527500754985) (lf 66527500754985)) (node (lf 3383707) (lf 127555966140476) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p35358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe321c5c3090715135638f843109a920b641680b7123e205a8f9c401075547c628c91ef8e3e1352432c88910c9479e00a91e6a3db0dd403751eb84a6046c03751e9803e082a8f3c01f040d47964018062a3c703a48ce4819804211ca401c803124220628f0c21d05a5477e2b791dd8e3e03d426a481b921e206a8edc0331c2946f619d82d2917b245c45e51b7a36e15c4046849d23794766024808ea2f7012401c8072907b222441e48b38e3e45ea3ffc7ff1165475e05180b4a3ab11fc2d08498a3a71e942b951d18d0611ca8e7c7470715473621986e295fb0e0c1d54851960a0e5457e480180c6200442851cb86ea10828e4c3ab10a2247c44051c78afa14b28e2c11b06a5470e08b8070a38323dc1d58883920a220a406c889101946fe428891f10bd218643088c5924223128dec05109a946ee47b88c90a5946e6024808ca36f1c7c38d8576a36b11ac8d9c71f0e3615ba8d8c3430dbe17b2419c90510651dbe3b7877b0dc546be2df8f7aa35b00f403751ab8ca646a647c88caa34f11a48d2c30d061600a285cd0b90ca5468e8cd8092a3431a243f5486391b2218a8cfd0ad088d4676039807106f2048a8cdc185030e0d4a2f2c2170bc9430623d80332182020a47cc8d911f146662388570a32f1a04239519581e2134a895c71b07ea44aa3d5c71b0f55464e18380cb06de0c921c4c3090711200648f8800915b22b4233438987e60e22399c7190e65131e38c84c6a2b31c6431390f68e6f1c6439b492da2b224b247ac92111e9433638c90cca32344b418a518f86fa43328c6c629230d462e1f787d9084d0e1e1828386a31324bc49651878e320dec39851858692109a8c1c1bf084946060de849700e145fe099917da1762012263c62d098d45ee24e84d491232244449892a90d7245c435517981660c5243cc92f10f145de3109138a2eb18648b9510f876e443a8b9c2210bdd45c64468406a2df44ec18a51258e320dec892516d8e36158c3d5834909b145ae38c86250e6145a638c9124a2cf1c0c3318788a2cb0fb4213513d8e220d7489e51638e320dec37d86290e614586314890ca2bf1b643c651418e06450245dc37307de0bfc2114871a2b222ea3fec7fd10e10c561818314a2bb1c6c3a087a6a2b7249c4595159925e24428a4c3670e224522426c90b1099455e184874d07214556334878ea2a7223c48ac917122944fe1d0913ea2a31c0c3c6514f821a45363fd891a86530c1c194514b8e821e2a8a4c2410e52451e426890b12314516183836b0649450e33482baa283198c3c5513f86ce1c4418186ed03aa44f63948313227721a448951398e06198c2ea91378dae1e2289ac7070f1944ce3fe8890a26316b42ea4827922e209a897c05d0219243638c870106e21cc23ffc92710491b0e3ff890d0d8544b64468869924e21a2895c74d0f5521ce3ff88730669212e48b884a91d324bc474512984521a1c2f85127904e245c44751258df61cc2414c6db06a51fee3fd8828a2471d1c3c4512186121c6c3a686e286470c1c1914327860e0c9a88fcfe30eb63f7288ed11d1f4a0a7c6ff511d850a0a1c7084f9d85423e7288dc73d070b0c141c24f5d9ee237d41468f5ca23311ec14686350ca5445e49788baa22b1d043d4511394e613c4535511181da0492116c1c904592076482881c8f2712742614321860e0c823c7c7930d8e1e3a887c3090e8e0e3a886c7190dfa43b2884c3090711430e38c910896631c143c84b1396262c242788b0c8bbf0f6420783352186222a2ecc719166116ce38e82250b6617b2214cb131616137c58441298bb21b242ef412182520cf4090442588520ce4212510b962e2c343dc8b12a2130dec37f8734a20f2e742728ba2a20b1c242ea510396ee1eec5d5510186f2099a87fc041216d23c6093815902491fde3fb88f0a1fb0ac42448041010d43ee1b9826721f30d1c21150f786ee1cda87acb370e3229748748b36888f10bc22350f38e32131e1bd8736897f12fc36584c6a1e31b1c36c84bca1df0a940434269844217c2131c263067609a2876c37b0e692b1e5638acb0c9229ca873d0e7155a2adc26d8ac0a1d7034426150e986fa1cda598c37d0e692cae8748b31166e136c59550e9a1d22cbc26f8b26a1d313942788b24a1cf439455984df154d439627284f11549438e11485ad0bd9438637e872ea1bf201c4908860a1bb0234047807300e203d41fb8379215909c603f8270a1b7247c42850d98a5a435e40488c9920a232286ac7030dc521663fb8858a1a718e423948539242214a868c51d08e5433e31b82c304e1433637d8732a197096c03950c986f2098244ac91f1129431e00f801900e5431619a8867218724bc43950c190161fdc47c8650a17f093c03950af87f61d0485750bd822a0d4a85dc91f105942e647c88d9101542de24180869083243c42050b5865e0ccc20548dd91be2372859c3d7060a09ac1cb8384a163126c26650af8e36159c3e887aa819302f40648028a15b1c74110835283ff0fd43a6838c83df07bc0ff8028a1570de407684d5024a013c0368446a1530dd40dd8122a14f0f6c0d1840ea14b08a42f950a3844217b2850c357060607741d08312a13f03b4269509d8e2a1c5c6384bc187ae0f645e0509b80ae112284cc357072a10222f2c5a90bc907de0f581f7005129f61ab836114f9) (ReplayFast.packedGroup 6 0x4b86932855aa5bf0b0c96551f58e8e47d2965c07d0c6a22b441b885b25954b7691292db8326023296cc82f10a64b2e9658132a5af18d43f948a59132229296ac20306454b4e31a88a2a5a346e41fb91d8a59f06548dc52cd8c6a09c248fc04f123d4b2e0068270a5931d6c2c58530a58f0d7439252c581464a32961c74d07ea1ea2960c19123714afe46c8762a57b0aac043444380b217b422152bb904222b295cc8c908cd4ade417925aa3c7478c03852b5913220c2957c049244a249495752b3831a063c49292b186a64abe08d9200a55b03d426b521584964852917c50d251a15fc85d922ea5574a8429552a98e06175a953c48f0fe54a6602492992539247e222891f088d4a96287817d0ab62344469882f113204cc004843ea44b0234912808ea5470dbc19252a19042233294fc3f107150b3e16782d106a54a760249098a537064c0ca8352a5330234047811b022648961fb9224a52f00f402490bea52b128c8f7529382f20232948c5110a894a3e19c8196a51b05f42878132a51718dc13850cf891a433a90cc18f243122d647188b4a5130fd43a6838aa50f007c106528580b20d4a941c0a3016d4a063198650a1a318e4868527f807a01ca93ec81b106149863809260a4f7132c9374c318bc630c293cc37304c149de0c491b8a4eb4874939d19b237149c62f08448a4df12342f1843ca4db18f431d86e2a4d722644635269899610fa933d2170dc618f4239526591462342931c6dd09a549861b88732a4bf147c371520d8f021dc490b920d0dc549761f88888a4b723442ad52598016110292bc049035e061c0c2892500dd49561fa874d0f5d494e2d685eca4a302340288352a49f1274269524d8d46176a136c26d026d492e2879249915a20dc09950bd823a42f291bc50b246d491e2ad924591aa226a921c0d50649127e24f80aea483013c038523f86a648f607780f3005148ee0518132a473071c13852378af614aa91ac04f005148ce31a81c724631fe445648ab9156231a915d22b04e148be461852aa45b487c037522b90b622b28fdc87b111924d60e4802890ff21fc49a51cf8066020a8bfc65308ca14b289ec5ad0bad43ae4838676a1cb42ec2868133001e1fca86ec0a3026d433e2f18440a1831104858c6772157241c44e5099807a093c037493b859a023a497c50f12090446088811906a5249e16680908bd317a42234925849209641a9492180aa023248fc04921b9245e0d591fa921f01ec860490b893a42aa482c03322fd23f6376913c8bcb1c542f248ef8e1a43aa472c4ff21c909be03f826e84eb01fc13a45e78e2a179a13bc07f04ed09ce03f827291bf01fc86744cd8e2e13323cec71721611c9e38887268e571c4439547258e221c92394c7110e511c4e389879c8f3f1c4c3cf479b8e261e6a098c07d026104de03e8136826b01f409a443d885a10f2220c42d088104ce03e813286270c0c189431786060c5a21fc42d087d224e1eb9098810701ec04148898612473a43fc89310fd213e449884e9057224c4154335922e0cd23fcc8890ff1221e444888690b7222442d48459112211241bc889106d208644488209147248445147ef92421fba45bc8df116d238e48588e4902b242c40a48a19216228223ec92708f923664938924919f249c471487b924e21ea42ec92f10b920e649788389183236449d488591b2221245fc90511811fc648787f0915f243c47748ab921e22fa44cc90f11311fce48f87f28fdb247c3f648a9923e23f2453c91f119d11f6457847c88cf22a423348a5914e119a451c8a508cd21d645584668fe7228c233433590ea0cd2009c7f300251fbe3f780128ff31fe400947f58fea004a3f8c7f100251fb63f68012a31f1c648c751598fce45628b9c71d22e545d638e9174a32b128c8ca51158e3644528b5c37b22d544a638e912891771f6445d50e18e32438287bc71921ed43b638c90eca1c71c7487142698e3a09a2224c42f0891110e2178442a13710bc84d47a78e361e9a53ec36314f90e461848390871f0c241c747af8e361eba3d4c71b0f51129e21884a68e6b1c6439a47318e321cc2397c7190e5d1eb638d87ac815f0c340574325860e0c922f7c71d0bdd429638e90a48be71c742f945eb8e3a17aa850c6f72141428e38e90a28bdb1c742f645f18e3a17c2222c42f088916de21985b6839b0c2c0e6509f8e3e427a268c71f09a1136638f84d889a71c7c26944d78e3e135a8d8c6d52361458e3ed9162a21b1894886509d8e224272914c6790aba240e48188d5920a23528bfc07b014645fc04152178a2a485a913c4cb08ce10fc4528921112d48961648352920f2364483522380f618d414690c0a4431e5c33c521f809601341a940798bc6182a03bc077002a01e2108c7610a59082610880190411487602982cf011d486e3818790a43306341a952178a261b8a32ad1a90ca9485612e8352a427216441a4877866a224c43b482f924220ba403c921100d48460fc8262a41f1d6c60c520d886211ca905cffb0eb640120ffc30903fd48264f889fb0f7227da903c74b0f5548163b0865296932d2459c87b91699480e22e8498a403012401d806ea3ff38d43918e48871b0c241f9838ca1d31c6487451fd87062fba8fdc1a7152a1ee454851f981221a242b951f78b1614b28e8c08d012200848e851f58612)) (q (ReplayFast.packedGroup 6 0x426624b844b087a36e434e903d0d6240fc357903716ae4264047931b002a007c0228053202617c4867848d113a241c3fb860f0c1608dc2dc8f83041a082c48682fd183e3eec31b8674a133125c225843d1b721a7481e86af206e1ac45ab82c105e20b2c7dd86372162404c80f9099121a438439782090d923e0c9948237050a2b8a84cd03d213240fa858c48d21624e0a871cdb9207a40fc80f845d21d2426604a8f21097240c43d687970b02320221ec69d207a1ac481f86af206e2d5c6a98d55275a476416082f12742387c7dd863721c6112c22c901f20261c8c2468049237219dc47f890110a622644578441087a182c00584cb0b7209c4818828503263e0c912909906de0822871c6af206e1ac481f90e324ff1c8c80f50e396ae3eec8ec82f10d5e1a74358901f00ee4e8470f9037207a4eb487490e3188a2e2c8948285009e49fc7c150e3a742387c81b844d2026013c0398447007a438c7c18285175e181c5724c1f983e1ef463c53b38c6e3eea9d8c677275f216c48453ad8bc2178c80993a788b2013c2234b5796ae1abc81b93a71b724eae229901ea7530a147dd53a79aaa354c9d38f2104930bd412448038202407a031c063100602d25abcb5720521a7481e86b1207e1abc81b93a71e420bd4047931b01220624022901302f240c4867848d2346142c3cb889b11aa15725abc6af0d624e9c79082ff05f60bd49d48b5723aa4c6c22e4b57849e3e0c12c81611c3e168481f816302ba40041908e8d05360c445ab8b5516b6131c3e28b5ca753112c8ea53a785f60bd49d2d1d91b72025470f93a3811e005485b53a1807242da8d1c57d0d6240fa124c04904b209248d1539f80762414746539d8ebe0eaa9cdc85904e94e661c18136a72f0db419045e980aa17a29cac0a7022603629bbc63726ed4e4e2e985cd0dc548a6046808f02f20b049145391836624829c7c35d062d21de3b0863321710f8618283e110ed4e3610b85e78b52179a923c44f248d43be24190eea48f011c2659247087d4e2e2bf850b271311dc1085387a176436c09a826f02f24bba9c2c04923c646e29c1c04708814e062cb8498a6ff0fac169537d81ea134a9bdc6c909894de630890e2a67b0604490519d89064cf261fc45900e21114076919c8f3b11ac24c46b9815a129a25cc189124112c625c86b909610cbe1ad8c3e821f03943ce4107821e0cbc083528586ba1c9a02bc05725094dde3cb8674a6eb247439451478476451c39453738b1a16047a644b3893612ca9b8d2fb062d45263029148a6df0154222536d81da47ba9b5c3490672049a9b4c015250d4d9e89d8316a6cb010c06c9363804608329b0c62b04c549ce36686c524e51fb602387ec8f0f1e1c3c285d4a6bf13e43758726a6bb159c8bec3fb0f593e9622391ee9ebf134c4724b6f85422dba708c0a3006604dc8be80829c0f0a2414a8f9d1f4937f654d8e109be70a7c1468f5e96c72d4c5b18b6f1bfa0a0c7034b6f85120a6c7b34b6396a60a7414582a11be52d4e5a98b7f16be0e545b74b5396a62d8c1ce8b5496a70e641d18b52a6b70a5c14082931ebd3e761468f9c986703446195359889e404232bc0eb01ce00a2327c64f08c2195a9abc687088d3dc62df8e1c9ed303c40144c338e1a0c9a617c2a1053e3da254dca9b1fae0a6c7b84a9b852a0a447bb44fd851e37f227dc0ef0051138e27184fb09fa2a6c2728a9e89fb13b42738c3889f7138c6178a9909fe30ca271c4e309fa2acc27d8ab689fb140427e8c6a89c7138c27484eb15814b1e2a6879ca1cf0b7410a85de98af0a6414982971bed314e37692c6924721e44914c518b7e3432472d0e711ca314427384e118ad314662984f318d5239627c88e509da31429aac47b1aa54d4e2868132a6a3143429652d380fe4b4a079c0f301d201c29a7c07100e60874864534d899615ec628534b80724af29a4c7970ab94d1e41a885904e54d1631b847b051a19e40419343901a242285cc47b2172020a9a0c50d24754cfe2569236a67b116424c533b906e233299cc80501054cde24584cb25494cd60c0808ca66706048dc53318c6a09d295ec48925794cbe024893aa65b085c2fd823ea657081c105861d121943b631690eca6531a1c412c2290bd9208e06f835b0212208c412911710d2133435c83148e8b00a48d2822306a5067606e819d02191d0e3a1874508e54c9e00a801f041d4c961689323830e0242990c2c304e54c7e3768728a63b1cfc1c3531b80aa023a98cc6f106c20e8c8bc53179e361d6c79053158f9e0fe43449114a29b1bac27c8109229a1c9a989c3dd08154c461ed840aa61f465c3d4530d8d8a1b4c261530b879e464a620c4f10e4d30fe0598108871b04ec1c6453d8cce14f43c74b1b987e2c7c58e85f7163530fe62086050bfe30fa620cc450bf63102984c3db260f1f041b1872722a6102a982c7410f55471e28591c6a607144423952e9885a4ba2306c60d0fee2272980c3fb0f5d4bfe3f988f30ca543be02090eea5fb46642b783fb0f514bee426886ca5f30fcc44452f78a1a14aa97ac467119214a2979c18901194bc636e863ea5df0b0404847ef838e1fba976c101016d4bae051850d2465211642288faa5d3433c31988a4a5cf14442b752e5838e0792971c50d1145492e051924aa5ab06242b950eb8e164b5243ad0eb10e9) (ReplayFast.packedGroup 6 0x1bb49e150ed8dfe43b29f0c6f3062922461b186e707321cf420588910ec54f7e31490f2a7bb1bb418953db8e0e0c8a9ecc29f050e380a9ebc50d12094f5627f92858dda4a129e9c6fb0e5d4f4639e8386a79f0fe43d653cd8f6e1cee39d8712a7970bf49e4c3c505754f1e1f88390a25b101c8968312a78b0f2c10653c3a2a64a129e0d1890f354bae01b92ea84df436c85d827304de11940068136a77f449c0834f8f850a0a347c753078dce4c1a9dec73f0e254eee1b6870b03fa0c9a9d9c73f0aa61c4a9d5c70127554eb61b88324a7570dc439a539986e21c0419151458e1a03548a251e3892e01ca8e2c28d235b11ec041517b885e10c49b64c7187ee01c403980f323c6046c10e835298731bfc2ec418b8f46062c2b94ab58cf6240c2ac443da1d243cc03b4269900636e421e8fe31aa635548d6903d22f6387c04c8f211872012404691d9266649dc8098179030a3b24818848d0a1e4e64746803b022e01bc9d5807104d2087481b91c523364eb480f84d711360dec26588d5156a156c27f8c70a733200c6dc843d1fc645ec70f80991e424ccc76492772062143c024808d02f248ec41890bb1132230c8e291d5205211e499f901ea38b10f47f1917b1c3e026479088031b7249dc8188c39202646b481e844b08b6407c93d9036a2f746b481e88031b7210f47f193a104f245ec0b0815902be051c8148e8d20023b240518fbb0a1a0e0c9cc9213234546f61108260a2f7200c6dc91ad087a476496891bd235a40f44018db9090645ec21e849908b640dc9d691d9187244a49688049238a4e7e1a682d2a38b407c79080391aa635541a9821d044601bc0918167019240a42c48a30a2f7200c6dc80391aa6355424b8049011a4764968917b00e203cc10e837906a546b634c903f0d2e40dc4018db9087a3f8c6a98d551872012490e808d23b2404c0bc82d11f76471470f809904fe3c8493b90bd030a40c40d9939f203e135c391858109962e6c63582b9098e46b29cfc8031b7249dc81893331d92143c024849900e211d49cf51c5900636e48ec82d10092023490e843d1aa6355401c93a127664eec24b938501e6471403853bb887a1a644018db9274235546a991d905a24ecc9da8fe3207e3c8420284830072012434b90370932407c2c68723182e4ee626390e900dd4ed61e28424a76700e490e804924ea42f40af806f04a60ada3e4c4010ebe1f229d5c0710c5601ba87ac1c711bd200e21e8fe3100643d23c2c7850dc54e76288939ca74b0154014425586320954103539d8b2e15ca401c43d1fc6200c623527f80820ab40434803887a3f8c0b08159028e057c81488031d1a3b2480080410a1a028c241808704f249fc7dd53218a1a0e0c9cc800d270d1a3e237868ea4ff0e0c9cc883510b222148d1903d23d21a6481f51e988024e728d1c6372641200e21e8fe31006311a478c055124211140bc84c90ab5200e8148803087a3f8c7c1823300b6120c24c81591d1a12fc80f8101095a23c42278453202640dc02a8921088e06dc30c8a5891e32a5c58c837911e20d3412f4af98b361262401c803087a3f8c57c90f5812e387a57cc43d1fc62be4623c09b1e412be602d901f15f240fc355845d097240c42bd93b495f3161c9da4803887a016c9b08fe31f0608cc04d80971e42387c24b81591d1a200c52e8af902be400257cc39306222be4622c36f0641200e0ac88031d1930e622c931b12420fdc02a843d1fc6354c6aa8445088e247c07a8687045200e41a98e1f188a01dc12e90a30dba134c0c48c38988b10f47f18d531aaa42f461cc0991e4130de31b81c7050a19dc9d78270982b013c0394c13809206bc0454503895a140a5fdc61f02512d5e166931a963b0a6c0414a9d84f20c0252bcfbb1c3e0a24800443d96ae1abc358869d206e10f46dc8c1518262a7417882cb27562c742cd8f2114ae025470f4a57a03e36e4790810321de42dc7c1803f046e048452b4b1da06e40fc80f8723207a40c43d687971646313402e90e915452a766098c15087a36e434e86b10d5e40dc5ab93ab153a0bf49d281bf1e412a769dc903d207e40dc21a85e3011e0244029935d0be22c745fd8c4900ba1edc3dd8a9d188e31141be91689827305421e8db90d3a40f4358903f0d5e40dc5ab8c3921ea404c228848d0bc64e0c44e89070fee30dc1808c132766183c33a82370f2a1e5c7c19031054a387c24c846b012a15cc0c48f20986f0b04894867b17f61ef461b50f5982a10f46dc869d207a1ac481f8499090611fc70f902900aa3eec31b80951e4212e4818848f0f2e468c28592289873305421e8db90d6240fc3579037093211fc814901f21ee114c39185871871438e00a91e8a133007c2d98446982b1ac481f86af206e49fc84c4c13a07a40dc80985e327062274483848d276619d43dc87bb161a305430285eb0b5a304a84cc497087a36e434e903d0d6240fc357903716ae42642f19013203e4eec17890f51c3e025479084b9059640c43d690e30f2e1604562805d167543d681b90ef21ea08dc7c153bb8d5e40dc34e903d2132178c9dcd31b2025426624b844b087a36e434e903d0d5e40dc3588b572132387c8778f83046e183c47688952706404c87a93b785e24c6a87ad0b721ea00fc7465383891a4e0a87ad03f203e040487a858d0b0e3c849dac1612051))) (q (q (ReplayFast.packedGroup 6 0x9d2a8bc75f238d54562658c6f8b021e5c63755139f1e3f22369c6d3097954461be8122aa1f498439986fd0419537618694dcaa1b0d4419f8122aa170c1c1858206982b116460a52e5846e4b92a84c4330b6211caa6bc30729ad541e44a8804aa0b1d7420183acaa0703a408f5501a54e4ce2a7fc6af1f0153f63ae94a4a9f7143c9155445854651128a3c367228d45c64349170a9f3243410652a3a31e2e9a653c70b254532966538ca506a553de319875b0c9953d60bc8130a9e318cca7854f3a4c20832a78c75d217153be429827097fb1edc3d98bfc863b0a8c18e54ed8996509aa75c38304de4ce2a74c5e10cf9539e2e885cb0dc547de3ad91f6a9cb00ec6385395a8c20154217803b234a31c602491d918e246e2948c47f0b2e4a4207cc0f909a21b2c24e939502b60c8aa67d4cf2671523e2c1948ea81f15fca0754e3870609ba93ac04928a249d2a34c51d28d153863ad90b8a8bb122ca2e54df8866072c01454dd860e0362a6dc2290be1536638185dca9af0dac1a953458f2e4d12a6ac29104fe3d9aa08c07d0a1e5042a69c055088e534698d82292831533e247945ca3470e0c8d154cda51215caa65c63310e953268d4864ea98f05e449054c5967201745614feb9fe63fac2f18ff4a987143497f54c1858618dc0e3922aa97f228c47f54bd8582512a96bc07f25ad52ee8ca8448a8a300f408e9450a973087413054b787d6108a8ebc0fd0622475aa5ac04724d14ffe31993fea96718cc24687f2a96318cc24688a2a95f0a5c3b092fea95b0fbc3d654ab8e9e0e3aa54c17d0a1e1572a2bc38328ad529e31a82810ca54a9e03f92a6a38310048e054a58c66194a8bfc2970ec245faa51c50b283952860c88920a73f0d249cf524b80fa492aa4fc3ed078a1082a4ec50d2455526e1d18934a68f4d1c0985499838a4b32a4bc30706160832a4ac1f506da0f2c190513ba2764e3aa3cc5e328f1524e183830b0d9a1b7c2ea820ca9230d1c0cb548984a6091c1a954838c6a51728f5d48323d65222a47c4cb28f952360059268822703a41a940f98226029c07c548b8c6a0a1c91c5489a86e065aa43c3f105a5520e01e80490326520a8f5c03d009247ac90c54798c6e51e2a42c023040d520e8f58352a9030a5c90254538322514c0a152ff8c664bfa8e0c2970eba47043294887910e23ea416c0fd258a028c416547f84fa0e0c8d1921328ad51f60be850f0ab551ee9c5876123554b86285857f25c1517603e945ca8871474a2154199242506498d5479858619daa3bc153032d51d6024803d234951ce024805508b951c6183830b041d51be85284570bd951b60bb944302e551ae86b8082a5b7014496d54698322024c00e8142a8cf014c912546585960242a31c0551242061491254618e3a1c7ca2fc055089142b616581870115247e035807689f7045c900425b80d64c6c16582c9124210bc024803b286e48048d2811b255e50ec38e844880d74c6c1658921265e012412d825909f601ac2238445236203d485644fb84b2096c98d82cb05922484217932f0092469448f943b08921c742d984faa517071c9455267890a499aa2ec50f0fe5516e104932728b30bd404752a78a1618dc9535445849a511296ec04925b9515e287817d026951560c8808ca8a70074046545184a601ba92fc52124bd513e02491c2a89b23248e345078e46141aa25c189012151262f190b0a88f006c0138206a88b0c6410454438152050a444c3e9111151063858322a87f1b1c36b85daa87b50ec2245251a3364942a1dc71f01ea0d4aa1cc13b07a54886247922089f70124492806b09f5079e42081e6a86f044c900543581d2048a18ec31d041121de1508876a1cf0d7c87352a589164a92872c07d21c946de49091b6a7e71bbc9f948918f822242923c48b248d4dde2479376a29b0da48a653098dce4c22485c71f1215432e22d90ca926b0d7449a53ed8dde4fb20c5c59d03154d662299358a58f136c9634e078726381a617c299185d3e7614c8f9c9be70a846f94c418dd6310247ec30311f9507e244941e8a9f136c2a7539580764e529eec35d27b94f361ee93cca77b0f8c9de538d8bf64e329c7c6ed271d14f63f0853ca63f0d7498f531d87c64c72a19c479239d17962fd85e4a86306541fc8092a28b0f048a247dd8fba463a619c36f18654c2e383930aa85f03b445951958e3e46528b5c6fd22d550b647f8678a85718dc13a5429885e11ca85fc04f08b242faa13c50b0ab550963198676a69315f49a454238e161752a10c45923a9004e40e8012a83f0acc043541d8b06132c245855aa38700ec8e150bf807a42faa0dd1b923b250661fb82d2a82f173c105541586fa1ccaa09c187242930fe01c804f187d50462478874a81f142c296540d88e6473621891cca8170114949540981fa4a0aa03c6ff0e5d5016216850b09161fcaa01c45125d150060db8070a7ff142c95353fd88a2433a43fc3bb24b91e6e1f1873f070a21fc3cd4935a7ba44ec6294059885e016449a5269891649a29fdc0ed02454fe63468472a7ef1cf43b253eb8dee0e6c9f553e98dde4fa22a7c54f021d4fd638680d125454fce1d286490ec54fc6374860527df0d9c39253ed874e4fae0ee8312a7d3192439e839f0ec54d7e1b4935ea7cf017408353b387c64eca9f2c19f26214f8e3738726a787) (ReplayFast.packedGroup 6 0x3a143548033203e4714146891e85db10d499785f523b20b242f8806b237205e42f1929724f6226c46a825b0d62125c23e8f2481f3151c21a808100d6093c3578d4f23b246e416082c9059647ac74586a9006640dc3588b6280d74cbc03580f91ab109263fb860e81f301aca308d4123b2347c35782c11a1e3544aac953f198501ae99782491aae092407c82ed265e4054710806b00723052176c0f904924cbc7c29015006a4c6c7de82c10d520a1481e847b2916436c99c42598a1e4adc91d41e7a866435c99f40f984924cbc0f38e8f01f24cbc7918c13206600ec12c8c711d96112c99b902083cf4cbc1248f8505da38849978fbd038e4d2c81e8287007200dc02491d92742432c16082a92072522c80185bf10aa0c440f342eda65e09247c291d923720b040bc8fbd050a0bb47919277266640cc765850f125e48ec230953085db4cbc176847b0d5240f2176d32f23b23ef414291b902f20b0401b80831016201442c88a7247211944828ecb20424b04a0e903284934cbc12482ed1a7e4e9c35791b085db012468686df06864cbc21a842d091a17cc492803b234a469c8ec8d1d058201fc31b81c705da33040b3934b010e351c6a9814d04f211dca4e8ce085db00ec68686df0d9a0c1c14290cb1a9e176c2f189a513a228f417681db1311249666a8d0d23b22494a9f8cc0924b476468e91b902f20b0421a86db06821b841a2932f050a4a2c42b885911aa202ca198d470d62356c3d48d4323de096c6a5859725cd096e24687970b02132c2af4259a3b246e416492b281f3304c01d825b009242b427d892504b2495c07c4c13a5b64b7419c92ae963b00d458e4811a1d231e223ec58308f9092612491d90f0b0b24165954088fb132c634424980921e14856847d00720924609806e88fb01243c290ad24ee47648dc933305820b240bc8185217a249403b845908fa403c7bc8e831c2a3afc7d881c7050a143c91d8637242609c223ec78523b246e493b86af02f20b04999805b05aa533c61b8e1d1b9e37e47018e171c36375493d8897013e20bc42988112682522c23e4c37891a11ec9ec85e32a8e30dcaab8e78a99f12342168785266649dc35794cf1c3a380c70b8e1b2a763752a67c48d085a47641608785266649dc03d94cf1cf239d47448e5f0c6e071c14294faa99f01ec246842d0f0a47648dc817905824ccc93b94cf2aae18dcaac8f7b1efe540475655598bc6123461b55579f663edc7599555a4f6143c95a923aa99f1e14aa186af299e3e02aa9d21321b954ee03f86372a03143c452927aa99f49dc8178fb90c6e0a14a678ec7029654048134785aa761e12aa8c5af0c7e1b1c2eb554d8d52387aaa3c6a91f051e163c295078d5209a29ecc6a9206d4f5e64090e915894ec687288c2923f18dc405880510b2225448f534580de0ceca1a527b889a49ea9a1c63727624a2a538c4cb283a4914937491f84e2002c86747858f0a210e9ec95471bf11e163c282f523b11e16357932f23b246e4164878508b24e9c9b7891f0bda03b436e84d32582159424c847f02dd1e1635791d905824d0c99782c90be219040948785108601dc35882f1092e4d142df94f114e22e8ca0384f317294d167458f1f27ae03fc5374b639c3a40447dc903b205e12349a247859c2e40743c28e84908746e4a1a837d06de03a435791d905824d0c99782c90be205e416586410252210c5b18196a687550c3198f811bf23de423d848d0bc6020c9a1867696c71ac417894f116c64f5c2cb954ca9e316fca1b53d79e3e163481d4b639c3a3a2c8138ec708f64f5a421c6af16c646e4a1a837d06de0dd499791d9059217c4aa1864102524b04a78844b10863e046fc8f7f1ef211ec26580832a0e49ba421d54b286a0df40bc864102520bc424b8157108616fc7bb48438c6638748088f1f205e409c03d847b108553c631982f128721d5485c8e1d2aa23852421c42d091a210a5b1d32f0d6205b4a788b63237153c6aa18df91ee653c47c34b63a86a0dbc1ba8b6302ed54964c981db13453dc636c878a96c7145c32082bd2a8604a4319813b1ee22d8c7ff8e810f0a384a7b8c6410eaa549485c8f71134555462268b1a8f0b16fc3c24c13a17a0b24609554f806e02d2aa6cb5b15be076c5d140b5862202d2aa5c0ed09ad50ae0e3942aaa930a7caa3c28d1ec15516aa2829b05123d82aa2cf73050a3e9aaa1d5431b9e00dc6fc5543806a00cc73a554185ea4ac2a9fc2f1274154f62c184cb19b7125c6344cd999b633641a9553ba7420bc48ec553982e2165c0cb4e098c6a3822a9bc7970b0248a2657ccb1195e0d4a65dccbb19720d4aa9ac03d2a1554ce41788d10ab9210e26592e0903b20744215531a42648e2a1bcbad15c217fc5d753378b064cda5b5c38316d5457e365915ea56350dc9584d039a460a146894d019a02340c1a9552f920e19d2a96c1db0c0a23f2a95c0e9032d54a60a18149071530ae2658c2aaa4f15942694785853e18cc48747758eea1e12414c6cf105154962a1874308e61e2ca91c6c90c7d2dbe6f98b6eaa43142c4825107879603627bbd107175d2dbe5b78fad050a3dda550c05d1541141e2c38506848b09341228352aa3f125c472551d809e1164222551b869a0cec09142278e8a089c1a95519809e11648e14275a852117209bc4f909e62e9a006c137001a)) (q (ReplayFast.packedGroup 6 0x9ec87a42a5a1fa0a92978c3e325e14abe01d92aea52b11fc9c040f181e24a52914c48f245148ce03f9232a33f015c8cf522b80fe48aa55ac48f1569018e0178062a5d3123497455378c6e229448f48af923e178c457889caa6b1d242395533a6ba54be9e78090a96b113ca5a4c15a74e00e430c8c14aa43123ca9b550188fe09c49c04c31889a30c2281c57b0a0552ce90e932524a13f5e2cc8ffc8cef18cc24786768c1b113c3064fad885a52ca7cecf9d1f5a09fc7eb41e585260792a7ec5e3058642c2a7dc40520094dee36e937aa6f31a1c9bc52a98cc64aa2a6ac6c70f55533e14c94d4a8030c1c1b6919aa78b46e40249400a43f125402550d9a1b250ca855d0ab242b178c319848d0ced476e88287090dba12f289bce7d095a3f727d0c04900e53e3e9e2820a985f1a241fc87a8809730bc0254f6386b24bea617c1af23712a6e38191370bb91b4e6178a9a89c74a1c169404b8926485403b821d2982012c12e862924ee46e40c284d709c635146a183528097124ca27804a88d71b4c8ed94888097124c90a94c108d6012c19e927709ad2e1e70c84ad1b9d012e38f807724d200f4038804b243e1b848f7446b892601dca7d869927be138c23586890ade485489482f5090211fc2418475266646e4024817900e200f415c8b87299e3e3c7d082911ec553eea60849300ee537617a91e0a99f385c74290192036548476054c187d60fdc0e154b98f661ee460c549d85e60dcca5b5215a74e08a438e8459009e111493b91b9250e061426986dd0dc242f403b92152651526e14f82991ed52e1e0948e1d175a2e1ca0ec2691c1a0a4c6fc4bad84d216fc6fc4b87975a2e1c2fe8baea4d30bd4a5c5263a6de01542238921011e03d493193288d171a2c1148cd4a48b49a4922941ca93351540c891eb00a6521c04854818c6611dca4054538dfe1cd2a28c3d10f1d500e0c88572a7fb00e4a0f53d9924212642b2936e89ab165c28892db23b21a24341856f09aa4c0a1d4c47926a109be1c1826f11020ea29bac27b29810f8606e850107c24dd2112c22500514e963e0949aa707066c98852fb86264bec11f53778c2a1cbc39b86c9067617b299cc61d21c14cde99b829505223dca99bcfd505363daa369c6c50da54cbe2568ffa893f15f42c08e3281d703a4075808c818b03bc09c80c5093d4a1e04783f7011901d601e928700e94bc639f83848947128c07880ae90b71bfc399400d906e216c00642778bc609da975c055088d4b9e185830700820ac410352dd9a6609fc69052b786160c3421793a4a56718e42429302a55f045ca6e52a784f632ea94ed29d1a120a1468c529d852209fc6835299850232ea94bcccd04fe348a033c2351a41019603380650051496633685dca4af0a3c13d8d1a854b1b7c366830b060e0a9402092570baa083a92bc2a50082495a909c0392425495e128950aa46b093ca9a521386160c342179234a3d71474a2951db8d9a1b8425e51a78de64fda23ec47d1bf142fe0038082a15b11ec15094fc9f0b134c670c6d925e119362dc864c99ab16c42f64c37aa5e22723fbc1c701461fda609c19101212d8e9448576924b14740c88570923f011c9fe490f82fa4b1428795328a630c4414e875d0a6122be4839376910f123426594b50f2e226c46a855890a71fc442a942a8fef004caa747858322510a307c047091a500a306c42d0a162294a5a460b8bc6114411b85bf0c1a4e0a298d505110e193a23ec29d1c25118623b807f25d50bb61b3823a85931d8429842718d5e11720e2d2a71186503a07cc43526b211346db406ba65e03e46ac82712a0e03e4035929d049e00f49978d571f7a47648dc90ef05821e14a1a8e211d1e0dbc23d828d239e202c42c92cd038a0bc410342778c66123433b88ff1202214c44c9259259903e607c82770d52355213bc0f91a3e18dca308d41091a01ac94b844b23b243bc35782c11986354414685e3123e19dc47f91c510a6001496640f981f209c6138806b253a04540249451244909c6035824f007a1abc15340f981f201ac13890ef1bc909c607c827100d643bcaa6427181f201ac13b8271217e43bc70a427780d647648778cc10f0909c6246863301f201ac94b844b0d5e09c48ec91b921de117c16081791c3a373c70b8a710bc6386c33b92c111fe3754417923a84e31234216863300d64a5c225824f007a4a748ec91b921de0b04a1a8e1d1c06385c1ba836f0bc601fc33b887511fe2404429889924f6433c70d800b25824b3413b8dd504f20a2c1c0850d040e082470983d31c32072c3c340f981f20204035824f007a4a748ec91b9217e0b0416482cb01d234fc7d891eb06a63a0c354836f23b6404c8e2828d2446202c2dc88592932083207cc0f908f6541a07cc0f900d6093c01e82ed0bea09c4153d50b054e524a138c06b253a46e407491d9058201242f1848d252e112c1279299244a1aa41b782690c6609c433b8fb31d0a23fc1468807239d09c62f1848d0c6619dc47f8901100e214c44c88af219e002c1388279051a082435885b91f7e1c8c3054271a39e09c473c42ed80d6093c8ec91b90d5e0b0416482cb1a9e40bc7dc91eb25364b0431b8e8b0d523b1c0199037051a53ac7ff94450b72243a07cc547086a01ac94b844b049e4a74aa580f923b246e416082c905960bb46a18fb323d6) (q (ReplayFast.packedGroup 6 0x325e34b8e0f066e0d0c16a82671f463dbc97386cd0e620d041a28cf5195a329464b85bf19422cfa67ac6411ede0b5434b86db0d9a0d0419b8309060e026c6a78cf50f16108c68582b716a5342e3208d0b0b7e0adc5704cf58d2e0cdc36687311ab63dbc6288b3f0e46057c67a52e7a9ee0d0c1a08337068a329411a8c9699431c8c6504fa385aa0cdc1a182671f46493636f86cd25ce176a7d1c6cd0dbe17527b7c041292d383e34e8d289b4f15b41fd80f50f561b6426c4d859b4e36147074f659eca3e7c1468e0c9ecb0a0414c8e029c0b116c0944dfba49a17726f5c3eb05ee109a1efc36709ea1824394438584d60f7c1c24285850a37ec707827b1c090a16142829104fe3d92142cf6f050a3e8a045c3ed07d6022a6d3c0811b0a3c0404a8da69b1f093cacb46c19232244c471915b0b8e1b042574d859b1e026c04c8d849b1f37ac04b8d8ea99f3c6c04c8e18a83b16fc7f04d358f7e1ed45de4cff88da00a2665cd3519fe02646654e01a83a533c700554daa9a109aacbc03d21c601caacac2d30121519e1a79466ab2711a4237866eab2304ac98e43e78aa60f9c39d4595923623742ca408b8092022a30cc1f50c320982ac7c05b024d56361b38215047d562e574860517655626293906eab0f17d42f78b1aab0b145c2a2558389e21efc83754eb851253aaabbc3ed032d02fe1b780bf2aed56060e4820a8aaf08548a3447d84d237cc23e410f8aae043a905d58124164002ac0c75f0eba40a2abfc28905423eeaabec70b2325322e3dc87bf191542a606590a8aaf7384c1458e02aaf31ecc59d4b1ba8562c6aabbc3250d9602baa55c0cb188950aea1585f90c0e180c5a1542ba85617f43008b3ea8572cf43048c8499132b7c3028ba6990f322464387b518e94ede1f4838aa6af014c04652c988ee11ec70c4ecfa5d236ba10fc21f1d9d3b261ec8ec8a57f00bc25692eca38f2094224519988ee4b2284bc68905a51a36238857723321a341fc85990f5142362cc86b2a113161c3ad83a89fe71d6c8e34fd380aa4d5c98d4fcf8d4a40027cec5970a220624a25939d236e4c549484f9383ea1da2768c06d06f218ac17a82669d9f086c0144ec985b242cc8fd84089b931d243d34dc78622078a6e2c921011a014426b41e98dda314c95f891283c707a400281e29b3337147b78f9d1b3137166e38ff3046637126e3c235046e369a5eac5bf204d2b4e2d785d50d8e18fa32acad30caa2f543b0875d02ce43bc0358dc70d621a743578dc91f2a4244305908a9b8f2b4c32a8bd50ec21d7401f8167216e1ac4178931b20ad2f5601f92bd02ce053432a8ad317aa3b3c3af86b11da12f5601f92bd02ce195456990b717aa3e4c7648fcf04f20e0c0358dc70d3a4234a1588551132247c35790889f9f0e0c13c875f0a1a425c09a883510b250ac7e74ec997aa09e47e98ec9212f05e417880909fa714349db90529d933e4c1c18135106a2164a158ec90ebe3f3e358869d212d3e4e8778f930ebe1ac47cc4ec98d3a42325eacfcf0ebe1ac47e94ad3807e4af40b290010caa059c7fd875b2ae119560b286af15a63ffc87781650caa2b4c01f92bd200216fc7b94ad3a1de00fc95e8165029a1abc32a8bd515a646bca5585bf1f760e0c7645575885e1172ab9c4770a1a01f430755659ffe52ae7dc83831d8d46be7b98ead07063d825fcd1af20392f56241814d02ca0e3a569c6550d5e00fc95e90ef02b22b4c582d5611e3d2b4e32a86af2aca00fc85b90ef05fa0bec5f88b05034a06ac5428bf70196125c5ea955b17e519563579565007e05340b292bd21de52ac32a812917f244241c483e915a51956a5586af2aca00fc85b8279029a059c0b292bd0caa55cc76183831f6955ce877812904f255cc35882fd1d9a100c60e55738a1a0e0c7dd84770c9e23dc46491f70d623efa32ad0011f4e3af47fd86350a1a11dc32a847723ee55c63589004aadf2fa41ca8c18aadb1594956556b8dba1b5c29154ab8d5e00fc95e90ef025252aa972c03125c952aeab28483029a0594ab58bf9071f52ac884838f07e21d4440c556b82ca0564785814d02b23aa41c18eeaaad3162c2c6858520d12b4e60e819f15a5183631a848b0c19557e363955eaacf1b7436484bc95732b2c55784df1571559601f816702ca4af4358878e9033206404755638c0a5562ab0cf210b7e3b62aafc6d70bb9557680e93591b6d556e303955983b63e02aabc6b10d5e1cdaaa6c3470672097aa7ec63729f9552e00688faa81b003446647718ee2196c3c0940caa8f115c8ea55418d421172a9fc48315f154ee25c857183124b6ca25859b2a7647bc2b8553b8db2146461785728ae315c42ba851b185d248e39e876312460e1a8c8c60503b64e92755c21505be0184120476986da4f6a3b3c7670d6a1da2208cefb07063aaa206c61526510cae208832b081945be3e98c2ea23b0d5c8c8931297a30e9c1cf8bd09ebb1bb48b78c529c1710248a98c529c0344747ae4df7872e0e941d08bd496df40045b78df7050e380262bd00118ae1b4c7054249849222726c9cd9329ef08cc7cec2391f01364e6d682351b25381e7038f9ca9731eeca5c51a7873a469a9c1c3612705527e23b94f683cf11e40f3545d885a51729cac459272951be0d8949e905b00bc4165463845251ba9c0d46128c522461eb8890a1eb) (ReplayFast.packedGroup 6 0x18dc45790b1297a35d2428c39308d60a9c035885f0daa019c36f8343066e2f3c2f98bc50d5e1aa45e68d7704ca344c11b85e310a22b8c5a282fd15a92f3e1c9846b06120c1c98d82f705e22d4c5e6c6db0d9a1aa4358878a978b0a9c23586a91ac52bae36d86cd06120c1c1e981630f110a9e23586af1a9e11ac57582f1263634fc2358aeb05e2023c02283370d9a1ac439882fb05fa019c8d886d50c66190403586df091a178c15385d7163650ac24b90cf113a241c33a85e3178a16fc3058c85194232b25e2cd171a221c8c60f42a788d62bac178808f002a0bec1534aeb88d601ac57586410dbe1b342ea83370d9a11ac358873100ce46c40358343060e516c1328bc7178a35eca788d16978f2ebc5728b5d176a17ecaac4bc588d601ac1a18337060e516c13283410db6019c35887a9178a2ecc5b08ae92b1655625e2c46b00d60d0c19b830728b6099436686b10e62019c8d886d50c6619043cb87b30f722f1464d8bc71636125c6444bc79f02332401890b8978b0cdc36687310db650dc5d88ba31ae2165c3c44aff978a2f3c3dd8bcc95d711ac03386df0db61b341a18341066e46c464d8d4f0d521ac487785d51aa61ea43988d5b04ca3434a788b1b046e0bf415484970f161b8242fc6a919511b560338d5688d7019c1a0834319ea217c03386d51aca11ac3508d790d4a360419b86cd0e620d0436d87a9236234a41a18cab04ce08e42288aeb092e35b43918ae516962cdc33487b516912bae58d866515b5217e57f931a8dab0d04033834319de0d04033834319ea0cdc1a0846b0d4a325421386a10db6019c3d491b1090234a41a1826719224b9c42f844b1926021ca0f82d3178e19a436a8aea96230264588485f9a5211ac35083370686099c64892e706821a9464a84270d9a1cc403391b106120c1c42f8c9f0cca198c5718ae515b60f4c5a985fd1a75327e36f83432b0e33f404c8cc890bf11ac35083370d9a1a9439886df06864934ac3885f1af53256235806706860d0464a9595090206cc24c4c9580ce0d0c1a08cf52a8211aa42fc3410db6019c23586a50f521a846948d2110be3e02648cce5292d2f1e6928d7b1ace53f46564aff86860d0403382d28dc3442c5a487b70f821f0c640446b9a521b8457f8ccd178e11ac27dc097195111ae1a18341066e0d148dc8049266649dc0bc935519ce35d44978cd9238613ec957845b04c205742354bc78dc22bfc6668d2906860d0419b834501323402588c09b19212bfe1a0806706860b4c8ec86e11a5250640488179162232bc5e38c9515fe025c6514aff8682019c1a182d323b234a457f8c99812e326257fc50d0682019c1a182d323b234a46628cab15fe327a662c0971a51325603e8caf0682019c1a182d323b20cdc1a28c91199e331465d8cc7091a10b428692ff2a6e1d6c64a4caf88f611dc6634bc780ce34a4370834106860b4c8ec8091178e324e6498c91013632ca64accc90d563342649c097013232525e3c34306820cdc1a281811926025c6574b118dc20d04033834305a6024436d86df0c7e11fc40c83410a2e0d14288819702f20c2418381630a7205740d882bb16a632fc7fe8cdf19a62bde23d892e8dc3019c36f86db06860d041a2848319fe0b4c31f8091103204f457b86e102c233b2370c34100ce0d0c1698091027a14240bc94191a521b6c3708523031233745e38cab1926328c64c8b11193d33766748d0519f233cc5888cdc978f026c6944b1188ee2bfe216848d25bd2bde1a0806706860b4c047801501220cdc241808728de1b6c36f863f103204f42848179283234a467f86cd068a32a46be8ce71a46358c1618637091a4b6444b88ff123e19e46bb86ab1afe48846ba81890a2215846808789093252e42028627178d2bae184830715d62bfc5888af7162e2c54339839d1a7933fe1a1834119e9322e3d989fa990f322c6434cf585a64762677c01505a6023a676c511032d3396332950a994b213c48e93ee97872f0c2fe8bc6992f01041569470969f120c93f4af58cd21ecc4fc48eb8b5223ac46785c695e743d48df82ea95e3073c15b4ad586120c1c57b839d15fd2146184830710a20c24183839907462bd242fc06706860d0416190f505a62b5457990db0cd2217c57887b705d51b56200840519d9019e34a8d530d2e325c36a869d0d32019c34a8d1d169e0cdc36687310dbe476434386890baa3434185830d009200f467f9475274e1b841a291ef194a15bc24b8ce51a861c8c6ad4ce5947e29142fc8a06994b0d1437091ef1a86356c3918a271a96132c69f4b4f9a6635ec6648f8108f6026401e8049237251d467e92b7266a4bcc0bc842b1ac233946b88d6b0a1e122c2c084cb25a6496a033c6970d9a1a7434a86d50dbe073c2eb8ca50572019a3cdcb3f166a2d043dc879a80cf073c6288337068609845a78ae100ce3462628cc511a9d2d3e31a8b4f0ca20b0447990db2915329623d8cc0969f0cdc1a181cf04c22b845a782df1a511b5634a8d531c1e325c34b84830d32484c1a0834523721b540aa816109aa065a36ac6cd27420cdc16a946f0daa0d141a0830d007201248ec87450e621b6c3c48ca519de356c67a8d469a1717f451f4cf58eb610144fc4ca58d9a1b841a2815924ee06cc0d784c51ebe350a64bc6991c1e325c64d80971981325e64b86951aa5))))) (q (q (q (ReplayFast.packedGroup 6 0x341c1218849109e21a448e938f01fe1ca2683c10301fa44ec3944c9386ea472c21383931925341617b8ed4866308545e5832d066246442038c4f072a0e845fa887f171d340e1968331081e454c9f84d018c2a103436485d899ff084c10a8113179533f61ab93ab17c133e65fa887f179533d61f28ad099e70d7c2d481db0dee0c4c43688e30b8d33bea9a930e99db0d6c9f04ce98dee076c97d4ce789fe1ca2672c71d04520d4a66fc7c30f8a0ba46278c4d22c62c8a35bd02917aa3df22e4c29104f6380a2e2c5c50d6e172266ecbad1c3933668ec821d2835334e13c93a11c0103ce1a680f3007a0982668c92f1d0d333e059911c997332ec65c4ccd812a3aa2664c21d0225331e0c294128097126402591d898d3178c6344cc5a15649ea660c6a91fa908ae2f891290456023a65fc6330f2e123c61bc5e3186e247a65ecc8119061f0460d4cbb99762dfc3d98b7c99771eec3db8bba99732efc5c087c1177932de1b583730419194631a82870ca132ce234801b010d32be65582af2b2532b61ae8f5c8ed71dac3bb91cc99170ac49cc9289191627da655c7730f064732654c7070649328e1a3833904cd32862b4937c993f1ba48a44c99842a0b7411d4c9787b24c1a64ac50b091e4bd2649c7b11269324605192be99130bc40474c8588ee1d6ca648ff2849f093c6c790c700ee55f410347d58faa1ea2628c21d04bd307e38692428a3314642394bed84fe3baa5f5d287032d2f9ea5a926b246d2f3e2f182c32685237e9d788de979b195c0914bc78c6a0a2c9024bc5920e48825d2d3d924c521c618183db218a2cf2087c6eb09be043c438872697131cf41c3934127ed2d0e1bb8730967f0fdc91f411387ee044a59ec6f307460c4a588c49b016612d257dc6ff28292bbe06f810c95db0c1c85483bf069a0d44622811123952bae38093ac871304ec1c44ad58e020dc419340f781ee3da2443c62d2755042e06f84e10215217e37f879290a31bdc0ed9371047d1e6e1de91f489f7160427d46d580fe18dc24688ac89f7113c443446b8a164912185c797121d0a9e1a1833704ce524a144c1b90119019e144830b08d634dc1538d3300ce09e427d8d091a320a341458cbd1faa010464b86212a1513ee185828908d634dc03382871a3111ae14482a706161a84699430b854e019c235830b04f61a84690430b88d60c2c15386a11f0111ae185806708d60a4c1408d0688d711ac18582a70512019c13c86db0d9a0d0419b8309060e35dc6898ccd0d560a3c800816b02be1e2421383d288d70c2c144929d00cd0c2e18590fd0d420a9c144806725ba3322185c44700ce0c2c14c84fa8617111c235806704f20d0c1a0833706160d14183879b0c421b54107479b80ce09e41a18341066e0c2c1a28307040e1b560209299199911ae144806704f20d0c19b826710a1111e0338279007a542c12b82a70512019c13c92dd27423322153c28906860d04223869505a6476403382a708d609fc64c446b851234a2223c2a70512019c2238d37051a3462223c2a70102019c14c9296854f17d41a18341066e0d14153844708d632ec033828904f20d0c19b93a104ce2144686446b8daa0a24033827906860cdc1408cbd08d6342236ac28900ce09e41a183371a263334235c8512742099a223c2a708d6111c68390fd197111ae1448cbd21fa3422223c2a7198217d419b86cd0d4a1cc41a086950512019c13c834305a64e8413390fd1a2a345c97382c315de1c8c68842a7854e0a2403392571a4e0a0c68c42a7888e057c15344478512019c1a18341066e0d149538cbc854f0a9c1a086950512019c13c834305a612040478447002a021c6594447854e1a5414483430682019c13c82d3090247640478015010e2c4465e42a78512019c1538d3704f6348a153c28900ce0a1c1498d188513019c35486d505120a9c666828719710a9e03386a90512073c14f8d0285131b5419b86b106821aa4033827906860d141538d13199a48d46548d230512400422380951a010a9e35886a90db61b341538789054e1b5435486af00ce09e4235885105ea11fc29c86a90d3a1b6c36f863f10310a9e36a86a90d5e019c13c8309060e1e6c42882ff07a6217c14682a690bf32e41508d1a90a31b7c36683070baa08223cdc6d508d6019a36ad0ef1a1a541c3578067050e3484357806704f243bca838c510d521b3436f85d706860cdc9d082650d621cc41a086db0d3a1ea48d883071636125c36a823703aa32b45f68be70f722faa36ac0672a0e0a7414386af04f243bc62886a90d9a1b7c2eb8343066e4e8413286b10e620d0436d869d0f5246c416a8309060e2cfc5818afb167a2d0459a835d0f364bc41f186730f7221ec576888d05ee1024587446b996e0a34683444788362baa153c28b197d0a9609e819680cf0a9c23580670dbe1b6c3668341066e0c1c35786a90d6246c46bb8d7f0f521cc41528bc500aa4c6c22382f505e21754225885104122f1c2fb9436854b11ac35783370d9a1ac439883410db6019c3d482a5054e1aa48008d7f1aee46c4035885f0daa1b7c22885e310a20bf417d82a30bae344c58d8237092e442c5a387bb168521465c48bb9176a125c3dc8ba4854b11ac153806b10be1b541a18341066e0d145e78851178a0a9435786a90d6235dc6bf8ccd08a2178c04a8d011a46) (ReplayFast.packedGroup 6 0x31042728c2d186a1c1424e93d515460bec03281cf271e02c4261421b849e0b1c67c406586f21f141b18a0f24d209841318bcb069a0d3c1a3821b049e01948cf888f01e2245461a833189ca4a12079c4c1187a0bec17780671802066438c837b22c618a462787c31fce33f41988be107460cac447886b167a073c1308263069a0d1c07985d92186467c3658c2d1fb64db426d8c3489833004260835706c62f8429e8c4c89830bbc600819909822f841b681f5066a313c29e8c4d0b4630b417c87c126be247489982c7081e2fd41ed81fb15a1168e38683cb064514f63f291608983130437986ed189e458c62644c185f60bbc600819907ca313c1d184c10f621f942d1832b189a223c4358915062a02c429e85d7897e30b229ed35f05f113067f387c127be31321f2c7e10cd20f4429f878e878f1bdc1894335879a3e4a17cc1bd15450bbe60082e916460b845e582e7171e0be41778cdf187a1ec49ef8c4d0f82313c33485a128a10be61aa83c685df0be4447891510d630041708bcb05d22c8c1738b8f05aa0bbc5518335067a0db41bd8be1189a4f549af9285187a30b42768c35093a4e448f743358766087413081cf03ea2f8419a8b3d17ea21fc62743b38bea18a43108c4d18861ba439242ef85c22f2c1748b23043a0b9c5c782d506f20bbc5fa83e5066a2f840fa83b303b10cd61ca833487cb0de410e839307962f8419ac335189a458c3148c4f04c2073c59e43b3822e097a19acc5327ba17d40e7826085df0de4033821d07e20b4c17780eb24a20ecc414871917c20e446268c53266617d488042f998020b845e582e9164608741738b8f05aa066417c8379078e0b1c5fa83f1066a0bbc16943c786ae0d8c5f08c4d03ea18a4934433585ce0ee45c742f998020b845e582e9164608741738b8f05aa06645518361058e2fd41f882d307720bbe884838b0302051c3a882bb0cd64742163c3d708160e4c1ca839917c23e4c62741fb87720e220cecc3d189a30043e2819909fe0da43f5819d17c24f5448e913303f6102c19583d705ce2fd45c783bb25f1093e17083d9081d06763e283cf0e0e4be45fa83d7033a2f2c170840f111e222c48a887918821c9c61686b50dd203548598c430652080c5c7419d879e4be45fa83d7033a2c8c174840f111e24549f8872b188617fc9bc8c48833b0f3c7c982f5171e0b9c17c40f3987a1ec40cc8aa300b60d6c0798c4d09fe4f5448d891d0ff644cc0ce810d15a206c460090b503f70e4c17740f383f6530403b821d0e320dec3f381c300ce0bd431480f306a507ee61e87b103322a8c03b8bcb058e06c4600836105c20f64207888f10d624540fd8be127aa31348b18c01189e4c6431490c3185907ee60082e106da0cd41e78f9327b60be40fd824e866b1fac198c62927550be61e78f9325f23f545c7839717e90b1e61e87b103322a8c02d8ad103860b1c06e8be1228a1f9c6168c4d26be13c41b4914e85df06c4600839507462fd497c8c4e858f30f43d8819915460d6c02d8ad1038603743f38c4d09fe453c94241d983ea4e5a0e8c37305f2108a071c2fd084903860dd91ca80eb2e3c18783670e420b5403a82fd18020b1c2ff8c4901c2038c3e087c5189e074461e40e398862e3c17e8c01058e17d433280e30e0644c20e8cc430e062e3c3328a0f0fc20b12071cb8f05fa300462783a32ae10386390830f05aa01d46218367171e0bf460082f117960f6416385ff189216b42fa86650dda0c0c3888a0b141a0e4c15185d725521b2c3848c4f185a1f04620935f250a070461e8aa309be223c445888d186a21ac19a82ed11b2134c18983150aca07640e884ad15a24fdc07180e0858f310c5c786650dda283c39287b10f821f146278c3d0e060f44162c78b0a7a1d0a070c85d07ca21cc16382c501c2214a176c0db01d233d4439422586e60be421040cf89da0306260849d1869015e1ae8a0f250a310427f84e5185a2a8c61a93fb285e1c7c076849d019e030402b8353044a3e920e0c3d9081104465f081db189a1814374836705da044418981c110da2e3c4268c9917960bc41748fd485db31345f09191189e0e4c0e083d1171d0706626860517c2076c6798c4906ce1ba4189886d109a32645e58687045221a444682e300ea0bb4121833100b606646838aa326d60b4a03ac07518022f840ed8c4d0c0a1ba42dc8367045e0bbc1c981c085df01d46008be103b6313430286e90b720d9c117811103830c4c436884d19322f2c178820929fd04468c88c4f03b618141b3839507422fd45c7887f17963264427891d27e21ec43e28c3d0a7e455203acbe103b63134302836700ea2f2c10a823b1092213c434891d27ba4fc41c987b102220bf45c793eb27da2fd44448c4e82230e4c2128d131a1101d65f085b9045e044410482ef00e904461f581db189a18142dc822f1f0218bc03382f70e3a08a40888c931daa1ca4551411183b6344c55183750382044485e8c3d1eda44442728c3480eb0fac5f081db189a181403a8d1315460dd40e08d11187a0e4c1e389350f7e313a689c1db0c0a1ba41b3805d0486213c48e8ce7037e30f2688c1db0c0a0d9c21187b127e22464426824300ba34260dd8aa29a0b0dac1df842080eb313430285b9045e0bbc1f58be103b6324c55187291a0a01d402e8d8a8e53076c30286e906ce)) (q (ReplayFast.packedGroup 6 0x2b44363838c81a30e4c1b181fb07e22b441c580dd03361b1c06b40c7860e283c0de836f019652ac87581d9039e08040f88c431646195c9f88605023e246402d884d265a56346248bcb07e2339202bcc4d18020d8c02b8be1018e246442680d106de03b45c78107072643ac621930b189e0e645fa80cb23265254a5586c71646073c3028c99253e2f2a083c05717c2034498580ed171e313402b8be1180230f43e287eb07964012076c0d1189a015c5f080c7123a44cc48988d9122221e46008c3d0f8a0d8c076930b189e1fac3739005076a2fd41eb873d22361024140876281db0e949858c4e81a303445918c3d18022a8c0d48c4d09fe015c5f080c7123a44cc48d87fb0f8a0d8c174840f066644ba068cc3d18022a8c0d48c4d00ae2f84063891d2266246c3fd87c506da03440fa8b8f01da0b9c19540ed86c60e4c1d284c1189e2b4438380dd01af1d9c19240d180ae2f841b68c3d18022a8c0d48c4d09fe031c48e913312361fec3e28363019e0e4c190832327b61c3462787eb185a149cac1815d1e7d033e205832b216a0f6416a810d1796016c62840c7980230f43e28363141e310461680cf154613fc0d487270e561b9c37485f5189e310c0688b2327760db40fe80b1018e035c9ed821f07260994130805b05aa041c893832a81a30d8c39386e918861b9c627872b0bea1aec35a870d060e1c442ff8c490e3a4de42d68bcb25520f6416e90e70406103c06f8b8f111630d443c849d216619ac37140cf98020d8c61e87c5188230b4507836f18664fd406880ed16464fc41d98c43171e07cc1028657019e4fc4621839306c61c9c39586b50dce17fc6278c49076e4de45fa8ec9179503b660083630f8a310461680d12776310c374872709ca03060328c3480af31346008c3d0f8a0d8c4298057188230b202bcc4d187a30043e28853250a139461a88491546030402b830916460334032c37901da01940914309989a314c2fa86ed061e0d8c08885ff1886312438485ad26f22f2c0e0888f10d60c4c0e785da80af31346008c3d10922a8c3e28853250a139461a8c5301821bb41b1830910d222340d5805686130b542fa8a0f06260c540e7823501622c8c1bc91bd1215015e60080c10f8a0d8c2058c0107ae2fd418483d510922a8c3e282ef05d2015c1bc8b2290a7300461e891d2266313406087c510a606ac1954853989a0d8c060891d22661f140d5931108162b441eb8bf503f60b9c5c7484981821bb43e2836309fe4f540d489131236247443487fb22660c4c1959311081642d40e782d515a20f5c0868bf500b608cc0fd8b23171e098c8508621188503063e2836307260e841d18395171e313c5fa887f25f22f2c56881a3018224740ced133049d04962a08b3081834f546209285154630b427280cd0a821c1406040f3987a30040328b2306be0bbc0cc8125171e06745f08849189a04443e286ed18860cac447886b122a0c4c6208c53039e30b42fa85ff0e121994079484986fa06745f08c3d1802019459182ef03320be4195888f10d6168c309c7db231d168e600835f189e2cf40ed8c430dfa18742ec42f98f621f0c17c419d824a2e3c61e8c0100ca2c8c1af82ef03320674195888f122a0ecc62680cb07962baa1d9cc4127e230b462182031865049661e8c01024a06763d887c30f8a313c8c78c4c824b30040328b2306be0bbc0cc832b111e21ac425812517c2075485093dd0626310c62686e50bb217d4309823b042e3122092c0cb00ca3004591835f187a0bbc0cc832b111e24540928c4d0e02212c56a81cf0bb217d464c823b1796085c6808c48824b0dbc5918a0f18824fc46168c4318664fd406881f3040a195c06787270dce0f3c62740cf89ca049461a8073009e50ba032c2ef180206640328b8f076631340678c3d0b4606745f045a38f8a0d8c37683a10656223c435891521420c546208727188602c461684e50e121e4c61a419d8766313460080cf187a1f140328b8f0332067498580cb189e1fac9dd83a51886401432483b511222fd20cec3b3189a30040678c3d0f8a0d8c0328b8f05de066455181c309fe0674260832b200a223c1e7891527c6313a260c3a50b46313a067c3b3189a01945c782ef180206642608c43037a06cc5518ad1019e0e4c1d08397074a2f845fa8c4f06da1c1c1928145221d033e06e83db06c6101c447886b104e42845f0836d0ece033c9848c4f079e32a2067c4f9185a1c3429d80ce8ecf02c406a810909f230b2260cc01076631341b18065171e0bbc0cc84c10ece223c435884910a62f843768315016218840de81b315462b448bc8c2d0e1214ec9bd80cf26124aa46274853876631346008065171e13041778767111e21ac424836d2882056c9dd4849839e07f49ee8be08ecf066419587b10f82313c38185a106c60cac20387c107ae313c5fa8663224513061d284c1189d0ece1d987298fca4f7a335c74717e90ece03282ef0332458c1d945a3872e2fd429ec13b07e61e6a260c39307422f840fe8768876730f41bd8b8f1802313c3e183a50656223c446886b11b20ecc8868c4287670e943e190a127d219245f08bf50ece1c042938c2d076a490a17cd0cd189d086e98c82f881e744f4624406585de019c600819905f6130461e80f3189a0d8c3e28fe70fd60cd45f0821b111e21ac48a83b3250a) (ReplayFast.packedGroup 6 0x4eac86180d8843719a43ed878e840b1234860420186f233220f9c7410df61f343c541e98a9a462488b873b06664b1a0e0c3ed036210820d4c1d70c921bbc30293f11232244c47188d90b861af49f941a38e8e1e420cdc6fd0ba905fe88984f309fe2e5a093cddf05023782088c9bf0f8226f2086c7c10f762d32085c7cf2229042628e9402820f3fc40358dc0820b0fb41f5809081e70d94374860519cd039624d810b0ffe12d2067c1a70219030637387bf0e4d02961f582f3084d01d637287010dfa2f84621830300ea0df40528c01019e2c8c1ac81db018243a42fa861518921c5410b81bb1bd62f2c07280b102460484176805b108e4cb2072c1db06b20c0c18b885110ce016c1768126819f4f7c060c0a50fce3002052c6fd18861c045f086fb189e0d5c0528b3d03b603cc59140a580ea029487480cf10ce23a40608ad100ea029487486fb189e1c045f083570dfa310c36581db0c2a312438a938d042e10d4438936d01ca30d2079c075014a031e31490e8818301d405290e90bea1bec627870117c20e8c1ab83fd06fa1bf462186cd0e3203a40609435024e02c402d80c7019f18a459140c799fe2142060c1b701e5029603a837d014a02c40608ad1035e50d2060c0a501621ec437d8c4f0e022f841d1835707fa01d437f8c2d07b61f9461e81a30816223c43588bd0b46153c0608b22814b1b9437d8c4f0e022f841d18357062a1ff4495886f116e1ec437f8c2d014a1d9435f84b6814b1bfc61686fb189e149c3f28c3c80eb1c045f086ff185a1bec62786e50d962a8c03a87b1018e300498c80a510de06a40cd88b7187a2b440678c3509c22c42063c7e700e902961ad80b307464c6443788690ff6223406e9383216a30d45688109019e13cc61e40758e022f8437f8c2d154602cc37d8c4f0dca1b2c03a8c012632219c4379117116e041406380a4820b06640d4819b187a041c56840c786f62c8c19e870117c21bfc61686fb189e4c6443788dd0ff6219c47486fd18861b2c06e8c3509a647bc2a38435271a31240638ad1019e30f427985270f861642063c70117c21bfc61686fb189e4c64434888d07460d6c36483db080e0b742068bca814b01d46008aa30e6e031c0828ad103360292082c70117c21bfc61686fb189e4c6443788b710ce445c05986e50d9604140d48c3d020f033c61a84e10936037c26684b30a8e14942d341058e022f8437f8c2d0df6313c98c886f0ff61b2c06e8c35019e30f427982f91e7d037627080df065d033e07a9526818f1cdc3808be10dfe30b455186fb189e01d4600931910d222341d18199014a2b440d982ef187a0be419540a58e022f8437f8c2d0df6313c98c8869111a21bc3fd83a306b602cc37e8c4301ba0f6c082840727be18545918c4903b608c438a887080eb1c045f08aa306b61bfc61680b30dfa310c37d8c4f0d8e43dc03a8ced10da21349ef8615164631240ed805d265901d61c9839d276e2fd2032c35703b62cf202bc05700ca0f94627406580ca033c5f080c7189a30041b187c118a62474899807517ea0ee41c493e515a101d63e08c53123a44cc48988d9122221e49d283631eba1bb413c83d70e7a446c449840b03d218d40cf82e12a622e22032cc4d019e2f8437680c700ae30041b1807507720f445fa8c4f0e7a1f040328111188607cc447888d10d6236418981070ec5019660083d1189e1f041dc8bf50e7a0f5c2fa86ed060615e41b187111646019443388690ffa21e4446891312564f441639285234e1d8c28684770c8205fc62185bb0d8612ac052852b118642ec0cf813282ff07e409441078c8217d40e785bf0252310a032c3b917ea0f446278b23020e30043768363062a02c42eb86ed18020d8c18a80b11646086c8bc8aa306f230040329435186a2b4426f819f2611041e60087c10dda0d8c29281690a76469c616892910d624548bc92851546137c0604075989a033c5f080c700ae30040838c4f0f8201d40bf8b231802041c62787c100ea07041708bca838330040838c4f0f8201d416a85f5043a070462185f718921a1c16983f72372328a0e0c2d50cca07e490882bf010a01249a7417f989a04442ff82dd188631249bc8bca80eb09e41b18fd503820bec178888f16462f2c48a821500e9033e06380571802313406785f507960d8c0bf8c4f0f8240141028fd503820bec34d888f1646245430285ff0402310c624833b24a508162fa82e105d22f2c591836d03ea49a2067c3cb018e015c6268c0106c605fc62786e70f821c9448d891d0ff644cc1028b2306da07640fa80cb01aa2a8c61684f9034a033a102c363079605fc62787c105d207067ea81c105e22f2a100c20121d6310a100d3f10bee2c8c62482fb044218620f9c3630bfe31249bc8bcb05ba07020f8c683263505fe33487e1141e1c1c1e682c4818f31346008057018e313c1c981078a7e03b63f0915481af19b490d40d1834a4f9a063c39306c61f041d1839917c22fd40638aa301a22c8c1b681d903ea03541918c2d0d8e4d7c1c6891b15a21fec06b40d187260d8c0688c430e16080c19480d5185a4d7c48d87fb03f62b4406bc0dd03361d9a068c39327e2244441c80d1067207ec568910907b603740cd812b02fd03469f8891d2266246c3fd8919109a18141c9836301a22f2c1ec82dd1932103c0e7819b0646))) (q (q (ReplayFast.packedGroup 6 0x17d4486871900ce0a54013801b13a203743348663224a1bec655820b134a262417681d5109227d206ec5f5052a02dc52380dd14921edc87b89f481bb0a5452385f50d5203744fa8b4307de1b1c34a87d481bb24344e886f3016e006c2188025085e0d5c3e183a3146243a4a03895701b2285c8bc80b310de39f43fd840501ba28942d1c56309a1153e38d874123990a562a785a30bea2144ac99125052a0f0c41c86a90d2a0b9c3b243c393ee17dc4f942958a9e21442d185f52b26449441c87ff004e006c10785e10d520f0c34782950e7521462a780b70cd2214c3908851092e1af2438c35716791a3ea4e88bb0d1d214e3ff82af0cd2168c2a786a9016e1a543b2873b0802214c9ef86bc90bb29042fc8a0890a7214c9ef8a4a90a7125c05b93df10a628ca3ffc5a30d521a543ff485393ee1ed445d8a4c90a317dc51687bf148120e64d385f713451ffe2fa8cd904c51af635e8d0b14051af62fc86bc8b47153c2fa86a9004e006c3ff86690b4617ec2ff8a3f121a501c10685fb142a18045018a4108da11a434a84970eca28b42a282350a4e3df22d1c5f5003600844c385f90bee25fc2d1898a8fff153c03385f50d52009c00d959304161ffc41c89870bee262c38c890d22d232ac4bc837703ba25f4424c3a11ee520e62fa85fb0bfe28fc4869169139e0ddc0ea89f305c63daa3ffc9a30bf625d22a7c5e10bea1aa405b86650cc6153c35f866d0ffe26344c587bf0bfa261440cc49712fd1ffe17286950ec91fde0598e7481cb02cc07247df93161efc4c2473d8bfe1804503454f8d2a153a380c087266e384c706828f1bf1153e8b586630cca178435480b70d6a1d9414a873b0a9e1cf413f87008f9b098c133833f27251d9e08889b0852b1d9400d8295216e1cf23b2c42f1fca178c7ec46b58d6a26a44d389990f7e125c4d047638cd6263239ec42f1c2a178c710473b885e3fdc2f190028e0310bc7d885e31f791afe219802700364cac37e85da8d7b17dc50345d7aa8a175c70946bb804e006c486916b040d195e32b8a468d6b269c2fe89a48cdb269c4d285ff12e919ae4be87c11315195e52287c113e918664f58a070f8228222ebcdf90506380a2e1cd9f070636222d6c9cd0f7a275a1e6c47928d614b205bc5ad1b7a0f3405b85bb812a3c9214dc29b200916b61e685ad013201ac7f340a586e602922d6c0b71e490f361e68e22861311b418445a3a1d201bcaba45918e0e08322b8c0211911153e00d941e8a570dccaa644cd8e1a0ca2260c53b019a12fa1e6c01b004213049d083cd1fce195487792bd0552432c7488f87025240fc802903b062216fc4e794ab292a01ba1e6c4c1016e4e8416a93b51aba3c946ad801b004231c404791b908b607ec81183cd2076133480283ff13b227dc2958e91029a3b341c18fbe8a5710cc21780b101fe252c0758201024625f419d85ff0bde27d2266c4c108b640ec81193a10036507c0b582ad02ca40fc81684bf1c0a3e1c74885bf095a2852260c0b71e4a13040aa902d0042515481a857f085e405c6de808d02f2142c9239022898311a400d8087085e405c6de8047016e3c942158ecd00fa026c7f3865521de0aa47488f871f7e401401780fd0fed12de1ab8e0a873f0e7c1cb839913510e7e4cb839f13f112d6259899707362712259c397072a264a255c94b072e250a1fbc46900360f14043432f8a8e136205bc3f7016e0cbc013801b085e405c6de9023089e12ac4fe83db08ba498426386231392260410684b3142912ae217901720460cbc6de844f07ee02dc00d80250956117425a84b709e613e40808a331d22498406c44b7a046009c00d895309e2256493084c70c46251c10689410966255225ac32f085e0fdc81190171b7a113c255845d08624db425a84db09be189c51944b5a046009c00d8a2109e2289c93084c70c46272c1068983144612ce0ed8f868957280426d84f313fe45ec4a6440d88d21026aba849887ef0cbc2d0859b085e15e401090171b7a408c81690350a164a4c92343d580420cce0d9808c816f408c254832f085e0f5471183f70296057480b8dbd1d9a3a4401680a3020202dc40b8895296a0cca1fbc3d51c4612a4217902d202e11e41978dbd085e2f9c199c57120690cbe218842f06660cbc2d0859b09a2408c1fb83d5097e12f47188e4f01aa1c14265815b037e272c5149005074627ba1fbc431085e0cbc2cd84d10b420ccc80b8e23205a40d40ac84cb1d2212b4508432f866611a424c845b065e0f34711902307aa0f6e50983b714310f560ac8161097d0f3600d802127710ede218842f09fe13944a7936d14210ed638185d4865f0ccc711902302c20564197902c86670ed4199902d00424bcc811842f202e10c42689035099615ec51043b5803600848c0433388da11a42d0816302ba0ccc2a28755200a019c23684691aba3a443b88033207e0a8485c86351f7d0cce0108333076706bc046433382ba058c03385a1003600840378333038610c4261870d261a40147489023085e405c218802125e64a1c0c284d1206a52242658f870622272a199c46f08da11a4a4e8818865f12b4748432b892e4f12192c33d23090c5e3658f70861300941dc814285f303542a242f3812a3c7a177c44908b90bb63ef8b42858f401414a8fe6858b0d849df840e8463036488393988443) (ReplayFast.packedGroup 6 0x43dc13482ff0837106c1e283c9037e3d944d389a90f7e268217fc0dd04d2019c87b83ed07ee02dc1e283c905fe17bc35983251eca269c4d4868f0f663f844d585e50d691a3e14c868f013204a478f956113451a3e00d8021012e02646788d8d011e4a1c167948923d90bfe1f683f701ba0bfc70e826921ee02dc7b289a70e46385a17fce1d04d2009c00d82fd05fe06d41058843175a268a342ce1f27523e0a1f6c3ed0bdf0bdc14a45e5886610bc34243ed81ba0a54a5b83ed003600841ba806f08d2460c20443ed886610bc8b9868f05fe1aca1f4ca572af60a34abf8fa6856326345048a412ab627520dac433004e006c09485d5063e081a06ec69501b903960dd806e81bb008404780dd0d42353c6a882b10ffe039411786a907d60b4c19d8853084e057c70e81b5012e36da0dac01b237206d4916432d865a0fa451d87b314690fa63dc87bf149d0cb65258a4d0f6a28ca144c02105110ac635082b1065a0abc3a680e501ba3e041f489c503b619944f943e985620f2c196c7ff0e9a0394172899685631ffc3a680e5045e1aa41588997065a0fb41f4828f0b8b09f47b043ed804e006ca0b432d8e9a1ffc158899701ba0fb47ff42b18d520ac415a874d0ffe039419682df13610cb606e81cf0c821d34196820313e6171447088e90cd227e407280b7071227d42f286710d423ffc486875f13ee17bc81387bf279e165c4f84389886610bc34390a4865b0394117802700360cb4332820c865b0ac435482b485630ac43a680e501ba1aa405b846d004a19a44fc832d138a4e6464589f70bde27643df89f1071205340a1832907f6159ca6a43898d425592196c66513e619a44fc82b103b63e047b98691052a0e744ec948707124d5a121c1db135908f6121832d047920e6a9281d503ae273a3ffc6a90ffd206630f861d0c311d36354874d0fff03743508fe08fbf0fd48ab47cd8f861f1452547538e02292c3e28a348e9b0ba4072473b89be2882398c0b31d011aee52687b7149517be4fb8af513f5170605b87010f821edc9ae8a4c88df19a404343e99faa3e9c13d8f7286570b5c7ea84051e150b5e20084031df9039635080dd0d523f846a78d51016e17bc0728cab0cd23ffc2378401132d03962f782d72b2603948b586be81cb02dc06e86a91fc20fa4195959306aa0cec6a7843308621d8c1b683790e1e17044fb89c5132e1b9c3d987bf074e27ec4f88fff07a644ac890874d0ac61c243e689ef13da016c26f80e48b831f0417389a6865727e417389a885af17bc1f48355067a0b5c06e86a91fc2190405b842f0cca1aec1bd836d06f2195c1958a4b13f229044ea895b0dda10042d485c111ce233c3fe891322f24c7c50d84ed116628a2195c3e90bde199435d837b016e0cac38089f70f7e27c2380c7c10f8628ca195c0b70bde0fa433286bb06f60de4387836d01ba1aa47f0870106551c3e4ac87c112951c06219843108021d7c4fb89c5204e1ecc1ce89fb13b214ec3879120865702dc2f782d707d2199435d837b0cae0db406e86a90c823ffc1578263065627cc2d489c513ee0d5419e842f0de6170447388cf0ffa244c8bc931f13da13b445989ee865703743548fe1016e006c202832b1e3d1aee1f4835505ae03743548fe10c8202dc4c4876312fa26344c3890d06fa10042d486ef12f225042e0940711ce26043fe91788bdf0fa406e80b7003600841bb837306ea262c4a085ef131a1efc4c2806f1b6e017c40c45ef8cd211bc4ba43e985ae03743548fe11a9e354405b83e919563ffc200866908de25d44cb89a50d1e527445d9039132219cc4d5446f81ba353c6a88cab1ffe1aa47f083ed84fa3ee21f4c3ed0d2a03743548fe11a9e354405b85ef07d21cc4237870108023ffc0af82af195e387435d8cb904fe3ee2398c6a924d24764131446f81ba1aa42378423011643ea237cd4f1aa211bc2368431195e4e4c1d8875287d303743548fe11a9e354405b846f08da10c478f84050e021094213834707d209843a99393195d1c0605b89fb13f21ecc39b89f68bdf1aa414a83f923c10fb605b8021131a0fb43b1897d0e620bb4363916f011d0fb634a83ed0bde02dc380898f0f5252b4363859b0e621f7a380c0b70f661cdc4c543ed80420fac1f645ef81ba1aa47f080b700423c7c202897d084e37ac1f6c3ed01250b5e219842f0bde08a414ac021011d03763548433085e17d414a80dd0e7619a433182d710721c043028603140a45cc4bf42d78866009c00d842f148a28fc4d385eb22e61a1c4c5820b137a075c16b8f6a8e031cec331866900ce0a542fa86a908de11a42198027003610bc41c86050ffe1c6c3a0920d195644d410787010d0b1a142f5470188d2006c38089a48fff019c05b88510f761ee442487ff086610bc38e85ef1956214e19d90f890a310cc2178a4922e6263a424c433085e27d48b9897c9073198c03380b7086610bc51e871d0bd617bc3428cab06760d1c52184230f7627ca39dc0dd052a17d4219842f0e7620e434a85ea907302dc5228a470c121efc50287ff892e28c239dc0dd052a17d435480b70e76291432b8a4713121ecc3df8373149228c40df918a8e7710cc217873b0bd51f56219842f147a45cc4c3473b886610bc8b98685131626343d9898e81bb17d4219842f01ba17bc19d873685db26343db898e81bb)) (q (ReplayFast.packedGroup 6 0xf443258996825b038c06e80b7033604b409489f30d6e1d6c134412d816e03740cd85a32416038c096868513e618a44be81db03ae0ab2096c0b701ba066c2d185912416038c49e8433085610bc4fb87b304d227ec3ad82a322ea18ac31089f513d627cc21c843708761924321864713de265c6d383cb07720c244b489c513b23b0c0ef81d3025a04bc91842a381c602dc4fb87bf13e21ecc4fd80dd0eaa09a4335862d13e6206430882a313e918b632481db055b265c1e589c48547112c07180dd086210bc2f084390c5e27bcaaf916c833702dc06e859124161d540718433004e006c218842f033627dc38887b30dce1efc13489fb13e21d6c15185f5055a3e3c33588190ba218441b3912113ea276410b843913de158c6d3909f07c325a41f0894a855b18ac12b89eb1b66113c80c42a3816e037407182690eb627dc3df89f10f6627ec81385e513ea17f424b89ea833702dc06e920b086606d40cd80b701ba482c013801b27be3e3a0dac027003618743148f8e818f18b41064093816e0374049920b018e0f2c35a81b50546447c202931702b60ab4013801b004209a43ad8fb51c323a1c911808f0b7208341bd8629231a087493982668d6b02dc3aa86258f821aec16b87008b473e0c3ad8f7c8b2310bc809875b20190b66218842f0b4506d606e8685016e1edc3e18755086210bc134875b201a3df49ef81b50d6e185431382d903b60bb44c2898912fe10e42d1898285b310c421789cd13ae27444e384390b46272a0dac42f201a10c45168a43130e06d430a8627147a280c21c85a3144506d600d8021204e43a411b806f1b65031e05b80dd018e06d434282d904d218a43ad8f7d17aa268c1438fb485b3037434280b704d21d6c7be82d90b22192441c898685b33df406e868512ea498441c41b5816e1f0406e89a704d21d6c7da82871ef9031e05b80dd24161f0407180270036031c7c781b505b219ac4d382e30d5e447a16cc02700364caa063c0270036031c8b59161041d031e05b87c10eaa03744d386bb04d218943ad81111f6a0b64146911f21de3862049c0dd004e006c06386b50f1e0f3c1e887cd01261fde8bb820e812703743c783d1016e00843fb8289134e1f143dd89a1135642bc98a80928fef03743c783d119651f3635a80dd0f1e0f4401383cf0726031c05b801b040e2a6c3e680270036081c32547cd934e264c4ba89a306c61eec37688390c0a26ac189931510da26444268c988d6b031c1f74691816e292c3dd8a4f01ba09a43e68a3513520e7c312811105b21a4434e8f9f0bde0a2c1358fd513ce054c3ef469180424d74049462587f21a24a6e439f9352073c05b8a4b0f76293c38d83630e22038c03387cd146a03742198027003610c44c6820b040e0b8c38585d5239a44842fa86110e72279c32b830507ae0e7c10b823b108e212c43c8873111e0e1c1c284070ece05ec344935d12e5186e31289a888371c2c2ee43ef816e0f5652587bb149e1f3451a82d780420234047868926b908c63e683d5146907663e68a3500420f2ca55895b03b20694199898d12b6006c010806f00ba36320ecc3cb2956256c0ec82fb057e05640d282d71e15031e1f7841b018e08c41e593988463031c4ea86b506f608c439944f7816610e4741423181ba1a14520801b004a1bfc50d861b12b61a4411880b31d1a16fc745862d1d0a13dc504461b8dfe286c1bd8431085e1cdc9b684c70c3628a45048a470e9b137421c900a8d6b275406e8685148210c4217898d03b61ad41be8afb14361cdc9b68f7b145213743138a088d6b10c434886ff09791a464ad801b004a286c11887f68d0b10cc34240c781ba10cc063868f8dfa18742ea40c7804e006c012926113aa08341bd885b098e286c50480c712b6036405984f71d09106e013801b08361a3c107916104151a3e013801b22d64caa342c6fd0bb916469cc8ad502ca0a2220dc3ef1352037432543ef81ba009c00d84310f1e1bec3c48747079e0f441f78591041e106c34289cf145a268c8b187dd0512261c4aa816503aa131473a80b314291a161e783d1004e006c37d8591041e11a4342862513251a161e783d1004e006c37d8591041e0e4c1ab86f704d2192c4ca916312ea20e47be8f61062611dc31a88670ca621e447b931d11924d42325c4690036189604382888b2310cc2ea85dd0c4a511a20dc6fb01ba1e243a0878f079e275c1e889ab004e1c8405b843300361f1c49c826922c62314995898f108617740ea815314863ab47be864b26a10fbe37d80dd0f12009c3c783d10e8202dc234801b0f7a26ac13491632656021c421432d80ce1dd40f942ff80ba36a214ac02700361c0c2c8428990861a1212ac251288d038e14480e305120bfc35793b505120a546f583730712037417f832d0d5e109405b8027003617bc12a89a7079226a43df87b3134226ac61784972abe18ba196c28900420ddc6f5808e81c711a400d83f701c6021a144c2ff065a189c234828909310cb606e8269016e0cb4659841b07dd17be7b2826887df0cb465980dd016e0a5414482f707d65274a5b836b288e38044d389a10f720fbc34489aa87df1ee43df89ab021626a2196c0dd05fa0f14196878f07db058415d432d878a0bfc06e81bf05fa02dc234802700360cb41f784230932187c65b82b685ff037405b83ed07ee) (q (ReplayFast.packedGroup 6 0x6d429f82a38e0e452c15641ff82d60f2c14489a6836b02dc06e80e304d2292c3ae812d0336024ca55870f036a19ac00d802100de0bfa0dac269149608bc9cb82a302ba192419582fb134d066e09680b7036a066c3a981ff05ae1aea0ffc1b5033602dc097c12f0259066e05b812d036a024c29f82ad0e3615040cd80dd086610c4033877505621f144e981ff03b607740f989a705f60afc0b0832a83ff0ab47b98403072a3b644f2814b03fd0ac603380b7055a1c6c3a091cd0dca4c544e68a13146626dc158898503b6181416e855709f2137c4a9917b14410ac605b8433085e45d451885f705621a7434b83039ffe10047f042b18042042ca18915c855b0ab451d87bb14650ab63e287bd149907ce4c287c5131506d6096809301ba02dc0da853f0df60ab415881f3231a0bb64c287bd131d0ac638c8093086610c43ba833721990ab60da86fb012614fc0cd85b9025a037405b82ad0db634343c583d110710ab637d8719086610c43ba91cd03e61d1c2d681db1ee60e544ef87bd13d106d60cd85b9025a02dc0da89d506ae1bdc1568a0927be263415881db0c0e185452382170b52171c47387fd109e0c4c200823a855b0ab4263898c855b024c0ed82ad0c4e3e02156c46d08d217d4a0384970a8906d60cd812d0126037405b846d08d21f0c0da82690c92191c3ae82ed0a8a273415685f5280d0bb605b812d0f6e125c17682d7141d0bb60cd822f025a006c010860700e60ba40308da305b31abc6db42ad8dde10ac21781db1ef23dcc438816302d2055c0b5886d1db239d475695431bf2238c426840500fa028c04185c7047a20142d587ec836b066c377812d016e1f0c049852501ba09a43ab93df12f2261417683030a76125c16c898112fe260c26e8717093612bc45888b90d861ff42de8870833704b404980e301ba02dc219801b004a10bc0da819b05461a1452089cf130e1f0c3db8a2d148645d4314853b092e0b6451e90e9142a280c511895501b213da151c763054629043e08a3e8547188409441b5886614fc0da94d904ab28b43e28a3e836b10cc21887190d0a28b43de832d1485066e0968093016e066c52087c30f6e28b4521853b05b2125c5018a23142a08bc00d80210896137403080731b61066e096822f01c6037405b801b0042557c094868510322fec0cd86bb185e044416e807300c21abc6d1419b816e03740968685025f1f041f7412d81c6037405b8433025a04bc2ee955f02521a14381870b0e1217d440c89f713f227144f684f50f6618841ae931f13f625f448c8c2f109a3aac4d8412f825a024c29280e3016e10cc218842f13e6019c09789f90a7e15044f889ed0dea066c4be917522c627d44fb83c30f7213c44fd871b0eea06d44e2931f12261b048ad84b103a70c447fc419b81c627cc09789f901ba09a4033812d012610cc218819b07a2074c3ba88391a1d066e0718093025e27e42a089ed0dea14fc4f8812d0a4a06d44e281db04aa27dc27886050335095609680e3025e27e4049853f13e206d44e281db1ee6037437d878b0e8e276425a82bd02aa46ba0dac0e301ba02dc38393990f1627dc3a087b913f504be07180b7025e27dc3d987bf13f60b5c4f8412f81c6037413480b70eba04b4049812f27be25f2097c12f1ee64e640ed89c4825f09a4324899702c605ac3168ed91bf215c404c8f6a825b009c096801b025e3e3c1c980e313e6037413481d3138a1bdc12a89f7036a43ca0e9c3cf079627e43248996825f038c09689f3039e024c29280dd016e04bc4fc86ef04d21d74324899703a627dc3df89f10a7627b412a81f512fa18147ff82a313ea185c4f584f50d820f7a151c5e1092e18ba12ac9f3039e10cc013801b085e271410693dd22ea21b44fa88e30bee077e2d485c683a704bc096809308da11a4013801b03a6151437f9261231a08320e9c0b701c604bc4fc80dd04d21d7409680930036009429d89ed03a6243487489c51296036439841d3804e006c31494f2825f04b4049852501c614fc2a089f113da038c4f981cf004e006c09781d313ee4494a7c41d38dea038c06e80b70f7213c44fd87410bca1e2c4fa87070bee27140cdc6c1263d04be07189f30dea073c06e80b70bea04bc4fb87b909e227ec3608741263e1e2c38389c4825f17d44f986f5039e009c00d91630c2a189c10689f513d62bac2d484ef0162171c45a84b0825b024c07180dd016e10cc096812f0a7e1c0c3c589f10baa1d044fd87b90c3a27da097c0e313f2037405b8433086210bc134875d0eb23fdc69c812f0bea174440c86210c3a18444be89f713ea1ecc3df8367042e10e44fd89f113de44842b18da7213e0f844ec412f93f209a43ae84331ffe175437e89f70e463fe2096c1cf0126038c06e80b708da11a42198393025a0f441e581f913f227144be86f306b20c4c4348913025e175488286fd13da151424b89f707be27aa097c9f9103206d44fb87bf07be27c429d89ec825b024c0b5815701c6037405b8433132e04b44fc812f063e07f42ea897d103217bc16a85f5039e09a40da86110eb227dc4fa87bf042e27c48a3853b09ea27b2097c9f9016e009c00d83d3040e45ac4fb87b30fbe27ea096c16b08661e1c1e782550bdd024e07180dd004e006c049812d13f21e3c1e783d1025e1fdc103412f81c604b44fc80dd0f1e) (ReplayFast.packedGroup 6 0x10bc21884d10876024c3d8837903be17940fc89eb1e320d8c0cf872712d6244ca1a88690162032c2d589c68bcb024c3d889f51e320d8c0cf872712de244ca1a88690162032c4e885ab87464f820fcc5fd2039077e117842f148a281c4fb8a271e3210e40cf8d5f208e3fa44b885ab05ce0b84100812903f226420cdc0930fca179430e819b140e289c26e84c11431066e04987e90fca1ec42198625033627ac4ff84df13fa077c88284bf138e1af4310462581261ec427484f513de289450885fd03be12fc4e5862181620e8c656461d80360084217807112ae25644a685fd2ab917962f28a0709d6289a2f2c4ed0a0227fa28cc33d069a099a10cc469086210bc24c85190432179430dc4d10c334b6c8f7461187b6184427c84f3146518464a983b712b117962ef90ed0b8317944a885c1129d17962f285c109ce284a2f2ca2109e628422efc5df0bca288427f8a268bbf254c4ac84e512a117462368431085e13442d6d1ef01ea15ca10cc5190b4612c401085d10b520dcc10c8267082b087404742198a3217442d483730432168c25880210b5a105494384208b5b0dcc2d644158a3217442d480930d320084123808f0126105425882d28ba3086478c451988d212642d185188b8f0d749b39284883b149c6c2421988d212642d1842f043201b422e421980420234258821906e6024c20e81c08ac710c421780f509b1060e23681830ae510ee21986e50dce1bbc2ea8a3e860b29342a68a328433008497984b101261a640cc85c70fd6070c2b185d108d2126435285a3086610bc8ba925526021b1c2ea843b0c320c1410c86e70dde28fa182c36906c227da10cc1990c32179406f81c30ac6427404987b10c221c9c52289f713ca26f418282e10432177a308c5e5033210bc48d87fb0c2118664a5895312b225244a284e50732325a308caef0c0f016c22e45e589da139c51945d181261ec44a88a21144e27bc1b086e709fe1c9c48e9133049e26d421dc21d0875171e2d1871906f611a424c957500ce16b40e182472335170627084db12a516f62a6852720d116b60109269011d16ae35e87d5140a180c52243f787ee03822d4c5a9034a069c4f845a9929606ac4a945a38d56024a2c8d153081d15c62178fd88ac710c421791dc8a77138c047451980da55d227bc979074625f2258c6b1012512be23892fc8097012c638449b80964e1221dc3f9212d0ede27883b683d31ed40f4443780d63362215c27d23450fbe1b48ce687db10c428c43e788ee2f1a1adc35b22f10f8621686d487bf1144a7e43d588ee3fca025d3c500950e7e1d28bd0870b122ca4740e78f6a0f9a05fc0e7017d0cb610e8ed0865754649ca431f89423282184c1b32a710c0e23b917e85ff42ec99042e380fe4dd216ec44d14e10b5e01994e0859311dca3d42b188f24362156c47705910a8e23b91f6852b513ca72426b8062475a128c42d296108c641c898712f207744ba4215842a085c4dd41ff85b609ac6ff41f58aca065a0efc43111dd07663139406836b06d48b5861d0d7d06d633281b4833710cc2178a0522ea25fa0bdc3b9251104be37f84c2825b0ab490441118e361d04071c0672399037638284310979024e07180dd016e10cc013801b0862024c096819b03b205ec088812f0a7e0ab438d874100ce1dd48e69141052a083c12881fe825f17d40e7802700361d4c134853b025e1d8c106835f1032184432b821703be1f0450d89d50dd613d48a3840111f9077e4e98a1914961bc43ae806125f504be2fa8433085e188431591750c32195c09788e7119e1ff448981df13a621c452541df8f82286c4ea84f5263d04be09787c1143629042d486eb0b8d04be51f8a4b0dde077a088c17b03b2066c0e7812d0126038c06e80b7086607d42ea86c70e061d4c134812f13a6292c35d83570eba1d5c43885e5185e219c4368657022221e442682310ec607e44d3838513ca4a241fa8157072108c664c84970e7904be06e80b703b207d421985d50e0604ba0fac17b03b2066c096809301c602dc2198027003610bc106820f22e607d43e082310ea6195c52082fb0bee3f842d084051e3d08c63e28433085e45cc29f83d104aa28c417d85f7060507d60bd819b004e006c107820d025a024c06e80b703ea0f4417d81ff87da0caa0fac433085e066c00d817b004e08348b981d9148a28fc2d489d30dee073c09680b70ea6292c438886d092e238c35e85c682f707640cd812d0126038c06e80b7004e006c0ff826903ea1d8c0bd82310f821d7435d85e50cae08ec7c78a3f0bf63ffa11dc433284508c605b81d901ba024c09681ff07a905ee0fa80b7025a076406e809303fe066c0bd831f047608c4151423b816e04b40ec80dd012607fc31241f581ba02dc0ec8093025a07fc134819b03fa07d434887c1147e19244d3417b8bea037405b81d901c6024c09681ff04d2066c0e7843308621d8c1af82b1040618441cf86570f821d743ab8715042e1aec4d3912105c6279411d830507ae211c425887910e6223c8598387080e1d9c0bd86890b8225c2158c753004e006c7c785a105471abc19541d983360374013801b27be53cc0dac4330d1d066e049819b036a4e640b48ad4836b066c096809301ba02dc234801b036a1f040ff81d90c3507fe05b853f079e0a8a0dac19b025a024c06e80b703fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274c26589a711de0efc50c89f709b60d7c51982410fae211c5269189279907063558f80833701b4060898b01ce17ec07286ef042e006c010820301261a94037805b09620b9416f82e9022a269c4de89f713a6066c0ed8f6307260afa097c0930d5604bc80e4115840601b425882e505be0ba44d389bd13ee0fac08a8d04825f024c34c902101ce10bc2f1900a81cf0304036801b0042080c039809304761a942588027131229143f382210c4e27d451e93ab05d210341068f6a818301b400d8021040601cc049823b00de45ec07287b100b612c4373812f0182039c10a81c11fb508ee219842f0c2e1a642f5421586ce085c2ff8ca50481070651884e51449039e060812f00da006c010820300de45ec072809300e612c44c1898509ca168c10a8ff0818304bc072806d003600841018073012601bc06086ab130a45ec4c184e50d4a10cc013801b086210bc34c85eb1312039c0e08215047623bc882820c84772614236846913021514293906a842b10bc21986990bd626244c2898309ca1c8435287b108da11a42fb823b130e1f64882856f131e26042a285bc83833e047c885e31f11039e21784330bd626240e7901d17f612f2060c2e906ce04bc07286e701261ec4036801b0042080c037807300b612c406082150bea185c30f93ef1232213417282df01ce26845188a2d09fa4cb40ed83eb039e2bb44e640e781261ec407286e7042a17d49f78919109a01b400d8021040601cc30f86170d3e04bc03780c106ce016c25882df01ce085c11f81cf0486066c0e082b9134507060e780930fb21c8407287b10962076c0e093c91325090e0e7899113720efc12140e781ca024c07389ba842b04bc236806d00360084101806f22f6024c06087d90ade10cc21786990bd608542ff8a31149228942a684e52035085621784330126080c34c85eb01820d9c09780e50dce1ec402d93ef123221341b4823f042e085451882e501cd0da6049806d0036008410180730d4a1f64097872101ca1ec403784b1039e381480e8369145a0b940ed81c113990da68bd843109ca0edc51188ef03b6272a060c367025e01b400d8021040601bc8bd80e500e6016c4f889ef05be13944d880c1071224644fa884d042e17fc11f901d13e211b423484310c3e27cc0ed89c511de15144f68527203104be036801b0042478c10140e580da006c010820300e6125c036801b0042080c0378431146a0da408b917b1452039427284db149604bc50d40e580da263407289f905d212c47ed4369946a03944fc81ab00da2634174809300360084101806f09620da43e98a4b1dfe45ec2728a2886d328d407289f9035601b44c682e9096211b452784eb0ba215bc78140e5946a01b44c680930f62006c010820300de12c43ec87e706ea293c52584eb09ee03941b4842107260fdc07490a913aa4a144888913231221a49de93dd13ce07541d789a887ef039404987d90fce292c27b8a35149e13ac236857312e6068479b436980424a1a072c06d0036008407282038126080c2fa841b040617d40368469081210bc21985f50d3217ac4c487e5092e262c2fe897e847725f44c685f5131610ec1b185f70e4e261c4898bfb047621a40e7897906d20c4a101c06d07ee138c101898d0a32008404686990d5617942b189831b6e026c04b85571e9639240af81611ffa420c3b090928aaf15342ab898f0fb225f22f2c02125e60fdc6db809b1e3d16ae2a3854d0ac6260a2abc5470ac6260c2a6898f0fa649544c5897b09ca0f5c1cc93068a33261421786ab092e55744bf44fd936e1fa44d840e78f620e244fa89a50fb21f9c5248a450dce4fbc488918901ce25bc27e93bd03f6278a27ec5470a9a158c51244f7946a13942e88a2889d7151c2a9854d12e6158c514420389d60fdc174842f0d56080c24b955d13d513ae3f4820283830efc4d089a713564fc4488918901ce25841e081c0877f0efc15b44e38d4a024a206d41d04d10fde04984b1081a0fdc03684b1086610bc2fa86990bd61d944c444bd8bee261a206c40d0bea106eaba842f086617d434c85eb08d212643f2873d140a1824522440d89620fde3558fe084071aac20641c186d60702067c203019d0fbe5198557136d045600d802100de0454854436989ee263217cc4330bb643f42ea42218dfa006c010807300de188c2ec4219932624d44d341df8042138a0cdc3eb07ed033e219841a8197400436984fd1bf901b60658431085e01b430d8a2880db032c0cd85a3085e125c51a957500da256c0d3805b086645d4523843101be139c0ef8a4b06d2033c415891d04320be42fb822114823c9c38484c302ba12f217cca3508da11a421883ef263e1b944ea84c305f212f2110c4330862178c2fb8a41220a1c2434a84c3097a057479e421994960da451a8a1b188207e63d8809283bf55d4036895b0036009487688870442286c4ea80b31d09066e06585a3086610bc8ba84b11412066c0ef8a2909d613a426e895b149630e450d41df803610c401081de8337032c5048433085e45d452385a30962006c2188021033610e451481dfa2f63e94038851883372824217904710ba17f48868a4a8197168c219842f22ea019c11784b1003610c401080930d4a086424b87e50fd2167c2d2859909a2066c06580710c3a077c02f8db083bf27ac0d28f188197) (ReplayFast.packedGroup 6 0x17544478a2d122a08f20e0c021011904be1ab82d508660e84203888f10d642841898a2d039e1c0c6fd40db8ba203744ee84db13b5032e4e983a1134d03060fc80b7018201b4219842f00ce1f6c3e781ff06ba032c8ba80db025e070408a81fd13a6269c1d08fd50efa17ba0fec19906c6103c44789150406037430881fc8407033412081fda50a1c9c37589c8838301cc036846d086214f41de81c30ae63f54066909f081a0e844e989d71392259420489ca825f0664039806d08da10c4097853d038615cc066909f05ce1032097c11505ce0b844d389ab132a2644259873f043a0d8c20581df111619c49e040db833201cc0368707079e4c2c1b68769077e070c65481fd0a7a02c408a812f01b60b9c170834b0d9e080c4c8412f9faa04bc4f289e113c6060e1b18591047904be1cb84ab134e266c1b0859126bd04561ee83d713d1036e0cc82e705c2269c4cd89431322453410e94c101b60d4a065c35d03fe07e405b806d0182066421980270036032c38383cf022a0da4105411580da1c1c05b87cf0fb6019c21984310646045419f83550ed61b8c7008739134e25d44d589a113460e249f840cb86ba01b421980270036081c09780c103f207fc1ae81c107d6009c00d8207016e01b43e787db00ce01cc218821902ea08540c186c70eee0fdc1c681c3213e103436980cb05be315a206c9a71356266c4b0899f08130d8c0874219804e006c10380b7086610c41c9877d0ede380438e866d043108560fc81c107d602dc036821507ef05d4060846d004a06040a143eb83f202dc06084690036009421780d9022e1264355845c822b10cc08a435d86ba01b21dfc0d503350e261ee8911123a46248998713081e0ba40724381886211b42b9909f06c609043938911123a462489983890702093c4e0438186c60f742a683810f3e285c33989b28713093c4da43818a9a043c3cf896f0ce6258a0ffc06d03fe0d761e8914283ff07e405b806d08660d740ff83698cc61aac2ea41ff80e6265c0fc80b700da009c00d81ff079e1df41078e0083ff07e405b86a503f202dc1ae8073132e030403680270036068c3c889d90d9e3804703820b041e07fc98589b103860874a00435d80e6265c036802700361c0c383877b0eee27cc4e2820f0196315c36981dd05bf0a5c6fa41a187a24552060c1f9018202dc0d0806d00ce1f6c1c4835c834302dc060806d00ce1f6c1c483692286269a06fc563144d0306060806d05be02dc0d0806706ba0da406f914313410d76219843119e21dba06fc0c105be02dc0d0806700da153c1ae8369077e037c4ca82158d4a068a06fc9ab07ba05dc058817302560d8c036846d07021cfca36821510f64c74259930b01aa250c4cd914d1882037c488899f2312158c2a38712877f450c036421586c624c44898c41042a27a41ee87130a8e15341dbc56313b90856446893100da0f5c205840f072a17441db93bd0a9a08544e543b793ae035450e435d80da02dc039835d06d2450c4cb43af8a8e158c110436986d233ac6f08fd50ed60a84783436997da32d46f1876b052e3c821aec07300da10cc21883d10ede265c6758bed19690b7e3908110834301b403985a9019a1c84120930b0f620b7c0d589ed138a0684375835d250a25a4489853d10d227641b481770162171c18a81cf056a12d21b4c07300da0e4c1e8877d27ba265c0e78e0085bf01b403985a9019a1c84120930b13e227340cf928512da244c48e853d10d244cc4ef8893072a0b9c9ee89a1039e0f4433482be818301cc03686e50e0a1c0c37d870705be16a41c4824106d21ec43bd877702ee02c41d781ab145a273406081cf03ba0afc4d043af93e627142e381cf03ba0afc4cb438980e627dc0d58a3286d302dc16f806d0e0a1bec03985a904820da42c58fed013238ca1b4c07313e210147ed43678c2209061ed917b04810b7e03686fb05be01cc05b812d00da008498a808e85bf01b438386fb0e0a006c012877b02ee036478c83db22f60904121ca3309b6289a120c4f10e7508fe0598e68847b1ba42fb8724822301cc0368111025908ee38c871b025908c635586a10f1d08864f7854d13f5085617482e701ca0cd44cf854d13550396072898e840701b43c687910d261dac0eac34f05a5070606e806c819b0334382819b88621504262412f84621c0c08ac6630bb9039e0e7843313a6076c0ea8a3f134e1c0c92c407383f201ca072c5ab0aa6257a060ca2d1466273437485c680e701b43f180b680db0394049806d00360084101806f00e6016c258846d08d210bc8bd80e7025e03043f287e70442189c61c93ab0bb2151437286990336045429384db1fd6260c17489ee822b261451689cd13e2085c2fd81db0229066e036801b0042080c03780730182189c2ec86e5275630e411080930fce039c35280e500b612c44c089ed142a272410b82e90bf6103408ac3a31ec5030609780c100da006c010820300e6024c352806f22f610cc5138115092e187c519910509b6286208ac0c100da006c010820300de45ec513898b025e039c072809300b6009c2188a3f0bf6066c0e7820d11de045450c823d09b6211c51988e923121fa43eb938d13ee293426593cc8337039c03680c1131617ec072821700360084101806f22f6289c09780930d4a016c2588431033607040ed857103ae)) (q (ReplayFast.packedGroup 6 0x17420782c5111e02c448a8aeb18822932066c021004a0c1c03687070a9e006c2348027010e0f4406080e703460454067930b01ae01cc2d4833501a2254c4c289df145a0ba402e80cd1a06327a068c06d003611a4013808707a2009438380c10042039c3c88739060e153c0d18115019e4c2c06b80730b520cd41df80db06c203441c489db142a260407980cc81b725244a082e906be103c445918927664ef449f85470a9a158c4a840d180da006c2348027010e0f4401287070182008407387910e720c1c2a781a3022a4c2c06b80730b520cd41b083891882036c174805d019a0b1406889e481b701b401284690036009c043833507a2086c4c540cd86c210c421782e900ba103c162888f111602c4413918919522bac57793bd067a0cbc5134021818201b401283070e0e153c234801b004e4c2c06b80730b52021c19a83bf07a227c4010894b13da25f44fd89d906ca03344998915104e31049f389f701a302c4575402580e6009400d8469004e021c03683d101a227ec07387cf0f1d034600d8469004e021c03686690f2a01cc012802113b227144f8806d003611a4013808707a21e3c3d880cd126624542e889ef01b60cc44fb40cd8e7e0f8c3ca93b30e260ebc4b4402180da008406f402580da006c2348027010e0f4401289cd06ae0304073821b14661bb4066812506ce1c9c489891d10d244cc06889df0a7a21fc4b689b7033e093a068c357072a224c18982d515e1033601280c1016e01b44e687cf14760f7400d8469004e021c1e8821b14661bb41ab86c70e721d1c4ef8395019a0d9c06889111226247443c886922660e1c18a840b025602c40cc8170819b01cc036819b019a02c42d4911c818301b400d8469004e0304043402580da006c2348027010e0094060c7b10341009603680b70f9e06ac013806d0182009436387390e8e045406b80db14fa032c0688911123a4624899840b01ba0e544eb87132766151c2a689650ac6272a06ec9e90e26151c2a9854d076e259a06dc06d003611a4013808707a2086a06bc5d101ba1702068c727250a1cac37485f505f2273a012c0c1016e039c036801b08d2009c04383d108660094217812501ae1e4406c86e50df6034417086ab0d3217ac06d89bd135a26e44d98945137602cc2fb8e8a81b702dc073806d003611a4013808707a2030409287910dca1bec068869905d20b5453e8611035621fc0658727123623742c980e5043a077a068ca7d0c2206ac068887f022a103c44789150e4e032a068ca7d0036009406c8111111e2454068872701b628644e9895905f602cc73e4111881e093c1ee89c081a329f448a88270e4e28644e989590166034206dc97712f2262c9e1824e8197274c06589e48183039c06d80c081cf01b400d846908de009a06dc1ab00da006c2348027010e0f4410d80db01ce032c4e940e78e8e045436d86cf03560d8c1018911123a4624899824f081e102c17480e681b701b400d8469004e021c1e8821b0e8e045439c843113ca270c06d89e9250a24448c487130a8e153484f89dc818306ac036801b08d2009c04383d100421e4437d80c113a6032c4f280df8a7a0232065c357149a0e54989888b23124ef49d98547060a037c4b840c180da1bec37280cd03560d8c1b38727122224748c49133049e030408a840f08160ba406586cd0d8a039e1ca897913ae26b49d9820112c9032e23489af12f60cb424c40c186c606ac03684690036009c06683670e4e2474899824f010e10cc217853d10fe0e044b19175214e0ba44bb4027818201b4088802701961b9438287030df61c1c0c1822f05aa01cc03687b1025a4c54180915507260eec09781ab06be1f145e089d301ce44b2097c9f713e627141b3952c8197019c060806d0a9e1ac43578073016e1cbc096402780ce0304039806d004e153c065897d05da060a065c06700da153c0399163025a060a013c111018201cc0368433004e006c21787050e061bec38380cb13ee27b44f9897d138a13c417d9175132e083c4fa81dd078623f47c083930d5a1a8c3c740cb80da1c1c37d87050dca044406081ab019627244e989790f8a0d8c278872705ea24740ce89ac819701b437d80c1019607cc0c140cb86ae04440d5806d0e0e1bec38180c105aa0bec17a812f016e1f1412a89a7019626f485083d922e1060e35880b6825f1ac4060411181820b54039806d0866009c00d842f038204bc2d4853d261603344ef89cd0306261417d916322ea2684519811114621c0c516820f0d5e07742fb8f80830701cc4f882d500da060c309811180e627c4519811106ce4f0c449418394261be438186fb145a28cc0ed8367036904be03989f1018201b40ff89cd03061b9438287030df628b45198367025e26140ed81b4825f0bec17a89a1136e0f6409741b594660b54302913f07de0bc44d0418380e627c41ab806705aa01b421984310a9e28ec1ee81fd0dc61d1c4ef8395080e223c435820b030602dc0969163036a261451681db078d082e33486631342428451641ff80ce0304039806d0e0e153c0ff86a70d4602dc486812c83ff019c03687070a9e01cc4f880c1030602dc09686af1219060e033854f14760f7416a8433085e1ec434d86ad0fb617542f58a33145a060c51841fd93e20b54219871d0e3208ec5188a33016e0d8c35386ad081e) (ReplayFast.packedGroup 6 0x35425f4573806200bc73a4571846e018a120c241112d158e1a6949080c7028c18880628aaf06448f5815301220fc41dd4519800a46b2262c50d0516146225ec4c5097a04047324553a73e0154a3082d3067608a4224919503b9153e4799118858b10b4286807b0c66119c419825111fe225c2f192e924de19d400484c90f2a0b12297c28d21ca4b2c40290be83ff1d3c0ff4529904a1a2c1ae43bb87161d3c1dd42218eb6088211dc42d0475146628c938883c70c440f142ada5ee4a8494140db81b60ab228cc383281907fe3a880e6811701240ff808b00dd13f602492c1259e476411e82d323c2480411180c8809b0d3c02644e3a5ae20148e2442b8856143c27143658ebe0d9227bc03d291201ba18ac49d0a8902fe05f8314839b00a436e81cc82ff1e5c0bf44eb8d8a1e22209c41908260d4a272c50d1f59138e1c1955289a300d41488082898b040c25eceff1b4a03f473f44b381fa12ca25ac29705023e9a259c1031d09078e0f1864e896351846a044ab89162294a5a4487a5a6380a239c05528325344a5d805883cb08d42df81e488df4ab46e24357a5563242070c3571921022e04580e088db1a2c224446984a2225c93d443b8a1611dc2bd843a801b003444f443b8ec214a2219cc9125424cfa218c5bf1efd078e42281e2885f4a8429743678a1e0d9a20dcdc90f4e1d2c073417f858605fa206c07f091e18dc161840c881f231449c440da97e48820bfc63721ea4ebc33c413782fe04da1ddc3bb01cd0cb614b832c848301fc1204073a9ee01ca205c48d186d033e0c480ce84f709ec5e743d9a1c20f621f5c4792a2d084623b8210804f1eec013434386860faa204c44724e90d6e37c835a81c7120c08786990d12038c048440780ce1dc21fbc7b124150fbe2bc8c8687d70d34a3343e3862a030c57543dd80920234943803d067a0d4407581ef03d648b21edcbab16ee1edc5d4439d80aa0e721ecc90d21e6082209bca6f026e2e4a1e3c0c3002e52121cec08d250e0e720d4c7c103510e9e5d48ba70f822dda1d2cb492af22cda1d1c3fb016d0e7e1cf83a1997a52e463f87b7182d0e7e1d09004873b019c98d921d0d0e50f21ccc3992ade2fda1ccc39907460e745f7439997a60e645ed439b87862d4c1cf8bdf07362fc21d0c3c7074a2fa41d08c18874b0e9c1d28bda878f2d6c5d483a316ed0f0e1fe8df716a50efe147827b1f4d0eee3a8838a875f0ebc58643b7a9ee3c121d7cb390f6e2cea1c4cbeb01190e1e01d835887030c7c2244369870609f48f494e3110106d60da8260847701fc11d424f890a145c0d1423b806e071c1c182830476028c12740f781ee135a1b3c3831c210d962c383a886c705e41b0c48b099615eca13435fa87e0d7a026c34d06760134057811086bf55ac29186cb0bb50d76ab580e686b302a40144357a4fa4d021aacd931fa90cd625280ae86632e1c70b432f8f4216642b9432d8eba47ca193d26d01cd0c8e3af9000842314341084315802e4d8a112c63d04490c4e9d7842a860f143415143058942134217cc51501cd0bb60bc90e485bf1d7c5d442c5a6a605e42ba426f85aa0e4c1ff8425160d09560b18da8849f1fd4232939a848736542df8db8848300dc3f7423d8072507c0b8423b814601f40e383830fe220c486e422f87064e1a113c293051e4002112c51b01cd08863b09004843f053c3c2851d03222d8a10dc0fd1ba108666c392c51b1108562db9216841f0b0c13741f783ee3f9c2018fd4838300e496781670092476416991e10676088c0e0806e841746e48ec92d1273e065a101c487022907fe045822483fb132c50f41f98c7e039a0fbc3ff29f507ce03e92e28037006c67741ef803648f20efc01b167d077600d822681ef006c07b41c180362f320dac01b043d068e00d90d2833b006c868419b80364aca0c1c01b24cd04be00d93f8825b006c8d2412580361d0a08ac01b2605044600d8744821f006c8cb40f3803607ba073c01b08e5032600d80c881cb006c0fb4029803600a2071c3fb0ad602da06fc8f50c9903761d1852c81b7231c40d80b881af1d7ca6240d1820239a2067c17903224d0475440cd8bc21e5c2648ab481970db419340c180d636c205dd1371fb502e605d8003017102de00d92072a6a1eaa049c42d0a16489a039cdcb046a366a036c04708a2142c97440278dce0d8c392892d279900969cc815b15a900861ac8ce88037024c03687e100e601b401081f9016e1f6c4fb8073004207e405b806d00361db43bc89f108da10cc21880670f9e1b8c38f91b313de0884012402183f2006c0368433086202dc3bc876d00ce1b8c2a08020804b13946b44021816e0094010806d08da1c7c1a8834b0e321c6c8d98027018227345098a3b144228cc1ab9285021e24444b688790a7a06bc4ef8197072a5642060c0b70e320094010801b0a4a01b40d580c106c6165410140c188da46cc38d871906961c7c5268a27019615343cd814b19f5009e38c871f0482090c1ed4025804a009c38f871911ca3512013c06d00361db43bc80e2804b006c2a0806c804301b400d876d0ef21dfc039843308620c1c371833f19524c2c2d487190e3e177c0ae8cf6803701cc03684690036009c04383d1004a0c1c383930b077e0cd42a785a901ae030401080e7034604540668a3b12ba28744c7836105d2))) (q (q (ReplayFast.packedGroup 6 0xeae1d58a6d173e13e45c843ab875629ac2768b968757138426f8a72839b03c40e691ee86171d449e342ad8b1203fc01b84ad05590c0e14b83ab110a220c46588f70605096e3cb848f0b0a243a0eac3f10121041e41a883310b2202428c9330809f013423f80492372476494a91d5093205e4160859f1fce013c1a894611a5a34c4697838904b61a7c46b86311789013e033804b005600e401e804f1c1a11fc24c92950b3e3f9c8ec82c104d2526c8d6880b120e1b4c7ef404f80ce0a5423f84990b3e3f9c8ea929523b219c4350843d009e041c77f8e7f1fde123c1858ebb0d3e196434584371635013e23f84990b3e1a8421e8067052a19c494a95331fce4754024928723b23f8433887231fbe39f477e879701fe1c94566404d809a3f740358db2809b36cc026867123b2192c0ea849f20a6013c72180991e8a487c220449f83aa013432582d50ce2127c2d5845929a516ae16a8f290132389c27e820a893f1204338900d08834ccc8ec93a70daa1a2ca1441d58e261a94816804d0c96075438986a524ee10d433884810836409c8ec94db094a16ac24c844b08821e5c81244418bc646e421a92ad091a47641608c7318fa19ec48088990882002c81284cb093e07e47e245ab836646e2142c49718690756024928723b219c40ea80670509075616a81d4850b19c421b86710e2a0b541058727240205bc33891d9009a192c21a94db0e261c5416a820b0e2e1c9c90084bf009201bc01e91b9255a178c388848102561924142813d01ce18f493693010dca19740bb813b0f062ee45db8b6d07261e5c2d5472785aa012494391d9237203ac1008197070e1c96a8d82d2870f012494391d9070e088c958420b80924a1c10591d88e23012494391d905aa3d0404c8e3f041700e421b82d304161c4403747179c8202647a147158e2619c427e94ce8e270134814464b8d4240a20fcc27f11be192a026c04d03f23c6c8ec91b908b6487c24c81b700ce01dc6a48cc683f3013433881f91e3612968dc8049007206bc21b806e83f3013478d8671009a0b5432086b303f2476416092772666129481385e3201912969648633201a4094761842d282107e68ec84591e36487c2d28498809b026470c867105aa00e4320804923b24b4421b82d3273e01bc11180c900924a1c8ec834f0676044421b806f02464ccc90f804d0db21b7425281f88e230534a8d44af895e039a0f1c75d03c51c3e14e8dc68b5b18bc09295228adf18cc20544af895e195c2b7451b8db2146c32b85ad0add195e28d874901cd013e02786568e1710b46d7440f881e1f22384c42d1e2d19d63f988a3126e23fc33a40d387a6034c06180288e0738842f18e1c8e0311dc28692b9060d1b4e31992208ceb19d42fb87c684e7472413946679d963b1c75c8ebf21de182c7564327829e199a186c5a71e6a3cfc3698f36815b0c34056925f064d111628593488887110c22246f98b160e82185c58506151bde3578f388de711fc2a2429b85363e1a2eec5dd1ff91bc611c82371ed91bbe98087ea8ddb16e4a4f46eb90a64dfa30ec0350c390036287800d29691ba628784aa8a070404227850329691ade35b82a08cef178433b46e7877247ac0b740638466018a36ac05509724c6c490956b063e471a14fc299053e3db22a7c50b0a9d1b4e2be83a08d9b53dc6e082351b2d153e23c92d70eb6153a361c69504d11b0604c8d8c8d7f02547a642d78c6a0a3416b43ab87fe1d841d5467f88fe19fa32bc657187d1af636c86bb8dba18fc1f640c7a4c2031a32bc0390cae06f48ce442f895a10bc648443b895a10ea35cd1a922311ade86b93888d6b36d42bd8db28d5b11fc08a46a79b22040473946a3895a39a2087c699021e1a442b78317093a4a4234fc51701cd1a6e2268f168caf116492043238cae0c8a349d0e9280e0362282c5050931177e34b85de8d23165c28891df273910fe265843e8d1f16fc14392e48a0f12b407f85068d0b1a7471045078a0e22ac8cc46578ec21d6c32b467f822a19fc9d345058d32169a21fc43f113622fc2824679851a3b9a2f5c6a51e49013e01f8c1508b2013c2f54673889e114c796466d889e114c82c466ba4be50a2333c51d299a510a32bcfd7200908ee8078ffd1d123dfc7db823b1d89194643b8ffc81170f1404544fda69613f2255c42d0955193e01792ec897b016c25e464d891653b226ac47f09a9192e246947886870cec1a146498a3e1ae20d1c48103450676240819c873f1fac1cf40938916024a323c477295d101e3198e0884df066413743dd8cce101a1a2c34507b9190e3588dbc8c5f04943c4462d8b0e0e82312c479267d188684684988493178c124461d853e16fc94088fb101a46b2281c4cb113622fc281461388f22c7205ac03501690a8615091ac84f7123413d45e78bce3872308cf191e2e113c6c645ff9c2e360c2278e148bfb132c61a45eb80e2426406445e79c2e114c6c145e5883632022efc45d252917761ea900483c70a740f140db895a0c4407f80da8bb3211432845d1809202340ca808f23c24d1416945c7848608d459a4059894601622e0c50d299516f647585e68b571e6449145a9a73e0e222d1c5a30206040473845a39d3603f479e41e1903a07822cac489044a06440a991eb253e02422c9c2cb2645164639187970f8d131631a84c481ab) (ReplayFast.packedGroup 6 0x4dbc146850b099223c497088d1002253ba28fc6af1b3e18dc1c2892102f24c6c6da851f0d62169a28fc2c100aa123c2bc859f0d3e36f4345879725d648844818274870b15e46c68d890a3e360c1c2804d0b2e167c6da8dbd1b62123c3cb94a911ae234c48388990132368c2948daf00aa4c6c49083890582367c07a909b0c6e53a2294d27b05b10e1628f8d831b1a0e1429485578132368a294c5991b7a19c429488c30aae12346d78055263624842b2856108924dbca3184912a11155e6c4850d08f201f43548db90c663eb487294c71b5d15160ca94648a53362428682a308cf1aa46dc43858a3e360c3388db5091e36246c68db502fa143423c852500fa169c6d8838511a2235440388c5105e10d4946800f0006119c04186450d4a36e21c2cdb51b121434292857928fa0e142648daf00aa4c6c47884490922115c294451f9b12363428f804d0aae36d42a28da30caa0ab22abcd891b1a147c02685991b7a0ab40b286551b52368c6cf82c306d10ab66d88d891b1a361c0b88393169e01cc6ca8db908ee0ab22a2cd891b1a147c0268db10a8a361c25680a3245e05c423b839300e636e22a2c1651b5251fc6cf451f8b2e167c0b38db51b7a096c6c344fd8132360a236c157077509d62ae855f0a121324236827488cb123c26585e324f6227444d890711aa15642af846502f24bbc33e44fb8906155a197c51d03220cba250c165007e195415b90b689130e0c14581070c6a1d7485c8005000653d2002c28d0c6a446485c88f3000a436c97792cc83f307e40058204874b1ea40ca83a488e349942ac443588f2503a1f8c07b0c1d0e061ed8b7f0f7a2efa1aac38307e10aae53c82e1150d082e23d8e0c83373f947ed8da309f63f620c1c05b024103e69cf8089071214ec09c8223005102de1fc80b680e7122432080730d8e1b5c31e80f9044a066c7fe90fd024a039c3a581830cde0aac7e786950d423f5480284fd04c60d5438b90030f2e2d0408686eb10a62d0c98d85f3169617dc5a3410d962e04343978b4a8307060c039419b8c7a122415987730cde060e87e86a1287d03e603986d70d8e1b6c36c86cf030501ce354807302aa059c07c803900921a540b085d1040503e603981610d421a5487e807302d60d5413186a5084a03e47fe8fd5200a055424483ed0336039c10180550a7214cc1d7858504161992101c5a9011d066e1aa82631faa4014212819b092e534c33284a10415066e238865b0dc2501c2a240f982d6059c87e84890336080c0b085970a224a5435286a10cb64d842a284af200a10941aa885f236e15b43704073870201cc07c84350a3e16ae352953a8a3f3c2c35484a11fa903e63508073070218e41f680f9198210d4250c09b1b5110d632e93a081f318e431d80f884173c5476b8f1304f63ba207cc20b21fa03e402a931b12422094975844901ea134c66086cb05aa506413183550d4a0cec429900522be1ccc24b86e081f3082c7fe846f01f23fe2105d34b094a082a07cc45d1e16056425f8e811fee4cbc07c8c2a87db4c043d783a587f20242039c3810c72057ca0f8153002a023c03983890d524e7a039c381283e0054046808f250e4ff40b2815f056643f431d863900e61a8441284bf024211242b2856d0d5250648f086a50cb60cec8b28737074a3f9c1d089171df90e961d283ed0dc23c921f6c6cd1b3253dc3168d90874b0e9436682e5026d0e9637083a507da0b9c09b43ed8136370a1d2cb13161a2c24ac48b1480e70e04a0f8015011a054c04793c7250e4ff40b2815f056643f431d863908e2122485283a50d5214ec8f0865906761a94350865b003637ac1e98ad507da10d432580730942101428f86e08943026c6e644359fea10d478443a5a83e0054047838102a64f1c354941f002a023c31d8639214a023494393fd02ca057c15990fd08e2122429d91e10676196435286a10cb6006c6f583d315aa0e941f6864b086a12842028cb90df20b9428fc497160d128681d809b1b7e367413d8da0886b3f9c7f0858b1636125c1d043eda85655721d2c04d1fba026c78d43818912039c1c083ed0a3e1c4c35483a50869110e02a85aa874b3f547fe84a10dba1b2c87e86a50d2a1a848af900509fa1e9c13183550bb615f438b83a5092e110c115872f16350e961d28b43075d1c5e7c08fab02fe402238ac53b00a2065caca471382be507c00a8389069a1c4635486950a7510d6244838107da43f47fe8f751f521aa47ea86a50d2a40140bf900687031224073869507021c447fd43818d421224073869509fa10d435487111fee015449094d107011996786809b1b5513f68dc934b0092476425284fd027a16a221ac48901ce1a5438890fd0d52098c1aa84350d4a401433284251e1607dc2c58b0c8ccb051ca9d8522886b122407386950e2210d4354845d045619940a3859b0a45199624480e70d4a43f41318fd50b4e1584046809126ae005416990b70672199439b8b1b1b5a026c789471189124ff4a0f8153002a148c04685610ad2126435486a10b561172325cf1b1cd23c7c78b8f231b1a033c95a891e8b575344224400d8706003228ccb170f6a2c5227cc03f216d127e63f84971895118e382862e887f122c21f4441a80e4f4c948443d839214ea21bc4771f590fc631a83e70a1a552a007c00f08c604ca0bfc48f02fd)) (q (ReplayFast.packedGroup 6 0x6246d9875b1b3e057c0028d82806f00446dc80071b761a746d18297006e36cc04981890b3647e428e8d9f06aa3622049c0071b761a6400880371b6636f434e8da31b72363404c858b1b060c0c27d85c2806f001c6dd80338d5a1a0c98d85de8023001c34a8dba800f0a8c6d1820f009a00440038d83006613ec6c480371b72367c16183690d4a36f201bc20f009a00440038d83006613ec6c4850d00fa0a8c6d184770ec2520447988f71f5a23246d7852d097236c42c48d8c8067001c6c184830022083c02682a31b4636d424780331b7218cc14b847729020b244798d8d01ee051c24c8d8905da00da019c2a31b4600440038d8321fa36541478db509060e4c107804d0ce21a843528db704c636f420d82350ebe15f43cb8ae9169a03b459d40078546368c36080071b720044107804d0546368c3528dbd0b5636d41f5857d0f2e103a003c20f009a11e403d80110546368ca40887711e6001c019809927fe361c6c68db5028a12e46c484e51b5d0046107804d0546368c3388011090201cc6c18479012603346da850b092e1a946de841b0afa1e5c51c840d1b3d03366c180930546368c350845d09721b02049c4810546368c35086a5012636d457c86c0812736f424c8579041e0134285879701264c6c975936f05820332049c5791b6e36bc2328db0802336a4107804d0546368c6dc8011012636d40f28d8300f60a6404c8d8d03fa0952128c15b1b0d07f6107804d08ee18cc45494051b5e4c6c97582c10ced0796107804d1b5200440498db50a16123c6dc84770546368c3388b4f1b2a367ca69870b05c5024e0498d83090613eca9f83850931024e107804d1b7211dc15186330ce201ec049879d06263624286852f1b1a512c25c92d5058236bc3ca848d04a250b2049c2a31b46166c3604011892e36e46d482a31b4609cc6da80111b1200dc0c08d8d09fa36240a98da8806f36d4225820f009a11dc3198921011a36bc0228db11b8a1ad40fe80928023083c026844b08ee18cc03e801102f224840468daf008a024c6d8401180fa083c026850b091e11dc31982a31b4600446c1829921ca20148d68003000e4922008c48f041e013423b86330546368c5a781651b2a361c01b924b21ca0044216883f1b5e079422b8db684e70a8c6dc820f009a19c41898d8904e6360c0b2834d03120ab21a6c1651b0e2d3c6ca820f009a24840468daf008a10b424684611b3d0c4e8f5819102120fd4048935705a509ce1518da3053201ec107804d08ee14342978d8d097236bc7d68255900a056ca198d86841f09546c1834d062609546c181671b0e147c6da8f9d1b1a11fc08a86310a22165c05182a31b460e4c1ff820f1b2a43f46dc8d9f096a0b0c1c1934704e605e43aa91b72521083e28f8db51f3a36341518da307fe0c4c12a8d8302ce361c1478311041e367a28fcd9f0a3e0c4c12a8d830546368ca3f81611b19147e12a8d83069b05ac6d4431384aa360c0aa8d8884ab09546c4814b069909561518da304aa36d47ce86c084ab0a8c6d186c10a8e09546dc847b0546368c28f867123aa155c18986ab1b2a51cc0468179125e11746c3804308e5155e2ab8da904aa36e423d8633054619c46de86b3215a551c479945d1b5d155e0b1834c862709546dc847b0d5618746db42559b3e0a8c6d1831304aa1b02189c2a31b460b0c31b834d1f3a1a940a58db51b7a362418992208a5f0a8c2ab451f84fe367a1a6c2a30d82368a16cc34d00a214ea151c6b105460b643548db90a8a19c46de84671b1214bc6c6851f26361abc6d88d9f1b6e1634391855909320bd417b844b0abe013408a851108821a2c00d83a1166e31e409285fb0c7e16bc63a455f8eb60c1c28388cb1b0e23e432a91191b0515663198475090611fc6c1804d21120a343ad91aa8a5f54ec151451f9b5e1234216867105460b642338d8900fa36f43548db90c66363438095010099119e8f592c302110b6664e8c9b054615141a192db06a619c42cd85970b3236341c2804d1b6247aca50851d03224b0c2bb88b323de1b641c5814f082e361c09084ad01fe067e528819f15110a8e23382a30a3e36bc16c808f058236d435786a91b6e36e46628db085470b646cf8637011e119c6c682a31b6a19c435486b11b721abc17b841b1b7a36dc3cb858508e248a460d804d0a1e100c6c481571b510b662338d8d054636d433880551b5e0b6435886af0456106c6de8db70f2e1614294c5e318f90b6635885791b6a36f43cb80551b5e36c423282d888cf119c1518db50ce203dc35884990d5e106c6de844b1b6e11c4026814b1b1201f4287852908f605846c145298f2e18cc29492290b0236c2294c04500aa3b3a238c7970c66123c292850b08ee15f43ad8a371472320c33a913918ed03de3198db5091e19c42bc85a50b4236c4a998dbd009a1e5c28584772452005400f805501ee36bc21684cb145611c2151c4811b7211d46da847f009a142c2418d8300f6123c31982a30a5236bc7d688c30d620f546de4529a636248499e82c102f2367c2978d88854736d423f804d0a1612046dc86331b1a15fc1518daf00aa48a43cb8642854711fc0268db51b1a120c6c1850b00f612046dc84751f5a230c15186428a3f36d42478d8d0af24c6c49082c102f2367c03f86370a3e11d4241848108fe12446c18db9009a) (q (ReplayFast.packedGroup 6 0x86c5a7818902420cbc05282630c522adc26e8497153d029610d839300e62d3c24180f103120aa418a90b7002a023c49d80a50b5a0e1406583d2865f062409084f509be125c54c41d7800a2a940eb84970e522a5c2748aac83af29640308497152d06a625f821b01e206240b8839300e62d3c0ca81210906151c24c8bfb03522a9c55483b114b2075c1dd84570d2e1aac313851b155a1ea455887b9065d0eee58285891b31075e1c98073169e062435882a90d5e29ac58281d70b1216347ca43b18c564d84a399458865f18149f8891123124ef4541853d07622abc0138a888353086c2418499097e0e4c0398b4f032a062409092db077623940d4832f08ae1a5c35e91ee8353086c24184bf11ca15a4073871f169e0e4c039849917f6019c1a186b10d3a0aa4357929b0b5a04dca398417011e0bd41de81a915822b2c5638527205106a62788a8d158606a455e43bd94c213c452e43bb8436120c24c839300e62d3c07881890c4e45649d5832f0d620aa49e983b9862a0f4a197cbfb0242001405d936129ee297c193c09b1609086e0c480f102dd06760788189010205ba093c06b07e503c623380f12931042678d86a31e3103c6233819d024e120c2f781270906528407892c1000a0cbc0ce846703220624084814f064e109415d81f709222dc404a85fe8213049c241846d033a119c0c481090dce0aea084c18908ce4b0423694a101e2049c2418109097e04840028a6b02f7026c05d41279826147410f4109800a12f404c821a81e34b040c4861118260b4428e8191021205ec0788143024e053c1c586d90c31049e609851d024e087e34180e6824f0624233819d02120204609817b01e211b40bb8127032214740a183b9097e4b0409083bd092a087c5378a75083a29aa10fc3bb000905ee0408c13258200140ce84670a3a06440c489250aee087c0978121092247ac0bd812714d20eee04b84bc8213304c28e8191031204242bb812f09063792084c18901e204240a98de48213304c0c8851d02860b441dd9289092a042210dc1030435049e790812717da19e2236c51d032211fc2cb939d23a604bc2369468877b0ef492e44678d6251540c88091059a1aa425c849508cd12e60c8851d003a050c028805501ce07fc35e91ef0d1912d604a8f5a891306240b641e9a5b64a542cb847f0a22115c35584af03d247ba085c47f022a165c28d81f50c7e1aec1fa869125221e8c08544658cfe1352230c2a902e110ce22c8004885f15e424c410f8b2e144423f810e881f16fc2ec868e881b0f149d0435f825219641af80e687ff1bec39a43f58dba1b2426141e1851a07821f9c09500090f9e04b800487234a1c088808e850b0a14a8a414187e605040cb43858d8e548a1b4c45729a50d362cb86ab03e90d2663d93d318f10c5e5d393d307b509d63cb848f00aa248498d86af02f20b0413a89030da50c560ff8390862701f438043038eb61ae4183424388f2090a176c48d0e010b2635885970d3a07d2162c63d01cd07e631b82c30bc607e2158cbab05ce306a156c48f08890a8e09290d485371e5c2944297833a52620eac3bb031e0752139c28b16d50166a0c80590885095611b82391da9094622c93d88487123416242198a1a10ba107c02d000907d623f8511095e146c35d91ef0d220d243d441e9862e0c520c4c1892a75062e9369550831307d425c92db23e2062c358944b03124d5c0f482d283fb11dc30741f58d624bcc2ce81890aea1e8c0f4944b00a60b4a0f4c6992a75078631a94e081fb1bec3c440f78a4e15340f488db0b1d03b62df903e816b016c05a80fd02063a7205ac6a71e7d002e81182370062073c81a84531d2204040768e2301ee3b3405181e5205a058c802829b062215c405a800b03c1079623c843281ef052c0a4902d0536079a076ce91028e3b34080845302be0584802902d0ae2502c07040cd808243bc23940938a321f0c3de8b4c806f0154490936f250e03d40fa40078b021c8c3cb800680670f7437940118f2e1192003c4971902456426393d318360ba41d74005800e36ec36180cd1b66001401b8da8800b00146da80071b761a646de80cd1b6615f404986c30eb6142c00884930d3a1a54019927f1b1a360c2f782b104a103360668d8d02c603346c6814b1b12001c6dd86991b7a1b0c6d48d9f02c212246c140cd800e36ec008849709261a746d186991b7a00146da81990b0a101404c8d83012649fc6d4842502aa367c6c4838f23f9024e0088497000e36ec34e8da30d2e36dc34a8d9526c22fec2e34011800e36ec34e8da3012647546c68011106a13f40028db502ce055410c4011800e36ec34c8dbd000a36d404991d51b1a161434e80111b4636a420086c30eba1a5c6db88c10f961c8c6d84093800e36ec0088da90d8636cc01bc037119623e41f38d9e806f00146da80071b761a646de86c308ee545a008c0071b761a646de86c3000a36d40088db308ee1d6c01b944d11ed00de0038dbb0d861a646de875b08ee1a746d194a71b3d00ce0038dbb0d3a368c34b8db70d3236f43618695000a36d404c8d83169e36541218293190900468ea8d8d000e36ec34e8da3013205ac6c14005800e36ec00286991b7900160038dbb0d3a001c6dd80371b5200cc6d98da3000a363404c8d8302ca13ec1564005806e36a40088db91f3a) (ReplayFast.packedGroup 6 0x17b431f92eb092619aa069c5a700aa11249b794630d1616cc9bb84930dba1b24ab380e70c5e3d7c0a0812106de034c1cf406d88ce40d403286af0d520d0c03585f108de067c03681cd0332169c19b84832405073623781cd1c62051c79941cda06a07340a381811cb2395404882c11989073681a84cb0b4e3d247aa857b18d101b60328467206a067c35786a900d6001403d8095065e07347a48f551eb211dc03641cd80ca119c81a819f00d6001404a832f0d5e1aa40c08091058205140e68cc5211e140c752432f80d6001401680650d52415c8328f3310ee0524802419f80d6001484890670a063a9c0a2865507610196357846704321aa41a1806b000a052c23f81550d3e3354032819f06e20cbc1d8c4b51cb50dc602a8f8508910cbe233903502aa052c357846f065e0cde7188e551be2132c2f1953d18610cbe233846f206a11fc34f863102961abc354806b000a01ec0938f551eb23ccc23d84cb0bc6102c2558c310a96336a142c797089e132c14242f39ca602547a942cb808e10fa162cc4d00ea1cba0cfc0650d5e0d0c23f869f19aa05540a5818f08ce1eb4354806b000a067c9b982c50e460bcc7258e570f2e00441658e2c85e701ac00282f3012a3d5a179c06b000a1afc39193730d5e0d0c66a806b000a1e5c00880951e5e0b2e9758385092e1cbc2f242c59ea20254728419f8d5e0d0c23f869f19aa05540a5846700d6067c2c082cb05e6394c2f38797058a11bc22e85fd1c550b1603582c485e701ac17980048597067c357834308fe1a7c66a814b00d60014165832f012a3c8a197c06b000a16040088095058a3c5a165c06b0b0211fc0aa8e2100220b1470a419f82aa052c2338e1b011701ac0cf800480cb1abc1a1847f0d3e33540aa814b08ce1aa4035800501160194810901b203a01ac0028cbf00d63c648058585058b09d4975408b80d6022c00242558f2e545456281031e5d08f62c085871e8101960328f3a843301440c6808c83af050c0ff9528839b119c81a86a900d600140c5908b1d46140c83041c189021484162418f8596063c04841a9812a3c620cfc0951e39067604a8f1a832b00b41e6418b83161abc83b418ba0321bdc0c0818b124e40820c5c1470c66385c99e847708ce01ec80d8fb3201650141468145100a50cc742417b88f6138a097c47f0b2e1ac4033812f25b615141a184670312144408a82c9088246cc257838526360d4c3c982f705ea05b494883cf06fd04be96d85450686120c87786b1006211042888597022a05ac16491b301820e14033931b06a60ca417b837e81db062403584650381034681d80d101da3e62068c5bf1f0d032e241845727b1030617a82fb274502ce12a83b6813b2b1456187b7151900c604e8030814b385c04a809901823f6a04fc03d093502760c4821b09f62d3c0b8408b9e7e025471e4065812a38e2018c09d002e407c00b821b09f600c4358818902e20aa485b8015011a05e48118f191d0a4064760934126760c1a018c189043613ec0b8809d00621034002808b0136019204ec18904361654039839302e1022e00b81891e3100c600b81891e3200c496d80170312019404d8005258205bc9d0803902e20f2c24d8e0508b63a1425f901f1ef62fe46028bdd01662a3c0918379161e08d480e4065802e3f6a018c017031200c478c8fdb0132026c002849b0072385a018cbfb097e005c0c48f190356019404580311fb6026c002845b17f2407a045c1890176026404d8331000a00e42e840658312005c78c8fdb080a1a648114031892e315200bc1890a8e0674078821b0906005c02d806b2372476411e93a10072022c0b883d1097e126c2e88b4f08b638140188109160a317c602809d101e46249e68c610ad604ba018c0170092086c0c48c3f00724b6c0788171169e01ac2e8921d039a1a6424d84bf0062086c00b80f1031205c49d083d1079612fc5a7823d0072126c702806b0ba21a640248c3f25b648740e6808b014a116c02d819d02460df41bc80cb00ca125c5954065897e0ba404f80bb1fce204c43580650e463f82032cbe318c6019462e40cb897e10a40658c0709b6125c60b40cb89be2f5cab18c04814b00e424d845b03124e84035808b25b60294091837d06f2032c6078b0b17b2558c60640cb8356125c5958c6b18ce2f948c88c6c814b0124018c06f098e547a00bc21b01e206240028121002e02340488015216e05c41e282f1014a00c425f809b0176067a018c18901e2086c002801712420244160808d002a42dc0b882f1014a2d3c15980451d5201f4018802f0146032c7a28f2f1dc23bdc648842d038e004a065c18901963b747698edb0a1a324423b882104320f843ad8ee30d323b92065c02f01963bb47788ee7089e324411991e48197028c017807d038e522c42a881b0fe232442168f28806339ac7328e631cde3984227823300622004a454017802e062400280a582060342013c4db14b5005e078818902e2048425f81a90ace15940eb80171576137424b8aa2802f086c241856101ce15942cc84bf072601cc5a781950312048400292db01e2151c05280cb05520c5485b8017002a129c047893b0b5a0e140bd833f066e105c1e984970d5e0dc401b93592252062c55c8a9f150e2c6c013417b868620a431f86d10dbe4892065c189021205ec00240a58b32))))) (q (q (q (ReplayFast.packedGroup 6 0x13640d380930eba017453f8a85072a2a4a0d3cee51f163e6c7cb81ab034e15bc2a68a8a83b31a74358841b092e1abc7c0864100ca01ac00280e70de6554425481d905f23b947578e77105a3e5a17cc0930eba0fbc2fd805d15910bbe98d81f484b7067c34e86af0d62019c87786550906019485b8015011e4a1c17b831504b63dcc0b8829d07360b5e19084cd252209da14ec1250a720a1e3c5838501cd096e0328483216e0054943808f0caa0d0c035816b006208bc13b943b05dd08de56a916907a508bea3185b106b9078e0808f18825f19540328461216d0286877865509060d0c032806b000a0b5435886af0d3a067c117812f006205c413b841b06be0e4c15482652a0642dc00a808f250e0bdc18a8fb90b7e08dc5a08b0f1606297c97881a50142205443e412f845e1abc358865500ca01ac002816b050e04bc73d8fd11dea3eac14e82d6825f08bc32a8e7900d6001411b85bf02d608bc358812f1df6078c774412f80ca195435886af0d3a08bc0b582870c8201ac002826b200a3ebc12d8ffd024204ba135c2370b7e09ac40e870e850f3aa472e8eb71d6a3ac42df8530845f1a74357806b000a019416a8635050e08bc17c868f107e436c91c82c12636199a17cc065045e1abc763422f85f205ac14381c7033e05e4357806b000a1954188840f0d1e117c41f90bb045e04cc0518e8086230c8c41a8e8b01460c440984323850e071c42c933106230e0c7ff42f9833e05e435786b10caa01940358005006205c415490b7002a023c160948b10aa215c420883311921a3c76382f91d3e3d0c962908285f340bc9a083d51d450a2e145835485af09ac188881f110a541213bc33d251d095631980552a4108663d7874905f107360358005205a0734806418f9c3a386c0c78e2283af403481381cda04a32fc815413f85fa04fa0e2c2f72635067e0468091002a0bc485b417b80d6001406981c5033e05ec7db82d71d1105ee016842d0a1632fc245817b1f7907160698e831c2a0b5c7d8418f831e38520cfce151c36063e65f8e2083171c0c70a413f86860bdca6b91e7011d034e23b806b000a40d42858e23202e0fc482040658d620192036ca99153e137c54b40658d3a1aa4035800500ca01b4069819903024cf40c58091058204fc83f9081209a18cc0a0c451289104fe354819903164cf40a3846700d600140a2813f20d241cc7e38e3505ae3a6209fc13f20fa41244578fc8827f04fc216848b197e41b47e5854f1c7504fe8218e251f820b5c74940d38d5e119c10c86a90686034c02a892126360504269844926de1a2c249813d01cd034e23380650b4e01b435786a9068601ac00285f101a640d483d907f21023cfc837904d0afe142c23b804708a2178c51792e881a71abc1a185f108ce01942d3806d0d5201ac00280d320d241cc79b907520e241143ad95690c16178c7c6834921de02548ff40d388ce01942d3806d0d5e063c3d686a900d600140698f3920f241dc83595690f2e1d6c64180950f1e054c71b40d38d5e0d0c2f8846700ca169c036818f0f5a1aa40698f3b20fa4124ab4829a81a7119c35780650b4e01b40c787ad01a6412c238904281a701ac00286a908ce1abc03680650b4e32fc8368f3d0afa1d6c069878f02a6025471d40d380d60014228845d187501b603286af031e119c3d686a900da034c09f86c50d9e1e2412a819f08de1abc0358005038a075a0cfc5a7068617c46b9819f039a35ba12ac18101220bdc38c82f119721aa40a3814907d104fe10c834300ce063c1a9846701a611bc03680650d5e1eb4354806b000a04fc2c081c503ae051c0c0841f01220bc412a8497092a09dc0a4878f03aa0c8c9d5940707b20e6c5b7935917062e142708a6886470fa465c42f38ebe1d6c8004277831e01ac00286a908ce1eb4357806500da034c237813f038a075c2c0841f037a09560c0814903861e3c87483a083af16042d382550f2e0a140eb8f2d0e464f5a12acf571e623be47a38477047b01fc30641d781f616043cb8c6f050a095451b8a3909c23ca43ad84770c6632520e2c58100d600140cc81030b4e0714229872305964f5c3cb905520c6141c74b8655012a38ba0e2c06b000a040c0cc858103ae414482f905d1f861e5c3ad8477147207120ebc58108de01ac00284cb2a2a2acc1798655024104fe357834301a617c4036806508ce1aa40358005027e169c0cf81030b1a075c0e690930eb60254724865502a604843c78ac2839b16340358005020619b41a185f10e46073411e80950bc6425472685070caa3a8211ec06b000a19b482d85071d2a195404a8e2883af420c82790870e46178c0e6c811157d04fe35780d300d60014233866d00ca1aa40a3818101220b0409f90851c7e420c82790871f9a0a3413b413f830202441789335003a107c35780d300d60014233866d00da01940c787ad0d52073424b849503ae052409f878f1ffa0c8c5ff8b8d072e2fca0e6c1810292070c3c790e90c59067e2d38f411e563d347a78f4b0eb6161c39185e30691034e03680650d5e019c0c784670f5a0864354834300d64cf4a30892126360d4c17b82f10282134c0699569047901b603286af00ce063c23387ad04321aa41a1806b206a01b499e946112424c6c1a982f705e2050426980d30b0615ec7a44141a8c2019c36586d90dba) (ReplayFast.packedGroup 6 0x123406f902504e2475206fc08500f601ac002850d25763242060c6af0181034e44a808508f601940358005085a52d42458ec129063eca060c08b00ce0d0c2c9826903121a7404280d524a2107c23d806b000a00b40408065018211fc35885a123aa08640b1845d26360fa414e82c105e2020c402819f01a616041ed40d39d9a4014a718fbe8183009404580670686164c13481890d3a0354928841f0182070c0bc86b104d20214032869d00d60014069931b0582037c0bd8ecd20460794748417b8a16021403580050afa0f543ad88cb032a241c14686d31f79037e032902d203240ac761850f04a9034e134808501161a740c4847b00ca01ac00280d31186225406f863302f6075c816417b891e229c22290e51d99037e0358005204252d480a40d384d20214045869d0312020406f81cd07aa034a060c269010a022c012869d031201ac002802d010216949c881b301220b040bd91c5018240b4069903a82f702140408fb502f63ee2060c06b000a202c4028907112a069c36994b520410096045826903121a74042847b00d600140168081018200940ae815b0d5e37cc04186b11012067446480df031e07341f580d281ab021423d807b00ca01ac0028d451a9a356467184b10c661ba2012c08b02ba022c0c4859301821ac40339381083e4c6c1608269010a0204421847b00d60014016806502b61e3c15e910901062014404819f11924e440c7839b004a035409b418f8bba3fea060c269010a022c2c9806703120d0c23d806b000a00b4040815b07d2020c4028895031e494418d86af0d6203020d3d0170da640520cfc0651d823ecca718ff8833b01ac0028085005a40cc3289024831f01ac0028d451a9a52d425840c18086107c126815b06fe43841f1869281171ac4042826900d60014045818f018216ea0c7c08500d6067400240c1810a01ac002802d0182471404a8eea82fb3eb479140c180d6001404288091192025404280651d52422478c408b810a01940358005199a09a404581791242024416682c901823c74791817d1e31022e042806b000a06a423f8269010a01ac0c7808b0a22151435792950b2e110400d845d2636071417880c11e4a3c7c7758723051a2df418b87bd1779022e0458084831f05f40c785830d3a3c8a0c7c50f00d600140429247012a3c5c5ab8f2282fb143c042847b00f601ac00286330dd2030478b82551e4904be2cb8511095d041e1c181070269049e05180850a1e01ac0028047085a00b403d945d115a201441b87f904da473a06fd02f206e40ec1ea90268183049c042c6a904d2021432086af01be120c0b0819f03660614060849881bf1ac471181a7010a1a7406f818908be386c71082551c2d037e04280df0eb61d7470981631c31037e0be808500ce069c9c0812f0d3a101c16081d9031e3884369884311fe037ca2241d98ca6388447988a90da5063e32083e882fb02140c48e1a825f021435786b10d3a06240358005011e4c6c00a817d025e0bec85b818e82fb02440d88084825f04bc0478051008a024498d80850312164c34e86b10f5a1abc032830104f205f432a90ef02c2057c0d0830903b21904032806b000a0fdc11d81fd0afa075a0fecac300ba0eba0ecc06b000a019416a90050cce3efc1aa902c82fb01ac00280850d624c6c0be41a780d6001404286b102fb1a740c486af031d04fe24f87bb17fd04be04881af0109030634e818900ca01aca39845d011e1b54117837101cd028603e86e8810b021403580050d621abc34e80c1031e1ac40428e23014211fc1a186af0d3a03040328055071224840338277250e50ec84d8cd501ce4dbc24b955728c24c6c08981c5025e1ac420d8085027e16042c28de8827f4dbc23f806b04ea0e84810853511c904be0428e1b0183190404286b101424a542cb86af08821514288847f003601ac002845d038a4c6c6f28e1d1c46385c17881030b1a1c8c18b8ac107d205a409040a18d620214711808501421abc060931b05ea386409f812f1c3904fe0428684825f0214964806500d600146f28dd51c060c1c2c5840f098a086c4658df91c260c7447c86ec8183021470c808501821a743578065025e37b47298dd91c5618cc03e842d05d904be04280c10eb611dc050854525b61a74033806500d600140978cb11bae376c3058451123e178c3198dd3112e42c412288f5058204fc54e94a4825f3884286807d08ee00143078e1481831a7435786b100ca01ac0028ddd1cb6395472395731c61028634e86af0d620214032806b000a03042038e1b025e02840be8ddd1cb6391c03e850f03f905f6245842d010a01940358005197e376c6f783131c8904be34e80670686019402a892126364a1c1c4827728764dbc84d8493045d03067248ded1ca639546ec8e410c66123c0be847727620f52050cdd71bce389c717817d08ee18cc24790e511860f5471840858c820d0c032806b0906195487780a10d621abc34e819f1f02030424c80370456069c018812f02e20d7c13b8015010a0994047928716360bdc18a8236834f1abc34e80650906126401b822b033e43bc1a1806b0b2e09dc09482652aae2c6a060d0ef0d5e3e040cf869d0d621954241864100ca01ac00284970182096c15482fd05e23dcc1c78171011e4c6c14e805104560b5c1cc82ef083609dca8181d90a26)) (q (ReplayFast.packedGroup 6 0xb240258005296a08ec49082ad02f20b6405c803f00820aa40fe80e101b609c40a98300817301e415b809f059a42ec05c8165029a0c041389457048902e603c88950592012c00294b50476027c16690b7124207ec15682d908ee05e4081857f0332149415480bb097e048499f80e11506231c4668271103620f40a980b9035a0e54180404b8592027c1668079114e0aec03391b9007205e402594a3055d027e1f98079114e46e40bc82c9294608ec1958459068a0aa404f82d92a92079a107c4570bd101e646182c905060b3403c82b70c4a0aa410782bf060e1a9417e83eb070d083e46182c905060b3403c82b70c4a0aa42858307012a00148dc86a1065605e4130823b05ba0c0a03cc30709020a0c166847900f60b2447688c30a4a0aec0338189002e0afc04a8589000a476434a92c10d420cac14a86a505820a6413882610476112c17e848d0bc601e428683a9085a0d9443a85b90eaa0c04318820f0cdd0c1e14182cd0592230c29282bb00ce0b641d082b70312005c15f8095000a4b041958399052a09c411d826108960c1c17e86990b32090c14c43a185b20a0c166847900f60b2446188050576019c31282a907420afc04a8005086a46e4195829502f208ec225842d08d6132c245800125c219148d643a18c4a0aa416c850b0af64e241c3c15b06010a0e16488c305060b6423b8387056e0e841808165267e0aa21d0c387056e4e2c21d82bf02b20aa21c3c5250312005c27d82bf02ca09c42c4821106010a0e440807321fa09140fe8283070e0adc0c486a509f60afc17e827108061d7c57e438780e60b2449b857b0d4a1a8434a82fd04c20a643af8590855b229c49081790d4a0bf41568302868b142c2408695085e23c42478298841f0e4c03982cd0d4a083a157c4590475083e15a847904f2083c15781fd006a020c4058859048a0d1402483f2868b07f404782c125160c0e34a8298841f0bf413c82bb00ce0b641d08035041e07f402491b923b20d1494384f7040209141c3830304e10e868d6880911920c1c0a78270873f068c1b8439988b60a521aac09b1d520d5478540c3831e023c1b8928729ba0d3c19d819d018607721aacf511e860d5477a41d984720762049c093075d0e5e2d783b4827f2a84590405780ae2ff409f438d87da1d2429080e6860b14441824025804a1c5207cc02501f1080e012820286ff0094221420b804a082a1b4c02506d10dc6012853a80b3009402c419b804a066a14bc025052d013e012804e86cf0094310435d804a1baa14fc025053d0d26012937e868f00942a941b5804a06d21a1c02524f10cde01294d0865f009423941f7804a07da192c0250bdd0c8e0128852858f0094163431d804a432218dc02506490c4e0128cd28623009429542a7804a0a9a184c02519950c060128fd485fb00947f340bb804a02ea17dc025290d0be601294d285ef0094a3742f5804a5062178c02527690bbe012918285db009435942d9804a3f8a16bc0251fdd0b560128f0285a7009477f42cd804a3832164c0251fb50afe0128efc857b009469742bb804a34aa15cc0251e010ade0128fde856b00947ee42a9804a39f214cc0251fc909d601282d284e3009475c426d804a1082133c02508490996012842684c700942114261804a3f8212fc0250575096e01282b484ab009415b424d804a0afa124c025057109160128f9e847700947ec4237804a0982116c02504cd086e012825e83ff009413141fd804a3daa0e2ca5500c22a1a013c027038a07f459340798e4601e20fec4e1165d027604e81fd159e1f0c54a41fd8f6a1ef45494195804a06520ecc249123d075e2df829315c107367338f0f0a063c42013c02714b9071627984e71649009e0138a5882270df408941a9804a13cc80e86f115ae2b646678ae8834f009409b901d0de250dc57285f715c5067ea1c83b8833b0094106936908790656ac090e30a7503160629287183e4da20c7c02505b103161a9805326ae08b4062811082f73c547a38ef906aa3d5a093cf2f1e523c341aa8eec823307fc1c6410180a6105206fc02506760d1c21340b7874602dc04840d58206040473640d38742030606087bf0f721f1461440c181821ef43e18c8e818330943da8c2681670094059408b8d363c62042cbbd177e1efc5d5406b88f60a64497817923720f9a006cec3204a3fec006900c804b1aa401240658a6606bc472402584d2019403583430116062403385930d3a0354928833d004a037c06080850a12142c761847f23aa039c3578cd506e21172042c065010a3b2c3198ec101be11ec03d806b000a12ac75f82550d623b32060c26901161a7401280df00ce0d0c2c98189010a0354928811908f601ec03580050a1e03047428e8f0c661ba474182550d623a42060c08b004a0304134808b0d3a021401280df00d60014016817b238a049c40280d3202905ee042847b1f7a18cc0bd412784d2022c012869d010a037c060848f0c6611ec0358005051a0d9c0938ff7201607940b1900c82f7021403d806b000a3ecc3748fb081bf019c1a1859303120354928811920663a2406f80c1835e2482012c269010a022c34e818908f601ac002802d00ca0094060901b20663b1474480df263624847db82c102f253ac0708ffd02c6409206fc633031201940428ec5203611ec035900f085a) (q (ReplayFast.packedGroup 6 0x8e2888049048a165c96d92872366122401d824f023603240118110849f091423f81150d060124943803b29ba01ba125ce131baa0e0c701424786760ce413a41f5807a07d40f8820e848b0124047423ba9ba065211cc497045b012401d808d011e047e10782010009029e2198ba4813f06242d08695013e029a02dc05b023d086e02d822c83ff016c10d407180b607fa002c0710009083e7d0800480df01bc002407780ee001208ec11d0009046e08d80048417094c002420584ba00120fec24b000907ee123800483eb095c002406980d200120f8c45b0009045e08b8004807300e4002403b8076001201ec03d000901260248004821b1ec408641e5a2060c5a0f0c5430539075e2cb81f4821f1a5408740658a6e0192008c581002107563738176818f188c0634107846a075a054c28d020d013e054804e8097012c20d41138e32044a0d6c09b000104be23f812e833707541c740f789b603da0c8c3bf000105062e48000826b111c15341338cbe0e5a098c20f06d104861ef80008207025c0004071809201c2037c04900dd03fe0c481911d5103b611c800081b70dcc13240cb870a3384261407980aa01e204ad31b0d06025205cc05b00c2017c53b8a5314e60c443dd8a66813f027c49040a78d2a5184019837f031e493a04ad31b124201543438079a5d61124249831f2851013e00e80a70711012e32b83a4805b4eaca0390e926724f7c1f180d8802f0b5c0c482d2801345f4a97400180021a5c13080010d320bf402582bf005a08ec164844d0e4600240028103002d00261308009056a000434c82fd0592012c15f858d005a08ec226847f23b2119415b84cb254a09c4017c6830d3d005e02582bf00120ad4000869905fa0b242c6802d0476016c16585df056d000601782d9005a08ec00482b508fe0a643198001000a005c130814105da0b042cf808f28e6126200bc009056a005c1668299005e013c0b581e8809f002415a86ab05fa0b240008005005a08ec23f82b708de02dc142401785320004002804b002d000601782d90c6600b411d8009056a016c8ec804f08b60b04164844b04c2485466285e311fe0adc102880701da000416683252359012e01782d9005a08ec2168009056a06240a582b704e2012c34c86ab0532098431985e300f200148ec84a50582082ca08407983120adc00482b5029609c4287807d005e0b64016823b0c1e0584105404b80120ad4025869705fa062415b85a123aa00bc016823b05760b24237845d099616040b08409062609245cd404b85fa062415b8009056a052c138850f23aa00bc01682ed08b6066a017c2c900f20adc016823b00120ad423f86a508de0bf405b802f057e168434a804a805f01e401782b680f300b400482b508fe0aec2cb85110d2a4b6c3528033116604ba025c4cb18de0a62017c02d0476002415a84cb0b061a84352826105fa113400892a50532093c138402d805e002415a8151005e0cac002804b048a002415a869505b2059c105931b05820b34016827129d605a4180404ba6360b04490817900120ad4164802f00960adc02a847f0532123c03c81510d4a09c417e850f0b021e5c914855d0c62235c0738907063e49c433d407980120ad4025802f05f2115c1308055250e4c6c195800502ce019c16c820b048a0d1c207804303f900be004802f000a11647e9804f053100be00482b5005e052c15f8155017100be02582b704e2143c15480a300f20c0400482b5057624841648179026620c4419881b10120254a1085a1000a00bc32784a902c20b3415082d90d8600cc04fc31f06fd025613882a9014601e4180804b056e143c4908179026642ec41d883110360b2402a82bf071203fc2c1954f01ea06b40fe951d03ee001434c8095019a0b3203cc009056a055c4908009056a058c025805504ee158c1ce8370809724840c482bf00120ad423f8251000a02e402590bb032209c40bc8009056a059c15480a3026205ac06d404b832209c400482b508fe09440028189057e144408a859700aa0aec033881700960b340b380cb26360aa413081f10d1600bca0484490952133c2519291006605ac09282d905da0c04135877903fa1b8c02094de8097062400bc095057d002629280792176012c0c482bf001208ec49094a102f20b2413880170a1a04d41958005012a04841664009809601e485d809f02f20644138807d0a1a04d40f08299091a10dc16c848100121584073863121ca091423c838300e60b32004c0790096027c0c8827100fa14340f08299086e0b6424090bb02f24d4c00488950932112c35090cf04c1078603c90bb009605e40c8827126a6000c286923b055204d434c82fd02420b3434a82d903c20912090c16501b70c041c18244813f027c16440b9812a0b3204fc08d002a46e4002804b03120afc03c8525002e025416684fb216e0594138827906020bfc122404b80f2229c44a82b7059215ec025823b296a193400281792371012e15b82c90af602e4166804b057e027c28580790656001401682ad05b21adc1c3409f81720b3415b850b00f242ec154809f04e248ec0bc91b9000a0794164409f80960afc15b8079112a4ccc99a800500aa027a05cc04b057e0adc03c8895217605640a382a904e24d040bc91b91242001404fc23b296a0b22025c2b700f222542bf809f059a) (ReplayFast.packedGroup 6 0x4c4006808b0d5605ac1a681e104aa031c04d813108de05ac355818f005a563c051c4970c2e187c31580d3018a239479f408b831e0034009802d048e563c02c805304ea0fe41a48483010e04c404584a104aa00c425f83d108de06b424b86ab0c4e2394186408b801a004c016805900a609d41fc834900022d3c24b86ab0c4e08c4069809b1e4901b600981ad005901661238483010e063c009802d000204c4006808d250e0dc409680f905ee53741a7822309f61af41c880af02ca059c25080c329ce172c15186570a361664a87809b1d52187c2bc8483010e004c0168131001a06d4093804700ae3c92023c44f1e3100b60248245007207c49438697004b53741074013801a120c0098167004a01241228039011a021c0aa80e902d60e240238115005a1a0c0854025802600342418025169e43fc0aa81ad005a043c30384990af2167c29f853305de0bb405b8f2523a209dc39b8057011619cc80e402d82aa01040b3809500b100960098167001a01c400094f70252060c0d68b0514be078c7344013801a009425080470062004c00094f700e2026c25f812902122c145944025801a120c0208b4f21fe028c012806d00621a6404a86070932038c2bc802d0f1e099c000809b0c0e3c9402b808b1e3d01b62418505012a181a012c0a3000201040068483026a0334303846f09320bb43f287e9004a12fc03680ed01aa091c07c9357043605c458c809b021103560c18607000203541558171a6b20486228900a81ab12cc2d18f1702423baa036c4bf0306181c80e80d526b201b2012c0a3026a033430382ed090612643f2822b031e000487f8b4f008200340da814d009e0e2402980250672563c10d817116360d520b8d0eb23b6036209ac0a3008204d4241803106ce51cc303808d01860cdc10540a3808200340248245011a4a1c05180f906e253740f780308147003434c921d21fe0104024808d01d2091409a8b4f0906099c3c780a3071205c40f582cf0e6e06742b08256833b1c6c0698d5c814701240468245090604f412b4047801a06d40948255216e00e411380008027120c0248039011a4a1c04380e928ed00360ac814704d205840068013008e005401c808d02f23ed473c8fb301c23aca023c483008d004e0ac8147031209ac0518fb51cf23ecc7db8477050100360b08147031209a40da863504fa004c5a780a3001a09040ce81c70a161434762419d969e09041108477090601040008147031210bc303861f0c561a5ca53819d11ee0c3c44188c90bba0a2c1d684011d99090624185a509321aac30341c781ca0002006c00d2031039623b82212376529a051c041009209140fa808d250e0394130401384d2058413e848302b2051c0c480130072011e043815f04a9004e2b980131ef239d47bd8f7f0a063df2009c63500fe071c12084770026406c7608e852016142c051842d0916011c919401380263a2472f80a11d05004e1408ec5201e028c648842d008e004a140c4ad0a0615ec28583571d7d090680c90251d863a1c80694b5014610b4023824084fb120c0ac814702624c6c49080a7058205e4135827129162154420868f1d16409c80e80e11d8d09c673a8ead1ef603847be426b831202540664261a9ba09760d7806e81cb120c34c921d21fe01040ac8147009209140468185035e01bc072833504ad089ea7b8071064e2b82105c48306ce181ca2f856915a6039a0f7c223019201ba0f5c11b03af082c03741b5864a09e485b90ff007200040da829326b60a040af809b1da506d61928279216e00e400081d704fa06d480041d7864a09e485b8039000243fc7b38227036b057c623416988fe04542cb851b03ae18fc3bf816907ea4a42074c33d01de03a40f7806f03d606d212bc0e7073e1a0c17641118f2e178c14d87c5191902ce000809701360444059840104ae37943d8807305d9095e0008111016610043d880090136063c09884d70302098412b8f4f1de609747fe42619e1a3bb412e8f3084af3c8c1428f0f04ba3bba088c0010136025c3d8803108fe012c6f2816b04ce0444288859723661ec422082ed07ba034a128c10106e102ce000809b012e02cc6f24181800205fe04d80971bc902ce00082510f62002404d818f1dd60b0c31b825d04ce095c130817f2442060476b89090d4209f443280b305d509867fe8edf04fa0b0c1198af284bb2d3c78e817f1db1095e000809b1dd61ec4241927f04ce43f412880090002026c0c782c31e3a06063d8879717920bb4123862b00b60602128c00101363c8a0c0cb1700ba2a52099c26d07160e6a065c049011a0604a8d849700ed008e12b80230a2e11fc0738245093207c434181330195008e28b847f01ce09140118257093207c434182ed0fb6032a011c02304a2385c1308257809202340c0859f04ce091428b847f01ce097c24b868304ba095a130c2450a2e11fc073825f093207c43418049250e0914130803d0475098623e8cdd1eed097623f81250a2e0a1a065c02304a2145c23f80e7009202340c09287048a385c0658275048e0fa412f83852b0a546c1d5859f0e65095e17681f504ae31149cb807684af0e6c709425388664dba128c47f009202340c684d70262029a011c0f1031205cc01181ad03123792127c3e904be04da0f4c3ff28a64a42087d295021e181c088c6a103d1)))) (q (q (ReplayFast.packedGroup 6 0x8e07980cb08fe029c0249287048a001c006869929ba01bc01d802328aa05a42444023800e00340798049250e091434c94dd00de032c01d802b048e00bc08a847f036a010410181570d3e066c13680230c621fac3aa90b904d1045623f80ff022a1a64123945303d256141014115800e0bb439b833d01c503de67b8e1701320af2079c0cb009203ac08a80f301ee0dc208ac0eb01960914091824701ef00bc071c47f01c61262079c2450446012406440cb80924a1c122806703e21a5c1b894dd069e01dc116951a818b088c1ac951a805f167c2cb8049250e0234122847f000e125c08a802f05d902be04c8000813f012409480f3007a01ba019cba3173a2e545d980f71761004604c8e22800f001c0578103013d001e057809f0d2a121401981890d42032c8ea844b0002001c807902f1f6e07e481940078066012494382450d2a53740638275069e121406586a129b6088c06286a5021e06242378219011a47542d0814b023a00441ae800701a63a4208ec1630065045e01d806e802340147ff8ff71ff20044801400782f2000408b811d202e40540039010823b122c265811d1d9641042c08258823b545481d95551d99045e0009023203a402c81087970802178c0d88c228067121401980cb8d42029a019c04901961a940ab80328197045c3528267052e145c0248695090a091408781c1071a039c1cf928702a2091c32e865b0202546c06580d300de401401e83210265045e02486a500671a5401940af8d2a121435286a102aa02bc02480c3014e00ce0468203006604ba057c16b02aa12140cd86a10d4a43f4039800100e253dc0b08267015e181c088826f16022c1c2008410815f05ac0aa816721fa01cc34a848500aa518498d892106fe0cdc9438203048e0c7c03c822506420f7432e8132813f027c0248695090a385c35086a5014e0234019812f015d0456a958277000a01dc01e9268815f387470a8e1b1c42004471140338e3e55b4182861b093a00ca04fc6a10002027c04d8de4813f027c70e8e1508a2000404d8695090a1a941158de50096388471181890b42076470d8721015d043e350810f048904469ac81212039011e0238f16821f091c39b410b80a6012499390e306da086a07cc08f011a00e485b80f901d2068c09e838881ff1f6c9e940e586fa563a071c09508fe181ca3982450d061ab434f838881b702dc340811481ab041413240cd820a036a03fc1f100fd031e01d811700dd031603387810cb6198c10a83dc818701240469287048a00e413040b5840a07f48cd40b38076045c00240af8bc603b43cb8111168e308c1b98088815343f400640a38c820032050c0730019022e240866101cd0226080821a80ff003412f818928e6023c943837129ba072403f8607007a01bc11d8207022e329a03fc08f06e208a4046818f06fe3e1403c407ba9ba0822001c163000501b60368d1e802700f4009406d896235346a2842d003b122c0444003829611fc0c4800d036a097c1c7801d009209140fa80a7011a4a1c160846f02f200b423d804100b23edc7628ffd0c6a53ac1c18003268d01660c4846f0296168402c8ba117561524036405988f601ec0c4846f23aa112c0a585a100fe26745cd854b0aa2016402d858101123ee47df84690d323ef2044c63525a648ac44b948c80ff1554036c0590996016e7d98ec101523fe202ccfb11d7e02a47fb40418d120862016ce1b0496385c70a84cb16cd007623f814b071e47542d08189003a117c23d8e1b1baa380c1258e1316d200b46e780431c2e160471186990d560cbc303402d8312386c000842b21ba388441a8699110a0cb4711401d8002052c0c481031c363754701824b1c2618d400e8dcf238210ac71186991c4100760a58dd50312386c0218e170142385404a832e802704740eb400d80261a5c009802d001a120c00e8015007e01040479287048e53740368059009609940c7805b00fe022402f80b501662c1c59187bb0f6e2c7c866813e811329545328f250f6e1eec53190cd14c101fe000823305d2017477280b3038901663558012803b004c01680010136004c0008131001a09a43848059011200745a7816502a600c47548eeb1e3611dc2868ed91e3a3c8c24582e2803b004c02c801d0d5602ba00ec08900b2003400981310e120074048802d000209a407f8ea9029a01fc0e68ffc80ff3c6c7758f1d1e4601fc245850b0c8d0226006801302623c5a02cc0130262003478b801d012200340c78155002604c41a6819706820d2c13b8483010e05ac12a86ab016e099c2378167005a060c0f0808f003e011c02c80c701450166006801d012205540098131069a09dc24186ab016e05ac1338167005a060c0f080870002126415585790a6602d40738057070a1cca00ec483010e063c009802d02620034123805900a60bec1a4827507f2022c24c86ab0af20f94036801d02ce05540b5853300b6039c1c287331e2e011c02b9005016a1044540401d80da120c04584990af2004c355805900a60bec044801d0262003413480c302a63aa47928f1b00fa14343ad8f1708ee14b40be88c2818700040068269015e3aa40a185091e36039477540af801a004c098870904d206d40bd8127091a3c6c03e84770442530a045c05900a609d41fc834106960d2400f82470906021c009802d0002) (ReplayFast.packedGroup 6 0x1a240044017800600845c0802d00660604025808d00ce1ec402c854700624b6ca2a8173002e2eac2b28ba100a232e438c823880a30e4c0c0803b0162012c943808f079e2d840288a77000a01bc0d28823098e13b45de40518076019c3ee811b098202f45de81dd1732137c07b401780062e043e181ab00a20ae42c3801680b3000c01680210f6201642d38baa80b3000c5c087c30356014415c857d05a900ce001802d0096023401087b1090643fc85b8039007e000401880b700b22e04174803315d21264315807080b3099c18d81532aed00ce00184830f6242dc01f8031016e00e400090ff005a00841748ae9092e04049ef81ff171e0de405c402d805a42dc0328015066600ca016c18900421ec4016803300b2125405b40598002019c5c082e915d2125c08093df171e2ef402c806b00ff0124199406b8206017c6618a7706f2494202cc189030e4a1c6e280491742040c2748e16806700040c480210f6200cc992800917562e043e18050806700040c4802100ce1ec401982b116ee1c6c004930505d252cc1d3837b15bd00ce0c4802100ce1ec402c87bf0f862df45c08719001202dc9ef849329660df401940598002062401087b100a24c145bf87c505d22eec9ef8ae680a32efc5c087c505d22ef48b18ae8805b000c0c480210f620414028841906ee0dcc1b58375037e0164035807f260a1e3c53b8bbd15d22d84331805d09fe0824016407f95ce29d45af8bbb00ba13fc009802d818e00b47bd406b800606243d8806b1a690166001818900421ec45d5805900d7002434a83f680b32ea49828baa80a3000c08281890042019c3d880511986386470d9251296615f49ab800903722eaa028c10300920182020c18900ce330c70d94b30f2e3882010c0030042016403281890082019c0d881bf011a4d5c02880490206330c70c8e1b082615f416f8e1280cb42dc00a80618362023202cc003004204143d882670636012c046805902ca00c4a3b40598006012c046808f00421ec406a8375019a037c18d8105030201dc03781f1092600ec12b80310549010601087b100820062025c015009242dc0c040418006008408287b103620f249ab80910f1e1a5413a40218f62008402593df197601643dd804117160184032808900be0de453940658006018424a917727be2ebc5c5810100ce0124122808d04ae1584032831d040206dc87f871d061217e45da406580060124080824504ae04949ef8a73000a069401d803d046e0db45ae80650e2218ba032c0030d961c142918b97266a08fa030c003092a45dc9ef8b8b0202019c350862f0d8a1c1c00082e116a20184024822d011a00c405a85a680c3017c539820106f2023499381fe80b3000c01087b127be32ec8bb804b02021e545b88b7d0f722de48818603092a0164350823108c618bc1c98b730e0e13d45aa88fd263e073c48c8913114221a422a835b03fe0de45334059892a4f7c5be8b7100ce40745d281110a0213a4024824514ce2dd4046871f0401012e3d8862b092e01045bb87b90f6a2df48928b7e80831edc3de87bb1752458c5d340218f2a1ec4010849700821ef43dd8ba70c4e0792020c0410f62299c56c8b7700ba1ee43da81f116fa4f4c5bf40418f6201045bb87b90f6a2df48c78b7e80831ec43db87bd0f764a8c5d44021806600843db87bd0f7600041748adf15ca1f745734021800600cc3ca87b115b22dc40308049041e023401d803d006200845be87b9220606dc2d3402180062dc40308049011a0914075879500ce1ec40898ad5042608a45aa8b7b0c0201045bb84990f6a12041c080fd0f1e557c1c9802116f101060db9510806701dc000803300ba0ba40e2403394a6017c56d402f816e006e02587a500361a242b580908047000c0c481d480330f241334007801a3792001c0190002000c003800d02fd000e0038023000609a2011c00704d2001c0068022805b074c74240238032000400391d517f600b46fc802300e2058c70e824d020d008e00c91d5004638840c48e1b1c2e11fcaa386ab08de385405b82851c4500b608180188047025434b86068033001c024801903120584017803b007a052c23f91d5048a008c0469287014e09a45fd8289058205e4956804102c60c5412f802d00b200cc7db902f086209cc762405b9c2e3b0480d8af71d0900ce00081891ffa384c740806b1d7900be00c81890092008c23f85a1048a023494380a7255a0104017803300de040402d807f013e1fac0328256813f001c00c803300de0404134802300060d0a03fc03300320624011847f014e012404692ad0b4200bc02d854111c9016e0038019000209a40a581610312385c760901b00d605747424033803201241d9402f8032012404681af000e0064011802b0d3247540b1824500de0dec03f9268805743a49ef806e804700640f891d48033001c0da800d0092019c23f8245011a4a1c0bc80cb014e03cc017811500460bb490e80e304ae0cf41a8819301ea063418d85090a2a144c185801900de077c0748237039607b43718269005600b402d816d0976093a015c775033d006600380cb01e60124046802f00460bb407180ef013e09140c6847f243a095c2898515063603d41a8868301b604540539129250e019c0da800d003200ec01e85b704921b8c0b6877501a6067c068870d0065)) (q (ReplayFast.packedGroup 6 0x57c03981910b89005600282790f62005401b81b509021a84017810b005602340808209121a01840124037800a09e487f8037002a001413c81b50d2a1a840ca81010055009600b81b301a5008e00b80d3092e06041074015800a09e487f87b1036a120434a85d30b9e173401780250046005401e808f011a0dc4123803f0362037a01fc001002e00140c0809705ca010408640258f6200140da8481005e005c34a81012146461c1b8804900020224123837301a6125c16d80971c3a0b9c5e18afe8047001413c81b50d2a173c24087b100460dc417a91e7121a0094082836b0782098a012c0010f6200bc00b800501a60b941738049092e04445834023800a06d434a818f090217342e98053069e072401480ad004a0cd40114025800a09e41e340238cb2039a00bc00504f2008c0da8025243a040400b86630329005e00b800504f2008c87f8037830200f2012c003004a00140da8481024a1ec413c802322ce00ae34a810b06e1009600286a10369008e002801f000a06d400b8279216e01cc01c8001051e06b476c401b853e544a00bc005002e006c00fc00102823d8413f8df88037001413c87b1002e006c0da801f011e4a1c1e786950cc601ea00fc7b1000a005c00d81b504f20f3c33193268037000c13c878f0bae1204092913522a21a54104932704a1005e001827902b243fc85b8147002a00e40af808d02f2064413840058006005c3d8801b03120014082801f097e0f140d881bb037e098c0e8808d1b8a01641bb804911ca406c80c8ff90afa035a010c0031a9a35246618cd703ce351200fc005002e006c00f864102b24f2a00fc7b1078a06c419180910d860d22002c023092a0012004c0031c3e40c4814901f03ce3a32002c0030036019c3d8818900020084002802500121c6ca5980230906005c2408249264a1eac36c86c70dae43c412f814902b60c6419e80090906120413486890d2e02440478179002a007c39785d500b608341bc8f5e804b1ec406982e927be024a002c02309061204010801b002e00ac024808d004a12440db8005007a0922012c00300360084011802b009202340bc9335090612040c480251832124c13480b317fe016c25f84ef1811009600d80210046120424180250056000c024808d02f24cd424084750312124c13480b30eb640946688ec28057120c24084950206009600182691c2e38642c3920e8047008400d8189002e1ec405b802301a6030424b8057005600dc012805f037a2a443d98a94806f00ac06984970182015c3db87c100fe017c0de8acc8057034c03f80d3092e030402b802b00be06f456787bb159500ae069802500be06f4549402580fe034a011c01b0042008c00186fd0dfe1b1c37286cb0f62498438c8189016e019c9ef8025005652cc39b93770bea1a84975826908de00dc3ad9019204a40348158285009900de975803716662cb45a2874d164100de00082e917fe30445ef8c1d1842076c10b84390b7900ae1be872d00ee2e94088813f00ea1edc583805d0389009600181890c4e51cc39b808f266a0cec291825680471ec400b872f00461a84006825e8047000c3d8873306f60df4397801b0312005c00c81490d42189c30a815b04d201dc97592c90206385c70c8e1b0502373a010c0030f62068400b401b8006005c3d88021004600648aa8003005600c43d884830036010c01f80370f620124122808b011a029c0124037800600ac01887b10906006c021857909f6000404d8051092e00dc023805680a3000c000809b005600c43d884830036010c27d92db0032039424b8037008e000c3d8933927be000409f80510d423c84179875d1e2101463d892610e42501c16293650f6e53dc5834043890600643d880590932034c26386270116024c874805d013900ae001848300321ec42d380b700b2126406984c70c4e024c874809d00ba00e401540238042005c3d88023008601640c080030f62169c02880650116034a02cc00322a9010e07881810066091401d80590156010c0249287048a019c12f825b04ea53742408225069e01bc9c980be80b301ac021c69504bd008e01080170046010c0c080670f62021438d8058810b1ec40458049011a091496d8067010a029c34a803b013e09240f582ce814f034c2b08495043d02163d8808b0076021401280d2811700ec0338719005607c4116402580924a1c122849700490216024808d0f6202142b0808b0006019c04f822d092216b4073409f80061b143678788810b019c3d8866905da07c4116804fa36a1262021c023009e0604024928700860914035c049007600a411183708087000c03587b10b4e008c033921d0d2a09240218181009207d40f5808d005603a4414835309d6034a035c0030046013c3d880b7001212040a782490796010c03587ab21e20364a958689012101ae1fd82d10121008e035802303020146028824480d70f44032c003097e1ec401985a7009601940358c5b0f6e3162035c7bd0f863192032cc0b18121ed4601404b800602ec0848099066100ce0018030805b000c3d880d30062169a010c0170f620bc200cc2b30019005e00187b1004200b40198181002e0354066837706ea01dc037803b0062169c00c8085092602da00bc003005a00cc0c0804b011e019c3d880170e36014401880598036124c11640518f62) (q (ReplayFast.packedGroup 6 0x351402b844b0866402c7d981f9002a4082006c05900064074006801908f600047bd8035046a003c86f80828033004480f400d8006004400d4003802200340038019000600ec01940038016001c008805900060064a2a8015004e10cc0f88e15031610b470f8e211baa11dc246807d0b81009e0028049000e01542cc804f00ad006600f80191c35007e008800c8033004402d80031c3e11dc2858e1700323854216848b06c2121c468401980aa001c002825308664bac07a84d30dba1aac9948048802b1a6400240118d4a0016024800700aa0014013803901520044017805703e200a42198045009a003400f827b0d2a00aa002c055000e0124017804d000a00440fa803d0052015c2258433008a0054023801300a200ac0fc801e800b01340028099008d001602d8007009a0a4401f8479006a020c40288a7031200640028031006e0d8405984330089016e0bc805480b30b04024405580160232024c0070489002e02480078002016c003818902fd001e00080970016016c003400b8002002c3208097001a385a003c0070016016423b8e1b1c2a08f470140078002002c32081ad012e001c02a933503120174490817926360b0404b80590016190402d8e171c3a386c6ea80e101da15ec6e7815b07d2384c00788610421017604b800b0c821aac006802680b7028c0054059801619040068001012e000a005c803020606b400586a5004d002e35090fd0d4a011c008802903120564005405780ce047a029c06704590016002903480170014005405180ce52ca026c00505f9012e033919a8007000c70c4047800a3c92022c005202d010e00190268083000c78d403f800600148164037800a3a42018c005204500be0028d5c805b000c6a4402b800a4102014c0052075007e0028fbe801f003c1754011800a3e1a007c00f035a012400f803b048a4a1c008827529ba07ba008c6990021009e0028e22802b001400a401f801e06b40078199009200cc013801f0019009e00886a5001e0664013950d0051009e001800f0332012c25f81a5004e0124046801102ee05bc09d812b00560f2c0da8a6a8057003c0d28a8307fa29ec01680050726003c0d281ab154e0f443e88a6b15620b9c98e91fb112500a600180eb001e0664091836f00ce0914024808d0402546c0898033250e54ac02584bf0356009c00883fd02ee04f409d8139005201a4015802d84920f4a015c39307a206d40028b5916ca2e5c56e8b8307ae0ba430484b680530124046824500ce047c014843308de192412494390ede16d40da80e709222e4a013c03300920234943800f033207d40d28027005654ac008803d048a003c0cc80178d32005a015c003007a0124046806703ae01bc080921902dd009e001804b097e1c7436286d10e320c24a8685d5155a2aac2fb8aa8802f0124943837129ba03140374011800a0bf400781f7002206b4015401581320bf2007c003000a005c00a8d5d205a003c03380271d22056c0a29005005a201430981031f0e01240638013011a04048cd402d800600147669005058e40b417f8fbe804f003c00b801500020b9c00cc003000a40b40c4903503ce408a00ac00f0102005c00083fd0d4a00540da802505d20062012c0c700924a1c122869929b900660018049266a05d425f808d035e06140bc82450b4a1a9403381890042002402d80190202466c1bd8f5f026e1b641e891a10ddd006603b8027086611ba00ac103001f005c1fe800f02b2120c0a38015003212642258025005a070c04680fb02be01140548241000a00047488ecd200a018c7c3402d82f2000c0028159028e00941208e91204640b40708ecc804b003434a80c28033001400181890b4a3a448119035205a405c281807e802b005c9c88003000a005c490818504d600940ac84bf2636051c241800103120ff424c80950866115c117835f29ee01c400a80790d961b64980801915ba2b7c570815f035e046437a832914a6069c0d480ff0785006600c865d04a9003e0028003002e062470c8e231c361a94134802d00aa4cd46ea8e170af6003c04a8e20801f24840bc931b058211dc285848f0c66003c24788d111fe156ca1284c90bc2517a007c82f001e07ca016c005002e388c35282691c2a00bc6e7802d1c2e000c0a28dd50312386c70c857b296a225c462815b0422384a016c0050006005c0178dcf1c2a386471185a50d4a09a423b81891c36142c6618049048a031c70b802d011a11bc10e94010af6132c468815b17ca231406e8e12805f001400180171c2a388c2d281891c3638640588e1708de12fc198934c805b012470b83630119005e00b8393005a02846f2402d8002025c0018001005a2fb4024808d00ce3c6c6788023045a39a4a1988052176033c78e81e71e31008e22581f108663c7c78b80231e4607e4775402d802e3794015c4830072006404340178002001479280170d4a025c00340178006005c003808100924a1c122802306e2537411181770092032408b4023800a1a64792401f8d4203e200bc0050bd50056269945e800b001400a8025036a00ac3508049002e03e400f4017800a005c00a80250f6209e40da8695005601241b880df250e0914a6e8481005e00c4087802d0076008a018c00309f200c2015c001000a06d400a8025030206b4039828f1db1009600081b5003e) (ReplayFast.packedGroup 4 0x120124003800b000a000401e80168003007c005800f0002029478c4001803e0044006800b000e000c1448001002a33c478e81e71cd2008c029400f8016000c00c8000801b03c4004400b8012002c99a4009800a1aac0018013001a002423d800e8013004400f8007000a0a240c480250011003e008805b0006007c0038005001a004c1448189001e3dfc756892f004a39d2007c01100b2000c00f800d05120004268880b10c62164a458fb900b208d4007401380060004009801981320102009c01f0022016c0018007001a0a24000801308f20054754850d004624140298e68802b026400140138006003419f834f046e004c0578cf08027001c008801f0312031c1448020801b000c02c800d002a11ec00c801b002600b42588ce3089a14340368005000612c401685990d32090c6ac401380aa01240038003000200f402b80130132008a009c00700aa00f4009804b03f6097200dc04900aa016400380030002003400a801908f600f40218d511d8e015c286844b08663ee4808842d003a02bc81781890045006600881b4802b004481b80111aaa000402a8049000e000c008803d00ae10cc22590131f7607e400a903c801b407400680550092001c001803d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35358 : (runProg 6 (evenMask 217) (s35358,get4 s35358 0) p35358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h71 h78 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u71 Z1988 71) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s35358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R (R Z7694 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z926,Z4564,Z926,Z926⟩,⟨Z1621,Z5716,Z1621,Z1621⟩,⟨Z2657,(R Z6960 u85 85),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3598,(R Z7832 u108 108),Z247⟩,⟨Z1099,Z4992,Z1099,Z1099⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5851,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2834 120),(R (R Z7238 u34 34) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z580,Z3821,Z580,Z580⟩,⟨(R Z1248 u72 72),Z5353,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2243,Z6338,Z2243,Z2243⟩,⟨(R u121 Z2976 121),Z7428,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u71 Z752 71),Z4280,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1447,Z5463,Z1447,Z1447⟩,⟨Z2441,Z6710,Z2441,Z2441⟩,⟨Z3201,(R (R Z7527 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R (R (R Z7752 u34 34) u98 98) u108 108),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4624,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z5745,Z1653,Z1653⟩,⟨(R u120 Z2686 120),(R (R Z6999 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u40 40),Z3656,(R (R u8 (R Z377 u7 7) 8) u40 40),(R (R u8 (R Z377 u7 7) 8) u40 40)⟩,⟨Z1115,Z5019,Z1115,Z1115⟩,⟨(R u121 Z2102 121),(R Z6002 u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7285,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z613 u108 108),Z3868,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1354,Z5380,Z1354,Z1354⟩,⟨(R u101 Z2322 101),(R Z6434 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R (R Z7450 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u8 Z786 8),Z4344,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1511,Z5487,Z1511,Z1511⟩,⟨(R u104 Z2476 104),(R Z6817 u85 85),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3245,(R (R Z7571 u85 85) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R (R Z7768 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1014,Z4688,Z1014,Z1014⟩,⟨Z1788,Z5776,Z1788,Z1788⟩,⟨Z2753,Z7023,Z2753,Z2753⟩⟩,⟨⟨Z489,Z3729,Z489,Z489⟩,⟨Z1148,Z5039,Z1148,Z1148⟩,⟨(R Z2166 u108 108),(R (R Z6062 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2926 57),(R (R (R Z7355 u34 34) u98 98) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,⟨(R u91 Z1383 91),Z5407,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u78 Z2374 78),(R (R Z6536 u34 34) u98 98),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z3132 121),Z7474,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z822,Z4420,Z822,Z822⟩,⟨(R u78 Z1538 78),Z5529,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2562 u34 34),(R Z6865 u108 108),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3277,(R (R Z7598 u85 85) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3546,Z7793,(R u8 Z160 8)⟩,⟨Z1037,Z4949,Z1037,Z1037⟩,⟨(R u37 Z1876 37),Z5806,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2788,Z7188,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z524 27),Z3775,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u8 Z1209 8),Z5321,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2227,(R (R Z6254 u34 34) u98 98),Z2227,Z2227⟩,⟨(R u121 Z2944 121),Z7408,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z712 78),Z4196,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1400 27),Z5442,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2412,Z6586,Z2412,Z2412⟩,⟨Z3178,(R (R (R Z7491 u34 34) u85 85) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z904,Z4492,Z904,Z904⟩,⟨(R u27 Z1565 27),Z5616,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z6934,Z2594,Z2594⟩,⟨(R u120 Z3304 120),(R (R Z7648 u34 34) u98 98),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z7728,(R u1 Z9 1)⟩,⟨Z931,Z4584,Z931,Z931⟩,⟨Z1628,Z5723,Z1628,Z1628⟩,⟨Z2667,(R Z6969 u85 85),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z343 71),Z3613,Z7837,(R u71 Z343 71)⟩,⟨Z1103,Z5003,Z1103,Z1103⟩,⟨(R u101 Z1941 101),Z5861,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2841 120),(R (R Z7252 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z588,Z3825,Z588,Z588⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5364,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z6354,Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z7432,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4296,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R Z1494 u85 85),Z5468,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2448,(R (R Z6769 u34 34) u98 98),Z2448,Z2448⟩,⟨Z3205,(R Z7532 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R (R Z7756 u34 34) u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1658,Z5752,Z1658,Z1658⟩,⟨(R u120 Z2691 120),Z7004,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3666,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1135,Z5023,Z1135,Z1135⟩,⟨Z2117,Z6018,Z2117,Z2117⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z7297 u34 34) u98 98),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3876,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1358,Z5384,Z1358,Z1358⟩,⟨Z2350,(R (R Z6454 u34 34) u98 98),Z2350,Z2350⟩,⟨Z3076,Z7455,Z3076,Z3076⟩⟩,⟨⟨Z796,Z4364,Z796,Z796⟩,⟨(R Z1521 u14 14),Z5492,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u57 Z2490 57),(R (R Z6829 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,(R Z7582 u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3509,(R Z7779 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1021,Z4708,Z1021,Z1021⟩,⟨(R Z1817 u103 103),Z5782,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2771,Z7027,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z496 78),Z3746,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u71 Z1180 71),Z5049,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2170,Z6086,Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4076,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1388 91),Z5415,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2383,(R (R Z6548 u34 34) u98 98),Z2383,Z2383⟩,⟨(R u121 Z3142 121),Z7478,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4436,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u78 Z1542 78),Z5541,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2567 u34 34),Z6873,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨(R Z3288 u56 56),(R (R Z7615 u85 85) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z182,Z3564,(R Z7818 u108 108),Z182⟩,⟨Z1041,Z4956,Z1041,Z1041⟩,⟨(R u101 Z1890 101),Z5818,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2794 120),(R (R Z7192 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3784,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1218 8),Z5326,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2231,(R Z6298 u85 85),Z2231,Z2231⟩,⟨(R u57 Z2948 57),(R Z7412 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z716 78),Z4212,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u27 Z1404 27),Z5447,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2421,(R Z6636 u108 108),Z2421,Z2421⟩,⟨Z3184,Z7501,Z3184,Z3184⟩⟩,⟨⟨Z909,Z4512,Z909,Z909⟩,⟨(R u91 Z1580 91),Z5636,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,(R Z6939 u108 108),Z2626,Z2626⟩,⟨(R u120 Z3310 120),(R Z7653 u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3393,(R (R Z7737 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z935,Z4592,Z935,Z935⟩,⟨Z1632,Z5730,Z1632,Z1632⟩,⟨(R u120 Z2674 120),Z6979,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3619,Z7842,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1107,Z5009,Z1107,Z1107⟩,⟨(R u104 Z2048 104),Z5954,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u120 Z2886 120),(R (R Z7256 u34 34) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z592,Z3858,Z592,Z592⟩,⟨Z1324,Z5368,Z1324,Z1324⟩,⟨(R u101 Z2304 101),(R Z6374 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7438,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z765 71),Z4316,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1499 u85 85),Z5473,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2458,Z6792,Z2458,Z2458⟩,⟨Z3209,(R Z7550 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R (R Z7760 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z995,Z4656,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5763,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,Z7008,Z2700,Z2700⟩⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1140,Z5028,Z1140,Z1140⟩,⟨(R Z2139 u34 34),Z6040,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R Z7321 u85 85),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z639 u14 14),Z3882,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1371 27),Z5394,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2355 u14 14),Z6476,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨Z3100,Z7459,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z806 78),Z4380,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u78 Z1529 78),Z5497,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u121 Z2525 121),(R (R (R Z6841 u34 34) u98 98) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,(R (R (R Z7588 u34 34) u85 85) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3517,Z7783,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,Z4928,Z1028,Z1028⟩,⟨Z1828,Z5789,Z1828,Z1828⟩,⟨(R Z2776 u56 56),Z7031,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,⟨(R u71 Z1194 71),Z5276,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2217 u108 108),Z6098,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2936 121),Z7396,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4092,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1392 91),Z5428,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2390,(R (R Z6556 u34 34) u98 98),Z2390,Z2390⟩,⟨(R u121 Z3150 121),Z7483,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z885,Z4452,Z885,Z885⟩,⟨(R u78 Z1546 78),Z5587,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2582,(R Z6910 u108 108),Z2582,Z2582⟩,⟨Z3293,(R Z7629 u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3570,(R Z7823 u108 108),(R Z189 u72 72)⟩,⟨Z1065,Z4960,Z1065,Z1065⟩,⟨(R u101 Z1901 101),Z5829,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7200,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),Z3799,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1231 120),Z5338,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2235,(R (R Z6312 u34 34) u98 98),Z2235,Z2235⟩,⟨(R u57 Z2952 57),(R Z7417 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z720 78),Z4244,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1424 91),Z5454,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2430 u103 103),Z6674,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3192,Z7509,Z3192,Z3192⟩⟩,⟨⟨Z914,Z4528,Z914,Z914⟩,⟨(R u91 Z1590 91),Z5661,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2645,Z6945,Z2645,Z2645⟩,⟨Z3321,(R Z7669 u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R (R (R Z7748 u34 34) u98 98) u108 108),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1644,Z5736,Z1644,Z1644⟩,⟨(R u120 Z2680 120),(R (R Z6995 u34 34) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u8 Z367 8),Z3645,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1111,Z5013,Z1111,Z1111⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),(R Z5978 u85 85),(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z7273 u108 108),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z603,Z3862,Z603,Z603⟩,⟨Z1344,Z5373,Z1344,Z1344⟩,⟨(R u101 Z2313 101),(R Z6402 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7446 u34 34) u98 98) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z777,Z4332,Z777,Z777⟩,⟨Z1504,Z5480,Z1504,Z1504⟩,⟨(R u104 Z2469 104),Z6800,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3231,Z7565,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R (R Z7764 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z1008,Z4671,Z1008,Z1008⟩,⟨Z1773,Z5771,Z1773,Z1773⟩,⟨(R u101 Z2729 101),(R Z7019 u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z482 u14 14),Z3715,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R Z1144 u85 85),Z5034,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2143 u34 34),(R Z6050 u85 85),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u57 Z2917 57),(R (R Z7333 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z645 78),Z3888,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1379 91),Z5401,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u78 Z2365 78),(R (R Z6495 u34 34) u98 98),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨Z3105,(R Z7470 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z813,Z4400,Z813,Z813⟩,⟨(R u78 Z1534 78),Z5502,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2541,(R (R Z6845 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3270,(R (R (R Z7593 u34 34) u85 85) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,Z7787,(R u65 Z130 65)⟩,⟨Z1032,Z4943,Z1032,Z1032⟩,⟨(R u104 Z1851 104),Z5800,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2780 120),Z7035,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z509,Z3756,Z509,Z509⟩,⟨Z1203,Z5316,Z1203,Z1203⟩,⟨Z2222,Z6222,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R (R Z7401 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z708 78),Z4112,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u27 Z1396 27),Z5434,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,(R (R Z6564 u34 34) u98 98),Z2403,Z2403⟩,⟨Z3169,Z7487,Z3169,Z3169⟩⟩,⟨⟨Z897,Z4472,Z897,Z897⟩,⟨(R u27 Z1558 27),Z5600,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2590 u98 98),Z6928,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R u120 Z3299 120),(R (R Z7643 u34 34) u98 98),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3589,(R Z7828 u108 108),(R Z193 u72 72)⟩,⟨Z1095,Z4969,Z1095,Z1095⟩,⟨(R u37 Z1914 37),Z5844,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2830 u56 56),(R (R (R Z7217 u34 34) u85 85) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z560,Z3816,Z560,Z560⟩,⟨Z1238,Z5345,Z1238,Z1238⟩,⟨Z2239,Z6326,Z2239,Z2239⟩,⟨(R u57 Z2956 57),(R Z7421 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨(R u91 Z1428 91),Z5458,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,Z6694,Z2435,Z2435⟩,⟨Z3196,(R (R Z7522 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z922,Z4548,Z922,Z922⟩,⟨(R u91 Z1597 91),Z5696,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2650,(R (R Z6949 u34 34) u98 98),Z2650,Z2650⟩,⟨Z3327,(R (R (R Z7690 u34 34) u98 98) u108 108),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R (R Z7695 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z927,Z4568,Z927,Z927⟩,⟨Z1622,Z5718,Z1622,Z1622⟩,⟨Z2661,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2661,Z2661⟩⟩,⟨⟨(R Z272 u14 14),Z3602,Z7833,(R Z272 u14 14)⟩,⟨Z1100,Z4993,Z1100,Z1100⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5852,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2836 120),(R (R Z7248 u34 34) u98 98),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z583,Z3822,Z583,Z583⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5357,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2245,Z6340,Z2245,Z2245⟩,⟨(R u121 Z2977 121),Z7429,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z754,Z4284,Z754,Z754⟩,⟨Z1455,Z5464,Z1455,Z1455⟩,⟨Z2442,(R (R Z6721 u34 34) u98 98),Z2442,Z2442⟩,⟨Z3202,(R (R Z7528 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R (R (R Z7753 u34 34) u98 98) u108 108),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z4628,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z5746,Z1654,Z1654⟩,⟨Z2687,(R (R Z7000 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u1 Z411 1),Z3661,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1132,Z5020,Z1132,Z1132⟩,⟨(R u121 Z2106 121),Z6006,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2898 120),Z7289,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3873,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1355,Z5381,Z1355,Z1355⟩,⟨Z2325,(R Z6438 u85 85),Z2325,Z2325⟩,⟨Z3069,(R (R Z7451 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨Z787,Z4348,Z787,Z787⟩,⟨Z1513,Z5488,Z1513,Z1513⟩,⟨Z2477,(R (R Z6819 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3247,(R Z7572 u85 85),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R Z7776 u108 108),(R u65 Z69 65)⟩,⟨Z1015,Z4692,Z1015,Z1015⟩,⟨(R Z1812 u103 103),Z5778,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2758,Z7024,Z2758,Z2758⟩⟩,⟨⟨(R u78 Z491 78),Z3742,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1152,Z5040,Z1152,Z1152⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6064 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4064,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1384 91),Z5409,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u78 Z2375 78),(R (R (R Z6542 u34 34) u98 98) u108 108),(R u78 Z2375 78),(R u78 Z2375 78)⟩,⟨(R u121 Z3136 121),Z7475,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4424,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1539,Z5532,Z1539,Z1539⟩,⟨Z2563,(R Z6868 u108 108),Z2563,Z2563⟩,⟨Z3280,(R Z7601 u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z165,Z3550,Z7794,Z165⟩,⟨Z1038,Z4950,Z1038,Z1038⟩,⟨(R u37 Z1882 37),Z5814,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2790 120),(R Z7189 u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u27 Z529 27),Z3776,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1212,Z5322,Z1212,Z1212⟩,⟨Z2228,(R (R Z6256 u34 34) u98 98),Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z7409,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z713 78),Z4200,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1401 27),Z5443,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,Z6590,Z2414,Z2414⟩,⟨Z3180,(R (R Z7494 u85 85) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z905,Z4496,Z905,Z905⟩,⟨(R u27 Z1566 27),Z5622,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,Z6935,Z2600,Z2600⟩,⟨(R u120 Z3305 120),(R (R Z7649 u34 34) u98 98),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R (R (R Z7734 u34 34) u98 98) u108 108),(R u1 Z10 1)⟩,⟨Z932,Z4585,Z932,Z932⟩,⟨Z1629,Z5724,Z1629,Z1629⟩,⟨(R Z2668 u56 56),Z6971,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3614,Z7839,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1104,Z5004,Z1104,Z1104⟩,⟨(R u37 Z1969 37),Z5862,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2845,(R (R Z7253 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z589,Z3830,Z589,Z589⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5365,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2278 37),Z6358,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),(R (R Z7434 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z4304,Z760,Z760⟩,⟨(R Z1495 u85 85),Z5470,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2451,Z6781,Z2451,Z2451⟩,⟨Z3206,Z7538,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R (R Z7757 u34 34) u98 98),Z35⟩,⟨(R u91 Z982 91),Z4645,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1659,Z5753,Z1659,Z1659⟩,⟨(R u120 Z2692 120),Z7005,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3668,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1137,Z5024,Z1137,Z1137⟩,⟨Z2118,Z6022,Z2118,Z2118⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7306,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨(R u27 Z1363 27),Z5387,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2351 u14 14),(R (R Z6456 u34 34) u98 98),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨Z3077,Z7456,Z3077,Z3077⟩⟩,⟨⟨(R u8 Z797 8),Z4368,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1524 u14 14),Z5493,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u57 Z2497 57),Z6830,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3260,(R Z7584 u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R Z7780 u108 108),(R u65 Z116 65)⟩,⟨Z1025,Z4724,Z1025,Z1025⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨Z2772,Z7028,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z497 78),Z3747,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u71 Z1182 71),Z5054,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2175,Z6088,Z2175,Z2175⟩,⟨(R u121 Z2933 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4080,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1389 91),Z5416,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2385,(R (R Z6550 u34 34) u98 98),Z2385,Z2385⟩,⟨(R u121 Z3143 121),Z7479,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4440,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u78 Z1543 78),Z5550,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2571,Z6879,Z2571,Z2571⟩,⟨(R Z3290 u56 56),(R (R Z7616 u85 85) u108 108),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨Z183,Z3566,(R Z7819 u108 108),Z183⟩,⟨Z1044,Z4957,Z1044,Z1044⟩,⟨(R u101 Z1891 101),Z5820,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2795 120),Z7193,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3786,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1223 u56 56),Z5329,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2232,Z6304,Z2232,Z2232⟩,⟨(R u57 Z2949 57),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z717 78),Z4216,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1421 91),Z5448,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,(R Z6638 u108 108),Z2424,Z2424⟩,⟨Z3186,(R (R Z7502 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z910,Z4516,Z910,Z910⟩,⟨(R u91 Z1584 91),Z5640,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2641,Z6940,Z2641,Z2641⟩,⟨Z3313,Z7654,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R (R Z7738 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z936,Z4596,Z936,Z936⟩,⟨Z1635,Z5732,Z1635,Z1635⟩,⟨Z2675,(R (R Z6982 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3620,Z7843,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5966,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 Z2887 120),(R Z7258 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z593,Z3859,Z593,Z593⟩,⟨Z1329,Z5370,Z1329,Z1329⟩,⟨(R u101 Z2307 101),Z6390,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7440,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4320,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1500,Z5474,Z1500,Z1500⟩,⟨(R Z2460 u40 40),Z6795,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3210,Z7554,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,(R (R Z7761 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z1001,Z4664,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5765,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),(R Z7016 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z475,Z3708,Z475,Z475⟩,⟨Z1141,Z5029,Z1141,Z1141⟩,⟨Z2140,Z6042,Z2140,Z2140⟩,⟨(R u120 Z2907 120),(R (R (R Z7322 u34 34) u85 85) u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z640 u14 14),Z3883,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1372 27),Z5395,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u78 Z2359 78),Z6478,(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R Z3101 u108 108),Z7460,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u78 Z807 78),Z4388,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1531,Z5498,Z1531,Z1531⟩,⟨(R u121 Z2529 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R (R (R (R Z7590 u34 34) u85 85) u98 98) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3519,Z7784,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1029,Z4937,Z1029,Z1029⟩,⟨Z1838,Z5793,Z1838,Z1838⟩,⟨(R Z2777 u56 56),Z7032,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u78 Z502 78),Z3753,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1196 u85 85),Z5301,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2219 u108 108),Z6190,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),(R Z7398 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z705 78),Z4096,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u91 Z1393 91),Z5431,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,(R (R Z6558 u34 34) u98 98),Z2392,Z2392⟩,⟨Z3155,Z7484,Z3155,Z3155⟩⟩,⟨⟨Z892,Z4460,Z892,Z892⟩,⟨Z1548,Z5591,Z1548,Z1548⟩,⟨Z2585,Z6918,Z2585,Z2585⟩,⟨(R u120 Z3295 120),(R Z7631 u85 85),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3572,(R Z7824 u108 108),(R Z190 u72 72)⟩,⟨Z1066,Z4963,Z1066,Z1066⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5831,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2824,Z7201,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z555 91),Z3810,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1232,Z5339,Z1232,Z1232⟩,⟨Z2236,Z6314,Z2236,Z2236⟩,⟨(R u57 Z2953 57),(R Z7418 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z721 78),Z4248,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1425 91),Z5455,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2432 u103 103),Z6676,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3193,(R (R Z7512 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z918,Z4532,Z918,Z918⟩,⟨(R u91 Z1591 91),Z5670,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,(R Z6946 u85 85),Z2646,Z2646⟩,⟨Z3323,Z7674,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R (R (R Z7749 u34 34) u98 98) u108 108),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1646,Z5737,Z1646,Z1646⟩,⟨Z2682,(R (R Z6996 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u8 Z370 8),Z3647,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨(R u57 Z2067 57),(R (R Z5990 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2894 120),(R Z7276 u108 108),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z605,Z3863,Z605,Z605⟩,⟨Z1347,Z5376,Z1347,Z1347⟩,⟨(R u101 Z2316 101),(R Z6406 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7447 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4336,Z783,Z783⟩,⟨Z1505,Z5481,Z1505,Z1505⟩,⟨(R u104 Z2470 104),Z6804,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3233,Z7566,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R (R Z7765 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z1011,Z4672,Z1011,Z1011⟩,⟨Z1775,Z5772,Z1775,Z1775⟩,⟨(R u101 Z2732 101),(R Z7020 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z485 u14 14),Z3716,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1145 u85 85),Z5035,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2162,(R Z6052 u85 85),Z2162,Z2162⟩,⟨(R u57 Z2918 57),(R Z7336 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z647 78),Z3891,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1380 91),Z5402,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u78 Z2368 78),Z6518,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u57 Z3106 57),(R Z7471 u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u78 Z815 78),Z4404,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1535,Z5506,Z1535,Z1535⟩,⟨Z2542,(R (R Z6846 u34 34) u98 98),Z2542,Z2542⟩,⟨Z3271,(R (R (R Z7594 u34 34) u85 85) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z7788,Z141⟩,⟨Z1034,Z4944,Z1034,Z1034⟩,⟨(R u104 Z1863 104),Z5801,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2781 120),Z7036,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z512,Z3758,Z512,Z512⟩,⟨(R u8 Z1204 8),Z5317,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2224,Z6224,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7402,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z709 78),Z4116,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u27 Z1397 27),Z5436,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,(R (R Z6566 u34 34) u98 98),Z2404,Z2404⟩,⟨Z3172,Z7488,Z3172,Z3172⟩⟩,⟨⟨Z898,Z4480,Z898,Z898⟩,⟨(R u27 Z1559 27),Z5601,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2591 u98 98),Z6930,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u120 Z3301 120),(R (R (R Z7645 u34 34) u98 98) u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3591,(R Z7829 u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1096,Z4982,Z1096,Z1096⟩,⟨(R u37 Z1915 37),Z5845,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2831 u56 56),(R Z7223 u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z565,Z3817,Z565,Z565⟩,⟨(R u120 Z1240 120),Z5346,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2240,Z6332,Z2240,Z2240⟩,⟨(R u121 Z2973 121),(R Z7422 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z725,Z4268,Z725,Z725⟩,⟨(R u91 Z1429 91),Z5459,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2436,Z6698,Z2436,Z2436⟩,⟨Z3197,(R (R (R Z7524 u34 34) u98 98) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z923,Z4552,Z923,Z923⟩,⟨(R u91 Z1598 91),Z5712,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,Z6953,Z2651,Z2651⟩,⟨Z3337,(R (R Z7691 u34 34) u98 98),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R (R Z7696 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z929,Z4572,Z929,Z929⟩,⟨Z1626,Z5719,Z1626,Z1626⟩,⟨Z2662,(R Z6965 u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z290 78),Z3603,Z7834,(R u78 Z290 78)⟩,⟨Z1101,Z5000,Z1101,Z1101⟩,⟨(R u101 Z1939 101),Z5854,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2837 120),(R (R (R Z7250 u34 34) u98 98) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z586,Z3823,Z586,Z586⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5361,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨(R u121 Z2978 121),Z7430,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4288,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1469,Z5465,Z1469,Z1469⟩,⟨Z2445,Z6725,Z2445,Z2445⟩,⟨Z3203,(R (R Z7529 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R (R Z7754 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),Z4632,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1656,Z5750,Z1656,Z1656⟩,⟨Z2688,(R Z7002 u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z424 1),Z3663,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1133,Z5021,Z1133,Z1133⟩,⟨(R u121 Z2109 121),Z6014,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7291,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R Z615 u108 108),Z3874,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1356,Z5382,Z1356,Z1356⟩,⟨Z2329,(R Z6446 u85 85),Z2329,Z2329⟩,⟨Z3074,(R (R Z7452 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z794 8),Z4352,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1515,Z5489,Z1515,Z1515⟩,⟨(R u104 Z2481 104),(R Z6822 u108 108),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3257,(R Z7575 u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7777 u108 108),Z88⟩,⟨Z1016,Z4700,Z1016,Z1016⟩,⟨(R Z1813 u103 103),Z5780,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2762,Z7025,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z492 78),Z3743,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1169 u7 7),Z5041,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R Z2168 u98 98),Z6066,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2930 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4068,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1385 91),Z5410,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2376,Z2376⟩,⟨(R u121 Z3137 121),Z7476,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z830,Z4428,Z830,Z830⟩,⟨(R u78 Z1540 78),Z5537,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2564 u34 34),Z6870,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3283,(R (R Z7612 u85 85) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z175,Z3551,Z7795,Z175⟩,⟨Z1039,Z4951,Z1039,Z1039⟩,⟨(R u37 Z1885 37),Z5816,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2792 120),Z7190,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3780,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1213 8),Z5324,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2229,Z6278,Z2229,Z2229⟩,⟨Z2946,Z7410,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z714 78),Z4204,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u27 Z1402 27),Z5445,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2415,Z6594,Z2415,Z2415⟩,⟨Z3181,(R Z7495 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z906,Z4504,Z906,Z906⟩,⟨(R u27 Z1570 27),Z5625,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,(R (R Z6936 u34 34) u98 98),Z2616,Z2616⟩,⟨(R u120 Z3307 120),(R (R Z7650 u34 34) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R (R Z7735 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z933,Z4587,Z933,Z933⟩,⟨Z1630,Z5726,Z1630,Z1630⟩,⟨(R Z2670 u56 56),(R (R Z6972 u34 34) u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3615,Z7840,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨(R u37 Z1970 37),Z5867,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,(R (R Z7254 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z590,Z3833,Z590,Z590⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5366,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),(R (R Z6362 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),Z7435,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4308,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1496,Z5471,Z1496,Z1496⟩,⟨Z2454,(R (R Z6783 u34 34) u98 98),Z2454,Z2454⟩,⟨Z3207,(R Z7547 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,(R (R Z7758 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z985,Z4652,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5760,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2693,Z7006,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z450 65),Z3670,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1138,Z5026,Z1138,Z1138⟩,⟨Z2130,Z6026,Z2130,Z2130⟩,⟨(R u120 Z2903 120),(R (R Z7310 u34 34) u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z630,Z3880,Z630,Z630⟩,⟨(R u27 Z1364 27),Z5388,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2353 u14 14),Z6460,(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨Z3093,Z7457,Z3093,Z3093⟩⟩,⟨⟨(R Z800 u14 14),Z4372,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R Z1526 u14 14),Z5494,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u121 Z2516 121),Z6835,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3262,(R Z7585 u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R Z7781 u108 108),(R u65 Z117 65)⟩,⟨Z1026,Z4728,Z1026,Z1026⟩,⟨Z1826,Z5787,Z1826,Z1826⟩,⟨(R Z2774 u56 56),Z7029,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),Z3749,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u71 Z1184 71),Z5055,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2193,Z6090,Z2193,Z2193⟩,⟨(R u121 Z2934 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4084,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1390 91),Z5417,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,(R (R Z6552 u34 34) u98 98),Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z7480,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4444,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1544,Z5578,Z1544,Z1544⟩,⟨Z2574,Z6883,Z2574,Z2574⟩,⟨Z3291,(R Z7618 u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z187,Z3568,(R Z7821 u108 108),Z187⟩,⟨Z1047,Z4958,Z1047,Z1047⟩,⟨(R u101 Z1898 101),Z5821,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,Z7198,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z548 91),Z3793,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1228,Z5334,Z1228,Z1228⟩,⟨Z2233,Z6306,Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R Z7414 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z718 78),Z4228,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u91 Z1422 91),Z5449,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z6646 u108 108),Z2427,Z2427⟩,⟨Z3187,(R Z7505 u108 108),Z3187,Z3187⟩⟩,⟨⟨Z911,Z4520,Z911,Z911⟩,⟨(R u91 Z1585 91),Z5642,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,Z6942,Z2642,Z2642⟩,⟨Z3317,(R Z7667 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z7739 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1636,Z5733,Z1636,Z1636⟩,⟨(R u120 Z2678 120),(R (R Z6992 u34 34) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u8 Z364 8),Z3642,Z7846,(R u8 Z364 8)⟩,⟨Z1109,Z5011,Z1109,Z1109⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5970,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7260,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,⟨Z1330,Z5371,Z1330,Z1330⟩,⟨(R u101 Z2310 101),Z6394,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7442,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4324,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1501,Z5475,Z1501,Z1501⟩,⟨(R Z2461 u40 40),(R (R Z6796 u34 34) u98 98),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3211,Z7556,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,(R (R Z7762 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1002,Z4668,Z1002,Z1002⟩,⟨Z1765,Z5767,Z1765,Z1765⟩,⟨(R u37 Z2710 37),(R Z7017 u108 108),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z480 u14 14),Z3712,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1142 u85 85),Z5031,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2141 u34 34),Z6044,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u57 Z2915 57),(R Z7328 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z642 u14 14),Z3886,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1377 27),Z5397,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2361,Z6480,Z2361,Z2361⟩,⟨(R Z3102 u108 108),(R Z7468 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z809,Z4392,Z809,Z809⟩,⟨(R u78 Z1532 78),Z5500,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 Z2532 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3267,(R (R (R Z7591 u34 34) u85 85) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3521,Z7785,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,Z4941,Z1030,Z1030⟩,⟨(R (R Z1844 u34 34) u40 40),Z5796,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2778,Z7033,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z504 78),Z3754,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1201,Z5313,Z1201,Z1201⟩,⟨(R Z2220 u108 108),(R (R Z6194 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2938 121),Z7399,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z706 78),Z4100,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨Z2394,(R (R Z6560 u34 34) u98 98),Z2394,Z2394⟩,⟨Z3158,Z7485,Z3158,Z3158⟩⟩,⟨⟨Z894,Z4464,Z894,Z894⟩,⟨Z1553,Z5596,Z1553,Z1553⟩,⟨(R Z2588 u98 98),(R (R Z6922 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3297,(R (R Z7633 u34 34) u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z191,Z3575,(R Z7825 u108 108),Z191⟩,⟨Z1067,Z4964,Z1067,Z1067⟩,⟨Z1905,Z5840,Z1905,Z1905⟩,⟨(R Z2827 u56 56),(R (R Z7205 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3811,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u120 Z1234 120),Z5340,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2237,(R Z6322 u108 108),Z2237,Z2237⟩,⟨(R u57 Z2954 57),(R Z7419 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z722 78),Z4256,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u91 Z1426 91),Z5456,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2433 u103 103),Z6678,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3194,Z7516,Z3194,Z3194⟩⟩,⟨⟨Z920,Z4536,Z920,Z920⟩,⟨(R u91 Z1592 91),Z5671,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z6947,Z2647,Z2647⟩,⟨Z3325,Z7676,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R (R (R Z7750 u34 34) u98 98) u108 108),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z5741,Z1648,Z1648⟩,⟨(R u120 Z2684 120),(R (R Z6997 u34 34) u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u40 40),Z3649,(R (R u8 (R Z375 u7 7) 8) u40 40),(R (R u8 (R Z375 u7 7) 8) u40 40)⟩,⟨Z1113,Z5016,Z1113,Z1113⟩,⟨(R u121 Z2093 121),(R (R Z5992 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R Z7277 u108 108),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z608,Z3864,Z608,Z608⟩,⟨Z1350,Z5377,Z1350,Z1350⟩,⟨(R u101 Z2317 101),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7448 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4339,Z784,Z784⟩,⟨Z1507,Z5482,Z1507,Z1507⟩,⟨Z2471,Z6805,Z2471,Z2471⟩,⟨Z3234,(R Z7567 u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3475,(R (R Z7766 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1012,Z4676,Z1012,Z1012⟩,⟨Z1786,Z5773,Z1786,Z1786⟩,⟨(R u101 Z2734 101),(R Z7021 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u78 Z486 78),Z3719,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1146 u85 85),Z5036,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6054,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7343 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u78 Z648 78),Z3930,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1381 91),Z5403,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2369,Z6526,Z2369,Z2369⟩,⟨(R u57 Z3112 57),(R Z7472 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u78 Z816 78),Z4412,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u78 Z1536 78),Z5507,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2548,(R (R Z6847 u34 34) u98 98),Z2548,Z2548⟩,⟨Z3274,(R (R (R Z7595 u34 34) u85 85) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3536,Z7791,(R u8 Z158 8)⟩,⟨Z1035,Z4945,Z1035,Z1035⟩,⟨(R (R Z1868 u98 98) u108 108),Z5804,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2783 120),(R Z7175 u85 85),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3762,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1206,Z5318,Z1206,Z1206⟩,⟨Z2225,Z6234,Z2225,Z2225⟩,⟨(R u121 Z2942 121),Z7405,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z710 78),Z4120,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1398 27),Z5440,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,(R (R Z6568 u34 34) u98 98),Z2406,Z2406⟩,⟨Z3173,(R Z7489 u85 85),Z3173,Z3173⟩⟩,⟨⟨Z901,Z4484,Z901,Z901⟩,⟨(R u27 Z1560 27),Z5602,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2592 u98 98),Z6931,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3302,(R (R Z7646 u34 34) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3594,(R Z7830 u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1097,Z4988,Z1097,Z1097⟩,⟨(R (R Z1931 u34 34) u40 40),Z5846,(R (R Z1931 u34 34) u40 40),(R (R Z1931 u34 34) u40 40)⟩,⟨Z2832,(R (R Z7228 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨Z576,Z3818,Z576,Z576⟩,⟨(R u120 Z1242 120),Z5350,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2241,Z6334,Z2241,Z2241⟩,⟨(R u121 Z2974 121),(R (R Z7424 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z728,Z4272,Z728,Z728⟩,⟨(R u91 Z1430 91),Z5461,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z6702,Z2438,Z2438⟩,⟨Z3199,(R (R Z7525 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z924,Z4556,Z924,Z924⟩,⟨Z1606,Z5714,Z1606,Z1606⟩,⟨Z2655,Z6956,Z2655,Z2655⟩,⟨Z3339,(R (R Z7692 u34 34) u98 98),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,Z7721,(R u1 Z7 1)⟩,⟨Z930,Z4580,Z930,Z930⟩,⟨Z1627,Z5722,Z1627,Z1627⟩,⟨Z2663,(R Z6968 u85 85),Z2663,Z2663⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3604,Z7835,(R (R Z296 u69 69) u72 72)⟩,⟨Z1102,Z5002,Z1102,Z1102⟩,⟨(R u101 Z1940 101),Z5860,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2839 120),(R (R Z7251 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z587,Z3824,Z587,Z587⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5363,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2249,(R Z6350 u85 85),Z2249,Z2249⟩,⟨(R u121 Z2979 121),Z7431,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4292,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1470,Z5467,Z1470,Z1470⟩,⟨Z2447,(R (R Z6754 u34 34) u98 98),Z2447,Z2447⟩,⟨Z3204,(R (R Z7530 u34 34) u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3434,(R (R Z7755 u34 34) u98 98),(R u65 Z33 65)⟩,⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,Z5751,Z1657,Z1657⟩,⟨(R u120 Z2690 120),Z7003,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3665,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1134,Z5022,Z1134,Z1134⟩,⟨Z2112,Z6016,Z2112,Z2112⟩,⟨(R u120 Z2900 120),Z7292,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3875,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1357,Z5383,Z1357,Z1357⟩,⟨Z2341,Z6450,Z2341,Z2341⟩,⟨Z3075,(R Z7454 u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u8 Z795 8),Z4360,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1518,Z5491,Z1518,Z1518⟩,⟨(R Z2484 u108 108),Z6823,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3258,(R (R (R Z7578 u34 34) u85 85) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3508,(R Z7778 u108 108),(R u1 Z92 1)⟩,⟨Z1018,Z4704,Z1018,Z1018⟩,⟨(R Z1814 u103 103),Z5781,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2770,Z7026,Z2770,Z2770⟩⟩,⟨⟨Z495,Z3745,Z495,Z495⟩,⟨(R Z1173 u7 7),Z5044,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6078,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4072,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1387 91),Z5411,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,(R (R Z6546 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u121 Z3138 121),Z7477,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4432,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1541,Z5539,Z1541,Z1541⟩,⟨(R Z2565 u34 34),Z6871,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R Z3285 u56 56),(R (R Z7613 u85 85) u108 108),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨Z181,Z3563,Z7796,Z181⟩,⟨Z1040,Z4955,Z1040,Z1040⟩,⟨(R u37 Z1888 37),Z5817,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2793 120),Z7191,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3783,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1215 8),Z5325,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2230,Z6282,Z2230,Z2230⟩,⟨(R u57 Z2947 57),(R Z7411 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z715 78),Z4208,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u27 Z1403 27),Z5446,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,Z6598,Z2418,Z2418⟩,⟨Z3182,(R Z7498 u85 85),Z3182,Z3182⟩⟩,⟨⟨Z908,Z4508,Z908,Z908⟩,⟨(R u27 Z1572 27),Z5632,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2618,Z6937,Z2618,Z2618⟩,⟨(R u120 Z3308 120),(R (R Z7651 u34 34) u98 98),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3392,(R (R Z7736 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z934,Z4588,Z934,Z934⟩,⟨Z1631,Z5729,Z1631,Z1631⟩,⟨(R Z2672 u56 56),Z6976,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3616,Z7841,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1106,Z5006,Z1106,Z1106⟩,⟨(R u37 Z1972 37),Z5872,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2858 u103 103),(R (R Z7255 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z591,Z3854,Z591,Z591⟩,⟨Z1307,Z5367,Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R (R Z6364 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,(R Z7437 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u71 Z764 71),Z4312,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1498 u85 85),Z5472,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2456 u40 40),Z6787,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3208,(R Z7549 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,(R (R Z7759 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z989,Z4653,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5761,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2697,Z7007,Z2697,Z2697⟩⟩,⟨⟨Z455,Z3672,Z455,Z455⟩,⟨Z1139,Z5027,Z1139,Z1139⟩,⟨(R Z2138 u34 34),Z6038,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7319,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z634,Z3881,Z634,Z634⟩,⟨(R u27 Z1365 27),Z5390,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2354 u14 14),(R Z6468 u108 108),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R Z3099 u108 108),Z7458,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u78 Z804 78),Z4376,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1528,Z5496,Z1528,Z1528⟩,⟨(R u121 Z2519 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3263,(R Z7586 u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,Z7782,(R u65 Z118 65)⟩,⟨Z1027,Z4732,Z1027,Z1027⟩,⟨Z1827,Z5788,Z1827,Z1827⟩,⟨(R Z2775 u56 56),Z7030,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z500,Z3750,Z500,Z500⟩,⟨(R u71 Z1193 71),Z5056,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2207,Z6094,Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z7385,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4088,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1391 91),Z5425,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,(R (R Z6554 u34 34) u98 98),Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z7481,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z883,Z4448,Z883,Z883⟩,⟨(R u78 Z1545 78),Z5580,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2580,(R (R Z6907 u34 34) u98 98),Z2580,Z2580⟩,⟨(R u120 Z3292 120),(R Z7620 u85 85),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3569,(R Z7822 u108 108),(R Z188 u72 72)⟩,⟨Z1063,Z4959,Z1063,Z1063⟩,⟨(R u101 Z1899 101),Z5822,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,Z7199,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z550 91),Z3795,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,Z5337,Z1229,Z1229⟩,⟨Z2234,(R (R Z6310 u34 34) u98 98),Z2234,Z2234⟩,⟨(R u57 Z2951 57),(R (R Z7416 u85 85) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z719 78),Z4236,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1423 91),Z5452,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2429 u103 103),Z6656,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3188,Z7506,Z3188,Z3188⟩⟩,⟨⟨Z913,Z4524,Z913,Z913⟩,⟨(R u91 Z1586 91),Z5656,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,Z6944,Z2644,Z2644⟩,⟨Z3319,(R Z7668 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z7740 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z4604,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z5735,Z1643,Z1643⟩,⟨(R u120 Z2679 120),(R (R (R Z6994 u34 34) u98 98) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u8 Z365 8),Z3644,Z7852,(R u8 Z365 8)⟩,⟨Z1110,Z5012,Z1110,Z1110⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5974,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7263,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z602,Z3861,Z602,Z602⟩,⟨Z1331,Z5372,Z1331,Z1331⟩,⟨(R u101 Z2311 101),Z6398,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7444 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z773,Z4328,Z773,Z773⟩,⟨Z1502,Z5478,Z1502,Z1502⟩,⟨(R u104 Z2463 104),(R Z6799 u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3219,Z7560,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3449,(R (R Z7763 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z1005,Z4669,Z1005,Z1005⟩,⟨Z1771,Z5769,Z1771,Z1771⟩,⟨(R u37 Z2716 37),(R Z7018 u108 108),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z481 u14 14),Z3713,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1143 u85 85),Z5033,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2142 u34 34),Z6046,(R Z2142 u34 34),(R Z2142 u34 34)⟩,⟨(R u57 Z2916 57),(R Z7331 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z643 u14 14),Z3887,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1378 91),Z5400,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u78 Z2362 78),Z6482,(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R Z3103 u108 108),(R Z7469 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z810,Z4396,Z810,Z810⟩,⟨Z1533,Z5501,Z1533,Z1533⟩,⟨Z2537,(R (R Z6844 u34 34) u98 98),Z2537,Z2537⟩,⟨Z3268,(R (R (R Z7592 u34 34) u85 85) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3522,Z7786,(R u65 Z129 65)⟩,⟨Z1031,Z4942,Z1031,Z1031⟩,⟨(R u104 Z1850 104),Z5799,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2779 u56 56),Z7034,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z505,Z3755,Z505,Z505⟩,⟨Z1202,Z5314,Z1202,Z1202⟩,⟨(R Z2221 u108 108),(R (R Z6196 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2939 121),Z7400,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z707 78),Z4104,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u27 Z1395 27),Z5433,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R (R Z6562 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3160,Z7486,Z3160,Z3160⟩⟩,⟨⟨Z896,Z4468,Z896,Z896⟩,⟨(R u27 Z1554 27),Z5599,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2589,Z6923,Z2589,Z2589⟩,⟨(R u120 Z3298 120),Z7640,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3579,(R Z7827 u108 108),(R Z192 u72 72)⟩,⟨Z1068,Z4965,Z1068,Z1068⟩,⟨(R u37 Z1913 37),Z5842,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2829 u56 56),Z7214,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3814,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u120 Z1236 120),Z5341,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2238,(R Z6324 u108 108),Z2238,Z2238⟩,⟨(R u57 Z2955 57),(R Z7420 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z723 78),Z4260,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u91 Z1427 91),Z5457,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2434 u103 103),Z6690,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3195,Z7519,Z3195,Z3195⟩⟩,⟨⟨Z921,Z4544,Z921,Z921⟩,⟨(R u91 Z1596 91),Z5691,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2649,Z6948,Z2649,Z2649⟩,⟨Z3326,(R (R Z7688 u34 34) u98 98),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R (R (R Z7751 u34 34) u98 98) u108 108),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4621,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z5744,Z1649,Z1649⟩,⟨(R u120 Z2685 120),(R (R Z6998 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),Z3651,(R (R u8 (R Z376 u7 7) 8) u40 40),(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨Z1114,Z5018,Z1114,Z1114⟩,⟨(R u121 Z2100 121),Z5994,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2896 120),Z7279,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,⟨Z1351,Z5379,Z1351,Z1351⟩,⟨(R u101 Z2320 101),(R (R (R Z6412 u34 34) u85 85) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7449 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4340,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1509,Z5485,Z1509,Z1509⟩,⟨(R u104 Z2475 104),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3236,(R (R (R Z7568 u34 34) u85 85) u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R (R Z7767 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z1013,Z4684,Z1013,Z1013⟩,⟨Z1787,Z5774,Z1787,Z1787⟩,⟨(R Z2748 u85 85),Z7022,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z488,Z3727,Z488,Z488⟩,⟨Z1147,Z5037,Z1147,Z1147⟩,⟨(R (R Z2165 u98 98) u108 108),Z6058,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2924 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u78 Z654 78),Z4056,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u91 Z1382 91),Z5405,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u78 Z2371 78),(R (R Z6534 u34 34) u98 98),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u57 Z3118 57),(R Z7473 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u78 Z819 78),Z4416,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1537,Z5508,Z1537,Z1537⟩,⟨Z2554,Z6855,Z2554,Z2554⟩,⟨Z3276,(R (R (R Z7596 u34 34) u85 85) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3545,Z7792,(R u8 Z159 8)⟩,⟨Z1036,Z4946,Z1036,Z1036⟩,⟨(R u37 Z1875 37),Z5805,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2784,(R (R Z7178 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z522 27),Z3763,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1207 8),Z5320,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2226,Z6250,Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z7406,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z711 78),Z4192,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1399 27),Z5441,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2407,(R Z6576 u108 108),Z2407,Z2407⟩,⟨Z3174,(R Z7490 u85 85),Z3174,Z3174⟩⟩,⟨⟨Z903,Z4488,Z903,Z903⟩,⟨(R u27 Z1564 27),Z5606,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2593 u98 98),(R Z6933 u85 85),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3303,(R (R Z7647 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3596,(R Z7831 u108 108),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1098,Z4989,Z1098,Z1098⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5850,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2833 120),(R Z7231 u108 108),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z578,Z3820,Z578,Z578⟩,⟨(R u120 Z1245 120),Z5352,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨(R u121 Z2975 121),(R Z7427 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z745 u7 7),Z4276,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1446,Z5462,Z1446,Z1446⟩,⟨Z2439,Z6706,Z2439,Z2439⟩,⟨Z3200,(R (R Z7526 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z925,Z4560,Z925,Z925⟩,⟨Z1620,Z5715,Z1620,Z1620⟩,⟨Z2656,(R Z6959 u85 85),Z2656,Z2656⟩,⟨Z3341,(R (R Z7693 u34 34) u98 98),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35358 ok35358)
