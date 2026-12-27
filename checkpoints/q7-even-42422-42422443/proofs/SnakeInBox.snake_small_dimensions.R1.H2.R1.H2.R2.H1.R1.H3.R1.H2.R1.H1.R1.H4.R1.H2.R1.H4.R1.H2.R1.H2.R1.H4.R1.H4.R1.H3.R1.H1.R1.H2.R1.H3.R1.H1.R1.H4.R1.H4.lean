import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s16969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122052099031052) (lf 57349) (lf 57349)) (node (lf 1548349) (lf 1071965570347876384) (lf 1548349) (lf 1548349)) (lf 140754200477880) (lf 6346391613663047041048)) (node (node (lf 1270031589472165906) (lf 1153024867290284044) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 892941) (lf 1062958370958917680) (lf 892941) (lf 892941)) (lf 116061638510494949099438144) (lf 963857187447832606)) (node (node (lf 8338730055520019054755) (lf 1062952873400696846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1576312652513853470) (lf 3162439) (lf 9150593984532266614870)) (node (node (lf 104465350082726) (lf 9445795896623801139220) (lf 104465350082726) (lf 104465350082726)) (lf 16040943843) (lf 1008893187278503966) (lf 135800692178976))) (node (node (node (lf 1105927) (lf 84665616777228) (lf 1105927) (lf 1105927)) (node (lf 139100905906333) (lf 8707628904894762926116) (lf 139100905906333) (lf 139100905906333)) (lf 9372081034554964132026) (lf 8265105198911463276568)) (node (node (lf 51131384569883) (lf 1062971565098647564) (lf 51131384569883) (lf 51131384569883)) (node (lf 1810643) (lf 1153052355081388080) (lf 1810643) (lf 1810643)) (lf 141303956119745) (lf 783720897994670124)) (node (node (lf 1384489) (lf 1153042459476590606) (lf 1384489) (lf 1384489)) (lf 70925010329693) (lf 3195245) (lf 16576151564)) (node (node (lf 33538661720085) (lf 999883785980215322) (lf 33538661720085) (lf 33538661720085)) (lf 69826572574767) (lf 1135001673426501676) (lf 1112510065648828458))) (node (node (node (lf 148437157003279) (lf 129749620097036) (lf 148437157003279) (lf 148437157003279)) (node (lf 17114325151) (lf 1071946878650351652) (lf 17114325151) (lf 17114325151)) (lf 115457138711704186634747966) (lf 8486258964412544385052)) (node (node (lf 120956816408724) (lf 84665616777230) (lf 120956816408724) (lf 120956816408724)) (node (lf 53332287348761) (lf 9445795918614033694780) (lf 53332287348761) (lf 53332287348761)) (lf 3244303) (lf 9298194935630231552044)) (node (node (lf 26941055131685) (lf 990873288056242196) (lf 26941055131685) (lf 26941055131685)) (lf 15504007331) (lf 3309953) (lf 135805524606988)) (node (node (lf 1466519) (lf 8781650062872800903194) (lf 1466519) (lf 1466519)) (lf 7584210993) (lf 1008911878976176192) (lf 1112518862949941308))) (node (node (node (lf 12147957909) (lf 1062942977795899404) (lf 12147957909) (lf 12147957909)) (node (lf 127008023044231) (lf 8117459198623085019178) (lf 127008023044231) (lf 127008023044231)) (lf 70927023841377) (lf 963856087936204828)) (node (node (lf 35736342749213) (lf 90165859352590) (lf 35736342749213) (lf 35736342749213)) (node (lf 14698569883) (lf 1071978764487606360) (lf 14698569883) (lf 14698569883)) (lf 3178789) (lf 9372026958916594040896)) (node (node (lf 59927477723149) (lf 8191201126827155750932) (lf 59927477723149) (lf 59927477723149)) (lf 8121098343) (lf 783712106397941788) (lf 120958292295694)) (node (node (lf 16711688377) (lf 103358119936032) (lf 16711688377) (lf 16711688377)) (lf 2056371) (lf 1080987065200279648) (lf 135805658841176)))) (node (node (node (node (lf 286727) (lf 693635708220506124) (lf 286727) (lf 286727)) (node (lf 68723839311901) (lf 130849266401312) (lf 68723839311901) (lf 68723839311901)) (lf 2056315) (lf 9150359763266782461976)) (node (node (lf 8043618172539944263818) (lf 1062958370958917644) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14966972615) (lf 129749620555824) (lf 14966972615) (lf 14966972615)) (lf 141304358969585) (lf 9150593953745941037086)) (node (node (lf 10773096719422698307588) (lf 999907975236206606) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 123710025195679) (lf 3293511) (lf 9150666047623862812768)) (node (node (lf 35737416622121) (lf 846761396367786010) (lf 35737416622121) (lf 35737416622121)) (lf 16846250155) (lf 1144001176099864606) (lf 120958292295712))) (node (node (node (lf 1630343) (lf 990876586591076364) (lf 1630343) (lf 1630343)) (node (lf 1564735) (lf 990882084149395492) (lf 1564735) (lf 1564735)) (lf 114852675792889672658419772) (lf 8855446045267516456984)) (node (node (lf 33537319477261) (lf 1153051255569743884) (lf 33537319477261) (lf 33537319477261)) (node (lf 14765670548) (lf 999902477678215228) (lf 14765670548) (lf 14765670548)) (lf 9482770504547611443392) (lf 9150368781461153497132)) (node (node (lf 101166412513444) (lf 1153052355081388046) (lf 101166412513444) (lf 101166412513444)) (lf 70925010329633) (lf 3309935) (lf 12012879884)) (node (node (lf 846777897163571364) (lf 8117414153830718210074) (lf 846777897163571364) (lf 846777897163571364)) (lf 140203907735783) (lf 95666840338478) (lf 135802302988336))) (node (node (node (lf 10403094675) (lf 90163174998028) (lf 10403094675) (lf 10403094675)) (node (lf 70922862567457) (lf 8781641061171104284708) (lf 70922862567457) (lf 70922862567457)) (lf 141304358887647) (lf 7084324429206577840156)) (node (node (lf 18144022454287) (lf 1062934181702746126) (lf 18144022454287) (lf 18144022454287)) (node (lf 66526963769417) (lf 1062958370959065158) (lf 66526963769417) (lf 66526963769417)) (lf 3178773) (lf 8855473078959908634670)) (node (node (lf 24741897609229) (lf 7305649324896429572116) (lf 24741897609229) (lf 24741897609229)) (lf 1941669) (lf 783709907374686232) (lf 135799618306062)) (node (node (lf 1368215) (lf 90163174998048) (lf 1368215) (lf 1368215)) (lf 8657969201) (lf 1135012668542779456) (lf 1112510067527876678))) (node (node (node (lf 10268893319) (lf 5905973260) (lf 10268893319) (lf 10268893319)) (node (lf 126458200121478) (lf 8781641064469639168042) (lf 126458200121478) (lf 126458200121478)) (lf 70927023808577) (lf 8265105201110486532124)) (node (node (lf 35736342732825) (lf 93464394285070) (lf 35736342732825) (lf 35736342732825)) (node (lf 1567320846489067548) (lf 8707863122861712195676) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3195179) (lf 1008923970718318664)) (node (node (lf 130304812884133) (lf 8191246162823429537812) (lf 130304812884133) (lf 130304812884133)) (lf 8121016361) (lf 1008892087766876188) (lf 130853897093134)) (node (node (lf 1531963) (lf 122052099309600) (lf 1531963) (lf 1531963)) (lf 1126035161941164210) (lf 1117024658312331376) (lf 1112519964609069148)))) (node (node (node (node (lf 1335431) (lf 891794094777597964) (lf 1335431) (lf 1335431)) (node (lf 106115557187741) (lf 1071978764487606304) (lf 106115557187741) (lf 106115557187741)) (lf 17114833147) (lf 7895990173451506008088)) (node (node (lf 18143888236565) (lf 122052099637260) (lf 18143888236565) (lf 18143888236565)) (node (lf 1974479) (lf 1062970465587003440) (lf 1974479) (lf 1974479)) (lf 141304358904001) (lf 1035920280117641256)) (node (node (lf 12148088997) (lf 120952453791758) (lf 12148088997) (lf 12148088997)) (lf 140202833862815) (lf 3293533) (lf 9298276037806919712880)) (node (node (lf 11216124826914795126824) (lf 1071941381091754010) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1639378441600868396) (lf 1035920282600914984) (lf 129754385448992))) (node (node (node (lf 1384583) (lf 90162369658892) (lf 1384583) (lf 1384583)) (node (lf 12953575599) (lf 7305757420083579682852) (lf 12953575599) (lf 12953575599)) (lf 139105067180221) (lf 7895918118056491204636)) (node (node (lf 51129237020685) (lf 81367081844750) (lf 51129237020685) (lf 51129237020685)) (node (lf 52232775720983) (lf 8191345264005464424508) (lf 52232775720983) (lf 52232775720983)) (lf 3318163) (lf 8486367059599694495788)) (node (node (lf 1342104577880981547) (lf 8117261028144852451348) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15101321437) (lf 3187075) (lf 135802974158860)) (node (node (lf 93696104730989123072213014) (lf 8117459189826991996954) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8855513644349823500462) (lf 1116988374428614702) (lf 135805524607024))) (node (node (node (lf 7748434236364146507923) (lf 990882084149297164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922748) (lf 990885382684278826) (lf 140750441922748) (lf 140750441922748)) (lf 9445881521099734106334) (lf 810733699665920028)) (node (node (lf 52231030448159) (lf 3221487630) (lf 52231030448159) (lf 52231030448159)) (node (lf 12691792317210438467608) (lf 8781641079862801956934) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195163) (lf 1008911876090298432)) (node (node (lf 33538393350181) (lf 8707628896098669903892) (lf 33538393350181) (lf 33538393350181)) (lf 7449927751) (lf 1008889888743620632) (lf 98417699536910)) (node (node (lf 4362543157) (lf 990882084149297184) (lf 4362543157) (lf 4362543157)) (lf 17248952557) (lf 126453166161992) (lf 1112518863621029958))) (node (node (node (lf 10671546503) (lf 130849266073612) (lf 10671546503) (lf 10671546503)) (node (lf 1925327) (lf 103359999082544) (lf 1925327) (lf 1925327)) (lf 70926889590881) (lf 9150666010240467468316)) (node (node (lf 10625612834976808796184) (lf 5905973262) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15101304989) (lf 8781713150650979549278) (lf 15101304989) (lf 15101304989)) (lf 3260721) (lf 1035951066443415624)) (node (node (lf 129754989961380) (lf 999880487445659668) (lf 129754989961380) (lf 129754989961380)) (lf 7583899689) (lf 1144000076588236828) (lf 98416223518740)) (node (node (lf 138001528627387) (lf 990895278289027104) (lf 138001528627387) (lf 138001528627387)) (lf 2040055) (lf 1144050654123114616) (lf 84664140283916)))) (node (node (node (node (lf 89070240874630) (lf 1062930883167813644) (lf 89070240874630) (lf 89070240874630)) (node (lf 106115557073053) (lf 765702099828031524) (lf 106115557073053) (lf 106115557073053)) (lf 17114816731) (lf 1008889885857742872)) (node (node (lf 15944730714125) (lf 999920069864292364) (lf 15944730714125) (lf 15944730714125)) (node (lf 1794259) (lf 1071978764487606320) (lf 1794259) (lf 1794259)) (lf 141304224686273) (lf 8855473075661373751336)) (node (node (lf 11342766215) (lf 140746079010830) (lf 11342766215) (lf 11342766215)) (lf 9371954918371161129118) (lf 3277151) (lf 12012601356)) (node (node (lf 1482931) (lf 765696604954247194) (lf 1482931) (lf 1482931)) (lf 16175177901) (lf 94567328710700) (lf 806237802793877540))) (node (node (node (lf 1400971) (lf 108856349032460) (lf 1400971) (lf 1400971)) (node (lf 12819325087) (lf 891802892078989348) (lf 12819325087) (lf 12819325087)) (lf 141304224522429) (lf 6420223628153316507676)) (node (node (lf 121506572230805) (lf 999880487445102606) (lf 121506572230805) (lf 121506572230805)) (node (lf 1108003719927611542) (lf 8707863105269526151228) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685) (lf 1035922479140896812)) (node (node (lf 8633913991695816810634) (lf 765693303332274196) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1892579) (lf 3539325) (lf 135804450734092)) (node (node (lf 1515671) (lf 1071941381092212762) (lf 1515671) (lf 1515671)) (lf 1974385) (lf 1008908580441292858) (lf 140754065293360))) (node (node (node (lf 10182836931263069331474) (lf 891806189405683724) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 56630687899719) (lf 1153014971685535786) (lf 56630687899719) (lf 56630687899719)) (lf 9408965512754617893054) (lf 7896071240443822080028)) (node (node (lf 122058542669978) (lf 122052099178510) (lf 122058542669978) (lf 122058542669978)) (node (lf 14832853147) (lf 9445795924111591833670) (lf 14832853147) (lf 14832853147)) (lf 3211553) (lf 8855446067257749012544)) (node (node (lf 59927477755949) (lf 999880487445331988) (lf 59927477755949) (lf 59927477755949)) (lf 1108016365720846534) (lf 1143997877564981272) (lf 108863664209934)) (node (node (lf 12416622761) (lf 93461709930528) (lf 12416622761) (lf 12416622761)) (lf 2023651) (lf 1008923973604081750) (lf 135804450734168))) (node (node (node (lf 48930482233365) (lf 990895278289027084) (lf 48930482233365) (lf 48930482233365)) (node (lf 1925259) (lf 1153024867290284080) (lf 1925259) (lf 1925259)) (lf 70926621089889) (lf 8264916051025648255006)) (node (node (lf 10625756967207516209176) (lf 130849266073614) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1826911) (lf 3350935) (lf 1117019159478976584)) (node (node (lf 61026184060943) (lf 8781641052375011262484) (lf 61026184060943) (lf 61026184060943)) (lf 16040960235) (lf 837756401438113822) (lf 135800021057562)) (node (node (lf 7010609527555859234970) (lf 1153024867290284064) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8121131097) (lf 702645109585575960) (lf 3221340172))))) (node (node (node (node (node (lf 155653) (lf 129749619949580) (lf 155653) (lf 155653)) (node (lf 35738222026805) (lf 120952453791776) (lf 35738222026805) (lf 35738222026805)) (lf 140754200477880) (lf 8264898033328603856920)) (node (node (lf 120409073885339) (lf 108857557303308) (lf 120409073885339) (lf 120409073885339)) (node (lf 1695943) (lf 1153030364848504880) (lf 1695943) (lf 1695943)) (lf 141304359002361) (lf 1008893184392626206)) (node (node (lf 1351717) (lf 1153024867290284046) (lf 1351717) (lf 1351717)) (lf 1576329145255452702) (lf 3211591) (lf 9298167937122211463254)) (node (node (lf 130853629149350) (lf 738675003700281370) (lf 130853629149350) (lf 130853629149350)) (lf 16846282987) (lf 1080950781316562974) (lf 12012879904))) (node (node (node (lf 4764852231) (lf 846761396367736844) (lf 4764852231) (lf 4764852231)) (node (lf 9298023808194401697964) (lf 846766893926055972) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 2072701) (lf 8855401009271242670104)) (node (node (lf 18143888187405) (lf 1071978764487606284) (lf 18143888187405) (lf 18143888187405)) (node (lf 14832787605) (lf 8117459208518689669180) (lf 14832787605) (lf 14832787605)) (lf 141303419248833) (lf 8264925065921484406828)) (node (node (lf 3288670245) (lf 1071978764487606286) (lf 3288670245) (lf 3288670245)) (lf 53332690051105) (lf 3211631) (lf 98417296834572)) (node (node (lf 103916265447589) (lf 1071941381091885082) (lf 103916265447589) (lf 103916265447589)) (lf 1648379043718676526) (lf 1144008872681259052) (lf 1062947929759514666))) (node (node (node (lf 1215997190170861574) (lf 130849265942540) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1581121) (lf 1153011673150980132) (lf 1581121) (lf 1581121)) (lf 115457138711704186634616894) (lf 8855193845887406506012)) (node (node (lf 120958896808090) (lf 891797393312530446) (lf 120958896808090) (lf 120958896808090)) (node (lf 66526426882121) (lf 9445804925813288452156) (lf 66526426882121) (lf 66526426882121)) (lf 3260687) (lf 9371981911925203976236)) (node (node (lf 33538393350187) (lf 999880487445200916) (lf 33538393350187) (lf 33538393350187)) (lf 1941731) (lf 702645114081869848) (lf 130853897093132)) (node (node (lf 1564839) (lf 8781713113267584204826) (lf 1564839) (lf 1564839)) (lf 8657969261) (lf 1035933476740448320) (lf 1153024870713393212))) (node (node (node (lf 810733705035423890) (lf 1071950177184858124) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 126458200178887) (lf 1062942977796276266) (lf 126458200178887) (lf 126458200178887)) (lf 70927023841345) (lf 1008892084880998428)) (node (node (lf 35736342749209) (lf 990882084149297166) (lf 35736342749209) (lf 35736342749209)) (node (lf 16846119067) (lf 1071986461069115480) (lf 16846119067) (lf 16846119067)) (lf 3195173) (lf 9298276011418640646208)) (node (node (lf 103915460059301) (lf 8707709960891962720276) (lf 103915460059301) (lf 103915460059301)) (lf 7584145481) (lf 864776899690758172) (lf 135804450734094)) (node (node (lf 12416524441) (lf 108856349163552) (lf 12416524441) (lf 12416524441)) (lf 1859795) (lf 1117015862219309152) (lf 1062970470351863900)))) (node (node (node (node (lf 286739) (lf 81366008102924) (lf 286739) (lf 286739)) (node (lf 95509714830349899919622172) (lf 999920069864292384) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8523849851) (lf 9297933715856727310360)) (node (node (lf 8043618171440365453450) (lf 1071965570347876364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16040714439) (lf 130849266401328) (lf 16040714439) (lf 16040714439)) (lf 141304358969569) (lf 7084324435803647606824)) (node (node (lf 99517145063587) (lf 1062958370958917646) (lf 99517145063587) (lf 99517145063587)) (lf 140202833862871) (lf 3342663) (lf 9372026976508780085344)) (node (node (lf 62125695688745) (lf 84668301180954) (lf 62125695688745) (lf 62125695688745)) (lf 9224444023324234498218) (lf 783718703467708456) (lf 135804450734112))) (node (node (node (lf 13355901063) (lf 999883785980035084) (lf 13355901063) (lf 13355901063)) (node (lf 4362592315) (lf 999889283538354212) (lf 4362592315) (lf 4362592315)) (lf 114852675792889672658288700) (lf 9150593950447406153752)) (node (node (lf 51129505521677) (lf 1153052355081388044) (lf 51129505521677) (lf 51129505521677)) (node (lf 1761367) (lf 1062952873400926268) (lf 1761367) (lf 1761367)) (lf 9482761497348356702400) (lf 8486313016404165951532)) (node (node (lf 1400875) (lf 693635708623208468) (lf 1400875) (lf 1400875)) (lf 53332555800609) (lf 3342703) (lf 16576282636)) (node (node (lf 846777897163571348) (lf 8191201130125690634266) (lf 846777897163571348) (lf 846777897163571348)) (lf 140203907735727) (lf 1008901983371526190) (lf 108863664209968))) (node (node (node (lf 14161191059) (lf 846766893925957644) (lf 14161191059) (lf 14161191059)) (node (lf 70922862469153) (lf 8781650068370359042084) (lf 70922862469153) (lf 70922862469153)) (lf 141304358756543) (lf 7084333436405832597532)) (node (node (lf 52229017165851) (lf 1153006175592333326) (lf 52229017165851) (lf 52229017165851)) (node (lf 53332287234073) (lf 1071965570348023878) (lf 53332287234073) (lf 53332287234073)) (lf 3195157) (lf 9150666020136072118318)) (node (node (lf 59926403964965) (lf 738671708655091732) (lf 59926403964965) (lf 59926403964965)) (lf 15839543460) (lf 864774700667502616) (lf 12012748814)) (node (node (lf 2023591) (lf 846766893925957664) (lf 2023591) (lf 2023591)) (lf 141303419363565) (lf 1144019867797536832) (lf 999907980940656710))) (node (node (node (lf 14429659287) (lf 120952453464076) (lf 14429659287) (lf 14429659287)) (node (lf 1035945575865442438) (lf 8707863095373921501226) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 70927023743041) (lf 9150548916650155622428)) (node (node (lf 53328528777241) (lf 990885382684229646) (lf 53328528777241) (lf 53328528777241)) (node (lf 15101305051) (lf 8781650099156684619868) (lf 15101305051) (lf 15101305051)) (lf 3326251) (lf 1035945568885194824)) (node (node (lf 103365704237220) (lf 8707754996888236507156) (lf 103365704237220) (lf 103365704237220)) (lf 6912811049) (lf 1080949681804935196) (lf 135805658841102)) (node (node (lf 33539064422427) (lf 129749620228128) (lf 33539064422427) (lf 33539064422427)) (lf 8389599349) (lf 1135039056821846128) (lf 1071986465699643500)))) (node (node (node (node (lf 1204363) (lf 81369766199308) (lf 1204363) (lf 1204363)) (node (lf 139101174472891) (lf 1153043558988234784) (lf 139101174472891) (lf 139101174472891)) (lf 16980599019) (lf 8264925054926368129048)) (node (node (lf 18143888236557) (lf 129749620555788) (lf 18143888236557) (lf 18143888236557)) (node (lf 1974497) (lf 1071977664975962160) (lf 1974497) (lf 1974497)) (lf 141304358772929) (lf 1080956277062434856)) (node (node (lf 810742502202319010) (lf 122052099637262) (lf 810742502202319010) (lf 810742502202319010)) (lf 140202699579551) (lf 3342685) (lf 9372063014101892137072)) (node (node (lf 11216124835161333678124) (lf 8781388854094412939290) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16175177963) (lf 1080956278874701864) (lf 135805524607008))) (node (node (node (lf 1384601) (lf 93461307195404) (lf 1384601) (lf 1384601)) (node (lf 12953575583) (lf 846766895805202468) (lf 12953575583) (lf 12953575583)) (lf 139105067049149) (lf 8264852999531353325596)) (node (node (lf 51131384569877) (lf 846758097832804366) (lf 51131384569877) (lf 51131384569877)) (node (lf 122609976631495) (lf 8707854098070271393852) (lf 122609976631495) (lf 122609976631495)) (lf 3178765) (lf 9150449846254446313516)) (node (node (lf 129204227498147) (lf 8191048004439824875540) (lf 129204227498147) (lf 129204227498147)) (lf 17248821471) (lf 3219847) (lf 12013207564)) (node (node (lf 1515699) (lf 8707755000186771390490) (lf 1515699) (lf 1515699)) (lf 9372026984762365821102) (lf 1135002772938129454) (lf 130853897093168))) (node (node (node (lf 1220629) (lf 1062939679260966924) (lf 1220629) (lf 1220629)) (node (lf 140750441922744) (lf 999892582073237546) (lf 140750441922744) (lf 140750441922744)) (lf 9445881521099734106302) (lf 7896017197248293535772)) (node (node (lf 52228882915343) (lf 108856349032462) (lf 52228882915343) (lf 52228882915343)) (node (lf 14967087323) (lf 8707863110767084290118) (lf 14967087323) (lf 14967087323)) (lf 3277083) (lf 1116998268757803072)) (node (node (lf 26941055082509) (lf 846758097833033748) (lf 26941055082509) (lf 26941055082509)) (lf 7449927719) (lf 1080947482781679640) (lf 12012879886)) (node (node (lf 4362543145) (lf 999889283538255904) (lf 4362543145) (lf 4362543145)) (lf 140753663541484) (lf 131950724382792) (lf 1071965574978715718))) (node (node (node (lf 14429708439) (lf 140746078683148) (lf 14429708439) (lf 14429708439)) (node (lf 1695883) (lf 990895278289027120) (lf 1695883) (lf 1695883)) (lf 70926889590849) (lf 9372062967922403770396)) (node (node (lf 10625756950164884652056) (lf 120952453464078) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139103322218653) (lf 9445804952201567518828) (lf 139103322218653) (lf 139103322218653)) (lf 3309873) (lf 1080987063388209224)) (node (node (lf 1433647) (lf 1062930883168370708) (lf 1433647) (lf 1433647)) (lf 8120770601) (lf 756691608145297438) (lf 1062947928283119636)) (node (node (lf 103916399583387) (lf 999902477677985824) (lf 103916399583387) (lf 103916399583387)) (lf 2089207) (lf 1144052853146370172) (lf 2147598348)))) (node (node (node (node (lf 1409392645) (lf 1071938082556772364) (lf 1409392645) (lf 1409392645)) (node (lf 139101174472877) (lf 765702102512386084) (lf 139101174472877) (lf 139101174472877)) (lf 17114816699) (lf 1035911484024619032)) (node (node (lf 51129237069845) (lf 1062970465587003404) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728659) (lf 1153043558988234800) (lf 1728659) (lf 1728659)) (lf 141304224555201) (lf 9150620980841263448104)) (node (node (lf 15503532199) (lf 999920069864292366) (lf 15503532199) (lf 15503532199)) (lf 9371950412022486253726) (lf 3318163) (lf 16576004108)) (node (node (lf 1532083) (lf 8781415875692177211418) (lf 1532083) (lf 1532083)) (lf 139104396091565) (lf 1008900883859898412) (lf 98417296932900))) (node (node (node (lf 1206988891270258692) (lf 5905842188) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 17114325179) (lf 8117459195324550135844) (lf 17114325179) (lf 17114325179)) (lf 139104127525053) (lf 7084306414808068325404)) (node (node (lf 121508719730843) (lf 1071938082556772366) (lf 121508719730843) (lf 121508719730843)) (node (lf 1108007568553853078) (lf 8781650081564498575420) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293453) (lf 1116987273641525292)) (node (node (lf 8633913990596238000266) (lf 81367081943060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1925347) (lf 3359103) (lf 122057803939852)) (node (node (lf 2023609) (lf 8191345245313766752282) (lf 2023609) (lf 2023609)) (lf 7584211053) (lf 1135009370007896122) (lf 999902483382517820))) (node (node (node (lf 10182836931263069331460) (lf 93464394285068) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1468229559387750471) (lf 846770194340085802) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 2105473) (lf 8265006121918684200988)) (node (node (lf 122058542669974) (lf 129749620097038) (lf 122058542669974) (lf 122058542669974)) (node (lf 14967070931) (lf 999920069864292440) (lf 14967070931) (lf 14967070931)) (lf 3244321) (lf 9150593972437638709312)) (node (node (lf 59926672416781) (lf 1062930883168043028) (lf 59926672416781) (lf 59926672416781)) (lf 1108016365720846502) (lf 711654512359882780) (lf 135802974158862)) (node (node (lf 12416622745) (lf 990885382684229664) (lf 12416622745) (lf 12416622745)) (lf 2023635) (lf 1080981567642140758) (lf 122057803939928))) (node (node (node (lf 10268893333) (lf 999902477677985804) (lf 10268893333) (lf 10268893333)) (node (lf 128657491869834) (lf 108857557303344) (lf 128657491869834) (lf 128657491869834)) (lf 70926621089857) (lf 8486285987109820284958)) (node (node (lf 2885984291) (lf 140746078683150) (lf 2885984291) (lf 2885984291)) (lf 69825498701911) (lf 3375425) (lf 1117024657037197384)) (node (node (lf 61026049810447) (lf 8707863083279293595668) (lf 61026049810447) (lf 61026049810447)) (lf 15906726115) (lf 864777999202385950) (lf 1112518860668239898)) (node (node (lf 9224227824150620029098) (lf 108857557303328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8658034777) (lf 7895909108658213191704) (lf 108856348885004))))) (node (node (node (node (node (lf 286725) (lf 130849265795084) (lf 286725) (lf 286725)) (node (lf 68723839311931) (lf 122052099637280) (lf 68723839311931) (lf 68723839311931)) (lf 16712122552) (lf 7084324427007554584600)) (node (node (lf 6862900449933387776138) (lf 990900775847247884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1827023) (lf 120952453791792) (lf 1827023) (lf 1827023)) (lf 141304359002353) (lf 1080950779504295966)) (node (node (lf 29140078370853) (lf 108857557303310) (lf 29140078370853) (lf 29140078370853)) (lf 123710025195735) (lf 3227975) (lf 9150666042126304673878)) (node (node (lf 130854635823274) (lf 765696601867157530) (lf 130854635823274) (lf 130854635823274)) (lf 16040943787) (lf 1116979578335592478) (lf 16576282656))) (node (node (node (lf 1237127) (lf 891797393312530444) (lf 1237127) (lf 1237127)) (node (lf 9298023808194401697948) (lf 891802890870849572) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70926889492541) (lf 9150548914451132366872)) (node (node (lf 33537319477269) (lf 1153043558988234764) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728661) (lf 8191246184813662093372) (lf 1728661) (lf 1728661)) (lf 9482770506747171700928) (lf 8486285994806401679404)) (node (node (lf 11342766245) (lf 1153043558988234766) (lf 11342766245) (lf 11342766245)) (lf 70925010329689) (lf 3244399) (lf 98417699536908)) (node (node (lf 103916265447573) (lf 1153006175592513562) (lf 103916265447573) (lf 103916265447573)) (lf 1648386740367253550) (lf 837765197531136046) (lf 1071955129014272042))) (node (node (node (lf 1812111379) (lf 140746078552076) (lf 1812111379) (lf 1812111379)) (node (lf 35738221944865) (lf 8191345250811324891172) (lf 35738221944865) (lf 35738221944865)) (lf 141304358985967) (lf 9150341751067296202780)) (node (node (lf 120958896808084) (lf 84668301131790) (lf 120958896808084) (lf 120958896808084)) (node (lf 48934106505241) (lf 990900775847395398) (lf 48934106505241) (lf 48934106505241)) (lf 3293455) (lf 1008901980485648430)) (node (node (lf 26941055131661) (lf 1062930883167911956) (lf 26941055131661) (lf 26941055131661)) (lf 15906660517) (lf 711652313336627224) (lf 135805658841100)) (node (node (lf 1564823) (lf 9445804907121590779930) (lf 1564823) (lf 1564823)) (lf 7584194609) (lf 1080969473014235200) (lf 1153057306910392380))) (node (node (node (lf 10268893331) (lf 103358119936012) (lf 10268893331) (lf 10268893331)) (node (lf 117661570228358) (lf 1071950177185234986) (lf 117661570228358) (lf 117661570228358)) (lf 70927023808625) (lf 1035913683047874588)) (node (node (lf 53328528793625) (lf 1071946878649925646) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224371956933029675162) (lf 1153051255569743960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227941) (lf 9372062987713613070400)) (node (node (lf 130303739125925) (lf 8781496937186935144468) (lf 130303739125925) (lf 130303739125925)) (lf 7584145449) (lf 85771235688476) (lf 135804584968206)) (node (node (lf 16711622825) (lf 5905973280) (lf 16711622825) (lf 16711622825)) (lf 1859763) (lf 1135030260728823904) (lf 1112518865097424988)))) (node (node (node (node (lf 1161947396767268868) (lf 81367081844748) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 106115557187765) (lf 1062970465587003424) (lf 106115557187765) (lf 106115557187765)) (lf 8389615675) (lf 9371720692151699734552)) (node (node (lf 8043618172539877081226) (lf 1153030364848504844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16040845519) (lf 140746079010864) (lf 16040845519) (lf 16040845519)) (lf 141304358969537) (lf 963862685005971496)) (node (node (lf 11342749859) (lf 1071965570347876366) (lf 11342749859) (lf 11342749859)) (lf 123710025162911) (lf 3277145) (lf 9372063005305799114848)) (node (node (lf 62126769446959) (lf 990876586591125530) (lf 62126769446959) (lf 62126769446959)) (lf 1941613) (lf 92368305455144) (lf 122057803939872))) (node (node (node (lf 13356032135) (lf 1062934181702746124) (lf 13356032135) (lf 13356032135)) (node (lf 8523358271) (lf 1062939679261065252) (lf 8523358271) (lf 8523358271)) (lf 141304224768221) (lf 9150666008041444212760)) (node (node (lf 51131384602653) (lf 693635708220506126) (lf 51131384602653) (lf 51131384602653)) (node (lf 52232775721043) (lf 1071960072789884988) (lf 52232775721043) (lf 52232775721043)) (lf 3219847) (lf 864785691287486508)) (node (node (lf 32438747504683) (lf 6272586620770541846548) (lf 32438747504683) (lf 32438747504683)) (lf 70925010313249) (lf 3391859) (lf 103366105989132)) (node (node (lf 828761849185206420) (lf 9445579727140221845530) (lf 828761849185206420) (lf 828761849185206420)) (lf 9372026984762366017742) (lf 1035923581135798318) (lf 135804450734128))) (node (node (node (lf 10403111059) (lf 891802890870751244) (lf 10403111059) (lf 10403111059)) (node (lf 96718788228421268288241712) (lf 846770192460939306) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 140204578824415) (lf 8264925057125391384604)) (node (node (lf 34636831121423) (lf 90162369658894) (lf 34636831121423) (lf 34636831121423)) (node (lf 66526963769369) (lf 8191345269503022563398) (lf 66526963769369) (lf 66526963769369)) (lf 3227925) (lf 8265105214304626065460)) (node (node (lf 33538124898317) (lf 765693303735009300) (lf 33538124898317) (lf 33538124898317)) (lf 1892455) (lf 83572212432920) (lf 16576151566)) (node (node (lf 2023575) (lf 891802890870751264) (lf 2023575) (lf 2023575)) (lf 16175194349) (lf 117657073008712) (lf 1112511167039520838))) (node (node (node (lf 10671546515) (lf 122052099309580) (lf 10671546515) (lf 10671546515)) (node (lf 5973286983) (lf 8781650071668893925418) (lf 5973286983) (lf 5973286983)) (lf 70927023611969) (lf 9150593952646429409308)) (node (node (lf 53330676293661) (lf 103358119936014) (lf 53330676293661) (lf 53330676293661)) (node (lf 14832853149) (lf 8781713149551467921500) (lf 14832853149) (lf 14832853149)) (lf 3178801) (lf 1080981565829988424)) (node (node (lf 129753983303844) (lf 8781541973183208931348) (lf 129753983303844) (lf 129753983303844)) (lf 8121098313) (lf 1116978478823964700) (lf 140749501890574)) (node (node (lf 105016045559979) (lf 130849266073632) (lf 105016045559979) (lf 105016045559979)) (lf 991351) (lf 1144046256076603504) (lf 1112519965682810988)))) (node (node (node (node (lf 1335435) (lf 990873288056143884) (lf 1335435) (lf 1335435)) (node (lf 103916399599773) (lf 1071986461069115424) (lf 103916399599773) (lf 103916399599773)) (lf 16980598971) (lf 9150368770466037219352)) (node (node (lf 33537319477275) (lf 130849266401292) (lf 33537319477275) (lf 33537319477275)) (node (lf 16107962574) (lf 1153042459476590640) (lf 16107962574) (lf 16107962574)) (lf 141304224751857) (lf 1116985074618269736)) (node (node (lf 11342766243) (lf 129749620555790) (lf 11342766243) (lf 11342766243)) (lf 9371954918371161194702) (lf 3211615) (lf 9372081028500401651824)) (node (node (lf 11216124835161333678120) (lf 765696602269892634) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16980484331) (lf 783720902490964012) (lf 130853897093152))) (node (node (node (lf 11275534470) (lf 3221487628) (lf 11275534470) (lf 11275534470)) (node (lf 17114341567) (lf 8707709969688055742500) (lf 17114341567) (lf 17114341567)) (lf 141304224653533) (lf 8486213928416270598172)) (node (node (lf 51131384569869) (lf 891794094777597966) (lf 51131384569869) (lf 51131384569869)) (node (lf 1108007568553951430) (lf 8781641074365243818044) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195149) (lf 963864884029227052)) (node (node (lf 6862972516324592599178) (lf 8707556838504631844884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 17248821469) (lf 3391869) (lf 16576610316)) (node (node (lf 1564857) (lf 999883785980543002) (lf 1564857) (lf 1564857)) (lf 9372026984762097385646) (lf 1144009972192886830) (lf 140749501890608))) (node (node (node (lf 29138736029715) (lf 93461709930508) (lf 29138736029715) (lf 29138736029715)) (node (lf 140750441906360) (lf 1062942977795948586) (lf 140750441906360) (lf 140750441906360)) (lf 9445881521099733975230) (lf 8486313007608072929308)) (node (node (lf 104464276209814) (lf 5905842190) (lf 104464276209814) (lf 104464276209814)) (node (lf 14832853203) (lf 8781650087062056714310) (lf 14832853203) (lf 14832853203)) (lf 3326235) (lf 8265105220901695832128)) (node (node (lf 59926672416805) (lf 891794094777827348) (lf 59926672416805) (lf 59926672416805)) (lf 131407143526599) (lf 1116976279800709144) (lf 16576282638)) (node (node (lf 4362543129) (lf 1062939679260966944) (lf 4362543129) (lf 4362543129)) (lf 111830139851395718072385586) (lf 136348770959432) (lf 1112519963132674118))) (node (node (node (lf 14429642887) (lf 891816085010481164) (lf 14429642887) (lf 14429642887)) (node (lf 1925339) (lf 999902477677985840) (lf 1925339) (lf 1925339)) (lf 70926889525313) (lf 6420241643651337650206)) (node (node (lf 10625756967207516225564) (lf 122052099309582) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 16980353181) (lf 3408183) (lf 1117015860944044104)) (node (node (lf 26941189349391) (lf 1071938082557329428) (lf 26941189349391) (lf 26941189349391)) (lf 1621361844068073544) (lf 774706006654812190) (lf 1112518860265586708)) (node (node (lf 138001394393259) (lf 1062952873400696864) (lf 138001394393259) (lf 138001394393259)) (lf 2023655) (lf 5829873772398985314328) (lf 90162369511436)))) (node (node (node (node (lf 2483134469) (lf 1153002877057400844) (lf 2483134469) (lf 2483134469)) (node (lf 139101174472861) (lf 8117333094534983532580) (lf 139101174472861) (lf 139101174472861)) (lf 16846250171) (lf 1080947480969412632)) (node (node (lf 33537051025421) (lf 1071977664975962124) (lf 33537051025421) (lf 33537051025421)) (node (lf 14698602707) (lf 1071986461069115440) (lf 14698602707) (lf 14698602707)) (lf 141303956250849) (lf 9150666016837537234984)) (node (node (lf 15503515811) (lf 1062970465587003406) (lf 15503515811) (lf 15503515811)) (lf 1843297) (lf 3342687) (lf 98416625664012)) (node (node (lf 1466531) (lf 84668301312026) (lf 1466531) (lf 1466531)) (lf 1135039063399415980) (lf 1035922481624170540) (lf 1071955128611618852))) (node (node (node (lf 148436083138566) (lf 120952453333004) (lf 148436083138566) (lf 148436083138566)) (node (lf 12819226783) (lf 8191246171619522560036) (lf 12819226783) (lf 12819226783)) (lf 2089087) (lf 756690504137375772)) (node (node (lf 121508719730837) (lf 1153002877057400846) (lf 121508719730837) (lf 121508719730837)) (node (lf 53332287348809) (lf 9445732868219250393148) (lf 53332287348809) (lf 53332287348809)) (lf 3162383) (lf 9150593961442522431532)) (node (node (lf 8633913991695749628042) (lf 846758097832902676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1859747) (lf 3383707) (lf 135804584968204)) (node (node (lf 1564851) (lf 8707854079378573721626) (lf 1564851) (lf 1564851)) (lf 62129856946225) (lf 105562444988480) (lf 1112511166368432188))) (node (node (node (lf 86321931657363) (lf 990885382684229644) (lf 86321931657363) (lf 86321931657363)) (node (lf 1468220762355195910) (lf 8707709972986590625834) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 70927023841401) (lf 8855301932278463594524)) (node (node (lf 999903581552459926) (lf 130849265942542) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16846151899) (lf 1062970465587003480) (lf 16846151899) (lf 16846151899)) (lf 3277089) (lf 9150666030031676768320)) (node (node (lf 33538124849165) (lf 1153002877057630228) (lf 33538124849165) (lf 33538124849165)) (lf 1108012517094375590) (lf 756690508633669660) (lf 12013207566)) (node (node (lf 12953526441) (lf 1062942977795899424) (lf 12953526441) (lf 12953526441)) (lf 2023603) (lf 1117010364661170262) (lf 129754385449048))) (node (node (node (lf 12416393365) (lf 1062952873400696844) (lf 12416393365) (lf 12416393365)) (node (lf 893021) (lf 990900775847247920) (lf 893021) (lf 893021)) (lf 70926620958785) (lf 8265006123018195828766)) (node (node (lf 11208532131) (lf 103359999082510) (lf 11208532131) (lf 11208532131)) (lf 69825364418591) (lf 3522881) (lf 8486511197877514797142)) (node (node (lf 131403384971431) (lf 8781650059574266019860) (lf 131403384971431) (lf 131403384971431)) (lf 16846266603) (lf 86870747316254) (lf 1071955127940530202)) (node (node (lf 9224227824150620029082) (lf 990900775847247904) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8120901689) (lf 8264843990133075312664) (lf 5905694732))))) (node (node (node (node (node (lf 155655) (lf 140746078404620) (lf 155655) (lf 155655)) (node (lf 68723839311925) (lf 129749620555808) (lf 68723839311925) (lf 68723839311925)) (lf 140754200477880) (lf 8264916047727113371672)) (node (node (lf 8043492070650799079562) (lf 999907975236206604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1958095) (lf 122052099637296) (lf 1958095) (lf 1958095)) (lf 141304359002337) (lf 1116979577060130846)) (node (node (lf 88253503491431971867082756) (lf 990900775847247886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140202833862875) (lf 3260743) (lf 9150621011627589025888)) (node (node (lf 130854635823270) (lf 84665616826394) (lf 130854635823270) (lf 130854635823270)) (lf 15772442795) (lf 1134993976845107230) (lf 12013207584))) (node (node (node (lf 1368199) (lf 84668301131788) (lf 1368199) (lf 1368199)) (node (lf 9298023808193998979228) (lf 90165859450916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 68726792364093) (lf 8486511163792654336024)) (node (node (lf 51129505521685) (lf 1071986461069115404) (lf 51129505521685) (lf 51129505521685)) (node (lf 1810581) (lf 8707755018878469062716) (lf 1810581) (lf 1810581)) (lf 9482770506747171569856) (lf 8855220876281263800364)) (node (node (lf 12416524453) (lf 1153051255569743886) (lf 12416524453) (lf 12416524453)) (lf 53332690018337) (lf 3285391) (lf 135801094881292)) (node (node (lf 103915996881045) (lf 846761398247063578) (lf 103915996881045) (lf 103915996881045)) (lf 132507192090855) (lf 864786795295408174) (lf 103366105989168))) (node (node (node (lf 10134659219) (lf 765702099425329164) (lf 10134659219) (lf 10134659219)) (node (lf 70922862567473) (lf 8707854084876131860516) (lf 70922862567473) (lf 70922862567473)) (lf 141304358985951) (lf 6420241642551826022428)) (node (node (lf 1302559) (lf 990876586591076366) (lf 1302559) (lf 1302559)) (node (lf 66526426882073) (lf 999907975236354118) (lf 66526426882073) (lf 66526426882073)) (lf 3326223) (lf 1080959575597318190)) (node (node (lf 59926672416811) (lf 1071938082556870676) (lf 59926672416811) (lf 59926672416811)) (lf 1859749) (lf 774702708119928856) (lf 140749501890572)) (node (node (lf 2023615) (lf 765702099425329184) (lf 2023615) (lf 2023615)) (lf 70926084186161) (lf 1116998270033264704) (lf 990900781685899334))) (node (node (node (lf 10671562903) (lf 108856349163532) (lf 10671562903) (lf 10671562903)) (node (lf 126457663250566) (lf 8707854088174666743850) (lf 126457663250566) (lf 126457663250566)) (lf 70927023808609) (lf 1116978477548503068)) (node (node (lf 53330676293663) (lf 1153011673150554126) (lf 53330676293663) (lf 53330676293663)) (node (lf 1810525) (lf 1153052355081388120) (lf 1810525) (lf 1810525)) (lf 3162411) (lf 9372081002112122585152)) (node (node (lf 130304812884139) (lf 9445579723841686962196) (lf 130304812884139) (lf 130304812884139)) (lf 8121016393) (lf 963856091493089308) (lf 129754385448974)) (node (node (lf 16711622809) (lf 120952453464096) (lf 16711622809) (lf 16711622809)) (lf 1728691) (lf 1144037459983581280) (lf 1071977669606621276)))) (node (node (node (node (lf 1138823) (lf 846758097832804364) (lf 1138823) (lf 1138823)) (node (lf 106115557187757) (lf 1071977664975962144) (lf 106115557187757) (lf 106115557187757)) (lf 8523833403) (lf 783709902878392344)) (node (node (lf 1286173) (lf 120952453791756) (lf 1286173) (lf 1286173)) (node (lf 16175079631) (lf 999920069864292400) (lf 16175079631) (lf 16175079631)) (lf 141304358904033) (lf 1008898681950765096)) (node (node (lf 11611218085) (lf 1153030364848504846) (lf 11611218085) (lf 11611218085)) (lf 140202833862863) (lf 3195229) (lf 9150666050922397696102)) (node (node (lf 62126769446953) (lf 1062934181702795290) (lf 62126769446953) (lf 62126769446953)) (lf 68727060930605) (lf 1008898684836642856) (lf 135804584968224))) (node (node (node (lf 1253511) (lf 1071941381091704844) (lf 1253511) (lf 1253511)) (node (lf 12953575611) (lf 1153011673150652452) (lf 12953575611) (lf 12953575611)) (lf 141304224768189) (lf 711654507863588892)) (node (node (lf 33537050976269) (lf 81366008102926) (lf 33537050976269) (lf 33537050976269)) (node (lf 52232775721031) (lf 1153024867290513468) (lf 52232775721031) (lf 52232775721031)) (lf 3227907) (lf 7896071249239915102252)) (node (node (lf 1342097980676988962) (lf 693635712381304852) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 70925010280481) (lf 3252619) (lf 108863664209932)) (node (node (lf 846776247694688404) (lf 891797394520850458) (lf 846776247694688404) (lf 846776247694688404)) (lf 9372026984762366017710) (lf 1080959577409585198) (lf 129754385449008))) (node (node (node (lf 14161240211) (lf 90165859352588) (lf 14161240211) (lf 14161240211)) (node (lf 106115624304824) (lf 93464394334250) (lf 106115624304824) (lf 106115624304824)) (lf 140204578693311) (lf 8855220867485170778140)) (node (node (lf 52229017165839) (lf 93461307195406) (lf 52229017165839) (lf 52229017165839)) (node (lf 66526426767385) (lf 8707854103567829532742) (lf 66526426767385) (lf 66526426767385)) (lf 3162395) (lf 963875879145504832)) (node (node (lf 59926403964941) (lf 765693306419363860) (lf 59926403964941) (lf 59926403964941)) (lf 7449927779) (lf 963853892469833752) (lf 135800692178958)) (node (node (lf 9076653869361316282518) (lf 90165859352608) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 17248952559) (lf 123154631229512) (lf 1062958375723958342))) (node (node (node (lf 14429642899) (lf 129749620228108) (lf 14429642899) (lf 14429642899)) (node (lf 1794255) (lf 9445795908718429044778) (lf 1794255) (lf 1794255)) (lf 70926889590897) (lf 9150620974244193681436)) (node (node (lf 53330676293657) (lf 108856349163534) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980386013) (lf 9445804943405474496604) (lf 16980386013) (lf 16980386013)) (lf 3211569) (lf 1117010363385823304)) (node (node (lf 129754989961386) (lf 990873288056700948) (lf 129754989961386) (lf 129754989961386)) (lf 8121098281) (lf 1134992877333479452) (lf 140754065293326)) (node (node (lf 105016045559963) (lf 140746078683168) (lf 105016045559963) (lf 105016045559963)) (lf 1040503) (lf 1135043454868357240) (lf 1153057310265835630)))) (node (node (node (node (lf 1335443) (lf 999880487445102604) (lf 1335443) (lf 1335443)) (node (lf 106115557138589) (lf 1153051255569743904) (lf 106115557138589) (lf 106115557138589)) (lf 17114816747) (lf 963853888912949272)) (node (node (lf 51129505521691) (lf 140746079010828) (lf 51129505521691) (lf 51129505521691)) (node (lf 1761491) (lf 1062971565098647600) (lf 1761491) (lf 1761491)) (lf 141304224751841) (lf 9150593959243499175976)) (node (node (lf 11745435815) (lf 130849266401294) (lf 11745435815) (lf 11745435815)) (lf 8265145767599913156766) (lf 3244383) (lf 9372081032898448162936)) (node (node (lf 11216124835161333661736) (lf 7305676349792728727578) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16980517101) (lf 864785695783780396) (lf 135805658841120))) (node (node (node (lf 1269899) (lf 103358119804940) (lf 1269899) (lf 1269899)) (node (lf 12819325103) (lf 9445579732637779984420) (lf 12819325103) (lf 12819325103)) (lf 141304224653501) (lf 6346436651858344083484)) (node (node (lf 103914386186389) (lf 81369766199310) (lf 103914386186389) (lf 103914386186389)) (node (lf 1108007568553951382) (lf 9445723861019995635772) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244301) (lf 1008900880974020652)) (node (node (lf 8633859947400709554314) (lf 8781343814799604269076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 140752589668572) (lf 3416479) (lf 120958292295692)) (node (node (lf 1515687) (lf 1062934181703254042) (lf 1515687) (lf 1515687)) (lf 9372022478413690945710) (lf 1008905281906409524) (lf 140746079264816))) (node (node (node (lf 10182728842672787832836) (lf 846770192460890124) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1630279) (lf 1071950177184907306) (lf 1630279) (lf 1630279)) (lf 9445881518900173848766) (lf 864776895194464284)) (node (node (lf 122056462254230) (lf 120952453333006) (lf 122056462254230) (lf 122056462254230)) (node (lf 16846135515) (lf 8781713137456840015942) (lf 16846135515) (lf 16846135515)) (lf 3178785) (lf 9150548936441364922432)) (node (node (lf 33538393350157) (lf 81369766428692) (lf 33538393350157) (lf 33538393350157)) (lf 131407143297191) (lf 1134990678310223896) (lf 108856349188110)) (node (node (lf 8120705081) (lf 1071946878649925664) (lf 8120705081) (lf 8120705081)) (lf 2056439) (lf 138547794247752) (lf 120958292295768))) (node (node (node (lf 7895918115861830975622) (lf 103359999082508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1794187) (lf 1062952873400696880) (lf 1794187) (lf 1794187)) (lf 70926889394241) (lf 7895981169550786134046)) (node (node (lf 10625756967207516225560) (lf 129749620228110) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1135030266232520860) (lf 3309885) (lf 1080990361923141704)) (node (node (lf 61026184060971) (lf 8707854076080038838292) (lf 61026184060971) (lf 61026184060971)) (lf 1621357445350228008) (lf 783713205909569566) (lf 98416625713178)) (node (node (lf 138001394393243) (lf 1071960072789655584) (lf 138001394393243) (lf 138001394393243)) (lf 2023639) (lf 7084252369413516525592) (lf 93461307047948)))) (node (node (node (node (lf 2483200005) (lf 84664543035404) (lf 2483200005) (lf 2483200005)) (node (lf 139100905971869) (lf 8191120070829955956772) (lf 139100905971869) (lf 139100905971869)) (lf 16846119099) (lf 1116976278525247512)) (node (node (lf 51129237069837) (lf 1153042459476590604) (lf 51129237069837) (lf 51129237069837)) (node (lf 14430134419) (lf 1153051255569743920) (lf 14430134419) (lf 14430134419)) (lf 141303956250817) (lf 7084333445201925619756)) (node (node (lf 15503581351) (lf 1071977664975962126) (lf 15503581351) (lf 15503581351)) (lf 53332690051161) (lf 3309929) (lf 12012748812)) (node (node (lf 1466515) (lf 990876586591256602) (lf 1466515) (lf 1466515)) (lf 1957999) (lf 1116987274916986924) (lf 98417699586090))) (node (node (node (lf 148437156880390) (lf 122052099178508) (lf 148437156880390) (lf 148437156880390)) (node (lf 17114325167) (lf 990882084149723172) (lf 17114325167) (lf 17114325167)) (lf 70927023726687) (lf 8264898035527627112476)) (node (node (lf 103364630364308) (lf 84664543035406) (lf 103364630364308) (lf 103364630364308)) (node (lf 66526963769431) (lf 8781713131959281877052) (lf 66526963769431) (lf 66526963769431)) (lf 3211535) (lf 9150620983040286703660)) (node (node (lf 1417261) (lf 81369766297620) (lf 1417261) (lf 1417261)) (lf 15772475619) (lf 3408255) (lf 129754385448972)) (node (node (lf 1466535) (lf 8707863086577828479002) (lf 1466535) (lf 1466535)) (lf 8657969263) (lf 963875882702389312) (lf 1062952878165819452))) (node (node (node (lf 10537345173) (lf 999892582073188364) (lf 10537345173) (lf 10537345173)) (node (lf 1468229558448218118) (lf 891806190613872682) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 70927023841393) (lf 9150449837458353291292)) (node (node (lf 18144022470681) (lf 140746078552078) (lf 18144022470681) (lf 18144022470681)) (node (lf 14967070875) (lf 1071977664975962200) (lf 14967070875) (lf 14967070875)) (lf 3326241) (lf 9298239982621621616704)) (node (node (lf 59926403915789) (lf 8117414150532183326740) (lf 59926403915789) (lf 59926403915789)) (lf 1108016365720617126) (lf 774704907143184412) (lf 16576610318)) (node (node (lf 12953526425) (lf 1071950177184858144) (lf 12953526425) (lf 12953526425)) (lf 2056403) (lf 1035951068926492768) (lf 130853897093208))) (node (node (node (lf 101165338640532) (lf 1071960072789655564) (lf 101165338640532) (lf 101165338640532)) (node (lf 761869) (lf 999907975236206640) (lf 761869) (lf 761869)) (lf 70926084087873) (lf 8855301933377975222302)) (node (node (lf 11476967587) (lf 999902477677985806) (lf 11476967587) (lf 11476967587)) (lf 1576329145255452758) (lf 3547567) (lf 8855446079352376918102)) (node (node (lf 131404458746027) (lf 8781713109969049321492) (lf 131404458746027) (lf 131404458746027)) (lf 15906726059) (lf 963857191004717086) (lf 1112519960179884058)) (node (node (lf 9224227823600260169882) (lf 1062958370958917664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 17181909238) (lf 9150287705672744402968) (lf 120952453185548))))))
set_option maxRecDepth 524288 in
private def p16969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc06a44fd83aa108c13b803704e6039406b8209062a0fdc27e84a7880a129a27ec3f701b2101c23340e581ca17045af855081cb03945b0854a81cb03bc07244a383aa09dc13980d903ae0c645b7858108c21622126c2350922094a115c015001e09cc0358b2483ab128c1158b6f049a03640ea8423006e0cc41168563018213ec14985bd0b8a2cdc18585bf058a017c2a544fb806e23c4064899c8947093406c84a104a6071c11a829309f62cac25144fb88ba11bc2f644a38be2117c2f444a183ba077c214c00f006908ae12680d9045607542bd82930b06117c23785890b0a08d40f08252849b08ac0ea824d081b15ec1c7c33316dd093611584a309420ccc5b785830b0a0db42be422d806e2dc441080ab133d08ae01b80d7066608245a881d501b2075c2e5845d0806171a104c037040b06e40da80d483af00dc2d241d583aa036423a846303ae2d4414985ec83af075406c847516ce2d920eacb6716a600dc22d833301ae08ac1028589045a075412682010412030c2ad41d5806e0ccc06b81d703aa16141a08544845b102c1f780370666035c115845b007213ec29e853b08820e7c0c1857707422d92102c22b08b600e4499848f091615e42c18585081a08140eb83eb049a13f427f853908520dbc1c6838f0ae615d4087816c845708ac1168579126616225b8c093012e21aa5b3cb6f0666038c06c847508e60a4c2a985e907e22c8a5a9c33116a62dbc19a8b6696df00dc5b789a1019223d25b7c0370196033c4604b6781b211d45b2c2930b052d4e01b833101ad2a7e1218b490bc629661f883fe945f2d242e347b781a6020210fc1c504a5074e2d5812d0b35036606c8037134a21cc0e98037134a23ec5b58a95043e0cc406b82f10ab5087e06489ee81b3036447d803914b200dc4d2827313de032414a87b7043e15dc0bd8aa08f6f00e45b381828b6b094410c82110aea15e40968577046308c45a945a58466094c0dc80d483a313ec0e84561852e0ae206cc037134a21cc06c81d3812627ba06cc0d9018e074c10f8aa0897b08f40c081c901a9087e5b3821d84e60a520f5c5050a5e13020e9c9ef11f600e452c8873002a0e7c0bd8183008216ac2b084bf0a6612d454f813f029205345178a79043a087c2d3811301de00cc2a440d991f61edc01c8a59006e269413b8273097a03644f780d705f20c5403980d5045208e4119823d16ca2a840bd85b50b4a16cc2d585a70816110c0f580ef0a76152429e803309f6162c0e9824c96cb21cc13c827316ca0eca5b5c27f10e512f601b89a510e609dc0478b6a81b3031c25e85310966036225ec8fb006e269425e84cf16db00f4003808081b321cc01b803914b2090406e8933002a003c13980d901aa06e45928253153e04fc0a4814d145e29e4111811100692a7e439803b0502007454f8349145d2dae17b809f15292da613f8a9496cf21cc5b2c3cd05022a7a1d5c03907552d8e14980330bc603bc2aa4b6181ce15125afc0e301de16025aec5e501de155a5adc117030206d40944b4b847a06022d1cb4b0b452d3e01b883f103e034c3f9435f87e60ea41af4b4b8b2e11a42cf45718ada11942b84b27903624de049893688070fc420145e18466094a23fc23f076111e623c85e10bd211f42e2447988fe2c9c23c85c0964f11ec23e85e0873700e41cd4467964e119c5a5493384762d3a495c03712562d6c40b809312652d6e01b80cf019622b259cc2f101810bce179803716712d662bd847b0b0524ae01b88af1286034c4954b5796ae11cc23785c496af17ac23d85c896ab038c5a8858696a700e412981b703012d4601b831101ad2d3e01c8037169b066c20d81fe9697172c23e85e681cb03942bd41af833206ba233c46708d217021d5c3ab03050e6e1cd816e96932d242f284730b812d26238847d0b912d1e0338b45848203525a1c0670466035206bc0d7038a036204dc09b103d037612080dc968308d412940dd806e01cc06e440187e22cfc0db8400967f0ce41ae4b3d8836115259dc0ab12552ce610e80c28bbf17642ef82590b9d11fe2e3847f0bc52cde59b847508be172a59bc5c908d617ca189c09f0126250206ec31301b906a60cc81a8835b06640d64b35966629540af8854966705240a5886e949b05845264b31945a2124597c14f14312cb623b85ee830b104422941838306070c0c24b2186fe1c4e01c80ff026d1c4616c80868dbb0fdc0358297056d07e60cd81f883cb0fc40f2434187e22c8208ec3f5023a0d041ad425587be0aa2128c255036a0942255c43503ca12aa28fc6dd0e22118c3894493892608d422a44b18962147a595c1e1080d2ca61f88b06964f17c42f1846d0b8d0d7e08d835e83cb07942024b2580ce019418b827700312c8e0f384069643079c202459186ce0dcc2c84b1f823e0ce41ad458d8b1a0da42e84b1d832212d429984ee89d314c427344ad895a13a40974b1b81922c66011803c962f0054143837904f52c5616d83e8962714cc2744b1180462c3e0bc803e961b00fc57bcaf709d12c2e16f827a961305dc0974b0783ca100a582c1e302512c0e0ef82528a5b14dc29645018a621402580c023007d2bfe2598afd8a6212f257dc531099d2be62688af78a6612fa272c52f09c9017602e8018821b043400c4af582360d6a101c06b056d07460e882030499) (ReplayFast.packedGroup 6 0x2154049899481bb02f402f803701ba035c5b78581043a126406c8329065e2a1a06ec27301ba0a5206fc27704e60c6427f831481bb09dc00782730932075c0718318817b039c07480bd01ba017c12180df04ee09cc27d858709fe16d418a40e981ce037402f827904e60a4c199823109422d041d940e781ba017c06f8039030616cc073829306660cc42f58251045a12842b782530432084411a85a10b7617cc09683a114ad039e06f8039030616cc05e853881c709340ef81dd0069037606f803701ae075205ec0df0bca017c19780d9043a127c2f782c90bad017e05e80dd0412038c07380d9006e09dc06b8273062a01cc06a82390452038417c80e909520f3c075805f0b4e171c10b85bc80bf037413b803701ae02f413980e3062a01cc070820901da03bc02f854d0a92085c2aa405f80fe00cc02f853903a316a42d883730b15017e0e8805f0ad90746164805f0ac903ae2e085b90b56178c2f385cf081e14e41f682cf0886154429d807f00c214f40e885b681d302f406e820901c609dc01b80d704e60c541fb840481cf116c201846681c70374104803701ae02f407182930666036420180e70bda11a42f440e788d603aa071c0dd006e035c05e85cb01c6152c03380d5038e0ccc07380d881c7037407085a7006e035c18685bf017a09e41398293076616f4162853881c300dc01c84bc81bb02f413b827301ba036407080e30af6172c5b7831b07ee039e14985c508ca0ffc2e340e381b209dc13980e701c62dbc18d83f701d215641498b230bda03ae23d85f081d30fdc234846b0526154c59185e881cf16242358b6481c3037406c80bd04ee09cc18c8b6f0b0215ec236858881bb02f406f827704e60374072831916de161c10e8495006616142be83730ae5037620680df006e00e407080dd01c603a419a857d0b0e156c24b80c30b0a088421b82cf0aea21a4527814f1511038601b8333066a2dbc11680eb0ab503761c78544817b037c07080bd01ba0394243822b0b91037605e80e107e6037c01b803916a2035c10480dd0892060c073848306be0bec2e085a703a6171a1afc039030615442a788210a910bee01c818301de16ac2ec899f0a71039e5ae85c8817b02f41f980d901ce2d44104840708f108ae5aa855681cf0384073842901b202f41f9822b16b22c1c2c2422b81b2038c2a9847b07fe1552073c0e101ca152c2bd85bd16de13ec18582c50b7d03860738b5101be0384243833303ab2dbc2c340e181b2039c5a880bd07e62c8c0708b590b0903860ea80e7017a03845b784fb06160cc411585dd08f6176a115c037045603ac2b6422b88f60b0c2e941d581ce2d4401b857b16de0cc4116856301d7017c06040e7843a02f606f8037017a121424785c90bca039c5ae8b470b0d02f61f9800f04e6036405e829301ca082406e8265006a0d7c0758b2916c611f42a885d90bbe267c53d40eb84e6003c13285c10b7e16f42e1832f04b229ea05ec29301b210f4075832f017a0bec1d540bd81b20cbc1968329006e039c076824908fa2a1c5428a710456075403f80bd168a156a0eac1e704121612075c3f30066163c2e78b2308e1037e21181d501be03ac10e84610b82118c019858f0b9e2a7c244847186e6178a231c0eb03aa11842e080df084600dc2f3847108c6082403380d501b2071c253446183aa037c10e803708c212445a1847181d6075413b82730b020c645b7446188e2037a075c0df01d61184238c1df04a608d4251446181be03ac06c847708c20bec19783ab89f615ea17dc03700ce075c06a82410b9503ae06f81d5084600dc07580d70412019c06a81c7089608cc25340eb81d6075413b827300720bec18c8295079e060c2bb8539064e2a64529817b11e90bee07581d504e60a542be83cf075612242bb8585042f0b2429c40eb83aa09dc13980e716de0c6424680eb0b8e122414a40eb83aa039c27d82c9091a16f206fc1d504e60bec07580dd01ca13f406f41d3859a14e2082c3cf0529037e06f82fb03aa03ac06e80e5046a03641298471065e078427d858481bf0bec0ea80eb01ba039411a8933002a00e42a885b90b022dbc06f856903a6112412882310209074e49985b9046a005401c8183091a0944082c2530432085c0ee81130b36074c2db858f020a2862246c27309f903ae17d81d5084600dc01c80eb048203540e481810b4a15442ec85ab164a17042da81d7091a14e416385e2964b075401c82fb01d6090401b80d5039206042d285ab0bb2154410480d707e6108c4cf853908922a7e54f80d8933f0b1c20285e28b4b00e417d80eb048200dc06a81c90302082406b83f303aa108c2d285490a9e267c23b80d9089214e415f84050aa9267e01c8241006e03540e481810a92152c2da81d7091a208629c82bf0aa9169607582fb03aa108c07785a50b6a14e419782cd058203642ee848d0b7d14e601c85388b6b082401b80d707e6112406c81d7080e28ba2d2c039048200dc06a81c90302082413985a7049a0a52075c2fb03aa09dc1398039062e03945b785810a8a15fc07582c10ab6293c2da84fd89220a5217dc1d504ee00dc13984fd062a035c5b7857f0b0215142c482c105f62a1a27ec4fd0946075413b827309fe0c645b785810a8a0a5401c83cf093e060c2c28577059a14e652788f102f62a2a27fc0370466)) (q (ReplayFast.packedGroup 6 0x10ae037801888170a0447b421d8a6e026410e84b9007505860b0815f14450fbe1f78a7702ba28b21f7c15702a628d21b7c36f10fa054442942cd88160fbc21584d10a7d0b0631282cd0582186415f861e85830b1c16086f4859b18943748617059a1bba312c62b10961884164862490970b3c16587008c570af416182c50c551a6e0d980e286df056c0aa815910950d961b783650df10d8e1b1836d06e21a6a54fc3f507e60eb252bc02b04cd294e0c985ed160128be2ab87b795f21eda50cc0250069170643682af10d1041614381048087051c0ba819309de13b45898afd008617022dac1790b69045e08b8b04935310fc181425d855e008c12e451586fe04ea0d2c2af0a2901f603e81a500c5267e04580170275265602481f30115262608f835a83fb08bc0fe43ef88160fba411c3790739104620880ec90430b4c388c28d04f50dde1a883770962142211cc23909cd17ce1be837b05420fa22f8c0fb021117be0c880410bdb2bf427645eb867a0ce400c826904ce0a24096422180fa08822f3c2890db9179614482668bbf0b7c06d4131828e04c22c8c59104f5176e1bc83b28baf09942e9c2a1056d020616e838904f5002e2468b13001602022e7c2dd05b616da2e5c2dd04f5172619380cf00460abc180851d0b8f131c2b745c58516101a2e1c179008117060a3812e8b7f0e1427e400b801604ba2c7c17b1601143e0648023008a143a209c2f708260fa2229c0450b1d08ee20d823b08a516f616c80db047308e404545bb819e0c8c2bc45b984f60b8c17085b786860fa22dac0c900820e8c2d9c495098914ce24685328b4f15d402045a586a20e8a28ac09301960c0428a8517091a12bc040800704b906ae0ed81aa8b4302e4024808a8b23022c20e81fa8b1f032c040458d8aa609ea207c0c90102103c079450f8a1e02022c4c40509f9161e0bd854b0b032bdc020457b819e0c9c2bcc56f01e615d61af84c28ae3011402b456f819e00f22b4c37909fb00dc27e4561806e0a2413d4107826e04ec08b8237030d01560ba803e801b03ec0a0810700aa003224dc3790935096e157825a8ab30d44375455781a60102085c0370092018c085801884b70d4412d455386fa0dec1f4454f8356044a12fc25f02e60d341d8454b829213e22a0c03705b209ea27cc0fb09f114f624783e906fa09ea29dc2d705b207f21cac39504f514e617083e88a6f0264286453581a600f2299c515060114c658e803a8a5f002412f400582ea149c25f84831626001401d452d95fe00ea22cc23b08361162294c33906b5149e0ba8b008a430a5c15b451b81fe04ea28cc2d30512074a002c005025d01b60e7806d00e20062287c21d098600f2286c04501011416269810889ff03ec09744fd851a2c2a27dc029003104c60ba8b0d026113e60bd812e89ef0d1c1f444f586a2097a279c25f074613ae24a850889cf0124043413182ea04c2271c0d30f6e001c01e40438012010a24bc0390052125a0e9c03903a5137e0a08b328627026418944418b2216321f7c3ef08810e3e0cd838e884700e421144dd89f213aa26ac4f909a9131e27c84c689a714cc27144d18a6e14d2267c51b0a81133628d84f68997149c286400d8a5e0032257c52f0a090036257800c897b00dc06b412d853e04b20c2c3f3030912d61fa8b3e89270fcc24944a7806e1c42251c3f5163d022601b8088810b00dc042408b806e022a046c037011904ee01c813a826b00e409a445187e611420ffc19b03fd11661f9845888a70fcc22941fb833607ea09cc039027104f601c813c826f00e409b4087806e021a22bc3f308ad01460cf8050835706640d5435d87ea0d721acc3f506b10f761fa8af486b70fd41ad4101833a0402101c3f704050ad61fb82b4856f0fdc15b42bb87ee0aea114c3dd045112860b28b20893f149c28c449b851609ea247c2d7091d125e07f8018892b146c29443a5887e0e92012c025004e073a118c03904610dd61a8837487ab0fec37a41b183620f5429684f4891f0b541f4448d8a661342244c489106e208c04b88788913122404980ab135112264f8809f1311120e29984b485e700e4179447d883203b223cc3fb112111c6119847101b5028605080a9012a02b441440a188f202d4050881e88f320f404e898c88ef0fdc2b041fd833607f2238c1b9049d0ae61fb82b888db09140c94463852e0fa218dc5210a660c6a230c5330995116e0e2824e88ab0a8420244438542101a217c31507ee01cc15c44298a5e1332211c38704f510561c4838707d1103e267853109ad103627c84de880f09ec202c38307020fa21ffc24501e90eae0b78648874300dc13d438f882a07ea1afc52709b90c6e2778192861b139c29884ec85f714cc28742f3870a09ea126c03700921c42118c385027908b61fb83f3063508ae1fb83f3062908a60df83e506b508860938034843b149c2694217885e0fa2104c02904cd075e0cf819d0031075628d84f283a70dfc13d412d80de0ada077c3f304762cf2076c3f308a903ae024801881d32d5c2e385ef08ea17a2073c2a507d1038e1f8840481bb28bc5a48b2d0bc502f60c0811f0759017e02f80bd01ba0bcc149849b01b2038c5b78331094208b412984030ad608d42b840e3817a017c06e849b04a2084c10d823103ae0bcc01b80390ab615dc2ba8579025a) (ReplayFast.packedGroup 6 0xc340c847998f321e6c0a4879e8f33054c0a2879896e706740cd87a304621faa38ec71901921c725b0c73f028a1e8a3a8cb6102ee05e43a84b2f965e06f40c04b618ed205d43d2472386921c8a597c1670a2b06740cd851495872bdc5614135837e06f40ce819b026a04ec1c281869353066c0cf8b2e8e3b031c0cd819f0e321c74067808d05be1cea2efc1bd0382066c0cf80850bbe26a2388c3790e2102c604780b101321e245b087768faf0a9c3eb44fb833a067c27d4b7181762d8616c89a89693135c07941f7809207dc5a4450d8a1a1362511c33f06b514de150853c8a5f032c10e452596c21382291c04916910e8e1d185230a4a2c4c257852f025d1436246850c834b09b40d244d589aa114a299c5330a6d135651184d50a39096e136825a8a5714ac27f4b6f86a20eec1d141cf8eea1dcc0e747258e4e1c940e741a5864e06925aec0ab16b91fb63f587ed039d2d9e04980a312692d9621d8b52957b10e45a9443388660fa24b1c0bb1579077e0ef807e8d270d8c37d86f706d21a4a4a2c5df0115187e30f89450152258a05acb65015202d45064b6593ea02ac5594b4380522d0a5b1c1c9036e01fa5b0c4e909fd240e0f4890296bf1d643ad83e896bb024c4de409f941a027c4c74ae395c62752273c0b709cd2d660e681bb00fd12a619a8b52827b066c0ce813c84d300a413443f187e20fcc2544b57866a04125aac61d052618625a9c2d901760bda4fcc1a713f12cfe1938b3e96a3092c07c4193878e064a597c2d9011929e60af8b2e9443054c0a28a2089e301e453c445786be13c211ac23508ad26b62268420824f0d444d64125824e04940e74b49816e022a59fc2af14452c3e07f8b0e96770d6437b4b0f82c628ba561c14b09fd005e00b8112958302541ff4abd80ce01342534ab784960ca407a4aaf809a023253cc0a501f1288e065830093f3012405b806292070b7c48149f1882609ea4d6c17707452506119824e926302a407a45a185b21682189c3131262028c058898c92630c4c59d8930927b250405a80b1127925064f880af128109ae1fa826a9353067c0cd808a92cf0b8c29c4903809202322f5c06700fd155e1ec85ea881f025c2074131804604c229fc2010a7d05860ad816086cb056c2ab436386c60d9247bc23d01b51a4614286909103058c47b41db86fe288a0bfc1db02fd1f160358476825b0fdc09644f982f6033c27c47c380ce036a0c9c24b03250c8619089a888ff11fc1d64081807202022bcc33907b90e761e8839c849b02e412643b58f861f141da8903110227e453c857915822adc15382a1155e259c00d80a300f200ec25984b715fa10a402b8007008a2c3c4d6858915850ed64408b3f054e259c4408b49157a0ed448180cf13f10ed61da8abc8d030abc1368680876b2204153896700362abc4fc832700f2240c1da80f308c3001c26c846100ad2d2605189f8968f0c9c1578300968b01e40794b43850609925a0c42307d1114e0488452880f0a841758406826f0dfc09b4a4d819e0c8c5264b3f84fe2ada560c27f110128de14b82b48af3056c0a98ac1069228da1dac0cf0af10ebe1da8271075d2ce6035807e891300dc050c0a1091106ae01b8b3880c301840d540bd84f209cc01c80bd0305249e1408926967b08dc0c04ae38292277256fc14b108129060a789c689a300dc4658807013222f211fc23f08ad12ee01b8895137212ec0498a088977245c268831d167a290444a8001007612ec0ea8037137212cc2718ae115be22541408ae295bf00e4532891704e60a5434883b915ce2a2c504824b02ea064a520c895167e0074520828115bd2cfe59e8895007612cc57e803914ca245c02a8a8a95bf0d2457144d1922e225401c8a65006e26e459e8a8b03062cfc0ba8adf0b5613441988ae0967f09fc44a4b3d8072299444a814515152cde13f8ade966709f44474581812e169a27cc58109f1296e06789b4949f0f3414a414d949e05140a68a70949f293c0ab8a5a81cb12f40724b2d87a21572595cb2b0126026449f4b2b925e028c4c5455d886e0e721b8c56b0aba0dc42b24a8584fe2a12594c0930192156a592cb2511aa032c4894b2581a603245024b2388760e72002c145000913d6588802303d613d2526ca4d06012c86263851c963f086412845ed808217b40c941a38346049c089446d82a211b258ec0fb16110c66169828506312c3616c80bb1619265605b899486330cc418c4b0d83e60222583c5ed03212bfe202882095f305d40c8450d81221432256c0fb032212b42774af5804613d2008c011023a099a295c3a309bb13742954a55850608221acc33906b1293628e84c700790c0e2b78329087e033c261849f0605169e06485a701e928d605683fe945f069c089471382c61c4a07ec12501fa044a0b4c16906fe23da1a2c34507d128b60f981389447059428d425f80462bf4280825f007d171e12e80230b8e142a47bc0ff03e604ea425c24b065e03e2348c33307a20a52315c2d303a5187e05780a313e91796057815d00750ae615c85e5056d0d961b2869506c21a4229fc14d02ae155c52a436f8a7e0dba2e0c5c110cd155e0a78a4c82ff01840d6406984ee01960348065003105f60be817f039d14fe0ad83ee89c72bec57e84e287970f2c41144d18aae28bc25f8003090600ea10ec01b0439))) (q (q (ReplayFast.packedGroup 6 0x15643ee4113807e073c52a819d048e044c140872f07de09b43994247837e06f40c3875102f205d409e811316e506760e78a55037e06f401f81870eb2091c3a8813d0339091e01f876906a21a941cc819d833a1d9a090c403025e0482118c3d1080604820e7c03f04510676140871882e71ecc1a887aa825f1d443d98b7b0ea50486090812f07321a82097c36707321aa2090c3990d49044e1408742816305e4583403f879a0c6c1e783cd077206fc0d9803f016204840948281037e06f40d9819d0382066c0cf87470e321c7c38e824b0086065c39284ed0462125c57e817316021cba058c3b9079a0f3c01f81bf037a06cc0ce81c103360664058811305021d1c38c871f0e3a092c02187250462058c0b982470e5902c61e683e5069500fe39f876716ee06fc0de81b3038209fc3f182a7039e006c09781210626008401f84bf090602c401d43138366070403f8034825f06fc0d981bd038209fc3f182a7039e006c5bb8191160e17bc27780090042031c2418b1303ae26a401d812f00720c4a18dc7af05021ca2123c425048e0c6c1c8480982ea2b0c29347c187262e123dfc4b506c51ef612987bb838604a2291c2df0a450c4e1898093013224e2189c985014624b20a4c14910a221ac0a0885c829305240a9814514390526514814914a1026e189809b10522054048883c87b70f6c154470f84fe20d204dc70f0136202a387c0a7012e202228fc51f02aa1c3a04fcb5d013d11d623a889b02aa214229cc52303ee14e2387c147108d1a7613c80188d272b7c41842cd88ba0b32028c2d905aa0142337c4eb0a3d18f62b28018823318f408c4143816a21bc0a188608c8b056c0a388568c8309a4132828b02390dc6244837086c71914349836306ce0dcc34c463d8c7a0d9c1b986408c7b18f41b486648c8b1a4c1b1870f06d61a7208cc6670c8a0dac3374085928a021208ac11902291ee606484e316911ed657d84d716891ea61c1827a86670ccc1e947a78f4e1ed453947a790ca29c44f088ed054e0a8402f89530036028c03c87a7009a1186067857b08c22d123d3c7a90f4e0a142c687168f6b09fc4324717850202d2371c0cf0b85045608a801885f70cf400c40f981f2136417d82e88dc3105c2284633964a262c52d88c483c30784201413986fe04e230fc9bf019e23222eec28304f50986096801904c201d415d405582ea01540a08af68b1b173c2c64533850a173c152858c89b70ecc1d6811f06b9001e439800712ba0a9c5b440d981a614ca003c00716d62a52003c9ef01b221cc00d80a3151a001c29f88fb08522a6c26d8057819e2d12003ca8d11f601e402b80070af62a6c29fc3310a6f0a1414a40d993de14dc14982910f6a03643dc82a1151a14fc550840504f6208416c82ed1536269419380910cc514fe3da87b901b20a842f9839f07a514de148853f151a1ed406c87b907a609b454180290aae14da29fca8d0f6a03643dc826d150600a42ab853e81170a6c14c808a8b9b043422f42c78bba175416385cc8bbb0b3c16285dc8a3f2cd45984469887a147c23486e08be70d0c29e453f891e0a842e2445f805200d2055c0ab0146257a1b2c53f06c910f621e845e8b47056c53c459182822c7211cc049047102c605180b080cf019c47b44ab806e16421f8c3f10955104e13a84128a1b105c13d43b594aa05861aa834a816b1f043df80b5027e21f41b28161068e03fc2f98abf050e0bcc1c282990276107c1f440b590fa240453b8aab13ea02d42f98abf076a2a9c002826d14ba171c01c8385009a208428643b594ee1f043df89010be62afc14389f500522954132833906ae0a5c1a583e9080a187c52e816f02ea18cc16e8b7d089a09ec1da825114b2168a319c04d056e033c0e28073030219d230fc497010204b22f9c7c10f7e240453b8aab073e156455382830052295413283390af214a414b834b006a0fa436e8061010205bc07e455984da13d227fc17509fd146e157831f84da156205ac61f054e02d2168c31f05a1143613f8ab286cb0d9452e814514ed012e02584f6809b013443d410982aa0422186c3c106190f8e12583b481e70f8c154404d809a09fc558404d93e60a9c02689ab11fe03244b08aa900f2024428680f3063a146a286c0c90a1a258228dc961155201e402689ab11fe032406b8091017e18cc2fa862f057a0b2436e83410cd5013601b82d9009a09ec3de87bb10f617cc28d404d95520134552828711fe2aec13684f514e9175e1cb834a809b1eec3de803705b20a0c13d80290dc6175c132841d009a01cc0464715805601341328073094d1b8e150833b07d11b7e14382f28a370a0455c44eb82b6288223dc1630a350fbe57a84eb16dd05860b083ee88eb054c0ad8a4688e711a428f846588d211ca22fc45f0a3e11a436f445f88ca11ac22f86e288e711d438b446988f611a423946df88ca117436f447388e61c525c3c1c107ce0ada583cb07007d2d161938b448b77029c2dd41f785c607da5c2c33b06952e0e142827a8ac30b7c2b04b818be609ea5bfc02d0a510e1e1bf83870695115622a882096fb0ccc082409d813a02bc456430f861e0c1c13d4b51865a2d42037c29f00de014257bcaf709fd2dee0bd879e96f30de44104b7782e605d40bc8b7296eb05043924799827e14543cc413d86fe04f2186cb0902ee) (ReplayFast.packedGroup 6 0xde421881f105b9063e22d81de831b01bc00c418b8316197432181890c9d062e0c7818d031618ea0c7c639031e192a16ec2dd135909ae1fb826a8483259c043413d887a04f4234824108de1b9220fc41f03f51b3e00d89488d9309fc53e44d989b2135c2468afd16d90486195807902411ade12289308cd705d406785ec89c3048c27045cb8a6a28940ab8a308a6b057429a43af896a0eba2dcc3570dba117c094c12903720ada29ac1530f4d14b61fd866a813b026404e88b281a7033c069430196420c02208c14504390ff652c85d4865b155c29a40f584960cb407a43b18036028c296856e830312d40c0437182521efa0fbc44d088a0cda0f6c03701860dc2075c03701d5069e243841083470d740c0c3b108fe06020bec1dd0f7903f601b85b88153070c25a847e80db02a4036407783ee039a036c0a312c9011e0d3803901fe0e140b1847b03461c4c07e81ed02fa01b4012804700ca01d403b404b81fe04ec025801887f30b4c5c0437d86fa172a0d8c3fd07f206c223ec2d905e5000e0d080af00050116022847c8a1b0d44286447d804611f2354c1e90261112614684488aaf0a342ab40d5839a071c06a822c87ff0b6405d83fe89e30914278424987c6001c12487a680ab008c02a44ab809208e425543e3848a0f8a29ac28d153e2c5413d450d804605ec279447d8f6e14d2224c449023d076614089fe835b07640d6437b823612d211dc37b04f5089e5a18a550af21b7422f405b80b6089c36d82bd0dad089e16482c30da9016e36986d1057e1b3a02cc2f105de089a001c05b00060162077c23b16f203ba076c47d0a1a03b2352c28505be13a2350c039050a0cc413d84230456104a349c28304ca2dfc131467b850a1492337c0390305129622284a48cab0abc0118a4c8ca7194c54883c115d9194e1e283bb1525191613f888888b706e422d424f83ba093c08787ba8c8308142f545f385021e4a24cc49904a10ffe1bf83fe89cb0564322446b80521902120c46b048111961438a4e81070844041435785160d5a006c4e5001909061dc846481a7034c0ce4185848206122f8c1eb16350ede1408a1683970fd40e381cb07e606041db455785ba1ea210fc1b9043d0b6e16d82a88a571adc35a82bf0d75149616982a109d10ffe0f98167133d0c6e1bc8287063500f601180cf007a02ce2ba83fe815702cc05580a9015a029440a44ed850e047e08f84b50759068e07f8163034502ce49e80ab101602cc41e40ab8a4a02ac27688788a4b24f441b451581e60d2a127c1dd049d141616982f689ff195412c8652876708144a0411f875a047c1d944ed814e02b440744e981022d02270c0cf0bdd137e270866f10c2137c42944e18cde147a137c2a1005209bc13b82d7086e13ec2ab83e88133028c04c819c89bb0d6437544ad86fe059c591449782a605d42564473891e27c221bc3f707ea098a215c43b08720f4a212c48f08850f2e0dc81b501b5065e0918196871310dc0b383ca8573173c388423382820ae20fac23301b5053e05c82d9049a08e406d4125829e1a4c419402d828a056c01689dd02ae02d40a989d502761e443c984f711b60a5c14c8a0716861b7c4ff85591429011e5878047024904ee1c481f508f500b609f842502ae054c1a4802c826f0a1416d827a805b14543c089cb068600b436f848f081d00b6466837f13ae04dc251842b139a0a0c1338011005a04ec0f68186885713d413689ce826f23344eb81790f0214541bf8039026e04e4516811d03ea06742db82990bba09ec4e6828506a2274c06b80d30cf510960a281530692271a207c27f13a106760ce8987081e263c0ad881e881f103c4c3819d02a6207a1d1c29904f5067e29285f0833b207c0cf88bf033a26441d1840f8692260a1d1c98702f20f0440f8123003a0e46583819100121414277419d930e22fc1438349149e260c1c884e9033a13fc4c2419d850e207c3bc87770072101c0ce4391903e00744c381230ef21ddc27085f104fe26144c68039054217ca1abc02d06ae099a18dc3cd07650c4e1a882b982ee14aa123c35102ee0e8a11ec4dd161108c6032807e83fb0bb422141cf86720d2a0cfc281131d067613f898c82e70fec2cf415f854a16da0a7cae302be2902041c41f010607f2036c23d00d9045608a803480eb01d4215414b852e0ae2097c28305290486022840e8227044c3cd803f07ca06fc0d9819f025e04d424b810f024104be089879b06921ebc01f83e5037e06f40d98181025e0a1c14a878300be13ec0eb835d00620ebc1b1848b080504be0df81bd030200fc3d98229025e0eec52a81730d9104f621e84730dcd04861ae8120822706cc08181bf0252044c01f81b30243038c1b1411387ca06fc1ae80290f06017c0eb403f807e044c09083490f31044e090803f027e04f43d7814f022504f6090803f027e056c09a8b60824300fc09f81bf037a06cc0e08121027a04d4392413d8e7e00fc0a3872882431c8c01f813f0242145401f81bf037a06cc0e08b750e51048601f813f02421ebc0a081350f45048601f813f02960554089c1350f3d00fe089831b007e06fc0de818703660f4409e82290241044e0df81bd007e061c0d981c1039e06741238113062608c43f64313822600fc0e78a55033a091c0df81bd030e06cc18982310f9d0c4e1a886a50732)) (q (ReplayFast.packedGroup 6 0xa141cf83ef0d220d0c2e7884507f602c441c849914aa08ec4c485790b150fbe42081cf07de20e21b1c27f0ab22b320d6ca2b0a36289208bc3fb035a0d8c08b86ca882b219c2e0831e882709f443741ad87f60efc0d686fa877b28ec28d8a448747223428d88a485a314a4157850709960b42151c2a30879000e1d184b70852000a1d2c28113d5036619280d8874700742f243918a0214a21bac37505ce13bc00e839f00d60d641d181790782048c01683908747044c3c284f513c62bd42818b130a96276433d8a3713c6146c4f44375873e01ac4e4855913990d6e51b851a8017002c25f4315864e1ee214fc0c9132d091e2f88528821315d45a2405d82120d24277805d10d6226c08487ff073e11b40e48283077a0e7c34982b300220aa452a8029069a03ac2da8828821301743ff888f09de21ac08482471132214437184bf1626164442e837f098a133c067817902460f0408e85ef113e04fc596861e848f1ffc435817910a2048c2ac83c101f6221442e837f0ac220a406485c30bde131409f861f03aa06541258b2d113d04264288109113502c613683750a510176277805d0161047619383c1023907261418693068e0a5c15b81c906b6295a0e1c477110d019e19a8abc80bb01741a4839f00d61ff41cf87fb04da0d4427887f910061ff413682470fee1c6c38c867a80bb019c1a4886907821cd41cf88930386220c5a18a5500520d3402e85b5006e209a0e1c179162216cc5b74151819e0542033c34900cd047612583fb087e1202033c39f00ce0a0c5a18a55005210dc02e803700be19bc08d8179023a16ac1988293097a16bc2bb83bd0511047616582c90a920d042d8405d823a0064130829f00b9046e1cf805f0cde05e42d4405d86620b4c08e82291706288c19f81b70386046c2098a1900ba2d8a033c315054e14fc1a382a100ce09b4433872f0e622224443881102f20ef43718327097e1314261848d092a0d7c22983a508a2209444684330951019e29f82a70746219c4448887102205e41de80cf00f21b1c34280670c390c5618a839f07a60cd401f82a7054210b41368414885b0d1c4338731110e204424784f7019e1b8c21684c305ee0d7c0478b44882b0a9c1d18867110e20440bc80cf064e01e434186c500ce18621d1c5590b8e21b218ac39f07a600fc039c335050a0b4c11582a109ee111c0398314852321342ac884882a3032441540b189de02c43fc87f50ffa0e7c0a8806b0ff5054609183c10e361c64136811506ee1fdc33d880081630e7c1488869109e0f0409180fb10b60424449837f0162220c1418b4314aa004420a40b182f2008c58880b1098a04fc0a881d510ee065421d824b073a225a084c12307820554084800101610a46282839f054e01ac150886710221cbc42687310782007c1348039021222241a1853d050a0a4444384ad064e0e8a084c12302f20f040aa81088a0b095c1cf82a106b214141a1835104da15642e885c702261cac43682850a7914161a583e507b209b42ac81eb0b8e215433d886c89630cc428243758a1212c41ba452984da2bd228cc35104da1ae223bc3ef114107ae57a81eb0b1d01ce23b8073063105ee0bc817b10a906160c2831689df13bc41e44f593ca09b44f144ef873e20ec27a826d09dd13d63f9839f106a13d4277c06b1071105601c851904c101ae52a82a70af20ce4035845e832310542ee410981620644004810909dd116e079845a830b061418a44f9850a18aa278c4dd055e2002236c7ff1136223c236888489bb28dc26e44d3802203aa235c0c7120505060a084f88213134c0844451902213c443a43a390ce220c40888750ff605e4228427394f6297c07d8a3884d3213443380fb10b1052e00e86ce80d711ac1348b3900d606dc1ad814a84d300a413482650a5209cc1d1446b8022179c235464b947603ec530464382fe088a07dc12301f5153e2bc8a2e874706dc118438b850222720fdc1fb07ed0c3612a82a907160e8a07dc0fb02820c3228fc51f0a9d187e43c815110a114ee0ed84a103a608dc29d44ab85b202e4255455785022a0220ec557054a13da144c0c90c3d021e09682b705c2021a0fdc289010107e60fd841d03f108ee1be823b01cd18ee50f834914d5168e2a980fc89cf220413a89948647168c27340b3815a0c8c06780b30dc518e61408a90829700a40a582688c5b055c0ad80b489cb05d40bc8862828713941b281428b4b131424a85a488db05e41f741ad835a0b14236462382ea05e4534418d84ca00440c645eb8102057a1f7c26d07dd126601482a9052e126413982648b4708e43e189f8812b02542d145cd812a0c9c2d1c4d91581147e0db81868213048c084449980520a6c14b846b0031012e01c804a88df051457c446d858618b21bbc37704b511a61e585ea835b1bb431182cf0e0905fe0bf81ad0069118e13f8ae880df00a436e806f0b99116e12a83f688a311b422b84f0883f0a0444343a18dc2114420c827a868b09fc507423f8e1608d436c413988b208fc09c42d585ae0b541a241f9883e0e840fc41278782049a21ec2d30d410b6e16982da848f051c1234115828204521fbc3f708c50c4e2d1843c81df24cc077421b84361262006c01f0019091e1de8246822b0f041894027804e04520e7c1cf14a910f61c6851e85bb02a4076811e83e3) (ReplayFast.packedGroup 6 0x24c1eb83e1084907362bf82c30b0907261508287006e0b6413d8383170a09b404941c7850e05ec52a8b43005210dc1aa8b87039e1b742128035025a12f42a2810f02a2056c2a34065850e01e403282d3066208ac0da82a10a7e00fc22a85890a9a1f143208316836b0cc452a8187025e208427e83a90a9a190418c4065850e01e40da82a116ae29640e380d700ca171c140812b914a054423c868680cb05ec1438079036a0a840e380d716ae296451b81c9170a0d2c1f2833d02560f640328039053e15f2032cb5714b20a1c13d8407058200bc0328051003104ae095814702da072c2cc84070a5507261508079068e024c1eb83e1084a15341fe8b6300660d7422041c7806e0b6413d8383170a024c2e382810e761cf427b40938386006c05180930f961f3427b41c38e5e1cc427b41b5850e29545a183f506aa2e1c21286dd0a9903e6122842701f106b613f8976832309f440a418794aa0e9c097418392d60a04408412d850e00dc16c827b14aa021c1d382f1025d021e5a18715025a16f4043417b82f61cac001887100be044c0c18455030605ec436800310e20a1c395805f022610941a383b508a1060e0bd886b02f6104a086c10d076905ee140827f1522000c54e87b100be044c153845512b62a5c00d81638146024a08dc27f15d904361528287168600a421b841d040604b40868034816309fc575404d92fa0134525408180520a2c13282970b89000e0408003069202c2040c00302360204277839f0212058c140855913fd046e00180b10692000c040811b09dd058e0018081074a13ba08dc2a707dd020600180b10692020208bc2830052134a040c00300af09fc11d40038102000a000c0a700f216ec00080928007015c00182850236017417381170692126416d81d30ab209a208bc11b00ba0b9c02b8003050a0e7c089805f0e560df41a4849905b616dc1ac82370d22074c14b8a590726001c0bd83bf022d046e0c38559073e000c142805705b6074c0c1869114b2058c1ac8349030e05e413f864b0a7e0e4c5c185ad02360d9c2d8418782c6015c001828500be0d2416d827b03a60e4c29f86c9030e006c0518391096609fc0a4803a830f09b40f54163873e04d603584988007015c1cf800300ba089c09a8349052215644088887014e007c049413580ba219c406886d00f209b41684003873e015c1a48227000615640bc814b026a028c0498a3d0782048c0a98530826b05e44a4896902a60f042704003873e089c51b805706b20d240c38135035a006c03c80a300061e9c0498a7f151e091c0ed80bb1341024e03c846080af024c02b805d05ce0aa414b8b4306b6073202bc057012605e41cf828104fe042408e8559159e1f3c0da411d85b60a141a58b8508462e0c0c184df02da1652084c191039d015e049839f044e015c02e82810ab22b4c4b580cf0dc6028c0844057873e089c0498179065609fc0e186e3023a130c157835f1022029c02b409380be044c1cf816300ba024c14282db04f62e140c88639036b14fc03983d2832301ac0e4409382c601741cf82270126061e4ac85c912a9058e02f839f05ce0cac09a82850a2a0d1c1ba82a9061a0a6c07f801904fe2034437886700f20eec136802f16a904d61cf822706b228dc13f8414812701e40518557004615ec1408a96810b2d8c0c381c5036a01fa040c135087a02041a4805d02f20e7c153813b06860d641528085050a15643e38a3b0f9203ec2c6803914c102161b18a37064e033c37183bd0b0e12fc261801d02a6120c1af849f00761adc0498b47136229840428aa2810304d4040843c823b033c18086e281030d240bc839f06860a9409d83590782156413f82910e5e1cc413481230aa6039c0408887146e033c37180b30bde131443a813f099e10c41ce811d074504ee152828314aa00a411384370452128c2bc80350b1a0d040e84135887a0e7c09a805d05020a9c3298559159e0a0c52a802900220d3407585b5137904d60f98347054a064409a827d04fe1cfc3a0840f078201dc52a882d069a16d209ac1f3068e0a940c8839f01fe02140b1813b0a9e04d427b8a5504fa1dec12387d083230cac0bc839f0322060c0b78143038e1a8a0c8c32b02f209f405a8245016616042ac827f0e7e064441641f3839e09f413f81cd8ab222220e3c29307821a9a042c049016e07cc2ef8539039a071c042443d887a11b402f8113073e0a9c3d68533151e089c2e48a7c88db10f402f8113073e09fc395853310da089c228c5c910cd111e1428b0a887b10f402e82a70c7110f613f8412809b000c026419183222b4c3e886a4832300e4141843712ce0642216c0a30a1d01d61418437007201d429285d281030a140404237850a04dc2c641db86a209b433241c986ea07220b2c4ff0ca1041e1bf816503b6128407f8107046e147a191c0b706450dde136837688530a1c2ed43ed925600dc04c8b4f012220ac06787f083630fb40d8440f911221841e0840e83d725340f58954881f09b428643758d260acc154435b84fa0172058c0b106ea0d6c1cf822706b228dc13f8a0b0a3627f21adc0b1107e0e7c113883906b20d6a1f7c281141908ee13e8840816302c41ba8285081e08ec140827f0f121e2c506855901f627f44ed85eb093108ee13f89e681630dd4418883502f2048c1e0871f0e42)))) (q (q (q (ReplayFast.packedGroup 6 0xa04050c003010201e441783151145027e00080030096011c000817b000601e4045c08b050a0b4c06a82810083000c0408079105e1d0c06480f109ae2bf4020867b09c9022e040808701e2135c140882f09c6228a043c0c9019e2702040c0a3012220ba023c00102f6000c02580470496019c14088aa80970a0440d4047817600040bd800300f2010c0518047066212c421c88ab065e0f1c21586d8808f000400188a3064e033c07b84d715fa2c644458283010d010e05d85f712c600cc042807f0cae062c0f3829300850086056832b00f203e2005cb7d04a10006010800b000205ec02382a716fa0f8c128804b0186028432b80770dbe0e14040865b14b20b2432f4081850e0a4c18283070cb20eb416184010cbd012e5be804a808f0a9c5be83e304a2011c03ec0370912030c2b1407782860eaa025c5bf028605bc0258a590d65012e35682c3059e1abc3e286048087197c164865a8043000415380210086118c450404384fa040a010c17b0002002c0258a37054e00840b8836f00ee02d4021824500fa2b3a03bc17b001600841b781710002012c51b82a700ee091403e827d030d01f60e382af08e21aba03bc0770caa09fc43a4077850221e2010c021001600040bd82a7009601dc021827f114101de56785c915d1012e02380a70072050a021c6550c890086005800102f60a9c152804300721b7c07f804704fa040c19380cf0042012c140809510f1008606782e301d600842b784c3093e2d1c14081c2808f13ec0864043854e050c053827d02060a04040402581921732005c00b04fe0004005817b004a010c13e882d1112032404b865509b2228407a8b7d1151010e0bd800100160094152832b050e0ed40148437068e088402180e304fa20b439f886109ee05d42c08243049601f44544025854a00dc05b85df021a009429185bf0b1207a4398872702621d02021c38508f6066c023400b800205ec15380770016010c44d87e50fc626f4567809f1636001425f8a670906011c23a8a47003a00ea021c17b000201dc00582810085012e4dd85c91361010e15388290e721cdc44280c91636131426181d5093e2cfc44c8b7d113e092c1e3804310ba011c23a819710a1002e0bd800100ee0a9c14383b5005210dc045889b0fc626f404f804b0192299c0ba814500160102045c3b5000200a411080e3068e0a1c21b817b00ee0a9415382810115029e1da80290442038c5a18b870dba043422f8093821e151c2cf82cf0b31022e41487370192012c27b83c510ba010c121824b113e01f61e78217094901de15282a7006e02dc2ef810d004a148c2df858903d21e843e481310fc9009601b80b70bbe0434024807d01c60a9414382b500ee2e141a583d905f60ce4012802f05820a4c23f4077816e177c03b84e7064609d40e540818b92221203bc34700ed0006000808b103206b4000808b103202040bd82d30dbe25440ba87730eea0a845ab8589130224d45b3824b065e169a045c00101160a040c8408b8102000414382d3066208ac36f82a116ae14fc52c803f08aa024c14382d3066208ac29f803f08aa2d5c52c82090752037c2338281103902060008081103206b4000808112f605ec02c85c912d50206000808b05520a5c5a18080811b2d8c01781010d39022e000817b00b202060c182810b92205a02ccb5705420a1c0e78437168600a41378b87056e1b7401a86df0102087c088810f01ca01640a183e30b2d0196143847c8003022c000806500f205ec04680a705b62df415486df052e2d0c0958b5114de2b6400288a88257135c57e827f1112149c430408d8fc603cc12a82db07ee1b7c5a1812a81170004032817b05b62df415486df052e2d0c13e808d011e028c04d808b10ba1aa4442408d80f20234140885c811b051c0ba808d1096115c0c9408d8502227a000c17b00ca02341548299052e1b7c5a1812b014e00044508ad3000a29aa095ca67113604b4567410385022262046c06500f205ec154829905360a5c095808d0136030406b81510be902365a186df00f200dc013808d020605d4307861105860af430a861314b2127424583ae811b2d2c59e808c825705ec03282a9052e2d0c5b1812b013603041a084b5006604620c3c281110904ae2348b6305520a5c5a182990dbe0a6c1f380f307b6090404680c503d2085459e812b02070a04081412b828e05d40988675019e107a081c8590b92217a032c28700f20194169833105e608ac1508b570a7e296401f845500d2024e0e4844d09ee05b426f859b0b3e0b242cc4069830e06d2032c06500f205ec5ab80690126035c0818a5904da171c095842d137d040e03c888915a626cc051831481270a1c01b82d905e609ec5c2810301261724450863b025b028c00240699686073c09686dd00de035c144854480cb01945ab828700f201a416983310a7e0bcc115803f030e296415084550392113427b816d09be166c164859e83930cc4169842f0631061e29f833116ae29540c383a9104213f418c8641040a154420182c90aa905461408150838f033c157867680d301e403281c70392035c1368b5714b228dc14381d100721b7c04982eb06961894028c33d005e01a402882fa83a3296451b841f019e07440e680930625074651b8327019e07340498b85069605b40e583e5080e19e2049c2a1068e) (ReplayFast.packedGroup 6 0xd0c1bc8287079a2a7c08f844d060e16dc17981bf0345016e23283cd16860d5c185805b017a10a2036c379050e0f3454f81bd03e216da02dc3cd06f20c3c1968b2f0851002e1e68b43025e0c14005824900fa126a009c00f0026016c31e4063850e0f341bc8309062209ec070842880ab01040008287079a0de4019801900aa018c1a48465054a012c08f8445090e0b9441182f302d5018e19b846480ab01040008379050e0f3454f803306921194152833700960e2408f81f70b6e06fc0c04041854e00ce000801900aa030405f843b00820d2403582a105da00cc14286910a7e03540e4803f073216dc077858d089e003c021c17f044605f458180348067000c0198043138225f42168ad480ab0064020800300ea0154000849905520d241ac829700c601b43488a5900ee09fc4bc407780ea01e403b85f90bfe0b0c2fd407796c62c1408c407581022c9a02ac00100820064001834900d60d64038803300aa01b2038c4b1072e14fa036c0410032000c06b8087006628dc3178635008618c412c8ad480c7000c417881b0242227202ac081126d010600080190082030404d8055079a0de424c82a9052e04dc224856514b2016e2b382c30ad9015600c804101820004027c287079a0de424c82a906920f7c08f80a908ca0a6424981a705e609ec411816b03fe003c0bf8224809b2d0c1308a54808300041bc8287079a2a7c00c834906862d5c232853f05420bc452c82eb05de035c179827b1046003c01e816b02fe01041f4804b023e02a451b841b058e073411283ed1606150a025c5b9168501060cc819b036606f41298224807b15941f6857c804f07040de80db13510066000803d006e000c020804b05be0d2414284470d22074c1ca839314b2013400c8027009e14cc0dd83f3045a1fbc2f0813c809f1e9408980550f3900c63f387e90a65009e3e987d50a650066000803d009a0e4c1a18349006e0aa414d808d004e040400c80310f7d013608b84988097010401e80498006089c024804b0b9202c2025c27f15a10126001889d114619544454041800200dc0208447072614fa020c001007a000c0208349044e0a9c0218ad512fa01e40518a99009a00141ff8a6c80871724001896d0296058a020c03d0006228c11385c9111500f6000802f806e0f341a48017004b06cc0df869b09f60dc2010c2e10551005e1bc8287079a2a7c07e40018002000c00b80210236000400b82810043000c05b4017854e00940108017000205ec00180bf007a18b40368717048a00bc020897f138601e406485f5076617da020c17b0002005c0108025050200f2017c0bf06620b4c1428085031e027c32080770ac605c418b802f01fe075c03a87c4807b0cc416982850456000c43f881b048a0102012c021002e00040bd803d0502000c417887f004a228a01ec003016a270c0128af08067000c050881a8043005c000817b000600f401980210086046c00182810087229c44e887f0656109c0ac80ad05d202b412285110a261334206820b08d628d2010c043114e227443f8021103500ce01e8285002e00cc05c84ab0bbe0a8a019c17b002e000c0008033007a01243168037088e0cc416f828500da012c4bf87eb016a01e400d8245007612e41af80f1018e0c6418b841706760fda025c003002e00040bd8033007a0a04024c28505be0cc41158037088e1d0c02480b9054612aa024c743103601e4024832f115601ac0398b848093229c43f81590e860cc4303867b02dd00f60008003007a02dc021c281023500f60198017007a012405c824d029e018c1e580710352042c01a403d8002000c01e88a715e20c9c066403d8002000c01e8327009500f61408017000205ec001881b10fe228c052803d00d6222a019c033000202ea019c0170002000c019807b01120b6405c85a1029e08e42ef82a3071e12c2019c017000205ec0018085031e010c3f3808b156a03140558245013e05c401980a7068e09541fb8341063a016a021c17b002e063c000808516c600dc16c802f0066075c02182850662111c115804f018618b414080b5048a1a2c3568a2306d61ac2061c2850006229c43f824502b21a7c29284e4809f0cc416c8285045600dc22381d702de04cc00c804f09d1010e0bd8017031e000400184690086033419380c2819b000c00b800100da05ec14080b515e201ac01e8ad68087000c453887f11460914067804281870a0457840b7816e022200bc001002e000c04480bb84fe000c05bc27d114d029e0c582930cb619340c4863e813f19243238033031218da045caed02b62272044c38b15d9012e14088a2808f087c0ef4017854e005a021c8a3064e19f419a829311560f1c33f40178002000c04480170002000c021804b114d010e0018001002e01e40218243011605ea00bc0430002000c033821f03c2077c023801700f2022640d828112fd011e03380bb05b22dc401b82850662111c258822b030a0a5c19d8472802f087c05d82d905ce080411a81f5161a022425381ef041e084c106825303ba005c26f86090c02182c30683eb019a0b32021c00102f6000c02388a712fe010c025c9c3085a01ac56b404392fe01e445380a300ce010c1258af2808f00040018047013e012c0bd824b014e0a0414282d301aa00040bd80030e8622ac33d806b09ca01cc08e40a78002)) (q (ReplayFast.packedGroup 6 0x6e13f801b000a000449f82a71405006e17c80050002006c01d801d050e008c1a483cd06f211941a18a9f04fe00bc06b80450ee225bc497840705e22ca2022c287153e0a9c3eb82a5066e039c025844509d900ee002800112ea0a9c59b4023800a0004011401b803600b2011c27f004500b6002800104fe0a04011c973054e2b7200dc0050002006c13f81230692008a00dc3c10035008e4a582a7147d006e37184c503aa05e406780010bde11bc0ca813f02a6055c12583491486286c51983d106fe1572002c00500a62d0c011801b039e12642328297004b0cc40254023800a0a0c014826b14aa2d0c02980010692008c00e8355140e1f74544845b00b20fdc5ab842506622964226804115c9008e0128023000212ea012c00514aa0a0c008802900a6009419f8a2307ba06dc1188034804b0014141802900a6063422382270009008e1a4839f000a014c084402187320a5200dc00500a604d2002c0050002006c4f28001004a282413f80011406014c00e8a07079a00bc29f8b2b033a0114502401b800a00044fd4005803600140008b3700420014000827f004a2b12010c0050079006e002801d009200140518053079a0de400d80c1003e0aa43488a59026e15ac2b2836d0ad9007e060804e80370a1c1bc8053006e008413d40058002006c143801f06f215040028a7b085a2672002c01b050e007c1bc8541079a000400289af0192008c2088a5e80470f3414384ad0a76172c10e400581460004011842d000a266427c84ad136a269c0ab83b0803f006c00e80a300022a24564842d000a26dc0328a628037015c00f8055003600960bc83c10049006e051801b00a6000456386e3050212fc5648483091a00ec2298153028a00b202bc055003e000402b8281159213e41a4827280af0cc416982850456028c00d8001085a2c440028281097e120c01d80570fba19ec5314057866213e44cc8b650299007e02a80a30002007c565800500ad007e00f805500022b2c5708ae7004610b41d889b902ae019c556401f80aa000456580a30002008c002801f15c2015e00083310a6e00fc19882d3050a08ac33d8a64803f007c2ba856e80ab0154003805700022a2c53d8a8700460c0a02bc11300be000414282d3066208ac14083f91511015602a805f05a60a1413d811300e61a445c2405580aa10b4011805300022a1c4ce83b100ce0a0429a814d1512041c5134055800229ea016c001147226bc52f8169020d00962d28b00803b0a0400e8385007200b44108024805b015400e838d00020ed444888831076008c2b784bf091a2ccc03282a7005a204a02ac281003a0a1c01c8001068e1cd4399842516650076140801c807b0004542402580022cca00ec001003a213c42d838d10d220240e78882803b09f40008025051a00f414a88690772041442d883b112e051c0ba801d0496294c441403d804a0004198888e804b00f41438001052a04141dc88690002216c41d8891112e051c012403d800200f4153888e807b0004143834710d21cd4399885b107622444478425028e05d4067833505e20f1425e8a59007a17bc1b985848093000413f8adc805b224441d8453104d009e13e8892804b092c335401f819e2ada00eca55111e2d5c29f82d30662225c1d483a70bba29640204019850e0f341bc82dc801b15041c0842480070c941ea4001800600040068843000200640018345001b00640068039070a1b7c14c82a9004e0f341a48025050e0f3454f8349053216dc29984190096047a006c019004e11941e68379050e0004019811f03ee0d2400e81cb0e1e0034136802c801b09fc1a183cd06f21c7c4198839106203f407380230a4e097c091819d1016026c26084c9003e00342b8403388ca0d241e6849916860a9402583050616126c18d8b5b017a01b40f6401d907a276c0a489e713a205d4091801d033d00b613f8838804f0064000805707de20f200cc0030002006442187950f2e009c33d806b13da277c50080050502023c0388a14804f000c0008019108628444f682a7044e28dc4a38a0104da0abc00d8001005a000c12e86b50a06142c24184c7050200ec2938a15015e277c0b389f6803300040198027050e2d5c1508a5900320b4c19880d50a7e0bcc232803f15fe0edc020844d09ee05b409281728083037c233401996ae296415082a7050e035c00c83790692119402582eb05e228dc13d8b17007a004c1f681cc8033035c5ab8a59054e0a1c0008019146e076402089430f1e1e34509826d01320fec33385d503f90106069868080332d5c1538001033a073c0148b4305561b740378019006a00b404940278066000401b82d9005e0a1c01383310a7e08ac01f8454804f15041c08037004e17cc212403380021c8438f8287054e2d5c1508a59108a10141fd854100660cc441085e30baa0b2c1368069107100ce00082870e3e1c8406b883f01a60c942c284070d1100c61fd83c90bd10066000893b000e03644f440018082000401980550032000c1a482a500920a14348805b019201dc13f8691069200c45248a9315de00e40a983c90496188c2f640778d22296400187450e8621c4455853307f600e433784e50b61016e3be877f105e268c4e289930b9e13a41e48123092e266a02ac0010066010402a834316fa0a94005c075001601b402d407588ca) (ReplayFast.packedGroup 6 0xfec02e810904960cbc36d86bd04a2086c10c84b080bb02dc05d83fb14b20174197810880df0164008804900e500c602c8b79079a0de422480bb14b200c202cc06f0022042405c834900b101be5ab828706620a5403780b70176296405c83fb050e0b4c17980af0022012405a83cd0152051c1a384550542167c219839a80df02ec05b8a5901720fec14382d305e602bc1988049016a12c403783cd0152051c0fe80dd163e167a037c331025d017619887090bc60f0c5bc80a8802302e404e80bd0022036405b826d00ba029c157806f024628dc34681e506f61bbc37583fb06c202ec1e786ec813b004406c80b704da017405382af073e0d4426e405d816e027405e805d017201bc00880d9017a0454057803907820d441368049016a04241ac838706561bc437b82370665027605c806f0246004406c80b704da04245be8a590176092c1fd869502fa1b4a026c05d017900d613e80a88023004424c80259686073c14b806b004a1192008c09d039e029c084806f0172048c00880bd079a00d424d8037097a037c06585730afa160c1b681e50b0900d605c8011017a0d5c0148b43053a080c094803480230a0c104834d00de0e7c1e080110466013401c80ae813b2d0c1598109016e01bc04e832b00520a0c02480b5039e00bc348858d01760fec2f18691017602d45a182b3050601242c68109041202e4091800b0af20f241498592813b0a9c07c400180020272086c00116bd042e00084d0821300043f9410780022312082c0011195040e000891c8203000446340ff8002236a07ec00111e103ee000875481f300043ff40f7800222f207ac001117103c600088ac81d7000445740e780021d22070c0011219037e00087f081b7000446140d980021fea06bc00111690356000875881a7000448240cf8002241a066c0010eb5032600088e0818f00043a740c58002237a061c00111a1030600088d4817b000440240bb8002201a05cc0010ff102de00087fc816b000438d40b380022442058c001124102be00087f6815b000445d40ab800222da054c0011005029e0008800814b000449140a1800223e204fc0011251026e00088dc812f000448b40958002247a049c00111f9023e00088d6811b0004467408b8002244a044c0011211021e00088f4810b000446c40818002246a03ec001124901ee00088d280ef00044874075800223a2037c0010fe901b600088e480d30004473406780022452032c0011231018e000876a80c300043b2405b80021d7a02bc0010e990156000876e80a700043b0404f80021d5a024c0010e310116000876c807b00043a5403b80021d72017c1e5068200d2016c7b508a5009e000853f05ce04bc0118027005e00b401e890f12320abc1938a370dfd00b601782e7004e04bc29f8a37005a0c9c37986ff05860b1438483410c5100b6000829504e200bc0168435073a0b9c0138023025e0e7c482835106920d6447080fb024623a434c803b049e0fc201ec39f049610fc194823e80670004493402d85ce009c19a802c805f0b9c01380010a7e04bc484839f06a2244c1368b3a805b0174140800111b600b43798327122900b6000812f121609b448a40278782008e002802307720a9c0138335077e001a013c00111e2234445880790a7e23d4193812f11de1fe451b82af0146135433488c10c420bd45a98061031e1c0c3d386cd040e1b52011c39f0046009c00082d3050a234402f827b0a7e0e4c1e9402780021fe4348840a8047008c00380010ff223c419a88f5073e23441938227000223c4477826d0de60f442054023800223c41cf8227000223d4192843f11de0abc17f8517095e096a002c001000a23ca00fc00111e500760a2823d024d0016002800105021ffa002c00107820e7c3b08763123a0d2447180fb024623ac01c837f046e246c113890706ee2442000c023003a007c002800100ba2252011c0050002224c00f8005000201744478869112a0a1c1bc8541004621dc23280050002209c00f888f063a0cc441d86330129008e0008005003e223c02e8895079a0de459184ad027e216c2328335066220ec44b889104960f24335401f800a000401380050002008c00f8569104e20ec04b8005000215a4413883b01920be439a8733073e00bc23282b90356018c2ad401f85ce008c00280010e6a1ccc1bc83cd002e0d24232801f02be0a940fb804b09d9008e0028001005a21a4011885b000a00041a480fb109d008e1bf80390002001401188910e6a1ccc11b4023805a00f401980050002011444b8023019e00b400280010642147426386e310d101161e8803a807b00140008869107602cc43b403b86fe059c2ae4033805a0014000834910d220ec42d8141109d00b600280011129008e00280011075006e14783a0800b001400d8023000200b41a1802f12ea1dc44b8893f079a0de42328017065a018c29f892f01822ca2017c34300020a9c152802f007601d40058b4300661e1c0fd403b850e0f341bc8a9f08ca0d0c1a487db00960cdc2db844509b5002e15282a706862df4005402f8fc21f7c25d853315c1008e00280010046255c1538a848047006c016800500020d24011897112960a1416d80fb03a6253a011c179073e0004153813b06b209fc56d87d70fb22b1429983510cde16b200dc0050002006c4ab82a70079))) (q (q (ReplayFast.packedGroup 5 0x20200ec0370012031407b807d00ca0414085801c800300dc01c82a100362d5c1438009052a0ea401382f508660e6c1b280010abd009e13c8277050e0bdc210802d01ca119c06240238012006c143802302c2099a011c02b0a420d2c1aa8262804310dc1328267170e0d54212401b8012089c01080d700f6034c03c800901120c9c51b803306b20044051802300360bc4013834103ca1864313836b0c05009e010807b006600240698089064e035c03c8011014628dc1ac802300360bc417682ad05620354066804f05420b045b18469004e0b0c378868306a60d3c1b480d10d1e06c4582840909ed009e23480d300f6022419386f50e0e1a241b580cb05fa1a5c06d870d03c61164557807e8037034c00d86630bfa0b0c1a0866c8037022419a8a5900ee0fec21f83bf0ada19cc00d86708047034c0118027066a0bc452c852d00ed009e31086fd06820d9c3804021801228dc0198359004e008407a851b0155009e042851b01810086019801106a2028c010826d063e01e40ed861b05e20d0437882bf0df10086019801101460d44004808b0502019c1a480c90042024c0d781a102ba1aac0b2839905e2009a010c01105ce008408a815300ea14bc1ff81068067002404d80ad014a089c0708a37012e0abc1938011014609b4011c6e905e21982010c02301410026198802105a60a141798011001208ac29f846516ae00fc52c84550542017c01e8041006500f601f8465089a0ea427b84eb02da167c2ce83670b31008614282a100d6072401e853f007e0a84142833105a608ac1a4858d0b461a4401080710b6e0e5c077800f017e113c021403d850a0a8429f803f00d6072419882d3045619ec1e98073089612142488b8502da12c42a0827b017e2d3400786428013004406180090662119402e4009818200f4142833105a608ac04d867b00d60f04046807b04da0022040c13d01d203b2037c101019e0694040404d865e0fec1e4804c80bb0a0407f4059800a0252026c05d0df500260bb8351001101261408102805b08bc108808305e607e200ec0cb0059002600e800909e500d613f8052806309fc008c03101f200d41a4801080630b9c026805901b202dc1368031014e01241e780bb064a0fec52c805d85261bd2024c0b900b2036405b8031014e0abc13682870022012405a8109064e01bc02e809d0dda0f141e480a901760de419a82d50bb209ea04ec2bb0372038a037c0b707f62d5c05d405d816e00c40538109064e02e402c80d904da0a1c0088049016a1bec1e283c9015202ec1bc833505aa178c13d403181720a1c16982f3015e0cc405b80310152051c03780bb14b2) (ReplayFast.packedGroup 4 0x40188059002200040188049000200c4001801100a6005c24c806f011d002613f80488007000401880b2800300240008003006e004400680f501ae02ac07881a501d5003600d8b570002002451b8003001e00bc0088037002a00e404c800d00260bd417882c1003a011c06e400d811601d408380fd0182051429740038002000c19a8a590036002400c8335050e0a8451b82ef05d6003413d8383070204341368021080e01840738057055e01e430b402180360a1c00481b3037a00fc0228253010100661438b59080e07040d9807e801b0a1c01d805b080d000e004801b00420f3c52c803f0032000414382a1056a000c16080ab0116016c03380fd08860b5c16c84f7020e03240aa80c10a5e0042001c0090036000401082a1056a00fc143800300b6109402884428007002400d83cf14b200fc143800301ee01f402a8077001a07f413682af020a198404880c4800700240018089010e09b4026808480070fec01f801b050e000c192826d01ae03340fe807b0022028c336402180360a1c14a40198002006c0048b5700310006000834900490006010800100210086004801b050e00a4010400180460a841a3800900362d5c52c8287086e003c1328267170e080c1fb800100360a1c00782650012148417781c516ae2964149801d043e)) (q (ReplayFast.packedGroup 3 0xf4452c83cd007e002c12b801106921f041ac83430bae0e640068007012e03f403280c906a204540a9859d0d7e1b0403a823708ba04e4361400780060f441e6800b002209b400380a1013e01b41fd81530d75001e005826d00060f4400883510a321be41fd800702a601a2006c003079a002c008805b01f6018c06381530a31002e004800300020014018800d0016023a006c003079a0d0c00082a508ca0d241bc804b066e13b4222810c800b00140188094800b0044004827f00090026153800080070004153800900210006018800100a6095407983f71686033c02c801f0006023c5be80b101662964136804c8007) (ReplayFast.packedGroup 1 0x9000e00140018001050e0de454f800b04ae0044276846503ee00d40af40078006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16969 : (runProg 6 (evenMask 217) (s16969,get4 s16969 0) p16969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h68 h71 h72 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u70 := (R u104 (R u72 (R u68 Z392 68) 72) 104)
  have u80 := (R u104 (R u72 (R u68 Z397 68) 72) 104)
  have u88 := (R u104 (R u72 (R u68 Z398 68) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u104 (R u98 (R u68 Z1857 68) 98) 104)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have good : Claims4 f s16969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6896 u70 70) u71 71),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1500,(R Z7459 u80 80),Z1500,Z1500⟩,(R (R Z3100 u116 116) u122 122),Z4922⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z6991 u70 70),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z7657 u88 88),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,Z3289,(R Z5269 u100 100)⟩,⟨⟨Z878,(R Z7125 u71 71),Z878,Z878⟩,(R (R Z2404 u39 39) u45 45),Z3642,Z5820⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z7291,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,(R u101 Z2738 101),Z4226,(R Z6296 u80 80)⟩⟩,⟨⟨⟨Z88,(R (R Z6920 u70 70) u88 88),Z88,Z88⟩,⟨Z1546,Z7498,Z1546,Z1546⟩,Z3155,Z5029⟩,⟨⟨Z681,(R Z7028 u70 70),Z681,Z681⟩,⟨(R u106 (R u98 Z2148 98) 106),(R Z7687 u88 88),(R u106 (R u98 Z2148 98) 106),(R u106 (R u98 Z2148 98) 106)⟩,Z3309,(R Z5421 u100 100)⟩,⟨⟨Z989,(R Z7162 u71 71),Z989,Z989⟩,Z2438,Z3811,(R (R Z6044 u70 70) u80 80)⟩,⟨⟨Z1324,(R Z7338 u88 88),Z1324,Z1324⟩,Z2815,Z4362,Z6428⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z6943 u70 70) u80 80),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1598 91),(R Z7550 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3233,Z5083⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z7056 u71 71) u88 88),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z2230,Z7731,Z2230,Z2230⟩,Z3385,Z5501⟩,⟨⟨Z1096,(R Z7196 u80 80),Z1096,Z1096⟩,(R u121 Z2529 121),Z3891,(R Z6092 u70 70)⟩,⟨⟨(R u91 Z1385 91),Z7390,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2866 52),Z4526,Z6524⟩⟩,⟨⟨⟨(R u106 Z501 106),(R Z6968 u70 70),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1811,Z7599,Z1811,Z1811⟩,Z3267,(R Z5149 u100 100)⟩,⟨⟨Z780,(R (R Z7088 u71 71) u108 108),Z780,Z780⟩,⟨(R u101 Z2320 101),(R Z7825 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3488,Z5749⟩,⟨⟨Z1115,Z7243,Z1115,Z1115⟩,(R u52 Z2652 52),Z4134,(R Z6146 u71 71)⟩,⟨⟨(R u91 Z1427 91),(R (R Z7423 u80 80) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2941 121),Z4658,(R Z6648 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6901 u70 70),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1516,(R (R Z7472 u80 80) u108 108),Z1516,Z1516⟩,Z3105,Z4963⟩,⟨⟨Z668,(R Z7006 u70 70),Z668,Z668⟩,⟨(R u101 Z1995 101),(R (R Z7670 u88 88) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3295,Z5295⟩,⟨⟨(R Z906 u50 50),(R Z7140 u71 71),(R Z906 u50 50),(R Z906 u50 50)⟩,Z2412,Z3649,Z5847⟩,⟨⟨Z1206,(R Z7296 u80 80),Z1206,Z1206⟩,(R u101 Z2746 101),Z4250,(R Z6326 u80 80)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6926 u70 70),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1553,(R Z7506 u88 88),Z1553,Z1553⟩,Z3180,Z5038⟩,⟨⟨Z685,(R Z7035 u70 70),Z685,Z685⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z7713 u108 108),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,Z3315,Z5428⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z7172 u71 71),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z2445,Z3824,(R (R Z6054 u70 70) u88 88)⟩,⟨⟨(R Z1355 u122 122),Z7347,(R Z1355 u122 122),(R Z1355 u122 122)⟩,Z2837,(R Z4382 u100 100),(R Z6452 u88 88)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6947 u70 70) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1622,Z7555,Z1622,Z1622⟩,Z3245,Z5091⟩,⟨⟨Z726,(R Z7065 u71 71),Z726,Z726⟩,⟨Z2240,(R Z7779 u108 108),Z2240,Z2240⟩,Z3412,Z5577⟩,⟨⟨Z1101,Z7206,Z1101,Z1101⟩,(R u114 (R u98 Z2586 98) 114),Z4066,(R Z6104 u71 71)⟩,⟨⟨(R u91 Z1390 91),(R (R Z7399 u80 80) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2877 52),Z4546,Z6580⟩⟩,⟨⟨⟨(R u91 Z546 91),(R (R (R Z6975 u70 70) u88 88) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7621,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z3271,Z5165⟩,⟨⟨Z789,(R (R Z7100 u71 71) u108 108),Z789,Z789⟩,⟨(R (R Z2352 u42 42) u45 45),Z7834,(R (R Z2352 u42 42) u45 45),(R (R Z2352 u42 42) u45 45)⟩,Z3519,(R Z5761 u100 100)⟩,⟨⟨Z1139,Z7260,Z1139,Z1139⟩,(R u52 Z2656 52),Z4162,(R Z6162 u71 71)⟩,⟨⟨Z1447,(R (R Z7429 u80 80) u88 88),Z1447,Z1447⟩,(R (R u121 Z2945 121) u122 122),Z4710,Z6668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6908 u70 70),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1529,(R Z7481 u80 80),Z1529,Z1529⟩,(R u121 Z3132 121),Z4971⟩,⟨⟨Z672,(R (R Z7017 u70 70) u108 108),Z672,Z672⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z7675 u88 88),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,Z3299,(R Z5377 u100 100)⟩,⟨⟨(R u114 Z924 114),(R (R Z7152 u71 71) u108 108),(R u114 Z924 114),(R u114 Z924 114)⟩,Z2418,Z3747,Z5869⟩,⟨⟨(R Z1224 u8 8),(R Z7305 u80 80),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2775 u50 50) u53 53),Z4294,(R Z6338 u80 80)⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),(R (R Z6932 u70 70) u80 80),(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u91 Z1584 91),Z7513,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z3193,Z5065⟩,⟨⟨Z689,(R (R Z7041 u71 71) u88 88),Z689,Z689⟩,⟨Z2177,Z7718,Z2177,Z2177⟩,Z3326,Z5459⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z7182,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,(R u104 Z2463 104),Z3866,(R Z6068 u70 70)⟩,⟨⟨(R u27 Z1377 27),Z7364,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2855,Z4410,(R Z6484 u88 88)⟩⟩,⟨⟨⟨Z455,(R Z6953 u70 70),Z455,Z455⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7572 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z3258,(R Z5117 u100 100)⟩,⟨⟨Z734,(R (R (R Z7070 u71 71) u80 80) u88 88),Z734,Z734⟩,⟨(R Z2245 u42 42),Z7785,(R Z2245 u42 42),(R Z2245 u42 42)⟩,Z3443,(R Z5710 u100 100)⟩,⟨⟨Z1106,Z7224,Z1106,Z1106⟩,(R u52 Z2600 52),Z4094,(R Z6118 u71 71)⟩,⟨⟨(R u27 Z1395 27),(R Z7405 u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u104 Z2899 104),(R Z4570 u100 100),Z6592⟩⟩,⟨⟨⟨(R u91 Z555 91),(R (R Z6980 u70 70) u88 88),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u101 Z1896 101),(R (R Z7636 u88 88) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3276,Z5187⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7111 u71 71) u88 88) u108 108),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u106 Z2368 106),Z7846,(R u106 Z2368 106),(R u106 Z2368 106)⟩,Z3548,(R Z5769 u100 100)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z7273 u108 108),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u52 Z2666 52),Z4186,(R Z6206 u108 108)⟩,⟨⟨Z1477,(R Z7438 u80 80),Z1477,Z1477⟩,(R u121 (R u91 Z3029 91) 121),Z4726,(R (R Z6885 u70 70) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z6914 u70 70),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1540,(R Z7489 u88 88),Z1540,Z1540⟩,(R u121 Z3143 121),(R Z5014 u100 100)⟩,⟨⟨Z676,(R Z7022 u70 70),Z676,Z676⟩,⟨(R u121 (R u106 Z2096 106) 121),(R Z7680 u88 88),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,Z3305,Z5408⟩,⟨⟨(R u91 Z970 91),(R (R Z7157 u71 71) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2432,Z3754,(R (R Z6030 u70 70) u71 71)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7325 u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u114 Z2792 114),(R Z4330 u100 100),Z6350⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z6937 u70 70) u80 80),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u91 Z1591 91),(R Z7532 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3200,Z5074⟩,⟨⟨Z704,(R Z7048 u71 71),Z704,Z704⟩,⟨(R Z2220 u108 108),Z7724,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3376,(R Z5468 u100 100)⟩,⟨⟨Z1092,(R Z7189 u80 80),Z1092,Z1092⟩,(R u121 (R u114 Z2516 114) 121),Z3879,(R Z6080 u70 70)⟩,⟨⟨(R u91 Z1381 91),(R Z7381 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2859,Z4486,(R Z6492 u88 88)⟩⟩,⟨⟨⟨(R Z482 u42 42),(R Z6962 u70 70),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1773,(R Z7577 u88 88),Z1773,Z1773⟩,Z3263,Z5140⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R Z7077 u71 71) u80 80),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u101 Z2311 101),Z7795,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3470,Z5734⟩,⟨⟨Z1110,(R Z7233 u88 88),Z1110,Z1110⟩,(R Z2641 u116 116),Z4118,(R Z6134 u71 71)⟩,⟨⟨(R u91 Z1422 91),(R (R Z7411 u80 80) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2936 121),Z4622,(R Z6632 u108 108)⟩⟩,⟨⟨⟨Z578,(R Z6986 u70 70),Z578,Z578⟩,⟨(R u101 Z1903 101),(R Z7642 u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3281,Z5215⟩,⟨⟨(R Z803 u8 8),(R (R Z7116 u71 71) u88 88),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2382,Z3613,(R Z5780 u100 100)⟩,⟨⟨Z1158,Z7281,Z1158,Z1158⟩,(R u101 Z2729 101),Z4206,(R Z6236 u80 80)⟩,⟨⟨Z1494,(R Z7443 u80 80),Z1494,Z1494⟩,(R u52 Z3066 52),(R Z4911 u100 100),(R (R (R Z6889 u70 70) u71 71) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6898 u70 70) u71 71),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1501,(R (R Z7468 u80 80) u108 108),Z1501,Z1501⟩,(R (R Z3101 u108 108) u122 122),Z4945⟩,⟨⟨Z654,(R (R Z7002 u70 70) u108 108),Z654,Z654⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7659 u88 88),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z3291,(R Z5270 u100 100)⟩,⟨⟨Z883,(R Z7127 u71 71),Z883,Z883⟩,(R (R Z2406 u39 39) u45 45),Z3644,Z5821⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z7293 u80 80),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,(R u101 Z2740 101),Z4238,(R (R Z6302 u80 80) u88 88)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6921 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1548,(R Z7501 u88 88),Z1548,Z1548⟩,Z3158,Z5032⟩,⟨⟨Z682,(R Z7029 u70 70),Z682,Z682⟩,⟨(R u106 Z2150 106),Z7699,(R u106 Z2150 106),(R u106 Z2150 106)⟩,Z3310,Z5424⟩,⟨⟨(R u52 Z1002 52),(R Z7165 u71 71),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2439,Z3820,(R Z6046 u70 70)⟩,⟨⟨Z1344,(R Z7341 u88 88),Z1344,Z1344⟩,(R (R Z2829 u39 39) u53 53),Z4366,Z6438⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z6944 u70 70) u80 80),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1606,(R Z7551 u108 108),Z1606,Z1606⟩,Z3234,Z5084⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z7059 u71 71),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z2231,Z7732,Z2231,Z2231⟩,Z3386,Z5502⟩,⟨⟨Z1097,(R Z7197 u80 80),Z1097,Z1097⟩,(R u114 (R u98 Z2573 98) 114),Z4050,(R Z6094 u70 70)⟩,⟨⟨(R u91 Z1387 91),Z7395,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2870 52),Z4534,Z6530⟩⟩,⟨⟨⟨(R Z506 u66 66),(R Z6969 u70 70),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7615 u108 108),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z3268,(R Z5150 u100 100)⟩,⟨⟨Z783,(R Z7089 u71 71),Z783,Z783⟩,⟨(R u101 Z2322 101),(R Z7830 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3489,Z5750⟩,⟨⟨Z1126,Z7245,Z1126,Z1126⟩,(R u52 Z2653 52),Z4146,(R Z6148 u71 71)⟩,⟨⟨(R u91 Z1428 91),(R (R Z7425 u80 80) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2942 121),Z4662,Z6662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6902 u70 70) u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1524,(R Z7474 u80 80),Z1524,Z1524⟩,(R u57 Z3106 57),Z4964⟩,⟨⟨Z669,(R Z7007 u70 70),Z669,Z669⟩,⟨(R u101 Z1996 101),(R (R Z7671 u88 88) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3296,Z5316⟩,⟨⟨Z911,(R Z7142 u71 71),Z911,Z911⟩,Z2414,Z3651,Z5849⟩,⟨⟨Z1208,(R (R Z7300 u80 80) u108 108),Z1208,Z1208⟩,Z2748,Z4258,(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6927 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1554 27),(R Z7507 u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z3181,Z5039⟩,⟨⟨Z686,(R Z7036 u70 70),Z686,Z686⟩,⟨Z2170,(R Z7715 u108 108),Z2170,Z2170⟩,Z3316,Z5438⟩,⟨⟨Z1042,(R Z7173 u80 80),Z1042,Z1042⟩,Z2448,Z3825,(R (R Z6056 u70 70) u88 88)⟩,⟨⟨(R Z1356 u122 122),Z7348,(R Z1356 u122 122),(R Z1356 u122 122)⟩,Z2841,Z4394,(R Z6458 u88 88)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z6948 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1626,Z7559,Z1626,Z1626⟩,Z3247,Z5104⟩,⟨⟨Z728,(R Z7067 u71 71),Z728,Z728⟩,⟨Z2241,(R Z7780 u108 108),Z2241,Z2241⟩,Z3413,Z5581⟩,⟨⟨Z1102,(R Z7208 u108 108),Z1102,Z1102⟩,(R (R (R u114 Z2589 114) u116 116) u122 122),Z4078,(R (R Z6110 u71 71) u80 80)⟩,⟨⟨(R u91 Z1391 91),(R Z7400 u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2887,Z4550,Z6582⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z6976 u70 70) u88 88),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1817 u97 97),Z7624,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3273,Z5169⟩,⟨⟨Z790,(R Z7101 u71 71),Z790,Z790⟩,⟨(R u106 Z2356 106),Z7835,(R u106 Z2356 106),(R u106 Z2356 106)⟩,Z3525,(R Z5763 u100 100)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z7262,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,(R u52 Z2657 52),Z4174,(R Z6164 u71 71)⟩,⟨⟨Z1455,(R (R Z7431 u80 80) u88 88),Z1455,Z1455⟩,(R u57 Z2947 57),Z4714,Z6702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6910 u70 70) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1530,(R Z7482 u80 80),Z1530,Z1530⟩,(R u121 Z3136 121),Z4972⟩,⟨⟨Z673,(R (R Z7019 u70 70) u108 108),Z673,Z673⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z7676 u88 88),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,Z3300,(R Z5378 u100 100)⟩,⟨⟨(R Z930 u66 66),(R (R Z7153 u71 71) u108 108),(R Z930 u66 66),(R Z930 u66 66)⟩,Z2427,Z3749,Z5870⟩,⟨⟨(R Z1225 u8 8),Z7318,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u114 Z2780 114),Z4298,(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),(R (R Z6933 u70 70) u80 80),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u91 Z1585 91),(R Z7515 u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3194,Z5066⟩,⟨⟨Z690,(R Z7042 u71 71),Z690,Z690⟩,⟨Z2207,Z7720,Z2207,Z2207⟩,Z3372,Z5461⟩,⟨⟨Z1075,Z7183,Z1075,Z1075⟩,(R u104 Z2469 104),Z3868,(R (R Z6074 u70 70) u108 108)⟩,⟨⟨(R u91 Z1378 91),Z7367,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2856,Z4414,(R Z6486 u88 88)⟩⟩,⟨⟨⟨Z459,(R Z6956 u70 70),Z459,Z459⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7573 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z3259,Z5119⟩,⟨⟨Z739,(R (R Z7073 u71 71) u80 80),Z739,Z739⟩,⟨(R u101 Z2304 101),Z7788,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3446,(R Z5714 u100 100)⟩,⟨⟨Z1107,(R Z7227 u88 88),Z1107,Z1107⟩,(R u52 Z2601 52),Z4106,(R (R Z6122 u71 71) u88 88)⟩,⟨⟨(R u27 Z1399 27),(R Z7406 u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2907 u88 88) u116 116),(R Z4574 u100 100),Z6594⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z6981 u70 70) u88 88),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 Z1897 101),(R Z7637 u88 88),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3277,Z5191⟩,⟨⟨(R Z799 u8 8),(R (R Z7112 u71 71) u88 88),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z2371,Z7852,Z2371,Z2371⟩,Z3550,(R Z5770 u100 100)⟩,⟨⟨Z1148,(R Z7275 u108 108),Z1148,Z1148⟩,(R u52 Z2667 52),Z4190,Z6222⟩,⟨⟨Z1481,(R Z7439 u80 80),Z1481,Z1481⟩,(R u121 (R u91 Z3038 91) 121),Z4730,(R (R (R Z6886 u70 70) u71 71) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6915 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1541,(R Z7494 u108 108),Z1541,Z1541⟩,(R u121 Z3144 121),(R Z5016 u100 100)⟩,⟨⟨Z678,(R Z7024 u70 70),Z678,Z678⟩,⟨(R u121 (R u106 Z2100 106) 121),(R Z7681 u88 88),(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩,Z3306,Z5409⟩,⟨⟨(R u91 Z971 91),(R Z7158 u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2434,Z3756,(R (R Z6032 u70 70) u71 71)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7330,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2794,Z4342,(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z6939 u70 70) u80 80) u108 108),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u91 Z1592 91),Z7533,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3204,Z5077⟩,⟨⟨Z707,(R Z7051 u71 71),Z707,Z707⟩,⟨(R Z2221 u108 108),Z7725,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3378,(R Z5470 u100 100)⟩,⟨⟨Z1093,(R (R Z7190 u80 80) u88 88),Z1093,Z1093⟩,(R u121 (R u114 Z2519 114) 121),Z3880,(R Z6082 u70 70)⟩,⟨⟨(R u91 Z1382 91),Z7383,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u52 Z2860 52),Z4506,Z6514⟩⟩,⟨⟨⟨(R Z485 u42 42),(R (R Z6964 u70 70) u108 108),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7581 u108 108),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z3264,Z5141⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R Z7079 u71 71) u80 80),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u101 Z2313 101),(R Z7818 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3471,Z5735⟩,⟨⟨Z1111,(R Z7235 u88 88),Z1111,Z1111⟩,(R Z2642 u116 116),Z4122,(R Z6136 u71 71)⟩,⟨⟨(R u91 Z1423 91),(R Z7417 u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2937 121),Z4634,(R Z6634 u108 108)⟩⟩,⟨⟨⟨(R u68 Z593 68),(R Z6987 u70 70),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z7653 u88 88) u108 108),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,Z3282,Z5230⟩,⟨⟨(R u1 Z836 1),(R (R Z7117 u71 71) u88 88),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2388,Z3614,(R Z5783 u100 100)⟩,⟨⟨Z1164,Z7284,Z1164,Z1164⟩,(R u101 Z2732 101),Z4210,Z6284⟩,⟨⟨Z1495,(R (R Z7454 u80 80) u108 108),Z1495,Z1495⟩,(R u52 Z3069 52),Z4913,(R (R Z6892 u70 70) u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6899 u70 70) u71 71),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1504,(R (R Z7469 u80 80) u108 108),Z1504,Z1504⟩,(R (R (R Z3102 u108 108) u116 116) u122 122),Z4955⟩,⟨⟨Z665,(R Z7003 u70 70),Z665,Z665⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z7667 u88 88) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z3292,(R Z5273 u100 100)⟩,⟨⟨Z894,(R (R Z7138 u71 71) u108 108),Z894,Z894⟩,Z2409,Z3645,Z5832⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z7294 u80 80),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,(R u101 Z2742 101),Z4242,(R (R Z6304 u80 80) u88 88)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6923 u70 70),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1549,(R Z7503 u88 88),Z1549,Z1549⟩,Z3173,Z5033⟩,⟨⟨Z683,(R Z7030 u70 70),Z683,Z683⟩,⟨(R u106 (R u98 Z2152 98) 106),Z7700,(R u106 (R u98 Z2152 98) 106),(R u106 (R u98 Z2152 98) 106)⟩,Z3312,Z5426⟩,⟨⟨(R u68 Z1018 68),(R Z7166 u71 71),(R u68 Z1018 68),(R u68 Z1018 68)⟩,Z2441,Z3821,(R Z6050 u70 70)⟩,⟨⟨Z1345,(R Z7342 u88 88),Z1345,Z1345⟩,(R (R Z2830 u39 39) u53 53),Z4374,Z6442⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6945 u70 70) u80 80),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1620,Z7552,Z1620,Z1620⟩,Z3239,Z5085⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R Z7061 u71 71) u108 108),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z2232,(R Z7776 u108 108),Z2232,Z2232⟩,Z3388,(R Z5544 u100 100)⟩,⟨⟨Z1098,(R Z7199 u80 80),Z1098,Z1098⟩,(R u114 Z2574 114),Z4054,(R Z6096 u70 70)⟩,⟨⟨(R u91 Z1388 91),Z7397,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2872 52),Z4538,Z6532⟩⟩,⟨⟨⟨(R u91 Z541 91),(R (R Z6971 u70 70) u88 88),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7616 u108 108),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z3269,(R Z5152 u100 100)⟩,⟨⟨Z784,(R Z7093 u71 71),Z784,Z784⟩,⟨Z2325,(R Z7831 u108 108),Z2325,Z2325⟩,Z3491,Z5751⟩,⟨⟨Z1128,Z7246,Z1128,Z1128⟩,(R u52 Z2654 52),(R Z4150 u100 100),(R Z6152 u71 71)⟩,⟨⟨(R u91 Z1429 91),(R (R (R Z7427 u80 80) u88 88) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2943 121),Z4666,Z6664⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z6905 u70 70) u88 88),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1527,(R Z7476 u80 80),Z1527,Z1527⟩,(R u57 Z3112 57),Z4965⟩,⟨⟨Z670,(R Z7008 u70 70),Z670,Z670⟩,⟨(R u101 Z1998 101),(R (R Z7672 u88 88) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3297,(R Z5374 u100 100)⟩,⟨⟨(R u114 Z913 114),(R Z7143 u71 71),(R u114 Z913 114),(R u114 Z913 114)⟩,Z2415,Z3729,Z5851⟩,⟨⟨Z1210,(R Z7301 u80 80),Z1210,Z1210⟩,Z2753,(R Z4274 u100 100),(R Z6330 u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6929 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1560 27),(R Z7509 u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z3187,Z5051⟩,⟨⟨Z687,(R Z7037 u71 71),Z687,Z687⟩,⟨Z2171,(R Z7716 u108 108),Z2171,Z2171⟩,Z3320,(R Z5454 u100 100)⟩,⟨⟨Z1044,Z7175,Z1044,Z1044⟩,Z2451,Z3835,(R Z6058 u70 70)⟩,⟨⟨(R Z1357 u122 122),Z7352,(R Z1357 u122 122),(R Z1357 u122 122)⟩,Z2853,Z4402,(R Z6472 u88 88)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z6950 u70 70),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1628,(R Z7567 u88 88),Z1628,Z1628⟩,Z3251,Z5108⟩,⟨⟨Z732,(R (R Z7068 u71 71) u80 80),Z732,Z732⟩,⟨Z2242,Z7782,Z2242,Z2242⟩,Z3415,Z5625⟩,⟨⟨Z1103,(R Z7215 u88 88),Z1103,Z1103⟩,Z2594,(R Z4082 u100 100),(R (R Z6112 u71 71) u80 80)⟩,⟨⟨(R u91 Z1392 91),(R Z7402 u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u104 Z2888 104),(R Z4558 u100 100),Z6584⟩⟩,⟨⟨⟨(R u91 Z550 91),(R (R Z6977 u70 70) u88 88),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u52 Z1826 52),Z7625,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z3274,Z5175⟩,⟨⟨Z793,(R (R Z7107 u71 71) u88 88),Z793,Z793⟩,⟨(R u106 Z2362 106),Z7840,(R u106 Z2362 106),(R u106 Z2362 106)⟩,Z3545,(R Z5764 u100 100)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z7263,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,(R u52 Z2664 52),Z4178,(R Z6166 u71 71)⟩,⟨⟨Z1475,(R (R Z7432 u80 80) u88 88),Z1475,Z1475⟩,(R u57 (R u27 Z3003 27) 57),Z4718,Z6704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6911 u70 70),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1534,(R Z7486 u80 80),Z1534,Z1534⟩,(R u121 Z3138 121),Z4976⟩,⟨⟨Z674,(R (R Z7020 u70 70) u108 108),Z674,Z674⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),(R Z7677 u88 88),(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,Z3301,(R Z5379 u100 100)⟩,⟨⟨(R u91 Z964 91),(R (R Z7155 u71 71) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2429,Z3752,Z5871⟩,⟨⟨(R Z1226 u8 8),(R Z7320 u88 88),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u114 Z2784 114),Z4314,(R Z6342 u80 80)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R (R Z6934 u70 70) u80 80) u88 88),(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u91 Z1586 91),Z7519,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3198,Z5068⟩,⟨⟨Z691,(R Z7044 u71 71),Z691,Z691⟩,⟨(R Z2217 u108 108),Z7721,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3373,(R Z5465 u100 100)⟩,⟨⟨Z1089,Z7185,Z1089,Z1089⟩,(R u104 Z2475 104),Z3874,(R (R Z6076 u70 70) u108 108)⟩,⟨⟨(R u91 Z1379 91),(R Z7378 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2857,Z4418,(R Z6490 u88 88)⟩⟩,⟨⟨⟨Z462,(R (R Z6959 u70 70) u88 88),Z462,Z462⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7575 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z3260,Z5122⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R (R (R Z7075 u71 71) u80 80) u108 108),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u101 Z2307 101),Z7789,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3449,Z5725⟩,⟨⟨Z1108,(R Z7229 u88 88),Z1108,Z1108⟩,Z2632,Z4110,(R (R Z6124 u71 71) u88 88)⟩,⟨⟨(R u27 Z1400 27),(R Z7408 u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 Z2929 57),(R Z4578 u100 100),Z6596⟩⟩,⟨⟨⟨(R u91 Z558 91),(R Z6983 u70 70),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 Z1901 101),(R Z7638 u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3279,Z5208⟩,⟨⟨(R Z801 u8 8),(R (R Z7113 u71 71) u88 88),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u106 Z2374 106),Z3574,(R Z5771 u100 100)⟩,⟨⟨Z1151,(R Z7276 u108 108),Z1151,Z1151⟩,(R u52 (R Z2668 u50 50) 52),Z4194,Z6224⟩,⟨⟨Z1482,(R Z7441 u80 80),Z1482,Z1482⟩,(R u121 (R u91 Z3040 91) 121),Z4904,(R (R Z6887 u70 70) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6916 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1542,Z7495,Z1542,Z1542⟩,(R u121 Z3149 121),(R Z5017 u100 100)⟩,⟨⟨Z679,(R Z7025 u70 70),Z679,Z679⟩,⟨(R u121 Z2102 121),(R Z7685 u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3307,Z5412⟩,⟨⟨(R u91 Z977 91),(R Z7160 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2435,Z3757,(R Z6038 u70 70)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7336 u88 88) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2803 u102 102),Z4350,Z6394⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z6940 u70 70) u80 80),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1596 91),Z7534,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z3211,(R Z5078 u100 100)⟩,⟨⟨Z716,(R Z7052 u71 71),Z716,Z716⟩,⟨Z2228,Z7726,Z2228,Z2228⟩,Z3382,Z5491⟩,⟨⟨Z1094,(R Z7191 u80 80),Z1094,Z1094⟩,(R u121 (R u114 Z2523 114) 121),Z3881,(R Z6084 u70 70)⟩,⟨⟨(R u91 Z1383 91),Z7385,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2863,(R Z4514 u100 100),Z6516⟩⟩,⟨⟨⟨Z486,(R Z6965 u70 70),Z486,Z486⟩,⟨(R (R Z1787 u33 33) u39 39),Z7585,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z3265,Z5144⟩,⟨⟨(R Z776 u71 71),(R (R Z7080 u71 71) u80 80),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 Z2316 101),(R Z7820 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3472,Z5747⟩,⟨⟨Z1112,(R Z7237 u88 88),Z1112,Z1112⟩,(R Z2644 u116 116),Z4126,(R (R Z6142 u71 71) u108 108)⟩,⟨⟨(R u91 Z1425 91),(R Z7420 u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2938 121),Z4638,(R Z6642 u108 108)⟩⟩,⟨⟨⟨(R u68 Z605 68),(R Z6989 u70 70),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z7654 u88 88),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,Z3283,Z5261⟩,⟨⟨(R u65 Z859 65),(R (R Z7121 u71 71) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2401,Z3619,Z5818⟩,⟨⟨Z1187,Z7285,Z1187,Z1187⟩,(R u101 Z2734 101),(R Z4214 u100 100),Z6286⟩,⟨⟨Z1496,(R Z7455 u80 80),Z1496,Z1496⟩,(R u52 Z3072 52),Z4914,(R (R (R Z6894 u70 70) u71 71) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6900 u70 70) u71 71),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1513,(R (R Z7471 u80 80) u108 108),Z1513,Z1513⟩,(R (R Z3103 u108 108) u116 116),Z4959⟩,⟨⟨Z666,(R Z7004 u70 70),Z666,Z666⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7668 u88 88) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,Z3293,(R Z5274 u100 100)⟩,⟨⟨Z904,(R Z7139 u71 71),Z904,Z904⟩,Z2411,Z3647,Z5844⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z7295 u80 80) u88 88),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,(R u101 Z2745 101),Z4246,(R (R Z6322 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z6925 u70 70) u108 108),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1552,(R (R Z7505 u88 88) u108 108),Z1552,Z1552⟩,Z3178,Z5037⟩,⟨⟨Z684,(R Z7034 u70 70),Z684,Z684⟩,⟨(R u106 (R u98 Z2161 98) 106),Z7702,(R u106 (R u98 Z2161 98) 106),(R u106 (R u98 Z2161 98) 106)⟩,Z3313,Z5427⟩,⟨⟨(R u68 Z1029 68),(R Z7171 u71 71),(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2442,Z3823,(R Z6052 u70 70)⟩,⟨⟨Z1350,(R Z7346 u108 108),Z1350,Z1350⟩,Z2833,Z4378,(R Z6450 u88 88)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z6946 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1621,Z7554,Z1621,Z1621⟩,Z3240,Z5088⟩,⟨⟨Z724,(R Z7062 u71 71),Z724,Z724⟩,⟨Z2233,(R Z7777 u108 108),Z2233,Z2233⟩,Z3390,(R Z5547 u100 100)⟩,⟨⟨Z1099,(R Z7200 u80 80),Z1099,Z1099⟩,(R u114 (R u98 Z2577 98) 114),Z4062,(R Z6098 u70 70)⟩,⟨⟨(R u91 Z1389 91),(R Z7398 u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2874,Z4542,Z6578⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z6973 u70 70) u88 88),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7620,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z3270,(R Z5154 u100 100)⟩,⟨⟨Z787,(R Z7094 u71 71),Z787,Z787⟩,⟨Z2329,(R Z7832 u108 108),Z2329,Z2329⟩,Z3517,Z5752⟩,⟨⟨Z1130,Z7247,Z1130,Z1130⟩,(R u52 Z2655 52),Z4158,(R Z6158 u71 71)⟩,⟨⟨(R u91 Z1430 91),(R (R Z7428 u80 80) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2944 121),Z4670,Z6666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6906 u70 70),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1528,(R Z7477 u80 80),Z1528,Z1528⟩,(R u57 Z3118 57),(R Z4969 u100 100)⟩,⟨⟨Z671,(R (R Z7016 u70 70) u108 108),Z671,Z671⟩,⟨(R u104 Z2045 104),(R Z7673 u88 88),(R u104 Z2045 104),(R u104 Z2045 104)⟩,Z3298,(R Z5375 u100 100)⟩,⟨⟨(R u114 Z922 114),(R Z7144 u71 71),(R u114 Z922 114),(R u114 Z922 114)⟩,Z2416,Z3743,Z5863⟩,⟨⟨Z1219,(R Z7304 u80 80),Z1219,Z1219⟩,Z2768,Z4286,(R Z6332 u80 80)⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R Z6930 u70 70),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u91 Z1580 91),(R Z7511 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z3188,(R Z5063 u100 100)⟩,⟨⟨Z688,(R (R Z7038 u71 71) u80 80),Z688,Z688⟩,⟨Z2175,(R Z7717 u108 108),Z2175,Z2175⟩,Z3321,Z5456⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R Z7181 u108 108),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,Z2454,Z3854,(R Z6066 u70 70)⟩,⟨⟨(R Z1358 u122 122),(R Z7363 u108 108),(R Z1358 u122 122),(R Z1358 u122 122)⟩,Z2854,Z4406,(R Z6482 u88 88)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6952 u70 70) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7571 u88 88) u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z3253,Z5111⟩,⟨⟨Z733,(R (R Z7069 u71 71) u80 80),Z733,Z733⟩,⟨Z2243,Z7784,Z2243,Z2243⟩,Z3441,(R Z5709 u100 100)⟩,⟨⟨Z1105,(R Z7220 u108 108),Z1105,Z1105⟩,(R u52 Z2595 52),Z4090,(R Z6116 u71 71)⟩,⟨⟨(R u91 Z1393 91),(R (R Z7404 u80 80) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u104 Z2893 104),(R Z4562 u100 100),Z6590⟩⟩,⟨⟨⟨(R u91 Z554 91),(R (R Z6979 u70 70) u88 88),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u101 Z1895 101),Z7631,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3275,Z5184⟩,⟨⟨Z796,(R (R Z7109 u71 71) u88 88),Z796,Z796⟩,⟨(R u106 Z2367 106),Z7842,(R u106 Z2367 106),(R u106 Z2367 106)⟩,Z3546,(R Z5765 u100 100)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z7272 u108 108),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,(R u52 Z2665 52),Z4182,(R Z6168 u71 71)⟩,⟨⟨Z1476,(R (R Z7433 u80 80) u88 88),Z1476,Z1476⟩,(R u57 (R u27 Z3012 27) 57),Z4722,Z6712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6912 u70 70),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1538,(R Z7487 u80 80),Z1538,Z1538⟩,(R u121 Z3142 121),(R Z5013 u100 100)⟩,⟨⟨Z675,(R (R Z7021 u70 70) u108 108),Z675,Z675⟩,⟨(R u121 (R u106 Z2093 106) 121),(R Z7679 u88 88),(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,Z3302,Z5400⟩,⟨⟨(R u91 Z967 91),(R (R Z7156 u71 71) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2430,Z3753,Z5872⟩,⟨⟨(R Z1227 u8 8),Z7323,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u114 Z2790 114),Z4326,(R Z6344 u80 80)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6935 u70 70) u80 80),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1590 91),Z7521,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3199,Z5073⟩,⟨⟨Z703,(R (R Z7046 u71 71) u108 108),Z703,Z703⟩,⟨(R Z2219 u108 108),Z7722,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3375,(R Z5466 u100 100)⟩,⟨⟨Z1091,Z7186,Z1091,Z1091⟩,(R (R Z2484 u80 80) u108 108),Z3875,(R Z6078 u70 70)⟩,⟨⟨(R u91 Z1380 91),(R Z7380 u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2858,Z4442,(R Z6491 u88 88)⟩⟩,⟨⟨⟨(R Z481 u42 42),(R Z6960 u70 70),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1765,(R Z7576 u88 88),Z1765,Z1765⟩,Z3262,(R Z5138 u100 100)⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z7076 u71 71) u80 80),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u101 Z2310 101),Z7794,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3469,Z5729⟩,⟨⟨Z1109,(R (R Z7231 u88 88) u108 108),Z1109,Z1109⟩,Z2639,Z4114,(R Z6133 u71 71)⟩,⟨⟨(R u27 Z1401 27),(R Z7409 u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2935 121),(R Z4582 u100 100),(R Z6630 u108 108)⟩⟩,⟨⟨⟨Z560,(R (R Z6985 u70 70) u108 108),Z560,Z560⟩,⟨(R u101 Z1902 101),(R Z7640 u88 88),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3280,Z5214⟩,⟨⟨(R Z802 u8 8),(R (R Z7115 u71 71) u88 88),(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z2379 u102 102),Z3603,(R Z5779 u100 100)⟩,⟨⟨Z1152,Z7280,Z1152,Z1152⟩,(R u52 (R Z2670 u50 50) 52),Z4198,(R Z6234 u80 80)⟩,⟨⟨Z1483,(R Z7442 u80 80),Z1483,Z1483⟩,(R u121 (R u91 Z3041 91) 121),Z4910,(R (R Z6888 u70 70) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6917 u70 70) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1545,Z7496,Z1545,Z1545⟩,(R u121 Z3150 121),(R Z5018 u100 100)⟩,⟨⟨Z680,(R Z7026 u70 70),Z680,Z680⟩,⟨(R u121 Z2106 121),(R Z7686 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3308,Z5420⟩,⟨⟨(R u91 Z980 91),(R Z7161 u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2436,Z3799,(R (R Z6042 u70 70) u80 80)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7337 u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2806,Z4358,(R Z6402 u88 88)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z6941 u70 70) u80 80),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1597 91),(R Z7546 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3219,Z5081⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z7053 u71 71) u80 80),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z2229,Z7730,Z2229,Z2229⟩,Z3384,Z5500⟩,⟨⟨Z1095,(R (R Z7195 u80 80) u108 108),Z1095,Z1095⟩,(R u121 Z2525 121),Z3882,(R Z6090 u70 70)⟩,⟨⟨(R u91 Z1384 91),Z7389,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2864 52),Z4522,Z6522⟩⟩,⟨⟨⟨(R u106 Z498 106),(R Z6966 u70 70),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7598 u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z3266,Z5145⟩,⟨⟨Z778,(R (R Z7081 u71 71) u80 80),Z778,Z778⟩,⟨(R u101 Z2317 101),(R Z7821 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3475,Z5748⟩,⟨⟨Z1114,Z7242,Z1114,Z1114⟩,(R Z2645 u116 116),Z4130,(R (R Z6144 u71 71) u108 108)⟩,⟨⟨(R u91 Z1426 91),(R Z7421 u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2940 121),Z4654,(R Z6646 u108 108)⟩⟩,⟨⟨⟨(R (R Z614 u80 80) u108 108),(R Z6990 u70 70),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z7655 u88 88),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z3284,Z5264⟩,⟨⟨(R u65 Z862 65),(R Z7123 u71 71),(R u65 Z862 65),(R u65 Z862 65)⟩,(R (R Z2403 u39 39) u45 45),Z3620,Z5819⟩,⟨⟨Z1189,Z7290,Z1189,Z1189⟩,(R u101 Z2736 101),Z4222,Z6288⟩,⟨⟨Z1499,(R Z7458 u80 80),Z1499,Z1499⟩,(R (R (R Z3099 u108 108) u116 116) u122 122),Z4918,(R (R Z6895 u70 70) u71 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16969 ok16969)
