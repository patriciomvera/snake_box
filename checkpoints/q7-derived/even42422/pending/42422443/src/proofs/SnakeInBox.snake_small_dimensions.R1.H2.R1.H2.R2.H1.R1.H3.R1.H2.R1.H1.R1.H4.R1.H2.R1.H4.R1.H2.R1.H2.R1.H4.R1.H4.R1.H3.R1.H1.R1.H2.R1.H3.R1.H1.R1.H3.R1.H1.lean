import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 1153014971685863466) (lf 57349)) (node (lf 106113677893785) (lf 1008916277358231624) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523358271) (lf 806229005626982420) (lf 8523358271) (lf 8523358271)) (node (lf 7584145481) (lf 9445804899425009385484) (lf 7584145481) (lf 7584145481))) (node (node (lf 92919001391241) (lf 3408215) (lf 8707854103567829532742) (lf 92919001391241)) (node (lf 15503581351) (lf 8412471988117571960860) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 2023512) (lf 5436416009) (lf 5436416009)) (node (lf 1974385) (lf 1071986461069115406) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 900805696709787676) (lf 117108257235077) (lf 117108257235077)) (node (lf 1062944631225090188) (lf 9150539916047970631720) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 8707628889501600137224) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 8707655920994969059354) (lf 2089207) (lf 2089207))) (node (node (lf 18143888187405) (lf 774704907478728732) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466515) (lf 9150593984532266614870) (lf 1466515) (lf 1466515)) (node (lf 9371954918371161129118) (lf 8707583855704349605900) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808625) (lf 1062937480238137376) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1335443) (lf 3227941) (lf 8191246178216592326704) (lf 1335443)) (node (lf 2885984291) (lf 1135030261064368224) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 999897533902471194) (lf 1581121) (lf 1581121)) (node (lf 13282160192310947151912) (lf 765699900402040846) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 95118293082253) (lf 3211631) (lf 1153051255569743960) (lf 95118293082253)) (node (lf 101716168319113) (lf 9371909845535072895004) (lf 101716168319113) (lf 101716168319113)) (node (lf 892941) (lf 129754385449040) (lf 892941) (lf 892941)) (node (lf 141303419363565) (lf 7305649324896429572116) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 783718703467708456) (lf 10671546515) (lf 10671546515)) (node (lf 131403384971431) (lf 9372062974519473537064) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853147) (lf 8117459179931387346952) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 999883785980543002) (lf 17114833147) (lf 17114833147))) (node (node (lf 720662262378037388) (lf 963857191340261406) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564857) (lf 806221308240166920) (lf 1564857) (lf 1564857)) (node (lf 70925010313297) (lf 765688907835981836) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002361) (lf 8707628904894762926116) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 122059079008326) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 7379400274593406222360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027619828400288) (lf 1112518861070893088) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 139104127639781) (lf 891806189405683726) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 96766755176584) (lf 3416479) (lf 96766755176584) (lf 96766755176584)) (node (lf 129205167038635) (lf 7379481342685233922078) (lf 129205167038635) (lf 129205167038635)) (node (lf 51133264076821) (lf 630578720528236552) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056439) (lf 122055723565076) (lf 2056439) (lf 2056439))) (node (node (lf 88520954912905) (lf 1080969473014235200) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695672361) (lf 8855473082258443518004) (lf 62125695672361) (lf 62125695672361)) (node (lf 139103322218709) (lf 999876089398542348) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768237) (lf 8707601881097975398432) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357615255) (lf 1080956279210246184) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639449) (lf 806234502648332300) (lf 3825639449) (lf 3825639449)) (node (lf 15504023779) (lf 108861046964236) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700960) (lf 891802892078989348) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1122313) (lf 3522881) (lf 129757136912476) (lf 1122313)) (node (lf 125906229436549) (lf 7896161310237346398232) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 1112510065648828458) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203907735787) (lf 17180917774) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 105562781081664) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926672416781) (lf 9150368779262130241576) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976533143) (lf 9445399573259522048008) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 720660608680460314) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194837147) (lf 1135032459752079460) (lf 120407194837147) (lf 120407194837147)) (node (lf 132504104607917) (lf 8265105225299742343240) (lf 132504104607917) (lf 132504104607917)) (node (lf 1576329145255452702) (lf 6493947545257412608012) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 115457138711704186634616894) (lf 108862389141536) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53330676293657) (lf 1035923581471342638) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622809) (lf 1112518859728715788) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260004) (lf 1071933684510752780) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326217) (lf 8117360119431282688042) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3244315) (lf 8781650071668893925418) (lf 286727)) (node (lf 123708011454621) (lf 1008922874427998292) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 98416223453204) (lf 4228243487) (lf 4228243487)) (node (lf 6912811049) (lf 81369766199310) (lf 6912811049) (lf 6912811049))) (node (node (lf 6198790635083801870468) (lf 3162463) (lf 120952453791824) (lf 6198790635083801870468)) (node (lf 2751782949) (lf 9150359765465805717532) (lf 2751782949) (lf 2751782949)) (node (lf 1794255) (lf 16577708126) (lf 1794255) (lf 1794255)) (node (lf 7584210993) (lf 693635712381304852) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822122132367603810436) (lf 1035913685531148316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61026184060971) (lf 8855446054063609479208) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526963769417) (lf 8117360100739585015816) (lf 66526963769417) (lf 66526963769417)) (node (lf 8658034777) (lf 10335485978) (lf 8658034777) (lf 8658034777))) (node (node (lf 10478164982626875818004) (lf 900805697045331996) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11363716797751741530148) (lf 9298240000213807661152) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332690051161) (lf 90169349013516) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023743041) (lf 8707854082677108604960) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1071953475720052784) (lf 1409359877)) (node (lf 11476983971) (lf 1117018061578109028) (lf 11476983971) (lf 11476983971)) (node (lf 11806492703664705568800) (lf 1112479278651703328) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726115) (lf 990879885126008846) (lf 15906726115) (lf 15906726115))) (node (node (lf 774704907479523466) (lf 3342703) (lf 8781713149551467921500) (lf 774704907479523466)) (node (lf 828755251310133384) (lf 9371954881531346681884) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130856783569094) (lf 135804450734168) (lf 130856783569094) (lf 130856783569094)) (node (lf 140753663541484) (lf 8781388850795878055956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642887) (lf 1116985075893731368) (lf 14429642887) (lf 14429642887)) (node (lf 1071953480082866342) (lf 8855337969871575646252) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569883) (lf 8191345235418162102280) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 8781641055673546145818) (lf 17114816747) (lf 17114816747))) (node (node (lf 990878240020267148) (lf 1134993977180651550) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 806241099449761800) (lf 1564851) (lf 1564851)) (node (lf 70925010280481) (lf 8707628891700623392780) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358969585) (lf 7305703376888051138596) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 720976) (lf 1006706695)) (node (lf 125905424130211) (lf 6346436649659320827928) (lf 125905424130211) (lf 125905424130211)) (node (lf 14228717700) (lf 806241101328810020) (lf 14228717700) (lf 14228717700)) (node (lf 139104396091565) (lf 1153014971685486606) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 8633913991695816810634) (lf 8412724190796216795166) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14832804051) (lf 8781280757807751200776) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 8191246162823429537812) (lf 2056403) (lf 2056403))) (node (node (lf 720660063086346376) (lf 1008916277022687304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11216124835161333678124) (lf 8486457139288823463994) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1135030266232520916) (lf 5903624713299868942348) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 765699903489130528) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365609119) (lf 783720902826508332) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120705081) (lf 1112485874379390988) (lf 8120705081) (lf 8120705081)) (node (lf 15504007331) (lf 122055186694156) (lf 15504007331) (lf 15504007331)) (node (lf 9482770504547611443392) (lf 999889283538616356) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 79791760605869319544422404) (lf 3227975) (lf 130856782774366) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 8265105198911463276568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035941177416278150) (lf 16577331248) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203907735727) (lf 1062958370958917646) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980732527781374738436) (lf 123154967126112) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130304007577771) (lf 8264979106917989695528) (lf 130304007577771) (lf 130304007577771)) (node (lf 1108007568553853078) (lf 8707556831907562078216) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 738675006653104154) (lf 16712114357) (lf 16712114357))) (node (node (lf 6862900449933387776138) (lf 1135043454868357240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 132503030800529) (lf 8855464086054305038408) (lf 132503030800529) (lf 132503030800529)) (node (lf 123710025162959) (lf 8191048000041778364428) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304358756543) (lf 122056528871456) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516209176) (lf 1080962876280012852) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11585104751532957909034) (lf 1153019920293822476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7449927719) (lf 1062926485121859596) (lf 7449927719) (lf 7449927719)) (node (lf 3260685) (lf 11409227818) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 11811881008) (lf 1138821)) (node (lf 123708011454609) (lf 1144030863249358932) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575583) (lf 12013748250) (lf 12953575583) (lf 12953575583)) (node (lf 8121000009) (lf 1153002877057400846) (lf 8121000009) (lf 8121000009))) (node (node (lf 7379454317793767399558) (lf 3490145) (lf 1153042459476590672) (lf 7379454317793767399558)) (node (lf 2751766537) (lf 9150395794262824747036) (lf 2751766537) (lf 2751766537)) (node (lf 1794187) (lf 17181335680) (lf 1794187) (lf 1794187)) (node (lf 7584194641) (lf 6051252713483388846100) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822230220957885309060) (lf 837756401438113822) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026049810447) (lf 8486529186987256873000) (lf 61026049810447) (lf 61026049810447)) (node (lf 103972048137830297584173128) (lf 9127526408) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284664) (lf 130852219371546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682651) (lf 1026906486611935260) (lf 121506840682651) (lf 121506840682651)) (node (lf 828761849185206420) (lf 8855473108646722584676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690018385) (lf 8117306059743079727116) (lf 53332690018385) (lf 53332690018385)) (node (lf 70926889590849) (lf 8781713116566119088160) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 1062946276331159600) (lf 2483200005)) (node (lf 1351717) (lf 1117024658647875696) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 16577200160) (lf 141300197744801) (lf 141300197744801)) (node (lf 16846282987) (lf 11006148622) (lf 16846282987) (lf 16846282987))) (node (node (lf 148437157003279) (lf 3375481) (lf 148437157003279) (lf 148437157003279)) (node (lf 32438747504683) (lf 9150666010240467468316) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 1112511168515915868) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 96766955749396) (lf 1007733) (lf 1007733))) (node (node (lf 48930482233365) (lf 1080958477897957420) (lf 48930482233365) (lf 48930482233365)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 68725987057749) (lf 693631310173945868) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 8781713113267584204826) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165851) (lf 810740301567524904) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564823) (lf 98415418212360) (lf 1564823) (lf 1564823)) (node (lf 123710025212065) (lf 7305703363693911605260) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224751857) (lf 8781442902787499622436) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 15972810832) (lf 1543626759)) (node (lf 99517413531813) (lf 7379481339386699038744) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1112497970618089508) (lf 1630279) (lf 1630279)) (node (lf 1135039063399415980) (lf 1062946276330831886) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10403094675) (lf 83572548526104) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131685) (lf 6420241649148895789096) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416725) (lf 765686706262360072) (lf 16443416725) (lf 16443416725)) (node (lf 1728691) (lf 1062930883168370708) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635262088) (lf 1026937272601968724) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97318524493969) (lf 9298167925027583557696) (lf 97318524493969) (lf 97318524493969)) (node (lf 1135030266232471708) (lf 81373255860236) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975724) (lf 96767761055776) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999903581619609754) (lf 963864887921655852) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12416622761) (lf 1112497969007476748) (lf 12416622761) (lf 12416622761)) (node (lf 7315693605) (lf 891789697402585100) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 1153011673150980132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92918464454791) (lf 3178833) (lf 140753461313646) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 9150593950447406153752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 1062947930162167856) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203773452463) (lf 122052099637262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 136349106659448) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390243469) (lf 9371810772940340330536) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603545) (lf 90169080578056) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 93468823470106) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618172539877081226) (lf 756688309945958424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8855301943827497320592) (lf 9150666034429723279432) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202833862815) (lf 6051252709085342334988) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 891800693055733792) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123705863954589) (lf 1135009370343440442) (lf 123705863954589) (lf 123705863954589)) (node (lf 855786745484361882) (lf 135801094881294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108016365720846534) (lf 8707854071681992327180) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211535) (lf 130853293113386) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 130853695766576) (lf 1204359)) (node (lf 8265006124671624773776) (lf 1026943870007279712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114325179) (lf 135800021450778) (lf 17114325179) (lf 17114325179)) (node (lf 8121098281) (lf 84668301131790) (lf 8121098281) (lf 8121098281))) (node (node (lf 1400971) (lf 3309929) (lf 1062970465587003480) (lf 1400971)) (node (lf 92919941079177) (lf 8486403079600620503068) (lf 92919941079177) (lf 92919941079177)) (node (lf 893009) (lf 1112510067527876678) (lf 893009) (lf 893009)) (node (lf 8657969233) (lf 8707583860102396117012) (lf 8657969233) (lf 8657969233))) (node (node (lf 10268893331) (lf 1116979578335592478) (lf 10268893331) (lf 10268893331)) (node (lf 105015240155307) (lf 9150620980841263448104) (lf 105015240155307) (lf 105015240155307)) (node (lf 103972048137830297449857048) (lf 130851011411976) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056315) (lf 8191246166121964421146) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 756691608480841758) (lf 88521223348365) (lf 88521223348365)) (node (lf 1098977826827436180) (lf 9298276037806919712880) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332689952801) (lf 9445471633052583362572) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926621089889) (lf 765702101975515172) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1122437) (lf 3244337) (lf 8781713125362212110384) (lf 1122437)) (node (lf 29140078370853) (lf 1144050654458658936) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194036617376) (lf 135800424169504) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1941613) (lf 990882084149297166) (lf 1941613) (lf 1941613))) (node (node (lf 97317584773261) (lf 3187075) (lf 97317584773261) (lf 97317584773261)) (node (lf 1342104577746755618) (lf 7822176178857304195102) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14698569875) (lf 6051162634893771505672) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 108861583835156) (lf 2056437) (lf 2056437))) (node (node (lf 84626873552489231146975240) (lf 954865384912748602) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737416622121) (lf 8265042160611307880494) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890978005) (lf 9395355660) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227619436) (lf 7305649331493499338784) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 17044242358287) (lf 963862688898400296) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023575) (lf 806225706555179020) (lf 2023575) (lf 2023575)) (node (lf 123709958095008) (lf 8191147079233580695564) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224555201) (lf 120957285662756) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 15838576728) (lf 13355786375)) (node (lf 125906229469349) (lf 8265042148516679974936) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 1071955128611618852) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826572574767) (lf 14764703758) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 94567664803884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59926403964965) (lf 8264925063722461151272) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232775721031) (lf 1062924286097997832) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131093) (lf 8781641052375011262484) (lf 8121131093) (lf 8121131093))) (node (node (lf 1270046982769180699) (lf 1117015862219309152) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 132503030849681) (lf 9372026958916594040896) (lf 132503030849681) (lf 132503030849681)) (node (lf 69825498701855) (lf 8781316788803793485836) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609204256988) (lf 8117360113933724549152) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 18144022470681) (lf 1116987275252531244) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526425) (lf 135799081992204) (lf 12953526425) (lf 12953526425)) (node (lf 16443613413) (lf 8781541968785162420236) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 8781650068370359042084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111943) (lf 3293521) (lf 990900775847395398) (lf 110512261111943)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 48933166964745) (lf 1466448) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 999920069864292366) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 900803497686532120) (lf 117110136283283) (lf 117110136283283)) (node (lf 792728653582860428) (lf 8855337967672552390696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882121) (lf 8781388844198808289288) (lf 66526426882121) (lf 66526426882121)) (node (lf 991351) (lf 7305703371390492999706) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 1008889889079164952) (lf 51129505521691) (lf 51129505521691)) (node (lf 483379) (lf 9150548947436481200212) (lf 483379) (lf 483379)) (node (lf 140202699579551) (lf 7305631306099873546252) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 8781541979780278698016) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910161) (lf 1116998270368809024) (lf 106113677910161) (lf 106113677910161)) (node (lf 9224227823600260169882) (lf 16576610318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584145509) (lf 8781650055176219508748) (lf 7584145509) (lf 7584145509)) (node (lf 3326223) (lf 8707755008982864412714) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 8191345254109859774506) (lf 155653)) (node (lf 123705863938201) (lf 1035937875122503752) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341807) (lf 806232304161914900) (lf 4228341807) (lf 4228341807)) (node (lf 7584145449) (lf 738671705165299726) (lf 7584145449) (lf 7584145449))) (node (node (lf 110511187435657) (lf 3539287) (lf 8781641079862801956934) (lf 110511187435657)) (node (lf 15503515783) (lf 8486258964412544385052) (lf 15503515783) (lf 15503515783)) (node (lf 5973286921) (lf 14765416540) (lf 5973286921) (lf 5973286921)) (node (lf 62129856946225) (lf 6051225691885624573972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136316053) (lf 954848892238331932) (lf 117110136316053) (lf 117110136316053)) (node (lf 1062946280693858444) (lf 8265105207707556298792) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332377) (lf 8781415865796572561416) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023655) (lf 8781442897289941483546) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521685) (lf 783712106733486108) (lf 51129505521685) (lf 51129505521685)) (node (lf 1482805) (lf 8855473100950141190230) (lf 1482805) (lf 1482805)) (node (lf 9371954918370892693662) (lf 8781370831999322030092) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 1071944679627096096) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 729663413244969092) (lf 3309861) (lf 8707755012281399296048) (lf 729663413244969092)) (node (lf 11208532131) (lf 1144037460319125600) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 1112518860668239898) (lf 70922862469153) (lf 70922862469153)) (node (lf 13282196226605658472488) (lf 10737680398) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 6346382602072256233604) (lf 3244399) (lf 8707863122861712195676) (lf 6346382602072256233604)) (node (lf 101716705222793) (lf 8412724189696705167388) (lf 101716705222793) (lf 101716705222793)) (node (lf 14966972615) (lf 135805524607056) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 738671708655091732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 963862688562855976) (lf 14429642899) (lf 14429642899)) (node (lf 131404458746027) (lf 9372080988917983051816) (lf 131404458746027) (lf 131404458746027)) (node (lf 14967070931) (lf 74772696924168) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 1062934181703254042) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 1008893187614048286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1515687) (lf 806232303356608520) (lf 1515687) (lf 1515687)) (node (lf 53332555735073) (lf 765688908372852748) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002353) (lf 8781415881189735350308) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1220741) (lf 3424565) (lf 129755660517446) (lf 1220741)) (node (lf 88255274414894044227608580) (lf 8855139800492854706200) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369674953) (lf 1071955128343183392) (lf 15369674953) (lf 15369674953)) (node (lf 130307900350637) (lf 93464394285070) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 96767761850508) (lf 3441021) (lf 96767761850508) (lf 96767761850508)) (node (lf 102816082649251) (lf 8265042151815214858270) (lf 102816082649251) (lf 102816082649251)) (node (lf 64327403610133) (lf 8117197971152999383048) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023651) (lf 129752305074196) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349909) (lf 1116998270033264704) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446957) (lf 8265042167208377647162) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709890928797) (lf 1062926485121253388) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768221) (lf 8781388857392947822624) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105014166282395) (lf 1116985076229275688) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639541) (lf 1112479277309526028) (lf 8120639541) (lf 8120639541)) (node (lf 15772459235) (lf 9395896332) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171700928) (lf 8117459195324550135844) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 130856648556636) (lf 9740061028098481635332)) (node (lf 6641602578041397330052) (lf 8265096191712208519192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 1062947929759514666) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203907735783) (lf 108857557303310) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190542357) (lf 109960827592776) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403915789) (lf 8264952085320225423400) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 6493947543058389352456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 6272631660065350516762) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073885339) (lf 1144039659006836836) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030833297) (lf 9150548940839411433544) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025195735) (lf 84671790792716) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358985967) (lf 10738073632) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10625756950164884652056) (lf 1080959577745129518) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9150449853405299277976) (lf 1071955127001006092) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1892455) (lf 1152998479011381260) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8707655929791062081578) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 9445795908718429044778) (lf 286739)) (node (lf 106113677861009) (lf 1035944472192270420) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341871) (lf 98416223518740) (lf 8523341871) (lf 8523341871)) (node (lf 8121098341) (lf 990873288056143886) (lf 8121098341) (lf 8121098341))) (node (node (lf 7379382255801213173892) (lf 3277151) (lf 122052099637328) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 9297933718055750565916) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925327) (lf 15839158380) (lf 1925327) (lf 1925327)) (node (lf 70926084202577) (lf 8117261028144852451348) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822230220957885309074) (lf 1080949681804935196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189316623) (lf 9150593959243499175976) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287234073) (lf 8781442887394336833544) (lf 53332287234073) (lf 53332287234073)) (node (lf 8120901689) (lf 120956614574106) (lf 8120901689) (lf 8120901689))) (node (node (lf 10478164982626875817996) (lf 954848892573876252) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11363716797751741530132) (lf 9372026976508780085344) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332690051153) (lf 7305649320498383061004) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023611969) (lf 8781641058972081029152) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 1153018270220681264) (lf 2483101701)) (node (lf 15235080355) (lf 1135032460087623780) (lf 15235080355) (lf 15235080355)) (node (lf 11806492703664705503264) (lf 806237802525442080) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16846266603) (lf 1062937480237678606) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907278172292) (lf 3482023) (lf 9445804952201567518828) (lf 774704907278172292)) (node (lf 828759099802173576) (lf 9150611967044938924060) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 62128917192777) (lf 135804584968280) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990128) (lf 9445471637450629873684) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7895918115861830975622) (lf 783720902490964012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1071961176731410602) (lf 8412724198492798189612) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 16846119067) (lf 8707854069482969071624) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 9445723842328297963546) (lf 17114816731) (lf 17114816731))) (node (node (lf 990879889489035404) (lf 1144001176435408926) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1466535) (lf 1112485874110955528) (lf 1466535) (lf 1466535)) (node (lf 70925010214945) (lf 8781415867995595816972) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358969537) (lf 792723699739787300) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 14764703824) (lf 1543577607)) (node (lf 99517413499043) (lf 8264898033328603856920) (lf 99517413499043) (lf 99517413499043)) (node (lf 15302459524) (lf 1112485875990003748) (lf 15302459524) (lf 15302459524)) (node (lf 139104127590573) (lf 11811553294) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 8633913990596238000266) (lf 8855446048566051340318) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916693) (lf 9445363544462503018504) (lf 14295916693) (lf 14295916693)) (node (lf 2056371) (lf 8707754996888236507156) (lf 2056371) (lf 2056371))) (node (node (lf 828750302635278484) (lf 1026930675532202056) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11216124835161333661736) (lf 9150539925943575281722) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1008927827197329564) (lf 6051198665889813790732) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653533) (lf 8117333092335960277024) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076311) (lf 810742500590780460) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120639529) (lf 12013633548) (lf 8120639529) (lf 8120639529)) (node (lf 15772442787) (lf 129751768203276) (lf 15772442787) (lf 15772442787)) (node (lf 9482761497348356702400) (lf 990882084149723172) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9740205152083657170950) (lf 3260743) (lf 140752387571806) (lf 9740205152083657170950)) (node (lf 8412526040113556504708) (lf 9150548914451132366872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789254) (lf 98418102501424) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140203773485287) (lf 1071965570347876366) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83418980840614172431630340) (lf 125353990381668) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 95119232770189) (lf 8855274917277769089064) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 87970057289736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 8117306067439661121562) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043492070650799079562) (lf 1144050654123114616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 132504104607889) (lf 9150611991234194735176) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202833862871) (lf 8707556834106585333772) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824415) (lf 129753110380576) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357631641) (lf 1008908580776837178) (lf 88521357631641) (lf 88521357631641)) (node (lf 11585104751532957909018) (lf 1153057303689166860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6912794663) (lf 1071933684510818316) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 120957688315946) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 120958090969136) (lf 1204357)) (node (lf 7084274890716363292816) (lf 1008923973939626070) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114341567) (lf 16577151002) (lf 17114341567) (lf 17114341567)) (node (lf 8120999977) (lf 792718200033984526) (lf 8120999977) (lf 8120999977))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 1062971565098647632) (lf 7379454317793767399556)) (node (lf 3288670217) (lf 7896107269240841109532) (lf 3288670217) (lf 3288670217)) (node (lf 1925259) (lf 17181892736) (lf 1925259) (lf 1925259)) (node (lf 7584194609) (lf 87970862596116) (lf 7584194609) (lf 7584194609))) (node (node (lf 2080579607) (lf 864777999202385950) (lf 2080579607) (lf 2080579607)) (node (lf 61026049777679) (lf 8855464068462118993960) (lf 61026049777679) (lf 61026049777679)) (node (lf 103971162662587912732344344) (lf 120955406614536) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153058410315284664) (lf 140747824168986) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 1080949682140479516) (lf 86322065875085) (lf 86322065875085)) (node (lf 1098979476296319140) (lf 9150621013826612281444) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 70925010329689) (lf 8191093036038052151308) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889525345) (lf 6494019616045590200356) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 8191345257408394657840) (lf 9463472261)) (node (lf 24741763391523) (lf 1135039057157390448) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115288670369) (lf 1112497970349654048) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943787) (lf 891802890870751246) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997190170861574) (lf 3424633) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 10994520702001000833058) (lf 9372026939125384740892) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14295916691) (lf 630578715562180616) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 7305703368091958116372) (lf 958547) (lf 958547))) (node (node (lf 31337759285257) (lf 1026916381881040942) (lf 31337759285257) (lf 31337759285257)) (node (lf 26941189365801) (lf 9298167914032467279916) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332555767837) (lf 720652908340822028) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 6272631663363885400096) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022421519) (lf 837761899331797032) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023615) (lf 1112518859460280328) (lf 2023615) (lf 2023615)) (node (lf 141302345490593) (lf 792710505600253964) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224751841) (lf 108862657576996) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 17180917840) (lf 4764852231)) (node (lf 95119098552453) (lf 7896017195049270280216) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468229559387750471) (lf 98417297195044) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1135037413930598572) (lf 13288128526) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161191059) (lf 85771571781660) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131661) (lf 7379472340983537303592) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269653364884) (lf 9126920200) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056518695862450) (lf 1071938082557329428) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 1026938372113596502) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 9371954901322555981888) (lf 132503030849705) (lf 132503030849705)) (node (lf 1826911) (lf 666609716570521612) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 7305703374689027883040) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 999903581619609750) (lf 1008900884195442732) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12416622745) (lf 98415686582284) (lf 12416622745) (lf 12416622745)) (node (lf 15906676963) (lf 891789697939456012) (lf 15906676963) (lf 15906676963)) (node (lf 3318163) (lf 8191345250811324891172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499207) (lf 3211601) (lf 108857557385286) (lf 110510650499207)) (node (lf 11342766243) (lf 9150666008041444212760) (lf 11342766243) (lf 11342766243)) (node (lf 5436416071) (lf 1112518862144634928) (lf 5436416071) (lf 5436416071)) (node (lf 140203773255855) (lf 129749620555790) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235091) (lf 138548129915004) (lf 117108257235091) (lf 117108257235091)) (node (lf 130304007577765) (lf 7896107275837910876200) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348809) (lf 7305649318299359805448) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 8117333089037425393690) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 774702708455473176) (lf 1286173) (lf 1286173)) (node (lf 8855301943827497287824) (lf 9372026963314640552008) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 140202699612375) (lf 6272613637970259607564) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 8117459193125526880288) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88521357598865) (lf 1144016569598197818) (lf 88521357598865) (lf 88521357598865)) (node (lf 1126004372998078634) (lf 1466382) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1108016365720846502) (lf 8781641047976964751372) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244303) (lf 140748897910826) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 140749300564016) (lf 1335431)) (node (lf 8265006124671624741008) (lf 1035951069262037088) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819226783) (lf 98416626171930) (lf 12819226783) (lf 12819226783)) (node (lf 7583899689) (lf 990876586591076366) (lf 7583899689) (lf 7583899689))) (node (node (lf 3020136461) (lf 3178861) (lf 1071977664975962200) (lf 3020136461)) (node (lf 97318121824393) (lf 8855337961075482624028) (lf 97318121824393) (lf 97318121824393)) (node (lf 663565) (lf 12013207632) (lf 663565) (lf 663565)) (node (lf 8657969201) (lf 8781370836397368541204) (lf 8657969201) (lf 8657969201))) (node (node (lf 10671562903) (lf 1134993976845107230) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221931) (lf 9150666016837537234984) (lf 131403519221931) (lf 131403519221931)) (node (lf 14967087323) (lf 140746616209416) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 8707755000186771390490) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682645) (lf 783713206245113886) (lf 121506840682645) (lf 121506840682645)) (node (lf 516153) (lf 9372063014101892137072) (lf 516153) (lf 516153)) (node (lf 53332555800657) (lf 6494019602851450667020) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926621089857) (lf 765702102512386084) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 13288210502) (lf 10000375941)) (node (lf 55528357437477) (lf 1144052853481914492) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119024) (lf 990890335050367008) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68727060930605) (lf 1062939679260966926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97317584773257) (lf 3219847) (lf 97317584773257) (lf 97317584773257)) (node (lf 96218878664867) (lf 8264898036627138740254) (lf 96218878664867) (lf 96218878664867)) (node (lf 981902380739747986) (lf 6272523563778688778248) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007267) (lf 9932767252) (lf 2007267) (lf 2007267))) (node (node (lf 84628054252200188107210772) (lf 1026922978950807610) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62125695688745) (lf 8855337970971087274030) (lf 62125695688745) (lf 62125695688745)) (node (lf 139103053766869) (lf 891789696731037708) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227619420) (lf 738678305724858400) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882915343) (lf 1008898685172187176) (lf 52228882915343) (lf 52228882915343)) (node (lf 9076653869361316282518) (lf 806229005090111500) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1153045214564941984) (lf 8707655913298387664908) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303956250849) (lf 122056797306916) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 15972810840) (lf 13355901063)) (node (lf 125905424130181) (lf 8855337958876459368472) (lf 125905424130181) (lf 125905424130181)) (node (lf 113812943986823) (lf 806241101731463210) (lf 113812943986823) (lf 113812943986823)) (node (lf 1648386740367253606) (lf 14898937870) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1220629) (lf 95667176431662) (lf 1220629) (lf 1220629)) (node (lf 59926403964941) (lf 8412499016312405999656) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215052822) (lf 1071931485486956552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131061) (lf 9445723839029763080212) (lf 8121131061) (lf 8121131061))) (node (node (lf 1270046982634954770) (lf 1135030260728823904) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 97318390276241) (lf 9298276011418640646208) (lf 97318390276241) (lf 97318390276241)) (node (lf 69825364418591) (lf 5903651734897633214476) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 8191147090228696973344) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749213) (lf 837765197866680366) (lf 35736342749213) (lf 35736342749213)) (node (lf 16711688377) (lf 1112510063635562508) (lf 16711688377) (lf 16711688377)) (node (lf 134706081079461) (lf 9445624755439914237964) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227913) (lf 9445795905419894161444) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110510650499205) (lf 3342673) (lf 1062958370959065158) (lf 110510650499205)) (node (lf 11745419427) (lf 9371657643955939688476) (lf 11745419427) (lf 11745419427)) (node (lf 4899528713) (lf 974928) (lf 4899528713) (lf 4899528713)) (node (lf 9372026984762365821102) (lf 1062970465587003406) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 1026904287253135384) (lf 99516339658901) (lf 99516339658901)) (node (lf 1062946280693907620) (lf 9150485872852442087464) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106505241) (lf 93467615510536) (lf 48934106505241) (lf 48934106505241)) (node (lf 1040503) (lf 792718202718519322) (lf 1040503) (lf 1040503))) (node (node (lf 15944730714125) (lf 1080947483117223960) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482931) (lf 9150593983432754987092) (lf 1482931) (lf 1482931)) (node (lf 9371954918371161194702) (lf 720652912099065868) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841393) (lf 9445624766435030515744) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123705863954577) (lf 1135012668878323776) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592315) (lf 135804450734094) (lf 4362592315) (lf 4362592315)) (node (lf 8121016421) (lf 9445732841830971326476) (lf 8121016421) (lf 8121016421)) (node (lf 3178773) (lf 8781541985277836836906) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 8707854088174666743850) (lf 286725)) (node (lf 106113677893777) (lf 1080973871396290632) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341791) (lf 1112477078823108628) (lf 4228341791) (lf 4228341791)) (node (lf 8121016393) (lf 9932275726) (lf 8121016393) (lf 8121016393))) (node (node (lf 110512261177481) (lf 3227993) (lf 8707863110767084290118) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 8855193845887406506012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 16577691740) (lf 13490512009) (lf 13490512009)) (node (lf 8657969263) (lf 6272586620770541846548) (lf 8657969263) (lf 8657969263))) (node (node (lf 117110136348821) (lf 1008892087766876188) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 8855401018067335692328) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 96766150443016) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023639) (lf 108861986488346) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521677) (lf 837755302262030364) (lf 51129505521677) (lf 51129505521677)) (node (lf 31339638464533) (lf 8855473106447699329120) (lf 31339638464533) (lf 31339638464533)) (node (lf 9371950412022486253726) (lf 9445453618654073847820) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 1153009474127724576) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1089541) (lf 3309863) (lf 96762929479728) (lf 1089541)) (node (lf 11476967587) (lf 1035953268285292644) (lf 11476967587) (lf 11476967587)) (node (lf 11806208975238511067168) (lf 1071955127940530202) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13282196226605524254760) (lf 891800691847462926) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 702640716170477700) (lf 3285391) (lf 8781650099156684619868) (lf 702640716170477700)) (node (lf 828759099802173604) (lf 8855446047466539712540) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040714439) (lf 130853897093200) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363505) (lf 8117306064141126238228) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546503) (lf 1026913083346157608) (lf 10671546503) (lf 10671546503)) (node (lf 855780697969082534) (lf 8855220876281263800364) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16846151899) (lf 1062924286098604040) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 8191345245313766752282) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084564) (lf 1080950781652107294) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1515671) (lf 806234502379896840) (lf 1515671) (lf 1515671)) (node (lf 70925010280529) (lf 8117333081340843999244) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304359002337) (lf 9445498667844487168036) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1351813) (lf 3473717) (lf 130855172161606) (lf 1351813)) (node (lf 95119098552483) (lf 6198817661073102192664) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369674885) (lf 1112519960582537248) (lf 15369674885) (lf 15369674885)) (node (lf 139104396091621) (lf 990885382684229646) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96767761850504) (lf 3539325) (lf 96767761850504) (lf 96767761850504)) (node (lf 6862972516324592599178) (lf 8855337962174994251806) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544200349672429731860) (lf 8190984947447971807240) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023603) (lf 140747421515796) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349897) (lf 1135012668542779456) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446953) (lf 8855337977568157040698) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218653) (lf 1071933684510212108) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 93469226123296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606352326811) (lf 1134999474738790440) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543145) (lf 806237801183264780) (lf 4362543145) (lf 4362543145)) (node (lf 15369789603) (lf 9395961868) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506747171569856) (lf 8191246171619522560036) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9740205143286557491204) (lf 3162439) (lf 140752253354076) (lf 9740205143286557491204)) (node (lf 8412526040113757855906) (lf 8412670144302153367576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865450695) (lf 1112519961253625898) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132507192058031) (lf 990900775847247886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 116557897359444) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390292645) (lf 7379535391378320605224) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568553951382) (lf 84671522357256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 90170288537626) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194820755) (lf 1117024658312331376) (lf 120407194820755) (lf 120407194820755)) (node (lf 106114751733905) (lf 8855446071655795523656) (lf 106114751733905) (lf 106114751733905)) (node (lf 140202833862875) (lf 693631314334793740) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358887647) (lf 10738139168) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225564) (lf 1116988374764159022) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1531963) (lf 1071933685114978316) (lf 1531963) (lf 1531963)) (node (lf 6913024071) (lf 990868890010189836) (lf 6913024071) (lf 6913024071)) (node (lf 3195149) (lf 108863060230186) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1161947396767268868) (lf 3440925) (lf 108863462883376) (lf 1161947396767268868)) (node (lf 123705863905425) (lf 1080980468466057300) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575611) (lf 1112519959777230868) (lf 12953575611) (lf 12953575611)) (node (lf 7584129097) (lf 1062930883167813646) (lf 7584129097) (lf 7584129097))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 140746079010896) (lf 7379454313395251101828)) (node (lf 3288670245) (lf 8855220867485170778140) (lf 3288670245) (lf 3288670245)) (node (lf 1695883) (lf 16577822828) (lf 1695883) (lf 1695883)) (node (lf 62129856716849) (lf 8707556838504631844884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230218758660702340) (lf 1116978478823964700) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61026184060967) (lf 9298167911833444024360) (lf 61026184060967) (lf 61026184060967)) (node (lf 66526963769369) (lf 108860778528776) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 122056126218266) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88521223397525) (lf 963856091828633628) (lf 88521223397525) (lf 88521223397525)) (node (lf 101716973625493) (lf 9298276029010826690656) (lf 101716973625493) (lf 101716973625493)) (node (lf 70925010329693) (lf 738667310071709708) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590897) (lf 8707863089876363362336) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 990888681219489840) (lf 1409392645)) (node (lf 15235113123) (lf 1080990364070707302) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 1112485875721568288) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726059) (lf 1071944679626637326) (lf 15906726059) (lf 15906726059))) (node (node (lf 148436083138566) (lf 3539315) (lf 148436083138566) (lf 148436083138566)) (node (lf 828759099802157192) (lf 8855473069064303984668) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1513271053890756680) (lf 129754385449048) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140753663541424) (lf 93468420816916) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1253401) (lf 810742500255236140) (lf 1253401) (lf 1253401)) (node (lf 1071961176731410598) (lf 8486511174787770613804) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 9224371956933029675162) (lf 9445732839631948070920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 8707863086577828479002) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 774711504548495400) (lf 1302559) (lf 1302559)) (node (lf 1466519) (lf 12013600776) (lf 1466519) (lf 1466519)) (node (lf 106390194929471084095537184) (lf 9445498654650347634700) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304358904033) (lf 8117360116132747804708) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 14898937936) (lf 2617319431)) (node (lf 125905692565667) (lf 7379472332187444281368) (lf 125905692565667) (lf 125905692565667)) (node (lf 125358554284164) (lf 12013830180) (lf 125358554284164) (lf 125358554284164)) (node (lf 1135039063399416036) (lf 891809487940616206) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 8633913991695749628042) (lf 9150593953745941037086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482325) (lf 666607512983814152) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 1062930883168305172) (lf 1859795) (lf 1859795))) (node (node (lf 828746454143238280) (lf 1080973871060746312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318524526737) (lf 8855446067257749012544) (lf 97318524526737) (lf 97318524526737)) (node (lf 1135030266232520860) (lf 6272559594774731063308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 8707628902695739670560) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 855771900802187414) (lf 864785696119324716) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8120639513) (lf 16577036300) (lf 8120639513) (lf 8120639513)) (node (lf 1053968771944571042) (lf 130851279847436) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3162371) (lf 1062939679261392932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083657170948) (lf 3293511) (lf 130857722298476) (lf 9740205152083657170948)) (node (lf 8412526040113757855876) (lf 8412724187497681911832) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575865442438) (lf 135801497845808) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 140203773485231) (lf 129749620490254) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371454885892) (lf 126453502009446) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130303739125925) (lf 8265006128515753967656) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287348821) (lf 8117288043145546956808) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549845) (lf 8707601877799440515098) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618172539944263818) (lf 1144052853146370172) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8855301943827497320616) (lf 8855473093253559795784) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 123710025162911) (lf 8781343810401557757964) (lf 123710025162911) (lf 123710025162911)) (node (lf 140203773386943) (lf 130852622024736) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357631633) (lf 1080966174814896186) (lf 88521357631633) (lf 88521357631633)) (node (lf 105015911211163) (lf 98417028366350) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526599) (lf 1152998479011446796) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326221) (lf 122057199960106) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 122057602613296) (lf 1335429)) (node (lf 8264866511433774596240) (lf 1080981567977685078) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819325103) (lf 891811142845382682) (lf 12819325103) (lf 12819325103)) (node (lf 6778593321) (lf 10334978062) (lf 6778593321) (lf 6778593321))) (node (node (lf 1155211) (lf 3178857) (lf 1153043558988234832) (lf 1155211)) (node (lf 89462576903014139050622984) (lf 8265042150715703230492) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128657491869834) (lf 108863664291910) (lf 128657491869834) (lf 128657491869834)) (node (lf 70926084186193) (lf 8117288049742616723476) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838675991) (lf 900806796221415454) (lf 5838675991) (lf 5838675991)) (node (lf 91277957943850287122169894) (lf 9150611973642008690728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103972048106303450790821912) (lf 122054918258696) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905708437688) (lf 891797394520850458) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506572230805) (lf 1116978479159509020) (lf 121506572230805) (lf 121506572230805)) (node (lf 1098979476296319124) (lf 9150666049822886068324) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690018337) (lf 8707601870102859120652) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889525313) (lf 93469494558756) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 8707854091473201627184) (lf 10000343173)) (node (lf 29139809902627) (lf 1144046256412147824) (lf 29139809902627) (lf 29139809902627)) (node (lf 141300197695649) (lf 98417028759584) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442795) (lf 90165322481678) (lf 15772442795) (lf 15772442795))) (node (node (lf 88520417976457) (lf 3449251) (lf 88520417976457) (lf 88520417976457)) (node (lf 1342097980676988962) (lf 6862945487022662680606) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 8117360107336654782484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48929945329673) (lf 1080959577409585198) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737416622125) (lf 9371954890327439704108) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725987057693) (lf 738667307118739468) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 6493992592248802672672) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121423) (lf 864783497096069160) (lf 34636831121423) (lf 34636831121423)) (node (lf 1368215) (lf 98415686041612) (lf 1368215) (lf 1368215)) (node (lf 141302345474209) (lf 792710506137124876) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751809) (lf 11006509092) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 14764703832) (lf 10134560903)) (node (lf 125905692598437) (lf 8855301930079440338968) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468220762355195910) (lf 1112510065246175268) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1135039063399366828) (lf 655374) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10403111059) (lf 86871083409438) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416811) (lf 8264916056523206393896) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 74772696383496) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8191345242015231868948) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 1026943869671735392) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783057) (lf 9150666030031676768320) (lf 106114751783057) (lf 106114751783057)) (node (lf 69825498701911) (lf 8117234002149041668108) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606910172) (lf 792721500716531744) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 999903581552459926) (lf 1026915282704957484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16711622837) (lf 135799081926668) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681061) (lf 8117459182130410602508) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 8707854084876131860516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3244369) (lf 990900775847329862) (lf 92919001325703)) (node (lf 11745435815) (lf 9372026936926361485336) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453641) (lf 1112519961656279088) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017742) (lf 130849266401294) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516339626131) (lf 139647641542782) (lf 99516339626131) (lf 99516339626131)) (node (lf 130304007577741) (lf 8412616109902717845544) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 8117306057544056471560) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443416757) (lf 8707628899397204787226) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236565) (lf 783709907710230552) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855301943827363070096) (lf 8265105231896812109908) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122610245099679) (lf 6493974566855176880140) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 8191246169420499304480) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677910169) (lf 1008911879311720512) (lf 106113677910169) (lf 106113677910169)) (node (lf 1126004372998078618) (lf 2023438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108012517094375590) (lf 9445723834631716569100) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260687) (lf 891806190613872682) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 891809489148756016) (lf 1204363)) (node (lf 8265006124671490523280) (lf 1080987065535823968) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325167) (lf 990890334647713818) (lf 17114325167) (lf 17114325167)) (node (lf 8120770601) (lf 1062934181702746126) (lf 8120770601) (lf 8120770601))) (node (node (lf 1206988891270258692) (lf 3244397) (lf 1153042459476590680) (lf 1206988891270258692)) (node (lf 101716705222821) (lf 9150485866255372320796) (lf 101716705222821) (lf 101716705222821)) (node (lf 893021) (lf 120958292295760) (lf 893021) (lf 893021)) (node (lf 7583965233) (lf 6493992585651732906004) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893319) (lf 1144001176099864606) (lf 10268893319) (lf 10268893319)) (node (lf 131403519221927) (lf 9372026945722454507560) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832853203) (lf 891787498379329544) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 1062934181703188506) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 837756401773658142) (lf 121506840682637) (lf 121506840682637)) (node (lf 93696104730989123072213014) (lf 9372081028500401651824) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010313305) (lf 93467883945996) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926620958785) (lf 8117333094534983532580) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 13288276038) (lf 11074117765)) (node (lf 55528894308389) (lf 6198808653873847435288) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119008) (lf 1112510064977739808) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788193594314358828) (lf 1153011673150554126) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 792721505079361672) (lf 3375485) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 102816082665643) (lf 9150341752166807830558) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 9932832788) (lf 2007251) (lf 2007251))) (node (node (lf 88520954929301) (lf 1008911878976176192) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446959) (lf 9150666020136072118318) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510733455517) (lf 76971719639052) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025499227553884) (lf 8117306070738196004896) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 52228882882575) (lf 1026913083681701928) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515577) (lf 1112473779751305228) (lf 1515577) (lf 1515577)) (node (lf 140752589668512) (lf 8781442889593360089100) (lf 140752589668512) (lf 140752589668512)) (node (lf 141303956250817) (lf 129753378816036) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 17180917848) (lf 13356032135)) (node (lf 125906229502117) (lf 9150485864056349065240) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 12013879338) (lf 127008023060679) (lf 127008023060679)) (node (lf 1648379043718676526) (lf 15838576654) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 29138736029715) (lf 98965711314996) (lf 29138736029715) (lf 29138736029715)) (node (lf 26941055082509) (lf 8486285992607378423848) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038389123694614) (lf 81372987424776) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566549) (lf 8781713109969049321492) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421711769747) (lf 1080989264223535204) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030833321) (lf 9372062987713613070400) (lf 132503030833321) (lf 132503030833321)) (node (lf 1576329145255452758) (lf 6051225687487578062860) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023726687) (lf 8707655924293503942688) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342749209) (lf 1008901983707070510) (lf 35736342749209) (lf 35736342749209)) (node (lf 12416524441) (lf 999897532962947084) (lf 12416524441) (lf 12416524441)) (node (lf 15906676901) (lf 76971720179724) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 9445804912619148918820) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 1153030364848652358) (lf 92919001325701)) (node (lf 15503515811) (lf 7379454319987958022172) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 2023504) (lf 5973352521) (lf 5973352521)) (node (lf 9372026984762097385646) (lf 1071977664975962126) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 756690508633669660) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707655931444491223180) (lf 7896161319033439420456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882073) (lf 765686709349597192) (lf 66526426882073) (lf 66526426882073)) (node (lf 974935) (lf 8117360110635189665818) (lf 974935) (lf 974935))) (node (node (lf 51129237069845) (lf 711654512695427100) (lf 51129237069845) (lf 51129237069845)) (node (lf 1532083) (lf 9372026969911710318676) (lf 1532083) (lf 1532083)) (node (lf 8265145767599913156766) (lf 8117288045344570212364) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841377) (lf 990879885126467616) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123708011454623) (lf 1144019868133081152) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 135805524606990) (lf 4362592303) (lf 4362592303)) (node (lf 6913040425) (lf 8781713105571002810380) (lf 6913040425) (lf 6913040425)) (node (lf 3195157) (lf 990885382684606506) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 8781641064469639168042) (lf 155655)) (node (lf 123705863938193) (lf 1117002668415320136) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523341883) (lf 12013699092) (lf 8523341883) (lf 8523341883)) (node (lf 8121016361) (lf 891794094777597966) (lf 8121016361) (lf 8121016361))) (node (node (lf 110512261243017) (lf 3277145) (lf 8781713137456840015942) (lf 110512261243017)) (node (lf 1384489) (lf 9150341751067296202780) (lf 1384489) (lf 1384489)) (node (lf 13490503816) (lf 14899634270) (lf 13490503816) (lf 13490503816)) (node (lf 7584211025) (lf 84672327663636) (lf 7584211025) (lf 7584211025))) (node (node (lf 6641530511650192507012) (lf 1026906486276390940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189349391) (lf 9150548923247225389096) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426865689) (lf 792708306576998408) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131097) (lf 10335420442) (lf 8121131097) (lf 8121131097))) (node (node (lf 51129237020685) (lf 864776900026302492) (lf 51129237020685) (lf 51129237020685)) (node (lf 11363446580124630417428) (lf 9150666047623862812768) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (node (lf 70927023743073) (lf 8191345248612301635616) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 872488965) (lf 3457321) (lf 1062946276331094064) (lf 872488965)) (node (lf 15235063971) (lf 1080989264559079524) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705568816) (lf 806234503990509600) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040960235) (lf 87966836064270) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 3309935) (lf 9445732885811436437596) (lf 774698310208405636)) (node (lf 792726454291169416) (lf 9150593952646429409308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 140754065293392) (lf 16040845519) (lf 16040845519)) (node (lf 141303419347121) (lf 8191093040436098662420) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429708439) (lf 1080956278874701864) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715651750) (lf 8265006130714777223212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967070875) (lf 1071931485487562760) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 8707854079378573721626) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084556) (lf 1116979578671136798) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023609) (lf 806237800914829320) (lf 2023609) (lf 2023609)) (node (lf 53332287299617) (lf 8191120057635816423436) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002305) (lf 96768029491236) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3522869) (lf 140750776959046) (lf 1105927)) (node (lf 99517145063587) (lf 8264852997332330070040) (lf 99517145063587) (lf 99517145063587)) (node (lf 15302557896) (lf 806237802793877540) (lf 15302557896) (lf 15302557896)) (node (lf 132507057823917) (lf 1062942977795899406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 792721505079361672) (lf 3359103) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8633859947400709554314) (lf 9150539910550412492830) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262711230484) (lf 8707493781512778776584) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2056419) (lf 8117459186528457113620) (lf 2056419) (lf 2056419))) (node (node (lf 6789122479188201341064) (lf 1144019867797536832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124826914795126824) (lf 8412670162993851039802) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139103053717661) (lf 1152998479010840588) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 7305676353091263610912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606352326807) (lf 1144006673993547816) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543129) (lf 1112482575844458508) (lf 4362543129) (lf 4362543129)) (node (lf 15772475619) (lf 120955675049996) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506746634698944) (lf 9445624768634053771300) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740205152082650513412) (lf 3211591) (lf 129757271130206) (lf 9740205152082650513412)) (node (lf 8412490009117514285188) (lf 9150539907251877609496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963883583378350214) (lf 12013928496) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 140203907735759) (lf 999907975236206606) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83417800140907063963435012) (lf 117657408987222) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390292621) (lf 7822257249148155150376) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108003719927611542) (lf 8117261021547782684680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 7305649328194964455450) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073901723) (lf 1135039056821846128) (lf 120409073901723) (lf 120409073901723)) (node (lf 132504104607913) (lf 9150593976835685220424) (lf 132504104607913) (lf 132504104607913)) (node (lf 123710025195679) (lf 8117261023746805940236) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358887615) (lf 120957017227296) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225560) (lf 1008905282241953844) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11584834533905444192282) (lf 1112519959240359948) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7449927751) (lf 999876089399148556) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 11409162282) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 11811815472) (lf 1106053)) (node (lf 123708011454617) (lf 1135023663994601556) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 806237802122788890) (lf 12953575599) (lf 12953575599)) (node (lf 7584129065) (lf 1071938082556772366) (lf 7584129065) (lf 7584129065))) (node (node (lf 7379454317793297612932) (lf 3342687) (lf 999920069864292432) (lf 7379454317793297612932)) (node (lf 3825541157) (lf 8264952078723155656732) (lf 3825541157) (lf 3825541157)) (node (lf 1925339) (lf 15972810803) (lf 1925339) (lf 1925339)) (node (lf 8657969261) (lf 8781343814799604269076) (lf 8657969261) (lf 8657969261))) (node (node (lf 7822230220957683957892) (lf 1134992877333479452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61026184060943) (lf 9371954888128416448552) (lf 61026184060943) (lf 61026184060943)) (node (lf 66526426767385) (lf 9127460872) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477940) (lf 129752707727386) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88521223397517) (lf 1008892088102420508) (lf 88521223397517) (lf 88521223397517)) (node (lf 134702322458773) (lf 9372063005305799114848) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690051105) (lf 738667310608580620) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590881) (lf 9445732852826087604256) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 999895880608448560) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1117019161089736806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744817) (lf 12013797408) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040943843) (lf 765702099425329166) (lf 16040943843) (lf 16040943843))) (node (node (lf 148437156880390) (lf 3252619) (lf 148437156880390) (lf 148437156880390)) (node (lf 1400875) (lf 9150620974244193681436) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 999920075568562268) (lf 14430150867) (lf 14430150867)) (node (lf 140753663525040) (lf 8117333085738890510356) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 18143619751945) (lf 1026915282369413164) (lf 18143619751945) (lf 18143619751945)) (node (lf 1071961176664260774) (lf 8855446056262632734764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 666609712007069708) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 9445732849527552720922) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022454287) (lf 783718703803252776) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564839) (lf 98415418146824) (lf 1564839) (lf 1564839)) (node (lf 141302345490653) (lf 96766418878476) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904001) (lf 8707655926492527198244) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 15838576720) (lf 4764803079)) (node (lf 125906229436579) (lf 8855211858086892765208) (lf 125906229436579) (lf 125906229436579)) (node (lf 15302557828) (lf 891811143516471332) (lf 15302557828) (lf 15302557828)) (node (lf 1080994218402152620) (lf 990888681219162126) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 9372026940224896368670) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 738665108095483912) (lf 14832803989) (lf 14832803989)) (node (lf 1859763) (lf 990873288056700948) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635278472) (lf 1117002668079775816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783081) (lf 9150593972437638709312) (lf 106114751783081) (lf 106114751783081)) (node (lf 1135028616763703452) (lf 6493920523659648335884) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345131228) (lf 8781415878990712094752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999887088878043286) (lf 954857688666898476) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953526453) (lf 891811141905858572) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 140746884644876) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1071946878650351652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 84122371432583) (lf 3342663) (lf 140753327095916) (lf 84122371432583)) (node (lf 3154452519) (lf 8855446045267516456984) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 1112510066051481648) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 120952453791758) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980840616371656237060) (lf 131951060148336) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130303739125901) (lf 9150449844055423057960) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882133) (lf 6272631650169745866760) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 6494019610548032061466) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618171440365453450) (lf 702645114417414168) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8855234388183685070992) (lf 9150620998433449492552) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140202833862863) (lf 9445426597056309575692) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106334) (lf 140748226822176) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 106113677910173) (lf 1116994971833925690) (lf 106113677910173) (lf 106113677910173)) (node (lf 138001260044443) (lf 135800692178958) (lf 138001260044443) (lf 138001260044443)) (node (lf 131407143297191) (lf 8191345237617185357836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 129753781469226) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 129754184122416) (lf 1138823)) (node (lf 8265006124671624773784) (lf 1144031962760986710) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 98416626106394) (lf 12819325087) (lf 12819325087)) (node (lf 8121098313) (lf 891797393312530446) (lf 8121098313) (lf 8121098313))) (node (node (lf 1269899) (lf 3228009) (lf 999920069864292440) (lf 1269899)) (node (lf 97318121824421) (lf 8412616103305648078876) (lf 97318121824421) (lf 97318121824421)) (node (lf 761937) (lf 108863664357446) (lf 761937) (lf 761937)) (node (lf 62129722499121) (lf 8191075026037589147668) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838725143) (lf 1026907585788018718) (lf 5838725143) (lf 5838725143)) (node (lf 97318524510375) (lf 8855473075661373751336) (lf 97318524510375) (lf 97318524510375)) (node (lf 103972048137830297584074776) (lf 129751499767816) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140754200477880) (lf 8117459189826991996954) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121506572230797) (lf 1134992877669023772) (lf 121506572230797) (lf 121506572230797)) (node (lf 9002839869819446395028) (lf 9150666050922397696102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010329681) (lf 8781388846397831544844) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889394241) (lf 7305676355290286866468) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 8781641067768174051376) (lf 11074084997)) (node (lf 55528357404707) (lf 1135043455203901560) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197630113) (lf 98417028825120) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846250155) (lf 90165859352590) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316510998665) (lf 3506553) (lf 97316510998665) (lf 97316510998665)) (node (lf 1342104577880981547) (lf 7379454321087469649950) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14430134419) (lf 5682227753418909384712) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8707655917696434176020) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233353) (lf 1026919680415924276) (lf 48930482233353) (lf 48930482233353)) (node (lf 62125695688749) (lf 7379562416274619760686) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725718556701) (lf 792710503452491788) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 90170691190816) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165839) (lf 900812294115098664) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023591) (lf 135799081385996) (lf 2023591) (lf 2023591)) (node (lf 140752589668572) (lf 8117360102938608271372) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224686273) (lf 11006574628) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 14898937944) (lf 11208302727)) (node (lf 99517145063557) (lf 7896107267041817853976) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468229558448218118) (lf 1112518861339328548) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1957999) (lf 720910) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 92368641548328) (lf 14161240211) (lf 14161240211)) (node (lf 24741897609229) (lf 6862972514117985091624) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 990866690986328072) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389599349) (lf 8707854076080038838292) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270031589472165906) (lf 1080987065200279648) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 132504104607919) (lf 9298239982621621616704) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690001951) (lf 8707529812508821061644) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139548161054703836) (lf 792721501253402656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1318945) (lf 1035922481959714860) (lf 1318945) (lf 1318945)) (node (lf 12953526441) (lf 98415686647820) (lf 12953526441) (lf 12953526441)) (node (lf 15369789605) (lf 8707754992490189996044) (lf 15369789605) (lf 15369789605)) (node (lf 3178761) (lf 8781641061171104284708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370119) (lf 3260753) (lf 1153030364848586822) (lf 110511187370119)) (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 5973286983) (lf 655411) (lf 5973286983) (lf 5973286983)) (node (lf 9372026984762366017710) (lf 140746079010830) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525670547) (lf 756688309610414104) (lf 117108525670547) (lf 117108525670547)) (node (lf 130303739076749) (lf 8486403086197690269736) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348761) (lf 8707601867903835865096) (lf 53332287348761) (lf 53332287348761)) (node (lf 9298276040562678857908) (lf 96767358402586) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18143888236557) (lf 900803498022076440) (lf 18143888236557) (lf 18143888236557)) (node (lf 434227) (lf 8412679184486756958292) (lf 434227) (lf 434227)) (node (lf 140202699612319) (lf 87970325725196) (lf 140202699612319) (lf 140202699612319)) (node (lf 2105473) (lf 8707755003485306273824) (lf 2105473) (lf 2105473))) (node (node (lf 123705863954585) (lf 1080969473349779520) (lf 123705863954585) (lf 123705863954585)) (node (lf 1126002723126591642) (lf 12013142030) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1108016365720617126) (lf 8707863078881247084556) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293455) (lf 8117459198623085019178) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 8117459201921619902512) (lf 1335435)) (node (lf 1335331) (lf 1117015862554853472) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 1112510064575086618) (lf 17114325151) (lf 17114325151)) (node (lf 13282196226605658701896) (lf 738678302235164686) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 95117487743109) (lf 3342701) (lf 1153043558988234840) (lf 95117487743109)) (node (lf 97318121808009) (lf 8265105201110486532124) (lf 97318121808009) (lf 97318121808009)) (node (lf 761869) (lf 135804584968272) (lf 761869) (lf 761869)) (node (lf 70926083956785) (lf 90169885884436) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429659287) (lf 774711504212951080) (lf 14429659287) (lf 14429659287)) (node (lf 131404458762415) (lf 9298275998224501112872) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846135515) (lf 891787498916200456) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 990876586591584282) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572181645) (lf 954849992085504030) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515699) (lf 9372081032898448162936) (lf 1515699) (lf 1515699)) (node (lf 53332555800609) (lf 7305676342096147333132) (lf 53332555800609) (lf 53332555800609)) (node (lf 70926084087873) (lf 8191120070829955956772) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1155205) (lf 3375413) (lf 120959567364166) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 6420169582758764707864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231053472) (lf 1062947929088426016) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132507057873069) (lf 11408850958) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87970662154376) (lf 3391869) (lf 87970662154376) (lf 87970662154376)) (node (lf 102815948431523) (lf 9297915704756752678942) (lf 102815948431523) (lf 102815948431523)) (node (lf 64327672078421) (lf 76974940848136) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007219) (lf 120956211920916) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 1026926277485690944) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416605737) (lf 8855446060660679245876) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103053766813) (lf 990868890009583628) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025498824900700) (lf 8191093047033168429088) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 86441664369572614550765582) (lf 1035920282936459304) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362543157) (lf 806232303625043980) (lf 4362543157) (lf 4362543157)) (node (lf 140752589652128) (lf 9445525676248111906828) (lf 140752589652128) (lf 140752589652128)) (node (lf 141303419248833) (lf 140748495257636) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 891803995751907463) (lf 3440961) (lf 122060555403356) (lf 891803995751907463)) (node (lf 125905692565637) (lf 9298059816646293913624) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 98417699848234) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507192090855) (lf 15972810766) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 29139004465171) (lf 102264246198330) (lf 29139004465171) (lf 29139004465171)) (node (lf 59926672416805) (lf 8855220874082240544808) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631495) (lf 8117233999950018412552) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008792731) (lf 1117018061242564708) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766673) (lf 9372081002112122585152) (lf 106114751766673) (lf 106114751766673)) (node (lf 1576312652513853470) (lf 6272586616372495335436) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 115457138711704186634747966) (lf 8781442900588476366880) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293663) (lf 1026916382216585262) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711622825) (lf 1112511163147206668) (lf 16711622825) (lf 16711622825)) (node (lf 16443547813) (lf 999876089399083020) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 96768432144426) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110511187370117) (lf 3359063) (lf 8191345269503022563398) (lf 110511187370117)) (node (lf 11745419399) (lf 8264898035527627112476) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852041) (lf 1466456) (lf 48933703852041) (lf 48933703852041)) (node (lf 9372022478413690945710) (lf 1062971565098647566) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190661) (lf 774704907143184412) (lf 99516071190661) (lf 99516071190661)) (node (lf 1062946280693907596) (lf 8265096200508301541416) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287332425) (lf 8117333079141820743688) (lf 53332287332425) (lf 53332287332425)) (node (lf 2040055) (lf 8191147086930162090010) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 756690508969213980) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466531) (lf 8855446079352376918102) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161194654) (lf 8191075021639542636556) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 999887084515426336) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521223381137) (lf 963880281084444744) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592287) (lf 135805658841102) (lf 4362592287) (lf 4362592287)) (node (lf 8121098343) (lf 9445795892225754628108) (lf 8121098343) (lf 8121098343)) (node (lf 3227925) (lf 1062942977796276266) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p32487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13928a8c701083245423b9c7010ee525b6068802292d70f7c15549698e361bec3bd86590ebd259e1bd80fb07a60e524a3c09701320fc61be83f0928b25ac4b389450ef2251a4b3c7850f2225b24a1c967128625a43ca8964a293132c369495991a2239c27e88f08e2b1bfc38a491b815a246603289138fde22e43eb48ab915607468c981d122922562455c91303f622ac47849139226246c3c88918a33f16c42a643f1882e0fc28cec4130875466e45787daa22f1bfc88b5199864a0a0433a5197892212342c091970af5462604b80992311465e04b8411024e0732583c01f0022005c246811f160d0fae1bc815507d546561bc83ea8e2f1bfc38b491d812e0e941d081cc92231ba457848c987f6100448888471239231e46488c696071bfc581519383a2250a388c6ff07be1c428c8c1bb02ad0826104843ea057081421f4dbf812a40ac6df518f812a0302815c49b2055463625784e6a3170254061518988360c941da81cca30f21a445787f2a2cf02648b3486190c2218c4625185812a02140604843916a210a8c1c6e5089d214e4648852a30309d419283a1054945fe20d83249ad3234c6b488d49ab7025c04a8d7f1ab606ec699517d8132025c89e517b91c223c43c288f4a2f309e42fa5155a2aa0e2a8b9c40f04ea0d3c192514d8dfe1c42389c6ff0e25436e37f90da92af0ac47ef4941883a19e249ec93d12ae25943ce8940927b45348b98799127945ce3cd879d12ad256e375895a91630f5c2098367087521fe458887e908f10648b947d58faa211a1c5c377071545de38087210edd35a60ed88e09a63025c0e780951ab635a469881b711a945d61bd83cf0dde0e52458c8c91161259e4b387910f1a25024b3c9670f362512455c8f30f222382413c8ab104d15c604b8571039d45ce04c809706fa1cb41fc4d5f9ae636940bc8d5ea2e3026404a836105fe026404a801f00220d84323826905f145be42f88b3916a22ca8b6c09906ae459a8b5c72d0ee145a6375875287330dec1cc51678cd20ca28acc099012e0df48ac51658e421d428b1c37b079e0e528b0c64704d1256e322875083a307444ad8791127907463c7879d1289073e0e783b103a1452e20f914aa2bf3a1c0bf8ebea2bb1bbc3a9515b8faa21828acc40d07e1452e04b81272295455e37f86e907aa1c42401c8c1100545564208802a2a717042fa4841918221028a8c72d0ee51b2e36583baa29f1c84369514d92861e7c4ac514b8af20752496c37d0e021cb4369423b925a08ec11c8936925b24bc11e892c87270dec1c9439786f60e5a7d7c099012a007c00882ff04cd3e4e04c80951f263ebc7f182e31b353ebe16b82d91b7525ae4b4896b0efe250a1f4c37907d13e4e04c80951f5e361c16d8f92a2931e5c4b451478e421dc2680c2e305ae3402677c099012a32e467782db19ed0cae008844a86530ca41d7832aa28b18b48a1c099044a0b1a8a0c3dd023e0532142c223050944fe290816a8eb30df41f986c107750e461bd83908eab1d6435c8754a27b0df439383f6a2771c1408f84af09c944e637f86e5221d44de1be83f0a2671bfc8994aff8dda1d5a424c39d1092216a578c6ff15fd1106381827d0b9217ca0a8c6b90d92134a0a4c151074a052221fc441074210fa577caf115da1e0c57751358e961f2c2a4913387be1b9c38a513196a62e2c3cd8b8ea25f0e841d782a897332d545cc877f173544b60cd84cf0a9544ae0ce803f01492cd65938785166944a61ee82aaa24f053c0a6912583324482891c0fd2243025401d80a4a23f053c0e483ba91330f640fa814e8fa71f4c44c40a7812a0bdc01e80a6a23b0f5c155911b875e10ea26dc6fd09b5446601d819f0149445e1ed8716a22b00fc22551118dfe4442889c095007e029a888c3df0e2d19861eb83dd043517de3828661092a12d42b9872b09ca0ec43b942ad84f217da153c2a707460ab2887c3df0e292c1e08d81190afa299e248802294c7298c5338a6b09da29c2581c6e70e1d2c061f0871695ff0f8438a4afd95fa2c1c58584ed16012bf657e8b0309de2bfa57ec4f50a022bf2531ca6114d213bc5314a6189ea1404530510d850217042f9510b8dca1c3a41bc3470fca22ec41b510988f6437a883c095014d441645c8828a20705cc2a75101863619e287fc69321fb0a4c1a350fb85e2029a87cc1af21ef014c05650f585220902879c4b10da543c6015829100cd20be3e9882e9047223441150ef8a461b4a876d0c3056920ae45d882aa1d7012405750e980a6439e18780aea1cb432c40e50e3815e430e861882aa1c3149c24a50df809e019a86ec3090569436e1ef87138dc61c4a86cc01f002a0bbc05350d787ba0a92432c8b910c9435640f88bb0fb121264648848a1a70a7c04650d1905222e43f150cf80a602ba85ec41f0e4242f2866c7e3219722e43f750c9827e0eea863c8b91009431640390c391761fc2860c2410fce208645788209123224c44850bf87f60de415883e8a17b1c042b887a50ee542ee3818279077542e61bc82b107cd096e20c872d07e90926124825b004542de1ee811f09ce42c40a684a300b2021c23450b58402052a859c3d90416053a2fcc5f9172e183c58c45f98bf217f458d4b7784f217ca532c5010a1a13d45328b772163047c27250af80b611b2856c3bf084d091612282530045) (ReplayFast.packedGroup 6 0x17b42e650fb831a43ea2efc5d70bbe1b4a931c7650f8d498609f82a2a4930104924525f80720164242808c919b2094466525d819a056a92dc5e708ad496622b92578cba229c436520b81a205aa8f0c043099e113a8edcd0f239701240564433886602228dbc17b1e0d04f609e81430775447e2528466a1f7034408450b98a3a147c2eb86d2a16f18cc8e291b705910ade18382b6a15b129c251905121d240ea530c1bb2322001c05648c18b62146c2538580917f04d482442a385360a8c1dd48bb8132016492048b98236447a2fbc6670bed22d6360920a915f12bc85b48ad8132469a452c4a723c1225e04a90fa8dfb143453043e786f20f9a26ec6fd09b91c3637c870c8ec31bec3b0475f8df61d7a1c3c377070d0e261bb8388911b0fec8564889880642e2431c37d23b5204e04c881290b3129c8e5485790c6215a407c863101d209645a88249063216441847f990b21fe2006c8bb0019207e45d881e910f230445f485591822152138c88d04e1221645288868fa322bc3e84869915e225a427c8af1109213645788688f9b22e43e6484b9172222235ac8ad0d690e76427839c904b21341ce47cf90960e72138c82504e100363e7800c8fa31f4400647cd8f9a003292ac097039d494e0c780a4a3c71ef488b4969881625a28c2c369230945e63819178a32712dc8c951478e02451a8a9c70322a522c63d788b0a27f025c89f4b018dfe2c02885c6ff2215443e37f910ea21b1c0c88642ad8e060ab20b6c09702d905a604b816882df025c0b74171812e05c2165c09905950b1604c82c48edf1c043b743f986fa0fe21fbc37d07ed1dc6380877087e70df41f942c981320b22166c09905990b1e04c82c682d7025c0b540a9812a02a2055c0950155028e04a80a28e1f1bfc38747758e021dd206cc38101b10e561bd83948beb1c0c2fa45f18e0617c25bbc70316ed17ce38185f2845f0dfc11740a5812a0292858c7052161138e38284e289d71c1427544e58e0a1392274c70509d146ee04c91e28d8b1b148dd48c987fe23228a2c2ed2289446604a9118911722944455251812e008415f816ea49f01642428039234a022c0468449099a13242f085c1216e11aa926c2e52285492e82987090c4949261dd8143071a041a923c045099a177c2275245894a12528fac51f23e9490e3848a30a48300dc1128022a47f12242a548a7911a229a91ec487089545ae05d817318fa31e426a84d9209a146c2bf8f0702f63aec0a08035246115fe04b81c5043215f42bf816d085a129c8b55231817648c2219c433245548ee2539050a47301041335225a44a413a91bd2351b8548ae02a922aa46b12848275233885a0c7c1b95229816a48a2918c215043a02240e481c7086648ae02b83baa38b02648e251c3812a02e48e15225a44a48aa30fc5e70c3d489691287ef812a02e489547ed80a61fb43f18859117221bc3f7845508ae02b426a84d90bce06b48269051245f129c28d85b10af948b6014813500c948ae24c900ea45302540ce80330149489625092248fc321643f05227812a44aa912c4991b85488e23984772091024e78381bb20990246048800f01254886391921f8dd61d4290ec0990c660c6c163521b809e46e2909c1370b3e07a2136c04f24250996136801504c947d628e86d29303069c4c04851873a218c42848079176201a40cd1f510314866010810ca3c718d48f15217a42e35dc6b181791b8d485e90b8177030a3c2a90bcf6702fe3b7a3f2c8bb0fc9485612a82a6a42704dc23c8064a423011422551ff804e47fa12dc37d04b5483e02f8022a39b02648e64b238e561dca58fcb1f161a1e0c59151f1a3e2051a1fac37d082e0fd2906c13700c9482e36386310bea19fa904c9fd13ea1e0c4fc518d8e0a4632903c37d07e9139e38284e6a40b18dc36951c9a396472241ec8591079480e10c821507b210ea900c4af0da547fe1499108a3fb18cc33d51fb8076064c068810ea3f3046c20d81cca3ef006c13348938036098a408c893102147d645287dca3e701a407487fd8fb21f6e45d87fc80db22bc3ed806b80da000403551f1876210e28f6d1ed0a9147be26684c910f9226608d8898a3db133426491e88fff22bc3ff48138c6a1252402c8051172204a8cfc51b233d47ae43d881b90b2206a8f4c49510fb18c431786d29007200c43e51e7812e12528f2c19b0a95478e11682cca3c31db42c051df8eca19ea8eec095007a0bac05551db8e4e0fca8ecc63305d6450a8ebc22504c547561eb843aa3a720e41a351d18282022a8e7c8a5103120a641488b9106947363198494a397146c3b285af0b0147262d8819d0a3616042a5854d0ed61bb43a851c7812e034489f51c58c660b328e1c19d0149470641d8878a37f1c143808584a37b1c14380857aa3770eac36785f2a373009c033480b914a202a8dbc225060546d6352867aa36700e404751b180b2121423451af886210d41dd50a787020dfc0115095a12a166c2d38f86a12b425c2d18f7ea12337bc2cd8de6a11f1f2c33487c49077223441d459d8b3a423c2c8859b214d423e2ce90910b1242522cec5930b4a167484751ad803a004c05551aba1760eec234846b04e612342518023096e13928d4c043099e11228d3c62d0929469601c844aa3470f740a745838b0612242bf51a18916123c2be51938246)) (q (ReplayFast.packedGroup 6 0x40ec1198173004e02743f190c71caa44bc95752cf8842086a95ec23302e6009c04e87e723360a2c95e921aa59b14f495752cb80d2343c6e18027046605cc0998e55013a1f9c8cd80491b864b2c80782f9008a1774225846f052646e2965c049004e0bcc7da829100ce4b262419048a58f01142ee844ea58b033478352c38b8217ca960c307219d4ac618890eaa1a3122c32740699caa370c11981731a1e009c8688fe700d202743f190c7225e4ac2034c13321a23f9c2198fb51a1e370c013823302e640ec0278069201e0a2c04e87e72336019c95ec479209101a681d813308663ed43168069043e487482892b51ca901a681d80691a1d43460998d0f1b86009c1198173257a3ed411090d1201e0a2c04e87eb1076208c41780dd21ba4144313864f0d020d1c1838e54a1a3370c95e8fb50442343c013823302e604cc960862721a24142960cdc3257a3ed411081331a1e009c11981732582414435192c30c9d4b066e192bd1f6a08846878027046605cc868ce550622027486882b4a57747d424a40dd8b9e43d2034d2c108f60a440278027046604cc95d8241047e173c32786a320a2179c22b886710de00343f080dd00d14aee40e87cd019a4aec78352c3813a173c3f5882321e94af60998233008a1774227844b08de412495e8e54a5833aec0cd92aea57f12bc27252bd9a1e009c0b98049013a1f9c8cd91b900ca0a1c09a8265020a3aea95bc62724671a8c3274233859e08cc9198033016a441a919c1331a1e48cc7f3823303323aec014818f1e0e05cc72a80490c5a0b3c1215233a4663ed411982cf05a2403c950c0b9222548ce1198133014e395402480b9201e066475d818f1e0e03340b991f3807a00a42ee844f222a12f42379049052604d48f9423384663952219c0450bba113c3168225254609ac13383d125410dd601b86a301760a7c1b7923306ea0c7421990c9828a432294ec4e1025544be0b981330336064475d8f07019a464494e42339b860b3c09982330c4e4adc7da82d705ba3f9c807831b243a1a8c16480150ca21c9c95192b906e20db405d912f240e4aee0c892aea5731c9c2168437240e06443a952b78c4e0b3c02285dd252a4a8c329864f0d461a84807875305a61c9c7f392b3844a0b2a119c1331b860b3c0b9823325663ed401782d705ba3f9c807862d0176343c02492b10336064475d8f07019a062c1828359063202bc32887f10e8a0034903821f05954ad62f39296a56704cc9579295859e4a6494a4233a0a2370c11992ae915f22bc23552b19b864abe24f904aa55b0c1418892aba28a3f9a954c415240d4a9e133826500361bd44b38088a54b157c445886a82c7058c294852b059608b436952a38bb2194c376844ea54304141ca529f8ca6476e3768752846704cc16781730336064475d8f07005a033494c92951f6a0b5c7f382332076476c94ed04d2537146c25188aca3b7033401681bb2322202440587ff0fea476c01c84852512112409684bd01d14a6663c8c7d0c5a18ac3148fe705ae3ed402292470bba1b4c264844e8467014c16792951f6a08cc34086850ca21d2c829529780a6343c148847b2372115c11bc8650fad08ce2f3922308ae219c436800d0fa608cc11b8620a52b0114949c5dd2523194c2a3844ea51f00ec08740a3807a0bc4051528d807a0bac051528b89660362944c48500b2022a002c00505694a1e3b2857a826704cc72a52858e620fd2099d04f093a04ca941c121024a008a93bd0cb015948d640587f5015943fe0668156826704cc82550ed8fe202b2059d0ed016504ce91a8dc32452343c024819d026606b482787ef201e02b493b87f70fe620ec8cd90ff23ba3ed4015828b00ce018c23791a9117e3aea87fd00f21fe413a099d04f093a04ca940c0b905ce49ec00a80a2a4ff088415a527b85ce4872870c4a721c143f6253904c94a700ac3e687d7103a019c120846f0b9e112a4bec449101b1bc42f0438589824122185c0590045090e066818b060a02bc3f88807001a49740dec21f07ca0b2a0c5c2c70592087c1f287d11012056a099d2351b86412c93d80b9201e25f49148d0f21fa395402491c9209a067404a81d718ee31ec01f80ab048602bc0568409060e0c2c0dd81bd1fce3c1c0c5863305d644fc290920b101a3ed406a80d7092a3aec41284e5209212941de8133070a40ec1c8814d09b2294a121d2351b86067401f80ab209e49ec05c900f24ee25f49148d0f1caa01243fb883b04863ed417590ff9fce0c1c87f42438fe6466c3f8881f00560a2c031806708de46a42258ebb0b9e0384121527ba46a489c6e1497da09e48d46e1819d21fa47248268e5512fa02e480792772452343c0248095007e02ac93f8f070a4205b490583e51d7649ec824527f837602b43f8880702ae03240668ebb099e4784087927d82121bcc12e83d3072549ee0148135056e3f9c31982eb092a3ed4252828b2076018c26c84790fae219422a42b7860e438c15b497d833a0294009913f1e0e06ec4be51c9894e472293cc49d209543f672a904f20a2127487e5225807e029287ed2351b86413c8259229033a343c9128683061e49d43fb883b21fa49de16782df015600f47da52758092439a939c18d241549c636484e6a4df0c4415a526d8446008a935c4370d4a0dca934c857119d499e021844ea4cb) (ReplayFast.packedGroup 6 0x4222bfd0490266001428a8443099a19343a5853b20a61c3c24a8709012e46dc48645158266001463c8c7d089e174c2ec88bf23ea025c2a78f070c9605ec47f4375804e02ec72a903b00a6412401c81331b86001463c8c7d09120dd482884a90bce467c2d884570e9644b42a5886710da21ac8298ebb097a13243ed87d3110a1a14384802d0c460a1c918812d027e1454273916b0afe4b140744375891240ec82480390266001463c8c7d06ea129c82684d908aa21ac4428593255a12f4548844f0a9e05042e985d90e8a042406986d28b27412481d904d09b204cc002854d0a961d343a584c90e1e414c27187090b262e02956c5870b6a1444384905295233aec8248133000a12f4227854b0bb2161c2da870f0732414c384851701c6039454852aba3ea1b4c3158494a54f184454352978c9e194c3a586aca473454c33c51b98a560fbc0b740dd8a36148482684331e0d01c606984ba804f01c46e18e55004e343c96491b91f6a0a4406e923381820a9c4db51b9804e48ca06ecd0f052201248dc87d90fae1f9440f90cb01b948ce9088132a437008413352118bba48428ffd239072901c681d8dc31caa009c687813308f601c480780c123fe0a4c4db87d7054e432c57990ce80e3343c81d847b009204cc9198fb505224ad494b921b20a2178c3eb86270d46432c43290cf08aa0c1433c84a700e148ce0348132a183179c956811188ae461c867410b8222004c08549ff8c5a0ba416348bf8ba6176422191f50a9e22be320849481271774022844f253227fa013c487209204cc2378dc31a1e009c72a8049117e3ed414880670fb21f5c3f2881f219643048288627094a037406082a711ae125424f80ad2096146c290809281bb430482881331a1e1a8c95784a50c4e01240138c7918fa43ac04e80af060a19e42f680dd23c222bc75d8097236d037663c8c7d0bb203748fa8221115a3f9a875cc7918fa0b5c1198fe70ba617648fa88aca183343c0248133000a49d495880af015a403c7f38305013218b417482c70042005411692a321824aba866c5290da543060d68c7918fa44fc8fa8f07092a06ec251904c917f343c0248133004e177445f90510fd6403c14980670fae432c8758af3860a0c1c95549ff859e0b4c496c6531fce14ec45648bf808a04cc2ee844f0092009c95690eb0fe6466c03281351d76133c95748af8c9a20de3a692ba904705ec87f4801a4163c1a3f5c62705e648ca219c1bb015908ce16782d70c9e18b47f34069808a177491e4005826605cc1198069000a063c0ce8199006602d4783904b1d76029c88380cd1f6a0bbc17a80311fce403c110843320760164242808b025a412472a84c1060e03a445f880088673954002813300d202d40538fb50066441c1778fe704420bd480781991d7600c40c78f07019a08cc02983070fa220b415a415b8896112424a85d30bb212c429286d280e3412426c904c800b3954099806900e2121401c84491b8600140de8fb50c5a02640ad84a5259a12520adc13300d200bc119817318fa414414d900f061e0a343448837013901c672a903b1b8604cc00281bd1f6a00bc03480390c5a0264119817302b64144219900f013a1fac3f188232196433c18288af03fe27fc8d284490b9e174c2ec828d0482087c16382cd0c8e430402b807122a619e433b84a7125a413425790492446136457950c18072023c0119179096624b433b49ff9b8604cc00281bd1f6a00bc1198173013a11bc82487ed255d22be6e1813300d2001481d81bd1f6a00bc0ad90510866403c1198173013a1f8c86590cf060a1f9c3ff87eb104600e445791a50892173c25e828d13fe022c120812d0282002c0748eba93ff46942ec85d30072112481d862d0036015c16382cd22a6191c33c8677094e24b482684af2092488c26c89fe915f370c0998069000a06f47da802f02b64144219900f00a608cc0b9809d0fc6432c05681ad219e0c1443287eb107618b404c846f08ae115482485e309b20a343f6904d094e438424a86790cfe06a4340856502824b3c1a54433807218b4174831b01761a8c95182c906e24ae432841bd85da10ca0adcdc3046605cc0ad900f061e027486690ce82b7014c09980050c5a370c0b982e90bce488c22b8867100e127c825819b03223aec78380cd001a06f40ad40059fce001472a48a380724a22450c30908de1a242f3865d1142228c415884d21ba002422b40059b8601a411981730266001481d88af2182403a8f9c74b0c99430624291ab234a3ed42e7802f04420a34860809ca35712142ee91a4915f01a40998c7918fa22bc529c6a3094a189c05d8059007212149448449011a119c0a2813f227646ac3b6831f0cf522be034813318fa0a6e05d80590072121494491a5089202340a085d3053617cc45740059b8608cc0b9800514a6403a1bac2f306e9001618392c10fe21f9441580050139294e0998dc300d202ec5298fb5255e08840178053046605cc0cd81911d763c1c06687cd0fc60272529c03905e6177414f92a7089d22fe41782b480d33954687804900d2063c78381991d760334099823302e600fc95e900f23e63ed41458a531fce0bbc88381ff054e22fc5244a53851601241108a52a5a30f44965c6f507294af605c912f85ea444a034cd0f1b864b2c099806905d2403c1768fb5257a))) (q (q (ReplayFast.packedGroup 6 0x412409892111f6a4b6482684a3092a22b404b892d1fce3c1c3fd8221019a1f3296cc1b70b2a4b5e3f692d583c64b3e8e787f4a53303748d48ebb000a3d8c82481311a1e02fc0a4848312ed4a5602e83ba931306bc056492d8022025c2248f07097a225606680e88fdb06dc05647e3a3523aec0028f63000e012468780390892412425e813101d1009691b80dd000a3d8c6e19211235200bc7da8ebb0302488c3f68989004a02fc3f187fb007202742249049097a04c452080ef010224b23f6c0051ec646a475d818124223ed40179223004a1f8c3eb87fb112a027496982cf25320b74687900f0072469422490490b9e12f42a381310ca203bc11c87ec82b30894172826681bb370c06e8158a1c30c440584b418c4e1f9604b90e081bb1f940028f6301ba05dc0c08f071d76148406892cf24151f960b980dd8942413c23780051ec6121401790491a1e04dc02480650fb21f5c3f290cb013a02b406e9299035e06dc783904d1143025c1ccc4a3092908ce11685cc82b3056481d8dc30942413c237823300a631e463e84cf23c2009c2e985d90fe647d4426854f08aa1d1426a80710da508ce0028f6308de1284827903b004a1f8c01780531d76060404e82cf25320e643f9884d08ae178c2f3905111423f9c5a08fb505ba403c351831b0466194433b82c9094e1d2c8a84b418942413c03480450bba491c112826704d60a841ca48a185a60b5c8078fb50ad317743f5439980a600147b190cf015a0c140d681af036e3c1c8268097227e43840109051058e0c447f341599b8612848278159005f00b40178ebb1f6a08a62ee91e082b3370c0028f630942413c237903b004a1f8c0b98053013a0b3c94a92991f6a0b7416b900f1fce08a40ca8f07035e02b43f887f3100e21340ac845707ca179c164831b20a108a60028dc3207611bc250904f004a1f5c3f18173013a4a547da92d31a1e4124167929900724a8c16b8fe701320b74807805303420e6411487f3109a115422b84d90bce413487090508453148445682cf2546026481d8025112a014c0028f6318f231f486780ad060a06dc16382c9209a0084114822d07de43842fa86d320a2132425d85e7089e15a42e7854911421d2c322823920a61a145a052d385224422012c053000a3d8c8658025219e02b406e8fe7062206bc0db90511e0e413431384a723cd4b3e2428043099e0424087811b07a6053a966c137258b0124032481d825e0192400c26d2091009e0028f6301ba02b40d681af1001009604c8053000a3d8c8658865015a115c0d781b70bce3c1c82690510c664382002ce55259a11bc0998005004e4ad47da8a89201e4ae4687828b004a00fc88a80ab0b9e0b3c1778fe70442090440e90cb25894b3672a8133000a009c95a8fb51512403c95c8d0f0516009402480670fae432c96292c9807e02aa962c133000a009c544900f2572343c02482ef1fce4aee18380aea57300cc05a80a4a56b0bdc01e80aa804b04cc0138005004a00ac05582f71f69492e31392449527122445f4a8981720bd40544a5389b2492a496c23914f9009e0138e54812706ec05840278126009c6e18005026631e463e8039234a174c2ec8a8902822bc449692af00b246942ec85d30072112426491f50da61d148cf854d216208342358467011a12945bb492da0923aec09984492422001481d8053244624b482584d3030e12bc5498a9d09b21c2427a904d20a616cc54a492da076488c099800518f231f426491f50da624b43a2919e8537294c14d4a899b86024c54491a9255d2a266e18ebb15124aba944c30f20a12a26099809324223ed401391a50bb2174c01c84491b86001463c8c7d099247d482492390da61d148cf854d0b6a414c8858709256a0164944808f017607ec80782dd0d362a240bd8f07012e44fc24a9193094a2ddc2354a899562191c54452b5a09a412481d84e309b2488c5b152ad8bc61882937c5b50a99492e2f38452a47318ac918c6290da548760838109236f1bd41c9516b819a05ec8c850c184c6099c2ed839495e706b489f4a918d4e1d2c32848a18fda19443a590530e121a1431247ed8d021a9c925459388ae0c142f186788127370c04992ae8aff0b5c87542338d46189c16782d704663f9c90e831b045248e21bac0bb00721774179829f089e099413386f5003602240a081450729024e72a8027090a40ec824803908de370c002813318f231f41ba900f0fda15fc8b58ebb005a024c7da82dd013a05ec78380970a4222b424a8fe70c4e22848284093805a014c04990c1013a41440bd86271e0e025c29084948aff40ec0299049026612242bf8fb505ba0a34548904d0b2624b426c85b523c2115482985cf10da1a6c38487d30c492a4625390ad20a21fdc187868910760d1a496d03b209241342c984d90b0e16d422a905310d61c244428a910a2115fe0298af32182433c82887f3094e2134826851589b211521bace55004e121481d8053007204cc2378dc3000a31e463e80bb06ea45ac75d91b71f6a15fc82885e708ae219c4158515088624b48758fe70c5a0ba4456853b0ca543ae110926e925b0b3c94c82d712591456099800518f231f42278515117e0b5c04c8fe68aff04cc31386a321d615fa8dbc03905e61774923829f04ca099c1ca83d3003602228b5c03923c2050426788bf003a) (ReplayFast.packedGroup 6 0x33c43e84af209211942cf866b0b0a120c0d6881d1032078a067c0251d76018c687826d1caa032c88a803f08921bc40028f63209604bc0248a5f209a128c04a8aff1e0e149c24a8c7918fa414451e904f0c5a48e47f384af2092052418884650906443452840cb800a3d8c825812f0092297c82684a315fe3c1c2938451005231dc63d846f103a41243ec87df0fba13042cf87db239e221407480ef03c6484c28985190016033c06583bf035a06d426a84dd0e121c1c2c2857d1102220c06e884122b621448288389084e0a2418685e904e12bfe0028f63025e033491a859f2091297e0db858f25ad296e24a8a4d8a5614a44bb4a4185ce441a4bbc5d30bb21b4a404c627100109b6687903b1d7600147b1826d20a216a6027802908f6496c11b881c84db009475d80631a1e40ec1368e550b52445401f84490de200147b1904b009e1f44783809518f231f440484950a5614a436985d310012026012803f0892343c0028f631d7604bc031904b0c4e18c48278aff209205242cf8479148225dc52c8a5f014203142df8a4d0d4a18ec52d45a9800a3d8c825804f0fa23c1c0148025012a11bc40e87d72196219405787ed2396115482681ad09aa149c2be8585092a037482883111fce18b440040dd800a0372136cd0f20763aec0148063209639542d4880904da3ed251ec06324f1205e01282cf05ce3f9c18890eb2186433a136c0051ec6013c23d826d25a520269088801893a413a3e8c0cd0ffd16a668780051ec6013c75d802908de2074136c7d7219621943f6904d094e4b9a031c025007e02540028f6318f231f43e8806304da01642428801222a1124234900f099a13242f185c123ea1b4c24a86370c6218ac3978fe720a2413c34183091caa16a432e8f071152065c3fc816d035a02c22d4c1af0162197445387f684db3aec0028f63004a4124098814904da065c012803f015648946878005018a0bc41ad8fb5052228f2136cebb1a1e00a40028f63004a00fc82481311e0e03341368449097a03a43fd90cb21fa3952136cebb1e0e343c0028f6308de3954073c029009220743eb90cb1311018e3e88025007e3aec04a80051ec631e463e903b00c64124098826d1e0e065c29092250156125405b80e71f6a16a488a84490c86170c26684c9240a0bea2d4c025244a02dc8078083010a0a3451e40e7804a065c9128e5500a602dc807803f01560b3c2908c7918fa491c175880910fa3f9c06b80e7056d09b681d87d11d76395482480cd000a3d8c0988025007e025463c8c7d00a606bc96c80ad209a1fc43f987f50a361f6c42691cf092a078c2c385a920a609b407480311f6a491c40b8449099221f491192e6902f11bc22a84d524b6205c2bd426d89fe13b422a4063804a0014031826d1e0e065c927c0c5244909b668780051ec640ec75d812f0052009401f80cd209209b43ec87db01d212f491dc487089143f60d791ca80c740ec687804f1d7600a4012803f000a3d8c0318f07032e148405582cf05e20b9c7da8fe70442412413687d91056003415c8a8d8192039e1f2816e80c740ec6878ebb1caa033402780051ec604bc01481af21da4bdc0568fb50fe21fcc3ed919b01ce08d403147d1804a3aec0028f6318fa1f4425284a31caa414482681b7209204c42ca8a3f1a1e2004807830f03c64b3c0584a3f80924b62400c03f016e225c88382f5249d1f46012803f1d7600147b1903b0fa23c1c0cb80ab059e200480790491caa04c402992d9209a129c85690510fe21fdc187882b114e20247da90eb1fce0bbc82786830bce1972404c0251caa403c828830f256a477482783290d061aac5464801804a1f447838197244a00fc055903b1d7600147b180b705ce0d346878e551fce04bc027904902924b6451f904d062248ea3e8d03b004a00fc75d80051ec6033482481310fa2403c4048449097a43f43fd80e90002412481d92231caa00144008f62a1fb00147b190cb218e4abc82690ad1ca920260028f6308de39540298801835e4b64056904d0fe6129c42692e68fa33aec4008d0f019a009401f80b7112e441c7da82cf05ce00c47f382211caa00147b18053035e1f44059880906224abc87e9050a1db014c0d7800d21d9200602780051ec600a440080051ec61f5c86589891ca94bde0028f63025e00a40668025007e0bc472a81af015a1fc43f987db001a466c073821f00c60e0c1438262a5eb12148d44025804a3952979c08302114bc637585e0a5df0f4c1ca52ed844a0bb413352eb89e2078a974c4b709cd4b9e92d9050a5cb194c29d8494a5c70654068816ea5c305bc39783f2a5bf034c26f84baa5bb093c01152db84460eea957c1b102ad4a66022852b0a52177c2274dc385e60992012cdc3004a4aba91bd23909291cb620c872d07e548d60d78157125b20140f148178eca41423ffc1af246a055a3f3c01b04d11f8e43e87e481bb1d942df402fa18602c2012c005004a370c7b181811d7603748d44025a46e009481d80dd000a3d8c6e18c7918fa48448d4802f1f6a3aec8248131253200e48d284490ba6176426491f524721b4c3a2892d0fc61ffc3f38817013a0b3c16b82dd0ca23f9c80786a7115a414c25185a9209a06dc0f1492d98fa31e491b80dd253246942ec80390892132491c85d323ea46a475d80051ec6370c012903b005e)) (q (ReplayFast.packedGroup 6 0x2ac0ba8f0700b2025463c8c7d0c720bec1268255004646cc06a869302960f641d183a1064a2cdc59d81db0d562b0443e87e503a502ce29381d2804f40ec9118003004e412c0598fe7004a19ac687803302e62004055402781be3aec72a8053000605cc01387f3109a11540128c7918fa46a482481e909b2414482684a70571037e72a80b31fce014c012866b1a1e00cc0018173012a00147b1817503063c1c8258521014a02ac05b9251201e144c3f9884d08aa037c824802302de04c426c807300de0b0415e904d0fca4a2452840df8192144c3f9884d0fee20ec3f887db004a19ac6878033000605cc0028f6301560bbc82780a5016e403c16781751e0e0adc7da803100a6412409884d9209a1374828830f03d21a0c2248347097a037c07545138cd6343c012800302e600cc0028f63014a02dc80781751e0e014c3f6851320990ade012800302e64772059ce5500a619ac6878025056e3aec3838a3d1f6a088452380b7201e0b4418380b2948f00940018173224128fe05b80a2947b28f478380d1000605cc01292b5209e19ac68784c124f128f60018173004a19ac6878033000a3d8c0bc904b223202ac8d484cf23c2020c12e810a856f395402980250cd6343c019800302e600147b1817503063c1c8258521014a02ac05b82cf201e0c1c96087f110560adc7da822100620acc546800c856f3954029800302e600943358d0f006600147b181832096029405b900f25821fcc426845502ea3c1c29092b5209e0adc1f2816f01ae31e463e92472092136482687e325cd0ade16a82b6917f4b8424a42358c4e19ea06fc23501be0032442c7d72196472a335c061000605cc0128005244a19ac062415b807e056a077c6f301dd19ae82480051ec6009400181731caa012401f80ab05e23ed401588850fb219aa442c025007e000c0b980ab05ea413c1788fb505ce3f9c110802b0ba20b3c40f90f4905b20b441082409107121c88a480185de2002440d0d5048121262e79114905f006408648198b821b4a40bc5250c6e1252404c5250a4625da3ffc27b045d1f7629284948e0f00147b181af1e0e00940c980051ec606b40db920b0a4e4132031c0ab05ea0312001ce55004a018c01d8095000a3d8c63c8c7d000641340db87071a1e41242ca87ff0326034405584c10b7229e43ee903b00b212140119115089209342e286f109961b4c29591b902de08bc20b83b503a51ffe0028f63000641340318e550e0e343c8248595036e009401d81cf0fba40ec02c848525ea445422485b9158629e407e91b3148e44e42878acc8fbb00147b190490b2a06dc02984d90abe223c3e8c7f90fd91c1e0028f63001641220adc0d123f649f405540ef84ba0e4a005c137147d000e72a802500c600ec04a800b02b63c1c0c980d10a4e02ac0018059090a128c2348023222a1704928827d049a08ba001c063001641240028f63004a39540ad8f0701a21304825859f0a4e064c90581ad0006403c01d8c7918fa40ec28987f5239e078c096810909a2132c3f180ee82b7018c001900f004a00ec04a8c7918fa1c1c81d8059090a128c97a846908ce4454224904b0b82137c378849d0da6413c315815a8e0f00147b181af2092018c0128053015a1fc43f987f5100e21348e7815701921304825859f093a0794827842320a6488c92d845720a2178c25386270d421d9433a44c1807646a4267819f25e6446215cc0952352133c8f0851b033e152c2a788bf092a16bc910400b800a3d8c72a8003201e018c0128d0f018a012489091132232064c167904b1e0e06bc24e91cb0ffe413c3f8800b05de20ac2608fe680070094031803b0006064c0688527244a02ac905816f016e0b3c17382f1035a0f946878fe71f6a088415c882f0fee472a001c02500c600ec00180b704e2446493c904e800700147b18f07035e343c02491cb0fe21fcc403919b02ae000c0028f63209219ae241920c8bd312948f445c3861e02c215ac2d50569144e02992c121ce3f9c82884dd8c661f92260c30705690e160cb80a486271fc4403815685130a24074430d8a9a152c37687230da50a26003806481bb033495740cb8622438c87540638512009401f80cb01ba121422491150de2016403184a5019e119a144c025007e032c06e848508924454378805900c6025426984af096611ac220802284e302dc136c2f5220d07a6237925a81bb395481d80531d76009401f80632096032c0028f6318f231f43e88f0701ba445422486f103d2297c826852701de1f9443e86330c4e12cc7f3904f2092167c136900f05aa4b0415b87f507ca473c0b881ad03c509b631385c3016e225c2f040ef9caa40ec0298025007e4144077900f061e433c3f9884d2446496a0f4c0051ec604c482440ef804a02dc44b9107102e3ed206ec0051ec6412c02987d11e0e00941c2809518ee31ec23790490262167c96c904d0a4e03bc24a80dd1012414206ec05324b621ac43791cf110a1fe40f181e90a32433c0d981b507921c24189830f01b903be0028f6300a64b648268c7718f6129c828925b10d621bc8e788850ff2078c0f48519219e42b40d981b507921c2418980dd9092109a067c4af09a5032e13680051ec63aec687812f0052018c8258025007e025463c8c7d1caa012452f904d09462bfc7838527092a032c88a84490de2) (ReplayFast.packedGroup 6 0x348c04987f10fee201c41d916b06923ada691c49b1cd9305624d90929587147428f851b091e305460c91f5045a08cc56182ca983330641a48835219612845db809317bd306624c8c6c982b123c16782cb045a47d463482e117992b16290848f091204ac8fa83bb045a08cc16582cf0886000c5a1849915892d0e02d84689587177c181412b9846126460c409f842e2dec56186fd0a42147c9108437086210d410a848f09121f0433c8701060a0c845a1812b0596027c60a85cd23ea0dec0228269089602141554c1b8082041a60ac2171586123c2448679060a10d421887c10e0204ac04f851f0a3a347c2ef4b45982a306a04fc2cf0f821c0410b8437042a12241819229013e2d1485791af1a3f0ad46454b45891e305c8fa8b450b99305e24883ad00be429a5a2c551042e148428f92210842110c60b8b451a3e1a440014d1f9536347668f8d1d08ee11ec6914d1d9a3e41cc2418d1c9a3f11cc240847d1a3d2d16290851b02662d1260bc521056a04cc5624b4395861f0438085210a3e488421b851d0a36123c2488c1709d60eb4094812323ea08b416585cd0046097c5a14c1795861f0438085510a3a146c247848909ca0eb409491f508d208b422185cc9687027c1814ac3891e12243d587bd0ce92a5654a8ac302aa2d0a60acc21182e305426c859108e22d825bdc217086a148428f92210dfa2dea70ec0cd16f12dee3818b690e2a298a5a2ca9b168a1fdc41d8349204611cc8134b45a10a11cc8678e6c958b3c0470e8ac51e3504ce80b869d02652b161a48025219d2a6e5a28a9b02aa2b125bcc09316eb43148c84b69a38a46ec1bf91f494c719c433287c08dfb085c290851f244210dc10a848f09121d2c29d87490f6a1e9c3db86750e064c145b485ed23ea31fc13dca6304f61bf427b84f116f51bf65bc8503170109ee28386fd09fa2dd2095c4910042006c00a812b04f52dae2508cac8c1b2dac983861b0c1a2c52983cb6b163618545ca4b6b8c2e18743088b1296d3085c29d84370e961d243db848f09121e9c33a867b064210c421a9153042a085c290851f24424c1438185f50d9e0eec983844e95eb2bd45b58b690c262dc25b5c60f0c322daa57acaf915f6182c57a53099b7213646da53078026003c09553058e06147428d848f092213941d68129024647d411682cb00464c0e04f9301808a0c0a842d0851e36024c73452ff835a15f297ec05308ad09c60198270a5f705bc81d816aa5f31d742b052f7832244fa979c4d925cf014c22a52e1807e112296cc62d05954abe02784548ff704bc0ba80cd01d21fec86590fca51300cc05252878eea1dbc1d086b9229949f6293816c84f7008c853827b077549e63918725092949de0f981d28817102c3af5235801e006c1355139a27244cc22652318f921f1c371910ea4471c7c8ca5221881a481a909c71b0ebd48163778727240e44f41d08415228a0e4a8b7c5010e190fd60af83f487ff0ffc3c883c90e1a45bc21451258c4e194287ac7210ee543b628d90e3894e12520c5c0cd0315435659b8002a09f179c82750ad8936372a828d2852389413e31087d310d9413639382ca86330b94112848f0a42147c8a182cb0632481a825c2f10155225e01e88968ee3122c8d0857b083e1dc2824c6270c9940ee20b8862a01f0644290854a9fcf123c2a54d0f8b5e343a7dac03b033e02aa40ec02910393d8e26891489e0f149c75dc193241539560ce8a889b8714840b74d0f894e4a1a63ed2770fad31ee0c681c5241531e632a864f0e4648c263bc2e31fdd2cf68ba82649673126c6e04b37893636ba57fc74b0b6a1534247864c959b1524560c62b0c521334546c4c90da5297e110800c94a31fe443d4a478172449251ec497207d20b624b8d129003033487647e18fc221ea383c4bb12ed19ae3a585488b8b17746e1459f84420902289c84d10e90af624d8002856b1264001407180e221f2013c34701620096865883480070ad4012866b1a1e000c0b98033000a02ac17791dd004e016404a8c7d222a112437885e1057317142e0802308d611a42519192856b19ac6878485004d07a62d7854c81bf002415a400581be11bc3358d0f004e01640128033000605cc04a80051ec631e463e80ab222a112437881e91d7646a4265904b02f23c1c0688023049a171411786d307460ebc13e852b243a22fc23582b7894644ea0f4c0250cd6343c0018173244a395405b900f0066037c2378449222a1bc42e780ab059e3f9c0138095000a3d8c63c8c7d02ea060c783904b0a4213242f4905103d2413c8d58fb5044200c4875828d105907a6012866b1a1e000c0b99225016e0ca48288fe7201e3954183803301be11bc22491150de2009c05580590c721a0c17d82550d5646cc5788adf0c3a2cf2075c4a308d1037e06f8fe70cd6343c0138059004a00cc0018173012a00147b18c7918fa489405584852352445422480b72092412c37884cb201e39542cf8179060e3c1c0688023049a171411786d3075e09ec29588bf1672128c2dc40df9fce00943358d0f000605cc01980051ec63aec0c1904b014a395405b900f060e02ac0ba8f070a42009c04a8485222a037c827924b0c8e414419486891675037e00180051ec63aec0c1904b004a19ac6878033004e121422484c9222a1bc47f38173014a395405b900f060e)))) (q (q (q (ReplayFast.packedGroup 6 0x50409f80d900720514037807f0a3e14ec26689cf0f8a1f04210922122c61a04350802d00de29ac092830500fe1bf4290851d028204fc06c92290a36272c04f84fb0255273e24887010ece2d849158022939701fc37e802d028248a4037851f0a42146c247882314d60c14092908f0d862a5421086810bc2089416582cf025704ac60c8c1517c101be03f802d09220e041be837f0d7e29ac4e58039004601bc03b807500b2112429d8a63158629c24e5c38106f625cc1cf83ad029a00b24b9c19b099e010c08749198092246405748bb937a1864513487786f60e0494743f586420c8c1dd407f80fe2bc4016407f805a0f843a486e70dca1544562819b033a01fa129c2e113a1049619083232191027e5a2807515fd01fe28f8521091e491c223844f002a01fc0a683b1240e471404ec2cb06360c0a016c2530942094c43b833107ea027424785210a3e027c0cd819d0a7e14f401683050646481c923830313a20b2c00a844f0de61b948478421040a2d9c4e7897313960394746402d84a621dc19883f5013a1aec244848f0a42147c04f819b033a147485b825b240e049433f83b1075e03042fa80d911762744016425390ee0cc41fa809d0d76122424785210a3e027c0cd819d02e6147428d89d704a60c1485b825b240e049433f83b1075e03042fa84e500b2121423349d790ee0cc41fa809d091e148428f809f033a14fc29e924706062c644eb90b7058e208c00a918293af0c8419192070596005422786e5211e298c102843513ae2764152860713592d16248924090ef0fd4290809f033a14fc29e8b4510ee10dc18d86a50f8e096c8e28015089d00b60cd85210a36128424d8e6d1e3a3b3484981bb0059298686390cb14c121de001849b093236ea405c80b10ed2d16001809f033a14fc04e86e50dfa2cda41dc47d2039208e12d92210f891bf621b86a50f950fd604e86bf0d6e147c04f853f0a3a25dc562427b8d424492092c3f52442086a04ec09f0a7a208c535809d024a14fc29e819b033a05cc562809d060a147428f82bd04f62ed44bb427b8a42147428f827b177625da13dc51b0a3a147c13d8bdd12ed09ee5bc80cd1aa1097e41d828d0d3a0d1a04ec7050dfe09ec640402d805a0272129cd431aae37dc70e8d6a824b208c535831b013e06742478b6105960c0c129851f0a7e14740928205211e2d142ef4125891e147c04f819b033a208c5b082cb14d60c6c181825304be049410d843506420c1429e81730a3a146c2ef83ad16c61bf4275871504f632b42508bd696c7124485384490a42146c60b8b6308be1c5413d8b6a94e3280c4db8607140d094e4118a6b0636027c0ce848f16c20b2c181853f033629c429e8253008a09a2349c69302652d9e28d813318292d8e5dd8bb917ba38745da425384a6113a5b0c37f045a47d257fc225006e09a2538d163072a0f5484746fd806e147429084910912016445d90a701b2048c37e91f494d729a45b448238a42147c04f853f04b6481c91087c507421c523f4c5ed08d90276411817b10161fa404e4a69891e122452ec7030e0219fa52cc6f5072d13ee27d89d116320b8c7d349d1a02e0b747de44fb9b5e0afe58c8dca8577274c4e884f513b1027e04f85210a36124427d8a5d0576105c15f928303a90aee52e84fb013e2964092c5210a3612445b781d5077204940908b690576008a52ec09f0a42146c247928505960b241bf822d064607541dc91f514b31d24266855089f7148404f848f002a13ec94282ca89f7005404f852109f60c6c82844fb807e296427d8aff2601296628d809f0a42005452c81d507720eb452e91f50b82122428e851f091e12445358679063625dc12f849114d129ae12f86a10d4a29a6534803f00720302534c21d086e44ac1814a5d8e921bc42a84a598836105c8e24a57910e232a27dc6a50d42005404f85210a36123c9429303238a087419186650f6e07541198551075a0ee426691f489e713cc27d8a5714b213d452e4a5789fa13dc5b344fb89e62d8452b850d16c513ce27984fb14d2142453544fb8a1e142c5c044f389e613e427d8a7096df0ecc20d8b68968b0e7c38a46fd8bda42ba04fc6fd0aa2133404f4af58b2212b2306c60d15e92d0e149828d19ed2c6617082df1b112b16247861b8d42193204fc6fd042e148428f9221086e10d410a809f0d42449417782ed152a2da4190861a956f1f544624aad8c0e2ab254dc8531179186e06086a1152a123c32685510a42147c910851d0a362a6c2218977054a1c548d983ad14c601642758601168a185c53e8ab702aa2b9230bc6190c062dba300c6010c2e186c58c4a9b8d422a54060848f0c9a15441528a9b00b2110c8d94a9b891e19342a8851d0a3e148428d897715362b0e561847308ee326a561cc9508fa325a54dc4e3088625dc54d8b44952b123c24483498e061c0433a409f8dfa154410b8437086210d4247848916f6027c34087af0cfe0c1419084cf0aa2085c290851f2442108410a8d1f158a2b0c06091dd1a460b3c15a90170a42146c2478489069220d441c90cb23362ecc8fa83bb0466110c5a18d1d210a2a548678e6d1cfe16447394bb39766315c5fe8ca305261204813c02b1d6f01240334d23891e02ac00a82ca9587146c24792b91586372c60a82cf0596089411691f518ae0b746394c15982a) (ReplayFast.packedGroup 6 0xffe4af81d711d6025c04c884722b2251c89b83f7227a1f1449f891707621b244b0820d0b661b5c47d84e512a613f41ff45038d4e23ac04a80c109261eec3d88653012a007c008809905f2140c774910f04d1140e4b089550922007c00886e90dce09a44a885490a0614c482a5219812e026489b83f707421ae438a51f9879624dc11d91f78db60e228a0c3cf1cd91ed63da83db0e253e5604a801f002209ac6b8801f00220264497826b228131de04a801f00220264497826b05623e5463b8d9ca3e3258431d8feea3bb18ec3ca873ca3ab03ec0d051bb812a02646bb8f6b05b63d128dac85f10b6210c463838b215e1b6c3bb871712bd467669a81af1ab946468c882e305ae3d328c8c095013235cc16c8d80a307025c8fc51419e820b6c7994503a2d6252c04388fb0a1a140c8a0516b8a1213fc8a0c95f2266254289fc50112bd44ae14f8266a2431b8c387440b8cb21e2438f840a9c4f025c04c8e26883b10743ba4faba2423eac4af512189ea1404286895312a223ec08180872281442604a80991f260bf449750ff882a19ea850c01f0022455c8888268a003025404c8ded20020b6c85050c7812a007c008809904d609a41ad82fe907f177413547d58e36100441f88410faa231c42e88c50ec210a42c7873aa18b233c061915b0662109a85bc553215d00be01790ea9213181c4844fcd85ae0b6c7e650af8e3e1d82849c1b71e41423e04b80950a8a069a08ec6a302390e5e1e886f304b20e5a842c6e90e2920ce00f8011106541462ee864e9f931ba47744fab8dd2443a1eac3d507293c760f682070b013ba61ea87149d9b0f543748392906717741334315904a20cc18a4ead8926025404c83d104a20be4180839306ba1bcc377864c9d3b05fc24d90889cdb1bbc1c94e35812a3712713c415226d387670e8e27036239c270ec1bb035e3dfa002c0951b8a026424d800491d323a401147ab87b61eac8ce43d987b208048f84db18e12287a691c28106591da63b481c90b0134768748053230e496a683c3b109c9223e3fc888e99ef065c0554cad84424372651c25b0b0531f609a8c7c992f064c8904c7d890601aa62bd275061e009260cc83d00cd305e18392bb004b00941a3487d90fa43b260ac307068d2ff601e80a483cb0cd40f24bdd82ea43fa1c8c3d307212eee029925a836746b489f405180a206cc0564bb9801e47da5d9c01b088211a232dc47b0bce115c43688a70cb52e0601592d296f7495c22b48a9806e0562418c65d106222a22f8c5c10be12de6019910696df013c23d910916d708dc92d41c181aa07040b54b6986222462226c03908992d9e1e9810302992d8e1119248968b06dc08c4a41806629025a1c0a7040e4ad258cc69d09592bfe17692b28b27014c86588650b2602ba3e8d2f300a61f44437417982f2055a57dc8652196014c97380ad09aa4bfa22bc04f08ad2bde2e985d9158747d42a44a71844a0b12535c0d709751f9e37684d28d67169c23f81370fce12b2335c51b0b5e19aa263c51b1159131626386b30989298e1e1870c94b3016c94a49d787ba051a4e8c49b1bd1273e04181ff0291272e2d284ac93170d948ea489f807e113a086c021002a043244ec041243209aa44dd22d107b1f8425648398d3e12b2417c0492459208e24d8d808fcf1f8403547ad87b210f23d1c3b10742053a3a7c467094616f237ec04f0a291a5e4ca898b09de2632349c00f0fcd18f61af843e8c2f0104086853f804209a227dc035105e0222222c7490e9a41ba191c039089d0c860dd91ca86331504376874e857f15ac3d685bc81d7139c07584e482031be41e68113104903ce08080f30045094e0438486827f1a5c34a901a8267177c095c045089d049630b8afb0bfe2bda08ec2f3224904660248c7d00cd027e76182db1d59027604e8253057d027604e807f1b5d02764e88dba81274c246d8407f85b63f7a037c11b03a901960818a58805b01bc03f802d091e019429d84cd0126111404e83a707b247d43e587c50cc608ca04ec0650126111403f853b099e133404f806f005a147c290848f029a0ee48fa823314c60272049c065099e133429d809f00fe00b408c908f086a05341dc8b610125046603284cd00fe14ec28f852114d202764118b6880cb01942a8819d0249019604f806f00fe00b428e85210a36124439a874b0a7e1d2404e928123ba00fc05582a7089e112416785cf0bc211bc85886c3045a1704049811900ca04cc3498691204a3eac683829115f90466290848f09122da412d867e81271244036c11d0232008a032c323064204f418282a7025a0364011804700ca024c5a1834715fa20e40368d24812718f444d889f219620f41a3828d093238d477480931f91019680b863d025622748cd8065005600a474e412b8932341a04ec06f0e9214fc3a5809f0a3a147c290851b091e122404e844f02560c642ef83b907662a543db80c103aa086204ec7490e96147c290848f09120054022809d0e0604fc5b482c704b646d4181413f86360c8c1819207059504ae2f0822d0b82027609586750cf2096c04e412b8d4a1e8c181867f05960c8c903409f805a147429084912452050409f803901b2027c227844900ee2d14011822d024a1d2c3a485e0824b01fc016851f0a42154437e882304021f2c84786a1216d027e290851d005a)) (q (ReplayFast.packedGroup 6 0x27a1a2c06501ca078449f830112be0cac8be893b07f60f2404b823104a224dc8fb884110ba0d54324895d0f3636fc7308f1308520cf40eb81af06890d56180895f03c224fc03280e50656094486388ea868b24cc8c489168657025404c892503be25743248faf05f90c060728065012a026485082f883c301940f0911712bd07860f080e500ca23ac04a801f0022026417c863d22b209a4108893b1316104c20141e181ca0194475915722b20f3c4af893b087618f420982110805077e1a2879b1b7d077630c895e81cb03944b088eb06c625741ad89250c32257c0d1c06522410396475835b124a0d8c4ae80650926025404c87350c9a18644af9157218e0c02032c8eb07fe019449d884701ca45f40d1835f06c648643e141a3812a026417f40e580ca24ec1ff8095013224bc8ac8e27127e24cc19a80e51b5e01fc80b40e580ca24ec8ac893f125e389c4998335012e026489e8961128e232442389630eee23ac0d1893701ca0efc1b4842712ba216c46389688347019449d809701320fdc35c91370742456400f80110346099c1c941a380ca24ec8be884711d60da47e487c281cb0cc449f884712c610043bb8937077e109c42f8843012e0264492823b23f20e244af86df12c21c9c3d883f9082a0db204fd1811265019647583ff00ca24fc04f80e5125e007c008809903460d941b5835504ce25744999141056247c20d1c8eb07fe019449f809f01ca24bc04a801f0022026404e82671222463a072c0950132039204fc065127e0ffc47580950132027c072c35f05fd027e032893f07fe23ac00f801104d624bc04a8099013a31dc1aa893280cb0ffc3bb88eb012e02541fd8855125e019449b83bf013e039447d81a303ae081c0fd8429120e245c070815503c2358a0d1c937077e0fec3bb80950656077448b90c509fd039604f801f00222154032826b126e24bc1ff877711d6025410681a30656245c07281df0476249404080be83bf025c04a919c81cb025c07281df05b63bb40d78e3a83bf025c04c8e2f035e3b8a072c09701320b8c16b8e47035e3bd204fc065126e0efc00f801110aa09ac49783fb07fe1ddc4758097012a25540ef81d70852216c429809f122e03940ff890702aa0f9c6b182d71dc9039647583ff10aa24bc032895503be0fec49b83bf0eee075c214885f1086007c008826b11f6102c072838b070e1b5436d823b12be443c49240e5926e03944a8842b0476249471a850d2266257a215c01f002209ac04a8d888817216c429885f1086078420583890d620fa41698fcd1f2604d405d8cee8817026416e82e305ae3e4c7ff80bb026a34020f0c85b10a6217c421838b070e1ac416b83e8813f24dc49780950022026400e81f303da23ec483810701c2027c6a841df80ca24dc42a892f07fe1ddc19581df03c2245c0d188fa865724bc04c91911f29068e1df83fb012e495448e85532306046c499814b039a0cd406d841f111a46d44b1406590aa24bc1fd83ff0eee23ac04b800508160cac49283c5067e109c7c9885b10ba214c4638887034625540328917085649542a990af12c6452c20f8953039a13dc58388fa885707cc47d850d10c101964aa83fb084210ac032890703fe23ec766850d12bd01960d6895502e6055410b9223232a0f4c4b1871d00ca25844a887a1227d10ae4aa81df2375068e1fd8777012e025421584ff122e05544838207211e258438e90bf12660d644ae863b23ba14bc39c81a3097e04144a844ff83f615c492a90b712c510ae911895723290cae2058855125e0fec3bb88eb012a13fc4aa832b010a030405f833106a2075c10381fb126610ac483891710b60554429888889ff0f440028fab129613fc285895100ca23ea205c85511d6007c00882671222102c1b4918e88172154008801f04ce2444465892f07f61ddc475895d0686109c42d8853118e233c8c783511266102c85f895792c61c743d2896092230f4400288eb010a02044a588fb0a1e42144af48cf800a25547d5916b1295232e1e483c712be244447d485587fe23ac04a809910aa25741b182fe90ab0ffc475809501320c04863885510c33f244af4855812a026417f835b0c3224923b0c50d11f5140e36f838a87ff1ddc4758493012e02641ff895d0c9a193c89e874b1276140c4af87b50f421ecc49f896312aa0fec43081d70ec2241c4ab88cb119e21548ad9223085205541e3891703e623ea4abc71f07f60264205875f1266195c1a683288ec3075c04b8099227a24ec38f83fb11d607fc0f688fb122e0f1c2ac8761119e456c2144503812e026424983ff0c9a44f449d874b0c9e25743bb88eb0a0624fc4308957120e081c0ff895511f61434002495790c2075c1fd83c9012e0254214885f10b6210c42989571e16358c8ca81870d620e2c49b86191d5a24924abc8eb012a055448b81fb03e6255447d850d1d3a3712430c097012a069c90b89068a07025c04c849307fe193489e893b0c9e23ac04a835f0f721e9c061840392c625544758491012e1234105820503f223ec48389170b0214340aa85591e410ffe3bb88eb0922025424680990d4e1a84061832903ae24cc281895f07fe24ec201893f0422082c0fc87af12aa23ec48b858112c614342ac90568807100c31c80990a622584324892f066a255a298c3c90dae1c7421488610e71) (ReplayFast.packedGroup 6 0x411c02783f907d20c0482384cf258e2e047df43e98602411c1f3804f0fae21941f4925b20e10fa600183510602411c02783e70fae10047b78e6110ca100c1f4906a8807146c2d884a715f510063eb90cb16d641c431383ff1e26262473043ff8fca41ac3f68e6087f33b14916905c87d3145482e43e78602411c23c905c86030c041e4d065078b125c00143c38fc231f21c5d2790ea50d8e31682c686030f0c2678ec520ba04d4014800308fe0c042528e6120e224645b4830f1fe6126c80d82e906c50c061e1830119263244266923907160a1c149829120363efc2ee82f310664b921c5d05d000611fc6498c91099a48e42678ec50716125428f897718fa1f8428d853b20d619342c8868109590f0e1e1889f057a373a1e1d2c71f7e0a440158301192632442ec85d312ee47d43a285490b0e000c240838b249641c43438e61009230621c5c003012a0e1a180d05309924b1c7df83011cc10e1e24d8dce86031204024851d09920a4401580670fae466c8658875015e0c1418086810d0e41c4313924b094a19e400e80110976117422443018a3a132424d84ad1b9e161c180889f0c9615221b1c3011b9d0d5601c84850891059e0b3928486a3125c832432b9ede414c1958ff3067a406c24c906f256a4ae47df8d1b068b0a2c024802b06870bf4033433d81724892195c00306560ce624c906e86570bbc964430186320c047b74319833a4b22180cfb51d8a0124180888510390c060d681af1e2606ce0cb81b285fb1f5c86592ba857f12bc271429588e6496a137c47b24b508ee0db92d683c307d43d6411589fa0454531887f09b50776203871f07d249a43af41b98cfa122c33b41a381a205a209cc05d24d9045e08f814a820719b4339849482033b7c0dd8f6881cb1c7439d40bd8dea040c977409f892212348cb81f50b010276249848d013246641944065892612344758065013e24bc04e80bd12be0394492836506d20d4449f895d0c9e24cc3cd8101056224ec42389630cf645f432c89610c7642aa080c0bd12be027447580e5124a0d9449f836912ba1e6c03280991fe5039604f892f00ca124c04a80990202045c072864f027236b4171900a82730b5c16c8dfe81cb027c08080bd12be0f2c04e833100ca23ac249836b06b224fc49983fd084e216c46380e51276211c8be896312c2194c90986570d51039604e833111d60d64499836b127e0ff408080bd12be0f2c04f8117047624bc213885b118e214c42f826f01ca255437c806501320de4158888909fe209472481b9122d045e080809f0022007c1438267013a24bc03288eb092602640d18fa51c7a4adc3278fdd06b20c444994101813e004400f828704ce02f44af83cb0df2027403288eb0926040495b864f0ca60dac1ac893f12661e743c283fd04de25544b190bd108e45dc8a38917127615ac1d0837912a6045c3e788411cda47e2080c0bd12be0f2c04e809f125e01944758099027225741b58359127e24cc3c8879d0f0a0ff4137896112aa258c85e88470e42245c49d831906f20ac44a88101057e16fc4a9854509de241c0ed8f48820302f44af809d066223ac0eb820d084a23ec080885e8273077405ec09f125e0194249801f0022455c13580bd12ba193c09c89610f6a1b8c389893f07be249411d81a30f1245944b141a3812a02647ed8fa505b6366209cc09f125e02f44ae863b0926193c00f801100ca455c1359111222e249449f823b0f2a3f6a05ec06522ae24dc04e8331013e23ac04a836906d60d64492893f12660f1411d83fd04de068c4b086df07122114420882710ba0a54212806103ae02fa04ec09f00ca124c04e8653017a44844af40bd817a24dc47581e112aa04e48c541e180ca027c497801f002202f413581e10602124c04e864f11d602543ce8783127e258c423916d127624cc15880c3040a0bf2180c0951b7e3f4416e8dec83c302f449b8493013e0274327892f00ca23ac8c58301127e04e44aa879d0a1236fc4a5833f230a249209cc1d707861b6c04a81fb041a081c060891711f6241c030811301c2455409c40bd813e124c04e8653125e01944758095000a455c4af80bd127e462c0728955041a030447d850f09fa141c4a5895312a202142a089250b6e0cfc2b58dbf0f0a258a072c06522ae257c00288eb0a02142427a850d12a2252c4a988fb023e020c5b340bd80ca455c4af800511d60c0421f409d813e23ac04a801f0022039449f81e112be02741358267000a244418080bc813b027c497809501320272180c21104161d844aa42fd920e24dc04b80110132007410581f911f6041c48b80e102aa3a120f0c09f125e019404a801f002202648ab826b0139039604f892f00ca007c00880e512be455c1359109067e444449240e5813e24bc4758097013203943cd879d0f0a25744aa8963231607ec4239167040e245c49d8933120e0ac419a81551ddd039604f892f00ca23ac00b848d013236fc800833f06860cd4492895d1266461413a832912960c9433284f90a0a0ec42348953231a254204fc0e50132025417f806501ca0c044af81e1127e027c4b087911b7e1b5c4758493002218e432682fd12660ce4492918508950bf604c832922ce195c4b184010e36484c52b8738813f078449f830112be0394032809501320cac1a282fd0c9225743cd8dbf067a))) (q (q (ReplayFast.packedGroup 6 0x11041334fab892e36427d2c497093237c27cac4890a9d3e4e2ee83509f1f11bc8d44f85890e46a27b7c4971a553d2601f83849e4312f4970477d87a61df2777c6a71ddd3c4e3a582f30bba1a9c32a4ef589323602777c74b0ca909be027826e99db125c6764ee98d4e2092762c5ab0d1612b25b7c02b05222dba75dc49b1bb12f764038bdc9d5b12648434e9d8bf6167a749c039214d3a1624c84972101398635387fa9c93125c6ea4e3d893e41d2529c47714a509062fd8607048120c6418927e9523122c548493388e624ca71ad27f0bce20c26e7c6c90ea121a608f84e88c4318844348874978b2f1c5e283ba9b7f00dc60c4dad8b46162c6bf4d218d32380268dc17b1e1534061f981708d971b043654b35966a2cc2320c6410a912db60928b7116da181c57c40b3816605ba39ac5a50e6933be82687609927001c648c5ab0b2e3da21c3c51b03360e1a401c48f0a9d04ee401813a98f706ec97c4c77836e43da47dc5e311f52dae209867a863b0c745b54c1986f60dfc1314b798c6644025b5c31f07752d9e0b780d70da52c1e148859e95ff3e1426c8f8e90830acc420903b10b525061bd894095e70c6c8fe4af18b5e498a531c2b31dc51a5634a893e94af1d6c90487850f16287a520c865255d28ee1be837f05992806296849492d306344b4498b80b211aa454c29f1151246e024891a9313008400a810e92d30344924496380b205e23e4c6ff0e021f2208dc21d023608624b0c6e715e1257e3b4817092bb06b410c485b832a216a4abc59510a913b627692ea908b06444224955833615424a9c29316dd25461138022929718dc1634941879e0eea49fc5ab095924ee2d8851b114924de38287010b0524ce2f38620925f0894166477d817a0e543778550828b00dc0a2877c924b103c21d491d81922bca48bc7bf087d24462098774920f125c7ac48fb860a06e2475c5a70b4640b2467c5ef08d9233611385cc8e931d242a441e98a3607a2465c76b0e6523260cf854e918f16646fb489581aa008a446c37b06fe09a2444c5a32065210e2f3884282af1a1c0ab488790b237fa3afc8cd0ebd0a8615082990775215626c8854910b0bac883487f8b324252430c5a70959217e6bf85a71bcd0e0e010826281db0e0c076485d892e348242dc5210a9d21560d8855e908f065c422c52102d9210e184865c90831484971483384c24b72413c013243520962478650902f3d9c0c38e928ff718b4174864e8fd31c0c23647d58c9a123c2a447cf87020df40b747cd8242046c60d477d854202223b4c52b21991d8616592a9058d1cee13592050ca51ce624786528e6b1c2428c471f8916194a36dc6f30725015605d80548d871df43ea42b98d860ae20b1c48f02c5045636d81148a631e44298415b82b6227a38dc5b30ed1180601487fa80ff0b8403f41258c020492016c5b500591b6636c916e8dcb106c93b46df80b64a720f0c41103c119f605b8a408cef12943f446738c5a2bfa119c635046519b638291928cb31b94388463d891619422b8c70508d914e651c89fd0f2228ea287c7cd0fae019a286d1ff04c9142e2909244805f0c440db802e8a1314840c8854c8a0b0c148a244ff827a041a27cc9410ce913de01b912a89eb026440b43998b822dda1c3c5b10a950ce605b8896865702dc5bc430188fe48b2159c195238d0a8e24291a4811711d422b405580aa022c930808c80ab015c02a90c905460242003c00720a500d601a91d082f300dc86941578bce28b2003c38720a6001c0bc846f05663c4c1808d1b067221cc4038497251241940b9819f06563b14066839902ad0ffe2d383c98262078a1ccc2b31e2606bc730433982f211bc1808d1b092e1264832906f065609c482e82c12035001e0bc846f0602346c05b80b520363dbc001849920de001c82e82c18b4e2c620bcc00306720c0468d83990006417405a8f6f0b4e02dc80d82c11632001e1598f130602346c05a8f6f1cc206bc05b901b006602544398871100e432c05680b1000e0c1c18781791fe641c4832862d09b643b40b98a6120d50e661808d1b073248a41e44399a0ba0b041808d1b00663dbc00185a7140216fc944854308910b0682e847d20a50ace159819707910ace73083011a3600cc04a8003092e419429080a5015602dc167901b05820e64838849920de4ad4177924b09ea3efc7f990470fe20884183805310560acc1f2816f0192034400680311d890e661808d1b0066029405b901b25723dbc001868d073212b423e905c8733169c82e42c18602346c0198003092e419405280b7203602ac16785211cc24ae47b7809510e621c441590cb07fe41c418790e721d202c40049047035a06dc86e816d20d63fcc160839887ff21c486583011a3600cc001849720ca029405b901b0156148473092b91ede025427a906f01be3fcc3199245208e014c1ff40df90e2432c439882b060e037c95d44f5812a0bbc9258ff32582411a26dc2ef015512fe078802288f701243f6442b90261b4a214cfb5033e00ec06885211d7647ec0b781090a9e1bbc20b886307a60bac1c940dd82ea0372213c2f70ca5109631982c8881705d444a432b9ede06741958e6086030c0415a906e880325e427e8a1287f3132429c91e886a3010c91e430180060c041a843e9820a09921f3c52718f50c061f483e70602) (ReplayFast.packedGroup 6 0x3b0478680290485409e1459026a08f000c6e49047202a44bc8258002910300ac4408eb6a08f000c8238dc989363722823c0031a2a411c1458fbb014e412a823d0471ed2000c68a9057209b1a74359504b8932419a823c003244e40ee24b905ea0370bdc32744838906415a414c6891051402e33a84f91645108e21180069fff122c32646bb8d9a1aec2694bdda2162c0c9334b9f97ba1fc22b6c56d257d2e768c392e68b1316240dd8c1296b716545cc8b578b2a2e723bdc77b173216545ab477b8f021e243bd8b5a973b1e545cf45958f361e142ca4b578f021de45ab45958f222e721a7c34f07ae2492012c025015d0f262ca83c89fe7133c2144fdd836e246a790c479046f013c37e82372459065629081950a952036151848500b20ae4406480583622efc40280dc995f065c17a92c899071d2c9374c5988e21f42627c18f2571313644f92c90c96153a624c62b091601641aa8be3095e119a450c5271141311e251805908d20e640464c43899e0e1a61fd2cf177d30ee0e292f69033441c00a876084f7148c292848f094e1d94350827b0c9e19d43a38818986f02549708c2fa3de43b2406c2a3101a0d52615c27d0b9217d2609c4d9254a4b9a067c6e7019d2d4e0bf8c128f3f2d4c3cf8b4f0f122e3a3cfc7870f3e2d725a9c79b0f321e045a9417d9b8e35440be8d628b1b163484e858b2119309e3bc89fa97e7295c511458d8b1a165c8444be98b3a427c84585a1212d057631485cc824304840ae80f725152f8e4bb82a297af1c246e24bcf8d32001a5e5c68d21ce15be52884ac8acb15bc2b28494912b17740228266854300dc13383d1054248ac44a4bc18e9609ea5d8c19925712ea688992c9174f066406244b7896e048c06c4a07807a412a4b1c48512c526e61bf837d05ca0b124acc4a100e524a624c80729247430c93f434385160d0a476c3ab073e0aac4764919831e2a221a1c049068523de1bf837b008209a2476c37f06f600f417b826285fb189c876425f88fe00a409a891880e7322c5d88bf300e6126c3e7825f257a2f2a12fc8ed18ba23dc12f8c6700920bf461248f787023132476c25f00920df4339887714760c1405787f323362f040248c2484bf097c43b8ff284bf1f3c12f92bd1fe5097e5d383ab07522ea4192830704be300c85380c111b5097e1838381174a0b4402392bb04be1fda1c0c3ab073e20fc61382f3055501ce5f98bb100e623b41c0887717810e0647687cf070202d45e0438191da1f3c1c092bd17810e0662386cf0d7e0eac1d4839f054a3124192869d060e236c4d789e3061617d462789e108e634743038c5913ca1a848a640739762281c4ac849b07560e7c11882a5090a1b441d684e70d7e1c543e78c670d3a0a341c08073016a020c494892317ae13f447b4381890a1b441d684e70d7e0e7c38a86cf075617d41bf83811382235c4df89b91386008c2fd8077137a25c432384fd22262f5a4acca07090a1b441d684e70d7e0e7c38a86cf075617d43e792bd0176126c5e78bd717c601e404389591d252f8e5f1870915a62fa43538a2d0c0e27025f1ca2f1386179c3018be30d4628c2569c5ff0c3226fa503cbb115a6126c3e792bd140e11f45eb4a078f9e02ec36786bf07560e7c471830b0bea2f3c50185e717c61a8c50285ff0e2a281a569d1a504621f3c1d5839f054a126c633828d0d3a2b4c23e8bd7016a441c5e2c64713812b4e1d583a9073e0eb44db80b515f2191c6078ad305a22f12476c6cf075617749639211184e46ac0428079226617d474988f111da17ec03242d7859e303c16b4c2786fe0dec2ee8268976300fc5d84c25890243c251dc62d147520a686e8309068f20a41a342d7984a312416b8c5a984b0b741698c46984347145e24c1da38212b2608c161034d1f3e3e78bb0981f0dfc1be92d8980f0bac5724bbf82ea0ffa572c3ab07520dfc1be82c5059618cc1964a4588ea207243bc62d177d1f3e24b849915ca322c6418c0b0f9e21dc6038c11189a30bc19883ab07520e7c1d68bf3039a0a940a58c7f035e0a340988a44977f0dfc1be8bbe981700fc17b883e977f0bbc1654877899e21da572cae5177d2fb604a8bec9807025401f90a698030bc46df4bed80660c2a5dfc49919151806073860108de3c82400c22100622002572cae51763126c5e54bad8c4e438a5d1c2f31b7d20fe1bf837b107d2b965728c6704e22e8c5d6847d17612eb62408ba384e22eb45f983ab075a09c401f8095214e017c02382f5259240045d191cb21fa1fb405781ad092e2efc0cb8c21181e146c188924b18492efe1be8381183a3f746574ba3807e025485380470fe61fd48cd91cf103a125c6418173033e065c7ff8c0b1802169c0d781e295cb319c1d583ad17da2efc04a8499187e0bd41388ba3009200fc96490a700be120457280af0fe6125c8cd8c3b033e300c1808c3695cb2e8c8008c2b07560e7c1be83050622310c2b486270d46129461382a90cf20a442308ae505622b4a800c37f06fa0ba496c4dbf853e36fa5dfc49b177d2f0624d8bc09fff04bc09b8c0a9fe7126c5d0430b86fe0e0418547cf832e1f3a43bc19f10ed3f76293817080f70164749407380e601ec85347cf8a421f3a7edc10907a6043a7e8cc790e9a19527e6c29100d53efe09384e4902b2f7440a45c78b8e17ca7d7c2ad0be2)) (q (ReplayFast.packedGroup 6 0x4ba237ec7cf18691b960398ca08c6f025c45f459f8f9244d2144c02905110c36247830c89db1ca424a4385a58243942cf42c188f21bf2074c4771a39035600190ad01d20b0468b80d5016e212c88940d5990e025407482c11a2e0d5426484cd191a322c01c80590546121415c91f50bd241b48d48ec320b213b47b5901701aa4b240cb8e5d1e1e06bc5df92cf0b850356643809501d20b0468b8355099213346468c8b007201641518485057247d42f4906d202e1a3482c80d51fde0c24355847d06522cea06ac2cf190e025407482c11a2e0d5426484cd191a322c01c80590546121415c91f50bd241b434686d323523b0c82c84ed1ed618dc24a84a301be39740db8805061e3c3c0138385032e0fbc14391b924a2211c16691b301aa1b92425c09500720bc440642c1a0b213b47b5847f0b4e04dc42584ad0936372c72e849720c20b0480b86870d3241b40038855123600ac0148fbd1d860bc47da4855835a06dc42c80de858313b47b5884b08fe0b02425d0ad092e41842768f6b08fe04dc43a919b00d60a4c80b88712196212c50381971cba43f4787484b90ea466c7de802b259a3972276c4ed190d18be37884d289db13b401f90ac89db13b468b9229215913b672e84ed01be41642d8851b225a3b0c09a802908fe4b1448d87d7035a432c85691c32392405c93a906c89db42b40748095007e48a48e18d17202e397482c804908fe16445e5906d09da432c95d83211fde3c3c319850a89db11fc11bc871163103a6821849b1b9600fc82c8471092e41840748f6b2452470c68b90171cba013c11b87d7245a3b0c7f984cf1e1e0e1c06f8455837616446094237a452345c02790cb10ca439c05686fd20da06b48e480de81d3125c83090590936372c01f90430b4e08dc25e844f09da21c407490cb109605cc42a8ec10a96153c78686eb01be397422a85af1b9d13b624d8dcb007e08dc25e8449092e418422790590b4e410c23884ad0d02121c58c86870d323c3472e901720da001c06f8111016e225c2d7851b0c5e4bc42a44237a0b2169c821847109da345c52084ad1a2e125c830904320b211c424d8dcb191a322c343848720da46a461b8ec3046e037a276d0590b4e125c830904308e2126c6e58f0d01be146c72e84ed016e405c58c8d1d10e241b486584a7239a4b047f744ed9e1a037c24d8dcb09da41642d3849720c2410c2389225141205cc2d780e9000e1a642564f0da08641642388f0c89db410c82c847109da037c786c7d11cb913b672e9059092e41842678ec30262132426685a7208611c424d8dcb007e11543f990cb109a213c43892fd0a3217fc2564455991a322c87c8f0f070a1f8c05b906d21d2405a074d04320b2125c83085a710e2212c42a887b1036219486584710936372c074845500a6397222ac0950a2a115492d80df09aa13b483681ad21da129c3198e5d0b0a43e439688471e1d3b0624d8dcb1cb700fc91d40e9a086416424b90610b4e21c44258855148203a468b48558a36148406f88551e1d290643a884f233621c443290590b4e410c238813701161464303806a81d3397443890cb10e61f6c82c85a7092e418482184710936372c01f8053015a43e40d68f0f1fe60e140cb8ec3016e05ac09890170192290407480311f7937262908043099e0acc89681f721f5322606881930a4e06b40b54c87892e4182520c053015e0c145e592c120da47647f7411180a61d94253867b0cea0c142f18110925b155c52040ed81ba16640ba812f125901fe03f8fef05a6405a06fc0031b92396c643901501da0b3c06f82b520ce0bdc1778fbb1fda08841468828990f03b400182f5209503b606f80ed00660ad483382710156405488380b51ed20f1482f8fb5032e3b0478681af173e170a06fc00301da322472d83c520be410480a800320ae169c23e8b1910f6206c06f92c91f6a05cc0cb8ec11e1a06bc1ff40dfa082405464382f705d6419c06f8feca083321c19c80eca0771d9c3e34c87800641a47dd904b01da09c480a828d000603b46438c899ed248a481d4c87a08e3b0400180ed04e2405434e8627012a396c643904108e6322419184bd20ae04c4430887110ea432c42792c10e6a3fb400382ef0d42193a644c0ed000602548238c87208211cc72d8271202a1a742e7905710c221e443887d32196189496087091fda001c1778bc12075321e0768c89190e0d5492582a30de212c42e98be323ea0542823c00301da09c480a869d17623da482b847d10c221e443887d32196396c823904100b2121425282a308d2173c956504781da09c480a8bb11ed200cc87c8f0d03264b0426d8fec9a2b00ac145806681db03b472d4849844e120e2f6815c81db000c0768dc883671a9c3a58825190503b60768d1500060ad4833904705ea02e42418f6920a62124760812f01ce246c78681ad092e06cc82f484981da0ad483382f51092000a829c0ed1a2a0ad483382f5000600a476088499f6a40ea076c2b520ce411c68a80c101da00ac0148fbb1d82090e17b8ba881db405468a8049208e090c7f692bb0fe6466c3f8881f0fb6031406082b520ce167c7dd82f70bba4b1c95a8483175212f40b9818f00ce3b047868287019a03b4132459f86860a2c168846f1092167a121d047018200fc0628d15056a419c02482ef0c5a136c5d48173031e) (q (ReplayFast.packedGroup 6 0x16748ac812d12821b2c35b9221072a259c159920b0a4e076c5038047030a13ac2c3863717ea08ec618463797be127c65844eb940e06143808705100a13aa0c2cbcd190a061461844eb9962125c64f4479841e07d434a80ff01e213ac23c4589900a037a275c40d22b224dc43e8139128111e615e869501fe082c1e9840d08f22504365922124a62f3223cc4eb057a02f410781f50d2a1d640a080f101fe080410583d3081a16748ac8139046644dc94684791a7e37946ea8def1ace06ec26c89a088f3358c06f8dc51a7232fc6e084790b1108ce1db838f06f6482c24487310a5220540ed86370da60974141823290fb0f9c43e9271244121f61f38ca2902b122424781db0c6e09fc8a144eb8d2a08040fa840d0e0a13ac4a04805900a205454f855b155120562ac85571541201653c8a770aaa29ea3acc2b312aa1c9c91046b1932e283c2998a208d2b0f4c1ca86b90d6e1af405e837b026513ae8ac80ff01e204e427586c9096a482c910463187a60e540a386f309ed167611182250eb112fe41986da83b703fc25f402f8006076c7a8802f092e404c9138b3683b7076c808408d988e02320edd0d5078a404c0179225032e3bdc88c8eb10006392c0d78815177d04fe3188494805f00bc1e29012805f40440ed8d05005e403409f80df1e423e1475841db805e40340ed859d1c9500be34a813f01be0af46d78003202216440178d051cba00fc808800308fe40646348c670d0e12b443a919b0d6247842278eb1158231f494b82911c311ac6808847f0bba3e9c01582911d6e392a017c003027e037c15e8daf007e404434a80b525ea3d4475888051dee33dc167849901aa46ac177802e8d2b000c34a847d20211a5615e8daf012a31a463386b1201a129443e92e1222a133426485e9191a147c29e85df2592203434a82fa90fb392c358900d090a341415e8daf000604fc06f8095018a0674964849901aa492c17b85211f4e3bdc40ec02b0522249a34ac69500051ac62288e4b0b3a076c2434695991639722cec13f01be000c15e8daf23523ac48088f2118b2341405a8f5083b704fc06f8003057a36bc05a8f51103a392a09fc003057a36bc04a8c6918ce273c8068a4b0b3a16bc2d88007087e3d4480886b12032129c17e8c37119203542438eb1027e1a54041813110e2392c3578a55219643dc87c81db1dee065c52146b18b3a16c47a88003139e403452585af000e3b1443888651776392a2cec2bd1b5e000c4e7900d1496167443e8f5114da1ac480c4a6d857a36bc001809505fa3972525c47120211ac60018e4b2022169c358487d833a4b248cf864b1cb916764e7900d057a36bc01f809518d2319c88a844f099a132443e90190b3a3d4491484868b3b392c15e8daf20224784758911508de000c0eb85a7026203140428083149629b4307859c939f0af46d78003139e319c634851b012a128c24a8e5d0c832b04320889e939f0af46d784a311923ac480880950a3612540018c6918ce16bc2d880071ea204c47618ac105fa4b8444f8c4d179e1ab438489cf221629ca761ce5d0005232628d8095033e47842678c4d0a9623242d79279243d3b0626a85e31315397624c80d49c3b204c1864e1985ee3e9a371c70f22161b8c3264dcf8c4e065c29082f50d4633dc8d68651002a49ec97d4dcb836e170a68bd1510371109618d84248ea31c9c902875087eb0fd48a247298e521dba656c275065918d60228225249a0b944a586350bbe04cc36986f504d5328670e8ee12126386257fcaff1ef52e4631682c8962b1cc43b04b1396223eb41498cf496230a341488d08960f448c9704ad789a2227a54dc6cd0d8e14b2500c02b160d172e11786cd0d8e172c5004a938c062c52274c4e915262c4c2fd8b169527184c3038b9089d318642ff860b1621118e0808e22825319b40118463025213a249ac61913d9172613e85c9045d24c61d1920e8c6f44dc1f980d10a5618da491c30725760b444914927837604621c2c02b070924864049236923f132c2688c788e7f133c8f0819f0bb2174c8fa8c4c8e7b46a426791e1033e2a4c6264737882210ea358c6870b3b2eec289c51309590f260db83c884930924047458d953646521fec73d0d621cfa1fdc0d50e6e41521a0c3fd07f62b5a19bc5530b3a1632199c91f0666248419b892686670d041998934923f24c448f833b12552e663cf85958ef62e642ca8b58805f40647d38f511c9600bc7ef408d80b2121401c88a3011a44ec1cc898a903b014c3f690cb10e211bc3e88599095a126424d80d5103a3714688869d04e24042646c5d32555203601c880c8a1f013c23a850e903b11d403084970932126c82a80d51b8a20741988c8b1fd24b043f9919b204e3edc643c0a7190e4ad2645c03f05de136c8898c87833a031240ec49b1b8a126406a849720aa404440e87ef195e1fcc7b290fd1e11207640e849b1b8920768cd9011007e20747b291c3257a415424e80d4903b11d4027845100c2207475e8f85186b125c82a4a4180560a2c86f408f8072121402c808e92770a4c45fc28d19e106060c281811d7d03b60d880ec90ff0a4c826477b8eb61dea1c0c0450701142e04b850a90ab075c43f453187f614c20adc19302b5212e1688cac90931754424483f808a20fa3e4c52325bd15b60e4893a824f049c2b641238246) (ReplayFast.packedGroup 6 0x104409683d302e6078410781770346052a0bbc3d3017a04b404d836f06ae0784107843f0f7e1ee42998173242e200c7ca867b057603540bb82c9125e0c0a15dd1f301de19420bbc63905fe05da0f0c17300fe10441ab836f013604b405e83d303c210fc15d81a30a66485c2a88fe7247e1d2c73687b7125e19ec17f80d502ef00bc17085550b123c447b681771b9916263418309164915566ce8ef102ee3d12170c2e105aa3672299c173063b02f41e9831c8727425442a85911ef90c7644f80ef25910aee0f083d302950a1624c8f88849705cc3be839124fa11e40be80ab0496008a0f0c17300fe10441d9812d017a0dec10581e107220c740b9877d07222ff40be427d82e6167435841e1825a0dbc03f83b30822082c21881e122ae05040b981a3017a0e4c04f858304fa0aec142849322ba1b2493c84a309cd124e0b989f1141e1ac451b81550a023c7a142c535000e3c2c3c7815513dd09f68ab8a1f14460a142c0852522ba09f4510428581e202f41e984a300be0a121c9c1730346037c0bf90b10d7a1b243a9839313d628244d18a2102aa14dc78543938576156451c89f3142205542808f088577267c4d389ab0a0214cc3c1909c82ff05fc15d89ab0aaa2682166c00701be165c00141e1817a07848f242bb8aae156450b41e187a605cc05e85511cda0dec392851d026501fe1ab836f013604b405e83d308722504107820b03ea080435b8393072a03fc0d1807f044a221416684931fce078203fc3d3013610e44a086b7072a04b40fa82010346083c37f8705041610ec1b780bd0b1232042ff91190aa21d2c5e682ff00fe0aea2ffc141224e07822c4c705062d0d5e04d812d017a0f4c20784391282083c10581f504021adc1ca80ff06ae006c192840f12821adc1ca81a307260dbc442849303c215447f38cef01de4782249c9370dfe1c14402869719550d5e1e9809b081e250435b839507260d5c192447987a603c4318442f931e0cde19b8be886c324341b0800487f7017425288ce86c3240c280890486af026411281da863b4a640b64285897e499a12ec22304cd07865e68b531909061e04190b282fb05f48af81871a3505ee04b80951d7e3c2c0bd8dc6830b242c47f84930ca20614487417f9446284c2ad89a282f30b94538414f9316119c2528440828f1bfc38087c08257126c6f7409b9f920f4c095809b04160dac0a78395028e1bcc041860c829f026c0bc820b07a6053a0bcc0ff0d1d053e041814e824b02f496340b38c122db409286050c3a2c5a051c0a301662a0c2ff8a848167186455640a3950e2ac43018aae813711e405e92c7017a09741ab86f312ce05e405983fb0136078423c80a307a60e54096831d06c229c4142817e87f715444ad851f0a9505fe3aa8007034605fa18bc5830b1105fe06a83fb17ae3fa4784905505b605fc54542858e12001a059c75908f20d5c12786f304ba04ac1e9843701661a5418b40b386ae1bcc4b38179017a09743db85510f5e10dc217875908f2028c1e9839501e20c74095812d029e01dc0598285242e07344a08705126e201431b45f98bf2181430e8a828eb311e41ab86a984c21a3e05e84488bf329f43038a9882f311e41ab83d304c20c7412e80bd02f213de22480770eb110b625d87330da505e63df820f0f5a104c1d783d308f2053c0bc83d30de60e5407880bd258e1a5425f86a922a61234249867e86af02f41ab80ff089d0dbe380841312810d5e1e9814d07a60e5435b825d06c211e427b8223128210b40a5425d863a11e4095836f0bf2097445d809a863b026c09583570d1e0c7430c860714590c7656989c0813704ac04d83570d1e0c74274468f881e1c0c1408940863b026c1ab812b07a60dec18e89c31462180c517431d8e060c74886460996da04945cb86091635026e09689ef0d1e026c4ec48158b8208cc23085f48137026c15889e48d972a745438609155d026e365809b13291d66107814e813704b423c86cb0d1e29c4051809b1b391a3e09585f908f2092c12e82f306c2019430684e9172a1a3c11981db00ee118402f468f87a603543478007086e052a365c5f912ce1bcc514412b88f202f412c812a8d2b12140a7463b94fa184c54e4631872a1af406c45f98b9e13ae23c80bd025509f63bc8006816702cc0b4423384fa08ca274c4e90bf22e545498b9288f30e441e98478825b0f4c096839108f31b6c11dc0bd24cd08ce14181da82cf0b9c055412d881a0f4c1bd8479087208cc096816707e61b0411d84ea8b3b14dc29a8a0889d745641e9840d02ce0fcc35c83950b3a076a18bc3610d4a17c428641858c7603520b3c3d3081a11e421c859d05ca059c36583171295059e1e9840d08f210e4119812d03a6103423c87ad09d6059c3df83d3017a167421c823305ca18c4095825922b216bc0a78a3f030a1a5403b81da8d2b1bfc3818125150a2ab455844eb87a6103423c84390b3a0b943188233025a45641bd81db047748ac44c4167817a4b1c05e840d08f20f4c21c8233025a059c11d87010dfe16741728631071e1eb43ab87c106ae49340e9848b237908ee91f91bd03a508ce1e9896701f61ae4379814711520fca096c12d07a610342ce915904760fcc89b86b904660e5211dc12d07a6103423c84390b3a456417283170c62252c1199220825b0f4c20684790872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c4768c5318d603fc43b8c5f025a1a040bd85cf1402208407891d282f7347c31c807300f601dc35188ed18a631ac07f86a1073e1afc8a683ab055604b443b802b18be31ac1d583a917ee03c4192834315b618445704155912e0bc407dc369183102463c8800680ef01dc0bd86e5093201dc0bd86e50d9e0eac03d8bed0bea1afc1cf8c6b016e1a94600914d0bc2314c2e88a2513aa28a41ae8607026501de03d8bed0d02055403b863900e63254078817700a6009203bc077016a061203cc28d004901de0199113030e01e412a80770892024458380fb030b1f3c00140fb8d7e1b4491484d280ef444c0c3807904aa0eac1d48331180e0c9460186e506f6110c03b84fb09321b9407880fb193630244ba81310df901e6601911500f206120c3cc03008e1b94198837f06fa0bec8e28305004a12641468c5280f701ec0aac92917ed01ee3408155030e062403d830712b208ec0f08c94847705540c3818900f60eac1d48331055e0c94183823380b212843728e930546191c495407b82aa061c0c4892901e2317c04c823300f63252119c68103c3014c012817703b506264948bd2830f0554340818700e604b40788bf7052606220c3c1550d02061a0aac17b03b6055437241db89421b920c4c0490049061e1d583a9073e0dfc1d6837d09422e845da804905260094182830718410616022888c82f718e4351807318d505de31c807306fe0dec143828d18a600dc8b0826282ab12645e94133938626fc2fd89bc81f748a407d412d80e62eba07fc293051a2e9207dc49d193903c61bf837d060a47145fb830718bd03be2ec892081cb15cc59140a3943e28843bc8a22813f3d6c1648f588137387c1888f4280ff104c3b94065806e019203ec499206901d6290851d01b1019614c825c80bf32f41488d86800b026c1e9805f075e10e4107820b00ca00141cb839104ae02f42274005817a09cc13b80ff01e23f24011800511d223c428088e480cb0f4c04d805f017a0dec03286ef1cda45d407f80f1075e10e40fa822308761e9c105820f076e01d452c807d01be160c27383870d924b1c3ab407d8aa621a40bf407591d2008c04f88f511aa156406f406580ca0f4c04d805f075e10e410081f50416083c21d812d017a154403a86e91d9a1eac3de8395034601f4051827d00fd028e11183af04fe02740ed407f80fe3c2c0aa899b13320cec4d2407f936627b419d89da80fb026c017407587a6026c02f83af0872082c096807500fa27c41e9809b00be0ebc21c820b025a27bc03283d30136017c1d78439041604b44d983d30136017c1d784390416083c09689eb025a026c1e9805f075e10ec21c81d7041607d429b899d0eee140429988b7112216b42ac83d30136017c1d7843b0872082c09689f30f5e24d203ec07507a6026c02f83af0872083c032843b0eee07d4105807d0a6e1b7438e80e5118622f446288b310a6203c03f83950de603bc07d80a31576184c56440fb81360f4c02f83af087207d410589a681df10141f540a38a661b641cd919502aa266203fc1d701b606240aa8999134614cc4d3407d87a6026c02f83af0872082c1078a2107a6026c02f83af087207d410589a900ca0f4c04d805f075e10e410589c5025a026c1e9805f075e10e410581f50402083c05e855100fa068c249407d81360f4c02f83af0872082c1ca86f31456184c51b407587a6026c02f83af0872082c05e8a0f07a6026c02f83af0872080410780bd0aa2082c504806507a6026c02f83af08761ddc21c820103ea04b405e853500ea2b1c5a5840502aa1c748ca8f0b10ae068c46283950daa039203ac0650a6a0f4c04d805f075e10ec3bb843903ea083c1db812d017a0dec36b80750796184c303807d01ca00bc461828d052622cc7dc8d130e1a48ac01b8141072a05ec35e86f30496299203ec0bd07a624e45a38b490de608cc1ca407595722b9c20281550e3a163407240659f9201941e9809b00be0ebc21c820104160bfa032c3d30136017c1d784390402083c05e86f30db6093c130839501e205047e483610272076c14184870605017e7e4813301f60c7423c81770136017c1e982a5225201f403a808704b2091c03f80650c222434011406580ca008a03fc9010045017e09980fb063a05dc04d805f05c2078417f80830475017e09980fb063a061c05e809b01460aec23c817700fe10441d9836f025a0f4c077818506ae10b403b805f08be0c5a216c3d3097d0d5e486890911f908ee10580c6830b1bcc1bd91530b824b0c230845d0cbe12fc248842c81df0f4c35486da8147061c09980fb063a05dc05e83d309d61bcc36d824f01de09841ca8185014613dc0ed4187817a026c0bb813301f60c741e98e6d22ea15540c38247225201d41b081da830f02f40bb813301f60c741e98e6d22ea026c2aa823b014618340c383571329028e07f824f04b2028c1b081db102a112211dc09b0aaa45d409980fb063a02f43db823b12b61914392854b0ea9162693c915c8aab083c3dc843e863b08048ea40fb81f60c72299c3cb0db10d5e4c9860b13210c0e2fc86ca85ff26444ca861312fd0b861708615254d0b86555861d15010b262c7858b1ea904ce09980fb87a603ec85a42bb841e245a0f0c63b152d04ce096807f082205b40b481a3017a035c29583b306f604cc1c8417780fe) (ReplayFast.packedGroup 6 0x121c06289b68d7f1af429646b7893635e2354c6a90d63125c7b946a99866126c6bc81870d4b12647bb428386120a2c16882828d2f099c13282270dea1b4a34ac0d10086008a347c27922a51a0e34c893e8c7725f48d246378dea458a318c32f1a2118be37892008c3b1dfc3c28a36898318742608f988c3b06b40d78a628983130430e80d11dc5187687b87f51116067c7cd89571f3e126428d84cf189a3e82260d1191f6a075c26080c505ea12647d044ed964613b43b9461588ea2902308c4811631140e513861314610c561468cf8836b014487b90cf036a0c521dfc3bf0a0517f65968b2b0bfa2b52306c4972149182613a86788c0f42042f390a88c073e040978ed08bff02141b282aa8bf30e9c1d9843a86d70dac8154439874e0ecc21c45e18e4e10341f9423b874a08ea2e8c329082a19ca2d6c48f0ee1061e60581868b3b02548d3414f80b2053a2c7c7890b1d0df625a837c85b3129416c42a186f60a822c7c68116ad163634389328aff11f439a457583763b7a232c40d08c915562078b6a8aa30e8c88d454b8936376a29ec70307660edc38083250cfd14de3a28650827f149409f45358072148c8d2862f089114ce04b8521249513ee28d84cd099210aa273c4e51142139a27bc3af0bea13e2275c3ad089512fe22092c304d112861779106893b151c8ed41838df61be45904181893a06040c18dc6893b205c6bb43fd8e4e1d44159915c87130ff455b83888927196432a44918a36153223cc01d0022041a232c3cf08750a0633a82810cf5060e0c18d50885713d42154027836e009a216d1e1225a491c85c44058a3e49e42a743f9970e2e243c88b4c86171c2429c8a370efe27e215cc355099213341518059090a00e424484910a3e0f4c18582b90da50fae23e85a516310f568858b03089d0f4e382870308c90b8617682e087971a8c89243ad90122eb21cdc3cf07ae09a21cbc6ef07290b5616882d487230a2c015827c870f12047e640638076064c0318c9686ff0ebc1d082aa86fb15d47df436f85ea02aa1acc359078a3ee21acc37d00060d6405b836f19e10d661ac8f491dc90d6688c8e9f0fde3cdc1bf835919e10dfe3008e3086fb1fbc79b436f9cba0bd46578fb51dca38c43008e9e86c316ac2d08f6686bb000c1978d11057a37141acc2711cb90d5e1748a911159023601c808c868f1a74348802f068709c406a432f865e30d219dc7e11d6d0cbe24d8dc5007e0cec7b2832f059e3ed467b8ebd1e12180472b432f98fe320424d8dc5093203540c38fb705220cec7b280610686444c7da832f1d7a05240978a49149e0da4153434398fe320424d8dc5093203540c38fb70056120417a82ef005e3fa41a18e568677126c6e287ef033a395c01792c900921a7414982cf004a0c1c7f482ef1cb90cbe34c86910d0e001c06a8bc120b50cae56091f2864f33bc328417b832605ea18ecb7506410c5e0a8889e85bf09d416f82aa86273b7c181c3210376033418942e381d23e42170c62d0ce608942ee80450e750b7e1d0832c85b72ca490a8af885b301742f7846885af179c16ac30910610b2618282ef06c50b1637682998962134a141c347109509f60248eb71226439a0a5c0b704f901b6036814a84ff150c29e854723d909f60d2922484ef13341fc42738086113c3e480ee84c344ec236425d8c4e16e42df8259894e1a848ef42578f4243d2127c3db2299092e2098b2284770ed415542338dd20f520f0c4af01d5076e13b824483131ca48bb8650830f4ad42ee92c71582151c213417b8076136a0aac2f521a104b6494800280f71dec5ad8b5e80ef01dc167815500f604b441f82d6825b04b40aac15500ee01ec1678ae518b90556372807b00ee0b54017412d825a18e40398bd31816314a096c07b00ee0b3c0968639181e01cc63582d118bd04b603d8077059e04b463882d115ca318a096c07b00ee0b3c16c82df15ca316a03dc07b0c7203ee039800280f701ec03b82cf06fe0df4372812d01f6314c16c8c5f058a0d6488940fb859e03ea096c07700f61b9424c8c5305c62f4a07dd2a10f9d01ee03d86e509321b9403b82cf06fe0df40228c1902aa0d4c5e982c505b6317a03dc077059e36fc1c0407781f624a4096807b0d022fdc03b8bd317da300464a8c5302f60b9c62f8185862238d20bdc07b01f624a403b832b17a501de4948bf7025a05ec62f868100f603ec188818518a620c41d4807707560cbc2f38233192906165d181da82f7061403d40fb925204b403d817b17ee2ebc5e980fb18a6061c0c28c5e830f15fc86192b081f724a40bd8bd300f603ec0c2d00103b503ee03d812d12522fdc0bd8bd3030a01dc1d583a918be0cbc18889c9008a03ea0c2c2f303b505ee03d803f02aa24a4629812d12522fdc601804700f60614173817a830b04b4601804700f60dfc1be911306b20b140bdc0cb18bd05de0298294825b01dc4948ca481ff2bbc58f877f0f221e5c5c7407b925231ac03b8ca500f60a1c34083ab07520cb45fb830f004a01240298baf192a2fb41198bd280f724a4078807b01fe0a4c5d740ff80ee01ec07881770d5501ee03d80f1925231aa03dc92900ee1aac03b8ca507560ea403d8c5f065a28ea03dc0770d8a1afc1d583a9073e0abc184832715a22b743238adb0bf61c5457040779a3e18e4039807b00ee)) (q (ReplayFast.packedGroup 6 0x1cc24b80951a3a20c487b8c7721f21be460f8f25075a205c329471d892e06642288bb100f2208c429802e830b125c0cc8451176201e4411805300764b2426d82cf10a63eb47f0902d11d6061428a84ad206e40cc4388b4121961c72429c4971a3a20c487b8c7721f24b0437c8ef31682400a418d0cb10e21d5c82a48238d0e1a7434c9037205a001c62c81112065066624b8451054e208c58983510b9e214c0cc80c522260b3c323883110af1a744e0485388a20d442e784971626208c15392c9059e191c418869d107f121c57c48319f5a34247f082211101208e01d882189b62e9c2504817822204fc3a94815a2ba042a3aaccf50eaa33fa407c87110ea432c8cd90cf25821854182900523b23f52403c59b0b1639c209fc4a7027d201624b8cd68ffb125c7d647e1892e401a3efc497206d102e0278029025e102c52247bf8e020344396895e8f7b05448ae440b8ffa102a1dcc3b9076607348df47b79ada0acc6ac47af8b5616646fd47ad825e38223d5ca5125811e8631391f28efb1df4256478f833e133c626477d94a243e2211c423005d1dc632188828e1b1c3468a475989ba037a3abc47110c11d5602989228e7b227c56b91488e77129c93c86fc8e6b21c425647258c5a0bbc327471da1f23bf237cc6f921491c363f088388dfb129c1a486fba1de125237cc1ad035e3c1c79446e985d2194236ec039053e1a5a195c44306551a9602986a48d2f0bcc96385dd09922b0432987450d2d01e624d80791aed1b462bb84ec8d63014c60b46a586224962171c49b1aed0a2e90b898082031a1c0c2409b985619fa03cc6c500f200fc1368e5c80f33d8414580790136388c24c802f02020352145c4990d8a444c7b0828b05de38ac7ae82e31f010a2e71180d500f21a94017428596ea10ca03cc6c5051600cc36e86b1050a1b4402986c5051600cc05384a100f2241a36ec26d05091b1636280b70137026c67546c5805e3d8436286dd1c4603140808e5c8a2b11c42c885130a290406019862702020bdc94992b48203025417e86e905de2f0467b8f6501be324c080847118251ba602980799e6e3d1416883070d3a01e236ece231eda03a47b246a58d4a1b740c38c4501d230e236ed2c10fe220ac7b6884b1e6d1b6617b88948da3125c71446cf90e621c441590cb21ba002487346cb94c221c2362c4971ecd044631386a102211a967108f4f1e8e11cc68e42cb962a0b2a1fbc3ad113d0a5639883f6851733b404dc499052a208c14a809b05161a9424d84751a662e045b787d71b06219431386a3255e164c2538d7f09b235ea1f2cdad1af90a5614a80d500c200fc14582f506de0f94354c3cb0a8e396a1f2c6a50db2026a14ac09501360a2c35284750f9e125c14286c5187a0bd495b8b81075a1f5c7148f8710ca4bcc7be41038aae4aba045c04f08ea21c443a85930116466c24484a702061c84033828706da1e9c03f409b89320a5404d806100d2208a14ac4990516026c14a8569008a0bc4055817300c21f3c6208e2b050a33dc0cf8edf1d32033418e8f8d0627121c61b42958d4a0a2c04d804505e202ac189849902e60bc402784751f2238ac34385e7052a0a145bd886719ee067c1828311100e3b7c74c8f4d24ba0f940bc431381360184034418b86223d2a04dc6cf05161a9404d8e1f0d96025461487cf05ea4adc1d68f3f0d5200fc1b78173195e0c4c368409b807e013c23a87cf1e861a1c2f3849709322dec79e8f41060a026c65786d105ea0dbc7998edf005205cc316818a8d9f126c6b8458d8622097a045c04f2196219405788fb01150a2e145858d09323d72308c51b1a1d163624d828b1dea1a9402780610c220a54149888310da173c3e9858c8d9712647a046118d4a184414580610f9e12646208f91090e3e0461b91a91d323c847c6428b8c221a94367828b0d96013c23a809517022dbc3eb8f5f10ca0bf47ad85151ead0a2e36786110d4a11d4030849b0c2a0a2c8cd88750dba1ba46c1869d0c4e031c25686f91b0a1a845e089c1242a47ca37cc5a51af51ba61c88d328dbb1a7430880950d4a11d436786150fae2194957919b10ea0a2c03084ad0dba189c17e8c910dd21a845e091f3059e121c16d46e9812a0bf457f46dd8d9e1a9436ccb6f1ed91b3e30886cf0d9630b40c38f348d9f1844352804f00c21b3c063849b1ae217748f08d49029235ec18081351e421f5c4688d7f21960bf46c190e91a651b3e30886a500c201a43e786d101b6025402786d91e7e0bf47a186cf0fae432c8748e1e8db31f3c3688f211e751b562ee86548da31b4417b81871f6a3012368c09518521cf474846cf9e760c0474846118c220a1624b82848d97126c6ba46118c221ade24b849b1af9184624b86cb00c21a9435b803f012a11d43e78c3d1eb218543eb919b2196219443a92af0c221b3c7c3848709d51b3e2ab91cb1c511b2e030849700d23cf235bc6a50d6e125c362cb6f1f151ade24b80611e7a031405346a9892e3cf2352c6a50d6e125c7b986a91e720a4424086cb0d8a00ac04a8caf05fa3b7c7ba89271c491b2e35b86c51ef2389402486a91e7230cc03087cf012a3dc423f84991eee0bd424382910d0e43c488a92e1092e1f7c2e785d90ba63dcc3e9862523ea2b04384849515223dea362c6c508fe3dc2362c6a91e723d4c1458061054e) (ReplayFast.packedGroup 6 0x2e60458c4f1ede022c0c78c4f007e136c05c84970ea902e624b8d088117126404581751c29022e21480b902ea0614228834300f2022c18983851d1a16a4798431388a20d0c03c80b900c201cc0ba800d030a102c7468c23005204bc7ee83128817022c22883850851022e228834300f202e40ba81850116102c2d48f1088173a0c5b78e8e81170d0c2288079017201840398175001a06140458eed1d1a308c0188291168a0c4e1898f2c81170d0c2288079085202e40ba800d030a025417a86a305fa189c1e58bc11d0e00a4097808b1fba1a0c797434388521fbc00640b981720d0c0ba8ce4850b1a1c20540b9801a02e40ba82851e0202e4006817508a201e404a8e1308723bfc17e8f030d0e2eec426887510c23bea21cc7d11df50a16914819d19c62a246744175893205d2136d1eb177d05de3438e8082eb0354214826d001a09c428c817502ee334c2d48e5e82ef003421482f52592114413886a882eb05d406682f504e2025487c80e708720a143f990cb109a21c40bb86831a4e0bf45e08d2c8a3310a417a827104da01cc006818508a20e1428c8e03199a2dbc5c08e0f23362f0443a86831c211466228838505ea09c40c290f90fe6432c8cd884d10e205dc34185190d4e1d2c5e084870ca2303456092e08a3333845c08eaa887343e40d78c3e885302e401740dd8b32037440584ac87ef1a1c2564385912e02dc034426d8172003422880790fde00ba05cc4990171052e5e291128173052c06a8e1508a202e403c800d012a014c68e823701be0bf4788414b81720cc4006814b01aa087e01f92b5258e177417b81870a86151c94886ff0e0210e432a86270f8a1ab20a5c451017201e410f80d508a202e403c8185001a38140a5803f0d3a0254136862d05de136c94885cf05aa397c7188e570bce0a34310875685ab0bf406f426d8d3a38fc06f82fd1cbe38c42f382d4843f43e486588710d3a21841c281851d79052e2cc821f01b902e624c800d01aa48a4198819d259211444419215059e1a7495a8c8b0c8e02e4149883e8173334c34e8cfb117e1ac2006c497001a02e4136818502963bf422880791d6a0e14727426d8932114400687cf00f200fc24b809504da0fdc60f8f271c36014c11b8d1d1e4a3ca41d68111089e3cac25e8f1f0d0616ac384813110ea213c28c43f784da11440068079092e39641c2d0f9035e2e7a136c451001a01e424b81851d163b5c705805321f208dc68e90cb1daa3b64438811104d902e624c80b908a200343e78079092e061404a83851d163c9c6738efd05ea16a47948e1b0ad21df495b43858172114400687cf00f2125c0c2838508520fdc0d28a06885311440348ed68817179c35243858172114400687cf00f200fc24b818508521b641c283f7034a059a1fbc0951a1240d463780ed081616a481984bd07ee40da36cc185092e0034228807908521f3c04a86d901da102c07385a91cf212f473d8bfb07ee39f236cccf51002335a214ccdf1d4a2e0421487d6870b025467f900518c203b420585a9200612f41fb900684db1a0c76d40b9801a0cc40c281a5249d003624c800d092e02e413642c9a06a029c7d6426d816a3ee405380d4843f202c58c40b9801a0d0c017800d016a444c167849701723fac34e828d0d62396205cc0b522260bbc06a400d893200fc00680b904da0352006c4971e16125c1648feb0f1e035424b8e59019a11446898385001a01a47d6400d8052014c96083070fe21fcc12f800d2336087c03382870db23f2a1c2c385005d0b2603987d905920352287c4a7239a18cc16542c9892e0b8472c8b13007e0bbc31692a309b605cc0668095050a0b247d68cf51fa63154014881712a63f5a164c0311a263adc28782c90fad205e25391cd075a205c39c47d9892e1e3e0c28ebe8d231a443439038898300c452f4429a19643e470540a5834a0292142c05305090bae76b827119bd06160c28f8f098107ce159842901a214847da819f223200ec04a9229038207cc0fd81070a9a4bec1759251126246da260c4990982035211bc7ed0b32432c11b44c1830a067c01d863906de4ad403984c10f1e312c39f478f830a18e403984c10fb2190c0cf803b06de3ed42288b6f11061e3c39f8647152a31d23ecc1850c7201cc38ec19f256a44648d484cf23c21cfc041810b074e1b6a321c19f00760dbc5d5873e898306140cf92b508a21c7434e80790c7201cc32184c10fb22fbc39f47d9a582432c43888611f6d190e0c2869d0c7201cc7da82cf0fb2208c16b8fb523c21e3c39f86470c8612241a48bfe9047067c01d84db17e21cfa3ecc185033e0a3434e803b09b618e40398fb5059e014c68e8025060a0c1c3c7873f14d2319238ec18508a248a47c244c1833e4ad401d84db098238ba193c2ef0c5a436419342c9a196087c16490ce830b11cc0c246c5892e39621a8c04f06a230920c2c497030a39621a8c7d9103e28020c2c49901aa125c01d809508a206141b7826d04e2291c0c986c51f2618e4039845106a21c743becce71dd62dbc6738f291dd6307c01583ad05222d14792471da1f21fcc8cd8fb91702344a37cc02b035e0fa61488118830b11440c28199a56a029c17b85dd24224b1c1a8808507d1061624b845103322ec403c8823030a064c38e82ef0c5a1be4475877d1df91be601d92a30c72))) (q (q (ReplayFast.packedGroup 6 0xc140dc823524d61224347917924e61aec22741578c4e014c24d8473000214546f78111094e37d42c985a50e69051e24d8473000211442f3868717761a94436884d1b4a229c43a865d05d218b42568305058e16942d38c2b1bea01e435380bb02ad032601c849b000201445ed80530c7201cc239869d051a03a428a85571be637bc6d28627022202646fa84eb075a169438483eb089e21e44388875097a2c0c3e990cb109e144431190f7219e13542f181ad060a13742b28625010a2c2a028c47300a2032434c81b508e611440a380790fa2037a0a3c61500a2032434c863900e6126c2398001028e06140dac111000d061601c86a317be37ec3a58083086e16d481d8054828f032434c861508a2154c2c884d9030a001a064c61500a21a8c31384510c7201cc029849b08e6000428a80c900f2169c25688710b2604c625380de819300e435180bb140a23bc17e8bdf01060f549218dfa81071d2c3d085b50b51014624d800100a21a1c6e640518c2a0cc4029863900e6126c239800108a2145401c86210a3619f403c85a7095a21cc43c887110ea1f4c8658865109e43dc86790f900a22eec97392fd035a10243db8c8f17ce2f9426a84d70bca17ac09880831c0215fc25e84c3089e173c14781b510a2130435a80c90e321c1a041c6a70b5e2d945378083028d19f602985150072188431c807308e602ec2d8814707aa001c312c5a51b61051e353874b0cd628140a3832a8c43126c239800108a212a46fc8bdf0bce2eec352886d1b4e229c32e82e90c5a22b418292a316c227fa30ac63900e6126c239800108a2185434086870d3a1a645e48dbd000e04443d08db90bb2174c62c845523ea01e40458d608c2b185401780530a2a126c000828d0aae037c17e80991b39185624d80011b9a03a4017460797b218e403985870b2e37b43a587a10b5317642e984431585155e16886b08a87126c0008dc4830b02ec0c245198936145e0008d388a271a1c34e8dbc89c7126c0008d3c89bb129c2c2848f0cfd114e21b85b50322257221cc8590c2206b426a8b9d21ed0a3e147870b0c4910a668e8d42870b11cc2c8851314a50d8e31386a306360ba43fd836307962f043758c2b045a0e12205c74b0b6a20940a38acd0ca10ffe26489770ec61f043e384350e290e1604c831b084a1cec68b43439782001a19ec3011b1d0ce624b8df285b712646fe4103a196219408190f685af000412cc4971a7d02e600080b88483014c238800125e611544338cb7182613040c8891c830b16d43a58a13057e138c28e854882e31bd426941238e8e193205cc4991a85022e0c88c828063189c12c400d892e36da000c00d000211cc0458caf1cb90006239802f001a022c0cb92c9059e00fc00081231cba4ad426d869d1c7e397c16b8e3080030034045819700024ad472e400188a2003405c922900f2022c0cb92c9059e048c0c280311682381400080de80631144091800d017248a403c808b032e4b241678185048200c424c81711cfd00c634e8599095a21cc4388875103e21944278339093239cc71d8e4702621364146803108a63a7428b424188a2003491480790116065c96482cf030a38143ac80019cae1a742cc84ad10ea213c438886510e6207c098851509b2002400084530a2e090471840b9801a022c0cb92250a4202e40628c8305b61a7c00342db801a022c0cb80b9256a114416d92c8817300340458197244a03142288095001a022c05c8123030a0ce419e84991cfd0cf624c8e731e42336219cc4991c190c563f685990add048e091802e86270a4c18a41238626003404581971cba4ad4228803f2592136c1678123245201e434e8d1d1fe24b0435890cb051a21c44308fce824714840cb803f09b64b2491280950ee2031424a812309510c4e34e8e5d011600345a08197256a014c22892c905b648a403c823701bd0b6e1678883090e191c49d82da85f7165c25642eb8a26496a0b8c4dd05f5048e61d85b1038a49f4091872d0b0502e661d90ed0b62071409191a0801b02e41758339092e39642288473001a0bac62780790172125c0c280531cba177496382f7014e484495a81bd010a05cc0a88265104e1bd41ca84d3074a0e8429483f302e206b40e980ad16821fcc3fa8343109a473c5dd83ff21350bae24c80b908a201a406a4175860e097a05cc4730d8a126422880b900f2061424b817506260cf4205827105d60e1468942eb9db22dbc175440b88a202e403c84970626102c81b86871776213443a88eb0959102e68e9062870b16a483143439d6a347476c433d830a11448548ed70c0e347434385a9206a1a94695867d20090c4e24c808b062603545a080de862705d424b849908a202e403c805318ee1f4411b87f32336309481680d504e2344a0bac4970932114405c8079011606147ea8ea502ea3f4c5a08fd71a3a16a47d6827119e905d60c28ea509323f5422880b900f2014c63b82370fe63eb48cd8271148a33d205cc08b031e0cf424c808b031e05d405c83130fbe2dbc3fe43139a3a0a4c34e803f25920b3c35887e109b603520bac08b031e02e401f92c9059e00bc045818505261a743588175092e401476b8fd5101e137401486151632428c08c892d0fad05d6149808b030a2d0426d84971d5e3e7480180290c2a04643eb919b10ca21d497385571631) (ReplayFast.packedGroup 6 0xb1e3d290f4828f026401c85dd05c20bb4112867307da051a162c67909f20c92160c7e70c990ace93c86bf0ea50a1604b8a5a84df24ec017411184d230ac274405f80be227a05cc9c1137a182c4e14061913e1934376838a80bf0b1432640538526017a028c0030003126c000400d93760cfc4fa400182220acc000805108a201a4137400189320acc000800d00a211cc28b8053017201840eb87cf05820a146f485a70d0e0baa142c4730bba1b744548285178d0b065f386dd1bf90ace24c8001001a11cc05c811105820e12150c1ad035e0acc6b5411185f602e608880b90542126403080011bee31646f442a1893211cc00680b90872146c0289247022201840eb87cf00022f846ff868310e2432c43290f925ce35ac26a80970fc630bc53540b9822202e2038c4cf23ea01c424a42538a824b1a088c2530d320034088805084a701442b4806108e6145c029831501be01840eb85170002030c239800d08720bf4211843f11c10446003804f8bba0faa006c0011f4a044416b847300a2000424b8df30bce1a1c68e804f0d4a00346618da50bba22a2088c0011f4a0b5c029806108e601440008497080636dc11b8def022237d434188712196433c96082c6828f0a84135406189320b94029825308a201e400084730852051c20480611bee129c28d85b118862bec6ab87d7060237a2030c00108a210a40a3840900c237a47c28f211aad051e000805108a201e4129814708e610a41728569198e37a402280bb086e37dc2d884391bfe0f54312443780020144228807904a6051c2b484730852331c05d8de905ca014c28a84550b221a646b58c1308a637fa214c0011f4a10260a38253080715a402842e580a2094c0a3856905c90fae35087a0828f12640a342dba48e011422788cd1519051e16d851700a6094c2288079000201cc0a38471080636ec34e85151bee129c28d85b108722bec6ff887107d5100e238851700a60b6c129845100f20144000921108122f240418007036a1a644388515080636e2204c47100a6094c000869d0a2a102443883eb08522fac0888bde88530144908825308a201e400380838d42020a204c25308a201e402880012196219486790f725824b9c18281ad09aa45149178da6828f01cc16d851700a2491c129845100f200046f48db517b2189c90885dd06a211cc20487f32196213443892e725fa2c642f18103028e13548fa86d31bce48bc3a2876b05fa251c3994147830a051c303440980a2000486792c1060a45146d142e58002350a16dc00108e6094c16b84971b6e37947d2800100a61a7428a8def00a204445a08df505c20fac3d58da4858f14146d242538002094c16d825308a201e424c840904de02ec34385e708e6014400084511a862eec352886d109a36a43e9887511520b9425685cf0be20b1c6f4861f08861404505426f89321a1c2f3847300a200046638d4304de1a94437884d1b52196c5bd87f910ea0b943ad830521ee12b48a181ad0ab2161c245848f0b0237da204c00108e612641c2c4291b75094e12982fa86a3132496342fb80023732147c5a51a8d094e228807904a60a3c16042c7806e02ec7d78a02851f0144179863900e6114402280690bba3ebc05d829f0dba1bfc14742c18d0e179c239863900e6014400085dd258e0b045e48d3715821a9494b82ed1b350b0623980011a3a34e2129c45100f20144034845100a200dc12982f31f5e0a7c05d85dd0b8a3f24147c5e7026628943098a2e84a700340288001242211bc129404f809e11d402880010bce1a1c24b92591a7e0c1418891451b49094e68e8258801b00040064241802614fa0abc25b0b0904c631587dc820718a446640e9857e2dfa045c18514a20c82028c49b0002362424d847300021144028849916de2e043eb919b2196219443a92af09aa03a487b81ad0116125c0818dfd1bee37c421c922f02ad040e045824100a22e043eb90cb01d2433c182847310ca115c2f181030c4e1a8c0988678820701445c08473233621d45b7849b0002040c70081b51bd5040e000805117022dbc24d808b1bf2125c6f982410fae432c07490f7035a11cc43292af09aa1a9c2d7874b2342194432685cf0936014424c8b6f000237f412082cf05d20d446d5408b80a22e043eb90cb01d2433c182847310ca115c2f1919b10ea12645b7849b0002114424b82c1064231dc0c2810300f212b43408deb1bd2189c33c84891bca35940458dec81d301442398b810fae219495784d5233621d424d800101d2138c1608497036a350469f86111a8d0906239805100c211442438291000248ca0dac6991395061634c82fa82af01e43418dfe828f1a846f640e980a22dbc24d80011a89014624b80508193094c8888401143d014672e849b08e6000422880511986330424380c901d233240a38cc505fa04440088ccb07aa1c244a7414780a2000424d8451090e330c8d48cb50192014c6608e5d08e6164462c84550a2a01e465b869d0d3209042908cbd19960d5c65d40e9893611cc00085e70d0e2eec07483850d4a213465e8cc5197621d428d84ad06ae169466540c980a2126c0008cb280a3397428c854300a2126c239800108a200e40648db7028e37cc35181570d3237d40888def0b2213649798c5908aa21ac43780791ace304c44587f9017606b42ae90cf0eb6)) (q (ReplayFast.packedGroup 6 0x2bc0d8c7f323363092091c6270692022e31c80730509020e201864c806300c40014053850a048c3b4403180a206c428a80310a6606c424d8d5d004e32e424080831b0e0a9c0298d3501820d3446b86a105fa36640458d928107009c0d8849b197212045e180310c7201cc18d90cb10e209746c98083030a366218dc0270362126c65c863900e600c469a80490d4614cc6ae8433015e364c182831a869b0a4c42b434b983a0d2a0d8c1b1004e0b5624d8cbe84bb1a8c31382fd0a36097418d801d0bb2174c71380dd0e8a232a0d8c49b036201446e041b189020b540188533093600ac0138363054e030402988d72496147c28e81b1176e249c5de41b18a6600ac31c8073010625dc0d891e1030a165c1a688750e1a466c024836b870e34f409a8d2e86c70b54018849b004e129431386a3069214cc015863900e60a4404181b1030a21d48cd8eb71a7106c66a389271add020e2a9853307d617642e991f52496004404180bf039e34c446a81b11ab50d360038d4f1b6a0f0c0c242d58902126c0188027069a0a9c060805311ae0b521a6c63900e61a8c1488d39009200ac75b87d7219602bc18280df0637097417e801d094a189c1a482350cf21dac2f685d901b9097617e801f003a129431383490c9a1d343a2848301bb146c36984df099212ea018c0dd093600c20dac57908d900c62458027092e330c69f80311bde01240158bdb094a18e4039862709020a4461281190fae466c0dd90cb10ea359c0578185012e0c146fa8495050a1a84562852b0a520972018c049090230943eb919b219621d40578305006237940da8df4858f16446f2429b8c4e1a8c1a48af305d210943fd828504b509763a386d30bda19e206ec49709363642013c027000500ce2d185a71cdd009e06e863900e600cc0134257836e16642af4033812a00cc12b84a5090a0f4c27542578c4e0254922827100b20d5424284b109ae447a06ec49b004e037412b863900e60a6c12e84a50a66146c1dc82fd06aa0a8c24284cd0992174c47186d301861d143b586a307960d3411a425784ae097623e8dc484af0a6c01380dd0a66073c12b825d00b20d5424282b90992447c92590b1122a076447c425d8a660ae412e924a84af126c12b425d890a4bd40d0890084af0a6c6bb40dd858e009c14d8257092e18e403984a50c4e00e4242825d11420f4c2c385ab0b4e485c275909d0d42037212ec4a500b2189c01c83550546121445085d3223e0f4c90b81a70c5e13ac4698905018616fc12e8741069a0f2a12bc497058e009c14d85b910aa126c31c80731bca11f4242894904ad0b1e14d86b684af129402c862700720d541518485092a176488f83d309622934269866d216213940d381e5874a487206ec4850c7201cc2528627069203740d3890b120212ac48240dd850a0a8a013c027000502062118986804f0144729829b00f2020401380510a2e00cc177910709b6037434e817305de01e404c805104ae40f42d3847d163221c443d90cb10360b1c78281af03ca02c2163c17b0eb20f2475c425780f2014412b82fd178210fc27c84230b7a2c9a12bc0790c7201cc0288257058e09ec21f84f9084616fc59342c7892e326212bc5b910aa2cbc350836b08462c9a06ec2ef013220ec26e82fd1782065c7da9021179e3be406e8eb2810318e4039802700a21a8c138836306360ba421289ff002a30ac5bc81b9094e18f420c9151058e1e9c12b83ff06da02040428449057e13cc724849f20f1009e00180511f66014472980510a220d1c14d807908aa025451e82fd004d11560288511068e0a6c03c82f9018611545e0843f084627321a3cfb31fca0b4401740279fca00bc1a380df051a0c1c013451780a22ce228ac49b1b15144600180510a0b09c459c44f98b56169c83e43d1893634ea14dc29b245209c427c8bed07a1140619f852d096a0fea27cc00300a20a6c9148a3c89c7125c73244dd892e407a22bc47d03690b7616e8e3087ff1a8c18d82e906e10a6e22b84c1090a0164252835523620ae488f82d907a614cc264924b115a0a6c261856d05f20ffc1928be3073e01dc07882a506650ffe3a2862705f244943318733128e44dc4608d06853704b414d408387d61a8404185b50e9617641ff84488983014459c800288af115c260848500b20d54151911f05b2176425784d307a205041cf82a5011d135e16c84c3a276023c15283a509c90f461518355090a016488f85d3094a0f4c31784af05b200e40a88141006a023c15283a507a2139427588090ed63c7423c44c180a212e62458e3d1ba1122e028845485bb0b74017448985a2305223ac4851146497c16c90d688af0144096845708ea3744028812d1c7a11d624284a507a60a6a22bc12d0d460144313845706920a6c22a4471835205f446942c18c4e0d2424a83ad0581115e2528455892e126c6ea427b8c4e129c13d84948583148c160844e864f0bbc193818f0151114e26788408897148422584470026151c97d4451844a0bb467786548873476c40a4437836e15d2214c23b13ad100e2019266881307244524403a4f23d8a1f6c13f0df90e2e31392a30c9e194c350838a870b189c2ee92c70ce60bb432786530e4e1a848ed433f8a5a172c25c802285f7476c96340d381a6034429642eb95361252172c7210f4a1d4a16bc09712d9) (ReplayFast.packedGroup 6 0x16e351831f00b5017e04b924480b708d4209836c80a71a8c18f823508260dc2026c7692489012e0b09244806315a40044027825a012a004c0090005005621b83e8801300540288031012a002417e804d1f8a009c679848118a218e403980531f520a4c7198049046e01e402d8ee703760464014873f1d41016e0ce852103e6320c7508fc70052165c19d883880a739546e782f500f238cc7738fb501ce3a82026c015004e0144686802700a200c40048015009a0a9c04a82fd0056014c148848100b61a74441814b018a06749648647107d016e8108ef9124e3932029c051002a00c404a800905fa00ac013804d054e14840cb82910902014c34e888301423134323844315f1014e24090211c9a2d1475b80792336320c43a8185000d013604a82fd1caa373c17a80791f6a34340158291009a014c2408b4480a7381c0768e16809b3b2478c86011ccd0056013804d19e200c400480270c7201cc02582a7005e0a4c00a404d809a00c400480270c7201cc02582a7051a0052026c031001218e4039804b005d005601880952496189c004850b004e18e4039804b002a129429e851d0a3e0bf401f8977089e0fac266827f04ee14ec8fa805f0c9a17b40ae801b0cee42c41be84e50bee085c1d289250cfd005628f82ef0596206400a80c5033a136a025c0952496129417e86270d460bd41e58349178220dc2f6900a808f1cc41f940098012125c7dc40098012009c028885d001218e40398031012a01443138047094e04fc24a85230096125c64c901f1cca00fc4bb9115009a0e2a025c627012a129c24a813f0d460bd41a48052808f0024018802700a2011c025404d85de11bc1a28ff6809700ac24b8b11203e41fc7328481068a04645a28ff7037601e401f84db031e3c5a023c051001200c424b907f1cca00ac240829102322d140dd807912323c5a004c009004e20b201dc72d21fe0fca004c08b00620254925863900e6009c313803b00b604fc291809100120bbc28788190152005411684db040e07b449b92a30da500260488031012a492c045803b00b6148c252863900e6009c313853d007e0eb427580a5054e227c1c582c109a61aec373804b07f608bc14d83fb0d42192416781d708de025492582950a4600ac25286270012034c19280470b0619fc941846101b2299a023c681094a198c236804700ce466c43a84ad0c621694003404b894a117c22e8573096e19fc3ff8a6680131a042a9802b012a492c25286270c72161c2b385650ac612b40c1887310ea207c8cd806700d63adc00480470096013411f846d06ee00bc1e0866506960d041ce8811037e2ad455f8531157902a606281a50151034e0e4876d0b05024601880952496022c02d8523027e129431c8073004e189c5d482ef0a7a25dc39e82a70bda048c0ae86a10c92006c1158bdd0cee15cc2b1867f064a103c14d80ff000d017e062843f138a26d44dd8797000d014e13d805280b700c404a924b0076022c2528027007e0a9c02f86a105660774052829b00b60bbc25084db07160814103833722162c3457680911615016e013808b0062017c35081dd053600ec04a924b054e034c02d85b703ca14b427286b902a204a20f2c6bd096a12c4094c70f15fa18c2069c0270062022c01d803f03ba029402f86a10d020a9c04a924b01a61ae418b864722264b2410383370e1e04a20eec031007e022c013882100be1a840188bdd066e16dc04a924b00761a04013808b054e00fc09480470902056e41e8c2482531294159865701a61c64395873102b612b423782d908d2447c2e5812882b721d48cd8291184a0e1c5748b0f161a2c2c0c1804b009a0f341bc84070ef21d7a02fc027011600c4153803b02b6079414880952496189c17782cb094a006c41292790a5a12d4236823d0cf60b0c02f91690eee0abc32b802f0d3a2bac0ee8b1c847b19c412d8b9083cb00c4045803b007e056c31380952496129402f85d903ca0174162846105324b82052c0c50149056e25286270692009c0458031007e0254925803b153618e403980830bb220842528349007e2a6c04a81e500ba0b1423092e11ec61cac93c815a83cb1294069872b24f20a040adc67b064a0e8420787150f8616dc5cc800681a712942804061a12a162c1c940538c9e45a4412403b804e022c02982a70d421a040188095249614a4293802b0c7201cc01d80a10c8e018444f9115052211bc19b85b709a612b437a887515c6466c0358eb701c23812050d1132592063c06240618c8e227c19b85b709a61bd412e80a114fe2a8c11e8a8e8077025492584a50c4e05ec0c9815b0076134429e86470ed201842f6801b02b9018601f85290a56149c39e80d30cee42c40f284e6807700ec0c980aa80a700c431c8073011612943138349012a492c14280610e4a048c029429b892e2c4a12ec9e7137608f450c4123894a17b42e6822b0589022e01880270246129431386a306920bd40458095249618e403984a50c4e1a8c1a482f5104a49e432786eb0ea609ec29684b507f612c401f829b257a4b8419f804708c219e433a83050eb6201405787f51116125c6738d29072606ec2b0408b8116193a091c031012a492c31c8073094a189c351834905ea209493c864f0dd61d4c13d81230a5a12d41fd84b1007e0a6c970833f008e118433c83050d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x248c292108083010400480e7020d017e29c861d184e27e2020c009235600c404186a100be0024083838d027a017402081b480bb085439b821c80830e341c780770082212431383e7022a006400b805d02120aac97680a9249604fc87941158d4201dc42484a50c4e05bc08a81c707ea058208ac4a502de01dc109811508ca063c36941b581061a842db41a5930a26544cb8531130d05fe5998b310f222c9a0b0c3f10392071c0c783bb0da6137c1fd413d817a05fa08ac4a509be148c23686630b09041e00491ab00be020c35080310012041c09e837f02c2080430b8b0300120104018813d06fe09a400f808304ca492c02f810702c2080430b84b10c4e104c350820903de212409480a90c9203041d8807700a204542928f6282c300c409e800906fe020c350805f0c4e010409480a9020e09a41328649031a007c92582950182069496380fd0436107c58181ca827b017c083818d0c4e00c40048041025202a404186a1094a44dc0b0813d223a05fc0da821b034a09ac00f838a834b1a8403b8649034906d600480fd258d069600488490c4e4b1c7b185b7031f1494465417f80620302095c5970b4204aa09ec16100be041c00480410252189c01880a901061a8403b884900a2099413486930c92008400f8223249604f430b84b10182063c104843b074a0f6c07281cd022b045419b80a2822b139419b817f1426287c4f3811512f10396252866301ca11b20c7c21b16060f8c1dd86df0b6d058602f8107031a002404186a1006207b40f881ef03d6058411d81d522221a8402084a5031e48d4135889d003e06940e592790939069625286630369063e35086270c92072c2bb800703a249120b0c1eb03de07c40f6800900821a84252826504d2185c324801f2496001c3688b0303b9041e31380310012010409480a900be020c3508077109205840c783b106fe099413480c10c92008400f8989020e492c2588961034a104c15d81bf039b04fc7b141bf89ca05fc06f41a58432001c2db80030c621db418541a38b6e08620c7c1610c4e00c40048041025202a402f80830d4201dc42484a503a6063c13582690c9244740609203042644a42f78275258e3d8c2db867f0e56232a0c7c0410042088c27f416180be020c3508009008200c40c7837f083e10440e48269018200844c48107000607dc4b08160831f00243e686270062010409480a900be020c3508077031e09ac1348649223a444400480770f9a04e40d686a1000e03040ea88ab249615dc2b381dc831f00845b141398082025c068813912d105be38287e881eb492c37b876880bf00248d5805e8153129429e405f81061a8403b8009008200c442484a50c4e031c0c7838f071a455c02f801700ba0aac976853d24961da414a81a702dd017e04186a1031e455c004838f0062031c21f8077008221240d183b306fe4bb402f80a9034e03d43df895f07fa0792054c0a9037d017e01881a306fe0ecc04186a1031e455c004838f018e01dc4248627082e05bc0d38c1100bd05be0df80d10ed205ba0d1c009031e0e3401880c701061a8421f8077008221240d1823b048e094415582d705160edc13a81a7039a485c8a2898303a6261c4c282b108463d120d1c0830d42063c8ab8009071e00c4063843f00ee010442484a50c4e4bb40d2853d0346069c07a87bf12be218c0f2c5bf0397077400341a3818e074c0d181bfa42e0bfa0d2c6a122ae00c42528627034a069c60891e6834b031c00486a110921294313853d00ee000c0038361034a485c2df898e834b000c0038361071a0e3c21f8041012e03443b4813902de0eec39681cb0b762fca0c7c031018e020c350843f001212940c7837f034a006400b805d225225ac60d81a70b7e2d04276833717e6001a0d2c031031e0dfc00480410252020c35080771092129431381a50a7a06fc0d3809701a209141c541dd94ae14e20dfc0c703a606fc00141d387e644dc35c80a981a202a20dfc43f0346485c4c3842305c50696018818f04760dfc31381d30fca07320c7c009008204a40418269003e492c01880c70d4201dc0048849094a189c29e85bf258e13447b18769027e069c90b842e830b48440044083810602f68d58008810702f4004808301cf0414963409d93ee27e43c089fc810700c404e8627094a0dfc00480e7069201044248269003e020a04ec0090062039c04e40b98172140c30c860f1451039e1d580e683070a04192867a82c3037c003859717e504a611282ed04d503fe04b81612495039e1cf82ab11ed02f600491ab01ce189c2528123001203fc1c6838f0062060c0608627258e193405e821504261ee41728128830700c4073837f0c4e1294091800901fe0e3c1a48849018e06140688182830b031c1bd80a90307485c0a8c9931322052e307897e81cf002407f837b0062027625286270692212496380830c9a132c073809d0cf503b611d80ed055503fe018800923560e0407f4129924a19ea091c41f083619ea07fc4a50c4e0d240208849258e0a8c041864d0996007c23c80e704d20a0489440eda1761822073c6ed229d034e2ee800880a7129402940a98ed205aa052c01f04c502463cf9131170e1e145a6408b81be001c2cb807b954a2a9c3c08aa880b711c41f6405380120bcc029805b053e02fa033c77b00f616542c7878d16b9) (ReplayFast.packedGroup 6 0x47d492580e7812a4954061805391aa23842118462804f01fc00280091092129431386a305e6009c3f5811d025a0d245e080530bb61d1441b80bf0ee61c3c8bd834280ff001400480d307d61fac076807f073e0ea421d407f81da002406980e705da001431387eb07d6129407a87450c9201fc2aa818281eb0014004924701a6189c002864d00121fac1f580ed223a039c29980e5109208a48fa916322e2492a076c00901a6039c17680050a6603943f583eb03ae03d41d4837f01fe1d3489e80ec81ff03d41d0800501a60fac38b80090fd60dfc1d480e703ae491c07dc009000a14cc072884923ea03b4925825b128a001a07ac63901f6002406980e7000a14cc07287eb07d6075c42480f5222203fc084d24723e903fe00482ed0a6644dc17b86392496030447888df11c214c447980070c9243d402540f58012034c07382ed000a14cc89b80e50fd60fac0eb924701db002417b8005109218e48fa870f2496030447888df11ae23840ef853111de192447940e780120014299862701ca1fac1f58849094a193c32980bd00ee20dc008801f012a0304133837f21ea0422072c3b301c90296424839f079e47d49258011014903962528627076e1b041a48a5d240e1a8c339832480772e1c01d8b88801b003407287950f3628da072c9f90f1a27ea05ed1572222099205cc5dd084d02a69048a5717e61e7451c40a39432287c2fd8a1a813f027c2cc8888813b28c451a8779146502065c58b890efe2d32037c7990f0e28e2002c0090bba001404a8009007a0bdc252838a80b7000c2c880de809b329c24d8bea800b00242ee80048027004c1c14041881e0c9201dc7791715001605e8041027a00ec00280ed094a49e417d800880970274025879b0f1228e2025ca310f0a28d2002c041009606a4018803b000a44441bf911d027a03b425286270fca0132025d049006200ec0029111223a010409e80ed001218e4003805f01ce012c0be80810349012e888837f223a1294025927d009b13b402f800680970024313865306fe4474252924b02ca1b4400381db12d6017a006ca3314621e444fb40058062010409e80ed00761294004804b00b60134580806f001a0f640fa82bb24060ec4206800501fe09040b4400d8076013458086270ca6010400681a90096189c3f2803100120bb4054813d009a00ec02d8203024a129434981cb01ea198c130400d809a00240188041027a00ec02d80a30e720994413823305fe05f40b581f7038a0032051c04d001200c4020813d0076016c0eb863905da028c0be8b0111a6069414a924a814700c4020813d0076016c31387e50346025c9258031094a010409e803b00b6070c3688031008204f401d805b009a07dc5808114809b012c0208009017201343248b3c809b02e4004803b009a093c37392c6809b00c4020803b017201340d480970412189c92587e5049604f401d80a2809b02e40048031008204f401d805b01ca0854026911701fd013602685270b6d03960048031008204f401d804b00b610440fe843b079e0f6c132869322e2492c072811581fe0714051c007059a028a07fc17d05fd039e33491450e5902e60188041027a00ec02d80b901fe086c0d4862701cd03fe02080ff035100360178007059a00340bf40ed812e11c205cc031008204f401d805b043a084c05c817d038a16da05cc03b027a234c92585670b6d016e21f81810356261c4bf842300b501be324858904c9016e017829319d5012e025813d00762c0405c404b809604f401d9117017101360b5816d08ca0902025c031008204f401d804b094a189c004804d0352412402d80e70435016e313812302be071433990f5050245fc33d404d8062010409e803b009612940048627043a084c82490bd050219ec2db81c508a245fa025c1810356054201dc0092356012c3508031094a189c01d912907ba0dfc1d580ec807700240188041027a1a84025814b094a189c01d8431022a45d43d38265050204fc33d403b801200c4020813d0d42012c0a584a50c4e0d24424803b0352080c0f580970702016c3a3804c80b71a8456286550f961f1c17682330ece1d8c1208d00807700240188041027a1a84025814b1092129431381150e8e4bbc13282ed02c2086409183810076016c03741618f6602e20a5c18103562644214814b1325012e00491ab022a129431386a1027a01040188161037e071c0da81a9012e012c1bf84a50c4e1a8400487a5050219ec1c28324838f1e9c21a8281055506d60b08115094a189c350813d0012087410987a5050206d433d41bf822a01040df81c70351012e025821a838f025c3a384a50c4e1a841a4800910920e0402641bf82c20454350813d008200c425280090c4e06fc10e821522ea1e9c13282810cf60bb48bf41bf82c20454350813d094a002431387a50f720a0433d8213036b0e14018917e82c31a8409e8041006212940048627030206ac1c08991132605841bf80ed07be182c4ca41618d42054209fc2ed06490456313861a8077189c1a487470e821da401d8b6681eb025c03b884901e9041e25b802281cf1f942db408387f2020c5c6879b16a1020e3ca87930f1a2d3a020c009020e049404186a1020e455c004838d071e00c425280410c9245743909279003e143407391ab021344748bd800681cf1294350915d24f2)) (q (ReplayFast.packedGroup 6 0x45dc20e808309260db2045c7290ede1cac24a4089887e108c5a64085971624445a640658176019451a406fa2ee2e2a032c0bb0eee24443b79177083a1ae4006871106e5015e190888f18f50136002800d00ce250c06087750e521dbc1d783a10c9a1b2439592c3054a12542548485011e42c44c54037979e0372009c04d00264ad40ce82f701fd004e0268005020603e401b8013013219cc1769145082a32b419691d725da0e8c02b86f31066019406883948027004c003404f97162b2c2ad8b7e8027013404280f90026013c002917704a601ba042c04d01f2004c027800522ee16dc037404f809e436c044404f806e192c32c871322ae03d2009c013045203e405e8013009a1d343a280f9006e040c002804f0aa217e48ba84bf00ba0d44369404f800a01348bb8013009e094c03dc79f012201ec3ce878b173501ee048879f16b21e0c5aa404f809a1d34387401381f2040c026800501720844102820b002644840278085087245dc3638b7700062f3c084812b170e18145c2404fa242154400285dd014a457436385f309d1004e05c820b03f20814108804d0bc203e405e91750f6a00148bb83370026013c03d4013a2ea00148bb864b002605a4001817d011502f60429210817301340029177017202f207cc04d01f6040c00280c122ee4b1c05c854101f103ee0818005018201348bb80fa8207013408182f30bba4b1c26491e106ea43447e8806902230e9c0b78397246904265028b7116e608443c18b6482070bcc02680ffa58e414439191da817b0cdc2db8090809b02f402680e7833a4ad2026c0bd000a177496380b90992491c32a864d24720bcc39485f9009902f600280e7122202f407dc0b90b6e03e6037800681eb224c0a240bd800a244410880b9017a001a076c2f30da9039e00280b90bba19343948067000d0376342869b2051034e2e88cac8193299c01191590e6502f600180df0b2e1a6401d404d80ce0132023c04723ce44da05ccb03258d01be05c806f14621e0c51a40b99446287c3c08a1c81531a2442140a78a3614d204dd10b0179023624782ca810f126c7d2407f812e1a52032c6ef0ea101762ea810280a7123c3204051800a4a5a020c4430119009e4dc863480131214624400580a2001405c80270c4e002435080d320361d2c25c40278012009c02080a7256a15a48154041801248442ee8045258e15a40138005017201fc020806923c2151c2a082fd22ea01740294041801215a425385dd008a009c31c8051000a037405c80410c9202a40648065013501fe00492110bba01149638569000a02e401387b500fe01a48f085470a8245d402e82650c92044202ec551087e0f5c2ff808700b901fe0288005001215a490885dd258e009c31c80dd01720e140208649019201942db833723b601fc36389d30bea02142fe40c98bba01147c9917504ca09ac1eb803104760dfc96d4041870a15a417d86c70e4215442fa8040813719241a788b1116a457404d4053803e09a2013c00901a6009c029809505ee0bf407340538012009c5a082e1258e484458180450ad2034c31c8051000a037405c805300d20bf42a0807f01921924054808511b1032649e800680a700242b4802716820b842538051000a4b1c9088b03008a034c31c80dd0172032432480a900a60214003804501ce007c8bd826b0ed64572073c045094e0e2a064c5690c4e0bec363872109ee060a054c4a70c4e099497682670dde14f400f822702621bea018c3a7076e0aaa013c005001200c401380a72422021403440278c72014400280dd017200c486d80d30012189c9639211019201a43a2853b0a82021401380a90e020b6c331866f127a1252064c009006201440029211258e01a404282bf0b6e0cdc0649079092e41ca018c0d30c72014400280dd0172002431380e70c9209949638895185603b401881990f7903b63a291e105b60e9c1cb40318012014400280b901ce192444a801f01a60114976826522ae00c41c5807f004e199c2db83371669022601b91570e261a4c1f0808881cf034c028800501720024313901b004e4b1c58186ed008a039c8f0854102220e5c1d090f5059a0242073c7530b6e0cdc390809081cb15142dd40dd80e63252063c24101f205c205cc0090c4e02e400284c0809f0294120804e814b090460d409b8c4e04a41359173013501fe0178dc105a63f92020c0410371014e00284870309013e0b4817c804f152c83b4005801246ac00240178dae1c2c1c44011840a08442a6400580120e0403f8005004e0bf402984a5002e05bc00f8011003a00244248627009e45640c780dd0bb60fac1cd843f0ada10ea03fc005004e00241c0804f00fe1a84578407f800a00249238053000a009c17e80950182238421180090702013c252801702de007c00e84c70a66212431380dd031e44dc1bf870f01f62252027c4a5000a009c17e801702de007400488490e9a013a029c4a5000a009c17e801702de007400488490fd6047409685db009f1d1406e4027801200140278009000a01fc013843f094a189c35182f30fd60d242aa8bc10bb610f414e80a4804f00241c080050012013c013807f000a14cc0048849094a189c072805301ce20da029c009000a14cc072802700fe212431380ed084e031c08485332496495402940ed801214cc07288490bb6) (ReplayFast.packedGroup 6 0x4401b84a302de10ac17c80090a6e1b4a01bc0050eee00dc00680e1205d00462e985d9000a1ddc01b80f118da409436987090e8a259400884a301dd01ee05a80591d86001431c808923560d5415185d3000601cc02684c900f6128c0b791b1098e03bc17c910d16ee0cca03dc04b0eee02d4761804d00fa0d5426482b90c72000c03991ab000a00ec04480110e8a15048bb8be30bf201ea026c0b51d860a8c002811d0282022c04784a301e900463bb8011009902d605a802e81ff00041e840b59d8600140258777006e000c00080b5167103ae0008eba816b02d4193832913c603ac73583091c8103ae18783071ff501f6242807c81d3022404340e18e1211f45b8407d9602023c01c9138809701f4025808901c101f602580b522260b3c0449229000603a403e8639000a0c9c24b901f059240dc0808fe080fb012c074800324520f1403e40e98006012c05a8089000203a4002832706521a744f1830f208903a691480fe81c348a4001800109c502a6183830f200d029e0008e648097001c02580a7000a130415184a3007646c40918399023a050404740a78006012c07080e9000e03c42d982b51ca231cc000902300b2128c8188039090a46c405480a708ce40e438d84df1a461a4423e84971676253481a8311017a12547f181911c3903a6070800300960ad437280010936375c6a18be11bfe1a742518485236202a46f480a71bfa1c6c1878d2308fa2cea070c0030096310c04340bd88ce2ecc08340a98b66121405482d902824324053840881531d9402c85b3090a023c88f82d9246213848d7404b80960224001804b2452024e24b8085800240fa025cec3000a012c01d808b023a048c003404b9d8618e40428073057a0014054804b000e36e45e48db5012616d43a585130b2203a2025c0df0a5e18e403980bd0d1a00046ed8bd11ba603843a5859108fa012c1958b64817b14bc31c807317ce37ac70080bd1bb2164426c874b0d3a03a6074804a81530af404280011c91021615e8ec3000a378c042803b0116048c08e408b828203aa042cddf000a37846d986891bba2f546e884770bce294c26c886d114e02a46d081471b1a0a3404285cf01162e0c1568b04824b25ec50a84fd09e228c48998a0c82470ae42da874b190600440ff859f011d047601c848506aa0a8c02c85d909a612bc048848d08cd03ae24283550546023c8d580590996174c5bb846b01d604561da84c282271c0c235410b8546121401c880d0c7612342e091b0821311f4239901c8207000469d40ff80023a1207dc1351d3103e623e84811a4903d61cc91b081cb3604663847b1a85038e1d1832c81c3376c2da8dd4817b38042da8df28173351c2da8d3e816716442cc8d7a813b16641f2409180b212cc257814f0045022605a808881170afc191408986aa0a8c889925f0082095423a4085a09e294a040c5b5085901be02c913b096e0922007c4850186003c8d2406789363502032c4a5005b00b48e6404f825a0bcc92385dd06a231e2025caf70fa900ee151800f80820d52006c00f0eee013c006803b0c96444c964820701c900ee01f844f0a8216da006c04f0eee16f402780050eee003c8bb803b001a1d7451a8211040e08340fd8b59156629d456783c7022616dc0eb8064801b003402780050eee003c8bb803b01f21d342a285410e1e4b1c025400d809e0004002800f001a03e42a083552089003600680c0809f00143bb803b001a165c31c807300de28743ae804f00ce001405a8013054e2c241898d0b05223ec2027c0050b2e00ec037875d0eee0034027806781123db2027c0050b2e00ec037875d143a1ddc00791770c7201cc033874d00261c3c5c3807b01f608140fc820b22822a940278acb14de2cfc33681bb01c24bdc4b98e8e80cf00142cb803b00de1d7405c400f8076165c3bb8005010216f40028597001a00ec0408777001e025401f8b430122067491483d5054e019c3ba872901160ebc3268f95258602ca007c0050b2e003401d80810eee003c0338729122219342ee804c80cf019c108809c81031ddc5c4806f01021de488b8b86807700343bb8005006d003600685970eee001434c803b0eba16f4037403b8d3200343bb8005007645dc2de8597143a021405e8b8700f60d7c1b28b2f161203748a08b3f04721c247e740dd8bba4b1c114863704c902f63a687770e1d021624b90628077001400686990b2e1ddc2de877700de02043ad803b07b603d405e400d81ba1d742cb800c8107177436d400f8eee0014581910b0dc61c5c38783d506463ffc22383a507461af4007848709ca171c236406f8eee2e2c48891770105003634581d70eee0014037800d22ee28d4103820d03f608445598a75159e2d641e3811301220196297874d0a821c3c5be8b9b01c6141c09d84c4801b0014345806f00ca1ddc07f8103010a1dd439489110ede06241d783a10c9a003439582f325860aa4103854f0167110c0594103a50e2c0c3718a35040e200a07fc005012201ba042ca350422019a037c777010a01bc07a40818eee020207dc7091ce903e600280b881eb1ddc50e835f01030204041d2870105037695e800509363732025c993009628c410791410e1225ec08589e901c23b4a05ec24f0e26176432a40b989360ce2052c497210502463bb85b6810b1ddc0428b8b0842))) (q (q (ReplayFast.packedGroup 6 0x17741148eef0292026c02f8d531af6368c014812f16d1017e2ee82f31dde0d4411492c7248e03442d3813712f223442a0849501da00845608bb90e022fac1b3805e8113146c2518c430b6246f40278d5700521a1c0a080891bd1013e2d8804505e64b1c2ee8697009e2b04948836906ce0a5c14e821911720872049cdcd0126128c24080ad016637a46c78d531af6131c015812f16d2368a059c0b5098e02cc068cd730b1a352205acd8101671a1c2d3813a815b120405f84cf23c202b405a8453016635946c786f91af502d66d48d95001a00ac5b440b3a3c2133c07080430a36128c229866b0bb2174c1dc83d524724aac36988e511e21d1427785070a92239c468856b0f4644dc39940ad8a36128c94d88131b2a360400692f10056246c42d81af1ad5024e3438c430276024c6c78d4b00520222049cc43005635446e28089890216c428d84a30b4a097c09a8311123606b42be84df1b3a146c25191bd253610ac27d87491bfd015e6f98bdb1be2379402b80c905e6369409183112196097c4388d5508ae02243538df480af128c6c8847f17b6012402b813f21e216943eb8df521961a9c09187fb0202026440488ae800f001c28b401f8936007a003c497025a1264003407b8e0a044a003c00700f6126c049409d84520bcc2ee804f01da4344088409381261a1c6fe40938d02024c3a580ed020202cc024809d059e36246ce80cb1b99027634080930e9619540a38a910ca2209404e80ad220502ce3438d44815b0344560409d8d0e37ac6fc800b1b05024e3438d2081071a1c73e407b8936015e3438df2800f0274003849b1a8637f46d492b1219621c407c812a800f027424d80068043194c38f816f2471001e6e38021000e015c09e8f130289015e05f81cf012608a417992c70bba06840a48eef0b7a2c0c4d18a1f131e25e4650870903b23612003c007028a0bcc0a382cc800f12042568007097a133c09d804505e617740a380ad0026015c56086970ca64a441b48367053a150408d814d0439015e5db8be717be015c5f54007a58e04ec0cd91e1010617642e9801900f602cc32280068167153c7ca816f23e901ee2da874b00f500866e38021016a02cc42f40b582a6120425680b5097a133c0568f13027502d642092c7027500866e385210322320c0e080b50b0e403c28484c90e8a4bec27280190042052c225815117be165c5f5415189921334290809715821b4c24a845902b9052e4bb8443022502b643888752196466c42780ac8257047425640d188860f4a04ec0d10256126c06a80c905d20274049813d06ae1d2c7744093890212b443888752196466c0498d411b2601248784093829634d469e80931a65052e21b91ca813b027409f412b81a2126c09541478d4e102a095c12b023a03240a2c0df028712042c88d651b1e207469e412b825635ac6a18df70642432c43884ad08fe37a2095c0c905d204fc09d862d0132133c0cd808300421d846778f9508090346068849b02560274290813d06ae231c6c0413d8f5e35fc2cb8d84813b02746f7412b825636046a18df70092120418a412b819204fc2908357027616f42678194816b054c24084ad10e221d4865919b109e048c6e481910a4204ec64192c7097a02b60568da31a7a4ac46f540ad816a012405780ad060206b46a683110f6d048e69f8df325623692068c12301a2126c08ecde90b2237da068c0d10192126c174812b032206cc08e828f1a790476024811d0fae432c05780ad060a06b44ff802125ed04ae1639090824704f4091812a8283350c6f48d57009211fc44d413d8192034409e413f9a7e3644240804902b504f624d813b890212b443a919b023a01241b58d34823b309419e8d4a81a303440c68dc92372020c265811d12ee126c5ed412b93a211fc25688752336126c094cd43105e355a091cdc9093637c208ec62d05d2398494f410f807e136c177862d0b3a4a8c0b1410d818e2542083c2ef003503d602291450bba0bb411282df04cd03c60a183a3074a03d407841018c5a1ba2041c04324ce3f6c041810e801b00346c040fb8c0604dc07d40f5808619b427280230d9a132c117838d021903c623685f30b8e0baa023c3f30e5e011a074c2f5012a128c098827309a2132c91c89770ca6193c35391da811b177496381050b8a48d41358369088202240aa8570803700fc31692a3012a128c24a84f50a46023400d822d02de1b4a070c4cb0f910326174862d008a17748a2905106a6056205acd2f1a8e04d42bf4093826e0e1a045ca512561003609b8de8800f001c00680de81134b1c2ee891e80fb38ac0028e2c803f00046ea400980fa01642428009003d007600280868013121402c80090572469400e83550116004426480412356320c2e981ff23662ddc8d8898b03c2128c08a401f803e0224045c6ab001101de2428059131607841aa401f800601f400280e8803b0d5426484cd0572016401c800900ee129400891b102de16d432f85ed0cc617a4369801d003e1d0c39980c924321f12044c11d0546050404585d32366128c5bb91b080fb000c03e92290a2d01f6049800280f7133c4aa404d800212646eb404b860e0c3c6d540379b2e0c3c69a40118d5e0014356400980961ddc7618005016a016403d80f10072022401d91ab06aa121415185d90ba6013415c83d50992) (ReplayFast.packedGroup 6 0x126c0254033800e001424d803304b100be0178137026a3a6a017ced3025e3e0a00dc44116ee17cc13483a32595004606a801100e6001c198800505de2ea400d803d044a451406985d101c6430200dc01b003b001c1988c8a8037001c149833105de2ea400280a100361b14240801d005e125c04b827d1fad00be01583910232125c0dd8f28803b00747ec8ea7005209f200ec3910c1900460038073066200bc24d8be10d3a0a4c0608d43010e004400e86ab1bfa270418782df13c50046003802f09360cc40608d43010e120434e80991b2a00fc81386ab00221f5c31990ed00ca432c0728df6807f0cc414982a7138100be01780070662001407a849b007e4a6c24080070c6237340248391179616446c9403f800a00ce240833907223eaa017c005000e0cc424d869d018203d414982a713821ab43bb8d3d0d6634cc24b8d3f01724a6c3a589bb0a12050c6a0402d893634f2013c49b04b1006604a84a30a3612543148131033a16c464185ad237a006200ed247094a18cc11291cd0a3e14748fa85df24c9006626f830c802b039c10f4007805e003400a8497000e344c00c8499003a346466e8cd301aa18c4657868708fa169c672801f895a06bc136401d8fde33aa00cc015025a125c0038d130c86397200ac2d5000f001c006c499000a0352003c007092e003400a8001093241143f78079000200647348e6300d211fc2d38137003e38ca00cc7ef000200fc7c28019195e065c83d8ecb01f6059c23f802916d23fe200cc7ef00f23e1400080190c0204bc78d8f1500d211fc2d3801f1dcd00660008eb8802b00fc05380490002420c83c849908fe420400c82f5015601e40b985a7026e005478b8063009a3b1a00cc1d72542009c023400d800e125c0064015835e4b5487e400d825a126400e800d002a03545fa8186802b120400a803f2386025400c82f51c46008472f802d0b4e16ac2cc8bf91cee39c4353866b1522015a016c01f06b1008609b87ac803312040bb8e2b01f639cc0278e3a801b00fc8e1800d002a120400c924705e2225c67b8021030e02741d38369072a1712010c0fb00423b743008f30804300840148e8d01023b4200cc01501aa32bc01680330032246c0d78f10806732bc01680330b4e0d72019c033005600a402f8e8280670224962402d826e04bc74486f91d45008648d81af01263c8a00ac03f033e00b2006c03f238600b47b6803f238612040cf819702e6005492382f1112e00340198351013a4b1c2ee83690a8e2ee401040339d3203ec7c68029086e246a006c03f2386128c28d83b9030e3e0474c80fb0052097c48d8b69060a06b40068f4c802b120476f80d5006601ac00a8053019a0c747bf406b9d220c0c79f40538056005409a84631235005601580151d2d00ce02480950946146c24a83b92536014c2c38687095a21c443a90cb23364ac46128f32805b0dbc06a401d807e120400e802d1cde00cc0418e7b026e12b41b7887310ea05cc3ed919b070e01ac71c8287258e171425e81050512382a016d063003a120401680710052025c76b8ecf01921a1c2d38eaf011612b2038c0490902026c42a808d00e1026e24084a301263b3c65490990c0204bc78f8b69021e3ff204bc02b00523a92049c5a7011b01249068089a33621d41fb402d807e00b41788897140e064c046848121323c9c040c5a700bf1a1c2b790fc805b0124240802d010200ac02f813700e301c484b40819fa601c6343831480bf246c5b48fdd035e400c851817b1e4900b602f802b005a04dc65480e9213100b648d8c890059017e7ea8c5501d100b648d8b69035e3bcc0838f26803b0074023802d1c524af473d402785e2009a026c6871135011e7c592bd215100b601682f125423e247be8e950192062c12f402d80923d9c013d2a1257a0b3c1738fd50196401200ec481007e291c7c48c3d1c523e2c031836f0d0e03a476f817300c23e1c36584ac803300ac0148ea8801b128c013817909be055a005d2e1032e211c24881e91b86049c00c874e800f126c0038005009a04b400e802d017e12940028481008e12645f0800d023a350c6f48df71b023f7407281b7001600ac01487f502e636546ab91cf1116095c92391e103ce13542eb842100e249546b440478902001428d849917c200346a18de900be36042d384cf23c2038415091cb12361fd4865802b239e21c46ca81e308ae177c0b98dff0e86153a016c12d003a022424084a5000a126408e8d431bd237dc0408d57028200a409a8699123637fc0d681bb005a16d46b58509088a011a040c04917c237246b583210fe6432c8cd887121e2115c6ca80811bfd011e2908097094a211497b804701ae0ecc2f440899886126402fc481000a350c6f48d57025204d4014919b123621d40d68457110d007e343801e80af13342648ac12556174c8f9404f870e169c41e401f907a0e1a003c497000e013c00f849b0206015c24c849b000201246ec8dd71b3e01a495881b11b15015e24c849b0002012428d8dd700d20d5c6c58ddb184a466c43a84571ba5013e24b8007093604b424c8d390946015c28d809300be37f45f38deb258e08a40278ac11ab2052405f8495026a234202fc481248e146c2518089017e017c5f08de91b021a1c2d384ad028221c407090cb08564ac46d4405f8902146c25184c705e6)) (q (ReplayFast.packedGroup 6 0xd54151803b235601ec56084c90ba62f8c3a2801b0012030c0058019011e0e644c5811500ed006e15185d300760d5405d8019011e0da41ad86508033121401c80190036045c08f83a30be601da00dc0591316119c961848d0035002e04a84a324f202f424a872f001500665d982b7029d003e24b800f0109005e118834721d63f92007c017092e3d9c24b90630d0e0014242800f092e006406f8e590b3200146e581b7061e1fdc3fa88a711161974760855e80333b0c0028485234a17642e980170f9e016403d803906aa00ec00e80c3012a0244369800f092e393c04f9033036e006443884ad08fa40b200cd0cb21c202c47f0830509b60bbc5c8817307de298477e4011851a0062007c005002e1f3c008800f003b126c24b80050026371a00dc3a300d9005e002848500b201ec01c8009025a02ec02a803524be0ec41d7807725862ddc35d844c8027121405b911500824b82008c48500b2128c23384df236201ec04a911525c2170437883990da6134c8d984f501fa03cc964824d0b91001624c8004800f00048224005800200140088d0c800b3b0c0008011000a411400d8013000e000400883310d1a0054149801d068e315c00b401b800a00040088ebb090200440038069000203fc1c88514802700040088005014a004c00d92b5000e00040088331092e06f483c8ff71cca090c0ba8ec68037004400382930002125c7e1802b090209f473240179c660a0c720401389160046761801100e6006c0108005000e0cc40118c8b0652004c0128cdb0626340c6938307002d00960118cf1000e009c187802300260cc4012884b220a20d41378488804b0014003833119160ca4009802519f9009e00280070662008c6458329002633446678cd50612009614680168047001c1988c868043004416a401b802220b200cc22105a220a2009c69d000d004606a8011000e01cc19880050652006c009801505260a9c34e848100420124011830f060e18c443f8fa31e9e409c00c919b201221d457a4023800e0cc44d78025018a0b3c18c4021800e0014009801100360cc400a869d05260ca40398023002e001471f83091cbd005e0038331002a0a9c0028adf135e1ab406280190b6a016c56c4013803600440038331000a0ca403980c1004e004c149803d0051004e003833100e6006c0138011000a0ca40609211052600a4017887f005a004c114869d248e0d4496385dd004200c411d837f22662b0400b80508043001c002802f052608a419880c1004203744d683351369004e00285b10b6a1ab4009402d807e01f200bc62525a208c42978073005a192428480d9002e091422d846100ba4aaa00bc8f111ba005c479402d800a47cc3268047002614ec8a3845908ba15ea010c007000a0a4c34e83310182235c4e080210d5a18fc2da89bb0b2200b424a851b00cd00b62518066805308a490892c70bba001c19888db135e00c411d91331582013c028845908c2125403a8244804f001c19880c1002200141948293054e26bc01e82f9135a0b7469c4023804e39d200dc0050022001c198801b005a4844121846f05261b140118049015e1fcc8cd8eb70052125c75f402d8902001c00880050d3a00cc0118497005900ce003801100361a741498497000a001c198802d009202bc01287f3059e466c5d480971d6d00b673e8e45050638e2013ce370506390a011c4970151006e0038331018200440028329005a00cc2ee92c724220a4c011823b2266006c8d185b900c2286450f89dd0bf600f450d802f08ba100200dc033000e004419880c1005a00141498023004e006a017c02f1ce9006e96391330bba011400880070662001419480370d76006c02740378022001c19880050652236c1bf823b006248442ee80730272013c22c846101e242ea011c00524221a7496385dd008a0cc419488d7138226bc356803d00a6201c4dd87bb026611642208461009a008c26580c6805f0c24721402d800e0cc40608011000a0ca4039802d005e17749638293006e44cc021804f004f00f40134047944e28c42fd8a2c80874b1c8998007066208ec8d19211000a117413c85c71142069c90b898d132a25bc27e8630806f0014023402f800e0cc40608293054e00bc24089b6805f001c14983310182001419482a7135e235c251803d0042038401780ef09362eda017c007000a0cc40608293054e0ca44d7869d007a008406d89c10d5a26f493384d1005e04cc3dd91e31f921ea43d88715137626d44d889c7138a0ef41df86e10d8500be0218007000a0a4c19880c106520a9c4d7803d11ae11042308037004500861988329135e05244b8802f004200fe1848e20806f001c14983310182001419482a7135e1a7403f80f712fe126c6af803705063512016c00706620304002801100e600cc02285dd258e484434e8293007e1ab42d980472266001c198803f01820014194804b009e00f401680530b36028a029c49b1a7d013e4ef89e50bf62782025c00706620dfc11d8031000a1ab4060832904f211845bb90bb225246bc330821d0242254424d88db009634e2023d2c70bba011425188d7009a011c38186ff0265013635d801b02663f24067869308d9011e251813124224b1c2ee804501c23d8c02e8461021900fe0038331018227045139133146217ec516845d04f244a4092832e807b) (q (ReplayFast.packedGroup 3 0x175c00c401f802200140858eac803b001405d801512c6003c9148017802203aa00ac0050022042c0008eac80230004002800f1d8618e4039801b00221c7459c40119d86006c00e800f0022005459c4011803a3b0c00d800f00220014004807900722ce41778cf7002e169c81e40178d0e005c002800900f21a1c00f84ad08fa40f200fc8712196394c2e181af1e09005e002800900f240747598e4d1df2042400f40119d86006c00e8005001201e400885a70d0e11f400b4011a03a3fd40088fc0802f0d1c25688731056394c00b8fa90d9e3e5a00ecec300361414002401b8c7201cc002800f0072121402c92f50572) (ReplayFast.packedGroup 2 0x1800d0002006c0034001802a001c0078005000200243e78039090a016497a82b906aa0a8c020801900f6132412a83990186177c67b898b012a002c03740078022001a000c005000209c400d8016800300140088001003a004c822401d803a00440008005001e007c14f8ebb00334bd41aa82a3011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32487 : (runProg 6 (evenMask 217) (s32487,get4 s32487 0) p32487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h52 h71 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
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
  have good : Claims4 f s32487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R Z7617 u108 108),(R u1 Z3 1)⟩,⟨Z815,(R Z4861 u8 8),Z815,Z815⟩,⟨(R u27 Z1560 27),Z6170,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2653 52),Z7036,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z184,Z3718,Z7784,Z184⟩,⟨(R u91 Z980 91),Z5082,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1837 52),(R (R (R Z6508 u30 30) u94 94) u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2859,(R Z7170 u71 71),Z2859,Z2859⟩⟩,⟨⟨Z500,Z4150,Z500,Z500⟩,⟨(R Z1146 u94 94),Z5387,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2235,Z6815,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7340,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z682,(R Z4753 u8 8),Z682,Z682⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5820,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2432,Z6943,Z2432,Z2432⟩,⟨Z3269,(R Z7471 u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,Z7655,(R u65 Z31 65)⟩,⟨(R u1 Z836 1),(R Z4887 u8 8),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1606,Z6274,Z1606,Z1606⟩,⟨(R u52 Z2670 52),(R Z7069 u71 71),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z287,Z3820,(R Z7831 u108 108),Z287⟩,⟨Z1029,Z5171,Z1029,Z1029⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6618 u104 104),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2887,Z7206,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z550 91),Z4258,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1187,Z5416,Z1187,Z1187⟩,⟨(R u101 Z2311 101),Z6850,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),(R Z7378 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4776 u8 8),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1379 91),Z5954,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2449,(R Z6963 u104 104),Z2449,Z2449⟩,⟨Z3291,Z7498,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R (R Z7700 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z906,Z4911,Z906,Z906⟩,⟨(R Z1658 u94 94),Z6340,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2784,(R Z7098 u71 71),Z2784,Z2784⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3875,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1077,Z5225,Z1077,Z1077⟩,⟨Z2130,(R Z6724 u108 108),Z2130,Z2130⟩,⟨(R u121 Z2935 121),(R (R Z7243 u30 30) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z602,Z4538,Z602,Z602⟩,⟨Z1214,Z5643,Z1214,Z1214⟩,⟨Z2367,(R Z6896 u71 71),Z2367,Z2367⟩,⟨Z3186,Z7408,Z3186,Z3186⟩⟩,⟨⟨Z751,(R Z4795 u8 8),Z751,Z751⟩,⟨(R u27 Z1397 27),Z6046,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2516 121),(R (R Z6983 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3311,(R Z7532 u108 108),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R (R Z7720 u30 30) u94 94),Z141⟩,⟨Z929,Z5021,Z929,Z929⟩,⟨Z1801,Z6428,Z1801,Z1801⟩,⟨Z2834,(R (R (R Z7127 u30 30) u71 71) u94 94),Z2834,Z2834⟩⟩,⟨⟨Z471,(R Z4006 u8 8),Z471,Z471⟩,⟨Z1111,Z5337,Z1111,Z1111⟩,⟨Z2214,Z6763,Z2214,Z2214⟩,⟨(R u57 Z2955 57),(R Z7300 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z648,Z4686,Z648,Z648⟩,⟨Z1242,Z5761,Z1242,Z1242⟩,⟨(R (R Z2406 u39 39) u45 45),Z6920,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3234,(R (R Z7435 u30 30) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z796,(R Z4821 u8 8),Z796,Z796⟩,⟨(R u91 Z1430 91),Z6092,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2589 u116 116),(R Z7014 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3359,Z7572,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3445,Z7625,(R u1 Z10 1)⟩,⟨Z819,(R Z4869 u8 8),Z819,Z819⟩,⟨(R u27 Z1570 27),(R Z6202 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2657 52),(R (R Z7046 u71 71) u108 108),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z188,Z3750,(R (R Z7797 u104 104) u108 108),Z188⟩,⟨(R u52 Z993 52),Z5099,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u101 Z1895 101),(R (R Z6516 u30 30) u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2866 52),(R Z7181 u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z507,Z4170,Z507,Z507⟩,⟨Z1152,Z5399,Z1152,Z1152⟩,⟨Z2240,Z6823,Z2240,Z2240⟩,⟨(R u52 Z3069 52),(R (R (R Z7346 u30 30) u94 94) u108 108),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4758 u8 8),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1329 u30 30),Z5848,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2436,(R (R Z6948 u30 30) u94 94),Z2436,Z2436⟩,⟨Z3273,Z7476,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R Z7665 u104 104),(R u1 Z37 1)⟩,⟨(R u65 Z868 65),(R Z4891 u8 8),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z1629 u30 30),Z6296,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u101 Z2732 101),(R Z7076 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z297 u102 102),Z3825,Z7840,(R Z297 u102 102)⟩,⟨(R Z1039 u116 116),Z5177,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6632 u108 108),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7213,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z558 91),Z4302,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1197 u71 71),Z5469,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u101 Z2320 101),Z6869,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z7386,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4782 u8 8),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1383 91),Z5982,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2454,Z6968,Z2454,Z2454⟩,⟨Z3295,Z7503,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R (R (R (R Z7705 u30 30) u94 94) u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z913,Z4937,Z913,Z913⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6354,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2794,(R Z7106 u71 71),Z2794,Z2794⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1092,Z5292,Z1092,Z1092⟩,⟨(R u98 Z2148 98),Z6729,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2940 121),Z7260,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4562,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1225 u8 8),Z5675,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2376 u102 102),Z6902,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3196,(R Z7416 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z760,(R Z4799 u8 8),Z760,Z760⟩,⟨(R u27 Z1401 27),Z6056,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2529 121),(R (R Z6987 u30 30) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3315,(R Z7541 u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z165,Z3645,(R (R Z7725 u30 30) u94 94),Z165⟩,⟨Z933,Z5029,Z933,Z933⟩,⟨(R Z1814 u97 97),(R (R Z6452 u30 30) u94 94),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2841,(R Z7142 u71 71),Z2841,Z2841⟩⟩,⟨⟨Z481,(R Z4022 u8 8),Z481,Z481⟩,⟨Z1125,Z5356,Z1125,Z1125⟩,⟨(R Z2221 u108 108),Z6776,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7312 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z665,Z4722,Z665,Z665⟩,⟨Z1246,Z5775,Z1246,Z1246⟩,⟨Z2413,Z6927,Z2413,Z2413⟩,⟨Z3247,(R (R Z7439 u30 30) u94 94),Z3247,Z3247⟩⟩,⟨⟨(R Z803 u8 8),(R Z4834 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1469 u30 30),Z6098,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u52 Z2601 52),(R Z7019 u108 108),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3376,(R (R (R Z7581 u30 30) u94 94) u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R (R Z7636 u30 30) u94 94) u108 108),(R u65 Z20 65)⟩,⟨Z823,(R Z4875 u8 8),Z823,Z823⟩,⟨(R u91 Z1585 91),(R (R Z6250 u30 30) u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2661 52),(R Z7052 u71 71),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z192,Z3762,(R Z7807 u104 104),Z192⟩,⟨(R u52 Z1005 52),Z5124,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1902 101),(R (R Z6530 u30 30) u94 94),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2871 52),Z7188,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z511,Z4206,Z511,Z511⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨Z2244,(R (R (R Z6832 u30 30) u94 94) u108 108),Z2244,Z2244⟩,⟨(R Z3100 u116 116),(R (R Z7351 u30 30) u94 94),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z701,(R Z4762 u8 8),Z701,Z701⟩,⟨(R Z1354 u94 94),Z5853,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2440,Z6953,Z2440,Z2440⟩,⟨Z3277,Z7486,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R Z7670 u108 108),(R u1 Z43 1)⟩,⟨Z883,(R Z4898 u8 8),Z883,Z883⟩,⟨Z1642,(R (R Z6308 u30 30) u94 94),Z1642,Z1642⟩,⟨(R u101 Z2740 101),(R (R (R Z7084 u30 30) u71 71) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3858,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1044,Z5187,Z1044,Z1044⟩,⟨(R u121 Z2096 121),Z6656,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),(R (R Z7227 u30 30) u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z578,Z4354,Z578,Z578⟩,⟨Z1201,Z5491,Z1201,Z1201⟩,⟨Z2341,(R Z6885 u71 71),Z2341,Z2341⟩,⟨(R u121 Z3150 121),Z7395,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z728,(R Z4786 u8 8),Z728,Z728⟩,⟨(R u91 Z1388 91),(R Z6002 u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2465,Z6973,Z2465,Z2465⟩,⟨Z3301,Z7510,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R (R (R Z7710 u30 30) u94 94) u104 104),(R u1 Z99 1)⟩,⟨Z920,Z4969,Z920,Z920⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,⟨(R Z2803 u102 102),(R Z7115 u71 71),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3974 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1096,Z5313,Z1096,Z1096⟩,⟨(R u98 Z2163 98),(R Z6735 u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2944 121),(R Z7275 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4598,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1233,Z5736,Z1233,Z1233⟩,⟨(R Z2381 u102 102),(R (R Z6906 u30 30) u94 94),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3206 u94 94),(R (R Z7423 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4805 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1422 91),Z6068,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2554 52),(R Z7001 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3321,(R Z7551 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z173,Z3689,(R (R Z7732 u30 30) u94 94),Z173⟩,⟨Z959,Z5039,Z959,Z959⟩,⟨Z1823,Z6482,Z1823,Z1823⟩,⟨Z2850,(R (R Z7153 u71 71) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z488,(R Z4038 u8 8),Z488,Z488⟩,⟨Z1133,Z5372,Z1133,Z1133⟩,⟨Z2227,(R (R Z6795 u30 30) u94 94),Z2227,Z2227⟩,⟨(R u121 Z2980 121),(R (R Z7321 u30 30) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z670,(R Z4735 u8 8),Z670,Z670⟩,⟨Z1251,Z5783,Z1251,Z1251⟩,⟨Z2418,Z6932,Z2418,Z2418⟩,⟨Z3259,(R Z7454 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z807,(R Z4847 u8 8),Z807,Z807⟩,⟨(R Z1494 u94 94),(R Z6120 u71 71),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2641 u116 116),Z7024,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3384,(R (R Z7586 u30 30) u94 94),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R (R Z7641 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z827,(R Z4883 u8 8),Z827,Z827⟩,⟨(R u91 Z1592 91),(R Z6264 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2665 52),(R (R Z7061 u71 71) u108 108),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3799,(R Z7820 u108 108),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1018,Z5152,Z1018,Z1018⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6580,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u52 Z2876 52),Z7199,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u91 Z541 91),Z4242,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1176,Z5409,Z1176,Z1176⟩,⟨Z2249,(R (R Z6837 u30 30) u94 94),Z2249,Z2249⟩,⟨Z3105,Z7365,Z3105,Z3105⟩⟩,⟨⟨Z708,(R Z4768 u8 8),Z708,Z708⟩,⟨(R Z1358 u94 94),Z5869,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2444,Z6958,Z2444,Z2444⟩,⟨Z3281,(R Z7493 u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3547,Z7685,(R u98 (R u65 Z65 65) 98)⟩,⟨Z894,(R Z4902 u8 8),Z894,Z894⟩,⟨(R Z1653 u94 94),(R Z6324 u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2753,(R Z7089 u71 71),Z2753,Z2753⟩⟩,⟨⟨Z393,Z3866,Z393,Z393⟩,⟨(R (R Z1067 u5 5) u53 53),Z5199,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u121 Z2109 121),Z6717,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),(R (R Z7239 u30 30) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z586,Z4478,Z586,Z586⟩,⟨Z1206,Z5544,Z1206,Z1206⟩,⟨Z2356,(R (R (R Z6890 u30 30) u71 71) u94 94),Z2356,Z2356⟩,⟨(R Z3180 u30 30),Z7402,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z735,(R Z4791 u8 8),Z735,Z735⟩,⟨(R u91 Z1392 91),Z6034,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6977,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3306,(R (R Z7516 u30 30) u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R (R (R Z7715 u30 30) u94 94) u108 108),(R u65 Z118 65)⟩,⟨Z924,Z5014,Z924,Z924⟩,⟨Z1797,Z6394,Z1797,Z1797⟩,⟨Z2815,(R (R (R Z7122 u30 30) u71 71) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z455,(R Z3990 u8 8),Z455,Z455⟩,⟨Z1102,Z5333,Z1102,Z1102⟩,⟨Z2175,(R Z6745 u71 71),Z2175,Z2175⟩,⟨(R u57 Z2949 57),Z7281,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4662,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1237,Z5749,Z1237,Z1237⟩,⟨Z2392,Z6915,Z2392,Z2392⟩,⟨(R Z3210 u94 94),Z7428,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z778,(R Z4810 u8 8),Z778,Z778⟩,⟨(R u91 Z1426 91),(R Z6076 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z2584 98),Z7007,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3352,Z7559,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z177,Z3694,(R Z7776 u108 108),Z177⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1827,(R (R (R Z6502 u30 30) u94 94) u104 104),Z1827,Z1827⟩,⟨Z2855,(R Z7158 u71 71),Z2855,Z2855⟩⟩,⟨⟨Z495,Z4082,Z495,Z495⟩,⟨(R Z1142 u94 94),Z5378,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2231,Z6804,Z2231,Z2231⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7334,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z675,(R Z4744 u8 8),Z675,Z675⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5793,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2427,Z6937,Z2427,Z2427⟩,⟨Z3265,Z7459,Z3265,Z3265⟩⟩,⟨⟨Z811,(R Z4856 u8 8),Z811,Z811⟩,⟨Z1499,(R (R Z6144 u71 71) u108 108),Z1499,Z1499⟩,⟨(R u52 Z2648 52),Z7029,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3390,Z7602,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z7618,(R u1 Z5 1)⟩,⟨Z816,(R Z4863 u8 8),Z816,Z816⟩,⟨(R u27 Z1564 27),Z6174,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2654 52),(R Z7039 u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z185,Z3724,Z7785,Z185⟩,⟨(R u91 Z982 91),Z5083,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1838 52),(R (R Z6510 u30 30) u94 94),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2863,Z7174,Z2863,Z2863⟩⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,⟨(R Z1147 u94 94),Z5390,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2236,Z6816,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7341,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z684,(R Z4754 u8 8),Z684,Z684⟩,⟨Z1307,Z5828,Z1307,Z1307⟩,⟨Z2433,Z6944,Z2433,Z2433⟩,⟨Z3270,(R Z7472 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3495,Z7657,(R (R u65 Z34 65) u97 97)⟩,⟨(R u65 Z859 65),(R Z4888 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,Z6284,Z1626,Z1626⟩,⟨(R u52 Z2672 52),(R (R (R Z7071 u30 30) u71 71) u94 94),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z294,Z3821,Z7834,Z294⟩,⟨Z1032,Z5172,Z1032,Z1032⟩,⟨(R u101 Z1995 101),(R Z6620 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2889,(R Z7208 u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z554 91),Z4282,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1189,Z5417,Z1189,Z1189⟩,⟨(R u101 Z2313 101),(R (R Z6856 u104 104) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R Z7380 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z719,(R Z4777 u8 8),Z719,Z719⟩,⟨(R u91 Z1380 91),Z5970,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2450,(R Z6964 u108 108),Z2450,Z2450⟩,⟨Z3292,Z7499,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3566,(R (R Z7702 u30 30) u94 94),(R u98 (R u65 Z70 65) 98)⟩,⟨Z909,Z4917,Z909,Z909⟩,⟨(R u98 Z1752 98),Z6342,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2786,(R (R Z7100 u71 71) u108 108),Z2786,Z2786⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3876,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1079,Z5270,Z1079,Z1079⟩,⟨Z2133,Z6725,Z2133,Z2133⟩,⟨(R u121 Z2936 121),(R (R Z7245 u30 30) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z603,Z4542,Z603,Z603⟩,⟨Z1216,Z5665,Z1216,Z1216⟩,⟨Z2368,(R Z6898 u71 71),Z2368,Z2368⟩,⟨Z3187,Z7409,Z3187,Z3187⟩⟩,⟨⟨Z753,(R Z4796 u8 8),Z753,Z753⟩,⟨(R u27 Z1398 27),Z6048,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2519 121),(R (R (R Z6984 u30 30) u94 94) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3312,Z7533,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3620,(R (R Z7721 u30 30) u94 94),(R Z162 u8 8)⟩,⟨Z930,Z5022,Z930,Z930⟩,⟨Z1811,Z6438,Z1811,Z1811⟩,⟨Z2837,(R (R Z7138 u71 71) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z472,(R Z4010 u8 8),Z472,Z472⟩,⟨Z1114,Z5345,Z1114,Z1114⟩,⟨(R Z2217 u108 108),Z6767,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2973 121),Z7307,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z654,Z4690,Z654,Z654⟩,⟨Z1243,Z5765,Z1243,Z1243⟩,⟨Z2409,(R (R Z6921 u30 30) u94 94),Z2409,Z2409⟩,⟨Z3239,(R (R (R Z7436 u30 30) u94 94) u104 104),Z3239,Z3239⟩⟩,⟨⟨(R Z799 u8 8),(R Z4822 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1446,Z6094,Z1446,Z1446⟩,⟨Z2594,(R Z7015 u104 104),Z2594,Z2594⟩,⟨Z3372,Z7575,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z7631,(R u1 Z15 1)⟩,⟨Z820,(R Z4871 u8 8),Z820,Z820⟩,⟨(R u27 Z1571 27),(R Z6206 u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2658 52),(R Z7047 u71 71),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z189,Z3754,(R (R Z7798 u104 104) u108 108),Z189⟩,⟨Z1001,Z5100,Z1001,Z1001⟩,⟨(R u101 Z1896 101),(R (R Z6522 u30 30) u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2867,Z7182,Z2867,Z2867⟩⟩,⟨⟨Z508,Z4174,Z508,Z508⟩,⟨Z1154,Z5400,Z1154,Z1154⟩,⟨Z2241,Z6827,Z2241,Z2241⟩,⟨(R u52 Z3072 52),(R (R Z7347 u30 30) u94 94),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4759 u8 8),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1330 u30 30),Z5849,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2437,Z6950,Z2437,Z2437⟩,⟨Z3274,Z7477,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z7666 u104 104),(R u1 Z38 1)⟩,⟨(R u65 Z872 65),(R Z4892 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1630 u30 30),Z6298,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u101 Z2734 101),(R Z7079 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z298 u102 102),Z3830,Z7852,(R Z298 u102 102)⟩,⟨(R Z1040 u116 116),Z5180,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2028,(R Z6636 u108 108),Z2028,Z2028⟩,⟨(R (R Z2908 u104 104) u116 116),Z7214,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z560,Z4314,Z560,Z560⟩,⟨(R Z1198 u71 71),Z5488,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u101 Z2322 101),Z6871,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),Z7387,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4783 u8 8),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1384 91),Z5984,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2455,Z6969,Z2455,Z2455⟩,⟨Z3297,(R Z7504 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R (R (R Z7706 u30 30) u94 94) u104 104),(R u1 Z90 1)⟩,⟨Z914,Z4945,Z914,Z914⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6356,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2797,(R (R (R Z7107 u30 30) u71 71) u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1093,Z5294,Z1093,Z1093⟩,⟨(R u98 Z2152 98),Z6730,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2941 121),Z7262,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4566,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1227 u8 8),Z5677,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2377 u102 102),Z6903,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3198,Z7417,Z3198,Z3198⟩⟩,⟨⟨Z763,(R Z4800 u8 8),Z763,Z763⟩,⟨(R u27 Z1403 27),(R (R Z6058 u30 30) u94 94),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2532 121),(R (R Z6989 u30 30) u94 94),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3316,(R Z7546 u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3647,(R (R Z7726 u30 30) u94 94),(R Z166 u8 8)⟩,⟨Z934,Z5033,Z934,Z934⟩,⟨(R Z1815 u97 97),(R Z6462 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2843,(R Z7143 u71 71),Z2843,Z2843⟩⟩,⟨⟨Z483,(R Z4026 u8 8),Z483,Z483⟩,⟨Z1127,Z5359,Z1127,Z1127⟩,⟨Z2222,(R (R Z6782 u30 30) u94 94),Z2222,Z2222⟩,⟨(R u121 Z2977 121),Z7314,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z666,Z4726,Z666,Z666⟩,⟨Z1247,Z5776,Z1247,Z1247⟩,⟨Z2414,Z6929,Z2414,Z2414⟩,⟨Z3251,(R (R Z7441 u30 30) u94 94),Z3251,Z3251⟩⟩,⟨⟨Z804,(R Z4842 u8 8),Z804,Z804⟩,⟨(R Z1470 u30 30),Z6100,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u52 Z2604 52),(R Z7020 u108 108),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3378,(R (R Z7582 u30 30) u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R (R Z7637 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z824,(R Z4876 u8 8),Z824,Z824⟩,⟨(R u91 Z1586 91),(R (R Z6252 u30 30) u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2662 52),(R Z7056 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z193,Z3763,(R Z7809 u104 104),Z193⟩,⟨(R u52 Z1008 52),Z5149,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1903 101),(R (R Z6532 u30 30) u94 94),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u52 Z2872 52),(R (R Z7191 u30 30) u94 94),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4210,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1167,Z5404,Z1167,Z1167⟩,⟨Z2245,(R (R Z6833 u30 30) u94 94),Z2245,Z2245⟩,⟨(R Z3101 u108 108),(R (R Z7352 u30 30) u94 94),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z702,(R Z4764 u8 8),Z702,Z702⟩,⟨(R Z1355 u94 94),Z5854,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2441,Z6954,Z2441,Z2441⟩,⟨Z3278,Z7489,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,Z7673,(R u65 Z62 65)⟩,⟨Z884,(R Z4899 u8 8),Z884,Z884⟩,⟨Z1649,Z6316,Z1649,Z1649⟩,⟨(R u101 Z2742 101),(R Z7086 u71 71),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3860,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1063 u5 5),Z5189,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u121 Z2100 121),(R Z6713 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2917 57),Z7229,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z579,Z4398,Z579,Z579⟩,⟨Z1202,Z5492,Z1202,Z1202⟩,⟨Z2342,(R Z6886 u71 71),Z2342,Z2342⟩,⟨Z3155,Z7398,Z3155,Z3155⟩⟩,⟨⟨Z729,(R Z4787 u8 8),Z729,Z729⟩,⟨(R u91 Z1389 91),Z6020,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2471,(R Z6974 u104 104),Z2471,Z2471⟩,⟨Z3302,(R (R Z7513 u30 30) u94 94),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R (R (R Z7711 u30 30) u94 94) u104 104),(R u1 Z101 1)⟩,⟨Z921,Z4983,Z921,Z921⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6370 u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2804 u102 102),(R (R (R Z7119 u30 30) u71 71) u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3978 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1098,Z5317,Z1098,Z1098⟩,⟨(R Z2166 u108 108),(R (R (R Z6737 u30 30) u71 71) u94 94),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7276 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z618,Z4626,Z618,Z618⟩,⟨Z1234,Z5737,Z1234,Z1234⟩,⟨Z2382,(R Z6910 u108 108),Z2382,Z2382⟩,⟨(R Z3207 u94 94),Z7425,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z775 u71 71),(R Z4806 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1423 91),(R Z6070 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z2573 98),(R Z7002 u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3326,Z7552,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z174,Z3690,(R (R Z7769 u104 104) u108 108),Z174⟩,⟨(R u91 Z964 91),Z5051,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1824 52),Z6484,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2852,(R (R Z7155 u71 71) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z489,(R Z4042 u8 8),Z489,Z489⟩,⟨Z1134,Z5374,Z1134,Z1134⟩,⟨Z2228,Z6797,Z2228,Z2228⟩,⟨(R u121 Z2981 121),Z7326,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,(R Z4736 u8 8),Z671,Z671⟩,⟨Z1252,Z5785,Z1252,Z1252⟩,⟨Z2420,Z6933,Z2420,Z2420⟩,⟨Z3260,Z7455,Z3260,Z3260⟩⟩,⟨⟨Z808,(R Z4848 u8 8),Z808,Z808⟩,⟨(R Z1495 u94 94),(R (R (R Z6126 u30 30) u71 71) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2642 u116 116),Z7025,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3385,(R (R Z7587 u30 30) u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,(R (R Z7642 u30 30) u94 94),(R u65 Z26 65)⟩,⟨Z828,(R Z4884 u8 8),Z828,Z828⟩,⟨(R u91 Z1596 91),(R Z6266 u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2666 52),(R Z7062 u71 71),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u38 Z267 38),Z3810,(R Z7821 u108 108),(R u38 Z267 38)⟩,⟨Z1021,Z5153,Z1021,Z1021⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z6602 u104 104) u108 108),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u52 Z2877 52),Z7200,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u91 Z544 91),Z4246,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1178,Z5412,Z1178,Z1178⟩,⟨(R u101 Z2304 101),(R (R Z6838 u30 30) u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),Z7367,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z710,(R Z4770 u8 8),Z710,Z710⟩,⟨(R u27 Z1363 27),Z5870,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2446,Z6959,Z2446,Z2446⟩,⟨Z3282,(R Z7494 u108 108),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R (R (R Z7697 u30 30) u94 94) u104 104),(R u65 Z66 65)⟩,⟨Z896,(R Z4903 u8 8),Z896,Z896⟩,⟨(R Z1654 u94 94),Z6326,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2768,(R Z7092 u71 71),Z2768,Z2768⟩⟩,⟨⟨Z396,Z3868,Z396,Z396⟩,⟨Z1069,Z5201,Z1069,Z1069⟩,⟨(R Z2112 u97 97),Z6718,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2932 121),(R (R (R Z7240 u30 30) u94 94) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z588,Z4490,Z588,Z588⟩,⟨Z1208,Z5547,Z1208,Z1208⟩,⟨Z2361,(R Z6892 u71 71),Z2361,Z2361⟩,⟨(R Z3181 u30 30),(R Z7404 u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z739,(R Z4792 u8 8),Z739,Z739⟩,⟨(R u91 Z1393 91),Z6038,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2485 u104 104),Z6979,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3307,(R (R Z7517 u30 30) u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R (R (R Z7716 u30 30) u94 94) u108 108),(R u65 Z129 65)⟩,⟨Z925,Z5017,Z925,Z925⟩,⟨Z1798,Z6402,Z1798,Z1798⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R (R Z7123 u30 30) u71 71) u94 94),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z459,(R Z3994 u8 8),Z459,Z459⟩,⟨Z1105,Z5334,Z1105,Z1105⟩,⟨Z2195,(R Z6746 u71 71),Z2195,Z2195⟩,⟨(R u57 Z2950 57),Z7282,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4666,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1239,Z5750,Z1239,Z1239⟩,⟨Z2401,Z6917,Z2401,Z2401⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩,⟨⟨Z780,(R Z4814 u8 8),Z780,Z780⟩,⟨(R u91 Z1427 91),Z6080,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2585,Z7008,Z2585,Z2585⟩,⟨Z3353,Z7565,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z180,Z3696,(R Z7779 u108 108),Z180⟩,⟨(R u91 Z973 91),Z5072,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 Z1828 52),(R (R (R Z6503 u30 30) u94 94) u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2856,(R Z7160 u71 71),Z2856,Z2856⟩⟩,⟨⟨Z497,Z4098,Z497,Z497⟩,⟨(R Z1143 u94 94),Z5379,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2232,(R (R Z6807 u30 30) u94 94),Z2232,Z2232⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7336 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z676,(R Z4747 u8 8),Z676,Z676⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5799,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2429,(R Z6939 u108 108),Z2429,Z2429⟩,⟨Z3266,Z7460,Z3266,Z3266⟩⟩,⟨⟨Z812,(R Z4857 u8 8),Z812,Z812⟩,⟨(R u27 Z1554 27),(R Z6148 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2649 52),Z7030,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3412,Z7603,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,Z7620,(R u1 Z6 1)⟩,⟨Z817,(R Z4864 u8 8),Z817,Z817⟩,⟨(R u27 Z1565 27),Z6176,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2655 52),(R (R (R Z7042 u30 30) u71 71) u94 94),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z186,Z3727,Z7788,Z186⟩,⟨Z985,Z5084,Z985,Z985⟩,⟨(R u98 Z1848 98),(R (R Z6512 u30 30) u94 94),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u52 Z2864 52),Z7175,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z504,Z4162,Z504,Z504⟩,⟨Z1148,Z5393,Z1148,Z1148⟩,⟨Z2237,(R (R Z6818 u30 30) u94 94),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7344 u30 30) u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z686,(R Z4756 u8 8),Z686,Z686⟩,⟨Z1321,Z5843,Z1321,Z1321⟩,⟨Z2434,Z6945,Z2434,Z2434⟩,⟨Z3271,(R Z7473 u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R (R Z7660 u104 104) u108 108),Z35⟩,⟨(R u65 Z862 65),(R Z4889 u8 8),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R Z1627 u30 30),Z6286,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u52 Z2673 52),(R Z7073 u71 71),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,Z7835,(R Z295 u102 102)⟩,⟨(R Z1037 u116 116),Z5174,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1996 101),(R Z6622 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2894,Z7209,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z555 91),Z4290,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1195 u71 71),Z5427,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u101 Z2316 101),(R Z6866 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z7383,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4780 u8 8),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1381 91),Z5974,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2452,Z6965,Z2452,Z2452⟩,⟨Z3293,Z7500,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3568,(R (R Z7703 u30 30) u94 94),(R u98 (R u65 Z71 65) 98)⟩,⟨Z910,Z4921,Z910,Z910⟩,⟨(R u98 Z1758 98),Z6344,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2790,(R Z7101 u71 71),Z2790,Z2790⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3879,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1089,Z5273,Z1089,Z1089⟩,⟨(R Z2139 u34 34),Z6726,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u121 Z2938 121),(R (R Z7247 u30 30) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z608,Z4546,Z608,Z608⟩,⟨Z1219,Z5668,Z1219,Z1219⟩,⟨Z2371,(R Z6899 u71 71),Z2371,Z2371⟩,⟨Z3192,(R (R Z7412 u30 30) u94 94),Z3192,Z3192⟩⟩,⟨⟨Z754,(R Z4797 u8 8),Z754,Z754⟩,⟨(R u27 Z1399 27),Z6050,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2523 121),(R (R (R Z6985 u30 30) u94 94) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3313,Z7534,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3642,(R (R Z7722 u30 30) u94 94),(R Z163 u8 8)⟩,⟨Z931,Z5023,Z931,Z931⟩,⟨(R Z1812 u97 97),Z6444,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2839,(R Z7139 u71 71),Z2839,Z2839⟩⟩,⟨⟨Z475,(R Z4014 u8 8),Z475,Z475⟩,⟨Z1122,Z5353,Z1122,Z1122⟩,⟨(R Z2219 u108 108),(R (R Z6768 u30 30) u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z7309 u30 30) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z657,Z4710,Z657,Z657⟩,⟨Z1244,Z5770,Z1244,Z1244⟩,⟨Z2411,(R Z6925 u108 108),Z2411,Z2411⟩,⟨Z3245,(R (R (R Z7437 u30 30) u94 94) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R Z801 u8 8),(R Z4823 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1447,Z6095,Z1447,Z1447⟩,⟨(R u52 Z2597 52),(R Z7016 u108 108),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3373,(R (R Z7579 u30 30) u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3454,(R (R Z7634 u30 30) u94 94),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z821,(R Z4872 u8 8),Z821,Z821⟩,⟨(R u91 Z1580 91),Z6228,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2659 52),(R Z7050 u71 71),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z190,Z3756,(R (R Z7802 u104 104) u108 108),Z190⟩,⟨(R u52 Z1002 52),Z5111,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1897 101),(R (R Z6524 u30 30) u94 94),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2869,Z7185,Z2869,Z2869⟩⟩,⟨⟨Z509,Z4178,Z509,Z509⟩,⟨Z1155,Z5401,Z1155,Z1155⟩,⟨Z2242,(R (R Z6830 u30 30) u94 94),Z2242,Z2242⟩,⟨Z3075,(R (R Z7348 u30 30) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z698,(R Z4760 u8 8),Z698,Z698⟩,⟨Z1347,Z5850,Z1347,Z1347⟩,⟨Z2438,(R Z6951 u104 104),Z2438,Z2438⟩,⟨Z3275,Z7480,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R Z7667 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z875 65),(R Z4894 u8 8),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1640,Z6304,Z1640,Z1640⟩,⟨(R u101 Z2736 101),(R Z7080 u71 71),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3841,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1041 u116 116),Z5183,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z6642 u108 108),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7216 u30 30) u94 94),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z565,Z4318,Z565,Z565⟩,⟨(R Z1199 u71 71),Z5489,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2325,Z6877,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z7389,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,(R Z4784 u8 8),Z724,Z724⟩,⟨(R u91 Z1385 91),(R (R Z5986 u30 30) u94 94),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2458,Z6970,Z2458,Z2458⟩,⟨Z3298,Z7506,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R (R (R Z7707 u30 30) u94 94) u104 104),(R u1 Z91 1)⟩,⟨Z916,Z4956,Z916,Z916⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6358 u30 30) u94 94),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2800 u102 102),(R Z7109 u71 71),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1094,Z5295,Z1094,Z1094⟩,⟨(R u98 Z2160 98),(R Z6731 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2942 121),(R Z7269 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4574,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1230,Z5734,Z1230,Z1230⟩,⟨(R Z2379 u102 102),Z6904,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3201,Z7420,Z3201,Z3201⟩⟩,⟨⟨(R Z771 u71 71),(R Z4802 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1404 27),(R (R Z6060 u30 30) u94 94),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2537 u97 97),(R (R Z6990 u30 30) u94 94),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3317,(R Z7549 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3649,(R (R Z7730 u30 30) u94 94),(R Z167 u8 8)⟩,⟨Z935,Z5036,Z935,Z935⟩,⟨(R Z1817 u97 97),(R Z6464 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2847,(R (R Z7149 u71 71) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z484,(R Z4030 u8 8),Z484,Z484⟩,⟨Z1128,Z5366,Z1128,Z1128⟩,⟨Z2224,Z6787,Z2224,Z2224⟩,⟨(R u121 Z2978 121),Z7317,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z668,Z4730,Z668,Z668⟩,⟨Z1249,Z5779,Z1249,Z1249⟩,⟨Z2415,Z6930,Z2415,Z2415⟩,⟨Z3257,(R (R Z7442 u30 30) u94 94),Z3257,Z3257⟩⟩,⟨⟨Z805,(R Z4845 u8 8),Z805,Z805⟩,⟨Z1487,(R Z6110 u71 71),Z1487,Z1487⟩,⟨Z2632,(R Z7021 u108 108),Z2632,Z2632⟩,⟨Z3380,(R (R Z7583 u30 30) u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R (R Z7638 u30 30) u94 94),(R u65 Z22 65)⟩,⟨Z825,(R Z4879 u8 8),Z825,Z825⟩,⟨(R u91 Z1590 91),Z6258,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2663 52),(R (R (R Z7057 u30 30) u71 71) u94 94),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3793,(R Z7811 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1010,Z5150,Z1010,Z1010⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z6570 u104 104),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2873,Z7196,Z2873,Z2873⟩⟩,⟨⟨(R u27 Z522 27),Z4214,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1170,Z5405,Z1170,Z1170⟩,⟨Z2247,(R (R Z6834 u30 30) u94 94),Z2247,Z2247⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7363 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z704,(R Z4765 u8 8),Z704,Z704⟩,⟨(R Z1356 u94 94),Z5857,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2442,Z6956,Z2442,Z2442⟩,⟨Z3279,(R (R Z7490 u30 30) u94 94),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z7675,(R u65 Z63 65)⟩,⟨Z885,(R Z4900 u8 8),Z885,Z885⟩,⟨Z1651,(R Z6318 u104 104),Z1651,Z1651⟩,⟨(R u101 Z2745 101),(R (R Z7087 u71 71) u104 104),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z390,Z3861,Z390,Z390⟩,⟨(R (R Z1065 u5 5) u53 53),Z5196,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u121 Z2102 121),Z6714,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z7232,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z580,Z4406,Z580,Z580⟩,⟨Z1203,Z5493,Z1203,Z1203⟩,⟨Z2345,(R Z6887 u71 71),Z2345,Z2345⟩,⟨Z3158,Z7399,Z3158,Z3158⟩⟩,⟨⟨Z732,(R Z4788 u8 8),Z732,Z732⟩,⟨(R u91 Z1390 91),(R Z6030 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2477,(R Z6975 u108 108),Z2477,Z2477⟩,⟨Z3303,(R (R (R Z7514 u30 30) u94 94) u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R (R (R Z7712 u30 30) u94 94) u108 108),(R u65 Z116 65)⟩,⟨Z922,Z5008,Z922,Z922⟩,⟨(R (R Z1787 u33 33) u39 39),Z6380,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2805 u102 102),(R (R (R (R Z7120 u30 30) u71 71) u94 94) u104 104),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3982 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1099,Z5320,Z1099,Z1099⟩,⟨Z2170,(R (R Z6741 u71 71) u108 108),Z2170,Z2170⟩,⟨Z2946,Z7278,Z2946,Z2946⟩⟩,⟨⟨Z621,Z4650,Z621,Z621⟩,⟨Z1235,Z5747,Z1235,Z1235⟩,⟨Z2388,Z6911,Z2388,Z2388⟩,⟨(R Z3208 u94 94),(R Z7426 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4807 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1424 91),(R Z6072 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2574,Z7003,Z2574,Z2574⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3691,(R Z7770 u104 104),Z175⟩,⟨(R u91 Z967 91),Z5053,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1825,Z6488,Z1825,Z1825⟩,⟨Z2853,(R (R Z7156 u71 71) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z491,(R Z4046 u8 8),Z491,Z491⟩,⟨Z1137,Z5376,Z1137,Z1137⟩,⟨Z2229,Z6800,Z2229,Z2229⟩,⟨(R u121 Z2982 121),Z7329,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z672,(R Z4737 u8 8),Z672,Z672⟩,⟨Z1253,Z5789,Z1253,Z1253⟩,⟨Z2421,Z6934,Z2421,Z2421⟩,⟨Z3262,Z7456,Z3262,Z3262⟩⟩,⟨⟨Z809,(R Z4852 u8 8),Z809,Z809⟩,⟨(R Z1496 u94 94),(R (R (R Z6128 u30 30) u71 71) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2644 u116 116),Z7026,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3386,(R Z7598 u108 108),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7653 u108 108),(R u65 Z28 65)⟩,⟨Z829,(R Z4885 u8 8),Z829,Z829⟩,⟨(R u91 Z1597 91),Z6270,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2667 52),(R Z7065 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3813,(R Z7822 u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨Z1026,Z5154,Z1026,Z1026⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z6606 u104 104),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u52 Z2878 52),Z7203,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u91 Z546 91),Z4250,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1181,Z5414,Z1181,Z1181⟩,⟨(R u101 Z2307 101),(R Z6848 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),(R Z7374 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z712,(R Z4772 u8 8),Z712,Z712⟩,⟨(R u27 Z1377 27),Z5871,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2447,(R (R Z6960 u30 30) u94 94),Z2447,Z2447⟩,⟨Z3283,Z7495,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,(R (R (R Z7698 u30 30) u94 94) u108 108),(R u65 Z67 65)⟩,⟨Z898,Z4905,Z898,Z898⟩,⟨(R Z1655 u94 94),Z6328,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2775 u53 53),(R Z7094 u71 71),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R Z400 u71 71),Z3873,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1070,Z5205,Z1070,Z1070⟩,⟨Z2117,Z6719,Z2117,Z2117⟩,⟨(R u121 Z2933 121),(R (R (R Z7241 u30 30) u94 94) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z592,Z4526,Z592,Z592⟩,⟨Z1210,Z5581,Z1210,Z1210⟩,⟨Z2362,(R (R Z6894 u71 71) u108 108),Z2362,Z2362⟩,⟨(R Z3182 u30 30),Z7405,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z742,(R Z4793 u8 8),Z742,Z742⟩,⟨Z1394,Z6040,Z1394,Z1394⟩,⟨(R (R Z2486 u104 104) u108 108),Z6980,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3308,(R (R Z7519 u30 30) u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R (R (R Z7717 u30 30) u94 94) u108 108),(R u65 Z130 65)⟩,⟨Z927,Z5018,Z927,Z927⟩,⟨Z1799,(R (R Z6406 u30 30) u94 94),Z1799,Z1799⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R (R Z7125 u30 30) u71 71) u94 94),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z462,(R Z3998 u8 8),Z462,Z462⟩,⟨Z1107,Z5335,Z1107,Z1107⟩,⟨Z2196,(R (R Z6753 u30 30) u94 94),Z2196,Z2196⟩,⟨(R u57 Z2952 57),Z7290,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,Z4678,Z645,Z645⟩,⟨Z1240,Z5751,Z1240,Z1240⟩,⟨(R (R Z2403 u39 39) u45 45),Z6918,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3219,Z7431,Z3219,Z3219⟩⟩,⟨⟨Z783,(R Z4819 u8 8),Z783,Z783⟩,⟨(R u91 Z1428 91),Z6082,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z2586 98),(R (R Z7009 u104 104) u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3355,Z7566,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z181,Z3708,(R Z7781 u108 108),Z181⟩,⟨(R u91 Z977 91),Z5078,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1835 52),(R (R (R Z6504 u30 30) u94 94) u104 104),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2857,(R Z7161 u71 71),Z2857,Z2857⟩⟩,⟨⟨Z498,Z4126,Z498,Z498⟩,⟨Z1144,Z5382,Z1144,Z1144⟩,⟨Z2233,(R Z6811 u108 108),Z2233,Z2233⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7337,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z678,(R Z4751 u8 8),Z678,Z678⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5813,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2430,Z6940,Z2430,Z2430⟩,⟨Z3267,(R Z7468 u108 108),Z3267,Z3267⟩⟩,⟨⟨Z813,(R Z4858 u8 8),Z813,Z813⟩,⟨(R u27 Z1558 27),(R Z6160 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2651 52),Z7034,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3413,(R Z7612 u108 108),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,Z7621,(R u1 Z9 1)⟩,⟨Z818,(R Z4865 u8 8),Z818,Z818⟩,⟨(R u27 Z1566 27),(R (R Z6190 u30 30) u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2656 52),(R Z7044 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z187,Z3729,Z7794,Z187⟩,⟨Z989,Z5085,Z989,Z989⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z6514 u30 30) u94 94),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2865 52),(R (R Z7177 u30 30) u94 94),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,⟨Z1151,Z5394,Z1151,Z1151⟩,⟨Z2239,(R Z6821 u104 104),Z2239,Z2239⟩,⟨(R u52 Z3066 52),(R (R (R Z7345 u30 30) u94 94) u104 104),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z689,(R Z4757 u8 8),Z689,Z689⟩,⟨(R Z1328 u30 30),Z5847,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2435,Z6947,Z2435,Z2435⟩,⟨Z3272,Z7474,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R Z7664 u104 104),(R u1 Z36 1)⟩,⟨(R u65 Z866 65),(R Z4890 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1628 u30 30),Z6294,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u101 Z2729 101),(R (R Z7075 u71 71) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z296 u102 102),Z3824,Z7836,(R Z296 u102 102)⟩,⟨(R Z1038 u116 116),Z5175,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1998 101),(R Z6628 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2900,Z7210,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z557 91),Z4298,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1196,Z5457,Z1196,Z1196⟩,⟨(R u101 Z2317 101),(R Z6867 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z7385,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4781 u8 8),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1382 91),Z5978,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2453,Z6966,Z2453,Z2453⟩,⟨Z3294,(R (R Z7501 u30 30) u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R (R Z7704 u30 30) u94 94),Z88⟩,⟨Z911,Z4930,Z911,Z911⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6350,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2792,(R Z7104 u71 71),Z2792,Z2792⟩⟩,⟨⟨(R Z405 u104 104),Z3880,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1091,Z5282,Z1091,Z1091⟩,⟨(R Z2143 u34 34),Z6728,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z2939 121),Z7259,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z612,Z4550,Z612,Z612⟩,⟨(R Z1224 u8 8),Z5674,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2374,(R Z6900 u71 71),Z2374,Z2374⟩,⟨Z3195,Z7414,Z3195,Z3195⟩⟩,⟨⟨Z757,(R Z4798 u8 8),Z757,Z757⟩,⟨(R u27 Z1400 27),Z6052,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2525 121),(R (R Z6986 u30 30) u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3314,Z7538,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3644,(R (R Z7724 u30 30) u94 94),(R Z164 u8 8)⟩,⟨Z932,Z5026,Z932,Z932⟩,⟨(R Z1813 u97 97),(R (R Z6450 u30 30) u94 94),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2840,(R Z7140 u71 71),Z2840,Z2840⟩⟩,⟨⟨Z480,(R Z4018 u8 8),Z480,Z480⟩,⟨Z1124,Z5354,Z1124,Z1124⟩,⟨(R Z2220 u108 108),Z6773,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2975 121),Z7311,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z660,Z4714,Z660,Z660⟩,⟨Z1245,Z5771,Z1245,Z1245⟩,⟨Z2412,Z6926,Z2412,Z2412⟩,⟨Z3246,(R (R Z7438 u30 30) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R Z802 u8 8),(R Z4831 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1468 u30 30),Z6096,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u52 Z2600 52),(R Z7017 u108 108),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3375,(R (R (R Z7580 u30 30) u94 94) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R (R (R Z7635 u30 30) u94 94) u104 104),(R u65 Z19 65)⟩,⟨Z822,(R Z4874 u8 8),Z822,Z822⟩,⟨(R u91 Z1584 91),Z6242,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2660 52),(R Z7051 u71 71),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z191,Z3757,(R Z7803 u104 104),Z191⟩,⟨(R u52 Z1004 52),Z5120,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1901 101),(R (R Z6525 u30 30) u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2870 52),Z7186,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z510,Z4182,Z510,Z510⟩,⟨Z1158,Z5402,Z1158,Z1158⟩,⟨Z2243,(R (R (R Z6831 u30 30) u94 94) u104 104),Z2243,Z2243⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7350 u30 30) u94 94),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z699,(R Z4761 u8 8),Z699,Z699⟩,⟨Z1353,Z5851,Z1353,Z1353⟩,⟨Z2439,(R Z6952 u108 108),Z2439,Z2439⟩,⟨Z3276,Z7482,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z7668 u108 108),(R u1 Z41 1)⟩,⟨Z878,(R Z4895 u8 8),Z878,Z878⟩,⟨Z1641,(R (R Z6306 u30 30) u94 94),Z1641,Z1641⟩,⟨(R u101 Z2738 101),(R Z7082 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3854,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1042,Z5184,Z1042,Z1042⟩,⟨(R u121 Z2093 121),Z6654,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7221,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z576,Z4346,Z576,Z576⟩,⟨(R Z1200 u71 71),Z5490,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2329,(R Z6884 u71 71),Z2329,Z2329⟩,⟨(R u121 Z3149 121),Z7391,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z726,(R Z4785 u8 8),Z726,Z726⟩,⟨(R u91 Z1387 91),(R Z5998 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2464,(R (R Z6971 u30 30) u94 94),Z2464,Z2464⟩,⟨Z3299,Z7509,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R (R (R Z7709 u30 30) u94 94) u104 104),(R u1 Z92 1)⟩,⟨Z918,Z4962,Z918,Z918⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6366,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2802 u102 102),(R Z7112 u71 71),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1095,Z5309,Z1095,Z1095⟩,⟨(R u98 Z2161 98),(R Z6734 u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2943 121),(R Z7272 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4578,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1232,Z5735,Z1232,Z1232⟩,⟨(R Z2380 u102 102),Z6905,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3205,Z7421,Z3205,Z3205⟩⟩,⟨⟨(R Z772 u71 71),(R Z4804 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1421 91),Z6066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,(R (R Z6991 u30 30) u94 94),Z2541,Z2541⟩,⟨Z3319,(R Z7550 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z172,Z3651,(R (R Z7731 u30 30) u94 94),Z172⟩,⟨(R u27 Z941 27),Z5038,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,Z6472,Z1818,Z1818⟩,⟨Z2849,(R (R Z7152 u71 71) u108 108),Z2849,Z2849⟩⟩,⟨⟨Z485,(R Z4034 u8 8),Z485,Z485⟩,⟨Z1131,Z5370,Z1131,Z1131⟩,⟨Z2226,Z6793,Z2226,Z2226⟩,⟨(R u121 Z2979 121),Z7320,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z669,(R Z4733 u8 8),Z669,Z669⟩,⟨Z1250,Z5780,Z1250,Z1250⟩,⟨Z2416,Z6931,Z2416,Z2416⟩,⟨Z3258,(R (R Z7443 u30 30) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z806,(R Z4846 u8 8),Z806,Z806⟩,⟨Z1493,(R Z6116 u71 71),Z1493,Z1493⟩,⟨Z2639,Z7022,Z2639,Z2639⟩,⟨Z3382,(R (R Z7585 u30 30) u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R (R Z7640 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z826,(R Z4882 u8 8),Z826,Z826⟩,⟨(R u91 Z1591 91),(R Z6262 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2664 52),(R Z7059 u71 71),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3795,(R Z7818 u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1016,Z5151,Z1016,Z1016⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z6574 u108 108),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2875,Z7197,Z2875,Z2875⟩⟩,⟨⟨(R u27 Z531 27),Z4230,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1175,Z5408,Z1175,Z1175⟩,⟨Z2248,(R (R Z6836 u30 30) u94 94),Z2248,Z2248⟩,⟨(R (R Z3103 u108 108) u116 116),Z7364,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z706,(R Z4766 u8 8),Z706,Z706⟩,⟨Z1357,Z5863,Z1357,Z1357⟩,⟨Z2443,Z6957,Z2443,Z2443⟩,⟨Z3280,Z7492,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7676,(R u65 Z64 65)⟩,⟨Z890,(R Z4901 u8 8),Z890,Z890⟩,⟨Z1652,(R Z6322 u108 108),Z1652,Z1652⟩,⟨(R u101 Z2746 101),(R (R Z7088 u71 71) u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,⟨(R (R Z1066 u5 5) u53 53),Z5198,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u121 Z2106 121),Z6715,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z7235,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z583,Z4446,Z583,Z583⟩,⟨Z1205,Z5532,Z1205,Z1205⟩,⟨Z2348,(R Z6889 u71 71),Z2348,Z2348⟩,⟨Z3172,(R (R Z7400 u30 30) u94 94),Z3172,Z3172⟩⟩,⟨⟨Z733,(R Z4789 u8 8),Z733,Z733⟩,⟨(R u91 Z1391 91),(R Z6032 u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6976,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3305,(R (R (R Z7515 u30 30) u94 94) u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R (R (R Z7713 u30 30) u94 94) u108 108),(R u65 Z117 65)⟩,⟨Z923,Z5013,Z923,Z923⟩,⟨(R (R Z1788 u33 33) u39 39),Z6392,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2806,(R (R (R (R Z7121 u30 30) u71 71) u94 94) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),(R Z3986 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1101,Z5328,Z1101,Z1101⟩,⟨Z2172,(R Z6742 u71 71),Z2172,Z2172⟩,⟨(R u57 Z2947 57),Z7280,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4658,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1236,Z5748,Z1236,Z1236⟩,⟨Z2389,Z6914,Z2389,Z2389⟩,⟨(R Z3209 u94 94),(R Z7427 u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z777,(R Z4808 u8 8),Z777,Z777⟩,⟨(R u91 Z1425 91),(R Z6074 u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u98 Z2577 98),Z7006,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3351,Z7555,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z176,Z3692,(R Z7775 u104 104),Z176⟩,⟨(R u91 Z970 91),Z5065,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u52 Z1826 52),(R (R (R Z6501 u30 30) u94 94) u104 104),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2854,(R (R Z7157 u71 71) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z492,Z4058,Z492,Z492⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,⟨Z2998,(R (R Z7332 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z673,(R Z4741 u8 8),Z673,Z673⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5790,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2424,(R (R Z6935 u30 30) u94 94),Z2424,Z2424⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨Z810,(R Z4855 u8 8),Z810,Z810⟩,⟨(R Z1498 u94 94),(R (R Z6138 u71 71) u104 104),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2645 u116 116),Z7028,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3388,Z7599,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,Z7654,(R u65 Z29 65)⟩,⟨Z830,(R Z4886 u8 8),Z830,Z830⟩,⟨(R u91 Z1598 91),Z6272,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2668 52),(R Z7068 u71 71),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z285,Z3817,(R Z7826 u108 108),Z285⟩,⟨Z1027,Z5165,Z1027,Z1027⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6612 u104 104),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2879,(R (R Z7204 u30 30) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z548 91),Z4254,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1183,Z5415,Z1183,Z1183⟩,⟨(R u101 Z2310 101),(R Z6849 u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),(R Z7377 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z715,(R Z4775 u8 8),Z715,Z715⟩,⟨(R u91 Z1378 91),Z5872,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2448,Z6962,Z2448,Z2448⟩,⟨Z3284,Z7496,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3563,(R (R Z7699 u30 30) u94 94),(R u98 (R u65 Z68 65) 98)⟩,⟨Z904,Z4907,Z904,Z904⟩,⟨(R Z1656 u94 94),Z6338,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2783,(R (R (R Z7096 u30 30) u71 71) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3874,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1073,Z5206,Z1073,Z1073⟩,⟨Z2129,(R (R Z6720 u30 30) u94 94),Z2129,Z2129⟩,⟨(R u121 Z2934 121),(R (R Z7242 u30 30) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z596,Z4530,Z596,Z596⟩,⟨Z1212,Z5634,Z1212,Z1212⟩,⟨Z2365,(R Z6895 u71 71),Z2365,Z2365⟩,⟨(R Z3184 u30 30),Z7406,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z749,(R Z4794 u8 8),Z749,Z749⟩,⟨(R u27 Z1395 27),Z6042,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6981,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3310,(R (R Z7521 u30 30) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3616,(R (R Z7718 u30 30) u94 94),(R Z139 u71 71)⟩,⟨Z928,Z5019,Z928,Z928⟩,⟨Z1800,(R Z6418 u104 104),Z1800,Z1800⟩,⟨Z2833,(R (R (R Z7126 u30 30) u71 71) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z465,(R Z4002 u8 8),Z465,Z465⟩,⟨Z1108,Z5336,Z1108,Z1108⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,⟨(R u57 Z2953 57),(R (R Z7296 u30 30) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z647,Z4682,Z647,Z647⟩,⟨Z1241,Z5752,Z1241,Z1241⟩,⟨(R (R Z2404 u39 39) u45 45),Z6919,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3233,Z7432,Z3233,Z3233⟩⟩,⟨⟨Z787,(R Z4820 u8 8),Z787,Z787⟩,⟨(R u91 Z1429 91),Z6084,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2587 98),(R Z7011 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3357,(R (R Z7567 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z182,Z3716,Z7782,Z182⟩,⟨(R u91 Z979 91),Z5081,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1836,(R (R (R Z6506 u30 30) u94 94) u108 108),Z1836,Z1836⟩,⟨Z2858,(R Z7164 u71 71),Z2858,Z2858⟩⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,⟨(R Z1145 u94 94),Z5383,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2234,Z6812,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7338,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,(R Z4752 u8 8),Z680,Z680⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5819,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2431,Z6941,Z2431,Z2431⟩,⟨Z3268,(R Z7469 u108 108),Z3268,Z3268⟩⟩,⟨⟨Z814,(R Z4860 u8 8),Z814,Z814⟩,⟨(R u27 Z1559 27),(R Z6164 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2652 52),Z7035,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3415,(R Z7615 u108 108),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32487 ok32487)
