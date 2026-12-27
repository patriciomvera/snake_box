import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s25984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 1153006175592890394) (lf 57349)) (node (lf 15503515811) (lf 954855487496159272) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 96760446189582) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712114357) (lf 792710507613519884) (lf 16712114357) (lf 16712114357))) (node (node (lf 106507) (lf 1134990677303492632) (lf 103358656905258) (lf 106507)) (node (lf 103915460010125) (lf 9150539919346505515054) (lf 103915460010125) (lf 103915460010125)) (node (lf 103972048137830297449857048) (lf 129754385449048) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70927023841401) (lf 84666958954510) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14429708439) (lf 900805694897848348) (lf 1044931877553242160) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 1026926275673751616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705812644005) (lf 6936714436824497684488) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293467) (lf 7382548494) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 864777997390446622) (lf 1062977062656868420) (lf 6375596055)) (node (lf 106115557073053) (lf 1035953266137808996) (lf 106115557073053) (lf 106115557073053)) (node (lf 68726792429613) (lf 792710503452491788) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342667) (lf 81370169409556) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 6862900447727854010392) (lf 792723700276658212) (lf 1335431)) (node (lf 101716705222821) (lf 1134999473396514856) (lf 101716705222821) (lf 101716705222821)) (node (lf 1843401) (lf 12013387790) (lf 1843401) (lf 1843401)) (node (lf 70926621024345) (lf 1062926485121695756) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 122893) (lf 6862945485923151052828) (lf 140746078847018) (lf 122893)) (node (lf 11812593830) (lf 9298113875234985246772) (lf 11812593830) (lf 11812593830)) (node (lf 105181121531399715726917660) (lf 630578720528236552) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926084087873) (lf 90166262005774) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 32437673631771) (lf 9371954881531346681884) (lf 990895278289092668) (lf 32437673631771)) (node (lf 8120639541) (lf 963880278936961096) (lf 8120639541) (lf 8120639541)) (node (lf 1908841) (lf 1044909887320309768) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 140746079059982) (lf 3244331) (lf 3244331))) (node (node (lf 794655) (lf 9150593953745941037086) (lf 129749754937414) (lf 794655)) (node (lf 12953575599) (lf 9372081032898448162936) (lf 12953575599) (lf 12953575599)) (node (lf 69826438291503) (lf 666609715228344332) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244383) (lf 8560027925209495666714) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000375941) (lf 9297933715856727310360) (lf 990882084149559332) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 9150485875051465343020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134705007206549) (lf 98418102239274) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 990868890144440332) (lf 8523833403) (lf 8523833403))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 129749620604970) (lf 14161240211)) (node (lf 7583703081) (lf 9298122885732774887482) (lf 7583703081) (lf 7583703081)) (node (lf 12913153249393756520478) (lf 74773099036680) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 1157563659344150720) (lf 846773490995822606) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 33537051025429) (lf 6862945487022662680606) (lf 1062952873400926268) (lf 33537051025429)) (node (lf 67624059232299) (lf 963886876006727764) (lf 67624059232299) (lf 67624059232299)) (node (lf 57731139051561) (lf 8560136001704948105224) (lf 57731139051561) (lf 57731139051561)) (node (lf 3522871) (lf 738671710131486740) (lf 3522871) (lf 3522871))) (node (node (lf 29140078370853) (lf 774711502401011752) (lf 1153042459476738140) (lf 29140078370853)) (node (lf 141300197744829) (lf 76973800013836) (lf 141300197744829) (lf 141300197744829)) (node (lf 1007733) (lf 8559982881516640485388) (lf 1007733) (lf 1007733)) (node (lf 3309933) (lf 792718204194914330) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2751537157) (lf 8265096191712208519192) (lf 990882085357715492) (lf 2751537157)) (node (lf 26941055082509) (lf 1116987273641852972) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106603545) (lf 135802303070268) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224522429) (lf 81366679191566) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 117110136316053) (lf 7084360458003596869660) (lf 96762929381424) (lf 117110136316053)) (node (lf 1482931) (lf 8412670166292385923136) (lf 1482931) (lf 1482931)) (node (lf 7181492323) (lf 8707529810309797806088) (lf 7181492323) (lf 7181492323)) (node (lf 3162383) (lf 1062952873400696846) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230805) (lf 8412526032412612132894) (lf 5906153540) (lf 121506572230805)) (node (lf 68723570860077) (lf 8486511197877514797142) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117020816129425576) (lf 990866690986934280) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 8117414150532183326740) (lf 3195205) (lf 3195205))) (node (node (lf 125906229436549) (lf 837761897184313384) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 98415686696972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1728691) (lf 76970377691148) (lf 1728691) (lf 1728691)) (node (lf 3375481) (lf 990876586591436826) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155655) (lf 3309953) (lf 1153006175593021466) (lf 155655)) (node (lf 1384489) (lf 8412679160297501147176) (lf 1384489) (lf 1384489)) (node (lf 745549) (lf 12013043726) (lf 745549) (lf 745549)) (node (lf 16443547861) (lf 846753701665669132) (lf 16443547861) (lf 16443547861))) (node (node (lf 1155085) (lf 6420178592157042720796) (lf 103360401735722) (lf 1155085)) (node (lf 846773498580074636) (lf 9150611976940543574062) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241869851) (lf 129749754937395) (lf 6241869851) (lf 6241869851)) (node (lf 70927023808609) (lf 84668703784974) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 5972893717) (lf 7896161312436369653788) (lf 990888681353740336) (lf 5972893717)) (node (lf 1515687) (lf 9150620994035402981440) (lf 1515687) (lf 1515687)) (node (lf 1062977070778040484) (lf 8117306057544056471560) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277089) (lf 127550328864782) (lf 3277089) (lf 3277089))) (node (node (lf 104464276209814) (lf 7896107270340352737310) (lf 1153051255569743940) (lf 104464276209814)) (node (lf 9298010295745849426076) (lf 1117018059967430756) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 110016824868412175078228012) (lf 76971719639052) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539287) (lf 8560280123490093989908) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 9297870665461944008728) (lf 8707655926492527198244) (lf 1409359877)) (node (lf 101716705222793) (lf 6862999537914772619308) (lf 101716705222793) (lf 101716705222793)) (node (lf 102157552558725185994768402) (lf 98416223354900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956283625) (lf 990868890010042380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 106505) (lf 8486258964412544385052) (lf 129749620408362) (lf 106505)) (node (lf 1450033) (lf 1116991671688364084) (lf 1450033) (lf 1450033)) (node (lf 123709890928797) (lf 8707493781512778776584) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304359002305) (lf 1153011673150554126) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 85232590957989897477251082) (lf 9298185919634883772444) (lf 103361475543100) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1008916275210747976) (lf 12953526453) (lf 12953526453)) (node (lf 57731273498665) (lf 792708307113869320) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522861) (lf 129749754937358) (lf 3522861) (lf 3522861))) (node (node (lf 794649) (lf 9298185920734395400222) (lf 120953661784152) (lf 794649)) (node (lf 12819325087) (lf 806225706286743560) (lf 12819325087) (lf 12819325087)) (node (lf 13503584177088541540398) (lf 666609716973174796) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3514795) (lf 846761396367867930) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 7822230218754297856024) (lf 90167336009764) (lf 1006706695)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 134155184283796) (lf 127555362160682) (lf 134155184283796) (lf 134155184283796)) (node (lf 2072701) (lf 1044912086343991308) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 9371720694350722990108) (lf 129749754937386) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 9150611983537613340730) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690051161) (lf 1152996279987585032) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293443) (lf 990888681219162126) (lf 3293443) (lf 3293443))) (node (node (lf 1946329101) (lf 7895981169550786134046) (lf 8707854098070271393852) (lf 1946329101)) (node (lf 105016045559963) (lf 8486529211176512684116) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500509225) (lf 74771488866312) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178813) (lf 1062930883167993876) (lf 3178813) (lf 3178813))) (node (node (lf 88253503491431971867082756) (lf 7895990182247599030312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695665) (lf 1112473779751305228) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056437) (lf 6493992581253686394892) (lf 2056437) (lf 2056437)) (node (lf 3285391) (lf 846761398247063578) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370119) (lf 9298113859841822457880) (lf 1044925280886259748) (lf 110511187370119)) (node (lf 59926672416781) (lf 9372080991117006307372) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106505241) (lf 12013060164) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513899808129212) (lf 81368558239758) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7822230220957885309074) (lf 7822257242551085383708) (lf 1062946276330995760) (lf 7822230220957885309074)) (node (lf 1482805) (lf 9371900858127027437632) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 6493947543058389352456) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 5906137102) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 9297969747952281223198) (lf 129749620408388) (lf 103914386137229)) (node (lf 68723570745373) (lf 1117010363386036310) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117020815994978472) (lf 74774173384712) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342661) (lf 81368558632980) (lf 3342661) (lf 3342661))) (node (node (lf 8412526037914533249156) (lf 8412580081105698816040) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504451858498) (lf 1112518859728715788) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8121131109) (lf 76972122521612) (lf 8121131109) (lf 8121131109)) (node (lf 3473785) (lf 990876586591584282) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 1135012667535679552) (lf 90164651442212) (lf 286739)) (node (lf 57727649128457) (lf 9150611973642008690728) (lf 57727649128457) (lf 57727649128457)) (node (lf 876635) (lf 16576610318) (lf 876635) (lf 876635)) (node (lf 1040503) (lf 8707709956493916209164) (lf 1040503) (lf 1040503))) (node (node (lf 94568470126724) (lf 7895918118056491204636) (lf 1153024867290284074) (lf 94568470126724)) (node (lf 26941189349391) (lf 9372080992216517935150) (lf 26941189349391) (lf 26941189349391)) (node (lf 68725718605909) (lf 5460866824533992112136) (lf 68725718605909) (lf 68725718605909)) (node (lf 70927023611969) (lf 1153006175592333326) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 101715094446217) (lf 9150539909450900865052) (lf 1062946276331208752) (lf 101715094446217)) (node (lf 1466519) (lf 1144019866925006912) (lf 1466519) (lf 1466519)) (node (lf 1892455) (lf 738665113061720072) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 120952588042254) (lf 3227941) (lf 3227941))) (node (node (lf 12751986838) (lf 9371846796239801221150) (lf 129749620555846) (lf 12751986838)) (node (lf 8523358271) (lf 1117019159479058534) (lf 8523358271) (lf 8523358271)) (node (lf 15906668716) (lf 1062926485121253388) (lf 15906668716) (lf 15906668716)) (node (lf 3178845) (lf 8707908119275567382548) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483134469) (lf 756688307798474776) (lf 8117414159328276348964) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 9371756731943835041836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 51133264076883) (lf 81371242848276) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315284664) (lf 76973196492812) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1225005487863463944) (lf 9371702679952213475356) (lf 129749620555818) (lf 1225005487863463944)) (node (lf 3288719401) (lf 9150449853951027707962) (lf 3288719401) (lf 3288719401)) (node (lf 1135030266232471708) (lf 738665108095483912) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224751841) (lf 4697964558) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 102265185861787) (lf 9298194926834138529820) (lf 103360401817660) (lf 102265185861787)) (node (lf 12953526441) (lf 1035937872975020104) (lf 12953526441) (lf 12953526441)) (node (lf 66527500755017) (lf 8707655911099364409352) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522863) (lf 8117261028144852451348) (lf 3522863) (lf 3522863))) (node (node (lf 2885984291) (lf 1134993975838375966) (lf 129749754937432) (lf 2885984291)) (node (lf 17114325151) (lf 98415418064904) (lf 17114325151) (lf 17114325151)) (node (lf 70926084202601) (lf 6051225687487578062860) (lf 70926084202601) (lf 70926084202601)) (node (lf 3424615) (lf 6936768489915630878746) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4764852231) (lf 7822284261949826400280) (lf 990882084149723172) (lf 4764852231)) (node (lf 59926672416811) (lf 9150593961442522431532) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511432038389123694614) (lf 7382392874) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926889492541) (lf 8707908114877520871436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86321931657363) (lf 7895990175650529263644) (lf 846773491667009584) (lf 86321931657363)) (node (lf 97318457409704) (lf 1116994970223247418) (lf 97318457409704) (lf 97318457409704)) (node (lf 8657838175) (lf 6493920521460625080328) (lf 8657838175) (lf 8657838175)) (node (lf 3293449) (lf 96764405612558) (lf 3293449) (lf 3293449))) (node (node (lf 6241361933) (lf 6862972508620426952734) (lf 103361475756092) (lf 6241361933)) (node (lf 1126004373065261234) (lf 9150621005030519259220) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 128108608659657) (lf 1062924286098440200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3309885) (lf 792714904183635988) (lf 3309885) (lf 3309885))) (node (node (lf 88255274414894044227608580) (lf 9150368779262130241576) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231119024) (lf 846775145632071692) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2056439) (lf 738667310608580620) (lf 2056439) (lf 2056439)) (node (lf 3457393) (lf 846761399723458586) (lf 3457393) (lf 3457393)))) (node (node (node (lf 110512261111941) (lf 9150548914451132366872) (lf 96761587040298) (lf 110512261111941)) (node (lf 59927477723149) (lf 9150395804158429397038) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526426865737) (lf 12013387844) (lf 66526426865737) (lf 66526426865737)) (node (lf 70927023726687) (lf 1044916484389896206) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 5838659603) (lf 837755300114546716) (lf 990888681219342384) (lf 5838659603)) (node (lf 93091568025198314593337364) (lf 9371909865326282195008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 59930430971941) (lf 693629115311538184) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227925) (lf 129749620391950) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 8412553054010376405022) (lf 127550328864836) (lf 846763051944411276)) (node (lf 95509714830349899516968988) (lf 1035951067114553440) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7181459499) (lf 990866692194926600) (lf 7181459499) (lf 7181459499)) (node (lf 3260743) (lf 1062930883168206868) (lf 3260743) (lf 3260743))) (node (node (lf 3154452519) (lf 7822320299542938452008) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 81367283171342) (lf 1646665) (lf 1646665)) (node (lf 8389566549) (lf 6936768482219049484300) (lf 8389566549) (lf 8389566549)) (node (lf 3375485) (lf 84669778034714) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 6641530511643681980440) (lf 90167335796772) (lf 1106053)) (node (lf 92919941079177) (lf 9150620980841263448104) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167947789) (lf 135805256138766) (lf 5167947789) (lf 5167947789)) (node (lf 2089207) (lf 76971720081420) (lf 2089207) (lf 2089207))) (node (node (lf 94568470126724) (lf 9150296715071022415900) (lf 6308790314) (lf 94568470126724)) (node (lf 91277957943850287122169894) (lf 9371783757939645825076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 68725718556701) (lf 6493884492663606050824) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889525313) (lf 90164517175310) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 828746454143238280) (lf 9371909845535072895004) (lf 1062946276465541168) (lf 828746454143238280)) (node (lf 2023591) (lf 954873079682203720) (lf 2023591) (lf 2023591)) (node (lf 135255501365474) (lf 74771488653320) (lf 135255501365474) (lf 135255501365474)) (node (lf 3424553) (lf 1153042459476590606) (lf 3424553) (lf 3424553))) (node (node (lf 253977) (lf 9298113863140357341214) (lf 127550328913990) (lf 253977)) (node (lf 4228243487) (lf 9372081023002843512934) (lf 4228243487) (lf 4228243487)) (node (lf 62129856897071) (lf 6051198665889813790732) (lf 62129856897071) (lf 62129856897071)) (node (lf 3293533) (lf 738675005847797786) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4630814725) (lf 6862963498122637312024) (lf 846766897281597476) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 7822320301741961707564) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132995510293) (lf 98417297260580) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523849851) (lf 1044912086343942156) (lf 8523849851) (lf 8523849851))) (node (node (lf 10134659219) (lf 7379472334386467536924) (lf 1062970465587003434) (lf 10134659219)) (node (lf 3288703017) (lf 7896161328929044070458) (lf 3288703017) (lf 3288703017)) (node (lf 53332690001951) (lf 74771354206216) (lf 53332690001951) (lf 53332690001951)) (node (lf 1157564759124410592) (lf 127550328487950) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1946378261) (lf 9298275991627431346204) (lf 1153024867290366012) (lf 1946378261)) (node (lf 16711622825) (lf 1144024264971518024) (lf 16711622825) (lf 16711622825)) (node (lf 62129454227529) (lf 846751501434454024) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424565) (lf 738671707447132180) (lf 3424565) (lf 3424565))) (node (node (lf 1017911383462019235) (lf 6641602578033813061672) (lf 8707908158857985982556) (lf 1017911383462019235)) (node (lf 8657575997) (lf 1062947927477813256) (lf 8657575997) (lf 8657575997)) (node (lf 70926084186161) (lf 693631313126834188) (lf 70926084186161) (lf 70926084186161)) (node (lf 3178861) (lf 8117360110635189665818) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208302727) (lf 7822320290746845429784) (lf 90167336173604) (lf 11208302727)) (node (lf 33538124898317) (lf 9150611975841031946284) (lf 33538124898317) (lf 33538124898317)) (node (lf 16510541974) (lf 96764405637168) (lf 16510541974) (lf 16510541974)) (node (lf 114852675792889672658419772) (lf 9445795892225754628108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339658901) (lf 9150368772665060474908) (lf 8707709976285125509168) (lf 99516339658901)) (node (lf 434227) (lf 7822320312737077985344) (lf 434227) (lf 434227)) (node (lf 17248821469) (lf 666607517547266056) (lf 17248821469) (lf 17248821469)) (node (lf 3244301) (lf 103359999082510) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 9297942726354516951070) (lf 9445777904215524180028) (lf 51131384569877)) (node (lf 68723839311931) (lf 1144030862041284692) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835899561) (lf 74773099495432) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 8707655917696434176020) (lf 3440961) (lf 3440961))) (node (node (lf 99517413531813) (lf 9297969753449839362088) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 135799081844748) (lf 680003) (lf 680003)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403)) (node (lf 3424627) (lf 84668704129050) (lf 3424627) (lf 3424627)))) (node (node (node (lf 900812293645844612) (lf 9150593950447406153752) (lf 96763331870762) (lf 900812293645844612)) (node (lf 130304007577765) (lf 8486367060699206123566) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426767385) (lf 12013387846) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153061709118619838) (lf 738675003700232206) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14429659287) (lf 7379562406379015110684) (lf 96764405792816) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 9150593972437638709312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 107598678058756990325784612) (lf 8707556831907562078216) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162395) (lf 120952453644302) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651824268) (lf 9371783745845017919518) (lf 1062970465587003460) (lf 990895282651824268)) (node (lf 103916399665325) (lf 1144037459111051360) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129722662989) (lf 666609712007069708) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195211) (lf 1044916484390305812) (lf 3195211) (lf 3195211))) (node (node (lf 11745435815) (lf 9150485872852442087464) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745223) (lf 98417296834574) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852433461) (lf 8117360102938608271372) (lf 7852433461) (lf 7852433461)) (node (lf 3473789) (lf 990876587799576602) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 8707908122574102265882) (lf 155653)) (node (lf 11745419399) (lf 9150539916047970631720) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745161) (lf 98418102239246) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980549861) (lf 9445525676248111906828) (lf 16980549861) (lf 16980549861))) (node (node (lf 122891) (lf 9298275989428408090648) (lf 103358791122986) (lf 122891)) (node (lf 130304812884133) (lf 8265105211006091182126) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376104027) (lf 12013387864) (lf 6376104027) (lf 6376104027)) (node (lf 70927023841393) (lf 84667093172238) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 14429642887) (lf 9150485866255372320796) (lf 1062946276331159600) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 9150611986836148224064) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134706081079461) (lf 738665110243147784) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326235) (lf 140746078863374) (lf 3326235) (lf 3326235))) (node (node (lf 6375596047) (lf 9150449838557864919070) (lf 127550731649092) (lf 6375596047)) (node (lf 139101174472861) (lf 9150621013826612281444) (lf 139101174472861) (lf 139101174472861)) (node (lf 110016824881924623630630988) (lf 846753699786244108) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162451) (lf 1044916484390453268) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 7822131139562495524888) (lf 8117360116132747804708) (lf 1335443)) (node (lf 97318121808009) (lf 9372080988917983051816) (lf 97318121808009) (lf 97318121808009)) (node (lf 1835208) (lf 140749501890574) (lf 1835208) (lf 1835208)) (node (lf 113643749955258445950943320) (lf 76973196476428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122889) (lf 7822176177757792567324) (lf 5906153514) (lf 122889)) (node (lf 12752126127) (lf 1008905280094470196) (lf 12752126127) (lf 12752126127)) (node (lf 105181121517887267174711324) (lf 8117197971152999383048) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 116061638510494949099438144) (lf 1044925280483049486) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 50031738724379) (lf 8486529180390187106332) (lf 103360401801276) (lf 50031738724379)) (node (lf 8120705081) (lf 9150548940839411433544) (lf 8120705081) (lf 8120705081)) (node (lf 62129454243941) (lf 1062924286098227208) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260715) (lf 1062977062656868366) (lf 3260715) (lf 3260715))) (node (node (lf 6510092319) (lf 9298167906335885885470) (lf 120952588042328) (lf 6510092319)) (node (lf 12953575583) (lf 806221308240166920) (lf 12953575583) (lf 12953575583)) (node (lf 13503584177088541573222) (lf 666609715362562060) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3277151) (lf 8707601877799440515098) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 7084333434206809341976) (lf 90166262267940) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 8265096202707324796972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 134155184283858) (lf 12013043754) (lf 134155184283858) (lf 134155184283858)) (node (lf 17114833147) (lf 8560280119092047478796) (lf 17114833147) (lf 17114833147))) (node (node (lf 7748434236364146507923) (lf 774704905331245084) (lf 140746079060010) (lf 7748434236364146507923)) (node (lf 7583834161) (lf 1008908578629353530) (lf 7583834161) (lf 7583834161)) (node (lf 12913288357932669026334) (lf 1044909887320080392) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3162371) (lf 96761587040270) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 7084306415907579953182) (lf 103361475706940) (lf 51129237069845)) (node (lf 34638576050203) (lf 9150548947436481200212) (lf 34638576050203) (lf 34638576050203)) (node (lf 66528037642313) (lf 8707709954294892953608) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 792714901499232276) (lf 3359035) (lf 3359035))) (node (node (lf 55528357437477) (lf 6862972514117985091624) (lf 129749754937438) (lf 55528357437477)) (node (lf 141300197744817) (lf 135799081385996) (lf 141300197744817) (lf 141300197744817)) (node (lf 958563) (lf 8707556834106585333772) (lf 958563) (lf 958563)) (node (lf 3342701) (lf 9445525683944693301274) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2751668233) (lf 8412670144302153367576) (lf 1044925280483524644) (lf 2751668233)) (node (lf 59926672416805) (lf 1135001672419770412) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526963769431) (lf 103366106218556) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664527069) (lf 792714901499052046) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117110136348821) (lf 9297969746852769595420) (lf 990888681219326000) (lf 117110136348821)) (node (lf 1532083) (lf 8486457142587358347328) (lf 1532083) (lf 1532083)) (node (lf 15504023779) (lf 666607519023661064) (lf 15504023779) (lf 15504023779)) (node (lf 3211535) (lf 103361475477518) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 8486313008707584557086) (lf 120952453644356) (lf 103914386186381)) (node (lf 68723570860061) (lf 9150593984532266614870) (lf 68723570860061) (lf 68723570860061)) (node (lf 1049465172316979368) (lf 74773099642888) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227973) (lf 8707709960891962720276) (lf 3227973) (lf 3227973))) (node (node (lf 6641602578041397330052) (lf 9150422822457658785832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 1044933529236733964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224480056518695862450) (lf 76970511908876) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3408249) (lf 84668704145434) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286727) (lf 954846689523949592) (lf 792723697592254500) (lf 286727)) (node (lf 26940786647049) (lf 9298167911833444024360) (lf 26940786647049) (lf 26940786647049)) (node (lf 876621) (lf 7986511886) (lf 876621) (lf 876621)) (node (lf 16443547829) (lf 8117414146134136815628) (lf 16443547829) (lf 16443547829))) (node (node (lf 3020136461) (lf 6862900449926877265948) (lf 1044938474622779434) (lf 3020136461)) (node (lf 1062952877965025444) (lf 9298194936729743179822) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376087579) (lf 129754385465452) (lf 6376087579) (lf 6376087579)) (node (lf 70927023808577) (lf 1044919782924828686) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 48929945329673) (lf 8265096193911231774748) (lf 8707854091473201627184) (lf 48929945329673)) (node (lf 1515671) (lf 9298194946625347829824) (lf 1515671) (lf 1515671)) (node (lf 1099005867797004452) (lf 738665111987978248) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3326241) (lf 129749620555790) (lf 3326241) (lf 3326241))) (node (node (lf 10671571094) (lf 8412616104405159706654) (lf 120952453791814) (lf 10671571094)) (node (lf 1564735) (lf 1144039658134306916) (lf 1564735) (lf 1564735)) (node (lf 139104127590573) (lf 990868890009583628) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211609) (lf 8707854076080038838292) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483101701) (lf 7084306412609045069848) (lf 846766894463025188) (lf 2483101701)) (node (lf 128105521225897) (lf 7084360466799689891884) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430150867) (lf 98416223518740) (lf 14430150867) (lf 14430150867)) (node (lf 141303956185273) (lf 76972122750988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288440841) (lf 756690506821730332) (lf 140746078863402) (lf 3288440841)) (node (lf 26941189365801) (lf 1135006070466281524) (lf 26941189365801) (lf 26941189365801)) (node (lf 139103322218653) (lf 630578722004631560) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358969569) (lf 96760244813838) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 85232590957988797898440714) (lf 9371972895929856196636) (lf 1153024867290349628) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 8486529204579442917448) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642343) (lf 8117360100739585015816) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 1153051255569743886) (lf 3359023) (lf 3359023))) (node (node (lf 794689) (lf 9371972897029367824414) (lf 7382745176) (lf 794689)) (node (lf 17114325179) (lf 806234502379896840) (lf 17114325179) (lf 17114325179)) (node (lf 62129856946281) (lf 8559955859918876213260) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391845) (lf 84666959085594) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1543577607) (lf 9297969744653746339864) (lf 90165859631140) (lf 1543577607)) (node (lf 26941055131685) (lf 9298113870836938735660) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106587207) (lf 127551335628842) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732019293) (lf 1062926485121908748) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 83418980840616371656237074) (lf 6862972507520915324956) (lf 1153051255569743914) (lf 83418980840616371656237074)) (node (lf 106114751783081) (lf 9298185936127558189114) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510338141) (lf 5682263782215928414216) (lf 6510338141) (lf 6510338141)) (node (lf 3318163) (lf 96763331870734) (lf 3318163) (lf 3318163))) (node (node (lf 4093878293) (lf 9150359766565317345310) (lf 990895279497248828) (lf 4093878293)) (node (lf 138001394393243) (lf 1026937270790029396) (lf 138001394393243) (lf 138001394393243)) (node (lf 108807456308923179341512744) (lf 74772696825864) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195197) (lf 6936768486617095995412) (lf 3195197) (lf 3195197))) (node (node (lf 88255274414894044227608610) (lf 8264925063722461151272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194305118384) (lf 1112479277309526028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007267) (lf 6936714439023520940044) (lf 2007267) (lf 2007267)) (node (lf 3309935) (lf 8117414153830718210074) (lf 3309935) (lf 3309935)))) (node (node (node (lf 110512261111943) (lf 9371900836136794882072) (lf 9445777891021384646692) (lf 110512261111943)) (node (lf 33538124849165) (lf 7084360467899201519662) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526426882073) (lf 127555362160708) (lf 66526426882073) (lf 66526426882073)) (node (lf 9335178535360133824700) (lf 81369766199310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7822230218758660702340) (lf 8264979100320919928860) (lf 96764405776432) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 8486466149786613104704) (lf 33538661720085) (lf 33538661720085)) (node (lf 59930430972003) (lf 6936669400828223897608) (lf 59930430972003) (lf 59930430972003)) (node (lf 3457297) (lf 120952453627918) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 9371756724247253647390) (lf 7382548548) (lf 121506572181645)) (node (lf 95507501207548606221221916) (lf 9372081014206750490710) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449976939) (lf 990866691121184776) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 990873288056537108) (lf 3162439) (lf 3162439))) (node (node (lf 8412526040113556504708) (lf 8486367057400671240232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 76973196337164) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8121131093) (lf 1044912086343565324) (lf 8121131093) (lf 8121131093)) (node (lf 3539321) (lf 84668704292890) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 1135032458745249803) (lf 90165859401764) (lf 548883)) (node (lf 89464347826477860678582308) (lf 9298185926231953539112) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12175328519691929403402) (lf 127550328561678) (lf 12175328519691929403402) (lf 12175328519691929403402)) (node (lf 974951) (lf 846753703142064140) (lf 974951) (lf 974951))) (node (node (lf 10470137988) (lf 8264852999531353325596) (lf 4698177578) (lf 10470137988)) (node (lf 61026184060971) (lf 8486340042399976734772) (lf 61026184060971) (lf 61026184060971)) (node (lf 68725987057749) (lf 5682227753418909384712) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889590897) (lf 90162772344846) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 828746454143238280) (lf 9298113862040845713436) (lf 96764405989424) (lf 828746454143238280)) (node (lf 1564839) (lf 9298276011418640646208) (lf 1564839) (lf 1564839)) (node (lf 61029942616135) (lf 792708304429465608) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260709) (lf 1044956066809085966) (lf 3260709) (lf 3260709))) (node (node (lf 104464276209814) (lf 8412670147600688250910) (lf 7382696006) (lf 104464276209814)) (node (lf 4228341807) (lf 1135033558256975974) (lf 4228341807) (lf 4228341807)) (node (lf 16913375404) (lf 76973196034060) (lf 16913375404) (lf 16913375404)) (node (lf 3195229) (lf 1062930883302752276) (lf 3195229) (lf 3195229)))) (node (node (node (lf 4630618117) (lf 9297915701458217795608) (lf 846766896207855652) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 7822257251347178405932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51133264076869) (lf 1112485875318915098) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121531563521933496) (lf 1152998479011299340) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1543675923) (lf 6420241642551826022428) (lf 7382695978) (lf 1543675923)) (node (lf 62125695688745) (lf 9298023806540972556346) (lf 62125695688745) (lf 62125695688745)) (node (lf 138553499295900) (lf 74769609375752) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224751809) (lf 5905924110) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 102265051635858) (lf 1116978477548830748) (lf 1044938474622861372) (lf 102265051635858)) (node (lf 12953526425) (lf 9150620998433449492552) (lf 12953526425) (lf 12953526425)) (node (lf 66527500754985) (lf 792708308590264328) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178801) (lf 693635712783958036) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 9298275992726942973982) (lf 140746079191128) (lf 11208532131)) (node (lf 9371810785588751483038) (lf 98415418212360) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129856913457) (lf 693631311247785996) (lf 62129856913457) (lf 62129856913457)) (node (lf 3178857) (lf 792718201376342042) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764917767) (lf 864774698855563288) (lf 90166262431780) (lf 4764917767)) (node (lf 33538124898341) (lf 9298167914032467279916) (lf 33538124898341) (lf 33538124898341)) (node (lf 16510542034) (lf 135801497911344) (lf 16510542034) (lf 16510542034)) (node (lf 70926889361469) (lf 1044912086746726412) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99516071190675) (lf 8264925057125391384604) (lf 846773492874969136) (lf 99516071190675)) (node (lf 105564995961004) (lf 1135009369001164858) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321753) (lf 6936642379230459625480) (lf 6510321753) (lf 6510321753)) (node (lf 3326217) (lf 1153018270220419086) (lf 3326217) (lf 3326217))) (node (node (lf 6241624093) (lf 7084333437505344225310) (lf 1153024867290562620) (lf 6241624093)) (node (lf 1126003273486450842) (lf 9298194957620464107604) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904835915977) (lf 74774173220872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 8117360107336654782484) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063587) (lf 9297942731852075089960) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620096901296) (lf 1112492471449255948) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2023651) (lf 8117306059743079727116) (lf 2023651) (lf 2023651)) (node (lf 3482023) (lf 9445579727140221845530) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261243017) (lf 9298122867041077215256) (lf 96761721258026) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 9297996778346138517550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933972287513) (lf 12013207622) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457138711704186634747966) (lf 1062930883167813646) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10268893331) (lf 9150422815860589019164) (lf 96763332050992) (lf 10268893331)) (node (lf 93091568007182266614972436) (lf 8412724209487914467392) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 57731139018789) (lf 8117261021547782684680) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 7382532110) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 837756399626174494) (lf 129749620555844) (lf 990878240020267148)) (node (lf 106115557187765) (lf 9298194964217533874272) (lf 106115557187765) (lf 106115557187765)) (node (lf 1941613) (lf 74774173433864) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 81371242987540) (lf 3293511) (lf 3293511))) (node (node (lf 6912548903) (lf 8412616109902717845544) (lf 6912548903) (lf 6912548903)) (node (lf 48933166964805) (lf 98416222961678) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389566517) (lf 792710504794947596) (lf 8389566517) (lf 8389566517)) (node (lf 3391869) (lf 990876586725834778) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 7822122132363240767512) (lf 6936768495413189017636) (lf 1204357)) (node (lf 97318121824393) (lf 9298194933431208296488) (lf 97318121824393) (lf 97318121824393)) (node (lf 7315628109) (lf 129754385448974) (lf 7315628109) (lf 7315628109)) (node (lf 2023655) (lf 990868890010025996) (lf 2023655) (lf 2023655))) (node (node (lf 3154370575) (lf 9371657643955939688476) (lf 127550328700970) (lf 3154370575)) (node (lf 91277957943850287122169870) (lf 7822284277342989189172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 105181121531399715726983244) (lf 6936606350433440595976) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926621089889) (lf 90164651393038) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 101165338640520) (lf 1008892085954936860) (lf 1153018270220927024) (lf 101165338640520)) (node (lf 9076653869361316282518) (lf 9371900862525073948744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108013067185963174) (lf 74772696612872) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3457321) (lf 127550328913934) (lf 3457321) (lf 3457321))) (node (node (lf 4362330137) (lf 8412679154799943008286) (lf 1062977062656868422) (lf 4362330137)) (node (lf 8523341871) (lf 1135043453861691504) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574767) (lf 666609713483513868) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342685) (lf 738675007189975066) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9463472261) (lf 7084324427007554584600) (lf 9445579732637779984420) (lf 9463472261)) (node (lf 8560118009301034107016) (lf 7896107278036934131756) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 102762974726248130400632852) (lf 1062947929356861476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615707) (lf 1062926485121859596) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 7822194192156302082076) (lf 120953661784106) (lf 10403094675)) (node (lf 62125695672361) (lf 954865383100809274) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701855) (lf 74771488423944) (lf 69825498701855) (lf 69825498701855)) (node (lf 1157564759124410560) (lf 129749620178958) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1946378253) (lf 9372062967922403770396) (lf 990895278289256508) (lf 1946378253)) (node (lf 16711622809) (lf 9372081006510169096264) (lf 16711622809) (lf 16711622809)) (node (lf 62129454227497) (lf 846751502642413576) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473717) (lf 738671709057744916) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 7822194198753371848744) (lf 1044956067211837532) (lf 1351717)) (node (lf 8657575985) (lf 74774173081608) (lf 8657575985) (lf 8657575985)) (node (lf 111225898279995991999184944) (lf 693631314334793740) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3195245) (lf 792718203121172506) (lf 3195245) (lf 3195245)))) (node (node (node (lf 91269532549255) (lf 8412616101106624823320) (lf 990882084283973668) (lf 91269532549255)) (node (lf 59927477723179) (lf 1035922479812231212) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332287348821) (lf 98418102747184) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 1152998479011627020) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 117108525703317) (lf 9297942725255005323292) (lf 846773494351364144) (lf 117108525703317)) (node (lf 483379) (lf 7896107289032050409536) (lf 483379) (lf 483379)) (node (lf 17181712604) (lf 8117233999950018412552) (lf 17181712604) (lf 17181712604)) (node (lf 3260685) (lf 990895278289027086) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569869) (lf 9371729702649489375262) (lf 1062952873535307836) (lf 51131384569869)) (node (lf 33539064504365) (lf 9298276022413756923988) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474212521) (lf 1044909887320539144) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522881) (lf 792714905660030996) (lf 3522881) (lf 3522881))) (node (node (lf 125906229469349) (lf 7822257249148155150376) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 98415686647820) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056371) (lf 738667312084975628) (lf 2056371) (lf 2056371)) (node (lf 3506547) (lf 1044919782925172762) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7379454317793297612932) (lf 9298167903037351002136) (lf 1062946276330831914) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 864786793483468846) (lf 103915728511117) (lf 103915728511117)) (node (lf 103972048137830297584173128) (lf 120958292295768) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140754603131070) (lf 84665214124046) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 10671546515) (lf 9298023790048298139676) (lf 1153018270220599344) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 9298167925027583557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130307766132963) (lf 693629116787933192) (lf 130307766132963) (lf 130307766132963)) (node (lf 3195163) (lf 6308806670) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 7822284265248361283614) (lf 120953661784132) (lf 1302559)) (node (lf 106115557138605) (lf 9298276029010826690656) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129722662957) (lf 693631310173945868) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244363) (lf 1062930883168223252) (lf 3244363) (lf 3244363))) (node (node (lf 11342766215) (lf 8265096200508301541416) (lf 11342766215) (lf 11342766215)) (node (lf 48933166964745) (lf 135800692178958) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980582645) (lf 792710506539778060) (lf 16980582645) (lf 16980582645)) (node (lf 3539325) (lf 1044919782925385754) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 1044919783328120858) (lf 286725)) (node (lf 15503581351) (lf 9298113868637915480104) (lf 15503581351) (lf 15503581351)) (node (lf 15638012041) (lf 103358119960590) (lf 15638012041) (lf 15638012041)) (node (lf 16980549845) (lf 846753700323491852) (lf 16980549845) (lf 16980549845))) (node (node (lf 221195) (lf 9372062965723380514840) (lf 103359999082538) (lf 221195)) (node (lf 130303739076749) (lf 963865985285799982) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241869907) (lf 12013387870) (lf 6241869907) (lf 6241869907)) (node (lf 70927023841345) (lf 84668301131790) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1253401) (lf 9298059818845317169180) (lf 96764405940272) (lf 1253401)) (node (lf 1515699) (lf 9298185939426093072448) (lf 1515699) (lf 1515699)) (node (lf 1099008067021611234) (lf 738665110377365512) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3178785) (lf 120952453791758) (lf 3178785) (lf 3178785))) (node (node (lf 52228882915351) (lf 9298023791147809767454) (lf 1153049056546455620) (lf 52228882915351)) (node (lf 103915996946589) (lf 9298194966416557129828) (lf 103915996946589) (lf 103915996946589)) (node (lf 110016382146554406048989228) (lf 76970377461772) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3391829) (lf 1062930883168370708) (lf 3391829) (lf 3391829)))) (node (node (node (lf 89070240841860) (lf 8264852997332330070040) (lf 792723700679311396) (lf 89070240841860)) (node (lf 128104984289445) (lf 7822203208151649861676) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 806234503185203220) (lf 5839167571) (lf 5839167571)) (node (lf 113643749955258445950943288) (lf 1152998479011282956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3288457225) (lf 8264898035527627112476) (lf 120952453644330) (lf 3288457225)) (node (lf 104465417232550) (lf 9150593965840568942644) (lf 104465417232550) (lf 104465417232550)) (node (lf 105181121531399715324264476) (lf 630578720930889736) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304359002361) (lf 1062939679260966926) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 85231410240267290920763402) (lf 1026906484464451612) (lf 1044938474622844988) (lf 85231410240267290920763402)) (node (lf 8120639529) (lf 9298122893429356281928) (lf 8120639529) (lf 8120639529)) (node (lf 66527500755045) (lf 6936768480020026228744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309867) (lf 127550731649038) (lf 3309867) (lf 3309867))) (node (node (lf 237593) (lf 1026907583976079390) (lf 1044956066809086040) (lf 237593)) (node (lf 17114341567) (lf 74770213355528) (lf 17114341567) (lf 17114341567)) (node (lf 13503521126143666995246) (lf 666609716570521612) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3318163) (lf 738675008666370074) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 7822203197156533583896) (lf 1044925280483311652) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 8486457131592242069548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120960574963860) (lf 12013207594) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980598971) (lf 8707854071681992327180) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1062977062656868394) (lf 1220629)) (node (lf 91882494649641645491191848) (lf 9298167921729048674362) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12913288357932668993566) (lf 1062924286097997832) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3227907) (lf 96761721257998) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 756691606333358110) (lf 1153024867290513468) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 9371909876321398472788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642281) (lf 846751504118808584) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 81368424202260) (lf 3391803) (lf 3391803))) (node (node (lf 55528894308389) (lf 7084333443002902364200) (lf 1062977062791118952) (lf 55528894308389)) (node (lf 106115557171377) (lf 806225706555179020) (lf 106115557171377) (lf 106115557171377)) (node (lf 111830139851395718072385586) (lf 693631315811188748) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3211631) (lf 846761396904886298) (lf 3211631) (lf 3211631)))) (node (node (node (lf 79791760605869319544422404) (lf 954846691403137048) (lf 1062939679261442084) (lf 79791760605869319544422404)) (node (lf 33538393350157) (lf 1144008871808729132) (lf 33538393350157) (lf 33538393350157)) (node (lf 53332287348761) (lf 990895284127760444) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104127525053) (lf 846758097832804366) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6641530511650192507012) (lf 7084387479601361141788) (lf 96763332034608) (lf 6641530511650192507012)) (node (lf 1466531) (lf 954868681635692608) (lf 1466531) (lf 1466531)) (node (lf 15369789603) (lf 6051225685288554807304) (lf 15369789603) (lf 15369789603)) (node (lf 3260687) (lf 1153024867290284046) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 810734801861902366) (lf 6308806724) (lf 121506572230797)) (node (lf 68723839311925) (lf 9371954913417183887446) (lf 68723839311925) (lf 68723839311925)) (node (lf 9150634525732254580904) (lf 1044909887320686600) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260741) (lf 846758101188575252) (lf 3260741) (lf 3260741))) (node (node (lf 8412526040113757855906) (lf 9297996775047603634216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 1112516660705427468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2007157) (lf 76971719868428) (lf 2007157) (lf 2007157)) (node (lf 3424633) (lf 1044919782925189146) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548871) (lf 1135009369000796218) (lf 846766893926006820) (lf 548871)) (node (lf 57727649128485) (lf 8486529186987256873000) (lf 57727649128485) (lf 57727649128485)) (node (lf 745539) (lf 4698038286) (lf 745539) (lf 745539)) (node (lf 16443416757) (lf 846753702068322316) (lf 16443416757) (lf 16443416757))) (node (node (lf 81000834017453136196747268) (lf 7379409283991684235292) (lf 1062952873400696874) (lf 81000834017453136196747268)) (node (lf 1062952877965025420) (lf 1135002771931398190) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 104576584825608357357961242) (lf 135805524623468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70927023743073) (lf 1062934181702746126) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 5972893705) (lf 8412670146501176623132) (lf 990888682427482160) (lf 5972893705)) (node (lf 1564851) (lf 1116998268758130752) (lf 1564851) (lf 1564851)) (node (lf 1099008066820260004) (lf 8560027915313891016712) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178789) (lf 7382695950) (lf 3178789) (lf 3178789))) (node (node (lf 104464276209814) (lf 8486403080700132130846) (lf 6308954182) (lf 104464276209814)) (node (lf 4362592315) (lf 9298276031209849946212) (lf 4362592315) (lf 4362592315)) (node (lf 16913375460) (lf 76972122292236) (lf 16913375460) (lf 16913375460)) (node (lf 3277145) (lf 990873289264693268) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630585349) (lf 7822176175558769311768) (lf 846766894597242916) (lf 4630585349)) (node (lf 128104984289417) (lf 7822230229749414133804) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430134419) (lf 990890334245060628) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284712) (lf 1044912086343794700) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 401421) (lf 9150341751067296202780) (lf 120952453791786) (lf 401421)) (node (lf 3288719405) (lf 9298276004821570879540) (lf 3288719405) (lf 3288719405)) (node (lf 138553499295956) (lf 666607512983814152) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304358969537) (lf 103358119886862) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 837756402579759250) (lf 1035913683719208988) (lf 103359999164476) (lf 837756402579759250)) (node (lf 12416622745) (lf 1026930673720262728) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243913) (lf 792708307516522504) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408175) (lf 140746079191054) (lf 3408175) (lf 3408175))) (node (node (lf 10625756967207314882584) (lf 9298194927933650157598) (lf 1062977062656868440) (lf 10625756967207314882584)) (node (lf 12819226783) (lf 98415417835528) (lf 12819226783) (lf 12819226783)) (node (lf 70926084202605) (lf 8707529812508821061644) (lf 70926084202605) (lf 70926084202605)) (node (lf 3457381) (lf 990876586591207450) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2617319431) (lf 7822257240352062128152) (lf 1044925280483328036) (lf 2617319431)) (node (lf 33538393350187) (lf 9371900847131911159852) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232775721031) (lf 129754385449002) (lf 52232775721031) (lf 52232775721031)) (node (lf 68727732019261) (lf 76973196689420) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 83418980840616371454885892) (lf 7379481341585722294300) (lf 140746079191082) (lf 83418980840616371454885892)) (node (lf 106114751766697) (lf 1035930176393625658) (lf 106114751766697) (lf 106114751766697)) (node (lf 70925010329689) (lf 6051198663690790535176) (lf 70925010329689) (lf 70925010329689)) (node (lf 3547567) (lf 1044931877552914446) (lf 3547567) (lf 3547567))) (node (node (lf 6241361941) (lf 9371720695450234617886) (lf 9445723861019995635772) (lf 6241361941)) (node (lf 138001528610971) (lf 9150611997831264501844) (lf 138001528610971) (lf 138001528610971)) (node (lf 108807751488355205353373736) (lf 990866690986770440) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244349) (lf 792714902841458708) (lf 3244349) (lf 3244349))) (node (node (lf 88255274378863047984037892) (lf 8412499016312405999656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 98415686270988) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007251) (lf 738667309266403340) (lf 2007251) (lf 2007251)) (node (lf 3342703) (lf 8560136011600552755226) (lf 3342703) (lf 3342703)))) (node (node (node (lf 92919001325701) (lf 8265105198911463276568) (lf 1062939679395774500) (lf 92919001325701)) (node (lf 59927477723173) (lf 8412526041208705155118) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526963769429) (lf 129754385449028) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445872510601273245884) (lf 990873288056143886) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7822230220957683957892) (lf 8412553052910864777244) (lf 1153018270220582960) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 963875880890449984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64328745951333) (lf 693629113969360904) (lf 64328745951333) (lf 64328745951333)) (node (lf 3178773) (lf 6308790286) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730837) (lf 7084387480700872769566) (lf 120952453791812) (lf 121508719730837)) (node (lf 95509714830349899919622172) (lf 1026943867859796064) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7315742763) (lf 8560280116893024223240) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 81370169245716) (lf 3211591) (lf 3211591))) (node (node (lf 8412526040113757855876) (lf 864783494948585512) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736542807803314182) (lf 98415686828044) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121131061) (lf 1062926485121482764) (lf 8121131061) (lf 8121131061)) (node (lf 3187075) (lf 1044919782925336602) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 1135032458745249859) (lf 990882084149346340) (lf 548899)) (node (lf 89464347826477860678582280) (lf 9371972902526925963304) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6241755205) (lf 127555362160654) (lf 6241755205) (lf 6241755205)) (node (lf 974935) (lf 9445579719443640451084) (lf 974935) (lf 974935))) (node (node (lf 11543879812) (lf 8412426952121298173980) (lf 5906137130) (lf 11543879812)) (node (lf 61026184060943) (lf 837768494254080052) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555767837) (lf 6051162634893771505672) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889590849) (lf 792723697592205326) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 84122707067016) (lf 9371900838335818137628) (lf 1153018270220795952) (lf 84122707067016)) (node (lf 1564823) (lf 9372062987713613070400) (lf 1564823) (lf 1564823)) (node (lf 61029808365639) (lf 846751500763217928) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309861) (lf 1062970465587003406) (lf 3309861) (lf 3309861))) (node (node (lf 2080612377) (lf 954849989938020382) (lf 120952588042310) (lf 2080612377)) (node (lf 4228341791) (lf 1144040757645934694) (lf 4228341791) (lf 4228341791)) (node (lf 138554371768492) (lf 1152998479010840588) (lf 138554371768492) (lf 138554371768492)) (node (lf 3244381) (lf 6493992588950267789338) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2483200005) (lf 6420241640352802766872) (lf 8560136017098110894116) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 9297996777246626889772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 51133264076821) (lf 98416626171930) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315186360) (lf 990868890010189836) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 120952588042282) (lf 1812111379)) (node (lf 4362477615) (lf 7822320309438543102010) (lf 4362477615) (lf 4362477615)) (node (lf 138553297895580) (lf 792708304429236232) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304224555201) (lf 120952453414926) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 102265185853586) (lf 1134992876326748188) (lf 1062952873400778812) (lf 102265185853586)) (node (lf 16711688377) (lf 1117002666804641864) (lf 16711688377) (lf 16711688377)) (node (lf 57731273269289) (lf 9445525674049088651272) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375413) (lf 6493992585651732906004) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 9372080983420424912926) (lf 1062970465587019868) (lf 15235063971)) (node (lf 1581121) (lf 1044933528968298504) (lf 1581121) (lf 1581121)) (node (lf 70926084202545) (lf 6936669403027247153164) (lf 70926084202545) (lf 70926084202545)) (node (lf 3211625) (lf 792718201510559770) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4765048839) (lf 9298023787849274884120) (lf 1044925280483475492) (lf 4765048839)) (node (lf 24741897609229) (lf 9371954890327439704108) (lf 24741897609229) (lf 24741897609229)) (node (lf 135254360342678) (lf 98418102616112) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727329366077) (lf 9445777877827245113356) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108257235091) (lf 8412499009715336232988) (lf 8117414165925346115632) (lf 117108257235091)) (node (lf 105564995961000) (lf 9298276008120105762874) (lf 105564995961000) (lf 105564995961000)) (node (lf 8657838173) (lf 666607516205088776) (lf 8657838173) (lf 8657838173)) (node (lf 3178765) (lf 103358656905230) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 8486285987109820284958) (lf 8707908141265799938108) (lf 33537050976269)) (node (lf 1548349) (lf 1117009263874408532) (lf 1548349) (lf 1548349)) (node (lf 136904835915945) (lf 74772696842248) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375425) (lf 792714904586289172) (lf 3375425) (lf 3375425))) (node (node (lf 99517413499043) (lf 9371729708147047514152) (lf 99517413499043) (lf 99517413499043)) (node (lf 565315) (lf 98415686483980) (lf 565315) (lf 565315)) (node (lf 2023603) (lf 738667311011233804) (lf 2023603) (lf 2023603)) (node (lf 3359091) (lf 84668301475866) (lf 3359091) (lf 3359091)))) (node (node (node (lf 756688309476966532) (lf 9371909843336049639448) (lf 96762929217578) (lf 756688309476966532)) (node (lf 103915728511141) (lf 7379562416274619760686) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426865689) (lf 16576610374) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457138711704186634616894) (lf 81371242594318) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671562903) (lf 9297996768450533867548) (lf 1044931877553094704) (lf 10671562903)) (node (lf 103915996881045) (lf 8486511185782886891584) (lf 103915996881045) (lf 103915996881045)) (node (lf 59930162274341) (lf 693629115714191368) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293461) (lf 140746078846990) (lf 3293461) (lf 3293461))) (node (node (lf 990895282651873428) (lf 9150422816960100646942) (lf 7382696004) (lf 990895282651873428)) (node (lf 106115557187757) (lf 1117015860944175200) (lf 106115557187757) (lf 106115557187757)) (node (lf 68726792478821) (lf 8707908112678497615880) (lf 68726792478821) (lf 68726792478821)) (node (lf 3342663) (lf 81369766608916) (lf 3342663) (lf 3342663))) (node (node (lf 6912598055) (lf 8486403086197690269736) (lf 6912598055) (lf 6912598055)) (node (lf 57729259987013) (lf 81371846574094) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564565) (lf 792710504929165324) (lf 7852564565) (lf 7852564565)) (node (lf 3416479) (lf 8560280126788628873242) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 8264843990133075312664) (lf 792723698934480932) (lf 1335429)) (node (lf 128104984289447) (lf 9371981909726180720680) (lf 128104984289447) (lf 128104984289447)) (node (lf 6241755149) (lf 135805524606990) (lf 6241755149) (lf 6241755149)) (node (lf 2023639) (lf 76972122734604) (lf 2023639) (lf 2023639))) (node (node (lf 9961448981879698046982) (lf 6346436651858344083484) (lf 129749620391978) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 864790092018352180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 105180088500219139439820828) (lf 630578719186059272) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926621089857) (lf 90165859352590) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 101165338624136) (lf 9150593952646429409308) (lf 103358791188540) (lf 101165338624136)) (node (lf 4362543157) (lf 8265105225299742343240) (lf 4362543157) (lf 4362543157)) (node (lf 135255501365414) (lf 990866690986557448) (lf 135255501365414) (lf 135255501365414)) (node (lf 3162411) (lf 129749620604942) (lf 3162411) (lf 3162411))) (node (node (lf 6509813785) (lf 9298122870339612098590) (lf 127550731649094) (lf 6509813785)) (node (lf 8523341855) (lf 1144050653250650224) (lf 8523341855) (lf 8523341855)) (node (lf 69826438324327) (lf 6493920523659648335884) (lf 69826438324327) (lf 69826438324327)) (node (lf 3162463) (lf 8117306067439661121562) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 90164651655204) (lf 10000343173)) (node (lf 32438747504683) (lf 8412616112101741101100) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974708232082422267924) (lf 90167335870500) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389615675) (lf 76973196640268) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 8264916049926136627228) (lf 1153042459476590634) (lf 14161191059)) (node (lf 7583703085) (lf 9150539925943575281722) (lf 7583703085) (lf 7583703085)) (node (lf 69825364418591) (lf 74772696383496) (lf 69825364418591) (lf 69825364418591)) (node (lf 1157564759124213952) (lf 7382319118) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 4093878299) (lf 9372080982320913285148) (lf 103360401965116) (lf 4093878299)) (node (lf 1531963) (lf 8265105231896812109908) (lf 1531963) (lf 1531963)) (node (lf 66527500738633) (lf 8117414143935113560072) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 8560027921910960783380) (lf 3522869) (lf 3522869))) (node (node (lf 29139809902627) (lf 8264916056523206393896) (lf 9445777921807710224476) (lf 29139809902627)) (node (lf 96718788228421268288241712) (lf 76969236611084) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13577380161132323209264) (lf 8117261023746805940236) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3244397) (lf 8560081968405024210970) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1122313) (lf 900803495874592792) (lf 8560280132286187012132) (lf 1122313)) (node (lf 59926403964941) (lf 9150620983040286703660) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106603593) (lf 103366106054716) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224653533) (lf 693635708220506126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516071190661) (lf 9371729701549977747484) (lf 9445579739234849751088) (lf 99516071190661)) (node (lf 417827) (lf 900825486107148352) (lf 417827) (lf 417827)) (node (lf 1859683) (lf 666607517949919240) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 103360401735694) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 7084360459103108497438) (lf 9445795918614033694780) (lf 86322065875085)) (node (lf 68723570860085) (lf 9372062998708729348180) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835670185) (lf 1062924286098456584) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 9445525680646158417940) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 8412553059507934543912) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 990890333708189708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1859795) (lf 792710503452721164) (lf 1859795) (lf 1859795)) (node (lf 3539315) (lf 1062934181703090202) (lf 3539315) (lf 3539315)))) (node (node (node (lf 900812294652502150) (lf 1026904285441196056) (lf 96764405612586) (lf 900812294652502150)) (node (lf 130304812916909) (lf 9150449847353957941294) (lf 130304812916909) (lf 130304812916909)) (node (lf 103971162662587912732344344) (lf 12013256792) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204511772862) (lf 792718200033984526) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 14429642899) (lf 8412616103305648078876) (lf 990888681219489840) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9371954901322555981888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 128108474425509) (lf 738665108498317320) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244315) (lf 127550328717326) (lf 3244315) (lf 3244315))) (node (node (lf 2080595983) (lf 8412580075608140677150) (lf 1153042459476590660) (lf 2080595983)) (node (lf 106115557138589) (lf 9372063005305799114848) (lf 106115557138589) (lf 106115557138589)) (node (lf 68727060930605) (lf 738667307118739468) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260747) (lf 81371243003924) (lf 3260747) (lf 3260747))) (node (node (lf 15503532199) (lf 8412670153098246389800) (lf 15503532199) (lf 15503532199)) (node (lf 57730333745221) (lf 3422896142) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712114405) (lf 8560081960708442816524) (lf 16712114405) (lf 16712114405)) (node (lf 3359103) (lf 1062934181703303194) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 1062934181837635610) (lf 90119)) (node (lf 15503515783) (lf 9371900844932887904296) (lf 15503515783) (lf 15503515783)) (node (lf 15570903176) (lf 4563820558) (lf 15570903176) (lf 15570903176)) (node (lf 16980549813) (lf 846753700457709580) (lf 16980549813) (lf 16980549813))) (node (node (lf 352267) (lf 9372080980121890029592) (lf 990895278289027114) (lf 352267)) (node (lf 130304812884109) (lf 9298167915131978907694) (lf 130304812884109) (lf 130304812884109)) (node (lf 8255152219) (lf 1062977067421630568) (lf 8255152219) (lf 8255152219)) (node (lf 70927023808625) (lf 990876586591076366) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1677893641) (lf 9371846795140289593372) (lf 1153018270220746800) (lf 1677893641)) (node (lf 1564857) (lf 1035933474928508992) (lf 1564857) (lf 1564857)) (node (lf 9003074085041039229092) (lf 738665111585325064) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 6308954126) (lf 3211553) (lf 3211553))) (node (node (lf 52228882915343) (lf 9371810767442782191646) (lf 129749754937412) (lf 52228882915343)) (node (lf 139100905971869) (lf 9371981942711529554020) (lf 139100905971869) (lf 139100905971869)) (node (lf 110016824881924623630434348) (lf 76970511679500) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3359063) (lf 81371243151380) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 9150296712871999160344) (lf 8560081973902582349860) (lf 1089541)) (node (lf 128104447385737) (lf 8264925065921484406828) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107619411) (lf 1112485874916261908) (lf 6107619411) (lf 6107619411)) (node (lf 113643491687329514818043960) (lf 76971720097804) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 401423) (lf 8412471988117571960860) (lf 127550328717354) (lf 401423)) (node (lf 12752117926) (lf 9150620987438333214772) (lf 12752117926) (lf 12752117926)) (node (lf 139103322218709) (lf 8559919828922833928200) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304359002337) (lf 90167335747598) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 85232590831888008332066826) (lf 9150611967044938924060) (lf 1062952873400762428) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 9371909869724328706120) (lf 8120639513) (lf 8120639513)) (node (lf 57731273498697) (lf 792708305771692040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326251) (lf 1153049056546455566) (lf 3326251) (lf 3326251))) (node (node (lf 532505) (lf 9150611968144450551838) (lf 1062970465587003480) (lf 532505)) (node (lf 12819325103) (lf 98415417606152) (lf 12819325103) (lf 12819325103)) (node (lf 13503584177088541573166) (lf 8117234002149041668108) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3342687) (lf 792718200034115610) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 8264925054926368129048) (lf 1062939679261229092) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 954857686519414828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 134154714497172) (lf 127550328561706) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816699) (lf 990868891218182156) (lf 17114816699) (lf 17114816699))) (node (node (lf 83417800140907063963435012) (lf 9297933718055750565916) (lf 127550731649066) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 8486529196882861523002) (lf 97318524526761) (lf 97318524526761)) (node (lf 1843297) (lf 74774172778504) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 96762929217550) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569883) (lf 9150341752166807830558) (lf 8560280145480326545468) (lf 51131384569883)) (node (lf 94905178124558541550665754) (lf 9150593983432754987092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129453998121) (lf 9445579717244617195528) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522875) (lf 990873288056324116) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 7822203205952626606120) (lf 1153051255569760364) (lf 55528894341157)) (node (lf 141300197728433) (lf 806229005090111500) (lf 141300197728433) (lf 141300197728433)) (node (lf 2023669) (lf 738667307521572876) (lf 2023669) (lf 2023669)) (node (lf 3244399) (lf 846761397039104026) (lf 3244399) (lf 3244399)))) (node (node (node (lf 92919001325703) (lf 9150539907251877609496) (lf 8707908128071660404772) (lf 92919001325703)) (node (lf 59927477755949) (lf 9372062976718496792620) (lf 59927477755949) (lf 59927477755949)) (node (lf 66526426882121) (lf 1112510066856788028) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513900345131196) (lf 81368424022030) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7822122132367603810436) (lf 7379535384781250838556) (lf 1044931877553078320) (lf 7822122132367603810436)) (node (lf 1466515) (lf 9298113881832055013440) (lf 1466515) (lf 1466515)) (node (lf 15504007331) (lf 693629112224530440) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 4698177550) (lf 3293455) (lf 3293455))) (node (node (lf 121508719730843) (lf 9150395795362336374814) (lf 127550328717380) (lf 121508719730843)) (node (lf 68723570810925) (lf 9371972927815693402198) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117020816129196200) (lf 1062924286098604040) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293509) (lf 9445579723841686962196) (lf 3293509) (lf 3293509))) (node (node (lf 8412490009117514285188) (lf 7822284270745919422504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 1062947927746248716) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389599349) (lf 990868890009813004) (lf 8389599349) (lf 8389599349)) (node (lf 3449251) (lf 1062934181703106586) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 1135012667535654923) (lf 90164517224484) (lf 155659)) (node (lf 57727112224777) (lf 1026913081534218280) (lf 57727112224777) (lf 57727112224777)) (node (lf 876611) (lf 12013207566) (lf 876611) (lf 876611)) (node (lf 991351) (lf 8560136003903971360780) (lf 991351) (lf 991351))) (node (node (lf 95118293049477) (lf 7822131141761518780444) (lf 103361475477546) (lf 95118293049477)) (node (lf 1433647) (lf 9298276001523035996206) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 630578715562180616) (lf 1810525) (lf 1810525)) (node (lf 70927023743041) (lf 84669777526798) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 84122774184073) (lf 954848890426392604) (lf 9445723854422925869104) (lf 84122774184073)) (node (lf 1466535) (lf 1135012667536048192) (lf 1466535) (lf 1466535)) (node (lf 1099008067021611172) (lf 8707601867903835865096) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195173) (lf 140746079010830) (lf 3195173) (lf 3195173))) (node (node (lf 12751986842) (lf 9298059819944828796958) (lf 127550328864838) (lf 12751986842)) (node (lf 4362592303) (lf 9372063007504822370404) (lf 4362592303) (lf 4362592303)) (node (lf 138554371768492) (lf 1044912086343335948) (lf 138554371768492) (lf 138554371768492)) (node (lf 3490139) (lf 81371243200532) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 8412471985918548705304) (lf 846766895805202468) (lf 1409392645)) (node (lf 128105521160329) (lf 810742498443296812) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 1044933529773604884) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 1062926485121712140) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 401417) (lf 9297915703657241051164) (lf 127550328864810) (lf 401417)) (node (lf 62125695688749) (lf 9372062981116543303732) (lf 62125695688749) (lf 62125695688749)) (node (lf 123160135106716) (lf 693629111150690312) (lf 123160135106716) (lf 123160135106716)) (node (lf 141304358772929) (lf 4563746830) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 86871888846994) (lf 9150620974244193681436) (lf 990895278289109052) (lf 86871888846994)) (node (lf 16711622837) (lf 9150611991234194735176) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243881) (lf 8560081958509419560968) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440943) (lf 693635712381304852) (lf 3440943) (lf 3440943))) (node (node (lf 1335331) (lf 1116979577060458526) (lf 1153049056546455640) (lf 1335331)) (node (lf 17114325167) (lf 135798813179912) (lf 17114325167) (lf 17114325167)) (node (lf 62129856946225) (lf 666609718046916620) (lf 62129856946225) (lf 62129856946225)) (node (lf 3408231) (lf 1062934181702877210) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4764803079) (lf 9297996766251510611992) (lf 1062939679261245476) (lf 4764803079)) (node (lf 26941055131661) (lf 1008900882047959084) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 135805524607018) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889492573) (lf 1152998479011495948) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 83418980840616371656237060) (lf 7822203199355556839452) (lf 846773491532791856) (lf 83418980840616371656237060)) (node (lf 864788446912544936) (lf 9298194943326812946490) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510338137) (lf 666607514460258312) (lf 6510338137) (lf 6510338137)) (node (lf 3383707) (lf 1062946276330831886) (lf 3383707) (lf 3383707))) (node (node (lf 4093878285) (lf 6641611579735509680158) (lf 1062952873400975420) (lf 4093878285)) (node (lf 855787295844221082) (lf 1035944470044786772) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904835916005) (lf 1044909887320522760) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277117) (lf 792714902975676436) (lf 3277117) (lf 3277117))) (node (node (lf 88255274414894044026257412) (lf 783718701655769128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 1112485874379390988) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2007219) (lf 738667309400621068) (lf 2007219) (lf 2007219)) (node (lf 3441009) (lf 8707709964190497603610) (lf 3441009) (lf 3441009)))) (node (node (node (lf 110511187370117) (lf 963853890657894424) (lf 846773490995822634) (lf 110511187370117)) (node (lf 59926403915789) (lf 810743597954924590) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287332377) (lf 7382532147) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 81370168852494) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957885309060) (lf 8486340029205837201436) (lf 96762929397808) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 9298122889031309770816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 59930430971973) (lf 693629114103578632) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195157) (lf 127550328700942) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730829) (lf 8264979101420431556638) (lf 6308954180) (lf 121508719730829)) (node (lf 95509714816837451367415836) (lf 9298185957018279116896) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449960491) (lf 8707854069482969071624) (lf 7449960491) (lf 7449960491)) (node (lf 3227975) (lf 1044916484390289428) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 9298023796645367906344) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 1153019920293822476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389566565) (lf 76973196263436) (lf 8389566565) (lf 8389566565)) (node (lf 3219847) (lf 1062934181703254042) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5829873772398985314328) (lf 1062939679261016100) (lf 77978150488493595035746308)) (node (lf 89464347826477860678565896) (lf 1035920280788975656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7315497029) (lf 127551335628814) (lf 7315497029) (lf 7315497029)) (node (lf 2040055) (lf 76970512121868) (lf 2040055) (lf 2040055))) (node (node (lf 11544002701) (lf 711654510547943452) (lf 120952453627946) (lf 11544002701)) (node (lf 61026049810447) (lf 9297996781644673400884) (lf 61026049810447) (lf 61026049810447)) (node (lf 68725987057693) (lf 630578717441228808) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889525345) (lf 846766893925957646) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 101165338640532) (lf 8265105201110486532124) (lf 1044931877956026416) (lf 101165338640532)) (node (lf 1368215) (lf 9372081002112122585152) (lf 1368215) (lf 1368215)) (node (lf 108203214782563847118798886) (lf 74771354435592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375401) (lf 120953661784078) (lf 3375401) (lf 3375401))) (node (node (lf 253981) (lf 9150539910550412492830) (lf 1044956066809086022) (lf 253981)) (node (lf 8523341883) (lf 9298276032309361573990) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574823) (lf 5682263784414951669772) (lf 69826572574823) (lf 69826572574823)) (node (lf 3277149) (lf 6936714446720102334490) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630683653) (lf 6641602569237720039448) (lf 8707709969688055742500) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 7379562415175108132908) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933972254741) (lf 98417297096740) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 76972122898444) (lf 2056315) (lf 2056315))) (node (node (lf 1812127763) (lf 6862963500321660567580) (lf 1044956066809085994) (lf 1812127763)) (node (lf 7583703087) (lf 9298059835337991585850) (lf 7583703087) (lf 7583703087)) (node (lf 69825498701911) (lf 846751500762988552) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956119745) (lf 6308577294) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1286173) (lf 1144000075715706908) (lf 103361475559484) (lf 1286173)) (node (lf 12416524441) (lf 1135017065582559304) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642341) (lf 846751501300236296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391797) (lf 6936714443421567451156) (lf 3391797) (lf 3391797))) (node (node (lf 15235080355) (lf 6420241649148895789096) (lf 120953661800540) (lf 15235080355)) (node (lf 4362575921) (lf 1112516660436992008) (lf 4362575921) (lf 4362575921)) (node (lf 62129722695729) (lf 693631312992616460) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309929) (lf 792718202718519322) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134560903) (lf 9371810764144247308312) (lf 1062939679261392932) (lf 10134560903)) (node (lf 59926403964965) (lf 8486529189186280128556) (lf 59926403964965) (lf 59926403964965)) (node (lf 135254360342678) (lf 1112516663121346608) (lf 135254360342678) (lf 135254360342678)) (node (lf 68726792364093) (lf 1062926485256241164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86321931657349) (lf 783712104586002460) (lf 846773493277622320) (lf 86321931657349)) (node (lf 105564995944616) (lf 9372080998813587701818) (lf 105564995944616) (lf 105564995944616)) (node (lf 8657838169) (lf 666607516339306504) (lf 8657838169) (lf 8657838169)) (node (lf 3195149) (lf 103358791122958) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 783713204097630238) (lf 1044938475025793084) (lf 51129237020685)) (node (lf 35738222026805) (lf 1135023662652325972) (lf 35738222026805) (lf 35738222026805)) (node (lf 136904835899593) (lf 990866690986786824) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 8560081965106489327636) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436579) (lf 7084360464600666636328) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 135799081828364) (lf 581699) (lf 581699)) (node (lf 2056419) (lf 8560027917512914272268) (lf 2056419) (lf 2056419)) (node (lf 3391859) (lf 990876586591420442) (lf 3391859) (lf 3391859)))) (node (node (node (lf 900803497552822404) (lf 8486511163792654336024) (lf 990888681219162154) (lf 900803497552822404)) (node (lf 97318390243469) (lf 7896071250339426730030) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 127555362160710) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754603163894) (lf 1153002877057400846) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 10268893319) (lf 9371783744745506291740) (lf 1062946276331012144) (lf 10268893319)) (node (lf 134702322458773) (lf 1008911877164236864) (lf 134702322458773) (lf 134702322458773)) (node (lf 107598678076773038304280612) (lf 8559982879317617229832) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 5906153486) (lf 3326229) (lf 3326229))) (node (node (lf 990895282651873420) (lf 9297996769550045495326) (lf 1044956066809086020) (lf 990895282651873420)) (node (lf 139101174472891) (lf 1135030259722092640) (lf 139101174472891) (lf 139101174472891)) (node (lf 68727060930661) (lf 1062924286232985608) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 990873288056553492) (lf 3162443) (lf 3162443))) (node (node (lf 11342766243) (lf 900812291967615016) (lf 11342766243) (lf 11342766243)) (node (lf 40136939708425) (lf 90163376324622) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564533) (lf 792710506137124876) (lf 7852564533) (lf 7852564533)) (node (lf 3441021) (lf 8707854079378573721626) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 702645112269930520) (lf 792723699068698660) (lf 1204359)) (node (lf 128104447402121) (lf 1116985074618597416) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315496973) (lf 7382392846) (lf 7315496973) (lf 7315496973)) (node (lf 2039929) (lf 1044912086343778316) (lf 2039929) (lf 2039929))) (node (node (lf 1006739465) (lf 6420223628153316507676) (lf 7382532138) (lf 1006739465)) (node (lf 104465417232550) (lf 9298023803242437673012) (lf 104465417232550) (lf 104465417232550)) (node (lf 105181121531399715726983196) (lf 630578719320277000) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 70926620958785) (lf 990882084149297166) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1269787) (lf 9298167905236374257692) (lf 103359999148092) (lf 1269787)) (node (lf 3825639465) (lf 8486466154184659615816) (lf 3825639465) (lf 3825639465)) (node (lf 135255434215590) (lf 74773099266056) (lf 135255434215590) (lf 135255434215590)) (node (lf 3195179) (lf 7382745102) (lf 3195179) (lf 3195179))) (node (node (lf 532511) (lf 8412724190796216795166) (lf 1153049056546455622) (lf 532511)) (node (lf 12953575611) (lf 1144052852273938544) (lf 12953575611) (lf 12953575611)) (node (lf 69826438324271) (lf 6936642381429482881036) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211615) (lf 738675007592628250) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 7895981166252251250712) (lf 90165859614756) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 900814490990870572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330785941) (lf 98417297440804) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523833451) (lf 1152998479011446796) (lf 8523833451) (lf 8523833451))) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 127550328913962) (lf 10403111059)) (node (lf 4362477609) (lf 9298113878533520130106) (lf 4362477609) (lf 4362477609)) (node (lf 12913288357932669026390) (lf 990866690986328072) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1157564758855778496) (lf 140746078633998) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 6241361947) (lf 6420223629252828135454) (lf 1044938474623008828) (lf 6241361947)) (node (lf 33539064422427) (lf 8412679184486756958292) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500738601) (lf 846751503045066760) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359031) (lf 8707601874500905631764) (lf 3359031) (lf 3359031))) (node (node (lf 55528088969251) (lf 8486276985408123666472) (lf 1062970465721352284) (lf 55528088969251)) (node (lf 106115691421873) (lf 98415686041612) (lf 106115691421873) (lf 106115691421873)) (node (lf 13577380161132188991536) (lf 693631314737446924) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3260781) (lf 8707655920994969059354) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2751537159) (lf 7896161310237346398232) (lf 8707854084876131860516) (lf 2751537159)) (node (lf 33538393350181) (lf 9298194935630231552044) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526426882133) (lf 103366106071100) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224653501) (lf 738671705165299726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 117108257235077) (lf 6862999529118679597084) (lf 96761721421872) (lf 117108257235077)) (node (lf 417811) (lf 9298059838636526469184) (lf 417811) (lf 417811)) (node (lf 6913040483) (lf 8559955857719852957704) (lf 6913040483) (lf 6913040483)) (node (lf 3326221) (lf 1044938474622779406) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 8264952079822667284510) (lf 1153024867290693692) (lf 103914386186389)) (node (lf 33539064438813) (lf 9372081013107238862932) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117020816129425608) (lf 74774173237256) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178821) (lf 846758099712180244) (lf 3178821) (lf 3178821))) (node (node (lf 125906229502117) (lf 8486340035802906968104) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1112510063635562508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859763) (lf 846753699786473484) (lf 1859763) (lf 1859763)) (node (lf 3252619) (lf 84669777870874) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294652502148) (lf 1116976278525575192) (lf 1153018270220419114) (lf 900812294652502148)) (node (lf 130304007577741) (lf 954858786031042606) (lf 130304007577741) (lf 130304007577741)) (node (lf 103972048137830297584074776) (lf 127555362160728) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2105473) (lf 846761396367736846) (lf 2105473) (lf 2105473))) (node (node (lf 10671546503) (lf 8486403079600620503068) (lf 96763332198448) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 8486529200181396406336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130307766132901) (lf 6493992579054663139336) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277083) (lf 129749620408334) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 8486367051903113101342) (lf 127550328913988) (lf 6375596059)) (node (lf 139101174472885) (lf 9372081019704308629600) (lf 139101174472885) (lf 139101174472885)) (node (lf 68726792429645) (lf 76968632631308) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293515) (lf 990873288056700948) (lf 3293515) (lf 3293515))) (node (node (lf 11745419427) (lf 8486457129393218813992) (lf 11745419427) (lf 11745419427)) (node (lf 48933166948361) (lf 12012830734) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712114389) (lf 8707655913298387664908) (lf 16712114389) (lf 16712114389)) (node (lf 3383707) (lf 84669778083866) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p25984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43ce45c58fba17123bfc7db0b891df63ec85c4891b1e3c24644298f0610a2209c77d08251dee3bd84128ef31de420947778efe104a363c7770825005e36380168d931b2400b46c58d8a005a361c6c3002d49be1ea840109de00b4932c4172551497e30b925e885b0e6c93240fd885a03f2909c61b2425275e19289d6a423185c90852178c2e485a438c61710e1485630d92148477186c11d520b8802482a33bc6190ced0d4e17183528cfb186433e46338c2e18ca317c6170c5d18b630b862c8cf7186433d40c385ce030a17ec2e105f9475630d91d48a3f186c28f45198c3614628e7c61b239d146e30d851a8a3b186c28e41b985ca06e28e6c61d2399114e30e845288b3187422c52358baa49ba2acc55924691e8e3e487a2a56719c45ce52b1889a104c1f587790fde1db23e5c7a50f954abe33885a6a55b01140f352ab80ae016418d52a987c21b4e90d858480ff1d4c369407d80fa006403f41ed8cae12820f2c1ed003a0792953d26b0b1108be117831a8e831c94380430386061d743a052818d7a4a0435f46fb8fde1bea952c33107954a8e2b4856709c6147a950d29d1b6a04fc705529d827605447e54c6784d24a7236bc7ef0dad31966328c6706354a7e890864f22554a761288dde8f2f1e5c3e48764a53710cc78552878cae161a38ed2870e394a6671b86211c914a561d1929503214a5e0a7813d02a636f2436c61710d94a5618583ca86a30b8c1a842c5841a0b1237cc6f901921fb437644578c3a115a3d8c7e70f614a4e0d584a08faf1f5c2e25291930a066442a528fa3c21d22946c4d309391bbe3f786eea5170c541e5522381ea488a378c7df0de14a2637c92878fda1d7a385c7530e154a1605a80c6a507172c2eb866aa50317ec33546458c8a0d423a5c7ef0e9549fe1b6927d8e3a1fb43a4527ba41e1ee23a7c7c90e9d1b7e3a986de8e131f2438447938fde1e4a93cc5cf0cd549de90284a0a4eb054c2505273817604ba938c4ef09e641b2937c30f0bbe146a3dbc7b707c11bfe3e486fea4db161c935c6790f3149a617382e50049491e8ed85868f83006c04c46798f4a1f0222ac337023503f607e845486f318641d59246869f186433c42fb85c60de417e82fb069e01140ea926781760092932c6390c221a0c2cd8672a4c70b8406c832d05f9493e171924e8f031e04209524f87520d3a318c6170c6118d630b86348ffb493c3fe47bb8fde1eea8fbc61723ed49863ab82f0a4bf0cec8fb434785b604841a3525d85b60d1a92dc7ff0ff949662458187024d1d863f78760a4af1b7c3a98768a4ab028476947398fce1ce23a1c7ff0e851e1e0c782f08e7b07e4153444f8c1e17ac2278627249e1e1a280c50103d11b36366873c85e30b6417852538c32190c33b47858fea1e12928c2e106fe0ca430382fca49f1ffc3f0524b864a183c925524da492085238dc7d30e351f963f387e486030b84180524b842a189c924c71b0fa61fa20c7c7370fc5062e0c58315031d1d6e366875a9feb3fd409d8e428fab185c300832f0c5d1b3e36787d50b891d5e3ab87378fea1cda923c6470cf11cfe367873f06051c663f387188fa31f4c3e852458bb60c6a921c60b05fd490630c83af0cf548fe17082fa85ff0b8417f523da47a41ec1378ddca47b095412b8dfea05309c4837434585b60d12151d0291b92097480542a185420c4c151523b819248e63b286f38f921bca336c2e306a2174418d42f985c20be2334c66d0b9219a291bc2e30c8a0d4a4ebc3230642275a91ac6170bfa21c2283c6030cd6175c283523385c60d3a287c6050cd5142630d820109ce146a1e9c5090b96143a08ec433086e39b208ac11d061604521e7c3d3060e0f3a918cafd16f21a745be522f866e046c18b8236a45b0c1c1898236a4572c345cd8685173948a63048504a44f0cdc11c40db81b648960208092a4470ccc08d522187920f0c18d47b78ece152c365c6cb0f6d487e142921d8086025290dc7bd0ec71f7c3b15219808205ac0495217866a18d243ac4810f171d843f7878a8673185c19c8634889321d418a867a871f0e3c1cd8856888b11142e68448a3f717242ec8442910b09dc04a4879866e47ea43ac61908aa176433b423b83fa147211ac235061208ea438c3390c65217e42f886710e2116c43c486d867618d242fc46310da117c430446388c611b442f486b910a21d422f886aa42b0814909c4e30a3548462fe862c8483021c120520f8fda1c72906c3d50daa1d7c1ef842f011a04dc25a520b87aa105c277802d07c1482620b84ef0b09481e36d92058f921e5a901c3d509ea0f82900c3d5082e13d401c83e08e4b1b2c39251ff80720f541f081cf23fb1d9c38ac7a50e2947ee07c811a8e3f1fbc38f51dda3ba1c7a8fcc56f052609028fbc5fb0c6147d601c820d09e607328f9c021003a47c611680788ed71fb43b551ef8042007403c51ed8b5e16128f5c56d0b0947a61d082a6a3cf0a3c16851e5844601e28f1c22700f11b863f686e0a3c31fb437c51df8df647763f786e2a3b71f043d286dc8e231f7c388444f884a113a06bc0d101ae00928ecc61b03fa0c6a8ebc333022d4756102851ea3a747445c8853b143147462918529143d149e29185271669473e0fe851aa39b03e422a422b8456087418d51cb863a0d5c1de51c989be145a311c60f0c45) (q (ReplayFast.packedGroup 6 0x1bf43b7842307e23a8c826805107d6113482a474b82de1c1e13d809686db131c9db8f3d275a136482a906320d604249d78dd72782409c822824904fe09ec83390350ca20ee41b68707035a05ec0bf8fa102ca4f0c097436da76e3cf49d686fb0e964d2c1b68fa1067a059409993c38036024a822d3b71e7a4eb404b809502ca00ec8228fa11a1a05fc1ff934ea783029c7515247883e491c04653bf889a4ef602883eaa77710d495a53b98f2e128a9dbd3b720c54a4e19f81290e0247843a8879125260db29dbd0552762486482e93ad276e000c822843326aa0fcc82653b7a76248940ae8fa1243241749d693b7082a41129dbc48302fe049c8f08791251a41129dac6d501194ece1ef879709394eb69d693b19bae4ebe0508ea2a75b4eb409b9224a75b04dc79e93ad1bae052c81a8097012609ec01d9027015e343208cc30902314eb60a48f3ca75715b412253a9809e0faa9d3c02d07fe4bb29d2c67b0cee0c1c2e48630a74717a431153a1840a146a9cfc02524d207fc18d539d8676046a9cdc39b0ce54e661498242a72f17ec43853958bda189a9c9c64124b94e4631c8672a6d30f5c9b4538f826e0924046538d8d8e1ee42c34885808622129c5c71b0e754d269a49272a7130ea43225387808205ac04c53858c2e15829c1c22504f20b5a9c0d2b509064d029b4c7e70ad64da29bfc1b10399499601c871d240516de1ea84ef0b6e4992901c41724054d963059364a6fb4bcc260537b8b6e49ba9bcc43307e64d529adc0850ada1e04381872726b54dde8fe81cca6eb00b420a843307fe4a343cb83dea6e7007c07553718df61c7c9add35b024d4dbe33c8776a6db00e427a83e4a6d715b436353698ede1dea9b3c04102ba024a9b2c1df247d4d8e2b68778a6c315b4120535f82ea024a9aac41526aa0f7a9aec03b26b14d6e0088240a6b305940495357882a10e497093558f2e4b4226ac64f09aa12929a9c3210c494d4638e83e0a69f02d401b932326661bb420491e1024d4d3620b83dea69702d49945349875204ca970c03725c14d1e3d28658a68b09fc04a5343852e47729a0d20508254cfe3b786fca51b10cc946533d89ea47b299dc76307bd4ce60808458a3db15ac8f6478b87be1e2c23e422f843e08ba99bc13b091605fc260879f0f421bec3b7812700120faa99ac32d05f94cce21b932324720f7a998d30301191bde37b879aa5a3132c968532f82c24cb605d8132a657075c012532982fe122c09346478ade09021d5c3ab0c8e0d42993c11125554c9601081e8a63f10d498f5323886e4c7a990c0b501914c7e08480c8a63b15ac2cc8584a6370cb408d53198076024a98bc7250d914c56142804301314c4e13f8096a6231bc437e52ad8c024ab2987c44d26094c3605d80e52617074c012530981ca18340735307889a4ad497c93058a260fa2981d25707c14ace31092b2a6030394073860d247d4bfe30583008a07078c0f3850305f94bf632e8592a5f709548e852f98ede1e5297bc44d07d547462b781b123a14bd627483e0a5e71de43cf52ad865e18c23d7c02303cd03be95682fc81d303bc00d80e88f3b1ebc3ce84f6a5e31c9437a52e1882a4b82977c43901914bb621b83dea5d70fd497152e98b4a1f143e3871f0ede19d4973c00b07d94b9632e858ca5c713cc1f052e188720f7a96fc6490b194b7636086bf25b7190c33e52d98756191c33e52d78856115a96ac6ff08254b4e2748590a5a3120c24e52b589064ad2967d2cd07bd4b2e27983f525954b363b5875ea5970f84289875f0ed60fb2964c4ff0b214b1e26092898f461dc20a1d28902854b16021827701214b0e27a81b10b1249ec120520d806e48320a1c0b50286049a960c31b257f03ec07f8024a57b0d4432285d90b92111c25a51dd813a47741205289a5121fd295dc01f00ed4ae60d88240a56f1d7c24486c6a56b132424e51f9a3f20902954c791093949669558074a41b161490d87f48f871bdc3e151f98e4e1e023a9c6110ea6200a8e8c2970481472e2418780a39310cc1ef4809891204a23a3c747100d1ffe0ab802f01191fd621c83e48fe71f2c2d247efa3c2122409380130d8d1fb605a812a8fcf144c1f647df87da16943eec7cb0ee51f6e11182d68fb3086c114831a8faf10dc1f247d3844a0b5a3e4c41924191ede1ea87b6889f117c2274477810a4962224c6190891118e23b8462847f021c11f4245810e09123d4c6132391145e309851687bf0f541ef4247810e091a121c087048519d604391f887c70f541f143e587aa0f921eec3d507b90f861ea83e088a3185422846258c1e1892313c60f0c4d184630886748ce7184433943ef87ae0fba092c085024904ae042812a8253021409443e987ae0fa21f6c3d707d91df629291d08a4f14942934127810a049a176c2d905d90bbe16c82ee85e70b64179409d810602721f5c3d707d51d761c691ca811b0204046464585c619123a3c75d0e8d1cc63ae87308e531d7439447538fce1df2393c7530e4d1c0e3a987028def1d4c37b46e98ea61ba23bcc7ef0ef11c3e3f7870e891b1ea424647ad8fa61eb2375c7d30dd51eae3fa87d68f4b1fd43f9479d8fea1eaa3a2c7f50e891cae3ff872a8f1f1e9440447518f4a1d423c6c7c90f191b163ef86c48edf1f7c3b744298fda10a2363c7ed0d8d1b0e3f686c28f07) (ReplayFast.packedGroup 6 0x10cc1f993da809301248af4bbb807e509a376c04527d10b7e16e82d90062073a00bc6f3002d01265f58083081e2eec04a80970092009c0208c6f18620f5416f82dd0d861bb409b82df05b2041c0634beba2ba2eec02480a718b2020c5f5824905be0b6c16e827704fe30f46448c510056478a8f2c16124e5478e63793ab07aa4c5a5f5c09f17d545760538c5922ba457e0508beaa2bb092416d82dd05b20fac13b8c89187a31449d5915d0e421c440e7803918dd457627a8c6ea2a7098c99e514d82ce12d2772c14d26ad38561438094839b07347728e14a28b133c22684c0a27300fc8f2512b886e4db286ec03f23c53b960508ee49fa718c42e585fd0a3e158a7b3c7610f89351e28987b6839b44ac0e6944d1a8e451498c813721ba3d9c1f8930722be3f4a86ed145225648648a68433082a07341f8915d21ba44e43b687950ec60f7c00092f722a5457e9a7817d1dc94576a268d472256451498c8137260e3f4c3c986ef21ba3d9c05a9159806e4c8a86ed44d1a8e44ac8a29319026e4c1c7e99219229a4246244903b882a4a320e6d3071fa651346a3803b1dca05f405390dd081e50f41f5888504924564848915d2076457c2b681b109e20a5c8e891dd0e42011c000871100f208240e65307a89a351ca2a815d227250f48ac8165229a50fc8ae841b1ece04dc8a2843507f2457c9839152a87f3b94a268d4707d650faa2ad44d2632351aa29c7110e414ad621992b4a8a3034c012544f89061282a26c0a31dc94d2e09c934aa64304e4990544b8bfe18b2a24c3d728894dde9bb83e0a88f010404c5369810601441fc9368885710ac229544589061b1aa21c56b0b561612a20c1b1268550f6202915f00763b942078249287a08b41f5888500f24574848903b008e15ac0d8829723ba060c8a9543f814e4372a1ed0dd014e3b92a1dc3970c820d143a38672831f0bbc0c7904ca87302ec09654378bde18f42bb8658a86b17dc17852a1a52e4a8299ac60d01c24cd23d4c1f50b321ea2a19c3250c491cd63a18734a863179c2a2862485df17b4177542f865247de303923e866b1acc19a91f6a85b03640b8542b8e864972a14c25d1d25509e11181e6a84b496c9c854238b361a3c320939a8c2318e43085421a41e4784121823f08220044095541f862e0a9aa0ec6410c21506e0c18fea85ff0cac30581db05fd0cbe300832ea8330e8c1e6432f865e18caa0bc32f0c0248faa0ac1b10391504e0548cbca8230a3c16a540f8cbe164a961c2570ade0a5c961540d82fa05fc783540b8cca164aa04c25d083e02328efc7630ef5061e0c3847723be27ca9f6c489067e4fb43a0939887030e041e7540782de500233ac165013101360d886748097012c026540180865002a02c04305020252a01c043012550061408098a73315bc9cc4337866e046c18b8230a7ff0cb417c53fd8ade06c412a85a50f9a09029fdc0510fcd066e092819b06d54fe6135808ca7ef16943e6c7270f994fd62718518a7e712240be8128881f00ec04a440d881a004c20793ed067e4fc638093ef8e4a09129f6c33f028e04aa9f5c32b05f14fa617a81e2a7cf08640d981e2a7cb02e408780eaa79f15bc9e753e386420bca9f0c3ff23911dde042856d04b60cfc20987770dfe1c9409580112755480e01c92030ece1c9433c84f5082e06c412b856d23fe4eac2c482e9067a19241c453df850e025a9eec489027e049a0f6c1530996120c20d81eca7b7106401983dea7b313fc2c753d788663dca81ad03501194f563ca93d38ec60f72110c3c504420b5a9e8c165095d4f3e33885a2a79b0bac12f88b4a79705f47fe404d809a1cfa313c2132492189a21dc42508754f261d293c2a78f07149c5c21327160bca40cc2eb10314f1609e817f11194f0e19983cca64b0c54183811a8033006499253c1a64a01d29b9c03d26e601d24fcc0b508ed0ec61d8867a93eb27d474c8ea309de3a924fac9f509e613d479149f59de213c477740df82de026206ac0df01aa009242fc85f13f214ac4fa4a3f947e28f429b8a40a2ab455486282712115455612e825922a9099612c8265205241ea822d0451be94ede137825d201940a612e9028a7633d340a08fb2832703d40c953af9dfa061c7f253ad87fe0fec8b340f381ee03cc012536389ea13c470f5353841a0bac0e8506b85d6399a834d2570119419e38a81c8a0c71c5436e808ca0bb01240288c9e9baf375c27a8e50a0ab0c1431949f380a202722a0c54113e541362f693528f9f1f943e74b478be619625a1c53312592cf63a187f090bf15142978b3288df14b42a185471431119602280e488c713bc2788c3688c3217c231846f08ca11845a3446f968611bc5b1446388ea118c2358b3c8a8341342a085470a7228422a0d04d143e15045c4504d8a86152429e8a0e80f74aac03d49f393e64134596853f1669413629d8545165d27ce4fb89f90a6e27ca822cdfb089a37da81ad2070939409e043936287db01441f6436d86da4f048134fa1a40a1292686c44d08f90db69d8836d20d23a8c2b580a320ce34341f5c03b26890db69d8836d20ba4eb47519063209a028c24184cb07ae343401d8095268a09ec833841b010640d436386570f2212821b6d3b106da4f04813874b07d6059404984b300363cf60999389025d0fae1b693b71e7a4eb47d090632696))) (q (ReplayFast.packedGroup 6 0x56c9da518d891605143bb45878ca2161a313c3250c4d357e1ff83f31abd35666ac83ff07ee463295bc4f528fd465ea4c83ff07ee462a6adcd5b07fa0fd48c54d5ba34a0fcc8cb4d55a56e356c1fe83f51aa9356e95b8d6507e6356a95bc40107fe0fdc8c745658c9e161a251c7650de6033a03bc4f506d900862868564803b008400e80768827104c90284a2976f4adc9704bb5976e2ed418d54bb8ad616b42c154b98ad616ac2c154b789ea13bc1b654b5804600740764501a5464ab42808630a967120c69f50638066106483154b189ea48043b387150e4a5276a13949d26fd529665b8033083232f4a528cbea95f48049768e5e8b0f16b42c3541d8b5a5072a56c15501194f8e13a93e2a95700cc20c815b011a1b643b183e1269a13bca54c4331e1149be2b585ab24dd50a61379428a41315b49044c31889a30c2a53c03308322fac0ad9068a94b10cc0ad90692699528ea5086030ad152862b4856709c61432a4fc4f50b1152761049410a9373a7497b8ea09ac7080c9cf4d599ac60fcc6ac54999ac20fcc6ab5497806612b4259842f026e40e2a4ac1670965119617a8464a927058425a5303811a13a49815491899e50f2a27c4cb289d523e8d684f320ad52362b585ab2411522e0da8024a9130b8407554878ffa19caa42c32906354dde2799376a90709841279016828712240a15481a3f6143a976c03725d94dae043936a8943195c0a384a0a8f300b408382eb029651e48ff5285827a041c1759284a8ff105c1f0947da4361622a3dc04f25ed51162b59444a8f3004406354778ad61b1aa3ac56b0ef14eb620a93aca8e710dc9905471a5c248e4977546f829a206a9c6c2670cae4e32a36c3a50cf551ae0b78096a8d31134a2e5467a5c210e40a68fa19f421d92996d35919d12fde09e87ab867e04a22b8c08717ed08fe11f8241068215c43d545878ad6161a3cec15d2659137e26f879d0a2d1aee33586baa8c715ac2d79462a3d747ac3b35265a4ca509a979c08509164bcc260545d821251723f9c0b502724cca3dbc51309de16bc2b5841707c21b4c3db876705561fca9eec00323c24f72a32c4f526ed518e01c84f504c61b4a809d0150866404a1c2c1d906560e1417c54618ed64bdaa2fc43326a9517601b84370f150a2e0b7828aa52f144c94b52e380724b8aa2dc1690121516637d93dca8af0b8417285cf0bbe14140f45455807a043c05c80e6a89b0cf4123543f82be04caa1ec44d098150c607a831aa85f1dac3f354278ada095c95c541d8ad61b4a9f6c42f07b94a5e2b79296a3d7098c33c856d27da47aa977c13f005a041c05a92eea7e7099c94351eb84a247aa9f6c7250e2a4dfc15992b8a7d312249f4538d8ad616bc9c653e9827e127205fc0f5017e04ba9f3d44927cb1e440f652a9a892120c265814d08724aa29ccc165096910a6149825108511be6083934b027202d437c5385849a04f419f93990e8204a29bec6790b1113060bf848b09814cae042848b25aa4d2a936c1ed0cae49b296fc13d0eed4a760a6929c88cb02ec0af8464a53b10e4968527b8906132c9be4bfd810a2ff2214c64724f610a2098c16702614a5e14985a49e63052409d81511e6107860f0932aa3c7079492882d68f5f006c3d7514d81122a6694b929c82ef05e454c8176a0c7055421b9039811a495c1ef5019883200cc0a2833f229a023263dcc7b2072096480c4cf58912120c67a4c7b84d609548474c2d985a10e42198c2a985b30b421b8c7a981b09f4332858e980b4b8492b87fe980309f4a0546478362191a5fec48b0d8d2fde241856f0d8d2e96027915c8253122c0bf812887130b84171838885bf0b9c171813281f703ec07a8464809302b402480a1180209f4602814f01423004024827917ee09f4602824905b60b6420c8033011a0b7c36e84e90ea24b7c1b74049809202840568c00972b02ec0af804505ea03b216fc419006609ac83182de8093012405080a917492a6605d81349527182c91f43778b92175c28542dd8c364e12024c0a105b60b7420c803300922ff42b7837718262a4c5fb822305a20b5c606828f07ea091c390876307420f8415384e903fe2eea549c2dd05b200cc12a84f327ca478a1bbc22d19120b4416b83bf078e0a9c2c9867b040a0ddc1bf8a92952b144c2d8867117292a4e16d82d915322a542cb8a92a7cb1c8438881cea7c70bd40f2537780724dda9a9c03526a5050e01b8142a61b01149865333806e4cca906c41b24191fbe04287eea587105c96153e1849a4fb2965c03925954d3e09c934ea3e310148f8512b882e44aa95ac4152569063e190818ea76f04fc9f9440d8d2650c200ac01508194eb601693e0a053100c9d6426586aa099242fc269205111be237885ea5d709c49db52c980724baa8a9c279259110a620b915287b30f6421447f5806e1fd28f9c40523e54e561d193c28f53148c3d45393807a4f92177c32105dd4db601f93e6a6af0e5ca0e533d8bda4f8a991c41726d94c1e1909394a51b0e5c9c947ff883a1ffa369c4170da60f8292fc37f285d307e358925e81fb187407e40498092307a8f1c2db05ba457e2b7824481df03bc0f2515d87ea1f9a8a6c6dd0ade4fba644c22d080a01f416882d708460e849e186b50b2531be07a819098b319948a64c51880a108a61ec22700f930c624184c097d7) (q (ReplayFast.packedGroup 6 0x47c40f480591dfe3c2c18384fd1e2a14065f5815120d113f621184d90a010d8e01e80bf083200cc1b183df0ebe1dac77f8f0b23e2011c97b8f1c86c708b401e80bf0066020420291f1084601f40238eff1e161af42198f150f92518478e409f8142027c1b182591d71027e04f836306aa0924644836304b213f204fc36306aa45541b1826b06aa092405f809f007a08b420291f105a20b5c3e9807d00b2015c1d083330be630ec955409f86c6096405f8ebb017e027c691436397f60d8c5ff8bfb049232245fd80a1015232da5ffcbfb017e02847704bfb84922fec5ff822305ea0b4416b936d23192ffe1248bfb245202845ff5229807a08b48f882d105ae01648c6c3bf054d2fee0508bfb0152330a5fdcbfb014208948c64bfba29a02845fd918d81522fe28a6c0a1017e3a8e0548cc49a2b3a5c12a8eac97ff3a8c12a8eb897f713fc9f14bf99962095465941239d4a095475d40bf97f202fc20c8033024613bca4c83e10ed21b7c04680a1029e3b8a091c0a117f202fc0918bfb06c639c48318f0897f70284019841917f202fc0918363029e023436c876307be10bc36e86791d7252ac789841907aa48a426c84af1e3605848c68e8a97f302fc138825d01423ab21b1c0a11dbd07a601e8079264e01f2091c363045a048c01f81e9080a2e568f8807d11f31f4c02c8057254617f619d81168be7078c16882d7074248849e141e986c6048c01f822d017e022420291f3084647c43e9807d003e016408892a303d2136435b82d5054e0e9c1d6813502ee453447c819f111907a695686310bfa07a21a4c14f1cc9048e0918b950be602841a44b95817e0d8c20c8033240213d405087690dbe02340a8814f1dc63b6ca0e8405084613640e645f386c600f4091822d017e10640198405014201e474b8e9b008e053c04686d50ed6526a1d5c2e72911048e97580bf814215cc1d580bf06c6088c0918735083200cc2f983e10ed21b7c04681491ce2526473a45f3883200cc2778e71029202342f98f088e6b09d420c8033036a4f8c09b93028be7495c976422182920232091c0bf04ea0d8c11080bf04ea0d8c11191f30dd902fe1d58355017e048c0508573083200cc4fa83e10ed21b7c04681490276397c2f98e60824702840628573017e0eac1aa8419006627d41f087690dbe023409d81230e6a17ce1f087670e4a1c542f947359d72526475e412386da526475340bf86c60eac20c8033080a08b403e80a102460d2490087690dbe023409b81490276398472e94b1017e0f1408b4349883200cc72f8149011a1b6474e8763295d048e1d58363080a08b403e80a10fa60d5420c8033018a00f408891f10246480427a87670ed21c5439286df011a04ec0a883490be749942b681b126fe51fc8ff93ab0be60c7c178863d07261cd492e434997fe39ec75a83492555048e1b18405045a01f4088803d23e2011c00f83ab01421f4c7498bf91d364aac1df82d5051e0e9ca1f8e7902461db4a4d41238ada106401983d50dae1c7c813808d0246090a3e9c61b0c2e159a172c3c705ad078e17082e503c511061e387d2875702841b1824904ba0eac019841909de0f845ca85730a421d949028eb1088239840a48eb309de0f843af876b2666002497b8eb68883088c0da813702be05b473d8eb5091240ec75943ab84ba09241b183ab172a1104110c223007e10148f8822100fa015c08b4b95814250a235ecc1f29450eae12e824906c60eac11186ed23e611060508eb887570d8c137836d007a09bc124822d23e20b5c1df83c501422fec5fc92aa86930d249974363883200cc05483ab09de0f843b486df06c6110404680a1029e32da220c363015209c412e8d1486c700cc20c83ab09de0f843b486df172a023409d8149026e02841b1827501521af46568caf05ea4794232822101f6046a1d5c0a928562e5405483ab0d7a13a422080a1175f32fc6028cac8d7b00cc20c83e10ed2028436f8cbf02a20232220c363172a0eac11280a927c60284a5243ab81520eac0508033083232b40a4808d0db21d8c5d7934c87570d8c11280a900661064220808d0dba1b5436c87250ea247843b183e109d24f8c0508045196632dc1d5932f195e1eac66043ab996e32cc19e83ab275606bc0f482e9297e0dac1b78cc9076a192426c86bc88830d8c11280a9029e110414794c126a111060a780a908824d460508cb688830d8c11280a904ea1104019841926a12ebe656843719792e5612e84fd8152531a220cbad175e04dc09d814919ce333c5ca932f088213f2a15c0a119850d8e054803308320d8c27783e10ece1da438a87250dbe531404680a1026e053c09d8151029232c46598cb7195e32fc656949d24060dd4997436381520aa40198419298a531c2b6948509ea48040d8926528fe1d9c3b4946523fe1c9436f81f1063e4eac046821507260d8c31e813b28561c5aa42c0a92909531e0508cb2a98b02a41379485814232c29c4d1e5265e4e24a4952299e4a3b7c2c38f268f5f131c21145e385c2521227ec22503ca1ebc099837305ad06d602282f527c61bb401181b5245203b2220c43f088213f41a585e2a98709d437653518dda4f8c0d784e926a24d82a60c27505a14bd63b092f4a97f19441dc8370a97b13d4a13945326fd1aee2e385d10c321aeaa4cc56b09de16ac36953b58ae2) (ReplayFast.packedGroup 6 0xc5c08c49c58c820d12381c5ff0c610b0e38182c3056e2712381c9cf056a27b2095c7030e4e04aa5d6cc4107d62eb2a6dc76b07d947d600591f4a9b300b401b8ba894530cfc51442cf854e0b3aa6bc67d0d71535603694d380ce0092a68c05123b9533e38881c8a99b0b8c173813483c709dc0f154cb8362418e01a9062871305b41c454c984f2078e11181e2a98f041c0868c2a871319941c454c5802a4b7aa60c16505bd52f62fc831d24c30d5c47dd2610eb9239647d835d11c952ee0b382dea9670a1c04c545982de19941438388a76b09649da438784fa089427f93d9070e0792a1fd4b31a791306265817f25e6130400994590f3d0d2e05d834b287d4fe60f6865704da4a9a43bc15327f1161e20f82710b0d211e423859910ed52c60a68e1aa95f13a49f6548da9325234000942f0f7152ae11d93f50a12079aa54c2532571529609d8fd68047011413a822505ea03b401186ec9fa701047e9549d867e4b5624592d50251526e1e482d4a57b05949ac801b025e04cc1d492bca92b058c9ef548984a6346a8aac1b1010e4552481c25b26c1128e25183de8db3240c36c54858e4a4d82220c2750881322e0bf934b0916322a8aac0b5067e1b143909154a8d3094ca34419b85d602d419f91550e421c8c37886ff0e9e066c8f15479817650faa34c33f22a9519699293c28acb106c2b24ba5a4164b345d254618c9e52eaa2dc27b2857058c04b5429864a084aa09c15927f3195c25253f7a4021d9437984f5082e09b4a3c53f18ae21e44a2752e78f4242623e3c60706011f162b585a50f8a1f1c38f876f25ce4d82981d30326954dfe0ab87ff240e4eea262c671099a113426252df8912106c96f535180624fe25b0c4cf16c127de26789f696c311345b053278956164a987c41b24f54c0e26087030f4d4bae3f78790a53716c42d2525787f24c3a1f7c00907dd49162b793f70c8d48a629d81c8a31b11348a292892609151e29c854726fd45368c6914d1b994636137918c90fb042443e51e3806a052c17580c681f303e422c518d84ae37828aac1b122bd453612e900ea0d3122c0a0833f036215bc12993f10fd9418e17581ce9fa709eca2d4a9984ae4dfa248c49107b91e86226817f0982122c09e81278f3e1e8437d876f1532049a751c7c50f8e1d843b783e100021f9a6a3c03904ae52f268acd151c5a0ff47134d1587ea0fcc71c4bc997922f1c18d41e3807e078a646cde304a6381a645c6fb0f3e130a61dc4f31a8d3076226927a93ef113497949038ec60f9247fc6f30e2520fe26794688fb74ffc03e47ab827a383a39acc8b191a0c6a330c27d05c919168d683f3233510fe33094948043185c30d85c70ba600821a4c5d124890cf648088ff0a56240a073c151029e3b6a05ec43f017a039a110c46f166a2cc429989f6824702841108123017e10640198ee1067a3c540ad808d0db21d8c94d83de867b02fc1108ee102460cf405f82211dc2048c20c8033029e023436a86d923c21d8c1ef842f1d763b840a783490f563c721a4d3891d190cf673990631e15088605082210246027c29080bf083200cc8a682230e6a39cc0a4883e8443028404f8123017e10640198ea525c61d9c3b487250dbe02340a4813b02a239cc7468f15265e3aec19e81b122be3ca2091c0a1017e191405080bf06920884124809f083239cc0918c1d183600fc11187db077e0f141e392591e56041478592ed086e2ffe31084d710e90d260508ea28667014496542218142092404f8521017e0ccc78a808b015233140918eff1e162fac3b2920520761224746864502be0882199c249013e148405f80a9198a0ccc091c0bf02450cce322816d0443088c0da409f8142088404f84191ce2052478d8f0925da4ccc3af80090ed64bdc77e4221813e10640198333044208b4202842300fa13ec124827d17f213a41f087690dbe0234050834897f70c5c1848116869305241a44bf98b1a307c2b444fb85a216442c984fb183e2ebe8ea85669533002497b40c18182111a110c333013e028420c8033015232b454c84e909fe0f843b486df17f2088254cccad15322ebc6068cb720c632f254cc24915322fe242cc10b086e21625b2cd1504b209ac7494a99844a13fc8f193d8834b0c240d24333813e453405080bf083200cc7398149066620fe04686d90ec64bb47854333817e1014116807d183a306c12482d105ae0ccc1d092ab2272048a322cee104b23aea092c00902490d8e8ea8560813f028404f41a5860e0a9a04fc363013e069441f86451e2610640198151011a1b643b194a907bd191604f8363034a20fc20c803318023b7c0a7808d0daa1b648f0876307c213a4322412b82560044122483f807a10640198089045a10148f8807d08461f4c00f80592546044460f84fd0b1a164c26d84e904fa1adc1f082d50ed20a9c36f83a7075a023409a8a988c8b3ae460685011dbe3a2c0a787ab1e3506960d294128a034cbc8f283a90c8906961b1809f034a02a420c8033197e140465d41a5883200cc0548cbb1982133c2269337195e4cbc8f283a9032203d4080864509d20f843b486df011a053c0d28cb704fa20fa322cc0d0c8a16323e4c44d099a19c45b2436381420d8a35ec39f05a913f621187d309b23f4c9514363a29a00f404f80bf083200cc7918c1b183a08b41b1840523e6)))) (q (q (ReplayFast.packedGroup 6 0x19f48a088270cd60c4c99287e90b96147c3e885bd0356069c4234391a4323f4c02093450cd2148430f86a7072219ac3e7c5cb0c0610842b4855f043a147a1b1c2c706c50e461da92191fa601049a286690cfe4d9c91b8095110a03144b087cf12ce0c8c2f486250fc61cdc31b82a90af2253c814933d12f207141c8910f128125862eb85c900824d14442850c929f18dc2eb896b0722443c88d894f23aa258a3e7c3b50552259c3e74077833e068c90c8fd300824d14334867f26ce48dc0498137012a092444282a9018a141c0c580770bd217ac3e780e3132501de19183b5246e221415489670af201dc3e7c9712052258203bc53700ee1f3c312457992de40a40c5896480ef16fc2de8579296e01dc7ed909b22fe45dc00a93f092df062c4b9495f80e648ba4a8d4b709e63e8c708905e904f187c334867f110a1afc321867d228219ac16a85e5245a148431241a3a4323f4c020934526ce03140d18827033e03147e9804126ce48dc90c93450cd219fc33585d90c861ac4442915112a2062ca0b81ab12bd25460c582a9033e25441ab88fb0f7617dc4cf89ab096e114c4cd4951835625ba4a0c941058e25424b3d1f706560c2418382a705a9209e90c8fd300824d14334867f26ce48dc04982a9018a067c0d389750316209c06d80d9132e52f44b341a3a46e17ec0d1819f12eb062c4ba41a38c0e17ec0d18669134a0d5c0c5819f12cd269630385fb0b96179433f82a911f626bc35387bb155e26944008745251a05fc0c58966935f06ac55249a5871a1904a11867314e2165c8ea8aa691f70c7447d41a38cd219fc91b82a90346180c2fd860717122b443ab8aa8834719a40d186b10316067c4d741a38cd6190c1da8669246e221435f9151282e062c0d181ab1545068e4d2897303462b0a4d2c31d0cfe0aa43ae83570eb21eec39c943516da2e2c25d89a4a2a319ac2eb850c8eaf0c743ae83570eae50d288dc59721f540a619185ed24c10d260c583b3045252049c942298452086c3ec834924f1353e6aa91712052353a081c0fd004a040c22c51158c82443e2cd90fb8ce616f483fc7d110091af691983a70d79139e10084e703713f0e0e2836c9ebb07140f9938a8c6b0cec31a8631080a172c08d831701ee06e406b4e0382d24542433c313060e08c23cdc12b0f35167e88a90fb10ce167c7ae92551c06446c02083d701264d9ca6e81371f860734042907f0ade5272876c4831dba4f92433d2551c06167c7ae9219221e1054876459f8b3e43b2416c865105a15144334ed384ae474269ad2cd07c5167e2cf8d3501463b4a883c0b5028203222cfc59f221e47e4915935d1f86441c9a7817d1da548f61f993be8b3f44542418415253a132c76990fb0f22020c0c192a90dc21e0c26189f30b3e446a915d0fb07e6441a36cc26f0db147e692a8e02a2b704249905151850e511a05bc7cf0b79012e30981f30426085439f802b257206c402580b7262d2cf631e8659167a49728a7c3170a3d0cae19591f6a2930e8c0c85141875e4b6a89ec4cf099644ea89acafb16ee1a3c5bf47878bda1e1c82642a3a47a0a8a7b0c66f2456538c5884211841608441b6407780ee449242fc15102923d82132c26510bd19be33794e48db3106436c513188365182893c3f52919436620e937ea11b0f5c5fe46f980521be20a1c41502850136125804ca06f02ec9a449c5872e2712206c32508191fd620a87f4a067040496b4fcf810e47e2770c3fb28f5350e6a190d9014e3b827b1c17d1c23134c2198415091240ec9d993dd0f21350e8939141226a0fcc8198d431dc2048c7088885081e40dc846824900723d8c8a4841508660f7c3b3872523a2456a7b1d21926ba3d8c7e7912382fa4d3a86bc297030d40ce0518ee09dbb0f5ca3b485f90be423412790d89a7f3b740538d3e9c1b0eec0e64d3fa1ae1eee3dd914f22a238341f58d3e8f771eec819888529f5422616a805900ae48823ddd1230f7644c41f9913c8f773b7484487bb24c953ee706915181423b7269fcd3f01463b723ddc29722a11de626c8422892313bc2b5841707aa1eec3b08779092252e2a7cc137263153de01b9498a9072c64432847916a94aee00d92ba8d0b1a14a418ae90d322d7aa41c6830d1e2b9a342cb5715ca1a145ac4a4184d2520a51dca4d0116245251cca391482117c51d54f588d62172a79c15b26a11f769fd87dd0b4b16ac289856b0b4953c62ee8442a9df3bdc1fa8f08a75f0ff4322519987e60ff49d79198803f006c00f8078a9db53b470d84351b4153b621b84331b4d53aea5b948e969314c429e8b48a9d3538c91594e7a9c6539aa72d4e92456538ca7254e98d0e1a3c3418b12a9cf1a645d054e38d3a1a2ca7154e58d0e1a045874dd78d26375aa71c695173d538687090fd08723d426ebc54308e246ba52cc3110bc2115a36cc0330db1295e52b8dd68db31b640464a5789de13cc6ec4a3d94ae28f42988a58a53b105494e5289a5ee4a248a254df850e037aa6ec16924494fce2b5841b0b5e4fca963c03b1c292df60b194008e930cfca10874906d5289e22692c727790bc63f487e30e361cdc10a82f100ba031408a49cf926e24cc344891a9397272c4e78af90d1e2df24e7c68d0d422c524e5c69d0d361a1c57e41eb808a0bd40f549bd939e26f415689ca939f0ac415c8a268233) (q (ReplayFast.packedGroup 6 0x7cc2cb821515ae018c1d7884f033e064c4bb40f181b2069c42740e381b2069c44040b786461a7405b40b98082024c05c8aa101b221a205cc0410126036c071884a80bf3f4c0209367012a0b1c35e82c900ee09240499219268a22141548ab3017203ac20283f113de2c4c192860f05b6203c4088b0f051e148406280f7161615840f984e905e614342e685e50c12182c5738a9f034621548e68aef08be1094983924b0fd21f8c178806100be1c6c3c28213087a10ec0de841507c21d9c3af87250d8608fc07890b3214642c4876844e85e717742e584e508862b9c0d18855264a035c10ec203054d068e2f5806308ea492a07bc521018a47542a885dd09ba172c582844315ce03dc54f80d910aa018c23a8d4b1ace13d468340f78bd20c940e282f30e761cdc3d687e309f213dc3129307086616b483040eb8ad203ac2718566817301dc020809505920b1c4f780c5055222147e99417153e02e421193670d7a2acc58792190316261426d8adf0a4219fc31486ab162e19041cb911b1616139c8ea81030a9e17745778b05088612f40e28ae708ba414a05cc31f0a42155c2a98b05161617dc7ae40778082024c09b9367012a48647e99345110a0aa433492370cfe01dc07b92830172062c1c78521043a0b240d184230c0610148ea86a50af24a042ec863723f6114c30287cf104e446c1ce839712d90876334839104390e3e0c592830cd20924283838f0756146428786a9059a1acc29191d31705143e4bf809b14f10e4635a86b107210eae28886692506141c1c782490a1e1aa416686b30a461df41d5452383161afa287c18b05aa4e5c1c8ca7d0136260a1c7c67f246e0aa416482c722820e3c1c894170a1e148c580852913d9143e0c5864287232c3458a8ab10a460e421c7c18b27422c1c4f58aff12fe14ec28740b980824d147e99219250603dc03b8093026e02541249367110a02e416482c70d4e141c4218847274227ac57f853b071d211e28388430a460e3a1c8c5970721148e297852313d1210e9418b0113da47541c78529160d1a9e164828f250619a40d184230c060fc420291d50d4a15e494085d923f6114c30286a70f9e165c413caf715ca116c57647cf95fa2bc422d8ae88d4f3ca47538ebd24ca3bca302caf515c6116c57541a38cd2148416492830cfe48dc15486b10d4e068c5868b1515620e74320911b23aa2c2205cc0f700ee48647e98041268a19a433f9367246e024c09b8095110a0aa430285210172087435a86b10d4e068c5848b0d162a2ac41ce86bb8c82446a10ec6690846180c359855d05a902e690c8fd300824d1433492830a3e087416a86b30171181602093451fa648649418519110a486402093451fa6141c334809504924d9c0c5838f13ea0eac35986b112fa068457943ab97122c0c5c182cd045314bc50840f780ee48647e98041268a02541249367110a03dc28382290cd6172c3038519075627d41c78349059a2c042958afe8757141c0c587cf0316141c35d8083049218148e2915723760eac86347cf85920b1c1a4864386da143c4a1897d038a2572302c66904921aec28786050d52190c4a9859912fd1aee1a482cd0c8614ac29b8afe8c87260404d8a7a8c0b020c30290bf216e422c35d90c48453221490c8041268a3f4c07b8507012a09249b385d70c8608a416482cd031614641a4838f0d7f020c30290bf216e422c86290c70d77429c20d90ec8c0b143c0418455238a455c1d591ba88ab0a5c22a450f830605f47fd445592b625542cb895687670a5ca6843aba98a106c7fd900521da3f921c7cf131dbe3ae474594c51e450d261c78349141e149450b43498a7e14cc5c042298c86175c2ec85d1110a486402093451fa603dc283807726ce48dc0498137012a062c1d582d507660cac8e7834908aa47ec229850f0c0a08a42bc450f96922b621a4c6430ba20d242034455910a3f4c90c8041268a0254049813700ee03dc9b3864303160eac16a832b246e0ecc2ec85d123f6114c22a8229a72608a21d5c6690c86187c35f85d9110a141c33f82a901120b1c210854106da259c22991fb08aa01741d58ae1153607144f343ab93ae187c2a0836d0bd60eac31287e90dd602c4287860588be11c456d450fa2e246b496190ae88ab353c2bc8adb08be2b621d5c9d707562c0454e89ed0a7e3f0a1d5c0b70a8a14dc4f440b7816e18921c7c5450a5614dc50640f78c3e02e64428041268a3f4c90c809526ce19a403b8093026e180c0d1817b0d6a1aec35385210cfe48dc154842112ce03dc05c850f0bae18dc07582c70332215c4218853071e443a075cbaf05a902e602083ab01d6528c05c82c7076608aa07bc041268a024c44294a3043a08b422a80f701ae06e427384e50abd180e3348423080a15e4301866b22a217642eb864323f6114c35f87cf08c1180e2e685cb0c0a180c2298461264a4b743e7c2cd079216f62b0914f023515e62bc85bd0146346c6b38d4b2586341a2decee91e0a3acc7858f0707aa105c9f845799ad2028c78641a3a46e1f3c0d14391872e190487d41a38cd618dc2eb86690d4e1ad4290867f0552062c4c0896d130e0e5c88790fb0b2e254c8ea897e80ef068c0cf807724323f4c020934526ce03142bc818b072115e633485210646187c1da867f246e221415484230d7e259c20286430af2) (ReplayFast.packedGroup 6 0x6c49a28d430ada318462f8095049208b48f8840503d23b5c02383c32822477207bc41b07ae45143cf8793204e40ec84040f19f963ea420d80870ada3f1c1eb8fc90f76113493d81831cfd02de0208fd3012604dc9b39219110a02dc7e587bb1f2e3f1401c8fc901d70ff4a2f40b780824d147e98d43012604dc90c80eb01e244bc05b8d3e81e31eec0bf80b7223a0ff470840eb810a221489d841b0f76447c8179085225a15b496494490ebd038e14b87dc816f44f403bc48b02fe0fe4093943c809701049a28fd31a8600842bf857526ce4864442807709ea40c47cb902d205e012c3dd4077a6ce3f4c7e28041268a3f4c6a180210afe15d490c9121223e1eec88e804b889a1302010cfd3004202dc02580772249036e0e2806480ef22147e980db009601049a28d43016e13c4815404b910a01049a28fd326ce008405b80db0096038c03b80d109e2427419f8fdc81a3426c19f8fda80ef40ac7cc833f201d012e01080770082024c9b38fd3110a48cc927839f009603441a985d724660c4c0dc86bd29a648b2071c0db016e008403b8041012604dc04a824926ce48647e99345110a2b4c07189e5059a2acc0d3884f12be2b4c4068ab70a724604892909b22ee4b7c7ed40e38a760db48c09125213606fc0e293ab24fa0dba06dc02100ee01049b38fd3268a221406d83d3159648cc927839f01d5036e05b80210082024c09b809504924d9c90c8fd3268a036c0718fd7067e425a071c88501c63f747d58f99083615b49fc8fd881c70cfc84e841b01c61efc90281ed2131038e84d94b9213d036e6a19081224215b420d92a70836513c69f40b989ca06e205bc02100824d1444283d300ee024c09b809504924d9c90c8fd3017202dc0c580db13524664a77940d283502de26383d301e2038c05b80f71e2a064e20a81aa81ef105c0d58eb503463a7a05bcf051e1602dc74e40e381ee064c6a191a71fde05f40714193898e064c7f480b71f3503de26380f7082e064c0d481ab88664f5425241a99f3a3eb40d1c56d0161064e0be818b135103de6a180f702fa3d8c4d490b9249e0cfc56540f79f463fdc01c841508663e841f040f193ea52dca4780f112a213cc0be8fa281e3400c7b191b881b752dc9d7948e81730104442934526ce01dc01083d3031602e45b789a313ea52dc0c193ca81730f4c0d481a1105226a406d80f9296e02e4a4740eb960a067c4d440e3882a38442449293216102de20b920101621d942089276816300e495b4061936225642cd89b480bf1adc26d404b80be4a42010d3670316221402093451fa64864049813700ee025402580b104920aa40308021080a10842bc80b7059a0f0c1e486bd01c61ae433e85d90b92175c8fd84530a1a16f423040e38a42154c35680e3136225644bb89ad136a0e4c35d40e383422a1c5bb8ac516e62dfc1cc86ba8173268c4ce845b133102de16a855d0d8100869b3818b110a01049a2921900ee012c049813700420b5405b822d00be067c2bc80db10f2263c4ce845d1331008621193670316221402093451fa6486404a824900ee012c04981370162018416683c307921adc01094a10ad2159c95185cf0c12139c081831703d2046c2bc80b90332263c23c89b28173220c434845f10e502de9b3818b110a01049a29219012604dc03b804b05aa2b7c4c2822d033215e442a80db10f22b9c22e8aee816319fc26d8423080a062c2bc84d71346067c0cc8afb28ca21ea030c18b039a01840588087016e3cac77a8f211e063c6420a90ec816f0a5c4ac818302fa4002058d0a11d7e432c86190ab217a105404190ec80c3402486691c7298a470202fc19f034e20a2025c8851fa60184a0b805f00824d9c04a82c70d7a0b241478077012604dc1249219268a0314025867f09b6108c92091350d2218d40d3888680970aa40258423098e062c058819f12d102c60c580b1033e25da058c31d05520e341ab875d1a8623ec3dd87590eaa17042fc87390e860d14176925d284e122c39192050f46127c89d912f033e4512025c521080a155c2a980b10172012c4f287571425012e18e81f300960e3405b40b9959e1d5c5c2404b863a07cc02580b7959617dc9e3404b83e60c7416c83570eba23ec3ac87550b8617042fb87b10e321d0c1a28813102a145c92e856f009502c60cf81a712d2212c07a939c80c3017c7e9804126ce025416386bd00ee024c90c9345110a0aa4062806115aa02c405b8aad01b2069c44140b786ae23ec2f285f70bf22e345ad94f10a1902c65cd867f0d42136c5bd406180820254163805f1fa64d9c35e807701260aa4062806115a6038c55590290cfe4904a714061818a0aa402f869d00824d9c0498095049201dc1638fd30d7a0b2407580f120520e34191860f07e20a3c2909219110a067c0d581a7017217ac05b86250fc21fa43f5871b0dd61f443ad85bf077a15ac0d180f700c2276406c883280c30004002808900c2085c058803923ba064a0d1c2c9058e03ac1f8888509d20d8c26e81bd09ea404c16d833f06823e740d18f9a837b0b6c0c9833f06823f5c7ea81a388621b3a07bc56b28fe064c19f8f99036203da0c9d093212a4b9c7d540f7839e1c34388920f0f7a09042c4841b212d03c634e83230a4203144f280f1152e17b482680b70fd21f8c38d8737267a07145658551159e))) (q (q (ReplayFast.packedGroup 6 0x139e49c869b123d138e13c82d087930cb41e4923e89bb0f6c48888cf121e2454474868722291306196923f0982088c08d44c1865a498c91f812d09821f4c96284d59832130e0508be489830cb417083c305fa07a498d44b98136363a237c33f08bb05f4445412d8a420cbc096443d920a239c1b088b884431174110846f0a62152450b4391872210ec454852b115510ee2a28b42872322b4499852f125d06261d1818886bf239c29888ee840f18641d285e2825b10ec096835f05a2077c196822903aa15041c88207071a0bf409682f785ee0d4a1c8c32d07220e3408b435f887a10ec09681fb065a0b241d082050452182c17e926301a64b140fb82030bc612e42a28533159a296c1af892c897312e429588a9137e0d7c4ef44b9915627841af89c0887b10ec21e8205097208a2102c3a10c3608142f144b9825a10f421d8521065a182c17e80d3242a117425bc1e1092701a408d445d844211bc5c88535143d10f621d843d05a10626099818888b70e8ca1c92a0887b10ec096852103be08a41a983490a390d7e045835f17a510ee1e4812c8863149c21d8b330a6e2cc21e4c22326350e46034805a86a70cb408b41c381b2475a061c2fd0b9a030a096c32d247e172c2e393ff01b2034c06e925f282e2a4c29081fb05c20f242f1922107460e941d0812d086210f428d82490122070c1a98ac712462e0c5c28b8706be1a040e64353872214cc4ee88a7139a284c50a863d06be07d42d0835287232b245c78a11124e2a245c6863d06be16840f9835283870e440e681c30a52149445689e3128e022c0908db48387070c29f8a1b0d0228720e1c92f1432022c0e18dca887b0cb491f85cb27fe0364a0b8a930a4208dc28d8073087a113e227845b1702150c5c1445b8a6214b45c4444f965e2cac2958b2c887b149c21d833d032e263221dc5390a7a2e42218c32d247e172ca0b8a930a4210c4166823700e628fc28d8a3d0a4e14f452e4431865a48fc2e594171526148428d822887930cb49ff80d301ba505c5498217069208a21dec15106350e7e497852911590e461c8836106d2228429f88f287230e441af88af0a7e24e21c8cacf0a5227921c7c92911da0d8445f434984020e420fdc32d073e07ec1c7923e84530d248e98b8904522e0a1c8c207071907ee1cf832d05c20ef41c883510ba20f240fd4425a852179c21241fb865a0e7c1a885c905fa07ec1c64425a492188a1e4d2ab24450ef61c79262876709c432b88c687230e441cf927324650eae1cf835087330e641d58917097a24821d5c4bb097224621ccc893112212dc44d4391865a0e7c17e838f8b920d4218dc8bd118e124c45d41fb836619b20fbc1e11525046619682e106361f6408c81fb03ee0e3606e9450842f07ec10b436f8c7a0e5c9c8943b100209449a343638c821d0c92d89c505264e6a1a9c393055a08f414c83450e8a1cb21a1c3f3256a4be497b432b8672512c9b942f3a1a6434417983f3219d0bce8678ec10146349419582f321aa4d7490c8fb122463d2a18fc41b09a90bce69f90d121a60bcc6928ec10306120c04183d7228a0c7c3cf8d43083651d486d431f863e436a1a0c5b10c422e72195c0a11be10c7e02880a11a7e37c490f840f20360924837831d830615bca2042f381463b02178c4cf08f90bb620c83e080ef133c03b42c7813e383a161c62d242217ec2c6423f83b20caa10bc1f70049084e272802483a30aa41858317079608c416141cf83620cfc3a4836b0562533c3a641cb921a11c449341c58ada4fba0dfc4f50db106f61ea84150ae106aea06941b1d0906a62e485d9244a111a0d3c5ed209a068e9a387e281ef074400281ca816f0c1c9929300809713d427891768043010490c8093026e008402580b70cae03dc0d181a7214a025412481292329069e442901520b6410424583d5082e1dda0d1c0f70096008405b86570082486404a8249012604dc44281a70ada0cfc0d1905b02fe122c09587a7228a41420d3c04b004202dc32b92191d6a014407b90b5091605fc856928907e6425a0d1c12903623c440be805101e246da094c33f17ee06c43a093aa81ef012c01080b70cae010490c9367012a09244428fad1f3a3fcc74381b103063fe407b8fe0824f4efc9669200816f01049a2921926ce025404981370042012c44280b681e315bc9a140b7849202dc7d790a92172405c8608ebb0ca6132c0bf90cb024e27cc37287a301e1049e0938003002205fc6278c4d051e03c43cf87a70df61c3c385812901460d641ae8d23035a07240828209211201d2093d3290df61e7c078d43d216102de05b801103623e8c8368ea5209e435c83240b781e2049c05b817d1e39049e7fe81831d1903c60788fe7200e3a3407bc56f076503c619f80b7236a41948e18f1d10121d048e840b7867e2fdc38086fb0e4a1e7c8af91bf2342132ca1e91b080973f4c69f92191fa6012c0209367268a350c07890870ada44ec89783d7227a113497984172241012e7e9804124324d9c01093451a8602dc078804b012604dc04a82490552193c32587bb01ee132c0bf848908360214842856d225a51241eb87b9204e4b549ad85850f3e0d0c88784c281ef3f4c0208093026e4d146a1921926ce008405b80f10912193c0e687bb02fe03dc89981271a724dd488e41279fa6221481680412106) (ReplayFast.packedGroup 6 0x24cc4788897126e060413288aa83030b6c30781f1064a50cc3f0925b0e7e060430841f5865a4cd41c5936503ae17bc19681f51276099445881f1064a50cc15987e90e360a2610a805d023509960ec828883eb15dc2cd842d100a1f4415b85ba83af23d449e88db122624a449a89390c8217d42cd867310061f949d1943308e222bc08d80731209074e22d81c3285a080c0778207016e07ec0eb84e903a611bc0fa83cf0b1e19fc13288f5118e24d411e857b20f50996164858104ca37fa164c8c91186166c216857720fe16ea0fac1fb01de080c22d81c3285a02dc10381d703a611bc15681f4847311b434482c883eb075c0fd820308b6070ca1680b7040e03bc0e9846f056e230a0e9c4e905e6074c0fa88c7119222dc45988c50d020d8c3f89437118507d62c782f318ce350a0e9c2f309d2074c633858f1a85074ea0b81bb065a180417e9335118e22ec46488b30be20ac444e81d3071a019c11c85551182230c2cb81f50aee137a0ebc45b038650b410180ef040e02dc0fd81d705e60ecca0b842503b60e3c25b88b287670bcc99a832d0766109646a82ad117d0ece54981db05d20e3e6338d4309fe383c127908a85d3231c45d88c9116e22cc462889d0be21a041b187e12865075e22d81c3285a080c0fd838f065a2a4c30582fd03b6075c05b83cf05d21adc21183618aae0cba174c0b7079e06ec99a81fb0406116c0e1942d05d203bc196829b0766046c1c6836100d211c421e436191e624e41b088c4876711bc2128939115e0ecc46344258cfe109425884b7913a0acc46144b186c20aac450446f9196236c1b088b2853717ac2f889388387070c14d43b385560eca22ec6411242234c485891d123622942f5859b290e113e2a29432886311c431143c9922a241c1ed892a866b0cd44a282b7127d0cd615882c112ad0b2631187fd26ad080e09683a303f60cb409b82032872045a14ec431089d0a6e14e812c84074cd405b8203079e1ad414d812d026e0a7698c9324853704dc26e4203826e04b41d181fb266a0d4ca1c845d026e48941a941b393f61264505412d865a02dc1e540ef816e0cb41d083ca81b30e8c0c640d18742080c2f140c3865a034c06140b7865a06cc91f85c706a62a4ca0b80d301b2130422d80ef016e0fc409681fb05c20a6c910811b00e601a40c480d10ac208041c640d181a2027c19a82c6853706cc92f941701b2130407780b707e204b414d93c9053a4f0c9928405230a027c72a429d89ee1a4c340893685374e5419681b3247e171c92f941715260d4c06c80ef055207ec47988991266249c49c82c9072a236404d846f053607bc1a4829d0b3224ba14dc0ef01b20d4c0d99417065a2a4c493925f127211bc9ca8899016e026c0fd88f3072a130422d83f1025a0aa4103893b0b361a0c1e4829b067e0732237c72f0e621ec440387a9085a24bc49d8349040d0b2606980dd05920e8408c43c99af6027c74041b3865a03641a980d301ba130405b83f1025a046c0398069004a03740ea81d7036617cc16e84c30791036622d80d902e222149ff445b83f60d4c06980d9031250e21e4cd8f013e3bba077c35308de0f2409b84b101de04b422d4119865a178c08c8d6305a112c6962809101ba4ffa0f3c1b303cd03be19684b101de2a4c30582fd01a612dc05b44b1865a08b408d40ef87920cb417082dd09621584300941701de4ab40d99220896312c41e4c137266a0f2425c84c109bb12d495044c1a58a48949ff44b9865a045c237c13703f6034c09943c9826e07ec92880d3026604dc19691f7258a07741e4933508bb12bc95043c9a4a204dc05b812d03f60cb408d84930d6a4e54a1c91f108b50ece0f88626866b363c6e0846f1bd50ba645d88e906c2244a10eca571c3d077e17b811a816f077c305821d27fe037406c80d30c02171c17082e90ad208ac11680b685d308749ff8021025a0ba470f80a11ddd0ba610e812d03be182c99a93ff01b2034c30086070b8e07ec19682e102360624a1c845b05ee0e84174845c85ef1f640f442e985520e2c1d283c309ba249c492890d1bae24a210ec2f703bf0cb408d821d065a0bf41d981fb265e034c931923f025a0aa499a83b505d24b140c483350982116c1e4824903be0b2489c8059040e034422e86451a2a108c20b803309b212d404693c30c921b741c5875109ba0dc40e5913e88bb2334446809f097103467ed91251dde034422e43c9865a0bf41d99263247e4cd4260821d04460f24196923f04460bf406980dd0a0a174ca4582d1040617ca260c32d066a088c26085670963081416843358c620cd435b84b08983088c3e982e103be07a42b483c30c610876196821d0235116e22d87ab1b81116e09d814f1f990876196923f04f2088c1689139074208721e4d1ef17750ece196923f09824f0c1d083c909c607ec93193c3065a0bf491f92c508b64ab41e483a5025a139c27c83b3230a077c2b444f98cd213e2273c66903f6498c9e1832d05fa48fc962845b255a0f241d083a5025a141c26d84e68a0f4ab496281cd05a209240ef8569235e46f472a94a7233d1096283836111e6232c21288a08a0f227445988c5084b07c421243b38cd20ecc27cc4f709f24a7c6a144f98ca619448bc44f7926a24e4343893c876719a40e6917d23120ecc71244e7939e139c34b86831241)) (q (ReplayFast.packedGroup 6 0x46c10b80b929a908ce2a1833c845722dc47888f511ee23a4479857d0c720a6c32c87f70fca103445091d90366239c1af8430843b22c410e889e843f08f41c98344843b08f44e241f18576151419281fb0fc21fa4395871b0fa207c45398205159e07cc14441f18a8a0aec2cd81f107360a642dd82572851018605b837f06aa0e5c32080ef251a19cc08f80d900c226c41028597135907ee05b837f065a17ac22794330a662e4c0f3c347022d065e320874301de4a340cb8998836701cc08d4197823e03620c4c32d022e02dc1bd837d01ba024413280c3016e0f1c0d98df880d3012c1b0806881a30e84068939e82330464a588da082433cc410f8dbd0272369a025c0e1009501be01f81e6809707ec03780b706a60bd402580dd06f60df4048819704720cb4170842302420f0435b82fd0bc6046c10e81e903fa0a72090c32d016e0dfc1b9837d06f607ec025806f06a60bd406e82330122065c11c818905c251e4956822b077e0bdc11f812114ad08fe64e80a31b0908ae1e883a5074208ac6e68db71c4238946f9813f04c6193c463422b847e08ac09f8dc309ea36c2115c3c9045622e41ed88ba845708ac156858111b21a0472c423f9bfe13d46e44189816e0dcc1be80d3031108e65f48bcb09ea2f5a0cbc0b706fa08cc1a980dd06f60244069806f06e60624a1c8197047236dc6c2813f02fa225211cc239086636ea0cbc90d032e264a11cc13f121a2254219817d1b1108ce025835301ba02dc069806f04ca0dec1be837304660244a3c8dbd00d238d40c48d8b02fa262c4c98471134d08ce1a980dd016e0bd4037826503f60dec1be80911c8a386c27a8dd284570ab446d819712b1087e0a6813f1b2d075e01d8090823305440a48f6a80df0464037804b04ca02dc19682e109b60f1c1e082fd03a615048ec829c836702840568ec8824308ac2b441198096108a037c04b00d3180430b80b7065a0b8419786310782045c08d85e3043e07a2025c32d00960cbc202811a80970cb408d8119016e0dec1be837f00961084090404b80de01a41f8826503ae012c0508ec880970fc408c806f03ae09940fd80b706f60df41b9832d022e034c17a813307e2048c20281b3208245e402588be83af02dc1bd837d012209940fd832d1c8a045c17a8dd31bce480c70d411980d204620d9c123294904660fd80b706f60cb408d811700e601bc207840501a60bd415183bf05a2081411484d50231048618d8121047e294a090c499092e290a034c2a900d207ec05b837b06fa0dcc1bf8355065a045c08d83d105ea01cc1c583a3074a0e840d982ad057227544e3893f113e274c4e689c313a217d43408581024106ce2028335014e065c4fa88be80d30fc413281fb016e0dec1be837f065a0f1c1e081170236037406982f500e601a40eb82c90c320ac411c8091046606cc72282631ba508e6048823901850ac61bd837d01220bd41bf82a305ba0ef415842dda0ee408c885920321c50b261bf86b883670ac411c81b31bb209446e342b19bee134c151831b1486126452941b384720ae41318e3b09a606cc4524239863608e424b823f892a292a11cd39f1379075e05b83c1078e19fc35780b706fe0dec196811705ba0bd41a3822906fa037404880d304ca07ec1b9835528f2075c11c82b1047e0a8c45988c7059222fa11fc36d05d2290411f43478c360d1a16ec56105ba0d1e1a485e285fb15a48ec855e856719c44a642b187424e7a132c0b706fe03841be84b4847f098c728423998ae02b45f2423394820a8a0dbc2e10bc64aac0db802483cf08640f3420385ea06e41c641d79fea075c0a88dc083f702dc1bf837b0b1d038619680e1022d07d617a811683a702b40e941d9882a4aa20ebc13f1fe9074e0508ecc8243048459e412d886610e479740c3815a029c6c540b7865a02dc0618313079503be1ca8346818703bc290832f08b6030c07780b7025a070e290832d0466489c0368067261506060c0839f124d06060c088a70a4a22a20c0c5330a7e248a096c0ef08b6070ca168203065a06040968a928303080c22d81c3285a03bc2a083910a420cb40c082fd0b96146a0c0c0ef0a420cb42498509071904b629081db24260e42077c45b038650b4101812d071603bc1039335065a060430381d703a607d433f85c103f617ac49d88d903b224ca0fdc8cf122a243c0ecc59b056e43ea0ebc6b30c61074e05b818103b2116c0e1942d040604b41d180ef040e07ec0e981f5071619fc2119335065a046c03981d7047223ac22e892084730684447888b0472226a0fac0b7079d076635a83ce83a7080c22d81c3285a081c49d891d03a61a3449941d3840604b41d1845b038650b4103893b03f623cc32080ef11b206041c581d3221e24ca0e9c8f311b2074c46282af1265074e44c893b0976236499a823f056222c44568239114506060e98207030202dc35c83ce83af03e41cc41d383020cb40e98601282e0bf40ea811b071a072e034842283030cb40e9936508b6070ca168203025a0e8c1c580ef040e02dc0fd9335079e19fc35b81d70302233c44488dd11b223542fa8265113e50cc3f0925b0c2212f407c88d083030cb499a838b26ca075c0fa88ed112a24ac4868925124e10b414d880303021f94453862303b2072c433807311f907d6196933507164d940eb85ef03ea) (ReplayFast.packedGroup 6 0x6266428c71031230840c185e10622115c186819101c2177c2e7830f061a0c141888bed1906078c1f5844d0a1a30fc39a84f5133506260508c20830b02840548ba681df144c92240e18bbe176c187830d062231540c88c0318b619f4152851f0306115462040dd8cde53a458b40d98b9e4152069c401024502e6019949880db118c03640b78b9e0c14318406d89ea31aa034c03f28ad0186a5b846318d5012e98d80b7065a07d405b806700c201a41bf804b00b2081c35c404b865a012c92180d301ba0184305802509ca108c202850a80cf0cb405b81f5065a012c92180d301ba019c0308069016e0b8403683bf017203642b387d30bc64aac100802481b3101405cc0b7065a012c92180d300c20374036860b0a160efc2e981b680db0f440e583130171019e025832d03b60bfc036806701b2034c05c804a80c302dc1be837f01c2018407740b981720092077c4b509b50366189821b07a1034668a8e1e8117077c08b406181c201a405b837b06e619fc1e386af0312061406c80610932022c068861b01de26ec5268a491466291420683970b2e50943f040ef89320dcc1aa8197027e05346199479184d03460458189030a018424c80d90d5e02dc1e0867f01c201a41bd837306aa178c0f7931b00ba03bc2be8197027e03444ed8abd081a0c942a2924c81a306cc2f38b5d01a24a345a88745040a20042168a80836718f432c8b3d0fee0e5c3f28b5d081a281a0cbc2bb055e280c50389db138e179c102836f0b2e27fa077c9bb149a2924519840d064a151431c85e7072e1f843f487e324b61c6c3d28673042a16bc32c408b865a046c02582ff01a6037419680b707820b848ec8189030a018424c80d9078e03841bd837d03ae03bc5228217057a022c5e785e281df02dc1be837b00960bfc06980dd065a06cc1e08189030a018406c86af0cfe0384034837306aa03bc10b85e281df075c24c861d027e03bc0688ab9156a2af41f3846718e903be5ae8b4514762c6c1f384671c4d03461cb8597251a1d1c9c84061816e0f041e380e100960dfc196806101a228140ed82ff01ba034c10b85e30462174c033820281a302dc1aa837f01c206140308373157e1abc5af81970e2e01a45ad837b149603641e0832d05760c942a2811b00ba08540f781f30bc6186c5a9406181b21abc05b83c10cfe01a41bd837306fe0cb40308a3515aa2b5c06881f113c9034605b837f06e601840348ad50782012c19682e123b20bfc0d98acf01ba034c55b821708e2178c30e81c31581018606c86af016e0f041e3806906f60dfc196806114d22e8406885e30c3a186c5b58b9908be03bc0d98b3b03870f9c63a40ef94460aec62940d1865a045c18c80b706fe0dec534832d01ba034c1a4821701a22e645118a910b320aec11e907c80c303640c281890d5e02dc1e083c70cfe0d541cb864100c21f84077867310021d1409f928c81df01a405b837f0b36165c07781fb151e08145cb40ef809602dc1bd837d06fe0cb40778a8b14360bfc0fc80dd0bc6297c15e808b01222f3a077c2e1040a47644e940618e86496c03040d9830a0624357867f01c201a405b837306fe0d540f381c30fc21d0c92d80d909322e7c0308ad281b32d6455d8641251a03bc08f80d91329079e5cd849916a9070e0c281890d5e02dc1e0867f01c20dec1b9837f06aa0cb417081c303ce0874102821f093228045a781b303f22c642f185310c3a188c2338b40843f070c33f8b5714422e4c0d98b3708e214c4311421d843e12645318a21151a2e7c56991d9047a08745c9421f948e280453f8b591576476411e8b4f043b1684a1d41e7816e0dfc07081c3030a06241e0867f065a045ca19853303ce12641a38b4e83cf02dc1e0867f01c20dfc0fd8b56838717ac2f38b56830b1abc05b83c10cfe0384034837b06fa0dcc1bf8355065a0b84115821d118624dc0c288d7047a50ec2d081e71259061605b835506fa19fc1e383c105c20cb41bf837306f601a407086af0456087449988c3126e24d431e81850fc2179c487804b040a087c45582ff036607e40698901038610c210fc43b286506161cb860f05b61d0c92d821f251a4d5c46b811f01b20a7c44b81ef03f2061445583250e7d0876170832d016e0d541bf837306fa0dec03480e10cfe0f04357822b043a231445d88c71192179c31e839704661f8492d8673085a165c4598205118108ce462844f113a47640d988b9046610c210ec21d05c20cb405b835506fe0dcc1be837b00d2038433f83c10d5e08ac11c8939122624f414d823f0fc2099445791d9036608cc2188904847f19041cb874324b6087c33988db0b2e081449842398c7a15f432c829b0bce244210ec2e1065a02dc1aa837f06e60df41bd806901c219fc1e086af04561fdc3f887f90fca1d0c3e8821d041208e4132863d081a087c46c8205072208fa132c0b7078219fc070806906fa0dfc49c81fb122508fe15d840d0afa24bc49d85970b7508e6462840d118d08763f8925b05c20cb405b835506fe0dcc1be837b00d2038433f83c10d5e08ac11c821d119222741cb939123b2165c4604239915e24f48ec83970c8219cc2cb8930843b1fc492d874305c20cb405b835506fe0dcc1be837b00d2038433f83c10d5e08ac11c88b1043a0e5c9c882050b2e22a211cc32d0096076c17f80dd01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x8e612f9352842b08e414a8215052e41c214aceaf05263b0a109d18321360a5c77741e18c1a0c020e7c33f0362073c15f82b50392508438641dd8ad652dc36941d58832525a012c1d503ba00920dcc025042607840dc428991ca0d5c1b288f483bf05b40ef4283899e1e82132c2790b2508fe0538dfc847b01448ae4233882a519a10dc21b029e054c0a58da6846308c41198a550d0e294211cd0eb042a3bca119c68d0d36299a118ca6114ca1a24527421b90be086c705422ba7a61dea10fc6cd0f11087619882cd0795086e0a681531b3d085e13d840e80cb013c0858064842b0a4414a909e840f02b40508ec2840b0ffc04f41df85ea52d40ef420396ea2ddc34a8af683f709f416b41f587e64bb20f9c20d187507c631084cd08fd07be1858307032107ae0b4940083cf144c9fa8b9083c715b412b858483bf0a0c0f541db86421e1a0ebc8672549072e1639124835310e424e87950ec64b4c3fa41338212120200dc1c52056006c81880211e6e053401b902d26f234fa00dc01b1f2e008479b81cb1a020fac6a1900d205a15b41eb8133082e40aa099d32b1a7d006e0b29359003604bc79e8133096a0ea40d483508397028c74b41c58396071470441cb9a7e076c0eb8d43223e00847af841707aa072c0b28fc9228615ac99541cba632072a0edc1d71a86447c442902f09ea00847af841722761fd43af9085010e15b489694491a7d075e0e28e0907d6072e69d80a31db107160508ed8838705848f290370321070613182f2836f0ff497641b38a260a4c92241a18a260a4c3e2418d850a4e1a0c4c4170cae4eb42198fa081e703cc08b41858ada096c943411b87ea02fa076c437021600ac97684a30eca1da40e086f300fe0324004806481d30eb496040e1875a50c206cd2530b2501860b793de80b7036402d806901c20c3c186830506220b8c08d806101da00b40c28be717b62f1408683ff179a06345f080e9265e2f240c4833f17a209f41c440e98b9e1784170844317ba03a409b9354831b2f34187830d060a0c4417182e1085e10cc0748bdd02da4cbc5e88bc9067e0626182830d06220c3c5e482e3031a2f840bf8820830b0384030802101da028c5f940ed81b201a40708ba900422e8a030c31100d20c1408d80d900b603842e7830f061a178417180c5088e01845dc8bb3174609fc21b8109175a20f4426823d054e2112030c31100d20c1408d80e100b603642e785e1018a111c030818501da028c60d418582160ffc21b85db061a0c145f084cf0df23b944308bc717ba533416f94bb09b212aca0c8bef069e1a12076c0e100b603641888069060a046c2e785e1018a111c030843702160b8442482e3109a0ffc42c803704fe025c41e835b026e0c3c1868305062203b40c694c102c631949aa8d3e81db208c0d0842110c101860628c8117b6221413f8c45012e30e463e80ed185a5304a2c8c3500c2318a076c10705c60b8441e884d10921be41ad8c3502c6318a05bc0510685023e1fb809e80e3021c2b7878080c30b8c170825305d628a202dc0e1016e0084034807117520c141878311061a016c5da8885046e01842ef85cf0ae614342f0863302362ecc223843708ae20b459f846b169901c6034830f01c202dc442830500b608dc03085df0b9e15cc286802129b2105c2f0831100e20f843b387150236111c0478c2f18fe10dc0858862811f173c1828633011e30e4612810b086e20b2047c3110bc2115c1078a1113fa2a64504845f188901c620083f718ed016e034805b00e20ffc1fb8c7280b7038405b85df0b9e15cc442850d004201a418285e10622016c5d48bab09ea046c5d98447086e0424431405b81c202dc187831100d2016c2ef85cf0ae622142868021060a178408d8447011e30b4076827b298e218c432857b107903b6a6380ec811f0c442f08457110a00842b985db0b9e0c34182874b030a023c26c8631069e199c1e694c710d619bc0518c22811f0c442f084570b9e0c14211846124d212bc2ae8631095a023c35982d6830b30ac61c93f718c503b62b985db0b9e30b4335886310ca15dc43440b7816e03660348184816f01a45df80a3174501c65d883f3176501b612d81b109ea15b420b9201016247fc3b3835d038901ae14b926480d3062405b92350bbe173c034850b01c201b4076820900d6036414e8c1506da01c462482971a8e06ca038cc7700e20fcc63f4071813e2f8a035c0ed00e201ac93440ed831202dc91a85df0b9e01a4285806d01c20c1407683f10c6608a460a836d1892027c14b8be324ca06ce1f58c8681db0384186830f054e0b4416a80b7246a177c2e780690a160c1403e80ed0c5e0f3414e827b17c6028460a40ed81c2108c2e783050bc20c4417182e105ce0f1c26c8443022e4524010803d02ee03b205bc0e1061e0c342ea8405045a02da034c0e1061e0c342ea806880db0384187830d0baa01b4034c22300d2101405bd2a3054e02da036c06d17aa03846048189061e0c342ea8c3718860a9c0d98405045a4a8c05bc42305aa1adc05b41b3a5f61c843b7871104aa0a5c0188c6b18d2144c9fd854727f901b60708c090312177c2e7830f061a0b840f183eb081e00842868c3718da147c13d8c2918860a9c62e82eb052e29b40368405045a158a0cbd2cd247906260c48c7880d30384a64822300d1) (q (ReplayFast.packedGroup 6 0x14ee08681071f0d14e60b2827f0f823cf42c94537837a1e4494e4535a0d239f2299c56f1bb914c621b810b0575086679d82191f3d0c462b683108a5f04e468944b184e212c2293c56f0a4d033605a803505d6050423b86fd0de2033423980c685370a6c97894688a5b1f0c0014391821a0e42295cfbb025641e2188c13f0912096c1884527852e4aba006c56b052e095c0d88fcf001a4772292c09b0b51148e392834885fb043417e451fa45a1cf2192c3250e4114461eb839686231444188451ba7d21bdc9904331829a0cc414e451784fe4d1404b804102e9144619f879a833b096ca624143816a00dc244813f08be1fd40a1819d2475143e32b841509ea4c8c287876708224df2287c41527724c8a286c3f32391142e9b586d52811125e05a93bf267e11da23fc2971e8511ae338847e83e70fd40f9433990da4ab419c9211278111a62358469092d141e28983531bb9128e01c84a28a0b00dc1fe85b689f30fe43ee44f787fa13bc17640158ade0a4c00a93e089cf12242418fe289cb105409544e3849206a21d2c3a529ad137e96693fa89bb1dd426ac6e913e5130e2269302898310bc0c8c161032112f60b182f289774d2c9888298868700041a144b989161ddc83b44b7821a34a40838f50896300bca5640c182ca4f44259865b01823cf2232c16708c90f261e491e488cb479481b8c6f08c90f260228161206e0f22251c4f523d64c8a0c8d273206e51540c84197832e07d2250c415086648f41f992ce824f0fcc09343a58d820e9435c449d99c204246b3449986da3e241759146892f119c43f42f1821a0bc223cc14b103111ae590886f08f22da21b9c37323c5080e33f8b7928da494c235820284a3094463d8e12866b04fc19a86f725dd125627484ab0b1d11fe149847e8927055c3ff9207066911fe2b7804d0f9a169a16ec9cb05ba11fc34f8691173911fe16e89cb16221a24586446b8cf619dc18385c90c5d0cd620a83348267134c099436f8b664a5a188c41b06dd0bd6290831084a30d5417a41a38d2a068a0d0c251034106ce12581b28433021410c41e5a42207921e6c41908d50afe20d83cc80cb0fec03241a9882a06a20e8c31503a106862d781a081db0ffc07641b38b6606ca09cc253027108661ea82be80cb00a4032412984ae04a2033c03f062e0c2410c936d00ce4962237ce2d013e459a0f2c7d506720792236c46d1dda05f47ec446d830605fc7404203840611b45bd869d15f511b634c86970d262be2144c28911be238c1ac88e088d700cc81c42dd939648c45ba868b15ed037633780dd1ec20b743498b14847313cc11c440b85e60bac73140998082057404c424583622fdc19f87010dfa1c943b1824508164b8a11cc2390fe9117e20a845e88c700f493342f780760bda22dc45b1b9e40b412c901088b7116c646445f8fea1e5c19a445d87fa10ea22dc25504d6420a22bc05103064a2222ac26b08750b9e26982e6889f1dd4374809c888710e401b82b4839f05040e7443d89120ad219ec1b104a60bac01a833c887713cc176c41905d90e7e01582eb073d10c62748500873f056421c8430872f021c1cb41cf8496073a1cbc03503620cfc1298397016a0e7a218d2e105761d9c0319066885b0fcc14144258602183433184b4847347f411c422f845e07a2206c62114a10f9e284822884bf32c412f8cb6836b09d40da417b82f605f48f28dc287b705b401143d19e7a16521e6c48909410f2e14b8de6826710d409943c9a57e06421e0cec708663b221ded4f516690ee66a183b38a260d3a1d4c51306a50e8e885921f20450e7e364841127dd0e6601d8e1526bd0e5e0a080b5010a06c419f86c50dfa1fb21cace9f1db63ad40368eea828f45ec830914b00da42ea095c1470255008e1128022872739d40ae8e8e8723041c735438f8dde478a1c6c2930e910d761ae859f07720bca1c4ceb91d9a0134792419b806a066a1bec32905f10dee00d82f286e70044831436f8cae49d21b1c6130c2a0fa21b0c2eb086a0424001435f806a456a1aec3b71c190d5e13a82e486a7014414b856f0fbd0d3e12682930ade4ba2025c04b24b101be111827909fe4e0c168806f23d10d2612991d0868f4fac3ed4345a5c64ddc3af852f29b50cf691494ca81df0a5c0774023a7c652bc01143358872127200ac489002a00447e741cf806a0bac0e741f3807207ca198c795064b1bc4001412b8ade122419f812b00e1037e13d80de8647094ca65404b821e012a17dd0fd004238d2067c16b019e4e1a07ac5370901033e05d80410f3a04bc81b819103de03d407f930905f60392065d4e10196438c21b8f52819710cc21a8f4c8007033c00180ca86434e24332949286370f6c05f4311844248542a0430d87ae120c9584305883e510a0e0c26d03810bfe185928a85fb041c7c242f782c652ca0d1c5e70646068c31242f598f6376c1298dee85db00cc99842e981423802173c4830306289a171c3f3017d0b861f9883e830b106c0c242df84fa503a038c3d700e10b7634794e68533042414c42db80660bb2164c1c521a5066e1299154827304e40cd42bf882a2eda15ec3f923190aee01b84a2856b10549d942b1883a4ed2157c41b24d90ab63e992a2854b04fc7b142a3827e384214fc14d263d0a7620d8876853700ac9424299806e51ca14ac2592031) (ReplayFast.packedGroup 6 0x1dd4374809d0306393c2d8862103cd022e0b682230116363c6c48d911b0e0fe46c291270b0a09248f385a4811705b40458e3b1c4e38e470c8d150afd05b6111803f080a47c461e80590675022e04580d18b520fe4068408b8446022c0b6817b1c5a39246f5805106a7060c97b8297089d05ee0bd8e2f1c2e378c70385ab0ac105ee028848d0fce1dd437483531bda05ec14b809c86a713e4893828f04920b42045c22306a6022c27e8e2f1b46385c6f18e2b06ae105c2d581b71c663d9c29344fd811638bc6d18e171bc6381c2b58417021206dc14b801081170144045848d0fce16ac3b88dad1c961e340848437099e34321a9ce511c5a392470f8dab05e3105c170408b80a21f9c289848d0eda0d4c3b08ded1b36105c0fa406b80d6022c1788d81015e323a218c3ff28c50bc605180a71931022e04584311b12323c6c383fb1b1a113477087710f1a1e8c1789491085e35ec62c8d85086e4e246bc4431898a022c051905d192a327c65285c3193a4bdc22b80390eda1024245876103ea0f8464984311921022e0458d7d1b2236346478d891b0e0fec770876d0ec248046c2408b898a022c0518ca9193e32740938ca4898b028c650445b88b6327c2018e2c88b70fec1fc8ca68117028c64a406b80d6022c202845b1b0213146c283bb9b1236342678d8707e6113427e8d95077616d43388add28da2ce227ec4d90cba2c7421584ac898b116c6c08d911afa36246c38d8509830fcca31445b8116029c202833d9bf6060c6f98df71bea48f43b887a30846131426c859e8117022c6c08d7d1b1e361c0d98d7e8117022c15ec0a71bed022e0458257814e37d2045c08b047e0fcc02880a71b924b2c6fd82458812115a045c0a71be501ae154806900d62f0c1228405045a01f419d831706120c4c04542459afa36246c78d8707f209146bc8d85007213cc6c685970eda1dc43b087a307c6524421781911af5091601a8d891b1e0fe46c284f3086e0f8c3af876b0b2d01ae19e803d00d6101411691f100fa016408884fc80d701ac15e8e391ba2095c6f2406b8b5201ac6008e2b1c2e373c01c8e2d09e6381c6f1853f08b61c8412287631b7213041f1406b9c2e373c2d4806a889709b4a4c42bd8a52300415e80510a9e15c47078e49089637aa2b8c3f300a20dcc965876d08121c7c22b8d3f069237a22a7c36d1b8e37541b982970306137215ece1f1c3a060c15e8525091638946db84d90cba0584259452980a214a42a7817b0b29153e1f985710a9d16567288dd91c9614549654571882e014409392cb1c910cf619e8547880a08b403e835b97f60cee156833b09f90c768a68de1063a387219ec33d06b50dce1fc93fa86b738e46e88de51c4e095e0d882970ade014428980ef1c7638dc0c180f113e6092437392fd0f964a6c71f40ef8b56095c077433d867a0d6c6008e171c5a0ff46e7806b9bc601ac717435b9802014429483f306e6105c1ad92cb00d637aa294ce1f091b0fe46f080e31c410cf62468e2d0a8e14a46e78da31c0e378c39087110679123624685710b2a36ac7078deb021210dc123459580720fcc02893fb09e64b2c3b684090ec2115c1f184371b5115c61f9836d1baa0d6c0c1851588120af2246c0511b9a38146f08e1d0897094c18e43ed830603c21b9c3f314ae39446d685951bb10d6e2d0836c864b09b427a856b07aa020c02883f3024e480405887670ebe195432686790dc21dac36393bd07da112c28a931d0efe02740be848c848f052c17583250691090613683728023052c21b87670eca1c94379915900060044120835b048d158614b825b0ac252642b887b881b71db43ba86ef0ec201fc00180db07c5175e6b58d091aae35340938d6e8bab0fcc03545d3824e386a2e8c29314e9173e01b8437016a48ec1f1459984fe166404b45c7804200ec1168b948b8717046508e1907ee389a2e0c5c107f60ffc70b45c1993e0fcc64e45bf9c420fcc71745bd9b9a0fcc6e74497a1c243947a68fb32762125c86f45bb882e4e9a2dbc43708ef02d40a09107262211da2d4cd151c2d080e33882028b43373c26f8d988a63079428fc5b125650da616b851f05a50d9e1b383690a61166e27885448a4b0fe402887e70ee21e8c3b987cb0a2616c4338852509890dbe2cb87730f960dbc6bf406780ce0a9a2ccd3270845165e9fd92571b1916569fd8039086e34d22c2c4ef082e3a8a26fc4df25d9066e028819a8aff038c6f2457d852e13e22bdcecb05e6398c067816b1cfa062c9e2457989e615120dac15f03690b9613d82e48aef0a3c7e7457584da10e40ac850e8ae30014907936086e704241b941438872050a2b3c43528251146219847c843f087c22845439b16391c2a18e288ac736041338d828ac3096c90443c582ca12ca167c223007e01d408b827504460c2418383c5059d05b60b681b48abf399c75781391d0115768b580511de5155e74c906b1da9155618a941e8667386c7238d8b066638a22a9c137206e4a821b0c33d11fe0d82198c43505d604241984551a0ea40847a890ff20d23eda2a7c36d01c6371a2a4cefd06da3de48538545226514a622d8dcf1c5a368c7038d871bc6151c01a82eb052e15140d892450e4214a4a6745478a7e361a2a2c34928a60c8a2a1c0e31bcd14fe7038dcf0692378a29ecd7b052e36ca00ac24d0029))) (q (q (ReplayFast.packedGroup 6 0x3dc77385051cd1083e73085051d5d066e7628ec3224e3b3a07bc3f90341027604e88850426027407b8885077503de0219359243e486444280a3014e48746688d270492066a04ec885081e4d7490c921f04920274053836f22010276053833d013a3d347a791271eb1027604e80f703370ff401b912329323efa07bd0e909f2437a04ec297042a0bd47d3406d80da027407b83e301ee0f6c07b82350336083c2d9820d243204541458830869f0ff42018cb8851704340848cac841f066c07b8235196a3b0c086820f080613cc90c81151cc620bc1a983d300c20bca0cdc19b01ef03dc1b68eef1e124d7490c8e8b1ce20a6437a8725071103de98c840f243205bc124828b1d8e3ba474e8ef709e653bc07b428b869e100421f8ee71cd20a2c76b443f87f206cc07b84f31d5d03de289820d0b66152c3da87b30e1e1dac07b87e723ea155a200cec51d86398c17983f909e60d4a1a7ce991d2a3a6c74b83fd0b66144c1a78e9287c73b340578cc287b73b1c1e5c0af1979066e65880af1d290276036809d0426066c1ddc0a7071f028c694419b8336037c05380a3243201846938cd105e60a2e27983fd06a5066e05380df0336028c69881dd049251ac0e0419b8146349a04ec06d00760a2ca6f935d243202741b6838f22e2463c89f8fed1f0642bc1ea819a871f029c1b7d0e721ea3d5c7de835787e6448a04ec09d06ae029c8708f5105e615e483a4357814e0bcc1ab90df1e9e15e4839435787f20dcc3b6871f06923d0c83891231f4d027604e80a7203e40747ca8f3507f2448a1a9c0390212052c175843707c648e4001428b80da4c64145840e867b440c870912721dd084e05380a31a5d037e05180a719fd0276053902080db01b41f584070b3101b604e806d01be1d2c1098cbd1dd23c2c76c8f0900561004225421380da27d43a583330042084c6618eef1dbe3a2c738810d07fe0cf2109c06d01be0f4c4fa874b00420454109810d0806101c42d433d827a173a109ccc5196e32e413681dc81bf01b41b68e9d1962008408684031cbe1d2c00d814b13ea3a6419985cf1cf101b601d931901be4d6404a92190492084c0368ee91e163c248938ef680db27d409b833d00da3c8c7468e7307fa04242e7406d83ba3ae476f8efd07e601b219ec55f1da907762d5803907fa0772109c03b012a09247528e9b06da449c74c409d813a1d2c1098257067a028c6b2433d838a00840518d4b19b215e468d43258146359a109c3330e96008408a821306490cce3a580212579084e1e9802104260cf42d584f101460ccc43e8ccf19aa0ff4036433d814633e46a882f519c10cce69b8ceb05ea334a192c74b00424af41b680a319ca333468182f582fa0ff49a742578146341a109c21301463502109c0a319be33dc09c8d20813b00ec06f80952432092404e81c50426095ca7582f506da15147c142f585ea449c7c2857920ad0bd67ba85792095095e8b8917322c203bc81f4213a16242bc84a91272145027601d8095049248649ac80df013a0bd4109836d04ae0c94322900322463e42192c36d296e49941f9854884270ff410983251a860ccc8e885790e423dec3b7837286673cfc8918fa2864b449c9329499006e3ce217ac2f506da426c7b7912502723f6a17ac2f5064a411c6a18fdd02723dc2192c4f9207a3da42cd911c85eb427427c9092813b0a5c04e821306da095e86290a71896311c84584170649084e1fe80e9007252647a491231f5d03a68089127202d027614b8213201e42047a28fab21260dcc08480b5071e1db2035c06b1b16022c07482570146328c037809c84af01ac6c583cb1c6a390c72081831c5208fe26e837281d301ac04e806b01162f7471a8d8b17be08fc1128e1b0146328c01f91f3080a47c47148c3d0846016402b8e41089a0fcc07c84db24420ab40c1898905aa18ac074423f80d6390c71a8e1b07fa150c722408b80d6022c04ec0c31bf1022e0358dd31c6a362c045809d1c82060c70d80390146328c202822d084601f47148051247a0fcc9448bf90eda102497a409d80d638d46c58e431c82060c71485150665022e0358dd31b1639147208e350ba638a2035c06b011602746478257047e454c11f8279013a36246c78d8d051a365406c8530851b09e497e423f81160274647823f04af02bc6c0423f813a36442b5808b191e362411f8d85082e361c1ff802d07aa3634267810d089a3b84170878b25e61db46bc842f1af61d841ed9388847f02746c8808b1b1e361c6478ba51b09027604584c5011602742e1905d014605b664b8353194902760518c9e8117022c04e840502da36046c283bb013a05b46c28d91082e15ac1ea808b1b0236242028d8707e63634267844d05c24bcc6bc8d7b08ca47946c18563051a4a541db8a3682db029c0b641e789b210fa0b6c09d080a022c19e409d811602746c08d851b1e36241fe836f1b0d027604582bd013a022c12b816d09b2197415080a71bf641146ee84cf052e12b42158a8282db029c6fe8dfb0a4a167a04ec08b01a2095c04e823f014e16ac6ff409d847e029c283408b807e088c0b6808b04f20b5c16894ab25fa485ca36828f02f60bd41f881e7013a361c6c68a951b29079e7138e37152a38fa0bdc27904460b4416b83a1055201a45f28066813b08a404e8e2b0a3e38ca04ec05127f6) (ReplayFast.packedGroup 6 0x372c69f83e31c0d069e045843309a6069c01c81bd1c5e16fc43a8478837b4c8c3b387650e4a1e34769848107e6378a0d3cdcf0b7a0c7a077c0030116105421980e90a420f540778c951922069c2e0809a834f05340d1c0830ad64e0465240ef8116123c202822d084601f45fd82ad0bfa017c204409b829a042401c84150866134c1ef844304660aec3b387650822121c17587cb0e121e3409981a3034e1a0434981ad0136169a074c003037a008407780e903ba355413f8097026e4d140138433082a0f7c3b2920509a60bf61a786490b25077608a848f088a10cc1e9835f05fa337c6ba810903b90bf608a84f310c60f2c17e435f87a603dc68781dda96e218a074c43300420aa410b83eb081e4c64124813709a603a41b6803903ba4c8c23c919a83bb1d9c3b28725240a47441a790c50cae422a074c41507fa03a427992e303ba1d9c6a1872506a647447a440e989a610541bd80e9063a15bc14b8f3f021200440db40ef837a0084001809d088a03bc08a8cdb1ada3424084843707fa13cc1a9912310c634f4679949507a503be010821707d6103c98c8d5b049204dc2258037021210dc07784172932126415d40efa0be03bc85c41bd8006022c0de840106d906f604580d1082a0d7c971875f0ed60dcc6f181bd07b50d7e0458dcf063f0b9c6ea431d886652dc32b848d03260ff41b640038106000c442806b063a32740378e171c3a38841eb8183089a15ac987431d8006221418f806a8007000c010835f193a373401e8405045a47c4211807d008e37840d8831d09f609241f68e1c863b373418e8e2086c30f5c041818318390d7e0018021063e130a15fc13f02fa4bac9f4416d88364da427c84890a79005e15f817d25d5000e0018017110a327401f822302da061620291f111f230f20b6c885063d046624b926b0309005e442806a8007020c261848f000604542228d03193a335401a843502120534405881b1a92014468b81b1048e34dc0b18ced016a005c1af40ef848e350a067cc9f20ba116c0b6400380060fac10b9319026e12dc06780ef1ee23d1414b849e81df134c077916906624472077c0ef213a350c8c08361075103be2698331210203bc89240cfa08e033c1b64003891e1114a7681190006385c18f8405045a108c03e84fb1c3a03e413e844d02f2242218fce1701a20b9c70e40039b4204242698dcd091e53b42228e2108360cc40018e051c4a0f1c18f8405045a01f416a81a50aaa045a18fce211b9a0f4c70f93630795000e0a6856b0b5a193c18f87990f2a19e437885650b06071c00144c380d602746a683eb22c6425c820917901de45dc25bc4050b8d12c629590f285cb459469f8f6d208642642888fd88433016415341ff844609e401f81ff0a0501fe6ac856b0866086427a932306ce1d9c3b4848919ea139c33c807f1e6601948988575041240041728d3e894b101461e449f9ed213e47b741ff83fe0a9a06dc02901b50d9e20b8366893b0fd43db44978836159a10dc55304351236136850e85fb0bf424e4339807e0ce223fc05d096d11a61f88468866b122419a4479882a1432114c4e904510e7e20a839e88ef106c9c6444f88364f9a0f9c5b303e506760ce8e2e81c70dcc3b68761089e038c7108dad082a07d2227c0831bc212446f6444b9f163d1c7bb80e31f110ea61fc83a8833b381c6f1819d1b7110fe0718dde8813155416a436787aa020c2b583668807327c1f18c9c8457327465283d5086608aa200ce1f01a211bc72483e3807212821edce2b1c3a0ee602883b88457120c11543cb8b562d2a1dcc41525950e2620a819686df1074a794367a3be4c8a1acd207069f1294204849e867700f48f8822d080a016419d807c85eb0fcc04f4139883e12c206fc3fd0245033e807857d20790336035809d019a033c19983ba819f033490c8257019e1d2c1dd40cf877607140518cf119b204e468d40cd805a101498c935d0b8e05bc05392190aa20b2204ec06b013a0bd406780a30666045406f80a702ca349c66880cd1a26025c12493df1a62474438e912a819b059410780cd05e50bd604e921905ea0d3c0b780df0146029c9ef8d2719d233440368d30869f0bd406f80a3014e3344674852f05e50bd6154874b0426028c14582f51a7e33ac69c833d899e130a17ac0350212028c17a8437048e339c23b8d1e85eb33b409c8d16842703dc1bd80a31a06333401b82128517332c66a8cd319ae10b466e42139a06333468585b719c9083e18086070c1a4e620cdc84110760d6441c40f7821a042466640cd821211e204ec02d080a4c649ae85c7243205bc0c584230542136425483cf06ba029c179809d019a060c0be8fba819b25ec4a9843708fd02767d98497203a3d3406690e480db44ac91c8298805b01b404e8885005a3b1c77483cb1e12103c90c921f049239ac78594ef29ed00b604e802d1dde22141f1931926ba486490f81371d1639c47918efd016a105c1f99332805b027444280f7243e00b4a038043033602bc662419b8ad648641a7820f03364dec2828cac8337092433a819a841f02bc65c419b84ce399473f8ed5082e1fca016c34f280e0bcc65a8ec3005a487c767402d805a482c20b84ef29321d9c1248679270e52e41b38e6281ef501c2079219243e09240cd85b301ee3bc477f8ebb07fa0ee207bc56b041e)) (q (ReplayFast.packedGroup 6 0x4204dc11519a20424422408b80d2005c20a805700b615cc0018f43243e41cc805805107e64b2c04d40698006005c02b80a11b3a00dc0348dfa80af016c2b9800300ae010470180e101c6022c053809785e641dc7dc8095074615bc14b833f02fa04f412481b12572477404b87228117022404540e3814e005c219841509a6038402d80571c06000c04182f302a6038c0be82a3057e0fcc2b7907281c710cc20a83d51f4e15bc9c08fba812733a40498d1281c34d9c02bc0a700ad033e20a83d5268240ea02bc0a100ad024e2b782be80af000c6fd853300ad01a62508df480b7029c00b80a3000601a402d8d310126033c90c935d1eb2448c7df40cf8006005c034805b014634c4049931922160a947df815d1eb23b94888409387e643da02dc0690112024c02d848f005a02740678405044e0d6c61e40cf80d2024c02d8003002e105c2b580a319a234b4001848f0112027400b804307aa028c995932c80b7024c00b84170006016c7a990f105c2442202dc0690126028c001805b026e053498c8cd080b7134c2b58017082e024c00180cb00d20f5405180832702016c696840f05020bcc32b8f5521e60fcc119405b8106000c00b80cb07aa105c2b5938109a60afc051805b2632033c17981631f4e3e542ea8fb4819f1234812405b81961114674811519a233fc08484f51036058c02d40978dfe0492049c0690082025c09b8092812f4d9c90c8041002e105c2b583d500060254a6e82f3012e10cc8848fb913ee43c204bc249002e105c2b583d50006020c04b910909723ee204bd381096101a600180a11bfe15ac6fd8057802e01ac20a800306c237d200bc0a7012e01a404480170146000c6938f4d081e04241428287203a015c17990710167032c1234097814e01a400b80a30006349c8748f4d2632437c09b809726ba3ecc05a8215030e439204bc00300d2005c0518d2721be0f5c98c81370ad6020c87180cb08364e048724069814e01a200bc0a7002d022e0c6809c802f028c0018069002e380c1798d27081e4c64142815d02d640748388fb321c601fe1a4833f0e461bfc9db401780d2028c00180171a4e438c0b59318802f01a4051800309a6349c87493190ad6106c09b815d02d23ecc00b82f280d3000c0508df280cf0a5c422405b88360bcc0e0865702b20bac296858880af123c04e40038142000a025d1db0609008e1548069044609e401182d105ae038c2aa83bf04320b3a022cbfb00f900fe19d8546804f056c32b83592811008e02282230095000e0518002803f042c076883c8007009c0019153004e007c44280ce8007009c442801f0b82009c02b8225110a007c03584d3000610cc20a8ca90ad60afc649803f192e0a5c02d8c9b04ea057c01186ed0ece06bc392944d28f1016e20a829d00fe1e54002933a80af009c442801f00d6000c20a8ca90ad6020c22d8ca709de08aa01fc01f004e221403584d300061054219848f03760aa42228115192204240a6881b02f20d5413a883d007e32a4139838703521ca4432845b194e121c3fd8233057616c45a3403f8006009c442806b0866007c648814d082a0f540d1401f804e0aa4001805b007e088c033801f04f2012e16b82d107420694153831900964db200fc067004e088c01f888500d6123c154800300b6022c20291f1187a007c21187d300b2015c08884db03d2488422082d501c20e9c09a819d07e60b9c1528dbe8117019c0138223110a01ac0018d15054a025c04581b51a860b1c21f8e06812f009c00188851a2a01ac26984150866025c7178e511bda0dcc14b83a90eda1dc411f87610f1a066407a83dc812f01ac0a984d308660a7432b87990f2a064c392876309de4d346f58005052e240a033c027044600fc001888500d6105421982a900b602cc68a809704f252ac16b82d10742038c330817b067208a41ee875f0ed60dcc5ec806681c70e840d281fe8167088c01f8184812f009c001888500d6105468a80971b5a38bc26f8e50812f009c00188851a2a025c03581bb01c6053405940e380d6368c0718daa8167020c03583d50ad610cc20a938109a60424976823328ba110c99982bb0eca193c24280b30f1a04cc0c782ef01c6087a04bc027044600fc0c28027110a01ac2698153000610cc247844506aa05e468a890f012e38bc0718e50812f16ac32b82331b55022e0358dc31b8205b46dc407f853a096ca42879880f30534084803709a6105421983f308f208cc15d87650c9e195c3c6818f0265009e00180e90a4201e401084b7011601fc2b9827f268a025c013813701de03dc082816302ee335c66581a787e60a920bbc57309a6026c0d483f3091233ba082ccd31a720fcc04d40f7886603dc1f98cd71a32042412340f7882a10cc04d83df199e148c3b340ef89a604dc66680f71a0a33f40d484790ade0a5c244801119ca058c680407f804203bc03f8ce101360fcc6ae407f89a610cc247802126460d9c3b28483240a0a74a1f827b012e058c03f40ef999a34141c48d0a811701e401080e9096e000c04e8cdb232e34240848437224633cc2eb827f012e058c69e82471a3901e60748003011603bc03c8c950806329203cc08b091e0aa402d8405045a00f4211807d0fa601e4082811103d20164156861f183e069c27d858d00be09f49b282d504360e9c1d681770512) (ReplayFast.packedGroup 6 0x22140018067014b029c882406780d222140529319026e103c1248067000615bc14b80b7091205f49b886e313e603ba05bc003014e3eda033c067082a01a444280bc80cf000c0348067110a02da033c06700d22214052c003014e41d2033c06916fa221403380a707aa000c88180e321fd019e034888505422df42478003050a4d9c2078445022a029488280cb1a5211fc03340a5891e11140348285081e221415080030522029469d8cd9049a10e451240dd872e42ca038c16d2436482a034c0a10006379405080031c6e060c24180691c7a38ec20d80711c4d01a606e80a100d1037606e80a1000638f206ec0a10006131400180a11c6e120c0b880dd1c3210540c1807082e302840018de482b30f549b7815882db13bca5c415f89ea1fd20add27f04850566136949e828f0fd411e84910ed901c614b84d500e104f60018f8682674fd411d8540824f000c8ba412589c6124a025c03104de13c4025808c82430a7493593f28223134c28d4105829a0a6437b909081ef0214244847681eb058c98c40ef814e43ba074c3d5082a472a071c483014e4dac9f282f281bb0fac71340d18362094c1cf40bd800602de05390e0813b000c7bf409b814e440a04bc0030127029c87e408b8006029c7a8406980060af202bc0030775009621983cc802f13cc10689fc8023037c1024003813a000c00880210126008498c813702d6029c001911321d643e405b910c80230044012800318a2005a012c011000603a402b803f01de136a008c011013a0084001808a802301a40088025000603a404d8003181a02846e28e131c9a38c4068828280d3027400180690042022e0498021012d01a60348011004a062c00180e9000602f421183f10136300406e921101c6135c4d080a101150376146865d06ee12b41d285ff10e218cc0d2949a80d3000c04e806901ba008404940dd80ae01a604e801100d20fac04bd31902d6025a034c003084203a49fa8003004a027401e80bd0316004407784db2422300406e858b0956129c034802304a225244a5846714710376071859304ca0ddc33b80dd059a08840508e5281df136404d40e9814e0ba2071c0a11cb50276012809d0006028c67d8d5319c6357c891409d81d2038c0128011013a4b1c0ba409d81d2027400840e980220094071817302e20d5407440e38006004407193132632024a071c0250006062c05e80e301de015a071c121088a223c071810481cb197426c84b2812f029c001910d2226445c04b90f8804b00949b380e501ea03da082d3d71f1903de00180a31aa6338c6b98d711abe3b9207ac00301ca00941998093814e024a072c011004a0fac07280a7000643e488690eb22260e247ad40e58022009404ec3eb014e0272012c003004a005a02bc0a100ad005e0508016804b009404dc0030142391c04d8e22804b004407a835501de02ec0b091e5007a40dc0e181ef18de0c5c07f80e5260206e401283d081df000c05380a11c0236bc7118e4d1c6200fc0778245032d03d600880e98006029c0508e1318023802008c0a70021038e21a843722f502f60be81831ffd01a622980f90179016e1ba83aa8023000c008805b00d2024c04ec00326324d740b58fc11eb643e41ab90ea80d3016c05080031c01016e02d8011000602740348885263248643a5935d026e12dc8b5855d05ca3f7c03b9182813b016c008800301c62214010874b0666084c6af809d014635da04ec0210139038e0018885263248643a5935d026e12dc07780e31f26448c80340e3800603bc20b94b701c603a2077c3f307fa4672074c0031efa3e3c0938f4081c7042421b85cf05763f441758fa480b70044050800300b6395a070cbff036d016e0018e230006393420b80a3195600fc72983fd09de016c6d78e3108ae4efc245876d1b8a1d849f6819080b7000c02d409d89ea48043b387650e2a1bcc051828b22460904675408ba53218846e081cb050611ba008c0a10006022c0089119221a380404e936721f2069c7e0409d8006028c699931909a63d6c87c83f3054a08cc7e086570979004604580a10006004404e91bf1c8e221410b84b71ab6051a04ec0a1011600440018415013a03844428021042e103c25b906d1f26350c12490c92342471417581b107e649c48ff40e18042134c20a8003110a085c98c840f096e04dc12494b7063a3d9484791370036455c2b681b107e60d14906409d8142022c001809b813639341738e3081370fcc718405b832e38c2008c0110006016a008c0030146015c2198d77110a00846888115088a338c008857500da05346a28cfb02c6206a045c08b000643aa049c0a31a65022e045800322f5022e001918701160284049409787f20b9a049c4d30006024c4428021042e41247b983312251024e0018e228117000c034c0a31aa5016e0518d7080af000c00bc0a31955004629d810919c5000e053801100b6028c00180a100d6005c02b85731a5600ec70a809680af487c04e401780220284035805700b615cc0518003002e3d4c0658d2b20ee042417b83a3048e0bca00bc01100d6016c04e816526290046053801708661054269848f00ae016c05180030022024c1cc80688023000c150801700ae123c22284330146020c034808b0ade0a5c04d94f9091e1114219841507aa233c9c0816305e643cc7aa81f50212)))) (q (q (ReplayFast.packedGroup 6 0xc759417380063c220b8c0031e4905b60018cc282cf000c793415b80063bba0acc0031d4d05560018ea4828f000c754413d80063a6a09cc0031d3d04c60018f0a825f000c75d412d80063c8a094c0031991049e0018cbc823f000c775411780063a8207ec0031e1d03c60018c1681df000c60840e38006301a06ec003182503360018bbc8197000c60740c9837610949e640c38b6a11aa01ac4d3021200d421a851a818319c42688c8a817b053c9a840b382721b543b586dd0f9619e4017815504e2107c1fc80810ad6169428985870b563b74a219257260a491c2d1863b084e13ac276839b0ea501a60148068814f11a41de8b20814b116407c845308560c2c2e686310147520c0518b3508ea2172051c47108e621fa050c48f00ba025c0358003081e4c649ae921902de0e04211818b06ba12a44c08ae502fe06ac23684371cb9025e049808b012e108a04ec0031dd9026e0018ee6812f000c2d785b509b23c3c7958ef5015a01ac2079319258e0e0478182a11d7e0d741f985d08127000c04580931d86000c04d80971d99026e2d887790b3d025e00180971d963b1421184d91d8e167c1f985ad0ce23b3c04d84b50b1a164c09b84e909fe092474a82ed1b024b1c9ae8eab05e614d42bd409b8006136425592530cca4c6448382f3029e360204bc42300063b1476584d9094e3b1c215859f089a0fcc59286710d262c9c9d28b228127000c76580930b3e13647638ec5099e025c594409380063b1c0018ecb0ce219fc762809b012639f40018ecb089a05fc76183f3131211244c8409b80063b2c762844d0ce219fc1d89339164e025e1f98ec28127000c9ae8d811d9619c433f91e51cc6024c04b867b25b20c541838135022e4aea04bc0031d963b1422683cf02120d7442b80f915e1024e00191e51cc63b1422686710cfe059c098812f06f203f40a489188117000c03f8ec900063c14775808b07e63be2045c00301063c14775808b1b16027c09184191df2008c74f92c90ebe1dac92b8f108117000c44283eb042e0e5478a4083800632fa03fc003197e000c03f82a91e2a030c90f840f258e3ad41508e9f04923be476d82930c8e06c40d987210e463c4c38886ff1dd6101401c8f1117ee3a1c9b38e6d068e0bac53782c1039101fe03f8003080a16bc77c8f111e0a113477583f309822c8474f80f9094901fe00180c31e26103c1248ef9224e3baa02bc4d1040501460b2820f1169003619f815a8007014400680032346029c028800321fe0034050805701922214066405780a2000c8d540518146014400680a10006029c17d80c902d6008498c8d2880a30324049808309b201440f380c080a30144049808309b2032403f80cb0846101402b407f80fe014604980c9011600340508003110a1d2c0e280cd0166464c7f883d700a20372041c0c90126025c199874b110a022c041800d0142000c0e280cd0166052c7f891b305d609b44fc928f297d025e05380c90006025c98c838e812f020c04b8417011601fc2b583d52656024c064800302ca3eda04bc0bd012e032444280b2812f06ec049800d0142000c04b80cd0149025e06480930e9606ec041800d0142000c19980cd1fe2071409490b281270324041800d0006024c051809b012e46a46b0840f0492462c893916c8137003400184b71ac1025e00680032349024e00680968117003404e80a10006369404988850115024e00680a1019a04f2041c0c90126038c04d81bb001a0284066808307d601fa041c09b0126000c00681bb0142033404140938146038c064800d000635841f5809281c7026c0dd800d0142000c8d380cd2361026e05980c9243e026a065c00d0059026e06488850006026a064c00d0142000c0358e3c81670034050800320a2033482c4069820e0322033c24b116500360348003001a019c01080a480cf019c00680030107028c6b44067801a019c03480032632020c05980cb038a0fac82c8f87024e15d48d840cb801a01fa059c00302c63fc2041c0692632103c006848f023e05d413d807f814e000c882400d80d2123c041811f001a008403f9319042e05d203fc06901060034010817d027e019c001807f083615ac3f780a30ebe352c683815f19b101fe03f8003064901fe24780690106047c006802100ce145c1cc931304fe0b7c2c8859307060b4c16b81a503f208dc2ad84db08450036041806700d2000c0539021001a5374164807f20e900360018067014e408403483bb010605f4244811f091e0e64881841b0019020e0338069091e000c0538083019640847db83bb258e4d9c20782c91ea2092483a90ef0362014407881990165032e041806700d2000c1f580e30196095a071c003014633c2065c08300d20084247844507d609fc05380670006516c16480b70146352c66c843905d6522451640b7a7d60be419482d68107029c00180b70106440c192800300ce415c03484b7232245cc1dc91ac8107019c03480030106032c81080e3096e412c81f814706d9038e001806704ad032e03480030196038c16480f500ad038e065806900064d9c7a8857521c100360069074819715ac20d80690006020ca2d82c90cae032c241818302b2003484a40cb80d200840018f810aea45ba05bc0a700ce01a40018f9b1f6e3fbc0108fd5025a0d9c2418fea80cf01a4442805700d2) (q (ReplayFast.packedGroup 6 0x7b43c88795001e1bc48f140698042006c035801909ea01a40bd8575028609c4a2d82ce80d3006c035841b00d2516c03c814d087215d40af8765240a4b4469f407980d2516c00d84f500720084035856b064a195c136947f07ee0a2a034c01b09ea00840358069027e12240a18071a6ea0882034c02100d60ce40a6802100d6006419c843900d20aea00dc06b003202c4036801b00e203d4132407180360064058806d00d622140db82e5027e12249ba835a80370064058806d00d6006c4428b7d036e0bcc0a9835b09a6062200dc019016201b4035841b04ca09cc010945b0036091432b8071027a01e412340b1815e02c42d7806b003215ac1388267055e064a058d405016201ac00c826504a203d615f813f09124dd412340b180322df402a406988364b443c8879523c2003c3789329059e01a419c406d86be2214128406b80da0064058806b04a2049c0dc8417243205eca018165059e1fcc1f9828880d702c4036806b01ea02bc13940f581ea03de057835a81eb03cc1ff8417008602bc90c935906521fcc172406d80da01ac00c81b901e702bc0db40cd899e135c0c640b180d6022c042c0af06c101b6035806d01160d84218823a80db0064036835f085205da036c41707aa15ac057835b07fe48043af80850b3e136403680b10c920f141728bfd033901b612481c1270e079c194806d05c9021690087670cf213d420b85ad03c606d2035c021110a01ac3a5945b023e04e41a2837700da08ea035c885004201ac045811f027208ec152834507fe4fda035c88500420064199819500d6033404280f507fe03cc0bd40f5874a06e2079c3ff00da0b3a066c325039601b417b40858ad600741ea841709ea48041a9875f06722ff419d401d81360bbc141809c8033103c124805d0ad60334045841b003a006404280f301ea1fd490687670b5e16ac33c85890cae0bcc25b81dc81eb106c145832504420fcc32b811d28fa0f72079c40f04920a0407a821701e60a2c110832909820912079c56b0fea48343b285af0de60d6c14c82e4810b106c20781c9045602140e5828101ea099401a82ee810b106c20782490cae16243df920509a6125a00cc019003b0174066808b263204dc0b4815d00420074042809b03960bbc0db83d701ed0216269856b08660214172812105ed02160428489019d00760e481ff070e0d6c1ea80f6803313a402e80cd01164c64207803b01e601ac13b94050032040c0b9835b039209ec1ca801c8207134c08184ef023a0ab409081dc820708ac0db829d039616bc08c40f3883613d40e4822b09a600d419882ef02c6072a066c40f04924c6401d805d091e05ac0b2802d007e10140498195019a13a400c806b09ea040a00cc405044e129486e91ef01e60cb400c41958ad6072411081a7070e0f5420b932a819b0334081c09b013a08ac19e82ee819b15ac20b91ed0f721ef43b180cd05160cec8468338819b00dc3eb406b827a099408b824505e2091a02ac0af04a1014e0b49318803b16bc2b582a90a2600743f387df0ee61b2c10a85130b5e449c27782ab0a9500760d08001093a0a72009cb2301f20074081400984660a4411f80130012087a009c06b0485003e20d8013001e5112004c4330992120c20a80cd07120fcc22682b5000e0f7c00092f725121dc40ca878d08a1001e22683f30866132424184150ebe1d943b587830f1a481497b83e9186212fc23d84510936001c004805300aa0e7431c85e7064e51241ec830309c2171215ac48306860ad21d4d2d103390e9e134825d03690e961fd809a8747094ca0a43a18b660eca001c0030aad0e7e0018b648723000c1c8439b8006102a12fc00304bd0e5e00183c08727000c1c94395800653ba073c00301cd0e3e00189f4823b000c08e438980062f021c3c0031d090e0e0018e908703000c662437b8006331a1bcc0031e290dde0018e8686eb000c77f437380063bc21b3c0031d9d0d860018ec886bf000c65a435b80063b1a1acc00318150d5e0018e768693000c7394345800639b219dc0031cdd0ce60018e5c8653000c73143258006399218fc00317e10c760018bf4860b000c78042fb80063b8a17bc0031cfd0bbe0018e8085d3000c73d42e780063a3a172c0031cf90b3e0018cae858f000c74142bf800639e215ec0031d150aee0018e88855b000c76642a580063b6a151c0031d590a760018eae852f000c75a42918006361a145c0031cd10a260018cba84f7000c77b427580063be2139c0031d2909c60018cb684cb000c74c425b80063a4a12bc0031d2d09460018cb0848f000c74e42458006397a121c0031b2509060018c8e847f000c6c4423d80063a3211dc0031e0908de0018f128467000c6c2422b8006399a114c0031ce108960018e748443000c735421f8006363210dc0031e3d08660018ed08427000c796420f80063af2106c0031e19080e0018f1683ff000c76c41f580063b5a0eec0031dbd072e0018ed48393000c77441c580063bd20dec0031de506e60018cb8836f000c76141b580063aaa0d7c0031d7106ae0018eb08353000c73041a780063c1a0d1c0031df506760018eca8333000c75b419780063c6a0c9c0031981063e0018f1c831b000c790418780063b120c2c0031df9060e0018f0282fb000c794417b800632b20bcc0031d7d05de0018cb282eb) (ReplayFast.packedGroup 6 0x86413f8041041e15540d282530086018c08988368087056412989b904320b2c5158a2f03f20a3c0ac83a3054e0da4386838b075e14849078a3129521a3c31f90fa8083000c9898137037a09fc90f8159002a0bac00b837b00520b4c168820f076a082412983a30e261c543a7876706d60dc419f864905ce163c19984e90fea080a01dc003243e056400a82eb002e0dec014820b041e0e8c38a86d1060a01941064017802a000c20783eb050a0a1c10c82a102b20bec17580170082000c0de83b50006103c14382fb002a0a140ac82eb041e4c6409b82490076010c27483230e261c543a7876706d61fd419f820326b20b9a021c003002a103c142828707d6086417d8159041e00ec021817118a20f3c35a858c808708e41019359039e0b9a00bc1592632103c06292ff03c20e141a381bd080a08340b88437002d01061db8054803708ac01081b6802b0054001821a802b000c0de80150006080c90c8224802b000c1128e0305f6054c00a837b26320c141c9842d0419005624193750442008407b400d815e0862001c015001a0084442827f000614e497e818b01b2006c122832503520ce419d835704a605fc159401b801a09fc00192fd002a14e4442802b00360afc08b80c1028d00ae0e68d3f01820bda00dc015001a000c29c827f25fa010415483eb00360bac129802a80830ba40cc80c102f100ae00a800d0042221413f80b707d604541c88836803701b40bb82cf04e241a40c94003801a0084442827f002a02dc1f582a90036000c03681b902ee020c138843905d6094c2228a2c8007006c0068021110a09fc00a80b707d600ac0018265053a072c08380408057006c0068021110a09fc00a80b707d6041c0158139054a0a5c175804184a6045441b402b803600540069313026e0fac010888504fe0aa421c8107088a045441e802b048e0b241298174805710541ff80ed1dca045a00dc015001a0fac010888504fe05ec1158245064a06a41298445022a0e44110811d107900560069313026e0fac010945b0e9600540bd822b068a0ce42448070802b00341f5945b0e9600540dc82cf009a020a00ac00d110a00841f5945b0e960054989813704fe006c006945b05de09fc2c9809d0cbe03040e2401b8036041c00f8377088a045411d811d269e173c41e819f09d2071c428858f06fe212200fc01b082a10e4a388445022a007c1c3401b87e20fdc21184c704ea0cd4163401584a2099412282bf027251c419a83f10f5d003600680af0035003600a8041002a103c02782710056006c006817b00fe10e41508177052609342228a24801b00b400d8015081e013c13883b702f6052c028804327b219d40bb8649059e15bc149824d0019014600d8015081e013c13883b702f6052c128825f05d603240b282cf071a05da027c015081e05ec00d804f00fe05bca0380e504a205dc09480c30325013e015801b002a103c0a6804d059e05dc5be8163052609441508066809b0414093402b802a103c0dc801500560106020809480570a8490f801b002a103c1158215053a09940e4824b0416042c4db83371069006e00d921f04e5006e0db801b005601841b0402b8036380c1948015005604141ad402ba8560b9200dc1b503760054207835f05e6094c0c381b707ee006c194839b0536052c17280d100a20d8200dc01501324e1c0344015850a0a1c124801b00ba00ac027807f002a0fc4202805b076e013412d81ab035e0a7420a81f2809b013409e83a106d90136149804d0e42483c3b1873300f216cc1624079830a05cc0ad803908f1016e03c8256802b006c02d936700560174027807f050e022469f81990576005420a809c811300ac00d805d009e01fc1438089054606ac1748175085a0a72044c287050a0224043856f009a1c9c07482ef270a072a044c25704b60afc9c2811680b700ac00d805d009e01fc142805b04b6091408b853704c9016e00d8285050e0d1c02783990056017403f82a100b6022415181f5064a34fc0e580870ade0762044c3b700aa0b64175800304420a2c18e833b0072001c23c405b85fe4a548eb92bb00fa04d410e834d00b501e615181dd036607d202aca9d056e29aa027c01b00ba0a141438089091e4864016840518a2025c1a384d906ba02841e78a9d022e0cec1758d3e805b123c016402b80360174015836101261014016402b836a0a1c1798249030e06dc03c819d0a6e0ca200dc28500360154139401b850e006c17980af04e1006e00d81b506be09240db818707ee013c03c8329020e052c015835b275210dc06d4079a4324d9c034c36109ca0b92015c19d089a0d6a00dc2a1050e006c1058177076e0a4c14482c114f60bfc0c98459024e1134542401b80360a4c057817680370a841428287015e0edc0e8819305121164093844d1392075c53b4019805602bc00d801900d213d40dc40698032006c015826300d6106c8f687b9241e01340bb402b80d200ac035814d0036106c0db843902be1d9490283a8805701a40db80690652010400d801906be00ac035841b091e13d403c835502d202440da8249036249bc1ad839709a604349d683ff0eca50748ff878d03b6120203cc48f05e6054c1cb848c80d30084034822b00d2006c035841b00f2516c1778035039101e600780690395003e00c806b003601a40dc8107013a))) (q (q (ReplayFast.packedGroup 6 0xae98c816f26ba123c0358015015600ac1ba842d047902d610681950261024e247800f005200b42028092815710143bc402d805a00240318149002e0dd40c3818504d213da00bc41905c2005a016c02d016a0c12007c029007e02ac00480030e9600b400780b582fa086c178820c815700fc1548029083205240558091016a0fd40508013001602f40d380c1070e030c2178c590592115401182468187069c2d8851307ea4f6c3b387cb279e05d205ec4370212038205ac2f502e502ae09180ab016705cc17a818481570ff41ca4093815a01f602e8093043100a6014837300060024115806d06e602740e48109099e01f40ad81bd0136113492b83f90ee21e3423e81f1085e071426c865d095901f60018009007e081a014c07d02b600a401f81b7009e00640de402984560724084809d099e00d408a802901520024055814b03961d2c07940ab81660594199881d103e06dc26c85b9038901f603e80090a4215cc115809d0392133c08480ab006a045405a814b03961d2ca0381b7071e0f4c11a8211105d02d601480b3066603ca059c09d05de062c23680b52696205c41286fd23c205bc25586f10e0a072c41480c706ca06b2055d35d26320bbc09b807780ee026a03ec22b01c60d6404e8149037a0724084809b089a495c03b83f901661dc417781cb0f1a079c0f881c480b302b4194401d803a072a028c197030a0af42678050808b01f401e81fd0402016403a80450012035c98c404580fa016404d820108c60bbc022815b027601dc04e407d83fa2fec03e8bfb0156011405e8421062e116423040bd861218cc2e58518816f047408f8435045502c60cb823701e203740ad8007030902ae0fe820100b202ac01e80d500e902ae02285190bba172c223404583fa1014022408b8116080a022c313061e0c6418b822f0089004e00982190147000c02740138a420fd4005820d0c42000c004806d0832086c22684cd266e517405182e7044a140401e92110842004a051c0cd0a420fd400586210006002420c80a300da086c22682e100a208941738191058610ac5b140a38a42144c2d88b7116ea14642e5862c8017000c004800b042502460018009013609ec02d8035007e06141fe80910143197426c92fd013309240ea409184f6068c267818507fa000c0048419060a060c31085b10ce2024409e84f325c61d9c3b486cb0f1e1b7c2a686a3017a08241da81fb03e902560b981970f92059a048c27903ca03641a0408f88321b5c3b082db27b613a42178591271e12ba044c41d091e092413e80e72069020e04781c8809b013402d8034801b003403fc06d001101360268367001a002401a807f025a034c1b9407f80121484098820506e50136006804d0011003603f9225001a01fc001801906e60d2421c8035091e04c4222810b022a51ba03fc00d026e000c00c8373006a04c49ba8483002901a60578366801b00d40368009000605f401d82030836083403f8029086a042c034800d05f6058c08882e6801b000c0be84d306620032034c03b040601b4004808300da002401d82030112086403f800302fa5004034815880ff01b4004803500fe0892006c159110a0032041c2fb000605f4a01922502b2020c1124089800605f401088850e0e08940ac808305f501a610781bd083601a2041c575037900ee106803501060894014806d0012000c0be810b00760864442874b0666056417d82e705d602d40a080c70de61d942dd81bc810f02bc01a408380da002401a807f8042003203cd219001101b60548034809b02ac01ac04d006a01b2033c4830ad6107c04083d5006603a4a2284130dbe1d7c046858107c900960a88024806b00d41c081b9009a002414482e3024d01062b6825d28121b7436d8679240a019a01ac177024e064c1bd80410106120c01a8151010e15bc06781b88083010403c807f051a094203fc079008201fc13c825080ff502c138812900f2010401a8251024e053c12c84d70372454c0f2816d00fe0ff431082ed092a231203fc12703ca10340b64079809a01b60368008808301e42908041037200d409382f5051101e603c806d011201fc0dd827104fa0f1c1b44089809a002403f827106f6010413e816d025216c40dd81270c4205dc1b48255242e298203fc16d00f209ac0a781b908ba049a03cc04d001101c6053842b014501b6056835e808301041af40698872128a033c41b069e0c6c2c440658006081c0044063815a0d6a030c24f025d016e001805581520022005c4190066060c07e816700aa0b6c9ed92c925da13a4217814706ae077c0bc81cd04b20c841c18145052a0234005942f0da901560c180fd02ce1d7c3b5925703190136026801906f5014622683f3266d013e0568008809b000c1c0404387ae4e02020c0ad006b000c1204007800e2faa007c28b03ea0dd40078304803f132c26981a6802f02b40ce4015800600640c740038006005490f8158802b000c020803502de080c0b18287026e005c1bd8015018a007c0de40358006005c1bd8015020e06ec01a80c505f60df49ff87c727d60be4180820f060e17241298351033609fc10c820b076e20aa020c0032626086400b803b815e0dea01ac003002a487c0ac803b05f601849ef820302c606f420a82e7006a083201dc003243e056400a801706f600a406282eb0076) (ReplayFast.packedGroup 6 0x4814219801307ea00940a884d304920bf200bc00b04760034008801307ea000400180090ae6013403181510046091c21d825502e9004e008800d0002000c004817305ea074a005c48f0022003400080030012007c21184d9001605cc054817105ea014401a8097002d002e00f842309b2000400d8011001a0fd4009800b0a2616c40998b30803f1084000801107e2007c01092530016006c013823105ba1994203800300120f3c011839e804f006c008800d00020fc400f800b0042494c16e8665000600241248027095e0f3c09b809f04f2004c2d8843b00ae045a013c00100220fc4010858b0036003400f800b24a60b743328003001200cc047876d001e101c01e842b004e004c3f380470052035403983e6805301d416683ce804f003404a81708043000400180090132164a00fc00100060284004401b80220004001800900360fc420380a1065e003c436832a8037000421184d90585004600d815b001a07241fc81bd0a2600040018009001e027422680a9099e4cdc01a82ef0022479499c8b1f08422d8200ec2b102e9006e0ad80010ae606f408f804d0036008c132809d003a00040018009001a0724241844d24ae1db43b886d70f460dbc25f81cb0ce20b7c0e2401d89a6072200dc06500010046022851c801b00440008003001215cc006827504f60614026809b006610cc00f801b0346120c056818705be0224644401b800215cc0068275009a00440c284db18a100660518000802b00d402d8000802300340008003001209d413d809b02a210cc01983fd26aa068a006c00100060024048802c800b000400180630011000600281310002072400680090476004403180bf007e0e52008c001000a01fc006c01504750016007800d00f20064008800d000a0004036801b01660ab200dc03f080a01f200cc011001a001400780c5003606dc004815b007e01b200bc00f23ca06440e181ef20661c0c08780a6802300340568016801b000408f8379001a00d41ff8085001e008405f8008801b000402e808a800b00141fe83f901350016002800d002200240918367074e02e410c4011800a0004008800e802b48640074011804248641b0400d800a003c062801b001200340e5814f003a0dcc20f8001023e148400791e5017605840e19037037a31bc0f780ff009609941e480fb261a142419781f70301003604e8005001e031400d80090002047c2908055001a47940f381c308ca0d2c0de8677038a04041c783d30ce22d9a006c09d05de04ec03b4005809e02bc000800f2432022a000c00d06e6003c0008009001a00841b38087001a0004004800f000a05540f58d43082a103c0be936706ea0924097812b047900160028433001e0004004800d09a600841b38039015e00d400a936706ea08f41f9843c801b000400480050032083c00c800f018a0034014931909a60bec1888392800b0004004813100320832000c02b000204c4002827b02360722002c001005604c413d817502e600440028083006900161eb856d04ba03bc065841d001e08b420281a703d2054424183c30a160b540028576802305cc07e864f010600d462884c702a207240198040800300ac01b802f002201b40a8802b006e1074040809b053a0f5c2b68027013a120c18680010a15009e04d8223001e0fc48f794c30396113c04e4011805600dc017800f0066048c219801105c60fc401a822309a647bc0d594c3004e07d201bc37302460fcc1ba402f805e0994018841d02a209bc04686d50102026c1eb81bd288a0272017c02b08660b8c0a881bf027900ae10380610066054420e848f011a1b6c90280ad072e0ea2014c053001d005e03c800e802b04dc0a88042801f003c0048003002e003c0048003005e00a420a803b006e00540a693bb28be1e441f9802b00b1005600a821a801f01b4014803b005e003c19d831f063a001c145400f805e00a401d800f088a047402f806700d2065c1fe8c05049e0662034c157006601a2033c1570066019c15680eb0339019e0ab803300ce01a6a2f83fd0161019e0cb83fd01be30140338023022d019e12a819880bf019c1f980ad030e068c62884c7045a10140ab848321b2117c12484e905ae017c2b44067880a14840ab803328be301404f819d057209844f88227022d00a60078028805f003c017811e80c30e9c030836680874c64004402f8076003c05b822b037a0274264848300ce002420e815727761e443c18055097e1e54378876b005e020404d8043053e16741f74055889a026a01dc00f007600a6045802900a900ee0d3822100760722033c00300320dca01dc48300ce002401d801f02ae0492033c0030075016620a83d5090605f49b5820e80770724106813108720064004815700cd00ae00c83748053000c101806b06f1003e0078029044200ac004806d0056002401d8069069200ac0048229012613cc122802300b1024e11483fd0056002420c803306760f843af876b0516495c1124069805600242b980690452037c02c40698056002401dc03f00b100ae001801786920064112400f8052123c00780350076005c0548009000601ac00a84bb047a0ccc0344017807600d42478055000601ac098400f8052003c01580030012018c0018009002e00b605681868057003c014802d012600249ae80b500560c140be82f10435)) (q (ReplayFast.packedGroup 3 0x240088005041a0bd40568218800b004c000800300120044019800b002a017400683d7001e022c003800518a208b426d8661003a07fa003c00d002600040018009002201241f98beb000e1d7c3b58362801f002c00a840500ba00040018009091e00fc04b8063002600440058015080a003c01e8001001a0fcc2268b210c3a116407c80a514b20c2c18a807125ca156403d40138022004c0058521001a0004001800905ea069a009c0190339004600080650002002c00a81bd001a0f5c001800900de314401f8265023e136c018809d05be072c158829c8017005c008800d0002000c004800b00da01740458beb0eca) (ReplayFast.packedGroup 0 0x160004290800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25984 : (runProg 6 (evenMask 217) (s25984,get4 s25984 0) p25984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R Z7391 u111 111),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R Z5386 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1834,(R Z6121 u71 71),Z1834,Z1834⟩,⟨(R u121 Z2976 121),(R Z6980 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5052 u120 120),(R (R Z7578 u85 85) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1138,Z5556,Z1138,Z1138⟩,⟨Z2249,(R Z6642 u108 108),Z2249,Z2249⟩,⟨Z3265,(R (R Z7058 u71 71) u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z557 91),(R Z5153 u120 120),(R Z7669 u108 108),(R u91 Z557 91)⟩,⟨Z1358,(R Z5739 u120 120),Z1358,Z1358⟩,⟨Z2582,Z6795,Z2582,Z2582⟩,⟨Z3447,(R (R (R Z7143 u71 71) u99 99) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R u16 Z731 16),(R Z5264 u120 120),(R Z7763 u98 98),(R u16 Z731 16)⟩,⟨Z1540,(R Z5853 u120 120),Z1540,Z1540⟩,⟨Z2771,(R Z6889 u71 71),Z2771,Z2771⟩,⟨Z3670,(R (R Z7273 u108 108) u111 111),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4925,(R Z7505 u108 108),(R u65 Z26 65)⟩,⟨Z1026,(R Z5413 u120 120),Z1026,Z1026⟩,⟨(R u104 (R u103 Z2042 103) 104),(R (R Z6162 u71 71) u119 119),(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,⟨Z3069,(R Z6998 u98 98),Z3069,Z3069⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5076,(R (R Z7596 u85 85) u98 98),(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z5623,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨Z2353,(R Z6724 u108 108),Z2353,Z2353⟩,⟨Z3284,(R (R Z7090 u71 71) u111 111),Z3284,Z3284⟩⟩,⟨⟨Z621,Z5177,(R Z7691 u98 98),Z621⟩,⟨(R u27 Z1398 27),(R Z5764 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2647,(R Z6814 u85 85),Z2647,Z2647⟩,⟨Z3521,(R (R Z7166 u71 71) u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5295,(R (R Z7794 u99 99) u119 119),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u91 Z1584 91),Z5872,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2824,(R Z6907 u98 98),Z2824,Z2824⟩,⟨Z3753,Z7316,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4964,(R Z7525 u98 98),(R u65 Z66 65)⟩,⟨Z1065,Z5470,Z1065,Z1065⟩,⟨Z2162,(R Z6402 u85 85),Z2162,Z2162⟩,⟨(R u57 Z3118 57),(R Z7022 u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z450 65),Z5097,(R (R Z7624 u85 85) u111 111),(R u65 Z450 65)⟩,⟨(R u8 Z1220 8),Z5685,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2404 u39 39),(R (R Z6743 u71 71) u111 111),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R Z3316 u120 120),(R Z7107 u71 71),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z677,Z5196,(R Z7715 u108 108),Z677⟩,⟨Z1456,(R Z5792 u120 120),Z1456,Z1456⟩,⟨Z2663,Z6835,Z2663,Z2663⟩,⟨Z3579,(R Z7213 u119 119),Z3579,Z3579⟩⟩,⟨⟨Z894,(R Z5323 u120 120),(R Z7842 u119 119),Z894⟩,⟨Z1636,(R Z6031 u71 71),Z1636,Z1636⟩,⟨(R u57 Z2915 57),Z6928,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3816,(R Z7341 u119 119),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z5022,(R Z7555 u119 119),(R u8 Z153 8)⟩,⟨Z1107,(R Z5503 u120 120),Z1107,Z1107⟩,⟨Z2227,(R Z6500 u99 99),Z2227,Z2227⟩,⟨Z3200,(R (R Z7040 u71 71) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z501,Z5116,(R (R Z7645 u98 98) u108 108),Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5719,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2499 57),Z6761,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3382,(R Z7125 u71 71),Z3382,Z3382⟩⟩,⟨⟨Z704,Z5241,(R (R (R Z7734 u98 98) u99 99) u108 108),Z704⟩,⟨Z1509,Z5818,Z1509,Z1509⟩,⟨(R Z2695 u120 120),(R Z6863 u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3633,Z7242,Z3633,Z3633⟩⟩,⟨⟨Z929,(R Z5359 u120 120),Z929,Z929⟩,⟨Z1735,(R Z6082 u111 111),Z1735,Z1735⟩,⟨(R u121 Z2944 121),(R (R Z6961 u85 85) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3858,(R Z7364 u99 99),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3891,(R Z7397 u119 119),(R u1 Z9 1)⟩,⟨Z989,Z5391,Z989,Z989⟩,⟨(R u37 Z1875 37),(R (R Z6130 u71 71) u98 98),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2980 121),(R Z6985 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z247,Z5059,(R (R Z7583 u85 85) u111 111),Z247⟩,⟨(R Z1142 u85 85),Z5574,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z2285 37),(R Z6701 u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3270,(R (R Z7063 u71 71) u111 111),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z578 16),Z5157,(R Z7673 u111 111),(R u16 Z578 16)⟩,⟨(R u91 Z1380 91),Z5744,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2590 u98 98),Z6800,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3472,(R (R Z7154 u71 71) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5269,(R Z7767 u98 98),(R (R Z771 u71 71) u80 80)⟩,⟨Z1551,(R Z5857 u120 120),Z1551,Z1551⟩,⟨Z2778,(R (R Z6894 u71 71) u108 108),Z2778,Z2778⟩,⟨Z3724,Z7279,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4935,Z7509,(R u1 Z37 1)⟩,⟨Z1032,Z5431,Z1032,Z1032⟩,⟨Z2086,(R Z6194 u98 98),Z2086,Z2086⟩,⟨Z3089,(R Z7003 u99 99),Z3089,Z3089⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5083,(R (R Z7602 u85 85) u99 99),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1201,(R Z5647 u120 120),Z1201,Z1201⟩,⟨Z2368,Z6728,Z2368,Z2368⟩,⟨Z3294,(R Z7094 u71 71),Z3294,Z3294⟩⟩,⟨⟨Z642,Z5181,(R (R Z7695 u98 98) u119 119),Z642⟩,⟨(R u91 Z1421 91),(R Z5770 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2651,(R Z6822 u108 108),Z2651,Z2651⟩,⟨Z3534,(R (R Z7170 u71 71) u119 119),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5301,(R (R Z7821 u108 108) u119 119),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u91 Z1591 91),Z5962,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2831 u39 39),(R Z6912 u111 111),(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3763,(R Z7321 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4982,(R (R Z7529 u98 98) u119 119),(R u1 Z89 1)⟩,⟨Z1095,Z5478,Z1095,Z1095⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6434 u85 85),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z3158,(R Z7027 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z481,Z5101,(R (R Z7630 u85 85) u119 119),Z481⟩,⟨Z1229,Z5695,Z1229,Z1229⟩,⟨Z2436,(R Z6747 u71 71),Z2436,Z2436⟩,⟨Z3325,(R Z7112 u71 71),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z682 16),Z5214,Z7720,(R u16 Z682 16)⟩,⟨Z1476,Z5802,Z1476,Z1476⟩,⟨Z2667,(R (R Z6839 u98 98) u99 99),Z2667,Z2667⟩,⟨Z3598,(R Z7224 u85 85),Z3598,Z3598⟩⟩,⟨⟨Z904,Z5332,Z904,Z904⟩,⟨Z1650,Z6040,Z1650,Z1650⟩,⟨(R u121 Z2931 121),Z6947,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3823,(R Z7346 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z176,Z5027,(R Z7562 u119 119),Z176⟩,⟨Z1111,Z5508,Z1111,Z1111⟩,⟨Z2232,(R (R Z6534 u98 98) u99 99),Z2232,Z2232⟩,⟨Z3208,(R (R Z7044 u71 71) u99 99),Z3208,Z3208⟩⟩,⟨⟨Z508,Z5129,(R Z7649 u98 98),Z508⟩,⟨Z1307,Z5724,Z1307,Z1307⟩,⟨Z2541,Z6767,Z2541,Z2541⟩,⟨Z3390,(R (R (R Z7130 u71 71) u98 98) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z714,Z5245,(R (R Z7738 u98 98) u99 99),Z714⟩,⟨Z1520,(R Z5832 u120 120),Z1520,Z1520⟩,⟨(R Z2699 u120 120),(R (R Z6867 u108 108) u119 119),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3641,(R (R Z7248 u98 98) u99 99),Z3641,Z3641⟩⟩,⟨⟨Z933,Z5367,Z933,Z933⟩,⟨(R Z1786 u39 39),Z6092,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u57 Z2948 57),(R (R Z6966 u85 85) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3862,(R Z7377 u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4547,(R (R Z7492 u85 85) u99 99),(R u1 Z15 1)⟩,⟨Z1008,Z5405,Z1008,Z1008⟩,⟨(R u37 Z1885 37),(R (R Z6144 u71 71) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6989,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5065,(R Z7587 u85 85),(R (R Z294 u69 69) u72 72)⟩,⟨Z1151,Z5586,Z1151,Z1151⟩,⟨Z2335,Z6714,Z2335,Z2335⟩,⟨Z3274,(R Z7067 u71 71),Z3274,Z3274⟩⟩,⟨⟨Z605,Z5162,(R Z7679 u111 111),Z605⟩,⟨(R u91 Z1385 91),(R Z5749 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2594,(R Z6804 u119 119),Z2594,Z2594⟩,⟨Z3491,(R (R Z7158 u71 71) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z775 u71 71) u80 80) u111 111),Z5276,(R (R Z7779 u99 99) u108 108),(R (R (R Z775 u71 71) u80 80) u111 111)⟩,⟨(R u27 Z1560 27),(R Z5863 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z6898 u71 71),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨Z3742,Z7287,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4948 u120 120),Z7516,(R u1 Z41 1)⟩,⟨Z1036,Z5442,Z1036,Z1036⟩,⟨Z2118,(R Z6225 u119 119),Z2118,Z2118⟩,⟨(R Z3101 u108 108),(R (R Z7007 u99 99) u119 119),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z5087,(R (R Z7615 u85 85) u108 108),(R (R u8 Z376 8) u40 40)⟩,⟨(R u8 Z1207 8),Z5660,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2378 u109 109),(R Z6734 u71 71),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3302,(R (R (R Z7098 u71 71) u85 85) u99 99),Z3302,Z3302⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5185,(R (R Z7700 u99 99) u111 111),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1425 91),(R Z5779 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2655,Z6826,Z2655,Z2655⟩,⟨Z3543,Z7182,Z3543,Z3543⟩⟩,⟨⟨(R u1 Z836 1),(R Z5308 u120 120),(R (R Z7830 u108 108) u119 119),(R u1 Z836 1)⟩,⟨(R u91 Z1598 91),(R Z5994 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2864,Z6918,Z2864,Z2864⟩,⟨Z3787,Z7332,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5003,(R Z7546 u108 108),(R u1 Z101 1)⟩,⟨Z1099,Z5491,Z1099,Z1099⟩,⟨Z2196,(R (R Z6441 u85 85) u119 119),Z2196,Z2196⟩,⟨Z3173,Z7031,Z3173,Z3173⟩⟩,⟨⟨Z486,Z5107,(R Z7634 u99 99),Z486⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5702 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u16 Z2445 16),Z6752,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3357,(R (R Z7116 u71 71) u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z686 16),Z5223,(R (R Z7725 u111 111) u119 119),(R u16 Z686 16)⟩,⟨(R Z1495 u85 85),Z5808,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2676,(R Z6845 u98 98),Z2676,Z2676⟩,⟨Z3603,(R Z7231 u108 108),Z3603,Z3603⟩⟩,⟨⟨Z909,Z5337,Z909,Z909⟩,⟨(R Z1657 u80 80),Z6058,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2935 121),(R Z6952 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3829,(R Z7351 u119 119),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z183,Z5033,(R (R Z7568 u85 85) u98 98),Z183⟩,⟨Z1115,Z5518,Z1115,Z1115⟩,⟨Z2237,(R (R Z6562 u98 98) u119 119),Z2237,Z2237⟩,⟨Z3219,(R Z7049 u71 71),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z528 27),(R Z5134 u120 120),(R Z7654 u99 99),(R u27 Z528 27)⟩,⟨Z1330,Z5731,Z1330,Z1330⟩,⟨Z2554,(R Z6772 u108 108),Z2554,Z2554⟩,⟨Z3415,(R (R Z7134 u71 71) u98 98),Z3415,Z3415⟩⟩,⟨⟨(R Z718 u80 80),Z5252,(R (R Z7750 u98 98) u108 108),(R Z718 u80 80)⟩,⟨Z1526,(R Z5843 u120 120),Z1526,Z1526⟩,⟨(R u37 Z2719 37),(R Z6872 u119 119),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3647,(R Z7254 u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u27 Z941 27),Z5373,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,(R Z6101 u71 71),Z1818,Z1818⟩,⟨(R u57 Z2952 57),Z6971,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3873,(R (R Z7381 u108 108) u119 119),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4908,(R (R Z7499 u85 85) u119 119),(R u65 Z19 65)⟩,⟨Z1018,Z5409,Z1018,Z1018⟩,⟨(R u37 Z1912 37),(R Z6156 u71 71),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6994 u98 98) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5070,(R (R (R Z7592 u85 85) u98 98) u111 111),(R (R Z298 u69 69) u102 102)⟩,⟨Z1170,Z5597,Z1170,Z1170⟩,⟨Z2348,Z6719,Z2348,Z2348⟩,⟨Z3279,(R (R Z7085 u71 71) u98 98),Z3279,Z3279⟩⟩,⟨⟨(R Z615 u108 108),Z5171,(R Z7685 u119 119),(R Z615 u108 108)⟩,⟨(R u91 Z1391 91),(R Z5757 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2641 u99 99) u119 119),(R (R Z6809 u85 85) u99 99),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,⟨Z3510,(R Z7162 u71 71),Z3510,Z3510⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5283,(R (R Z7787 u99 99) u111 111),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u27 Z1570 27),Z5868,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2813,Z6903,Z2813,Z2813⟩,⟨Z3747,(R Z7310 u98 98),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4954,(R Z7520 u119 119),(R u1 Z45 1)⟩,⟨Z1040,Z5464,Z1040,Z1040⟩,⟨Z2135,(R Z6374 u108 108),Z2135,Z2135⟩,⟨(R u57 Z3106 57),(R Z7018 u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z434 65),Z5092,(R Z7620 u85 85),(R u65 Z434 65)⟩,⟨(R u8 Z1213 8),Z5672,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2389,(R (R Z6738 u71 71) u98 98),Z2389,Z2389⟩,⟨(R Z3311 u120 120),(R (R Z7103 u71 71) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u16 Z672 16),Z5190,(R Z7704 u99 99),(R u16 Z672 16)⟩,⟨(R u91 Z1429 91),(R Z5785 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2659,(R Z6830 u99 99),Z2659,Z2659⟩,⟨Z3566,(R Z7206 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R Z878 u85 85),Z5314,Z7837,(R Z878 u85 85)⟩,⟨(R u16 Z1622 16),Z6018,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2874,(R Z6923 u99 99),Z2874,Z2874⟩,⟨Z3810,Z7337,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5012,(R (R Z7550 u108 108) u119 119),(R u65 Z117 65)⟩,⟨Z1103,Z5496,Z1103,Z1103⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z6485 u119 119),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨Z3180,Z7035,Z3180,Z3180⟩⟩,⟨⟨Z497,Z5112,Z7640,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5708,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u104 Z2475 104),(R Z6757 u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3375,(R (R Z7121 u71 71) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z690,Z5233,Z7729,Z690⟩,⟨Z1504,(R Z5813 u120 120),Z1504,Z1504⟩,⟨Z2688,(R (R Z6851 u99 99) u111 111),Z2688,Z2688⟩,⟨Z3616,Z7235,Z3616,Z3616⟩⟩,⟨⟨Z920,Z5350,Z920,Z920⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6068 u99 99),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2940 121),Z6956,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3837,(R (R Z7357 u98 98) u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5039,(R (R Z7573 u85 85) u111 111),(R Z190 u72 72)⟩,⟨Z1134,Z5537,Z1134,Z1134⟩,⟨Z2243,(R (R Z6594 u99 99) u119 119),Z2243,Z2243⟩,⟨(R Z3260 u111 111),(R Z7054 u71 71),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u91 Z548 91),Z5138,(R (R Z7658 u99 99) u119 119),(R u91 Z548 91)⟩,⟨Z1354,Z5735,Z1354,Z1354⟩,⟨Z2565,Z6776,Z2565,Z2565⟩,⟨Z3441,(R (R Z7139 u71 71) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z723 u80 80),Z5257,(R Z7756 u98 98),(R Z723 u80 80)⟩,⟨Z1531,(R Z5849 u120 120),Z1531,Z1531⟩,⟨Z2765,(R Z6884 u71 71),Z2765,Z2765⟩,⟨Z3663,(R Z7261 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u91 Z967 91),Z5379,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1826,(R Z6114 u71 71),Z1826,Z1826⟩,⟨(R u57 Z2956 57),Z6976,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z3877,(R Z7386 u119 119),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,Z7392,(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z5387,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1838,(R Z6122 u71 71),Z1838,Z1838⟩,⟨(R u121 Z2977 121),Z6981,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5054,(R (R Z7579 u85 85) u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1139,Z5559,Z1139,Z1139⟩,⟨(R u37 Z2278 37),(R (R Z6646 u108 108) u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3266,(R (R Z7059 u71 71) u99 99),Z3266,Z3266⟩⟩,⟨⟨(R u91 Z558 91),Z5154,(R Z7670 u108 108),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),Z5740,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2585,(R Z6796 u98 98),Z2585,Z2585⟩,⟨Z3449,(R (R Z7144 u71 71) u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u16 Z733 16),Z5265,(R (R Z7764 u98 98) u119 119),(R u16 Z733 16)⟩,⟨Z1542,Z5854,Z1542,Z1542⟩,⟨Z2774,(R Z6890 u71 71),Z2774,Z2774⟩,⟨Z3697,(R Z7274 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4928,Z7506,(R u65 Z31 65)⟩,⟨Z1027,Z5417,Z1027,Z1027⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R Z6166 u71 71),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨Z3073,(R (R Z6999 u98 98) u119 119),Z3073,Z3073⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5079,(R (R (R Z7598 u85 85) u99 99) u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R Z5634 u120 120),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨Z2354,Z6725,Z2354,Z2354⟩,⟨Z3289,(R Z7091 u71 71),Z3289,Z3289⟩⟩,⟨⟨Z628,Z5178,(R (R Z7692 u98 98) u111 111),Z628⟩,⟨(R u27 Z1401 27),Z5765,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2648,(R Z6815 u85 85),Z2648,Z2648⟩,⟨Z3522,(R Z7167 u71 71),Z3522,Z3522⟩⟩,⟨⟨(R u16 Z787 16),Z5296,(R (R Z7818 u108 108) u111 111),(R u16 Z787 16)⟩,⟨(R u91 Z1585 91),Z5954,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2827 u39 39),(R Z6908 u99 99),(R Z2827 u39 39),(R Z2827 u39 39)⟩,⟨Z3754,Z7317,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4968,(R (R Z7526 u98 98) u111 111),(R u65 Z67 65)⟩,⟨Z1066,Z5474,Z1066,Z1066⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6410 u85 85) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z3132 121),Z7023,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z455,(R Z5098 u120 120),(R (R Z7626 u85 85) u111 111),Z455⟩,⟨(R u8 Z1221 8),(R Z5689 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2406 u39 39),(R Z6744 u71 71),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3317,(R (R Z7108 u71 71) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z678,Z5197,(R (R Z7716 u108 108) u119 119),Z678⟩,⟨Z1461,Z5793,Z1461,Z1461⟩,⟨Z2664,Z6836,Z2664,Z2664⟩,⟨Z3589,(R Z7215 u85 85),Z3589,Z3589⟩⟩,⟨⟨Z896,Z5328,(R (R Z7846 u111 111) u119 119),Z896⟩,⟨Z1641,(R Z6032 u71 71),Z1641,Z1641⟩,⟨(R u57 Z2916 57),Z6929,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3817,Z7342,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5023,(R Z7557 u111 111),(R u8 Z158 8)⟩,⟨Z1108,(R Z5504 u120 120),Z1108,Z1108⟩,⟨Z2229,(R Z6506 u108 108),Z2229,Z2229⟩,⟨Z3201,(R Z7041 u71 71),Z3201,Z3201⟩⟩,⟨⟨Z504,Z5125,(R Z7646 u98 98),Z504⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5720,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2516 121),(R Z6762 u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3384,(R (R Z7126 u71 71) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z705,Z5242,(R (R Z7735 u98 98) u99 99),Z705⟩,⟨Z1510,Z5820,Z1510,Z1510⟩,⟨(R Z2696 u120 120),(R (R Z6864 u108 108) u111 111),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3635,Z7245,Z3635,Z3635⟩⟩,⟨⟨Z930,Z5360,Z930,Z930⟩,⟨Z1736,Z6086,Z1736,Z1736⟩,⟨(R u121 Z2945 121),(R (R Z6962 u85 85) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3859,(R (R Z7365 u99 99) u111 111),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4087,(R Z7489 u85 85),(R u1 Z10 1)⟩,⟨Z1001,Z5401,Z1001,Z1001⟩,⟨(R u37 Z1876 37),(R (R Z6131 u71 71) u98 98),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2981 121),Z6986,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z261 8),Z5061,(R Z7584 u85 85),(R u8 Z261 8)⟩,⟨(R Z1143 u85 85),Z5579,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z2291 37),(R Z6702 u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3271,(R Z7064 u71 71),Z3271,Z3271⟩⟩,⟨⟨Z580,Z5158,Z7675,Z580⟩,⟨(R u91 Z1381 91),Z5745,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2591 u98 98),(R Z6801 u111 111),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3475,(R (R Z7155 u71 71) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z772 u71 71) u80 80) u111 111),Z5271,(R (R Z7776 u99 99) u108 108),(R (R (R Z772 u71 71) u80 80) u111 111)⟩,⟨Z1553,(R Z5859 u120 120),Z1553,Z1553⟩,⟨Z2797,(R Z6895 u71 71),Z2797,Z2797⟩,⟨Z3726,Z7280,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4941,(R Z7512 u98 98),(R u1 Z38 1)⟩,⟨Z1033,Z5432,Z1033,Z1033⟩,⟨(R u121 Z2093 121),(R Z6206 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3096,(R (R Z7004 u99 99) u111 111),Z3096,Z3096⟩⟩,⟨⟨(R u8 Z365 8),(R Z5084 u120 120),(R (R Z7604 u85 85) u99 99),(R u8 Z365 8)⟩,⟨Z1202,(R Z5648 u120 120),Z1202,Z1202⟩,⟨Z2371,(R Z6729 u119 119),Z2371,Z2371⟩,⟨Z3296,(R (R Z7095 u71 71) u85 85),Z3296,Z3296⟩⟩,⟨⟨Z643,Z5182,(R Z7696 u98 98),Z643⟩,⟨(R u91 Z1422 91),Z5774,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2652,Z6823,Z2652,Z2652⟩,⟨Z3536,(R Z7171 u71 71),Z3536,Z3536⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5302,(R (R (R Z7825 u108 108) u111 111) u119 119),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u91 Z1592 91),Z5974,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2860,Z6913,Z2860,Z2860⟩,⟨Z3776,(R (R Z7322 u85 85) u98 98),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4989,(R (R Z7532 u99 99) u108 108),(R u1 Z90 1)⟩,⟨Z1096,Z5479,Z1096,Z1096⟩,⟨Z2172,(R Z6435 u85 85),Z2172,Z2172⟩,⟨Z3166,(R Z7028 u111 111),Z3166,Z3166⟩⟩,⟨⟨Z482,Z5103,(R Z7631 u85 85),Z482⟩,⟨Z1232,Z5696,Z1232,Z1232⟩,⟨(R u16 Z2439 16),Z6748,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3326,(R (R Z7113 u71 71) u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z683 16),Z5219,(R Z7721 u119 119),(R u16 Z683 16)⟩,⟨Z1483,(R Z5803 u120 120),Z1483,Z1483⟩,⟨Z2670,(R (R Z6841 u98 98) u108 108),Z2670,Z2670⟩,⟨Z3599,Z7227,Z3599,Z3599⟩⟩,⟨⟨Z905,Z5333,Z905,Z905⟩,⟨(R Z1653 u80 80),Z6048,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2932 121),Z6948,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3824,Z7347,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z177,Z5028,Z7563,Z177⟩,⟨Z1112,Z5510,Z1112,Z1112⟩,⟨Z2233,(R Z6554 u98 98),Z2233,Z2233⟩,⟨Z3209,(R (R Z7046 u71 71) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z509,Z5131,(R (R Z7650 u98 98) u119 119),Z509⟩,⟨Z1324,Z5727,Z1324,Z1324⟩,⟨Z2542,Z6768,Z2542,Z2542⟩,⟨Z3395,(R (R Z7131 u71 71) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z715,Z5246,(R (R (R Z7739 u98 98) u99 99) u119 119),Z715⟩,⟨Z1521,Z5837,Z1521,Z1521⟩,⟨(R u37 Z2703 37),(R Z6869 u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3642,(R Z7251 u98 98),Z3642,Z3642⟩⟩,⟨⟨Z934,Z5368,Z934,Z934⟩,⟨(R Z1787 u39 39),(R Z6093 u119 119),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z2949 57),(R Z6967 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3864,(R (R Z7378 u108 108) u111 111),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4685,(R (R Z7494 u85 85) u108 108),(R u1 Z16 1)⟩,⟨Z1011,Z5406,Z1011,Z1011⟩,⟨(R (R u37 Z1888 37) u39 39),(R Z6153 u71 71),(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6990 u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5066,(R (R (R Z7588 u85 85) u98 98) u99 99),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1152,Z5593,Z1152,Z1152⟩,⟨Z2341,Z6715,Z2341,Z2341⟩,⟨Z3275,(R (R Z7082 u71 71) u85 85),Z3275,Z3275⟩⟩,⟨⟨(R Z612 u80 80),Z5163,(R (R Z7680 u111 111) u119 119),(R Z612 u80 80)⟩,⟨(R u91 Z1387 91),Z5750,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2600,(R Z6806 u85 85),Z2600,Z2600⟩,⟨Z3493,(R Z7159 u71 71),Z3493,Z3493⟩⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5279,(R (R (R Z7780 u99 99) u108 108) u119 119),(R (R Z776 u71 71) u111 111)⟩,⟨(R u27 Z1564 27),(R Z5864 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z6899 u71 71) u119 119),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨Z3743,(R Z7290 u119 119),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4950,(R Z7517 u111 111),(R u1 Z42 1)⟩,⟨Z1037,Z5445,Z1037,Z1037⟩,⟨Z2128,Z6248,Z2128,Z2128⟩,⟨(R Z3102 u108 108),(R Z7008 u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z5088,(R (R (R Z7616 u85 85) u108 108) u119 119),(R u1 Z408 1)⟩,⟨Z1208,Z5661,Z1208,Z1208⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z6735 u71 71) u85 85),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3303,(R (R (R Z7100 u71 71) u85 85) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5187 u120 120),(R Z7701 u99 99),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1426 91),Z5780,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2656,(R Z6827 u119 119),Z2656,Z2656⟩,⟨Z3545,(R Z7183 u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z859 65),Z5310,(R (R Z7832 u108 108) u119 119),(R u65 Z859 65)⟩,⟨Z1603,(R Z6002 u108 108),Z1603,Z1603⟩,⟨Z2866,(R Z6919 u85 85),Z2866,Z2866⟩,⟨Z3793,(R Z7333 u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5008 u120 120),(R (R Z7547 u108 108) u111 111),(R u1 Z103 1)⟩,⟨Z1100,Z5492,Z1100,Z1100⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z6468 u108 108),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨Z3174,(R Z7032 u119 119),Z3174,Z3174⟩⟩,⟨⟨Z488,Z5108,(R Z7636 u108 108),Z488⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5703 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u16 Z2448 16),Z6753,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3359,(R Z7117 u71 71),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z687 16),Z5224,(R Z7726 u111 111),(R u16 Z687 16)⟩,⟨(R Z1498 u85 85),Z5809,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2681,(R (R Z6846 u98 98) u119 119),Z2681,Z2681⟩,⟨Z3613,Z7232,Z3613,Z3613⟩⟩,⟨⟨Z911,Z5338,Z911,Z911⟩,⟨(R Z1658 u80 80),Z6060,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2936 121),Z6953,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3830,Z7352,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z187,Z5034,(R (R Z7569 u85 85) u99 99),Z187⟩,⟨Z1121,Z5530,Z1121,Z1121⟩,⟨Z2238,(R (R Z6574 u99 99) u108 108),Z2238,Z2238⟩,⟨Z3233,(R Z7050 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z541 91),Z5135,(R (R Z7655 u99 99) u111 111),(R u91 Z541 91)⟩,⟨Z1331,Z5732,Z1331,Z1331⟩,⟨Z2557,Z6773,Z2557,Z2557⟩,⟨Z3417,(R (R (R Z7135 u71 71) u98 98) u119 119),Z3417,Z3417⟩⟩,⟨⟨(R Z719 u80 80),(R Z5254 u120 120),(R (R Z7751 u98 98) u108 108),(R Z719 u80 80)⟩,⟨Z1527,Z5845,Z1527,Z1527⟩,⟨Z2753,(R (R Z6876 u111 111) u119 119),Z2753,Z2753⟩,⟨Z3649,(R (R Z7255 u98 98) u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u27 Z945 27),Z5376,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1820,(R Z6102 u71 71),Z1820,Z1820⟩,⟨(R u57 Z2953 57),(R Z6972 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3874,(R Z7383 u111 111),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4912,Z7501,(R u65 Z21 65)⟩,⟨Z1021,Z5410,Z1021,Z1021⟩,⟨(R u37 Z1913 37),(R Z6158 u71 71),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6995 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z308 8),Z5072,(R (R Z7593 u85 85) u98 98),(R u8 Z308 8)⟩,⟨Z1172,Z5599,Z1172,Z1172⟩,⟨Z2350,Z6720,Z2350,Z2350⟩,⟨Z3281,(R (R Z7086 u71 71) u99 99),Z3281,Z3281⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5174 u120 120),(R Z7687 u119 119),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1393 91),Z5760,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2642 u119 119),(R (R Z6811 u85 85) u108 108),(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3512,(R (R Z7163 u71 71) u111 111),Z3512,Z3512⟩⟩,⟨⟨(R u16 Z783 16),Z5286,(R Z7791 u99 99),(R u16 Z783 16)⟩,⟨(R u27 Z1571 27),(R Z5869 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2815,(R Z6904 u85 85),Z2815,Z2815⟩,⟨Z3749,(R Z7313 u108 108),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4955,Z7521,(R u65 Z62 65)⟩,⟨Z1041,Z5465,Z1041,Z1041⟩,⟨Z2140,Z6390,Z2140,Z2140⟩,⟨(R u57 Z3111 57),(R Z7019 u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u65 Z437 65),Z5093,(R (R Z7621 u85 85) u119 119),(R u65 Z437 65)⟩,⟨Z1214,(R Z5676 u120 120),Z1214,Z1214⟩,⟨Z2392,(R (R Z6739 u71 71) u99 99),Z2392,Z2392⟩,⟨(R Z3312 u120 120),(R (R Z7104 u71 71) u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u16 Z673 16),Z5191,(R Z7712 u108 108),(R u16 Z673 16)⟩,⟨(R u91 Z1430 91),Z5788,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2660,(R Z6832 u108 108),Z2660,Z2660⟩,⟨Z3568,(R Z7210 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z883,Z5318,(R Z7838 u119 119),Z883⟩,⟨(R u16 Z1626 16),(R Z6021 u119 119),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2881,(R Z6925 u108 108),Z2881,Z2881⟩,⟨Z3811,(R Z7338 u111 111),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z5015,(R Z7552 u111 111),(R (R Z139 u71 71) u99 99)⟩,⟨Z1104,(R Z5499 u120 120),Z1104,Z1104⟩,⟨Z2224,(R Z6486 u119 119),Z2224,Z2224⟩,⟨Z3196,(R Z7036 u119 119),Z3196,Z3196⟩⟩,⟨⟨Z498,Z5113,(R Z7641 u119 119),Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5709,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),Z6758,(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,⟨Z3376,(R Z7122 u71 71),Z3376,Z3376⟩⟩,⟨⟨Z691,Z5234,(R Z7730 u119 119),Z691⟩,⟨Z1505,Z5814,Z1505,Z1505⟩,⟨Z2689,(R Z6852 u99 99),Z2689,Z2689⟩,⟨Z3619,(R Z7236 u119 119),Z3619,Z3619⟩⟩,⟨⟨Z924,Z5354,Z924,Z924⟩,⟨Z1726,(R Z6074 u108 108),Z1726,Z1726⟩,⟨(R u121 Z2941 121),(R Z6957 u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3840,(R Z7358 u98 98),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z191,Z5040,(R Z7575 u85 85),Z191⟩,⟨Z1135,(R Z5538 u120 120),Z1135,Z1135⟩,⟨Z2244,(R Z6630 u108 108),Z2244,Z2244⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R Z7055 u71 71) u85 85),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨(R u91 Z550 91),Z5146,(R Z7659 u99 99),(R u91 Z550 91)⟩,⟨Z1355,Z5736,Z1355,Z1355⟩,⟨Z2568,(R Z6777 u119 119),Z2568,Z2568⟩,⟨Z3443,(R (R (R Z7140 u71 71) u99 99) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z724,Z5259,(R (R Z7757 u98 98) u119 119),Z724⟩,⟨Z1537,Z5850,Z1537,Z1537⟩,⟨Z2766,(R Z6885 u71 71),Z2766,Z2766⟩,⟨Z3665,(R Z7262 u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u91 Z970 91),Z5383,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1827,(R Z6116 u71 71),Z1827,Z1827⟩,⟨(R u121 Z2973 121),(R Z6977 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨Z3879,(R Z7388 u111 111),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R Z7393 u119 119),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z5388,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1863 104),(R Z6125 u71 71),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2978 121),(R Z6982 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5055,(R (R Z7581 u85 85) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1140,(R Z5562 u120 120),Z1140,Z1140⟩,⟨(R u37 Z2281 37),(R (R Z6682 u111 111) u119 119),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3268,(R (R Z7061 u71 71) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z565,Z5155,(R (R Z7671 u108 108) u119 119),Z565⟩,⟨(R u91 Z1378 91),Z5741,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2588 u98 98),(R Z6797 u99 99),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3469,(R (R Z7152 u71 71) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z737,Z5266,(R Z7765 u98 98),Z737⟩,⟨Z1543,Z5855,Z1543,Z1543⟩,⟨Z2776,(R (R Z6891 u71 71) u98 98),Z2776,Z2776⟩,⟨Z3708,(R Z7275 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4930,(R Z7507 u111 111),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1028,Z5422,Z1028,Z1028⟩,⟨(R u57 Z2067 57),Z6178,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3074,(R Z7000 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z359 8),Z5081,(R (R Z7599 u85 85) u99 99),(R u8 Z359 8)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5635,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z2355,(R Z6726 u111 111),Z2355,Z2355⟩,⟨Z3291,(R Z7092 u71 71),Z3291,Z3291⟩⟩,⟨⟨Z639,(R Z5179 u120 120),(R Z7693 u98 98),Z639⟩,⟨(R u27 Z1403 27),Z5766,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2649,Z6818,Z2649,Z2649⟩,⟨Z3524,(R (R Z7168 u71 71) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5299 u120 120),(R Z7819 u108 108),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u91 Z1586 91),(R Z5957 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2829 u39 39),(R Z6910 u108 108),(R Z2829 u39 39),(R Z2829 u39 39)⟩,⟨Z3756,(R Z7318 u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4970,(R Z7527 u98 98),(R u65 Z69 65)⟩,⟨Z1067,Z5476,Z1067,Z1067⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6422 u85 85) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z3138 121),Z7024,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z459,Z5099,(R Z7627 u85 85),Z459⟩,⟨Z1223,Z5691,Z1223,Z1223⟩,⟨(R Z2407 u39 39),(R Z6745 u71 71),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3321,(R (R Z7109 u71 71) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z679,(R Z5204 u120 120),(R Z7717 u108 108),Z679⟩,⟨Z1469,Z5795,Z1469,Z1469⟩,⟨Z2665,(R Z6837 u119 119),Z2665,Z2665⟩,⟨Z3591,(R (R Z7217 u85 85) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z898,Z5329,(R Z7849 u119 119),Z898⟩,⟨Z1643,Z6034,Z1643,Z1643⟩,⟨(R u57 Z2929 57),(R Z6930 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3820,(R Z7343 u98 98),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z165,(R Z5025 u120 120),(R Z7558 u111 111),Z165⟩,⟨Z1109,(R Z5505 u120 120),Z1109,Z1109⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨Z3204,(R Z7042 u71 71),Z3204,Z3204⟩⟩,⟨⟨Z506,Z5127,(R (R Z7647 u98 98) u111 111),Z506⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5721 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2523 121),Z6765,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3386,(R Z7127 u71 71),Z3386,Z3386⟩⟩,⟨⟨Z706,(R Z5243 u120 120),(R (R (R Z7736 u98 98) u99 99) u111 111),Z706⟩,⟨Z1513,Z5822,Z1513,Z1513⟩,⟨Z2697,(R Z6865 u108 108),Z2697,Z2697⟩,⟨Z3637,(R Z7246 u119 119),Z3637,Z3637⟩⟩,⟨⟨Z931,Z5361,Z931,Z931⟩,⟨Z1737,Z6088,Z1737,Z1737⟩,⟨Z2946,(R (R Z6964 u85 85) u108 108),Z2946,Z2946⟩,⟨Z3860,(R Z7366 u99 99),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4507,(R Z7490 u85 85),(R u1 Z11 1)⟩,⟨Z1002,Z5403,Z1002,Z1002⟩,⟨(R u37 Z1882 37),(R (R Z6133 u71 71) u99 99),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2982 121),(R Z6987 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z272,Z5063,(R Z7585 u85 85),Z272⟩,⟨(R Z1145 u85 85),(R Z5582 u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2299,(R Z6704 u119 119),Z2299,Z2299⟩,⟨Z3272,(R Z7065 u71 71),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z583 16),Z5159,(R Z7676 u119 119),(R u16 Z583 16)⟩,⟨(R u91 Z1383 91),(R Z5747 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2592 u98 98),Z6802,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3488,(R (R (R Z7156 u71 71) u108 108) u119 119),Z3488,Z3488⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5272,(R (R (R Z7777 u99 99) u108 108) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u27 Z1554 27),Z5860,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z6896 u71 71) u111 111),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨Z3729,(R Z7281 u119 119),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4943,(R Z7513 u99 99),(R u1 Z39 1)⟩,⟨Z1034,Z5434,Z1034,Z1034⟩,⟨(R u121 Z2106 121),Z6210,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3099 u108 108),(R Z7005 u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z5085,(R (R Z7612 u85 85) u108 108),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1204 8),Z5650,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z6731 u71 71),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3297,(R (R Z7096 u71 71) u85 85),Z3297,Z3297⟩⟩,⟨⟨(R Z665 u69 69),(R Z5183 u120 120),(R (R Z7698 u99 99) u108 108),(R Z665 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5775 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2653,(R Z6824 u111 111),Z2653,Z2653⟩,⟨Z3538,(R (R Z7172 u71 71) u119 119),Z3538,Z3538⟩⟩,⟨⟨(R u16 Z800 16),Z5305,(R Z7827 u108 108),(R u16 Z800 16)⟩,⟨(R u91 Z1596 91),(R Z5978 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2861,Z6914,Z2861,Z2861⟩,⟨Z3780,(R Z7326 u85 85),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4993,(R Z7535 u99 99),(R u1 Z91 1)⟩,⟨Z1097,Z5480,Z1097,Z1097⟩,⟨Z2175,(R Z6438 u85 85),Z2175,Z2175⟩,⟨Z3167,(R (R Z7029 u111 111) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z484,Z5105,(R (R Z7632 u85 85) u119 119),Z484⟩,⟨Z1238,(R Z5698 u120 120),Z1238,Z1238⟩,⟨Z2441,Z6750,Z2441,Z2441⟩,⟨Z3339,(R Z7114 u71 71),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z684 16),Z5221,Z7722,(R u16 Z684 16)⟩,⟨Z1489,Z5804,Z1489,Z1489⟩,⟨Z2673,(R Z6842 u98 98),Z2673,Z2673⟩,⟨Z3601,(R Z7228 u98 98),Z3601,Z3601⟩⟩,⟨⟨Z906,Z5334,Z906,Z906⟩,⟨(R Z1655 u80 80),(R Z6050 u85 85),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2933 121),(R Z6949 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3825,Z7349,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z181,Z5029,(R Z7564 u119 119),Z181⟩,⟨Z1113,Z5515,Z1113,Z1113⟩,⟨Z2235,(R Z6558 u98 98),Z2235,Z2235⟩,⟨Z3210,(R Z7047 u71 71),Z3210,Z3210⟩⟩,⟨⟨Z510,Z5132,(R Z7651 u98 98),Z510⟩,⟨Z1328,(R Z5728 u120 120),Z1328,Z1328⟩,⟨Z2552,(R Z6769 u98 98),Z2552,Z2552⟩,⟨Z3412,(R (R (R Z7132 u71 71) u98 98) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z716,Z5247,(R (R Z7748 u98 98) u108 108),Z716⟩,⟨Z1524,(R Z5839 u120 120),Z1524,Z1524⟩,⟨(R u37 Z2710 37),Z6870,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3644,(R (R Z7252 u98 98) u111 111),Z3644,Z3644⟩⟩,⟨⟨Z935,(R Z5369 u120 120),Z935,Z935⟩,⟨(R Z1788 u39 39),(R Z6094 u119 119),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2950 57),(R Z6968 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3866,(R Z7379 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4687,(R Z7495 u85 85),(R u1 Z17 1)⟩,⟨Z1014,Z5407,Z1014,Z1014⟩,⟨(R u37 Z1910 37),(R Z6154 u71 71),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6991,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5067,(R (R (R Z7590 u85 85) u98 98) u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1158,(R Z5594 u120 120),Z1158,Z1158⟩,⟨Z2342,Z6717,Z2342,Z2342⟩,⟨Z3277,(R Z7083 u71 71),Z3277,Z3277⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5164,(R Z7681 u111 111),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1388 91),Z5751,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2606,(R Z6807 u85 85),Z2606,Z2606⟩,⟨Z3495,(R Z7160 u71 71),Z3495,Z3495⟩⟩,⟨⟨(R u16 Z778 16),(R Z5281 u120 120),(R (R Z7782 u99 99) u111 111),(R u16 Z778 16)⟩,⟨(R u27 Z1565 27),(R Z5865 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z6900 u71 71),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3745,Z7308,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4952,Z7518,(R u1 Z43 1)⟩,⟨Z1038,Z5452,Z1038,Z1038⟩,⟨Z2130,(R Z6266 u108 108),Z2130,Z2130⟩,⟨(R Z3103 u108 108),(R Z7016 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u1 Z411 1),Z5089,(R (R Z7618 u85 85) u111 111),(R u1 Z411 1)⟩,⟨(R u8 Z1209 8),Z5663,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z6736 u71 71),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3306,(R (R Z7101 u71 71) u85 85),Z3306,Z3306⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5188 u120 120),(R Z7702 u99 99),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1427 91),(R Z5783 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2657,Z6828,Z2657,Z2657⟩,⟨Z3563,Z7203,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z866 65),Z5312,(R Z7834 u111 111),(R u65 Z866 65)⟩,⟨Z1606,Z6014,Z1606,Z1606⟩,⟨Z2868,Z6921,Z2868,Z2868⟩,⟨Z3794,(R Z7334 u99 99),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5010,(R Z7548 u108 108),(R u1 Z104 1)⟩,⟨Z1101,Z5493,Z1101,Z1101⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z6474 u111 111),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3176,Z7033,Z3176,Z3176⟩⟩,⟨⟨Z489,Z5109,Z7637,Z489⟩,⟨(R (R Z1252 u72 72) u120 120),Z5705,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u16 Z2451 16),(R Z6754 u98 98),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3372,(R (R Z7118 u71 71) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z688,Z5230,Z7727,Z688⟩,⟨Z1500,(R Z5811 u120 120),Z1500,Z1500⟩,⟨Z2682,(R (R Z6849 u99 99) u108 108),Z2682,Z2682⟩,⟨Z3614,(R Z7233 u111 111),Z3614,Z3614⟩⟩,⟨⟨Z914,Z5339,Z914,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6062 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2938 121),(R Z6954 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3833,(R (R Z7355 u98 98) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5035,(R (R Z7571 u85 85) u108 108),(R Z188 u72 72)⟩,⟨Z1132,Z5532,Z1132,Z1132⟩,⟨Z2239,(R (R Z6576 u99 99) u108 108),Z2239,Z2239⟩,⟨Z3234,(R (R Z7051 u71 71) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z544 91),Z5136,(R Z7656 u99 99),(R u91 Z544 91)⟩,⟨Z1350,Z5733,Z1350,Z1350⟩,⟨Z2560,(R Z6774 u111 111),Z2560,Z2560⟩,⟨Z3418,(R (R Z7136 u71 71) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R Z720 u80 80),Z5255,(R (R (R Z7752 u98 98) u108 108) u119 119),(R Z720 u80 80)⟩,⟨Z1528,(R Z5847 u120 120),Z1528,Z1528⟩,⟨Z2758,Z6878,Z2758,Z2758⟩,⟨Z3651,(R (R Z7258 u99 99) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u27 Z954 27),Z5377,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1821,(R Z6103 u71 71),Z1821,Z1821⟩,⟨(R u57 Z2954 57),(R Z6973 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨Z3875,Z7384,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4914,(R Z7502 u98 98),(R u65 Z22 65)⟩,⟨Z1022,Z5411,Z1022,Z1022⟩,⟨(R u37 Z1914 37),(R Z6160 u71 71),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6996 u98 98) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z326 u39 39),Z5073,(R (R Z7594 u85 85) u98 98),(R Z326 u39 39)⟩,⟨Z1173,(R Z5604 u120 120),Z1173,Z1173⟩,⟨Z2351,(R Z6721 u98 98),Z2351,Z2351⟩,⟨Z3282,(R (R Z7088 u71 71) u108 108),Z3282,Z3282⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5175,(R (R Z7688 u98 98) u99 99),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1395 27),Z5761,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2645 u99 99) u119 119),(R Z6812 u85 85),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,⟨Z3517,(R (R Z7164 u71 71) u111 111),Z3517,Z3517⟩⟩,⟨⟨(R u16 Z784 16),Z5290,(R (R Z7792 u99 99) u119 119),(R u16 Z784 16)⟩,⟨(R u27 Z1572 27),(R Z5870 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2817,Z6905,Z2817,Z2817⟩,⟨Z3750,Z7314,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4957,(R (R Z7522 u98 98) u99 99),(R u65 Z63 65)⟩,⟨Z1044,Z5467,Z1044,Z1044⟩,⟨Z2141,(R Z6393 u119 119),Z2141,Z2141⟩,⟨(R u57 Z3112 57),(R (R Z7020 u108 108) u119 119),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z441 65),Z5095,(R Z7622 u85 85),(R u65 Z441 65)⟩,⟨(R u8 Z1217 8),Z5677,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2401,(R (R Z6741 u71 71) u108 108),Z2401,Z2401⟩,⟨(R Z3314 u120 120),(R (R (R Z7105 u71 71) u85 85) u119 119),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u16 Z674 16),Z5192,(R (R Z7713 u108 108) u111 111),(R u16 Z674 16)⟩,⟨Z1447,Z5789,Z1447,Z1447⟩,⟨Z2661,Z6833,Z2661,Z2661⟩,⟨Z3570,Z7211,Z3570,Z3570⟩⟩,⟨⟨Z885,Z5320,Z7839,Z885⟩,⟨Z1628,(R Z6029 u71 71),Z1628,Z1628⟩,⟨(R Z2884 u40 40),Z6926,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3813,Z7339,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z141,(R Z5017 u120 120),Z7553,Z141⟩,⟨Z1105,Z5500,Z1105,Z1105⟩,⟨Z2225,(R Z6494 u98 98),Z2225,Z2225⟩,⟨Z3198,(R Z7037 u71 71),Z3198,Z3198⟩⟩,⟨⟨Z499,Z5114,Z7642,Z499⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5713 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2488,(R Z6759 u111 111),Z2488,Z2488⟩,⟨Z3378,(R (R Z7123 u71 71) u111 111),Z3378,Z3378⟩⟩,⟨⟨Z702,Z5236,Z7731,Z702⟩,⟨Z1507,Z5815,Z1507,Z1507⟩,⟨Z2693,(R Z6853 u99 99),Z2693,Z2693⟩,⟨Z3620,Z7237,Z3620,Z3620⟩⟩,⟨⟨Z926,Z5357,Z926,Z926⟩,⟨Z1733,Z6078,Z1733,Z1733⟩,⟨(R u121 Z2942 121),(R Z6959 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3841,(R Z7359 u98 98),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5043 u120 120),(R (R Z7576 u85 85) u119 119),(R Z192 u72 72)⟩,⟨Z1136,Z5539,Z1136,Z1136⟩,⟨Z2245,(R (R Z6634 u108 108) u111 111),Z2245,Z2245⟩,⟨(R (R Z3263 u111 111) u119 119),(R Z7056 u71 71),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨(R u91 Z554 91),Z5151,(R Z7667 u108 108),(R u91 Z554 91)⟩,⟨Z1356,Z5737,Z1356,Z1356⟩,⟨Z2571,(R Z6793 u85 85),Z2571,Z2571⟩,⟨Z3445,(R (R Z7141 u71 71) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u16 Z726 16),Z5262,(R Z7758 u98 98),(R u16 Z726 16)⟩,⟨Z1538,Z5851,Z1538,Z1538⟩,⟨Z2768,(R Z6887 u71 71),Z2768,Z2768⟩,⟨Z3666,(R (R Z7263 u99 99) u119 119),Z3666,Z3666⟩⟩,⟨⟨(R u91 Z971 91),Z5384,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1832,(R (R Z6117 u71 71) u85 85),Z1832,Z1832⟩,⟨(R u121 Z2974 121),Z6978,(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨Z3880,(R Z7389 u111 111),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R Z7395 u119 119),(R u1 Z8 1)⟩,⟨(R u91 Z982 91),Z5389,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R Z6129 u71 71) u98 98),(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨(R u121 Z2979 121),(R Z6983 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z5056,(R Z7582 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1141,Z5570,Z1141,Z1141⟩,⟨(R u37 Z2284 37),Z6690,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3269,(R Z7062 u71 71),Z3269,Z3269⟩⟩,⟨⟨(R u16 Z576 16),Z5156,(R Z7672 u108 108),(R u16 Z576 16)⟩,⟨(R u91 Z1379 91),(R Z5743 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2589,(R Z6799 u108 108),Z2589,Z2589⟩,⟨Z3470,(R (R (R Z7153 u71 71) u108 108) u111 111),Z3470,Z3470⟩⟩,⟨⟨Z739,Z5267,(R (R Z7766 u98 98) u119 119),Z739⟩,⟨Z1545,Z5856,Z1545,Z1545⟩,⟨Z2777,(R (R Z6892 u71 71) u99 99),Z2777,Z2777⟩,⟨Z3716,(R (R Z7276 u108 108) u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4934,Z7508,Z35⟩,⟨Z1031,Z5424,Z1031,Z1031⟩,⟨(R u57 Z2076 57),Z6188,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3076,(R (R Z7002 u99 99) u108 108),Z3076,Z3076⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5082,(R (R Z7601 u85 85) u99 99),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z5644,(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨Z2367,Z6727,Z2367,Z2367⟩,⟨Z3293,(R (R Z7093 u71 71) u119 119),Z3293,Z3293⟩⟩,⟨⟨Z640,Z5180,(R Z7694 u98 98),Z640⟩,⟨(R u27 Z1404 27),Z5767,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2650,(R Z6819 u98 98),Z2650,Z2650⟩,⟨Z3525,(R Z7169 u71 71),Z3525,Z3525⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5300,(R Z7820 u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u91 Z1590 91),(R Z5958 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2830 u39 39),Z6911,(R Z2830 u39 39),(R Z2830 u39 39)⟩,⟨Z3757,(R Z7320 u85 85),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,Z4972,(R Z7528 u98 98),Z88⟩,⟨Z1068,(R Z5477 u120 120),Z1068,Z1068⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6433 u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z3144 121),(R Z7025 u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z480,Z5100,(R (R Z7628 u85 85) u119 119),Z480⟩,⟨Z1228,Z5693,Z1228,Z1228⟩,⟨Z2435,(R (R Z6746 u71 71) u119 119),Z2435,Z2435⟩,⟨Z3323,(R (R Z7111 u71 71) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z681,Z5205,Z7719,Z681⟩,⟨Z1470,Z5799,Z1470,Z1470⟩,⟨Z2666,Z6838,Z2666,Z2666⟩,⟨Z3596,(R Z7221 u85 85),Z3596,Z3596⟩⟩,⟨⟨Z901,Z5331,(R Z7852 u119 119),Z901⟩,⟨Z1647,Z6038,Z1647,Z1647⟩,⟨(R u121 Z2930 121),(R Z6946 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3821,(R Z7344 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z175,Z5026,Z7561,Z175⟩,⟨Z1110,Z5507,Z1110,Z1110⟩,⟨Z2231,Z6512,Z2231,Z2231⟩,⟨Z3206,(R (R Z7043 u71 71) u98 98),Z3206,Z3206⟩⟩,⟨⟨Z507,Z5128,(R Z7648 u98 98),Z507⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5723,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2529 121),(R Z6766 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3388,(R (R (R Z7128 u71 71) u98 98) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z707,Z5244,(R (R Z7737 u98 98) u99 99),Z707⟩,⟨Z1518,Z5827,Z1518,Z1518⟩,⟨(R Z2698 u120 120),(R Z6866 u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3639,Z7247,Z3639,Z3639⟩⟩,⟨⟨Z932,Z5364,Z932,Z932⟩,⟨Z1773,Z6090,Z1773,Z1773⟩,⟨(R u57 Z2947 57),(R Z6965 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3861,(R Z7367 u99 99),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4545,(R (R Z7491 u85 85) u98 98),(R u1 Z12 1)⟩,⟨Z1005,(R Z5404 u120 120),Z1005,Z1005⟩,⟨(R u37 Z1883 37),(R (R Z6142 u71 71) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6988,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z290,Z5064,(R (R Z7586 u85 85) u119 119),Z290⟩,⟨Z1148,Z5584,Z1148,Z1148⟩,⟨Z2329,(R Z6713 u71 71),Z2329,Z2329⟩,⟨Z3273,(R (R Z7066 u71 71) u119 119),Z3273,Z3273⟩⟩,⟨⟨Z593,(R Z5161 u120 120),Z7677,Z593⟩,⟨(R u91 Z1384 91),(R Z5748 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2593 u98 98),Z6803,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3489,(R (R Z7157 u71 71) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z774 u71 71) u80 80) u111 111),Z5275,(R (R Z7778 u99 99) u108 108),(R (R (R Z774 u71 71) u80 80) u111 111)⟩,⟨(R u27 Z1558 27),Z5861,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2801 u117 117) u120 120),(R Z6897 u71 71),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,⟨Z3739,(R (R Z7285 u111 111) u119 119),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4946,(R Z7515 u108 108),(R u1 Z40 1)⟩,⟨Z1035,(R Z5439 u120 120),Z1035,Z1035⟩,⟨Z2117,Z6218,Z2117,Z2117⟩,⟨Z3100,(R Z7006 u99 99),Z3100,Z3100⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5086,(R (R Z7614 u85 85) u108 108),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1205,Z5651,Z1205,Z1205⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z6732 u71 71),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3300,(R (R (R Z7097 u71 71) u85 85) u98 98),Z3300,Z3300⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5184,(R Z7699 u99 99),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1424 91),Z5776,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2654,Z6825,Z2654,Z2654⟩,⟨Z3539,(R Z7181 u108 108),Z3539,Z3539⟩⟩,⟨⟨Z830,(R Z5307 u120 120),(R Z7829 u108 108),Z830⟩,⟨(R u91 Z1597 91),(R Z5980 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2863,(R Z6915 u119 119),Z2863,Z2863⟩,⟨Z3786,(R Z7329 u85 85),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5000,(R Z7536 u99 99),(R u1 Z92 1)⟩,⟨Z1098,(R Z5490 u120 120),Z1098,Z1098⟩,⟨Z2193,(R Z6440 u85 85),Z2193,Z2193⟩,⟨Z3172,(R Z7030 u111 111),Z3172,Z3172⟩⟩,⟨⟨Z485,Z5106,(R Z7633 u98 98),Z485⟩,⟨(R Z1248 u72 72),Z5700,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u16 Z2442 16),(R Z6751 u85 85),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3341,(R Z7115 u71 71),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z685 16),Z5222,(R Z7724 u111 111),(R u16 Z685 16)⟩,⟨(R Z1494 u85 85),(R Z5807 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2675,(R Z6844 u98 98),Z2675,Z2675⟩,⟨Z3602,(R Z7229 u99 99),Z3602,Z3602⟩⟩,⟨⟨Z908,(R Z5336 u120 120),Z908,Z908⟩,⟨(R Z1656 u80 80),Z6056,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2934 121),(R Z6950 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3828,Z7350,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z182,(R Z5032 u120 120),(R Z7567 u85 85),Z182⟩,⟨Z1114,(R Z5517 u120 120),Z1114,Z1114⟩,⟨Z2236,(R (R Z6561 u98 98) u119 119),Z2236,Z2236⟩,⟨Z3211,(R (R Z7048 u71 71) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z511,Z5133,(R (R Z7653 u99 99) u108 108),Z511⟩,⟨Z1329,Z5730,Z1329,Z1329⟩,⟨Z2553,(R Z6770 u99 99),Z2553,Z2553⟩,⟨Z3413,(R (R Z7133 u71 71) u98 98),Z3413,Z3413⟩⟩,⟨⟨Z717,Z5251,(R (R (R Z7749 u98 98) u108 108) u111 111),Z717⟩,⟨Z1525,Z5841,Z1525,Z1525⟩,⟨(R u37 Z2716 37),Z6871,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3645,(R Z7253 u98 98),Z3645,Z3645⟩⟩,⟨⟨Z936,Z5371,Z936,Z936⟩,⟨(R Z1791 u39 39),Z6098,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 Z2951 57),(R (R Z6969 u85 85) u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3868,(R Z7380 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4904,(R Z7498 u85 85),(R u1 Z18 1)⟩,⟨Z1015,(R Z5408 u120 120),Z1015,Z1015⟩,⟨(R u37 Z1911 37),(R Z6155 u71 71),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6992 u98 98) u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5069 u120 120),(R (R Z7591 u85 85) u98 98),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1164,Z5596,Z1164,Z1164⟩,⟨Z2345,(R Z6718 u85 85),Z2345,Z2345⟩,⟨Z3278,(R Z7084 u71 71),Z3278,Z3278⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5165,(R Z7683 u119 119),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1390 91),Z5752,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2616,(R (R Z6808 u85 85) u98 98),Z2616,Z2616⟩,⟨Z3508,(R (R Z7161 u71 71) u119 119),Z3508,Z3508⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5282,(R Z7783 u99 99),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u27 Z1566 27),Z5866,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2811,Z6901,Z2811,Z2811⟩,⟨Z3746,Z7309,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4953,Z7519,(R u1 Z44 1)⟩,⟨Z1039,Z5454,Z1039,Z1039⟩,⟨Z2132,(R Z6362 u98 98),Z2132,Z2132⟩,⟨Z3105,(R (R Z7017 u108 108) u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z417 1),Z5090,(R Z7619 u85 85),(R u1 Z417 1)⟩,⟨(R u8 Z1211 8),Z5670,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2388,(R Z6737 u71 71),Z2388,Z2388⟩,⟨Z3309,(R (R (R Z7102 u71 71) u85 85) u111 111),Z3309,Z3309⟩⟩,⟨⟨Z671,(R Z5189 u120 120),(R (R Z7703 u99 99) u119 119),Z671⟩,⟨(R u91 Z1428 91),(R Z5784 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2658,(R Z6829 u98 98),Z2658,Z2658⟩,⟨Z3564,Z7204,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z872 65),Z5313,(R (R Z7835 u111 111) u119 119),(R u65 Z872 65)⟩,⟨(R u16 Z1620 16),Z6016,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2872,(R Z6922 u98 98),Z2872,Z2872⟩,⟨Z3799,(R Z7336 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5011,(R Z7549 u108 108),(R u65 Z116 65)⟩,⟨Z1102,Z5494,Z1102,Z1102⟩,⟨(R (R Z2220 u99 99) u108 108),Z6480,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3178,(R Z7034 u119 119),Z3178,Z3178⟩⟩,⟨⟨Z496,(R Z5111 u120 120),(R Z7638 u111 111),Z496⟩,⟨(R (R Z1253 u72 72) u120 120),Z5707,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u16 Z2454 16),(R Z6755 u99 99),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3373,(R (R Z7119 u71 71) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z689,(R Z5231 u120 120),(R Z7728 u119 119),Z689⟩,⟨Z1501,(R Z5812 u120 120),Z1501,Z1501⟩,⟨Z2687,(R Z6850 u99 99),Z2687,Z2687⟩,⟨Z3615,Z7234,Z3615,Z3615⟩⟩,⟨⟨Z918,Z5341,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6064 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2939 121),Z6955,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3835,(R Z7356 u98 98),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5037,(R Z7572 u85 85),(R Z189 u72 72)⟩,⟨Z1133,Z5534,Z1133,Z1133⟩,⟨Z2242,(R Z6586 u99 99),Z2242,Z2242⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7052 u71 71),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R u91 Z546 91),Z5137,(R Z7657 u99 99),(R u91 Z546 91)⟩,⟨Z1353,(R Z5734 u120 120),Z1353,Z1353⟩,⟨Z2563,Z6775,Z2563,Z2563⟩,⟨Z3420,(R (R (R Z7138 u71 71) u99 99) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R Z721 u80 80),Z5256,(R Z7755 u98 98),(R Z721 u80 80)⟩,⟨Z1530,(R Z5848 u120 120),Z1530,Z1530⟩,⟨Z2764,(R Z6881 u119 119),Z2764,Z2764⟩,⟨Z3661,(R Z7259 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u91 Z964 91),(R Z5378 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1822,(R Z6113 u71 71),Z1822,Z1822⟩,⟨(R u57 Z2955 57),(R Z6975 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z3876,Z7385,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4917 u120 120),(R Z7503 u99 99),(R u65 Z25 65)⟩,⟨Z1025,(R Z5412 u120 120),Z1025,Z1025⟩,⟨(R u37 Z1915 37),(R (R Z6161 u71 71) u119 119),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z3052,(R Z6997 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u8 Z354 8),Z5074,(R (R (R Z7595 u85 85) u98 98) u119 119),(R u8 Z354 8)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5606,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2352,(R Z6722 u99 99),Z2352,Z2352⟩,⟨Z3283,(R Z7089 u71 71),Z3283,Z3283⟩⟩,⟨⟨Z618,Z5176,(R (R Z7690 u98 98) u108 108),Z618⟩,⟨(R u27 Z1396 27),Z5763,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2646 u99 99) u119 119),(R (R Z6813 u85 85) u111 111),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3519,(R (R (R Z7165 u71 71) u111 111) u119 119),Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5292,(R Z7793 u99 99),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u91 Z1580 91),(R Z5871 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2821,Z6906,Z2821,Z2821⟩,⟨Z3752,(R Z7315 u111 111),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4958,(R (R Z7524 u98 98) u108 108),(R u65 Z64 65)⟩,⟨Z1063,(R Z5469 u120 120),Z1063,Z1063⟩,⟨Z2150,(R Z6394 u119 119),Z2150,Z2150⟩,⟨(R u57 Z3116 57),(R Z7021 u108 108),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5096,(R (R Z7623 u85 85) u111 111),(R u65 Z443 65)⟩,⟨(R u8 Z1218 8),Z5678,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2403 u39 39),(R Z6742 u71 71),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R Z3315 u120 120),(R (R Z7106 u71 71) u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u16 Z675 16),Z5194,(R Z7714 u108 108),(R u16 Z675 16)⟩,⟨Z1455,Z5790,Z1455,Z1455⟩,⟨Z2662,(R Z6834 u111 111),Z2662,Z2662⟩,⟨Z3572,Z7212,Z3572,Z3572⟩⟩,⟨⟨Z887,Z5322,(R Z7840 u119 119),Z887⟩,⟨Z1634,(R Z6030 u71 71),Z1634,Z1634⟩,⟨(R Z2885 u40 40),(R Z6927 u111 111),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3814,Z7340,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5021,Z7554,(R u8 Z147 8)⟩,⟨Z1106,Z5501,Z1106,Z1106⟩,⟨Z2226,(R Z6498 u99 99),Z2226,Z2226⟩,⟨Z3199,(R Z7039 u71 71),Z3199,Z3199⟩⟩,⟨⟨Z500,Z5115,(R (R Z7643 u98 98) u99 99),Z500⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5715,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2490 57),Z6760,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3380,(R Z7124 u71 71),Z3380,Z3380⟩⟩,⟨⟨Z703,Z5240,(R Z7732 u119 119),Z703⟩,⟨Z1508,Z5816,Z1508,Z1508⟩,⟨(R Z2694 u120 120),(R (R Z6854 u99 99) u119 119),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3632,(R Z7241 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z927,Z5358,Z927,Z927⟩,⟨Z1734,Z6080,Z1734,Z1734⟩,⟨(R u121 Z2943 121),(R Z6960 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3854,(R (R Z7360 u98 98) u119 119),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5051 u120 120),(R Z7577 u85 85),(R Z193 u72 72)⟩,⟨Z1137,(R Z5555 u120 120),Z1137,Z1137⟩,⟨Z2248,(R Z6638 u108 108),Z2248,Z2248⟩,⟨Z3264,(R Z7057 u71 71),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z555 91),Z5152,(R (R Z7668 u108 108) u111 111),(R u91 Z555 91)⟩,⟨Z1357,Z5738,Z1357,Z1357⟩,⟨Z2580,Z6794,Z2580,Z2580⟩,⟨Z3446,(R (R Z7142 u71 71) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z728 16),Z5263,(R (R Z7759 u98 98) u111 111),(R u16 Z728 16)⟩,⟨Z1539,Z5852,Z1539,Z1539⟩,⟨Z2770,(R (R Z6888 u71 71) u85 85),Z2770,Z2770⟩,⟨Z3668,(R Z7272 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u91 Z973 91),Z5385,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1833,(R (R Z6118 u71 71) u85 85),Z1833,Z1833⟩,⟨(R u121 Z2975 121),Z6979,(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨Z3881,(R (R Z7390 u111 111) u119 119),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25984 ok25984)
