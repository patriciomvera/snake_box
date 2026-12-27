import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 136354877866086) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925315) (lf 8191020979543525720078) (lf 1925315) (lf 1925315)) (node (lf 131407344877742) (lf 127558247841886) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 8486529178191163850776) (lf 131403519221903) (lf 131403519221903)) (node (lf 2056411) (lf 8560081965106489327636) (lf 2056411) (lf 2056411)) (lf 16443547861)) (node (node (lf 101715631349897) (lf 1116999922454822970) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 9150548947436481200212) (lf 2023609) (lf 2023609)) (node (lf 123710025212065) (lf 9445732852826087604256) (lf 123710025212065) (lf 123710025212065)) (lf 141304358985951)) (node (node (lf 123708011454623) (lf 98966515908636) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 6051198663690790535176) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755017) (lf 120958090969136) (lf 66527500755017) (lf 66527500755017)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 8486258962213521129496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14430150867) (lf 7674638246268285353998) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 1071971067906162768) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 1035935126880305176) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 900805694897848348) (lf 62125695688745) (lf 62125695688745)) (node (lf 1135030266232520916) (lf 8117459186528457113620) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 113643749955258445950812216)) (node (node (lf 119859250970770) (lf 963886881576763476) (lf 119859250970770) (lf 119859250970770)) (node (lf 8120705081) (lf 12013699092) (lf 8120705081) (lf 8120705081)) (node (lf 15369789603) (lf 108862657576996) (lf 15369789603) (lf 15369789603)) (lf 70927023808577)) (node (node (lf 15235080355) (lf 109962437656616) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228420168508112928) (lf 738665111585325064) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 136904835915945) (lf 1062946276331159600) (lf 136904835915945) (lf 136904835915945)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 783709905562746904) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 8560181040999756775438) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 9445732885811436437596) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 1116999921246863400) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544936) (lf 900812291967615016) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025162911) (lf 9445804903823055896596) (lf 123710025162911) (lf 123710025162911)) (lf 16980599003)) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025091634) (lf 16577593424) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081079461) (lf 1153011673150980132) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002305)) (node (node (lf 95119098552453) (lf 102266661453876) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687899719) (lf 74772696760328) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 990900775847247932) (lf 16846282987) (lf 16846282987)) (lf 3375413))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 9371810764144247308312) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882073) (lf 90169885884436) (lf 66526426882073) (lf 66526426882073)) (lf 8389599349)) (node (node (lf 10671546515) (lf 1116999921649516590) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 900818889037381684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 70925010329681) (lf 127554087092256) (lf 70925010329681) (lf 70925010329681)) (lf 139105067180253)) (node (node (lf 35736342749213) (lf 92369177608216) (lf 35736342749213) (lf 35736342749213)) (node (lf 95507501207548606221221916) (lf 1112510067527876678) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108608413863) (lf 129753781469226) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 11745419399) (lf 136352327729216) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 8191291192222633558024) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371817700) (lf 122059750096976) (lf 138554371817700) (lf 138554371817700)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3195229) (lf 286727) (lf 286727)) (node (lf 97318121808009) (lf 139654620758136) (lf 97318121808009) (lf 97318121808009)) (node (lf 893009) (lf 90169483231246) (lf 893009) (lf 893009)) (node (lf 62129856946281) (lf 129757942218856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911367) (lf 15302418532) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746027) (lf 6641584557038233780252) (lf 131404458746027) (lf 131404458746027)) (node (lf 6241820701) (lf 81369766526996) (lf 6241820701) (lf 6241820701)) (lf 991351)) (node (node (lf 828746454143238280) (lf 954870336271843392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564839) (lf 1035953266137808996) (lf 1564839) (lf 1564839)) (node (lf 141302345474257) (lf 765702102512386084) (lf 141302345474257) (lf 141302345474257)) (lf 141304358756543)) (node (node (lf 123708011454617) (lf 125354795368476) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 8117233999950018412552) (lf 17114325151) (lf 17114325151)) (node (lf 62129454227497) (lf 130853695766576) (lf 62129454227497) (lf 62129454227497)) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 1342104577746755618) (lf 6641602569237720039448) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 8043744303020015894674) (lf 108861181181966) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084153425) (lf 8781713142954398154832) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 29139004497941) (lf 1116999920441557020) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 6420241649148895789096) (lf 62126769446957) (lf 62126769446957)) (node (lf 1135030266232471708) (lf 8560226080294565445652) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141303956185273)) (node (node (lf 51131384602653) (lf 1117009268907638868) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 12013830180) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 122056797306916) (lf 1876069) (lf 1876069)) (lf 70926889590897)) (node (node (lf 55528894308389) (lf 136350717116456) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 93467615510536) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474212521) (lf 8781650074967428808752) (lf 128108474212521) (lf 128108474212521)) (lf 3457321))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 810731503327019032) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553951430) (lf 990869989521817614) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 900827139401121836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105564995944616) (lf 8486529186987256873000) (lf 105564995944616) (lf 105564995944616)) (node (lf 1144037465621479638) (lf 792721501253402656) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17114816699)) (node (node (lf 12819112095) (lf 1135032463510175844) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026805) (lf 16577691740) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260004) (lf 7674638261661448142890) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751841)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 114358336749576) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234498218) (lf 1044956066809086012) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506485))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 9298059816646293913624) (lf 1433647) (lf 1433647)) (node (lf 48933972287513) (lf 8707601874500905631764) (lf 48933972287513) (lf 48933972287513)) (lf 8389566565)) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319140) (lf 9298185932829023305780) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 70925010313305) (lf 7674737335355692335136) (lf 70925010313305) (lf 70925010313305)) (lf 139104664527069)) (node (node (lf 53330676293661) (lf 105563317338136) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 1071984266676387944) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266394278) (lf 1044928579018358826) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211529)) (node (node (lf 1384489) (lf 125357748158536) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 999873890375893000) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 140751448047696) (lf 1957999) (lf 1957999)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 101716705222793) (lf 6641530511643681980440) (lf 101716705222793) (lf 101716705222793)) (node (lf 62128917192777) (lf 765690006005432334) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202601) (lf 140753327095916) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 95668115988614) (lf 16913031292) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010555477762724118670) (lf 774704905331245084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 139103322218715) (lf 9932832788) (lf 139103322218715) (lf 139103322218715)) (lf 2040055)) (node (node (lf 12550660253) (lf 1035935129564659776) (lf 12550660253) (lf 12550660253)) (node (lf 2023591) (lf 1144040757645934694) (lf 2023591) (lf 2023591)) (node (lf 1153045214564942032) (lf 792723700276658212) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445881518900173848766)) (node (node (lf 1008911880453079196) (lf 105563719991326) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738221944865) (lf 87970057289736) (lf 35738221944865) (lf 35738221944865)) (node (lf 66528037642313) (lf 8117459201921619902512) (lf 66528037642313) (lf 66528037642313)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 7895981166252251250712) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544308438262711230546) (lf 122055320911886) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 111225898279995991999184976) (lf 1153042459476590680) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83418980732527781374738436) (lf 878297596123529256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126824) (lf 9150359772062875484200) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 69825364418591) (lf 1062930883168370708) (lf 69825364418591) (lf 69825364418591)) (lf 1121531563521933496)) (node (node (lf 14832378013) (lf 1035945575126450262) (lf 14832378013) (lf 14832378013)) (node (lf 12953526425) (lf 12013928496) (lf 12953526425) (lf 12953526425)) (node (lf 13134568226422340206628) (lf 140748495257636) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 70926889525313)) (node (node (lf 88255274378863047984037892) (lf 109962706092076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 96766150443016) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1049465172316979368) (lf 13959299132) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 837753101091291160) (lf 59927477755949) (lf 59927477755949)) (node (lf 9076798001593970114710) (lf 6493974571253223391252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056419)) (node (node (lf 7822230220957885309060) (lf 1116999921515298860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 1035920280788975656) (lf 1482931) (lf 1482931)) (node (lf 1144036915530088606) (lf 87966836293664) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 2072701)) (node (node (lf 122606352326799) (lf 1135033563021803622) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860085) (lf 16577790056) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029808365639) (lf 891806189405831210) (lf 61029808365639) (lf 61029808365639)) (lf 1157564759124410592)) (node (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 127552476479496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930605) (lf 120959567364166) (lf 68727060930605) (lf 68727060930605)) (lf 3195197))) (node (node (node (lf 900812294652502150) (lf 13087506460) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61027123585067) (lf 9150539907251877609496) (lf 61027123585067) (lf 61027123585067)) (node (lf 14967087323) (lf 7305676346494193844244) (lf 14967087323) (lf 14967087323)) (lf 7852564533)) (node (node (lf 48930482233365) (lf 1035935128759353396) (lf 48930482233365) (lf 48930482233365)) (node (lf 466983) (lf 1116998268758130752) (lf 466983) (lf 466983)) (node (lf 70925010313249) (lf 1044923081460219936) (lf 70925010313249) (lf 70925010313249)) (lf 1139548161054703836)) (node (node (lf 87046201075363972919820312) (lf 123155503644696) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341791) (lf 6272532570977943535624) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 8560280135584721895466) (lf 1908841) (lf 1908841)) (lf 3326217)) (node (node (lf 57727112224777) (lf 136353669906516) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1152996279988191240) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291503) (lf 15838576728) (lf 69826438291503) (lf 69826438291503)) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 702645112269930520) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712328) (lf 8191120058735328051214) (lf 1712328) (lf 1712328)) (node (lf 70926084202545) (lf 1071965570348023878) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1220755) (lf 878307490654584856) (lf 1220755) (lf 1220755)) (node (lf 8781505959783715618958) (lf 7084360458003596869660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103322218709) (lf 129752305074196) (lf 139103322218709) (lf 139103322218709)) (lf 2039929)) (node (node (lf 102265185861778) (lf 1144021520621748288) (lf 102265185861778) (lf 102265185861778)) (node (lf 3825639449) (lf 12013600776) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564843680) (lf 11006345252) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70927023841393)) (node (node (lf 2885984291) (lf 95668786282536) (lf 2885984291) (lf 2885984291)) (node (lf 70922862469153) (lf 6493992579054663139336) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835916005) (lf 8781587024572645507120) (lf 136904835916005) (lf 136904835916005)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 1053944579064430763) (lf 9150359763266782461976) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120960574963860) (lf 140747018862606) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007733) (lf 1062977062656868440) (lf 1007733) (lf 1007733))) (node (node (lf 99516339626131) (lf 954870334661230632) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 8265006128515753967656) (lf 97318524526761) (lf 97318524526761)) (node (lf 12913288357932668993566) (lf 8707854076080038838292) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 8389615675)) (node (node (lf 10805813397) (lf 1026943873429831776) (lf 10805813397) (lf 10805813397)) (node (lf 16711622809) (lf 2023484) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681061) (lf 990882084149723172) (lf 130307497681061) (lf 130307497681061)) (lf 70926620958785)) (node (node (lf 95119098552483) (lf 105564793733166) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630403) (lf 8707655911099364409352) (lf 1630403) (lf 1630403)) (node (lf 15906726115) (lf 15570108476) (lf 15906726115) (lf 15906726115)) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234469) (lf 8412580072309605793816) (lf 11611234469) (lf 11611234469)) (node (lf 48934106603545) (lf 8560009907512451268628) (lf 48934106603545) (lf 48934106603545)) (lf 1859763)) (node (node (lf 10268893331) (lf 878307492130979886) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 53332690051105) (lf 114359947362336) (lf 53332690051105) (lf 53332690051105)) (lf 68726792364093)) (node (node (lf 122606218043535) (lf 1135043458626453624) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 16577822828) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777123) (lf 11409227818) (lf 131407277777123) (lf 131407277777123)) (lf 1157563659344150720)) (node (node (lf 11745435815) (lf 123158187999296) (lf 11745435815) (lf 11745435815)) (node (lf 48933703852103) (lf 7674737322161552801800) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127639781) (lf 130855172161606) (lf 139104127639781) (lf 139104127639781)) (lf 3408193))) (node (node (node (lf 1278084) (lf 13087653934) (lf 1278084) (lf 1278084)) (node (lf 97318524477583) (lf 9298122867041077215256) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967070931) (lf 7305703368091958116372) (lf 14967070931) (lf 14967070931)) (lf 16712114357)) (node (node (lf 84628054252196339615170568) (lf 1144021519816441908) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515699) (lf 1026930673720262728) (lf 1515699) (lf 1515699)) (node (lf 70925010214945) (lf 8191345248612301635616) (lf 70925010214945) (lf 70925010214945)) (lf 115457138711704186634747966)) (node (node (lf 88521357631641) (lf 136349643374616) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 639585919782993928) (lf 12953575599) (lf 12953575599)) (node (lf 57731273498665) (lf 11811651632) (lf 57731273498665) (lf 57731273498665)) (lf 3260687)) (node (node (lf 89464347826474012186542088) (lf 125359358771296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1044949476249747592) (lf 8781695088973470040072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411994799) (lf 127558113624156) (lf 131407411994799) (lf 131407411994799)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 128104984289447) (lf 16643981424) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 87970459942926) (lf 1925339) (lf 1925339)) (node (lf 139654017663150) (lf 129757271130206) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 148436083138566) (lf 14228676692) (lf 148436083138566) (lf 148436083138566)) (node (lf 96218744414351) (lf 1026904285441196056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810525) (lf 8781442893991406600212) (lf 1810525) (lf 1810525)) (lf 16443547829)) (node (node (lf 6789122479188201341064) (lf 1135014320964337722) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 9150593983432754987092) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 8781713116566119088160) (lf 141302345490641) (lf 141302345490641)) (lf 141304358985919)) (node (node (lf 106113677893785) (lf 105563585773596) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 81372987424776) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 122057602613296) (lf 66527500754985) (lf 66527500754985)) (lf 3227925))) (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 756688307798474776) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 9529950222) (lf 14698586323) (lf 14698586323)) (node (lf 70926084186193) (lf 8191345275000580702288) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 29138736029715) (lf 107212585173016) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 9298113862040845713436) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008927827197329564) (lf 8191246162823429537812) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 113643491687329514818043960)) (node (node (lf 1286173) (lf 1008922877850550356) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 12013797408) (lf 8120639529) (lf 8120639529)) (node (lf 15772475619) (lf 114360215797796) (lf 15772475619) (lf 15772475619)) (lf 70927023743073)) (node (node (lf 15235113123) (lf 123156577386536) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 8117306057544056471560) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608430249) (lf 1071953475720118320) (lf 128108608430249) (lf 128108608430249)) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3441009) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350187) (lf 7379508360984463310872) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232775721031) (lf 936826793724870670) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 9445777921807710224476) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 1135014319756378152) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318457409704) (lf 9298059825442386935848) (lf 97318457409704) (lf 97318457409704)) (node (lf 140202833862815) (lf 90170691190816) (lf 140202833862815) (lf 140202833862815)) (lf 16980598971)) (node (node (lf 52229017165839) (lf 1035953271707844708) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325099) (lf 1466456) (lf 12819325099) (lf 12819325099)) (node (lf 1099008067021611234) (lf 8707863092075386617892) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358969569)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468229559387750471) (lf 990866690986704904) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040943787) (lf 1044943972181000252) (lf 16040943787) (lf 16040943787)) (lf 3391797))) (node (node (node (lf 9740205152083657170950) (lf 3473789) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906250925) (lf 7822320290746845429784) (lf 15906250925) (lf 15906250925)) (node (lf 66526963769429) (lf 7674584206371291693076) (lf 66526963769429) (lf 66526963769429)) (lf 8121131109)) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 14429642899) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 954862084565925940) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332689952801) (lf 129753110380576) (lf 53332689952801) (lf 53332689952801)) (lf 141304224719085)) (node (node (lf 35736342749209) (lf 94568200896536) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 1062963873282097232) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 131407143526599) (lf 130853293113386) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 15503581351) (lf 138551351017536) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 8560226073697495678984) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 127557308317776) (lf 130307833233580) (lf 130307833233580)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3244381) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 139654889193596) (lf 128104984289445) (lf 128104984289445)) (node (lf 893021) (lf 7305649321597894688782) (lf 893021) (lf 893021)) (node (lf 70926084202605) (lf 130857453863016) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10604372102) (lf 15436636262) (lf 10604372102) (lf 10604372102)) (node (lf 131403384971407) (lf 8264898035527627112476) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718556701) (lf 1044916484390223892) (lf 68725718556701) (lf 68725718556701)) (lf 1040503)) (node (node (lf 828750302635278472) (lf 963877535526600768) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564823) (lf 9150621013826612281444) (lf 1564823) (lf 1564823)) (node (lf 123709890896033) (lf 96768029491236) (lf 123709890896033) (lf 123709890896033)) (lf 9445881521099734106334)) (node (node (lf 864779649745649816) (lf 10469900316) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 8707529810309797806088) (lf 1581121) (lf 1581121)) (node (lf 66527500738633) (lf 140749300564016) (lf 66527500738633) (lf 66527500738633)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 1342104577880973346) (lf 6862963498122637312024) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1744981) (lf 114358739402766) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 999920069864292440) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 46732801155093) (lf 878307491057238046) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 6641602578033813061672) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826911) (lf 990873288056700948) (lf 1826911) (lf 1826911)) (lf 1153058410315284712)) (node (node (lf 51131384569877) (lf 1135023667417153620) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416622745) (lf 16577232932) (lf 12416622745) (lf 12416622745)) (node (lf 59930430971941) (lf 127554355527716) (lf 59930430971941) (lf 59930430971941)) (lf 70926889590881)) (node (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 7674611221371986198536) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835670185) (lf 8707908134668730171440) (lf 136904835670185) (lf 136904835670185)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 9150395792063801491480) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553951382) (lf 1062927584633487374) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023651)) (node (node (lf 7822230220957885309074) (lf 1008913530458210348) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 1026913081534218280) (lf 434227) (lf 434227)) (node (lf 1008928926708973726) (lf 8560081971703559094304) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 16846250171)) (node (node (lf 14966595743) (lf 1144039662764933220) (lf 14966595743) (lf 14966595743)) (node (lf 35738222026797) (lf 14899634270) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008067021611172) (lf 792726998811541546) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224751809)) (node (node (lf 6641602578041397330052) (lf 12080513076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 9127526408) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 1071984262045827132) (lf 1941613) (lf 1941613)) (lf 3522869))) (node (node (node (lf 756688309476966532) (lf 3441023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189349391) (lf 7896161310237346398232) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426865689) (lf 8781388850795878055956) (lf 66526426865689) (lf 66526426865689)) (lf 8389566549)) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098979476296319124) (lf 900825486107148352) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555800609) (lf 8117504229121800667168) (lf 53332555800609) (lf 53332555800609)) (lf 1153060609606975724)) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 1112519965414375528) (lf 4362592287) (lf 4362592287)) (node (lf 9076843046387410583718) (lf 1062942977796276266) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227913)) (node (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 1044909887320686600) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574823) (lf 14764703832) (lf 69826572574823) (lf 69826572574823)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 128105521225897) (lf 7084252369413516525592) (lf 128105521225897) (lf 128105521225897)) (node (lf 1513271053890756680) (lf 93468018163726) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856913489) (lf 140753461313646) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 6641611578635998052380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709890977949) (lf 120956211920916) (lf 123709890977949) (lf 123709890977949)) (lf 2089207)) (node (node (lf 14698143901) (lf 107215269527616) (lf 14698143901) (lf 14698143901)) (node (lf 9076653869361316282518) (lf 1135043453861691504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1013431976714698912) (lf 8117360116132747804708) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9408965512754617893054)) (node (node (lf 1008911880453079192) (lf 117658348077086) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567473) (lf 8560009900915381501960) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642281) (lf 936845485422542896) (lf 66528037642281) (lf 66528037642281)) (lf 3277089))) (node (node (node (lf 1220741) (lf 3342697) (lf 1220741) (lf 1220741)) (node (lf 129205167038635) (lf 8264916047727113371672) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510330785941) (lf 127552879132686) (lf 121510330785941) (lf 121510330785941)) (node (lf 111225898279995991999184944) (lf 1062971565098647640) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 83418980840616371656237074) (lf 878300894658461736) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124835161333678124) (lf 8264952085320225423400) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1576329145255452758) (lf 1071938082557329428) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 1153058410315186360)) (node (node (lf 1286293) (lf 117660831318102) (lf 1286293) (lf 1286293)) (node (lf 16711688377) (lf 16577331248) (lf 16711688377) (lf 16711688377)) (node (lf 13134604257418583777316) (lf 7674737337554715590692) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 70926889394241)) (node (node (lf 88255274414891845003001860) (lf 125355869110316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231053472) (lf 7674638242969750470664) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117020816129196200) (lf 720956) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 9150422813661565763608) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332287348821) (lf 720657308266528788) (lf 53332287348821) (lf 53332287348821)) (lf 2056403)) (node (node (lf 2080579607) (lf 1135014320024813612) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 9150620980841263448104) (lf 1532083) (lf 1532083)) (node (lf 1843297) (lf 999887084515196960) (lf 1843297) (lf 1843297)) (lf 70926889492573)) (node (node (lf 10671546511) (lf 136352529055856) (lf 10671546511) (lf 10671546511)) (node (lf 68723570860077) (lf 15838576691) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029808136231) (lf 93464394432554) (lf 61029808136231) (lf 61029808136231)) (lf 1157564759124410560)) (node (node (lf 3154452519) (lf 138550948364346) (lf 3154452519) (lf 3154452519)) (node (lf 8486466154191170060422) (lf 129751499767816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 122059079008326) (lf 8389501029) (lf 8389501029)) (lf 3277117))) (node (node (node (lf 900812294652502148) (lf 13087522846) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049810447) (lf 9298113859841822457880) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832853203) (lf 765693306419363860) (lf 14832853203) (lf 14832853203)) (lf 16980582645)) (node (node (lf 48929945329673) (lf 107214464221236) (lf 48929945329673) (lf 48929945329673)) (node (lf 516135) (lf 9298276011418640646208) (lf 516135) (lf 516135)) (node (lf 70925010280529) (lf 1062937480238137376) (lf 70925010280529) (lf 70925010280529)) (lf 1153060609204256988)) (node (node (lf 10625756967207516225564) (lf 125354526933016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 78074452492296) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 8781650071668893925418) (lf 62129454243941) (lf 62129454243941)) (lf 3162383)) (node (node (lf 57727649128457) (lf 138552693194836) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 8560280116893024223240) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648379043718676526) (lf 15972810840) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 9150287705672744402968) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1835217) (lf 8560054940210190172174) (lf 1835217) (lf 1835217)) (node (lf 62129856716849) (lf 8560280150977884684358) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 7379508363183486566428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890928797) (lf 130851816718356) (lf 123709890928797) (lf 123709890928797)) (lf 70926621024345)) (node (node (lf 119857371906194) (lf 109964249923656) (lf 119857371906194) (lf 119857371906194)) (node (lf 8120639541) (lf 16577003528) (lf 8120639541) (lf 8120639541)) (node (lf 1153045214430625952) (lf 891802890870947876) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023841345)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241712) (lf 738665109706276872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608659657) (lf 990888681219489840) (lf 128108608659657) (lf 128108608659657)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3260783) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578930204834) (lf 9297933715856727310360) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 134154714497172) (lf 7674737325460087685134) (lf 134154714497172) (lf 134154714497172)) (node (lf 958563) (lf 1071984262045827160) (lf 958563) (lf 958563))) (node (node (lf 86321931657349) (lf 1008913530189774888) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 8412580081105698816040) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862875) (lf 8781641052375011262484) (lf 140202833862875) (lf 140202833862875)) (lf 8523833403)) (node (node (lf 121506840682645) (lf 123158389456992) (lf 121506840682645) (lf 121506840682645)) (node (lf 9150449853405299277976) (lf 13289021510) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081112293) (lf 999889283538681892) (lf 134706081112293) (lf 134706081112293)) (lf 70926084087873)) (node (node (lf 99517413499043) (lf 116559910174766) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728707) (lf 8781442887394336833544) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 15838576700) (lf 16846266603) (lf 16846266603)) (lf 3244337))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739125925) (lf 864774698855563288) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769431) (lf 8707583860102396117012) (lf 66526963769431) (lf 66526963769431)) (lf 1728691)) (node (node (lf 10671562903) (lf 954870335063883822) (lf 10671562903) (lf 10671562903)) (node (lf 31339638464533) (lf 9150539918246993887276) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690018385) (lf 10738139168) (lf 53332690018385) (lf 53332690018385)) (lf 114852675792889672658419772)) (node (node (lf 122608365592719) (lf 1144050657881211000) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311917) (lf 15973376110) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608643271) (lf 120957688315946) (lf 128108608643271) (lf 128108608643271)) (lf 3195139)) (node (node (lf 15503532199) (lf 125357211287616) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874311) (lf 891787498916200456) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900350637) (lf 140750776959046) (lf 130307900350637) (lf 130307900350637)) (lf 3440961))) (node (node (node (lf 1409156) (lf 13087703092) (lf 1409156) (lf 1409156)) (node (lf 131403519221927) (lf 1008889886931681304) (lf 131403519221927) (lf 131403519221927)) (node (lf 16846151899) (lf 7674638249566820237332) (lf 16846151899) (lf 16846151899)) (lf 16980549861)) (node (node (lf 88520954929289) (lf 878307492936286266) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 9150611991234194735176) (lf 1564857) (lf 1564857)) (node (lf 106390194929471084095537232) (lf 8560280130087163756576) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 115457138711704186634616894)) (node (node (lf 106113677910173) (lf 138548666662936) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 8117206978352254140424) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642343) (lf 108863462883376) (lf 66528037642343) (lf 66528037642343)) (lf 3293455)) (node (node (lf 89464347826477860678582280) (lf 138553498501216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127556839325832) (lf 81373390077966) (lf 127556839325832) (lf 127556839325832)) (node (lf 140203773485231) (lf 129757136912476) (lf 140203773485231) (lf 140203773485231)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 128104447402121) (lf 16912449648) (lf 128104447402121) (lf 128104447402121)) (node (lf 15705260226) (lf 8560009904213916385294) (lf 15705260226) (lf 15705260226)) (node (lf 139654017630382) (lf 130856782774366) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 148437156880390) (lf 14362894422) (lf 148437156880390) (lf 148437156880390)) (node (lf 131403384971431) (lf 1035911484695953432) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057749) (lf 9932603412) (lf 68725987057749) (lf 68725987057749)) (lf 16443416757)) (node (node (lf 720660063086346376) (lf 1144021520219095098) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466535) (lf 9150593984532266614870) (lf 1466535) (lf 1466535)) (node (lf 123710025113761) (lf 93469494558756) (lf 123710025113761) (lf 123710025113761)) (lf 141304358887647)) (node (node (lf 123705863938201) (lf 109961632350236) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 7674512142180183867400) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642341) (lf 127555160834096) (lf 66528037642341) (lf 66528037642341)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 9297915701458217795608) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698602707) (lf 891790796243042318) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186161) (lf 9445723872015111913552) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46731190509587) (lf 1116999920173121560) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605737) (lf 1026906484464451612) (lf 35737416605737) (lf 35737416605737)) (node (lf 1135030266232520860) (lf 936830092259754004) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141303956283625)) (node (node (lf 33537319477269) (lf 1035944475614822484) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120639513) (lf 16577200160) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 11006574628) (lf 15504007331) (lf 15504007331)) (lf 70927023743041)) (node (node (lf 8338730055520019054755) (lf 125355600674856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744817) (lf 8707601867903835865096) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899593) (lf 8560280138883256778800) (lf 136904835899593) (lf 136904835899593)) (lf 3375401))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 7822230218754297856024) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511432038939215151126) (lf 8560226076996030562318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 8707908159957497610334) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 1144021519011135528) (lf 117108525670533) (lf 117108525670533)) (node (lf 105564995961004) (lf 954855487496159272) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202699612375) (lf 93469226123296) (lf 140202699612375) (lf 140202699612375)) (lf 17114816747)) (node (node (lf 10805829783) (lf 125357412712548) (lf 10805829783) (lf 10805829783)) (node (lf 16845856939) (lf 2023512) (lf 16845856939) (lf 16845856939)) (node (lf 1062977070778040484) (lf 96768432144426) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304358969537)) (node (node (lf 125906229469349) (lf 116560312827956) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468220762355195910) (lf 1044909887320457224) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15772442795) (lf 120952453791804) (lf 15772442795) (lf 15772442795)) (lf 3424565))) (node (node (node (lf 9740205152083657170948) (lf 3539325) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906218149) (lf 8265042148516679974936) (lf 15906218149) (lf 15906218149)) (node (lf 53332287332377) (lf 738671708655091732) (lf 53332287332377) (lf 53332287332377)) (lf 8121131093)) (node (node (lf 10671546503) (lf 1144021519413788718) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 9298113875234985246772) (lf 134702322458773) (lf 134702322458773)) (node (lf 70925010329633) (lf 130852622024736) (lf 70925010329633) (lf 70925010329633)) (lf 141304224719069)) (node (node (lf 53330676293663) (lf 95667712540696) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899516968988) (lf 1071971072536854608) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407143297191) (lf 140748897910826) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 15503515783) (lf 139650862661696) (lf 15503515783) (lf 15503515783)) (node (lf 57730333810761) (lf 8707800026287440527368) (lf 57730333810761) (lf 57730333810761)) (node (lf 138554371817644) (lf 129756331606096) (lf 138554371817644) (lf 138554371817644)) (lf 3227975)))) (node (node (node (node (lf 1161947396767268868) (lf 3162463) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 128105521160357) (lf 6346382606463792283672) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 738668410120208398) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 140753058660456) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11678113926) (lf 1597552) (lf 11678113926) (lf 11678113926)) (node (lf 131403384938639) (lf 756690506821730332) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441811996) (lf 108861583835156) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 974951)) (node (node (lf 828750302635262088) (lf 1008913531800387648) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023615) (lf 1117018059967430756) (lf 2023615) (lf 2023615)) (node (lf 141302345474209) (lf 7305703376888051138596) (lf 141302345474209) (lf 141302345474209)) (lf 9445881521099734106302)) (node (node (lf 1008894837821505688) (lf 136349911810076) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738356162593) (lf 8781316786604770230280) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500738601) (lf 7674737344151785357360) (lf 66527500738601) (lf 66527500738601)) (lf 3178785))) (node (node (node (lf 1122437) (lf 3539303) (lf 1122437) (lf 1122437)) (node (lf 96218878664867) (lf 7084324427007554584600) (lf 96218878664867) (lf 96218878664867)) (node (lf 64327672078421) (lf 9530179598) (lf 64327672078421) (lf 64327672078421)) (node (lf 62129454063665) (lf 1044956066809086040) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681343016) (lf 8486276985408123666472) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825498701911) (lf 999880487445659668) (lf 69825498701911) (lf 69825498701911)) (lf 9445854497302812360888)) (node (node (lf 10805813397) (lf 1144030866671910996) (lf 10805813397) (lf 10805813397)) (node (lf 16711622837) (lf 98417699684394) (lf 16711622837) (lf 16711622837)) (node (lf 13134604257418583777378) (lf 129753378816036) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926889590849)) (node (node (lf 88253503491431971867082756) (lf 139649252048936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194036617376) (lf 8707628889501600137224) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1117020816129425608) (lf 8781695110963702595632) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350181) (lf 7379535382582227583000) (lf 33538393350181) (lf 33538393350181)) (node (lf 1108003719927611542) (lf 8707854072781503954958) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023635)) (node (node (lf 7822230218758660702340) (lf 1026927928967725100) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 9150611973642008690728) (lf 483379) (lf 483379)) (node (lf 1144037465621479582) (lf 10737909792) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 16846119099)) (node (node (lf 88521357582479) (lf 126456924340326) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 16577708126) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 8781442906086034505770) (lf 1892455) (lf 1892455)) (lf 141304224555201)) (node (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789314) (lf 120955406614536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68727060930661) (lf 114362497499206) (lf 68727060930661) (lf 68727060930661)) (lf 3522871))) (node (node (node (lf 900803497552822404) (lf 3473791) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060971) (lf 8265096191712208519192) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526963769369) (lf 9445471637450629873684) (lf 66526963769369) (lf 66526963769369)) (lf 8389566517)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8265096213702441074752) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 70925010313297) (lf 990879885126467616) (lf 70925010313297) (lf 70925010313297)) (lf 1153060609606975708)) (node (node (lf 10625612834976808796184) (lf 116558433779736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 1112519965682810988) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266164902) (lf 1071950177185234986) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260681)) (node (node (lf 57727649128485) (lf 117661971955796) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 1062924286098604040) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856897071) (lf 14898937944) (lf 62129856897071) (lf 62129856897071)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3293535) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 7895909108658213191704) (lf 128104984289417) (lf 128104984289417)) (node (lf 15034097864) (lf 7674611224670521081870) (lf 15034097864) (lf 15034097864)) (node (lf 62129856913457) (lf 936857580050448454) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 878294296514854936) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 7822203199355556839452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 139103053766869) (lf 122055723565076) (lf 139103053766869) (lf 139103053766869)) (lf 2023655)) (node (node (lf 14698373277) (lf 1116999922857476160) (lf 14698373277) (lf 14698373277)) (node (lf 1515577) (lf 1144050653250650224) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 8707655926492527198244) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105473)) (node (node (lf 1008911880453062808) (lf 10604118046) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862567457) (lf 8707583853505326350344) (lf 70922862567457) (lf 70922862567457)) (node (lf 108807456308923179341512744) (lf 8560226095687728234544) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293473))) (node (node (node (lf 1351813) (lf 3195245) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 8412490000317058220056) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206549) (lf 129751902421006) (lf 134705007206549) (lf 134705007206549)) (node (lf 111225898279995991730552880) (lf 1071978764487606360) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 83418980840616371656237060) (lf 878304193193394216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678120) (lf 810740299420041256) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1576312652513853470) (lf 1153002877057957908) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 2056315)) (node (node (lf 14832345237) (lf 1117010368419266646) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 1112519961656279088) (lf 12416524441) (lf 12416524441)) (node (lf 130307766132963) (lf 8191246171619522560036) (lf 130307766132963) (lf 130307766132963)) (lf 70926621089889)) (node (node (lf 88255274414894044026257412) (lf 11543642156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933327044768) (lf 792708307113869320) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1117020815994978472) (lf 14764703804) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 11879686315) (lf 7379562404179991855128) (lf 11879686315) (lf 11879686315)) (node (lf 48934106603593) (lf 87970862596116) (lf 48934106603593) (lf 48934106603593)) (lf 2056371)) (node (node (lf 5838675991) (lf 1144021519279570988) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 1116985074618597416) (lf 1466531) (lf 1466531)) (node (lf 53332690051161) (lf 1044923081459990560) (lf 53332690051161) (lf 53332690051161)) (lf 70926889492541)) (node (node (lf 12819095695) (lf 138551552344176) (lf 12819095695) (lf 12819095695)) (node (lf 35738221977645) (lf 15839158380) (lf 35738221977645) (lf 35738221977645)) (node (lf 108203214782563847118798886) (lf 108863060230186) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564759124213952)) (node (node (lf 6912548903) (lf 116561118134336) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575395639430) (lf 130851011411976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 127556637229126) (lf 68726792429613) (lf 68726792429613)) (lf 3350935))) (node (node (node (lf 11611119749) (lf 13087604776) (lf 11611119749) (lf 11611119749)) (node (lf 97318524510351) (lf 8265105198911463276568) (lf 97318524510351) (lf 97318524510351)) (node (lf 16846135515) (lf 9445498659048394145812) (lf 16846135515) (lf 16846135515)) (lf 16712114405)) (node (node (lf 48930482233353) (lf 1116999922052169780) (lf 48930482233353) (lf 48930482233353)) (node (lf 319511) (lf 7896161336625625464904) (lf 319511) (lf 319511)) (node (lf 53332287299617) (lf 1071944679627096096) (lf 53332287299617) (lf 53332287299617)) (lf 2089087)) (node (node (lf 10625756967207516225560) (lf 126454038577176) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341871) (lf 7305550239107557474312) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 8781695107665167712298) (lf 66527500755045) (lf 66527500755045)) (lf 3211535)) (node (node (lf 89464347826477860678582308) (lf 126458199326806) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127557309112518) (lf 8707863076682223829000) (lf 127557309112518) (lf 127557309112518)) (node (lf 1648386740367253550) (lf 17180917848) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 6420178589958019465240) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15034097864) (lf 96766553096206) (lf 15034097864) (lf 15034097864)) (node (lf 70926084186217) (lf 8707908146763358076998) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237139) (lf 963877532842246168) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 810733702350274588) (lf 1450033) (lf 1450033)) (node (lf 139103322218653) (lf 140747421515796) (lf 139103322218653) (lf 139103322218653)) (lf 113643749955258445950943320)) (node (node (lf 119859250970780) (lf 1135017070347386952) (lf 119859250970780) (lf 119859250970780)) (node (lf 4362543145) (lf 1112503466297262088) (lf 4362543145) (lf 4362543145)) (node (lf 6913040483) (lf 90165859549220) (lf 6913040483) (lf 6913040483)) (lf 70927023808625)) (node (node (lf 11476967587) (lf 102265856147496) (lf 11476967587) (lf 11476967587)) (node (lf 96718788228421268288176160) (lf 90169080578056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608659625) (lf 999895880608448560) (lf 128108608659625) (lf 128108608659625)) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 1053944579064422562) (lf 7084333434206809341976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1098999269653364884) (lf 891790797451083790) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007715) (lf 1071986461069115480) (lf 1007715) (lf 1007715))) (node (node (lf 99516339658901) (lf 1035935127954047016) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 864783494948585512) (lf 106114751783081) (lf 106114751783081)) (node (lf 123710025195679) (lf 8707863083279293595668) (lf 123710025195679) (lf 123710025195679)) (lf 17114833147)) (node (node (lf 14832378013) (lf 1117015865977405536) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 16577511494) (lf 1531963) (lf 1531963)) (node (lf 130307766132901) (lf 1062939679261392932) (lf 130307766132901) (lf 130307766132901)) (lf 141304359002361)) (node (node (lf 125905692565667) (lf 117659421818926) (lf 125905692565667) (lf 125905692565667)) (node (lf 1859779) (lf 9127297032) (lf 1859779) (lf 1859779)) (node (lf 15906726059) (lf 15972810812) (lf 15906726059) (lf 15906726059)) (lf 3260721))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906218155) (lf 9150449835259330035736) (lf 15906218155) (lf 15906218155)) (node (lf 53332287348761) (lf 8781370836397368541204) (lf 53332287348761) (lf 53332287348761)) (lf 9224480056518695862450)) (node (node (lf 10268893319) (lf 1026927929101942830) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 9150548925446248644652) (lf 33538661720085) (lf 33538661720085)) (node (lf 70925010329689) (lf 120957017227296) (lf 70925010329689) (lf 70925010329689)) (lf 141304224768237)) (node (node (lf 8191210140627843072142) (lf 1144052856904466556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 16577839214) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777095) (lf 122057199960106) (lf 131407277777095) (lf 131407277777095)) (lf 3219847)) (node (node (lf 11745419427) (lf 126456722931776) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 8117459179931387346952) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 13959364688) (lf 139104127639725) (lf 139104127639725)) (lf 3522881))) (node (node (node (lf 1409180) (lf 13087752250) (lf 1409180) (lf 1409180)) (node (lf 105015240155279) (lf 9150593950447406153752) (lf 105015240155279) (lf 105015240155279)) (node (lf 1827035) (lf 792714904183635988) (lf 1827035) (lf 1827035)) (lf 16980549845)) (node (node (lf 88520954912905) (lf 1008913531397734458) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515687) (lf 1117002666804641864) (lf 1515687) (lf 1515687)) (node (lf 123710025212113) (lf 8781641058972081029152) (lf 123710025212113) (lf 123710025212113)) (lf 115457138711701987074490430)) (node (node (lf 123705863954589) (lf 92369446043676) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 8190993954647226564616) (lf 17114341567) (lf 17114341567)) (node (lf 62129454243913) (lf 114361021104176) (lf 62129454243913) (lf 62129454243913)) (lf 3326223)) (node (node (lf 89464347826477860678565896) (lf 15301738596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127557309112456) (lf 7674512145478718750734) (lf 127557309112456) (lf 127557309112456)) (node (lf 140203773452463) (lf 130856648556636) (lf 140203773452463) (lf 140203773452463)) (lf 3473751))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 101716705222821) (lf 17046683760) (lf 101716705222821) (lf 101716705222821)) (node (lf 761937) (lf 738668408241160206) (lf 761937) (lf 761937)) (node (lf 1144045712696983726) (lf 140752387571806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 148437157003279) (lf 15033983072) (lf 148437157003279) (lf 148437157003279)) (node (lf 105015105904783) (lf 9150620972045170425880) (lf 105015105904783) (lf 105015105904783)) (node (lf 8389369941) (lf 891794094777925652) (lf 8389369941) (lf 8389369941)) (lf 9298276040562678857908)) (node (node (lf 828750302635278484) (lf 900827140743299136) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466519) (lf 1144031961552912470) (lf 1466519) (lf 1466519)) (node (lf 141302345490593) (lf 7305676355290286866468) (lf 141302345490593) (lf 141302345490593)) (lf 141304358887615)) (node (node (lf 123708011454621) (lf 116558702215196) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 666607517547266056) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227529) (lf 129754184122416) (lf 62129454227529) (lf 62129454227529)) (lf 3293461))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 1342097980676988962) (lf 6420241640352802766872) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14430134419) (lf 1044913185855340558) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 9445732879214366670928) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801122323) (lf 1135014318682636312) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 8265096195010743402526) (lf 62125695672361) (lf 62125695672361)) (node (lf 1135028616763703452) (lf 8117504222524730900500) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141303956283577)) (node (node (lf 51129505521685) (lf 116561319690324) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526453) (lf 135800424169504) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 120957285662756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969)) (node (node (lf 1351717) (lf 11275206696) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 8781388844198808289288) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899561) (lf 8781641067768174051376) (lf 136904835899561) (lf 136904835899561)) (lf 3408169))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 8412526029114077249560) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609976631495) (lf 8781587005880947834894) (lf 122609976631495) (lf 122609976631495)) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 878307491996762156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105564995961000) (lf 1008898683024703528) (lf 105564995961000) (lf 105564995961000)) (node (lf 122610245099679) (lf 96767761055776) (lf 122610245099679) (lf 122610245099679)) (lf 17114816731)) (node (node (lf 10805829775) (lf 1117018065000661092) (lf 10805829775) (lf 10805829775)) (node (lf 1126004372998078634) (lf 14765416540) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099005867797004452) (lf 7305703380186586021930) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304358772929)) (node (node (lf 99517413499013) (lf 117659824472116) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 108860778528776) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16846250155) (lf 130849266401340) (lf 16846250155) (lf 16846250155)) (lf 3473717))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062946280693907620) (lf 900803495874592792) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865737) (lf 8117306064141126238228) (lf 66526426865737) (lf 66526426865737)) (lf 8121131061)) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 828761849185206420) (lf 1026919678603984948) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332555800657) (lf 140748226822176) (lf 53332555800657) (lf 53332555800657)) (lf 141304224653533)) (node (node (lf 35736342732825) (lf 98966247473176) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 1112519964743286878) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394310) (lf 7674737340853250474026) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178761)) (node (node (lf 8486285992611741450374) (lf 123158724870216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 9445669789237164769288) (lf 48933703852041) (lf 48933703852041)) (node (lf 138554371768492) (lf 130855843250256) (lf 138554371768492) (lf 138554371768492)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 6420169582758764707864) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096337) (lf 8191093037137563779086) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 130857722298476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11678236815) (lf 16644595832) (lf 11678236815) (lf 11678236815)) (node (lf 131404458745999) (lf 6641602571436743295004) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709890978005) (lf 114359142055956) (lf 123709890978005) (lf 123709890978005)) (lf 974935)) (node (node (lf 10671595667) (lf 1026927930309902400) (lf 10671595667) (lf 10671595667)) (node (lf 1368215) (lf 1117019159479058534) (lf 1368215) (lf 1368215)) (node (lf 141302345375905) (lf 7674638258362913259556) (lf 141302345375905) (lf 141302345375905)) (lf 9445881521099733975230)) (node (node (lf 8265006124671624773784) (lf 92369580261406) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862583857) (lf 9445399573259522048008) (lf 70922862583857) (lf 70922862583857)) (node (lf 57731139051561) (lf 891809489148756016) (lf 57731139051561) (lf 57731139051561)) (lf 3211553))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 7822194189957278826520) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133264076821) (lf 120955809267726) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926083956785) (lf 1071977664975962200) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 83417800140907063963435012) (lf 107212987826206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191848) (lf 774711502401011752) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 69825498701855) (lf 1044916484390453268) (lf 69825498701855) (lf 69825498701855)) (lf 1153058410315284664)) (node (node (lf 1319069) (lf 1008923977362178134) (lf 1319069) (lf 1319069)) (node (lf 12953526441) (lf 16577282090) (lf 12953526441) (lf 12953526441)) (node (lf 107598678076773038304280612) (lf 130852890460196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926889525345)) (node (node (lf 88255274414894044227608610) (lf 98967589650476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231119024) (lf 9445498652451324379144) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117020816129425576) (lf 13288128572) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 8264979098121896673304) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108007568553853078) (lf 8781695092272004923406) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023603)) (node (node (lf 7822230220957683957892) (lf 107213927350316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 9298185926231953539112) (lf 417811) (lf 417811)) (node (lf 1144037465621446814) (lf 891800691847692320) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9372081034554964132026)) (node (node (lf 105014166282383) (lf 1117019164512288870) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 15570722920) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029942616135) (lf 11408998442) (lf 61029942616135) (lf 61029942616135)) (lf 141303956119745)) (node (node (lf 8412526037914533249156) (lf 105565599039546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 122054918258696) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129722662957) (lf 13288276038) (lf 62129722662957) (lf 62129722662957)) (lf 3359035))) (node (node (node (lf 900812293645844612) (lf 13087473688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060943) (lf 954846691403137048) (lf 61026184060943) (lf 61026184060943)) (node (lf 103971162662587912732344344) (lf 93468420816916) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7852564565)) (node (node (lf 18143619751945) (lf 1026927929504596020) (lf 18143619751945) (lf 18143619751945)) (node (lf 516153) (lf 954868681635692608) (lf 516153) (lf 516153)) (node (lf 53332555735073) (lf 999887084515426336) (lf 53332555735073) (lf 53332555735073)) (lf 1153060609606910172)) (node (node (lf 10625756950164884652056) (lf 117657945423896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 5460875831733246869512) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 1153014971685863466) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293449)) (node (node (lf 31338833158153) (lf 14227996756) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 1071931485487562760) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574767) (lf 15570108504) (lf 69826572574767) (lf 69826572574767)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 8264843990133075312664) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034097864) (lf 765690007884480526) (lf 15034097864) (lf 15034097864)) (node (lf 70926084202577) (lf 8560226107782356140102) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 5570207763) (lf 878297595049787416) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651726) (lf 783712104586002460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 139103053766813) (lf 127553281785876) (lf 139103053766813) (lf 139103053766813)) (lf 2023639)) (node (node (lf 14698373279) (lf 1135014321366990912) (lf 14698373279) (lf 14698373279)) (node (lf 4362543157) (lf 1144052852273938544) (lf 4362543157) (lf 4362543157)) (node (lf 9445746397716005126304) (lf 8781442902787499622436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70927023841401)) (node (node (lf 1335331) (lf 94569274638376) (lf 1335331) (lf 1335331)) (node (lf 70922862534705) (lf 9445453616455050592264) (lf 70922862534705) (lf 70922862534705)) (node (lf 108807751488355205353373736) (lf 8707800048277673082928) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326241))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438178) (lf 774702706307989528) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 134155184283858) (lf 130851414065166) (lf 134155184283858) (lf 134155184283858)) (node (lf 111225898279994892218925104) (lf 1153043558988234840) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86321931657363) (lf 878307491728326696) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333661736) (lf 837761897184313384) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1576329145255452702) (lf 8560280123490093989908) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 8523849851)) (node (node (lf 1810589) (lf 1135024766928781398) (lf 1810589) (lf 1810589)) (node (lf 16711622825) (lf 1466428) (lf 16711622825) (lf 16711622825)) (node (lf 128108474425509) (lf 936838888352776228) (lf 128108474425509) (lf 128108474425509)) (lf 70926621089857)) (node (node (lf 88255274414894044227608580) (lf 98967723868206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027619828400288) (lf 8117360100739585015816) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040960235) (lf 14898937916) (lf 16040960235) (lf 16040960235)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 8265006119719660945432) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426882133) (lf 8117288049742616723476) (lf 66526426882133) (lf 66526426882133)) (lf 1859795)) (node (node (lf 5838725143) (lf 878300895061114926) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 1134999473396514856) (lf 1466515) (lf 1466515)) (node (lf 53332690051153) (lf 108862389141536) (lf 53332690051153) (lf 53332690051153)) (lf 70926889361469)) (node (node (lf 14966579343) (lf 139651063988336) (lf 14966579343) (lf 14966579343)) (node (lf 35738221977629) (lf 15838666860) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118569510) (lf 114360618450986) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 1157564758855778496)) (node (node (lf 6912598055) (lf 117660629778496) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 140746616209416) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314358828) (lf 129755660517446) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375425))) (node (node (node (lf 11544002692) (lf 13087637548) (lf 11544002692) (lf 11544002692)) (node (lf 131403519221931) (lf 9150548914451132366872) (lf 131403519221931) (lf 131403519221931)) (node (lf 1810651) (lf 96766955749396) (lf 1810651) (lf 1810651)) (lf 16712114389)) (node (node (lf 84628054252200188107210772) (lf 1135014320561684532) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104730989123072213014) (lf 8486529204579442917448) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010280481) (lf 1153009474127724576) (lf 70925010280481) (lf 70925010280481)) (lf 70927023726687)) (node (node (lf 10625756967207516209176) (lf 10201464856) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 7674485120582419595272) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498697) (lf 9445804915917683802154) (lf 57731273498697) (lf 57731273498697)) (lf 3244303)) (node (node (lf 89464347790445215167578120) (lf 136353804124246) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 114362699792520) (lf 8781650052977196253192) (lf 114362699792520) (lf 114362699792520)) (node (lf 13503584177088541540398) (lf 122060555403356) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 8412471985918548705304) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839167571) (lf 7305703364793423233038) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 1044949469739286608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1728659) (lf 1008913529116033048) (lf 1728659) (lf 1728659)) (node (lf 35737416622121) (lf 8265042150715703230492) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053717661) (lf 891794095985967124) (lf 139103053717661) (lf 139103053717661)) (lf 113643749955258445950943288)) (node (node (lf 119859250954386) (lf 1144024269602144328) (lf 119859250954386) (lf 119859250954386)) (node (lf 4362543129) (lf 12013649934) (lf 4362543129) (lf 4362543129)) (node (lf 15504023779) (lf 990882084149493796) (lf 15504023779) (lf 15504023779)) (lf 70927023808609)) (node (node (lf 15235063971) (lf 105564391079976) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 7674584199774221926408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915977) (lf 1044931877553242160) (lf 136904835915977) (lf 136904835915977)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 7822203197156533583896) (lf 1417261) (lf 1417261)) (node (lf 134155184283796) (lf 8117459183229922230286) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023669) (lf 1153052355081388120) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 107213658914856) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 7822320299542938452008) (lf 106114751766697) (lf 106114751766697)) (node (lf 140202833862871) (lf 8781650059574266019860) (lf 140202833862871) (lf 140202833862871)) (lf 16980599019)) (node (node (lf 14832345237) (lf 1135030264486920288) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558541550665770) (lf 13960110160) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705812644005) (lf 1071946878650351652) (lf 134705812644005) (lf 134705812644005)) (lf 141304359002337)) (node (node (lf 99517413531813) (lf 11677859886) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 891787497708158984) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 17180917820) (lf 16040943843) (lf 16040943843)) (lf 3309873))) (node (node (node (lf 9740205152082650513412) (lf 3391869) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879686309) (lf 9298023787849274884120) (lf 11879686309) (lf 11879686309)) (node (lf 66526426882121) (lf 9445453623052120358932) (lf 66526426882121) (lf 66526426882121)) (lf 2007157)) (node (node (lf 14429659287) (lf 107214061568046) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 810743597954924590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690018337) (lf 122056528871456) (lf 53332690018337) (lf 53332690018337)) (lf 141304224768221)) (node (node (lf 1318945) (lf 85772107743256) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 17181335680) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777063) (lf 127554758180906) (lf 131407277777063) (lf 131407277777063)) (lf 3227907)) (node (node (lf 15503515811) (lf 12885819456) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745223) (lf 936823495189987336) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 120960238452816) (lf 139104127590573) (lf 139104127590573)) (lf 3547567))) (node (node (node (lf 11544002692) (lf 13087801408) (lf 11544002692) (lf 11544002692)) (node (lf 131404458762415) (lf 9298167903037351002136) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794259) (lf 8117360107336654782484) (lf 1794259) (lf 1794259)) (lf 16980549813)) (node (node (lf 101715094446217) (lf 107214866874426) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 8265105231896812109908) (lf 1515671) (lf 1515671)) (node (lf 141302345490653) (lf 8707863089876363362336) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985967)) (node (node (lf 123705863954585) (lf 95667980976156) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 8559928836122088685576) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243881) (lf 11811881008) (lf 62129454243881) (lf 62129454243881)) (lf 3178773)) (node (node (lf 128104447402149) (lf 15435956326) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 8117234003248553295886) (lf 1794243) (lf 1794243)) (node (lf 139654017663206) (lf 140752253354076) (lf 139654017663206) (lf 139654017663206)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p26767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c228444b8d2e112a227c697089d193e3278e2a9077096c74f4813896e20ec3e6c83d102511d623a87cc907f09e41894817902e20fa7bcc6f70be909fe1d1827f058d3dde01380f300b91e963d281f49eeb04f43b8c02d00f101ce3ea877080e301c4007807284ef170c13b82369ee7142420d4f7181ea13ac0bb4f6180823d82106c20d06253d0e027828d01191f7e0a983128f9b11cc32e4217842e0c4a17bc2f70fbe1f323c9cf430f253dbe19783ac9edb16d42d9851f0add3dae0f980629ed3070c10e4f678732277a7b2c3990da6278a7b1c3bb08093d8607a83e100b93d7e6da86d31b7d3d7623884a29eb7005c0454f598d8e1c3a143c28706253d5e022802f00d53d1625284a30d8619f47a24f4f86f63d3c0ae4f5581ea01727a9c39113bd3d4636c89e29e9f0bfc1d6444d8d2e11327a6c1ed055d3d2e1c882b29e930964428c19d047520ae428882a9e8f00cc0998099019d3d1621983470b8a19727a1c83d0ed93d0606d8efa9e7f07cc79ec0f500c51e063b4876b90b61e02032c8490ed6018e032800100c53cee18583ac9e730adc79bc76b10921eea770c6971dc11e0e42487828b8b0ef42e284049e6b01140464eed88e23bb2799c045005a01ba3cbc7d50f2d3cc62e085bf0cb93cbe1c881729e5b142c20b407f806a096403f4f2b8d860d1a794c3bd0cb93c9e2e184048fa3216c3e84f2586620eb2791c50f08353c8612c8e989e3f140c20d47d3907a1f4a78ec01901193c6e41e87928f571eac42c87b69013216c4044f199e0e3c5e007808a9e2b11c42664f1388e21c1427f84cc9e2319f43754f0f81321bca786c04501153c2e2e1823c9e1311f408d4f07827a01e2782c2b71e071efc3f94f018d2e1a4c2644e2b860a19642b44e279bd613d466e4cf985ae0b540114cef99de139c27a8cf899df38ac2778cee8f7f205c3df44f389e6389c26d84e71c81389e2798e2509aa389a279c4dd09e613a47114eff802201fa77ec5bd08093bee037806d066a041a0a6c14d029e0c4a77cc1d50381132e20184ca9def038c2254eab8d260e0c755470f8d261c3a174c2d305d60ba401b81bb0132008a77ac6b70d161c642f786f89de70b4405e832b05d53bc60418eef80ba1dce3b988590ecd3bb628084a49dd70df41d7443f8d2210fa774c8490ed51ace34886b29d8b0a440f185fe90cf3b14433483590b620d2734c6911cd11f663ec82e09dcf0ce47344ee587da10521a0c37b07590b36166834090d321a44334ee3830e0eca21fc5ab087d3b860738421089921963f288490eed1f763ee87df10c91f1642887c49dbf02ac17047cf90d21f3a76ec1db0ad53b6e24c8ed98cfa10f276bc5350cb93b5606680ab192d3b4e75c82e09da31a442d386ac9c5318bc31286191c513aa63488ea88537076414d4ecf8ca61bb2766c3870c013b2e06084a29d931a243328e550d461fee76287fa8f970cc41d847658eca1f2a170c2cb05c103e63b180f89d8f0dec1d84ec590d2212a3d4c8470f513b0e33e86ec9d831f6c427c851109d3afe33d86ec9d7719fc75d47638ec62152176c2d105d93af63d4884710a53aee168832705d53ae63e1884c9d6f19fc3764eb58eca1f72759c6bd0dd53ac634886751d5a0bf43564eaf815631823c4c7c30f113ab628f856a8fb31f643e1c8610f853aae364870e904f21a44134ea98ce61ab2422c84710893a9e32a83128f1719ec35e86ec8ec71d8c3c54ea585a61a4c364865c9d470b44174436f86de089419fc6b9059a0cfa3d2c82710d21e92750c8690ff50a5e35e870c852b0a5418482969d3f16f4749c19d046d079e0cd81e68f0b20f43c24b15884210ea379c47702350b9e16882e68ddf1bcc32086ee94bf296c52c85cd14bd152e33e86f08a8b1a4474943b78d2a077c2928568821b1514321854a820b043417f810487670edc17d83b296270bec184821e95e32bc4589871b16293a760858109027304e4418c03300f10e961d383a506251d863b088309d37099474cc03500f53a5e18483ae94fb00cc09f807887a30ee41e8443f866e1aca21cc4390c8a10fa53bc6410ca610da110c7050a06180c20184c8843b087417e822094eb0cdc358445394ea29c453b845314f93a5619c86b29d270ce43584a759d2229d422b8a6c9d23116c2318a6a9d1f19d43554e8d81160234037806d01ce0e1419a8e509d170f8c7364e8990b21eaa3d6c2770c011d763ae87ad044d3a1e12f807a9d0b010c0414e83805207c402f47b38ec21eca740c5b708091e8640b87a09cff11e432e4e7d8b6e178a73dc85b0f5939e60218e7784de021273ac0851caf395c3d64e7388fa1012738c0131cdf095403d4e6d8082017a735c26d044d39a633986ae9ccf004c732c25d00f5398e10a806e9cc301bc036833504351f8642c87e09cbf1e6c42d87689cbb010c0424e5b841e01ba729c3890d7a394a72cc8590ee503ee07d83129caf216c3ba479d90921e7240dc81d1035395620f84449ca71a4c261873f0e1d02ee05b80bb0045394634a81db06250dae1988183020d05961b58165073d393e34985fd15fb078c2b74ad395aa2c3c2c48ad295ab15cc2bc8ad48aef15cc2bb8afc9c9b076c2b44e4b8ae6147429742038426080c1894e49862e0d241cd41c18a3a15520dcc1b90382008a34ec6890d39391e18b831f1495) (q (ReplayFast.packedGroup 6 0x373a1a2c043078d0d0e1a183450e19428e07280db00d91f7e0ab87df0036022a850c02d201541a608f90690235427e0088078a13b04c4379509b8886426602183c4a12f16f411d509587de105a849c147011542460a38f0c9f0b3e1408d508f80820f1253ac5ab14e942360f18568a11711f408e46c1804633e40ee83128d7f1afc3608404a1130dd437c50878aea0702842c3f10096216a841c13d09454206285841aa0ff199c351507d80a2023283dc6b70df119ae335831f06b23b7a779c67f1de541e6069846b015603da83bc5b70bc941d635e870ea0e711c4202507187121c4a837c49d00f941b609b807c9d0f00d4743506b899613241c4870ca02b1ea43e34e91a02a3a42834c3810fa9419e20185e2a0cb11dc25147a79c9620343d350638d3e3b041cd506189fe3e2a82fc0930de54176019813f00ed3f560138fd4a0b711f482cc1331d21415e09e8fcca0ab0cf4829c477023d3e1e7c38766a0a31a442d7504f8dce1434252904d88061782825c6570b914126134808ea08f066400650458efa1fd2821c0730fe9410637384a0a07f1da43b3879b0fc206c42b983c6a07b06640d8503b8fca1fc27dac5b705023d0c7da85e2a073009c7748fd4a06f0ac404390359cb21eda819c4ff094940c61358e591d1239dc004901ea05f170c7394ff39fe61012816c5b70c05409634190249e8b0f847a240b9804602e40e8502b83d20b0a0acc159011540a628f865c8b8f11ec2e38404a04f1df47f1502583923a8a800c0f52001408e0ad8f0ca04309bc043501f848a089a423c04b07a2211c1e7501d8016089a80dc31b0d3d40661398e5ca02f1294251867d0d7e1972364c6cb04663ff21c1c6c907061c3280ac381023d404e1398e759cea3caa808c13700f1403e0ab8f0ca01b208436d500b84c601ea3c9c79302dd40260a184d91fd11f7e0ab847d0116023c202801704fa1f7c09050078082009c1f18ef91f223f52802c2731e56395c72e4f419e8201b2801cfe7010d400601d8fea8397016c16c81e903953d5e0a9815504020c4c07f8f56842f039c2274205840a085a41fc08b107e02327ffc32b05d53ff61bf83469ff710cc7e2428785060a1a41fc385107d3fe6213844c9fef04d47fac099023d3d167b0804108863d127f9c11f0fbf1b2c1a34429888e10a23d2c1550fbd1bee0ea87a50df53fc61c186c9068d3f862178fe09fdf395c0434fed87723a027f5c14309be3fa67f1816f1fcf3c6c3bc4fe5847e089a7f1c14301053f8607880b09fbf1ba421a84a69fbb16dc7394fdb83e23a2a7ecc0f51faf00ec02e4fd581de01727e9c1d905253f461bf82988ebf09ac04240a3833209040d680a30ebd3f3e132803500ed3f36131807c9f9719e419686ae8787110c1e14fc9818e1a140644fc78a1a12921e1c54f07853f162dd85b90cb93f0e06380c90d0a3a8a7e0c68305d9068e0d18546839b072c0e6854105d53efe37385e49f7b0f1c134854d0c013eee3df82b09f73110c1e24f2b83323caa7dbc4750cba16ec2024fb59d2a18027d9c5b71c913ec629b8faf8ee6016a04dc09b08513eb610e89a081a30f1c4328e5c8197034400880ca9f5716f412b82369f5311fc32e4829905220342974f638bc21b8637486e108ea3d8c32e4fa780120f1a7d2c6e30cb93e8e37385e09f430e0c36487129daf14ec76b4f9f8a3e15a27cec26b1cb93e6e0288f9984ea02327cbc08b009a0c4a080c421089503ee08080fa9f2b12d43e6c7cd0fcd3e4e08a847f090208ec0d1865c9f231f843b34f8f806a097c03b4f8d809601b27c5c70509913e2607080e500453e1e72c80829f0b052408f83470faa194c3208f838876129a7c0c25504ee004c03b4f7f8332089a13bc25504ed3df62ae83cc9ef714ac2ca4f458ece1f841e24537807639da1d5c7130ea5067e0cf853683270eac0c9412d825a3a42795c273044d066e0cd80229df3153c1e34ef7878e17cc764c8170fd13a4604c811a9d1b0a040464e5584060b1a724c55d0c012b5601d80828a6f14dc2ac852690c30a04047485f80a2024242dc55d07a10806100821106252166028808a90930b4c7a24847808a3a3241ec4571d911bee3468ef88d1f11b474841c18d1a07022abc68d0aad15563468554888b1a3c22246a18d1e3952344c6890d411a7e344869e8d471a24351468b8d161bea37ec68b0df91be634586f88aef15d456a42df8aea15da165c2cb05bd0b8e16582e2903b0d9c72447d585a63caa3dac7d50f691e8e3ea87a28efb1f543be400d90b600323cdc85b0f351fde40e87f69047211c411482190c2217a406c8611041201641e88048ebf21243af48039092200a3f2c8490fc91d6e42c880c801b1d6c006475f8ebe003277ac12f00f13b9e3488ee69dbb0dd477a4ed18d2a3b72758c4271ded0a5e34982969d5b0cdc7684e9f8b323ac274ac6951d593a3e3488e949c9b1a447474a758d2229d21eac3b907a90f361dc83cc8e171a4c3854e478642391a389c6930e251c36349870c868f0b4c1a34429877610a2358c6910d611ab634886ac8d571a4435547118d261c42357c6910d5d0bae16882ea8ad71a542b54afd8d2a2bf22b7c6950add159e34a85669c571a5472645698d2a15a22b6c6950ad90f4e1dc83d2879f0ee41e74527877a149a0d2c2d50349112634b844888a3) (ReplayFast.packedGroup 6 0x394620185e4907f013c41f4d0184fa023a26bc6950d2e01441ea414f84fa053c04843b78b7a095c2f1421189ae13b468040e18d2a0f52033d07d04fa21648be8045042a0844070806707a20f3c32780e71ca10386108821520fa09f413c8859077245f40228cf9108e472c1ea8695076e03828eac3f500dd474e16b82d3023d390627184f91c8147460ab808a9f5312047d4512d9e1e04d489651cf82aa3fca8e6c151011d3e5e32086510a8d05360a68f96a3971a5c0738312a0a31a5482851c982a6080a10fc2c3058a0cbc10f51c78bc6151c588c67b0bc908062a786110dee2c42070c0450402019c07051c58f3a06d28e1c3f3083145b606d81069f27100c7c9435b8cd20d6a831c2ab20c53fbe1398feea0f30c6483c4e6387e6398a75cc31b1d7142ce394916ca16342cc8584eef87d63bba8b9c57322e545a618d91688d170dcc345507f863641fa428c5bd10a1067e2df819e9d631a5c7584ead8cea3ab2505ca0913ca1cb450551c188ee433a8dfc3ed083146f606d815ca377141420d51b987de10628dbc477026212928dac399056546ce1bc8298a36305040904ecd9d9a17fa715c51f0b3a38aa8d7c02d00ed46b607780aea3570f9c7bb4f0f826a3c3a8d4c5090829439e1ee90e6a34f001c3c7876b0161212627e8848a34b137c22184b4a34713f420d51a19e1a3cd48cfc3850525467619c86aea33703c40b74efb805a012c1f78efaa333095403b519784ba01da8cac79d0f5d12462488404a327080c164519180763f8a8c7c3811fe53ca61dd8f28a31b05040454233826e11dc03c807d00220054379811f080a05541198ff29d47417409f8033013211dc82c8f47023e0324253867f07021f5419582591d4540ae134902a8f5b170c3d6518b8c0218141c485c109861c3a8c4c5bd046d397e72f81aca30f07ac01d8029230b460c02f48198286136440c51838ece39643af518182fe01b28bfc3e31df145f60228e8c9fd3050c7f4517b845e0dfc3ea4eb9a2d23ae45ed51799e2e01e28bbc0990231066e1dc8055033517ee2fd8404a2eb19a435c85cd0db53ffe33882e081831a140608ffea2e7075c2f681c086b70d6c2ea86daa2e30c8c34f516f8f9e0cfa3e0c7cf0f81418e18e85930cce1cdc831516d8cc2164c34f516b8cda0b828b4c6670595459e3a583331cd1436633390d8a2cb0dfc301516390d21be28b0c20b05913fbe7f78f2a831f14040c7515f870e41d2345c6bb0d15216e1f6885a8d6319e4358515d869e08a2358c32d0d61456e19686791d4545660cc81aca2af19fc7515155910e008a775c3330e8a3baa851c4f50c36104a07fc38500da01bc8518f4101fe0764189515380de428c10248659cf2010c4328ef89033206425a5151866a0c4a8a7c087229b40d4159514ba24634b28a4c24d1e95451e09b8076a28b110c21789eca2870664735513f88e244fa89cc0f3227145060288022a27f13f4266513d833208a2418c133106144ee1269026a2730fac03151378a6e09bc899513584d61d7c899d035056144c67f38ad4a25f09ac15846078802181a896c15501323fca895c03500f144468888dfaa2530cd474e830f0431449e0a88f18a24b0cac1735123849a36ea3aec75d0f7112ce02884b2a21f443c0425121809601ba88fd00f1c0544760218ef8a23701143b8817901214466019807aa22f10bc4dd5115885e11ba889c28120f943a612a90e8a223101c6f2510f8ef6205c2fa510d80320edc1e84fdb80523f6a420c5f30f6b1ed4420510b87de442602583d0a20f191432986ea903320643be8082a20b3e440305103801e01ea880c02d00f53a2e02083e31d163e4477c50ff826e1dc287ec4071bf543ee04e8145023543e619482e6a1ef04a479750f580a2216a2fbc5410a721972259c7f30fda205c3ad84b709660504220809107aa09a42a685f6a1e705f442c50f184e60a22877c0510ac60f42737c02d1cdd43b6316841290a3096c42850eb8a7a099473e4fbd808639643f08fbd010943a613a807b001e0232813c391056d3e5684d8043204e1faa1e2c3e10082110c7ca83c4a1cf01041e350e589fa105a77dc06d079e037c77d50e38a061052870c4f507ce03d4865d0cb0825437e0a88858a1bb08fc03d504188e213fc82050db88e23bf2350c0d70d41436618d8688a0cb04dc83250d785ba093454750d59be22f4c1f38de4a1a7410c20950d18c5e104a867c3b90809284616e8a10a19b049464c50cba086018a864c051079d431e06f844ca18b0c2c17d810aa18701047dc50c1901a213285fc381068d42f600e81cea17703c44b6498192be26040558986a17304f403e50b7981230d42958c329f0f00ec7c3805ea16b1574300829100a2112c1ea50b387ce0f846e650b19b9e0f746ee50af81ae20f2856c01300f13bbe1f08dd481b3037406c8022851300ec7778084850b0a141448312a1570b745fd44758a6a11d2854c56307a903860708022a14f1b9434084a8a14b18b4546501b87ca429270ac1f303da2e925edc66720352f66427884290bb1f3c42e4b058d2a1a4c2ff4b0380522c0601d805e95ff014c1e8468f8d1e2bfc1ef83e317bd2bfe3478e1507d62f62347c3db07d20f945ed4465856640d472e445388a61a3c232845d08b22c0a232cb0108ca2c12347c46b0d1e118457f50a587b6))) (q (q (ReplayFast.packedGroup 6 0x102c693407380e6092412990e91a9d01ce0338105107203d48748a69083608cc21c80730fbe37dc6db842f05ba2932039c4d3004e01042558443218614543f187e70fd639ec40280731efe11bc0308269085e07a40468b47249d2a76217896c94d3353c16e82331a9e10e46ad8a55885e293636c8a4514e6290e33f82ec9073019c5ce8b83005643a45d48249177a0b7441c82491efe09a4046800f202227f62058bcc9073049407887af0f621e0c3e980b5249610bc5eb8f73179920ce0338d23191e0fdc07890e91b620b7452182ed05ce0c9c320867f05f629541a38a69069e29323d1c3d70f4610646ee47a387ae019c1f08419179119660338b91008202341348275198a3dfc3d787e51f72474466f4279877e3bbc1ef8bd082f317cc41b88391cf61f947d3822680cf3a1c8be806716ba019c0bc8b41214210245ac417980ce3cd48e18b2b0d22192c31f869516a2151c850910116b20ae454e4067a2fa019c5ad806722fa05e413c8c9a89bb102c7074179a2fa019c69790a11c1e05e42048de682f345f48748d63033242847078249005a00ac0228f351cc609a470591f11b7a14ac3d782dd2389019e022806702f22cec1dc802d19f105e60bc8a7d21422d1c2058b5482f30b440228b29164205e459f90a1005a2d5467c860d166e0b74479417996520c1432c917d077e15bc3238307008a3cd4850802d02f244045aa85491cc60ae45a7806b24b22a7225cc6f709ba110c25c4577881243f21e1c5950f4620ca033c06704f33cd478682791ead03ee73d8f7e80cf424407d804522fa4284016806707863cd478691011df609e415c8d211a5a0434695856d00d6153c3048ad122da0ce4584858d161d0f0e03390a11a5a019c2048d2280cf00b487490a101f601148be80671e6a3c348808efb04d209e415c823f021a15b4035916d0672403c87f8577153a0f0c6eb45779c1203fe2058df880cf27f407d911b005a43a48508045021a03fc7a08de51932358442c806704d2184c035916d06560cc419c82c9047e21046dd857705ba2b9a4fec0fb223614ac30490a1021a27f288dd0a11bc6102470440ff805a01141fa8f4101fe4a021e1cd611c0637c47bf926d07be0f0a420c8411efd3cce2c481ac954b3dfc2a78840953b14ac3048acb1612160c586414f954a2a340d48a9c81f7011410a802d00d63ccc0a780fb04f2446a799c02d21ba0854022802d00d603b479983d7224243a48509287193234b46b08df11bae338c93a819904d2089c3d787830fca447c6dd80af80560494057511f800e3ee488f44e789ea139c66e5287808a00b47318409250d02be16e80aea513037c2275287881643fc6ef41b585ba06d2942c79b0f1d4a0e2a786090be505e6016804522021dc479a8f0d057205e40355281805a011442c83f500f60ae40374f41808a41f404883f51e8149fe13a8faaa38f0ef420091c6a4fb1e143cf527ba24a01c27e1c0db1f853b3e3228ece87571aa419d82ed0c8219fc1d552798cae15a257ac44315e93a9e260844a9c6f138c71b4e4189de3902324c6491d4d49de32185c899a7334c6d85275808a024416380db24e70cc408352718d0210dc32b8546a4df00ec7ea526d8fca1eba935c04b07de0f3a934c30f05fa041a933c09f0875078636081e1062549962f385e31cfa0b2416185b922ce2bf42d74e3789f238da931c6730dd9334e6df84f909c2334a930c79b03593fde20184a69e1f0ee404c8ff7026a11dc787518f84d23dfa787d18f1e1d3d7627e8f5ca4bf078c2d7525d87e20f3a92dc6dd0cb919363268436858309a40f482c0a4b30ce4083525786fa180a92ac38102b916ce34a86910b65494e0a08e84a4a339742f68344a44f4144913524f809e01341d282c6a44f489c0e7524d89a61072913c2d1244d079e02781e6a4971b541ca8364a493036c08152478c7e19243499202a48b1f84847524385a60b5411e524187f6106291fc55d1efa2bfc2ff8ecd0896194c387523d85ba2a3a778c03b1de148ee3498604a4731a443498756a46f143c20e512187e244823d6c55d0f5948d60228f3501fe3c325b0c4d716c148ce3d2885ea4630e640bb522f89ca0e640ba522d83c615b2915c67b0a9148a643386f8a44f0c9c189522589f2104a72dc0311cb5488e83e81e3233d488677a800f2125487e3a08296a43b3ac41ea521b86f20eba90cc1411e1d485e3079204a42b39ac3d59204a427166c1ea521181ea03bc652520f8ab217fa2afc0f10abd483678d87bc8e23277c503837d0e21482e30b8a6699db0f542ae83fc8acb15941ea4cd199da1b646685209814e06b2903c391240940ce2389032a40b09b412182b29feb04cc7fa48298a3a20a42aa52038de21d4a900c30b061e0a4a8ffc3591d7147f61cc84f902e947ee0df90f8a3f3186c44651f7805a099c03d51b58c5e46d28fac28b011947ce06d83129e9709447a551f184923dfa8f7c28b20f933be2718ceea3db13d420951eb85163cd27adc1571eb604828f4c4d90969479e06d809d0de547961cc84e502e508360ff820ca3c704dc23b84a68abf04940bb41e78abe079a8f0c099026603228efc13708ee04728cfc859233e41f28bbc13322ed44b623b912c9fef11dc7fb51dd872a05ca8edc04500a20fea8eccafd07da15a20acc04d02b1475e1dc83f91101) (ReplayFast.packedGroup 6 0x1d3c28a4acb8afe2b32564cac9259a2b2c2ba8ad0a59b16342c18b0890bb217434f4ac98b2615ec2c28ac8a5972f6434f52c999c614ac66152c78b423b42962cdbb081636d2436c5eb10d90f2e2f48afc81d33ac401183cb01d2113a436c6f90c6a2114436452583be14940d252c38bda382a2c7c58f258306a469552bf86120bec10c52bd84d6395e3af82411cad47660218feaa07740ec209509fa13e1bca8e4c28f012145d614687a49f3f20ac421485d97b218d23eec731069e0e6c3ee9174859b1ae436d885d05990e861949156873b166c7cf42ef87420bbc1ce4ed38cce3b4c5ed4ec187363b045ed4e6d805207ac736466f8cde2f160f58af183e634aa337cbc503da2e6a2b4c6f515e107fe2b4866e83cf07fc0f3434182f60d02677c15f19dd08462778210908f078c8ec42d585aa211a841c5012105450e12091429d23026474850b3801e40427fcc32321652d8e07391c881c7038c7fc484995ce2d8a05cc471109100de01b80b8a02f100c80b52bb8d8a101295cc0ef252d4ade3b0876ea56b1ddc0f98064a1870f8486152b387be21923d1c0290f454ac60779294a55f051c42c52ad8c52104a841c471210541660a0905881a3010c38286030bfe09a42a680d0a22b135488a52ab881636ea954c5031b6d4a9e000875ea54b00a40f5805e8d1b14d43464b0383d62c0a951ce6b000a3d827dace8d00a23ed2950c11504754a7e12e85bd00f610140098117047506c612781b0a0571854815529d8aba3fb4941c5ff1d9a3d62785c3991b7d06468fa85c30516006400d8405011e045c785405380a602741e780e70de506360c68191066204228e4c4c10201460615589969d933c340229180962f2c5c7048e110c56361a58bcb171b0a18746c54b178c4a18847064af3a23a3b249414af195e62bc458b91c895e71c74392871915e52c5e39b87210e5a2c5a94dc3070cb6112a94cc2bd065e486a899d13301093ede1358fb70ebd466e26f919aa52f049c804529582863bc2949c3e10082430c7c8cf911eed4a462fc81e305b51f367dc87cd23493f1e3738fc6a51f0f647ca528d825e1dc2945ceff02354a1e23e90cea5031efc15952758c1e453a936c60f1e9549960a5909ca05311e423d84030e0a41dc2f185ff0dc640a2927c4bd083548c60228090a3ff077c292856aa02b1cb48ff41f9859640540fc464d8c7e19328e9c65b0c8e10da8e7c42f1b69037606d80dd0115472638b89e29dc311c47c58ee11e25471630d8e77208a104a8c2c08d070a022a8bfc4bb080945f63739076a28332642178df0a27b13c49185121934e267c1518998a23f2b9c59f511b80a20f4272bce571efd4416323865b05a20b5c21b80cea1fb00ec8c242d585aa0b5c1dc9140a12f16dc839504b87ce009c07982889d070fa47414aab85ba2aaa815ce6b04da1eae3d582b0a03b03bc4b04f039e06104a7dbd03505593e9e16a82d3212d3d6e479834911fd3d5e1c8887e965b09341208b2c9ddf16f477749cf9386273c1a889e29e8340d47a54eef85aa0b4c12e823a836b066401581b49d172c641ee8b3a95cf1ff42038b468ffb04dc3fe49b188fa3d6a3ecc31706921f6440e47ff85f20c1c08547fd88ee474a3c9c0c90656033a346c53b1f6d19be5e583e517a115a61f483e71bdd154e0f880628aa31e4c0314523889611d6329904a888b039c22540b1a03a02c216dc5230ad10b3e2048ce2858714ec23a409587b22f2a039c0950066402c53e857700e509c61238f7e8367082c29e9264812b01cc04a8e8b036641b40f7c40719b906ce1318ce2812b3a1c03990e900ce025474581b304e22f441ed90e9077e019c1fc8ba917a6098c0f78bbc84e3019c5ce41b3836629341ee83bf07f238246af8db904c607be12389b0836731848038d2a812b3a1c03990e905863a2c04a8067012f101c5e640958ae202542038c92812b0f7402080ef004e3f543b487671dd21dac3cd87e10fe2439c84784070d1a154c2a88d271ab60664777800d0bda09c41678097012a104c27a84e3088a1ff43ff882305ee0b6c0f781ad036608fc296866f15ce01f2777ce7b0332089c1238db49d17102403942c380e6019c16183dd16b710245ad42c39d0e01cc874806708120b0c5adc13716b50b0e161813700fa098c64c42c380823f543b48e7b026e01f403c823f04c600446968d6108ee0b0c08f4b5b80fa098c5e940739d0e01cc6914b59874a0b22573c123016929e6020917e94d33ac43794a5589f2185c2094073968201ca243c61717ad0b0e19e913c80e701cc6f290e904c6355c03e807b001e00cc09b8ddf00ce2f240148cd9191e03bc3d18de30246066459f8db105ba091c52a8787016a121c16182691efe1ebc3d8879d0fa606b41b281e907160b22161c2c5058602441bd91c894ab06643d087b3035a40ac7bf49af935e44944b14a4d805207c4745483988163372039c83100e520ce8088477026e004400a91cf0de51e8e1f1804103e2441477c46598816377a039c0730cb107d619181f48cb31e8c033810519862e4466c8cdb18aa03cc8748cc50836092432c800f009a01e466682dd1066337421c8a549067336c1df8f7309fa12746738cdf089e1b542218a7880e701cc1198805881637aa039c7a300ce04141df883300e608cc3f3c40b192501ce03982330fbf)) (q (ReplayFast.packedGroup 6 0x45529a6c6811105160e2c1888ea697006c04652519cb21f84928534980d64b228fdc57b0afe23027abc593117938360ed856e91f7222c2f58892913719fc0e7433f91d20d4447d40bf893602fc21c40bda692005400d8de9067e1dc48808f571b1620c4743900b1cc63274698810d1c2236fc70682dd0a5623bc05e91fb00d50cfe19f8ce7113630e400a90111bfe006c8e88e0709b20ee46ed8bd7011605041e28df491370ee46ed8bd711360f846fa489b913620c464e489b97ae0cfc67383ff003e028401380ef1de2050408d81371bfe37d40828439085e226a9a4c0151eae362c80593489eaf0cfc673829d067e3d5a9a4c4091c213d5e6df83b31ead475e43d834910f9469e2b883f511010cfe19f8de9002a3c1c2038dfe92430ee43e0c58723ad0cfe20d850507760ee42248ddb1bea4bbc7034319924624a41dd83b908da116c44d90c71241071e23d91a6837706ec0e3802281f30cfc3e0831881ab0354192846101f21a2292ec04b24b9491623b8fec900311bc9228800a68f010c0a18083268b3f9c797528788964a1c22653438c52362a9a0d3251d2a17fa0ffc1ff267f2f241f58ddca67b36248c0d31d186d26d68c089b4a6770c242b58ecca673456c0664ff7866a3fda99bc6bd0ce61cf4375533586364b5a32dc65b16454cce1c582ab2241368636186f091c7238c39688e098973684625806717d9123e340848f0847108c21b51f386620de48f9831301be1342998c37b06f2023a997c6610e561a22980c2bd26011f1e16587c71c954cb639882ab07353a9e0738ea68a97127c2a54f2583063c92995c32f057e0eb2994c58503563ae27cfc327075918d62f691731f3e18d28b5c47109493ede0218fb686330c648b5476388162fb207bd07f0ec603da993c327075d4c962ff81e30c054c8e8ff856b077a008a90ac5b70bfd18ee6fd92cf1a4d14ce1c98243242914c6298863b0a6540de0a19036a6433cd40ec91a0a63f102c6c0531d84d609bc6b1504fa6323a027fbc1d923e53e467ef8ff685873f1c161904e879b1a5c34a83cc94f33e4453c4f838ca619043668f82a6370bfc17d815c85c302b4170531988e61a3298bc327065e073a769c31b1da54c5636e86e31e513dbe95f8f6e847309742de828b231208e400c80210122045c77e484184822102989c1eb0052262a788c7730a6d154e1f48552898f1afc7884445898e11120fac1d3054207d20e0c1d70be2070205ec0bd22494c461bd815ca61f16dc355530d84c601da985d1bf03654c2613486f50c05187e316861f1af242846dd5307849e35e2982c24f03d6260a981c13315c94c0619781d904314ab69568b00a5ff46141494fdf88063f7c7fd52fd805a03a297dc61503e644da97cc54f108309b442052f784ba462297ac54f02f309b40bc52ad8ee602123d5c7ab228539c612e9100931700ec58087731ced260e307913681b3036408342779ce209da276c4ed255906ce13081b292fb25f44c582ab13054bce1bb874d076141e61c386bd20ea0a5c37690970dd52b4e39e90748ff7199422b8ad30ff61a223c4c3210cca058c83c87891dbd47ce1c291f2a46319b41ac82ca8f8f208c3e3506f8cee1aba5aac5bd04ba41bc2f24ae58066465a32dd23116aa2c2c9188b5516621954323865b05a220c47438b2116522cdc16e9081168e10f437886d915ca10bc5a15231966244ce0978fcca2630b745224a01893210da4fac3d7083105be898816e92eb28044fa846112e942262bd888c9e2b14040a88f149ebf450c3d9877b1cf12c3e1c982b2961b09bc8994b0b88122cfa4e9c52b134903ee07d87b8939b27341a489d289e313b42788cd8898b13147ac46cf8d9e3ca2584cac509162b5a57dc3f302192636341854893131804386468f86fa1c3a2c3c68f0b0d219e1bd8379246120fe188883e8e3f223443c82a110e917be2f790888d17118c38f868a8b1b26244c6858d12f91a2e34e88670d152be604582908acb01542b24af787fe128a569c4b10d412b2e0ff8de293d7080c2da458b8b163d7c6dd458b8dae1b546fd458797a237541ee8de28b030624085457d8a522b4c56542df85be161c2be8b090b222c2a2bec5810afa2c322c3cafb15ee15ec57c42df85be27ac2c3858b161d2b4e2c68585117d2b2e46089530b12251a564cac915a62c345658b0aa5e3013c04652ef88862212976c04f01152a8e0958aa2a5d74ba46c4860d1af94ba6313860f1bcd4b9e2ee86eea34f17042024feb82863fac8d3919a9f174264068844108063e2a972c13d209d393676690748a7316f412d88510bc617942a085390d863ca432e847f08091aae3558e4d0ce61782971c5b7026e11dc13191471dfe1794009827720d140860a19020a2a301147a1806d00de461406e9150a5c33aac30252df837e0e8296ec6810a8d4b6e33f82eaa5b3147c2a352d78cc6161434f52d582ee1e3c404848c86eb17bc38e83750d3e219c37e52d38d8a1c2a968c1d90531496e42c808b009a113a806c49d0ddd199e3338bdb201a2132689c5bd04712e8e5d18fc50dc614ec2f34ba38bc6179429d853524b506de014805a835f06dc00281ae95e32fcc6898af117452fce9688da503d62fca968c1ed03e22eda967c52b1bf14b3678f8dfea5930ee41fd52c1a5923382568c5892581069629081a4959b) (ReplayFast.packedGroup 6 0x12ac17083210e721cdc49d8e53097e22bc49980d7107a0d0c49342e18776251c4a9894f120223d439d851d062e0d24338893d0a5a20943b28fff01420b8476d892885c3028405582e1114a22a4034818502090e8614b88bd26d202f217ac297117a02f49b4823d0afa0a5c0489365017a0eec34983870d7a41d476b8b31223e0e648dd8b22852f08f445e857d26ca02f420083bb116e0a5c4c488c70d421a4c35e85e30a7a3b5c5948b311f4e2cb214bc8bd116e08f405e8913052e3aa448c4297917a08f445b92df11d2177c48786711226024411285cb017a0ef41dc8e4f070e244414b90750a3a17a4296881f104e155417882f507423aa448a43a189560eec39a890d097e242c41e8909068719f4500423d917a15f405e823d0be2245a11ec8bd113202f2048c8bd017a024445b823d017a4d9445e8091116e0d0c34888b10ce622fc39282a3118a2cc49bb4343916e22fc39b88c0847b230c39888be825b1a4420083bd0d861b8493140918afa10041de80210122490c11e812d0d22169c2f88f630d86498a096c0910802008411e883b117a15f411280bd077a0eec09689150d423aac752834309562cf448983a10cfa1cd44748909121a0c6c72984bf115642bc48546a19232244a096c57d117a02443c580bd26d21004010823d107608949b280bd077a0eec7558ea5068612ac3008b3d0b460e8433e812d11e6254c48d89270e72119c49d907f1ca612fc42588af12663a84350412d87fe1cdc39d82a311ea24f46bc8d0b1ca63b5416e812d18ed1e2e2008021047a02f446c878b11ca0d0c46f86010e6e1684470478b8e4a237a048c8bd0afa4d9405e8091167a17c4471934b070117c620085a70bc10e0699e8381263a09cc6a24381982609b460e4091817a4d9445e878b003617c41698ff10faa1b0c1868381257e3ca4048928d0ce6246474b8ed512253a5e1dc8d791b5e353c74b8ccd18460e647db45f18f1622f49b083a126ca02f48c0887f1daa0e4c68585f10e763d6a2f8c01500f204e40be85f118ed46066bc887f111a02f439b82a311c23aa619b8e689d2f35e46a782411a311e2e2be8e970a7a10042f08ff105a602f43ea86c3061a3ca4339878a9d2f15f445e93651d2e14f420085e325be3aa27abced51af20e646664ed587260e546634ea990fe223443c887d10f60a8c1a48d789d2f14f45a7c4010bc12cf620086010b3a178245ec875065e22f24c4c4010b4e178a3c5c88d111e1c7444945f185ba23b22bec0bd0be215f459e838b06660cbc4c4878b11852cf605e891726f6226645f88b70e62230a2bec5f10afa08949b28d85169e2d4405e8401077a005400f86e11b720e4c4c486191c1617fc35e8eb71d862cf445b88e912120cd476a8898967b005400f832f066222cc45c8ed51129262645f832f122517c62f880bd044a4d946c28b4f16a236e41c983bd08021b8475488bd1226245430c89190e6a382c35e890d238e1c3c76184bf121237bc22b890a917b4d941bdc3ff003e0ebc1bd86ad86ee04822f8c57d044a4d946c280bd08021ab42f285e1122e2cf418489890be10ad681a82b48c0f0e4c6dc45f1917a1004010801b06f20df41bd8377116223143038091047a17c48c0478b8e5223022bec54d044a4d946c280bd0f1636e41c9857c8f170ef41dc856b0d330bf474b457d877a0ee44888ed1116d14e625f8448844b15c420086ab26ca02f4446862b166215c429c8225077a0ee47ab891712321e2c4a18ed10afa1a644874943929e16144a14f578ae24d9405e888d0c5618446c491c7044a0ef41dc8b3d05fa0cbc2b58f57129d471e20083bd07724cea59ed365075d08969be937f26ae02f49be937f0b0615349b28401044a18ac2bd9375122a3b3419783ae9313070c10d4225817a15c429c937d26fe160c2a69365128a254c489869b065e26245a18224931302f420085e512aa070c38b8f970436255c18481d9131114e62008b05167908962ef88cf238e19ec20083b91e521e2c94c85390d864d044ab88df044a23fa9bfc5710d5a4dec19989130afe22da9bec57108021aac34c93578aea15cc4a9469987164d9405e869926ad4dee19b86aca6af15c41dd8953122e251c31589190bbe2cc459993568d330e2c2b880bd07761a6439b869b0e42245c4a289570bbe1a4c35e91c7168617da9bcc69326ef1af47945231862e48c2471c8e311b14dd61dc8d890a9e35ea2c1c58310e94dce33a8546967b0ee41de8567167a2d445ae854f0c222532112c2250be2358a356c4011d521ab433a85e08f1710041de86e10f154dc605e8eb722b61af448c536f802a01ea9b6c4010776178c46a86bd1dad13c62788ddf09f2337248bc91712aa254c3968912a6d7006c15d808c8e571cac49e893f0e5224ea397c2dd19251cae39589550e6a2562395c72f0e56254a858d0b1178e2f2c1ec8bc8923f247c48e871912354da648c89570e42254a9b3c8ed0e4e23e29b2c0152015235646a88cf0e3a234248cc9190e4a1cdc4ad5363a6c61c94398895ca6c7255c38d8954a6c30ffc00f81209233246438e8914922f4d8448b872912294d8639b873112b14d7e39b893ca6bb02f49adc88f0e5222429acc33307614d5e8e386bd0bed4d561288dbea6a73b44445535187760ee4447846d08b621bc8638884a69f008400a801b003e)))) (q (q (ReplayFast.packedGroup 6 0x25542d8873b0c46393c49f8d23011a126c112850b09fa30240768cc31a52010c7f4427b88c6247433883b1062e05ec2418871017a0ef41dd8469093624ac9b182bb126e107c22a84310ff21d9413d919d1d4a229c48183491dbd11a605e893f0e762552231c463087e230a231c3b1062e024405e81a91a5a118c695859f12aa2544155860b0df5118e05e861d12a90c6e0c183b1012202f418d873111e606a42e98d2c8637060c33483b1017a1ccc398817b090621c41dc936311e624ec45f82bb093610fc49989271236107c22a84310ff21d9433588a31d1e0c6c6e74183876205ec4388091017a118c1de849d030648ac49c8739128d060e0c189390e4e4cdc4a54463911202440c183c1911e02f41d8872d11210ec6069887e874316ac0e7417b817a02442c5817a863710fc2d0891b0782253215dc3bb077214e20bdc17b112109ee04881831292005400f8677125609ec4538225267202ac64c852b192e16ac6488469123909ee33b892b066e0eec1dc86b3218e10fc2d08937123a254422a83c11b9d08964538015003e24ac99c8eae83070ef433a854882f7024437740f78fce3262069c2bb01a6061c00f83ff0449034e07b80d30742024405e86ef0b16255449f872312b903de15d813d06f5034e15d837b030605ec0af827b0ae2024405e872b0dde04ec24f8ebb0762118c49e88ed113e22b4491831b01a611ac07b44638e6a223a1d8c93b115e228c4a9892711e6034c18d846301ef02ac07b43a181224cdc19980bd07fe41bc250858b11210dee00a8078857722341d9809107fe007c1d082bb06f61bbc1d8936b0836468c80684e9023d14b601080150cf6226a274c3ff003e4bcc98d811a87630244377852d017a2354298837d09fa41d21bdd16707410aee04880bd06f613a49ac80bd01220dec2748401160a447c1d083b304f6005400d83b907621f2c17f821326de0aec03586030d7a1bac33d83f713d514c6465873511a114b600a90dc89d310041d7c37924ad0e8605e935b06660ffc00f83b11d8e1ab21bdc37b0c46182c6f3437b9bca185c70743438b9a233215fc40b1b0d09ee00a83af04f60afc03d427b817a024444683430836005400d83b904f638243058e0b238e0dec3e5806b248109ee05e8091111a0d0c20d83af077a0ee430e86111c1e471c1bd83a1076209ec199856b23f6222a1bdc01500360dea1d7c091162e22321d0c401077a0ee48e3860107420ec21a1c3430c3a188c6f143439c1218a46f241fd918624744a4858f11ed03f64a285d512a902460fe80fd012207a49b2834307650e8617e856a8687005400d834308360dee20c818926910d0e00a801b07720c668ea87c085c70de414942e1880e349a0fec0fd080207f42f0853b05c20ccc35742e183fa03f49b280bd0e560ffc00f83b31dc608960c0811a83fb005403d80fd22ce4d9407e8699012207a42ef9051044a172c05e8401077a008400a83b90b5e07f42b7902d06f2486c99382f9062a0cc498b86e106860b844a589450e3a251a170c3bb035219c42988d27104a20343b2884d05c602841708ed906310d0e47988f50e3a23e218cc929124e1c7449642e1815610bc35188a483fb02440f485df20a203f40fe936508020ef400a801f07720df435e8e4f264e0ebc14b82f906621b8476180cd06320a844a288f311460b844934319802a007c06688dd11ae225c46d82e183523aba11ed101173903f607e887e83fb100411e82e10bc107de0fe82f103ed0b8611e936516662cc407e809103d202f420083bd0042005437082e1121e244c18c8d0b039e3adc35e8fcb0d410c660d381a926e223a2170d36516622ccc1d98d79077a1004370823d017a0dec010801506660c9c98b83191a1508f69b28b33166208946c280bd080200841dd853d1dae342c11e85df0d8635e411d8d45048e4db42d28343119108f611e9365068508f605e80fd044a4d946c2823d05c2246c48f8eeb26b90b869b282251b0a0eec29d80bd077a16949ae895312aa1c5c4ab837d1d4a4c9c47f88f306a235e211ec9070b4a245a07ec22526ca02f41c580fd047a3614170834305ea245c39885a512390d0e1eb8343083235f21a1c3b91af60f646bf42f5922e169448d42e181fa2d3a11ec2f5012103f61129365017a03f43038d8481fb4d9405e834301fa0b4433f823d1e521af41c59368847b2ccc1c98b3881fb02440f4829726ca02f420083bd047a0e8459c82e11af21b841cc8ccd1b6613a407e8439190a473c44144e9802a006c03543a1812207a414b834326ca02f420083bd1daa0e4c5998d0b0dc20c666c083bb1afe13a41d083190cfa10da18cc0150776007c1dc80cd019e431c0c2893d0632115c49743a19afe360421c83a118ed0d0e04881e926ca02f420083bd002a0eec00f86910ce639a47e58ee705f20a5c3708437019a0d0c1c98d811afe31dc68583a1885e0b7447543438ce60eec21b8db3190a35e48e782ab124d0bd6155888c85c335e45de81eb1a310a5e01080150a7a073a096c12d117508f65988393166d04b639d88be812308f404886730d220a5c20083bd002a0eec00f8e691f963b9c17c8337112a1b84459812d086e22d445c80cd069202ac6424091852e08f4048857d044a172c05e8401077a0eec1dc82f50742393c1c385e30b5e16b483a917b25be) (q (ReplayFast.packedGroup 6 0x4b47cf40eb8b4e07ea06bc0d706fa016438481db0e862244075887e83b71a4c06b8303077a0eec1be80590e0619743838891073e21e206bc89100b2035c3a3874503b50816102826f04da3052102c58f1841076e20d80590e2a1a4c00d8021002a007c43c888d22aa223c9a8866103b60584102888b09561c042f6857b0d3a212c42a8827103645cc444840f00b21c541de83bb16ca13ec32e84852699076e330888d00b21c5420083bd077217a430081db0ad615c42d1859d0d3a22044448853082217344228630840b198402c8715077a1c4c7d0864110fa058444585ed0af61a744258853104e1f3c422917311120dbc43b81c31f2e15242d485cb110210443184161877a0ee470640d7912201640ea84010042005400d801f10fe21e444682a3040a035c07581d70e861804445841b22aa17b46cc84e31b5103ae43c888d05460da402c871508020ef41dc888f0cc20c84075860103b615ac2b885a30b3a1a7c5ec831c81d70c8433080590e2a3e8443e834f0fba0e6c44487db1c56213c445857b0d3d035e0ea887f111a0a8c59880590d260ef400a83bb003612ac38287011e3e19741cf8743098612fc4478873110a03ac298832102c2035c036888110e202fc2c8883d110508160ea887910fe22341518b311122016434983bd0776081438287010cba0e7c2838cc6873f21fc44682a300b207541ff8021002a006c00f875922aa075c33b888b0942220c2f684851b4d081643c887f111a0a8c1b4805903aa10041028f23073e1d640eb86011f4221f41a78d78873f016438a83bb07721d0c224888f110a1984190839f0fb6213c344869f08be469a102c1d5198d03ae78f86930036007c1dc83f507ee11741028069098612fc075458f84e63522236c5a30ad511761dc841b0eb216ac1fa40d581aa1174497846d1269035644f88a508b62272055c0ab01a916061bc83ac88a30eec1dc80e708a115f6336866111e91176230845d127915be2ba90148a730764046452f852a0dfc428451d802a3c9403c44e9877213a224dc021002a006c00f849a89d301a41fc449b90fe45540b5886e88ab223c43e83210d3e0d9c1a7916f109511161dd83b901ce11321a1c949121e251c80a88ee8413016438a88911116223c444887f10ee198419085d50a3a1a7c860852e83f710041de84450cea070c2f2854281fb03f44698343119d03f607e85d10b9e25220eac1d5112207ec10a82090a610c762b8888d00b21c541de83b9111216b42e6856f0bd218ca104c57100b2223438a829d081a10642d485ab0b462224447888b0b9a18d431b887910860af4427887f06424b5a0fdc3b903f6490449041fb87720ef40ea8ed11116223410481fb0af615cc4478445111107ee0ea83b9077a3b44448888d080207ec15c88770bca174470441fb9116223420088790c024b0a0fbc5cd1111075614e8875112207dc0e9c88f111a0ee47fc8593109621a40e981fb00ae14c420c831d07f5074e02c8715077a0ee417981d303aa126c43c888b11262bf42f4907a863b3fe442b8eb510a621142c986610646016438a840d0836106442e86370a0617a42e688890b3623ec3a38fa110fe0c7443e41f780b21c5414e84e90ae222340fb8531081a106c20c874f0e86167c43f889308aa222a298c3b907ee42c444041f78ae221d400a801b00ae01bc2d2859f1112222c33485cd03ee06a443d81a722b507de3d381f689d3005400d83b906321ac443d88750042005400d83b9111a10641fd806b0a8a19d444481cf15a1126e1de83b903a6075443c8e4f111511a61de865f0cd219842a4894683f70c8c0fd446386b20d3c47341fb83f63af47fc431d863a0d9c1a7932c88ab1adc1b6886c888b0ef49b94431880641aa1d5c3ab246904b61be812c883f019c99041f58b2607d220bc28325e10f060338bbc87630cc42c043ab9d92105a1b7c35306dd0dee01991e083cf0a340f34377884a111218dc37d243d0bd617d83aa81471e7405142bb8b663db213dc1271fc1089627f8ee083fb009c8d641f98d22491a0ebc3bd07724b1a0c1c1d710f105ee9a7818710e104b620083ff061a0ddc36740ed8e3a1c644ac40d38d86047a048c67d077610da02cc05902460dea02cc059076205ec43880d3017a024448b87370e72127449d409180b20ec40bd8871017a024424e8225127902461e08059876205ec4388091017a016424e933703fa1cec392894080b304b407681a70762034c04880bd077a008400a83b91f96073c44886751d3e1cc42a1919d129a23cc45188bf0ae20bd40ea831706b219b402c81f8825b3f2c05e83b103d204b49b18ead01da069c0bd848310e22244398873311e624ec4a286712462126c15d843f0f92249c499891b0fee107c22a843081db03b48ad80ed076205ec4388091017a223c3968891017a127433f8eb3030503b606980bd01da245c07683b102f621c405e849d044a4d7c49d42258e761ce44a9418383062504390893c83071ce4393895a81db03b40c1812d90e205ec24e83b1017a3aa409641fd92ae1c9c49d418381da19cc438817b093a060c1d88091017a07f432a86ea83fb19cc3488f29266e1b0c9b381a91a320d2447e8727120903b60c18529076205ec4388091017a0c6c47b846304f6230c0fe81a91a5a0ee446181a91a4214a41de801b26c6) (ReplayFast.packedGroup 6 0x3c8c18c41fb83aa361444681fb017e223a0fdc0690b2621d20ecc89110f60d7c43841c3a592106449040bf838602fc03481fb01ae01643a7841b0a6102fe03481c303f619d434881d5077a0eec598865d017e3e5c2a181a703b102fe0e1806903f6169405f41fb8cea005400d806f00d616942a241d98386076420c85a525910766490806903aa0a5c68541c3838601a40108015039e10042f081d503f6076468a41fb80d207da0e1c069004200540e781d501ae0ccc77580590e9e01e41a081c303ef21d443d81a91111070e20085e103860766207889083870ffc266801b0042005400f8d43112645540bdc4af10e503ae2e68daa81bf100400a801b003e0ee499293230bfd035e43a888d055621fa05fc4190a6101a6448806901ae037c03480bf1121037e0e1840e81af01a42e5889100b2035c0ec81d5077a00541dc80df2602086419b84690ea6393c03d826701fa05ea06fc0690b96224406b81d5002a006c03d8267044608bc0fb80eb021a16a4234857100da037c1bc851c83ef22442078068817f22342e8887681570ef44c64069880202ac2f085e500d20ca4812406981ae100405585e51122016405f85e101d61d4c07e81f700d103f61178ff080d301a46d881d51122100405585e101d615f405f81fb01ae01643a983870bca076c38a81d9077a00541dd801b1cca2be47e980fd088a1bfc76b865d1ed21a0402b839f0c3e36e20bdc22302f507ee16882d315ce07dc6d8417b911a223c445857b01bd02ae05580d703b207540fd817b043507ee6dd80bf1122016406b8015066e0ca43a981f71fe208bc03d417b8156035c0ea936f04ce08bc0bd936083ef118c19f40df80b21c5406f417b83aa035c0ec806901564dbc10c85711092224402c80bf03b6005400d838522a616ac23480590e2a099c111822f01bf115443f40bf81ae07640ea80ab065e086c9808401017e17842d48379002a006c28e806c817f0764197821b26020de400a801b00f2147409183ad00da05ec2d593511be102ae44880590e2a0ef41dc81a7015603ac0e181c5111a223c43b887b06ba3ae42b8857b26a502ae034889100b2035c20083bd0772178442480ab017e037c0eb8e4f0ea5076e34886930ea5074630d81da81bf069c02c8715077a0eec446886f10fe2224445831f0cd2392c412880d10461d94426886324624b5c43d888f0cf206fc348865d10ee1ad41ad40bf8802178403481d5017e361c70791f91bc902fe06b81a700d222440ec83bd077222240fb80bf0ad502ae03484010bc221240d3889101ae07640ea83ff077a006c1dc833501560de407e81d1011646cc5828285111221cc06f888503ee393c8f988930962380a0fbc669111a17a402c84010042005400d801f0bfe222c3a287470ae6392c4479155105220349a882f1109a4cba0e8c84908023fdc34a8693160a2db447d888c81fb0764200801b15f23f4c5828ff6815701a405580bf841e14c2055c01b00d210042f0884901ae02ac3488ff7011607640ea80bf0522471c14a40bf8156008400a86b104b20742055c06908021784424805901ae07640ea83bd00360ee43a986931c9e0e1c7fb808b15f202ac2b884e905bd02ae44880590ea61a4c03484010bc221241de83bb03aa035c1c392d10dfe197432f83b91c9e069c104887f0446016438a822f08a901a602c80d703b207541ff83bd004200541dd801b003e0ee420d84190a1e0c7403483fb0b5216ac3a98693070e02ac19a87ff020a042c10c8ff701ba2be496886ff0cba0b9434381d1017e08bc08f40ab911a224406b81d9083207ec18e83b900d20fec2b885a90b5602ac07e81a7041206fc1a1866900b21c540fb8911122a23a472590c1266907de3348e4703ee253c47a83590f8d07de33480590e2a1a7c80a885311e2208c72540fd834e03f40df836f0b9a0d0a055c88d08320ee403483fb0b56223c06b81d903aa01a410c83151122106402c83b907f616ac20085a90bc211a418e8753070e15c47b9841b0a06103438a869f10a621140558a770e2617a40fb86308157213441080d703b20754034821906520be4448841900b20ee41fd85ab080216a42f08469063a1d4c1c386930ae21c541de83bb0d0e3a9432e86b50dfe0a4c11188890b9a1b6c19f80590e2a1152034c31d07720eec20d889100b2140c22480d703b210640fd8f73081a1c540ea805707e601a41b4821b05f60c5419b83290ea615f41b98afb1f2e49c42e587130bd20e7c44780ab259618c2055c57b126223c449280ab11410e7e4a98933114623cc055892686e7035c0ec81d508320fcc1b4821b066e07ec20d889100b2140c20085e1073e0c96192837312a50e7e1cf840f91121734446439f87720eec2248e1d1c8a4bbc71c4373864a25342ba894486d3106406b81d903f6016420d81d508023c841b985ff0e860da21b9d1a105290da60d3841907e60c7406b81d903f62244200936f037e070c2f0836906df25344898953128a15bc4794369864a0d0c2e68e08864b250c2b9857b128d0c7620d805901ae143c0ea832f0b0107ee1de83b908d9076e9758d8681db03b41b981898d7604b69148bda81af100406b860302c20754448889310f2223444580590e323b74435882b109e45cc44480eb0ea61d4444786610af61a7c5ed832510f621bc16886830312))) (q (q (ReplayFast.packedGroup 6 0xcc7fa811b1d22057498d80db01ca3f2417480c6816735fc6c0842f18ed000e05a80030165065698d8fc302b9062600a81df03ca008a0c1c0151eb24aec387417b87ba39b20b4c3e921d905960f68b9c82c32fe40f68ba68277005427e84050b8a3c0480b412d846e3a4c0d140fd880e37f206fca4d1c1d035e5e28d8481ab035468582511a310356129930681a7101c6ad40bf880e37da05ec4071b01016622180588157101c6e8409188122f4a034c4071bf10166021881880430bfc79d401f99e603bc658401b8c42183c6e5401580b20054069806908020ef41dd87150e921cfc0e0801b0a9a17fc00f832101220b4433f80bd017e223444988fb06da00841cd80d5262a197435a86c30df221f4435834b109e21dc0bd80aa81ab0c0459a8b6b22ae082c8b081c90b5d02fe2a683bd0ae2160c19281c50a8d00863eb88690fb6213c0e0836d003e0c8400d8069002a1c5434f86390cca1be42f58021124d02f604881c100d2034c05e4091802a01a439f8893003e006c2a681c1002a01a439f871506da02440e981d90d76223443d88fb0af604b2048c01f00361c54048887b017e21ac427908917b502fe0e0836d003e0c8400d854d002a01a439f8715111a23ec43e857b0df22f6c760863d10960d5441388770aaa45ec0c1409183820db400f801b0a9a005403487490e2a21ec19083bd0692207476087db0ae20c943e2867b0a8e069c8b4401f802a01a43a4888e803700540348749111e223400f801b11161a5404880bf03820054034873f0e2a0ef41dd889310f621d41b68bdb20c6214c1aa91d70f5221dc16986c322f6197443c867b03ee07d205fc091017e070400a80690e7e1c5420081610b3a180c06a887b111221dc1aa932881ab0704034917b0572475c6bc40bf83820054034873f0e2a034c06b81d302c20764449887b0bd20d9c0c440bd81ae4b7c0e94091802a01a439f81c10d2a19fc1de83bb05a2197436181d70d6a1c541dc8091109621a444985ef0df20f2c43c409180d21a5433f83bd07760b4432e86df03820c8438a869f0cca29dc44140218932024200dc01500d21cfc00d401f802a01a439f85710037037c445401581a621fc01080150036007c8aa80fd02ca01a409d849f11060ef41dd80bd0dca1b7c06a887b062e02fc1a4887d05a60444752865d10e6224c34b8691110a1fec44740bf80d2059436f86e5017d04ee0b2806907fe21c4251867d03aa02f436f80d510f60d5c05fcb37017d035603481650dbe1b9406983bd07760b4432e869706021a4496d81690936035409d849f032a2c9a09dc6910d2e035457b813b164d05a61ff8ef31d9505960b48021003e005400d915501a621fc03d807900d2106c446873b017a48e40b2887b1de64b7c035853082cb034c43f888d0e7602f403481fb02ca19cc0e141fb80d2005403d81d9069207ec6d841c381a621fc03483bd07762cc46bc865d06921b0c43e416981a621fc0348015053a3a1c805816922b61bbc99b867310f61c544498da10de2106c446836d10fa1ad410440ab815622220b4c021003e005400d915501a621fc14e8069111e1ce405e816510f60b4433f81c282cb034c43f888f06421ce49a890d910ae3ad40b2881d10e621f4088887102d20d5c1774209869220746d88dbb0fae18348b141fb8c4e36ec573931483b301a443e888d22f60a8c43c41d786da0d9c48241d581fa221a0e9c877055222320e1d3790ead0706069887e82f7198c2ba869e81fb034c43f873b111902fe010801f002a006c8aa806907fe0ef41dd93790cba224c78080bf1b6d03b6180830d0759034e00a817b01da01a420083ff077a00841dd801b003e01643a0874d0836447c44191551126223433e80bf01a6197434a8b051e0203f2069c3ff003e034a0bdc06901da0eec441867d093e10da06fc3bd0772037c2b340ed80b203b40f48069077a008400a83bb0036007c3a0874d0e9622344499155111e164c1918665017e0dd4345887910fa0b4c361917b10ee05ec98a865d0cf619fc296888903ee173c696417b9126008400f80150036455405f888d08020ffc7808b05077a0ee457e80fd91f62d9a05fc0bf02f503b603483bd0042005400d801f10ea03b418d81611116223447d80590e2a1d343a5841b22aa223c9a886650af61a74425882710d203f4444867b038216a45b48b6b262a150a0e0c0690042007c00a801b0e9a455418d88fb110210446f340fd82c2222c034831b1126006c0e0908710f20bcc15e837925a21bf405f808a81db21d403484010042005400d801f111a03b406f85ff03ae168c447841911020164233874d22aa10446ee40ed80d21d0402c40bf895612b4228888480d302fc03481d28157072405540bf817e0cb433c883105d501a605f806901ae075438f83791f3e005477a40bf80d221d405f888f064607ec448857d10f6070c2b880590e2a45c442687c303b20b2c0d3888d054e21dc38f80d703aa03f443e86b90cce183c31380ed1b62224c3a3841a81fb016438a80fd045e224c13386b70b96199a0ecc1fb00d221d444682a710ee035c38f837910f622440ea8401003607641a8887d01fa08bc088808b15f24c9414a41fb817e074e034887503a622420e1c05903f601a406b80150036070c0358331041207541d683790e3d082600a801b0772) (ReplayFast.packedGroup 6 0x40e463040d981b20bc411e84b1a1fe2f4a11ecc3500820f740ea840d1c1e01cc6dd823d1b0d0bc606c8d2c847b4a9479b853281b3075406c85bd04ba08f47df82f088d30e442af42f183aa1034178846909ea0f6412e905d1ce204145c183f7069603c428c8a6488d339c45e542f184ba41740ea840d00ae0f74020810505e213d407a83f714ca0d2c28c42f183aa37d461684f9081e43a46bf423da0ba3efc697823d1a4a0f6402084ec81b30bc406c84fb096214741ec90ff17aa098c0ea8a7d020a10345d88b8307ee186c234451d896243fc5e544b181b213ec131823f03aa0f740208029096213d47b08f450ed21d9c7748e7b0fc21fc487384130a3a14b42f68f7f1a8914762a18e048963098c6f98a7d09621da473d851c89f7440420684fb0ab213ec0ea840d005215bc7a285431c0a01cc618456f9be601cc61644fba0ba04140ea84fb17962f545d88ba91706186c12080f1146d13ee0ea8543005215bc7a284fb1c0915be82e84b10ed239ec28e8df28a67186c0f5913a8a3b35648a18d7e896301041ee817b1faa31f206cc1d5081a14cc13183b30962147406c8519072a276427a8e36872b11146c583951af1147661683d9183a30dc30d91ed0fde39ec8a18c12896312c429982630a390366016902314fa011479a82931fa60bf40ee80d900d514ce258840d0a6642842acc55900e62f522acd0a116e514ce25891010a3b2f54274cbd717522ef45d88617033214ca258c1d50962098c28e44b180ae4174082804107ba075420684b107ee13a45fd8c37187230b4078920a89d301cc64d8df309ab03c44b544b1a0ba13a2178c4b105e21352263c2fd03c10bc602084c704c6150c17840ed81da076a178cd251a5e342c694861b05e1150e37381372065131e1ee805703aa103482e81051a5e349426383f701ea342c30d8a66896307542a1823d04c60ecc6978b9d096234c430d8f668aab1c6c50345458bba3e422a1c3dd0082015c0ea854304c634bc1d9840d1a620fdc30b8f5715d5150e82e8d2f09db34946988c6109da46aa27dcd8309f63572298c867265514b6952861b21a514761ee804114fa13a2207c40f254913ee30d81c289d313a46c58c771b123f54276d04314a913a627684f91aca13a40e18e1289db4a9477487f108264344274c0291b1636fc30d81eb254a09346bb8cc10ed2066416e926089ab43fc5ce44c79a5e01cc60443bd877a15da25fc32705cd12c660480671a1512be61a80671b0d0c7e2e1831f080912b61ec91ec8947010c95e449f8132126e748832087ff0f741ff44999cf209bc7a0449184da407a1dec407077911a60788a66877b0ef485083bd03aa11a46fc826320ee39f433d8ae70b6e14d42338d271bd62f34236c45f1bed11a60ea840d080230bc5e683dd1a4e00a4234846c890b03bc655446d87ba37f46f583ff89ea3d841ff841288d3010c3f88ee91ec23f544188caa88cf0ccc202446384c60a5a200c0731bf90ffe9288766877b101c1de81d507fe37ac1ec82e9185e3e5420043ff87fe075222fc0291e890ef60ea84070779117616e842f01e2000a22ac1eb21c10ef61de8deb07b237f46c083cb214511462de825d0bc511161c88f0a886f049c0948c8a8823138c9a3440fa086434211bc28b046d10165828e7f063510061b78df687ff16dc5e68d811a4e05ec3b787670f7e1f84873854d1b6a07ac1c8824d055a09a43004365849a0b7436b836487971fbc73d8dfd1b02349c8a18e711ab50ef66c08d271bfa2f3430d817b03d61dbc3df913b1b690dee0169150862f0dec7a3832b22ad095e12b85e48377010c18b4015802a06ea0e3c015038d0eee00a84c687730054248439f802a3e220f0c01503c10e6e00a907881b3005406c437d802a4bf21bac0151d0103a600a80e886e7005494f436f802a3f721b6c01522fd0da600a909686cf0054346435f802a44b21adc0150bf50d2e00a90da868700547934341802a40ba19fc01519f10cce00a86be864b00548394323802a1b02190c0151fe500de00a8036863f00542e3431d802a39ca18dc015080902ee00a80ba837300540dc4023802a008a18cc04322690c5e1398ef682f3090c0bc430d848e3caa17fd0f924f506d679981b485e709cc55241d583de43fc0ea42f187b2136c81d8fb885df16dc06842eb88f23b5a174c0151e1a3a04172c1130ee10b7e0f68f7a83ab07545c842cf8f06000a165ce6725ed074e00a85b71d02425c0e993190ab217847d18e4d2429075620481d4854f1a5491d4297a2063a320eac1ef03aa338a142c2471999086e1239012841703cc62a41d583aa098c8364209848e06d20fdc37d0e8241d20fbc47120c107560ea82ce83eb4a4c67f41e5848a338a0efc393240907560ea8cc683b30e4c15b41d787262af20eac1d519ae05ec3b4879b03d600a40f781d90c3618bc0eb8ce483b3335c0f781d502f63ba43f883dd082600540bd87691cf61d9c0ec8ce52286331412e90db0b7a337c2708fbf19cd076600a87e1212e337c8618cda83af339c2db917d1f4608fc12e8529207a33120eace9b1985074e00a85b7209e3d8a0e4c62d09da0e4c78241c5849a2aaa0e1c26d03d609043d541c187c21354221842f01e620020d1c0151df903966048d211a5e406468240db8c524892063c13f20ba11dc05ac0150132)) (q (ReplayFast.packedGroup 6 0x362218cc04301021fb40efce590702021208ec08307fe0dbc6c183cb077e04747ba81d501063e546bf41618ae231dc6bc83f9024a261208ec3ff06de020c6c18831176231dc9498d7e81070f2c09b83ff1f9e172c1df8083023a00b47ba91af232e08f411f862d10ca358c18c81ed1a5d047604183cb026e0ffc7e7840d077e04742b88865043a0fe44d0857103e6058208ec3cb026e3f3c2e58477077e08f47e3834509f2010c08e8f9d0ef61ddc3df8ee90b5a128c68c81df1a5d04766b18d0526262ea2041c3cb026e0ffc02183bf06de020c316811d005a3dd48d7919703aa08fc2d08d5d1b6e3e7413583912299047604183ff07960dbc09b8fcf008611dc1df8345023a16842678fc703a90476021811c899f010c2678f9d0eee396477487ed0b5a138487644cf975234142d38d64868b04dc2e7408387fe0f2c1b781371f9e11dc41883bf001a3dd47e385d1010618bc26785911c0d020e1e58043026e3f3c1df800d0ba23dd41b78083023b35747ce87771dd216c2041c3cb026e11dc7e783bf001a3f1c7ba804301063e743bb8e591dd21fb420984e10b59020e02183cb026e3f3c1df800d0ba211dc7e3836f1aca138420987ed1cb21f840418085068a0504134854d25c204722d8cbcf254a34a22d6cbd7254a34c22c8c0430b223e743bb87e51f7235048c38bf08b2335bc9498bae899f31b45c7918718e90ffe1e590ff07fd10063bd826b25010ffe1e5813707fe133c01a807f00ee08fc2048d870c5a2f4c2008d60899f0ffc20485ad1b0d0ffe1ff83cb099704dc89543ff9062102464c8bd3077e00341e583ff1c064a4c6f844b1a4ca14040a5908b01c63fc426743ffa4ca0c94280814b01c6132a1e5c3ff079510060f9831887970efc1e583dd07b617ac25843cb8b62101c1e58591079617c42b884070b6210341df8c2f24420fe42fd8463080117ee2b8810d0c7627a21e5c4071b0216c420385f1185e17ec91084091bf60ba480783bf03aa0f2c2f78df68bf7101c2f88571043a2bc46c0840d0ae20efc1fc862d158117c62d883bf096248842ba45ef89c643b22d8c831077e17bc0ea84b10812101c6fd85f10bf6428469385b11bfa401c5e645fb9b0221946fe45f1877e17bc258840903aa101c6fd88310be20dbc8508df7012e324c0778027252917c60218dfb1b020dbc2d08df68b6332ec52685b08bdf04bc2f78fcd0aed17be2f5812f017a17bc2bb919700264bdc1348e5d0eee3ba458182e08bdf101c69385eda30e356a2f5d28d012d17568038c368ba73a6c6c345d184ba42e20b2c571053a0fe410e816482f3153c0bc45cf84ba01f22d6c62d0ae20a7420683bf043a38542d644e997aa2e7458d82c309d1171e2a781ba8b8b3eec3b7417b8486009c0cc81eb02f60b7472f45b38056411a2d8ccb921422e222d6c3f91581169e270840e8b433f8c2718e590fda43b22cec13f0066465c5d44591a142019c2c84593848e066481f4591881231322c7c24f224505964d081f302c9162e3f987bf2275160e0f88f868b0307b489d457d8c5a269a177c2ef038e1bb22bac407185d15be23d831a89f7162c6ff41d19d0e075474d81d0895b102461a41d189f610242068e0f03a212b46f844fb9e4213ec2acc4091b0d13ee3f987bf081236ec1c8840d1ac236ec70781d1240913e630d862f1c2513b627a846889630ffc00644af82520e447b843ff9d3615da1dece9b1c110d8620380d99bfa186c6c0400d877a0364204800c83a70204063400d801a075457383ff15ce0d840e98e0108be13ea0e9cae706c22b9c0e9845f09da12c20e9cb4d03a6380a1b0cdf106c237ba006c40906d212c40ea84af0ab20c942e1836907ba00a40218df11ac203d47b081991de21da40068141012604dc78444af881215641b481d50aea0a7427c84af17a513e60ea8a7d0ade0f64206805701ea041427c45758ade0c942e183690aea47dc5e9457587b213d41b4804100523d843b387e1211e11042ba840f1b0d15d60fb83691c2115be1b48df08ab30da469645338b6e3e8a296c771170513ee87f8bd089db2b9c1b044d5a1663a32243c47706e90ffe6958d2d1656074a1b0c5b7160a074a06cc40901b10bc612982dd024a2a3a06cc3bd03aa0364021823d1c1e34b417883611cde36ec10d8d6086c30d845e942f19a5a0bc46c3436180520ffc6f842f18c3609bc73c877b0f7e45246dd423d877a03640ea8361047a0bc413190a120ba04142068bcb07ee2e0c27a83d9251e03c45e78a6514ce13fc24342f1808613b426a802d09f613d41ec91c51af2086c1788d4489f735fc6d9861b04de39e481a914889ab2ec426a8bca89db342c69284d58c3639e482284ac847b0754206805707ba08f4131905d020a135401483ff00ae0fdc27643ff87ba3f6482183fe89db010c6488fd501de1d9c9288a6689ab098c82e83dd00ae010c2068d2509da0fdc27a928f01ea299427f8d28847b0f7402b81d5081a29f4082823d26260fdc63b84d51afd08f61ee823d03a90d860ea84fb06c242845ea43619a5e37cc6c484f5251e38142388dbd049a0e4453e8c9b01e20b74092855f0f1e1e343b587d11cb202bc1b08e8501260cf48d844fb87ba13ea28ec013228d13ee02b81d5081a29f40828df301ea13e61fb896a85e309748a3423d8086342c73c8a7d0eee) (ReplayFast.packedGroup 6 0x9a419e8d128a4318b49a144e986ee0f52233c241225d06d62db9029063504c60cc824705ba00ac0da409182620242163c25d025e01f20e7c2c708ce4b8c0e74467858e118c0068c2b00860b1c13190771cfa19ec88f85b70a6a119c850800d09d214846ef8831080115466758e232562329a290d133058d13a697182c689cb13948ee42c7890e20c416341a5834a14942d744d585da1a1437484a68963024c82a44538052028a21dd0a708e610ea21ace7b231d10162cf8452814707ac3af918301461dda163c00d058e377a1eec1c708090b1e1ee800d058e35f40e784b121d6010c006836f09aa100409784351aae0974228853b1b620bb409590d6886b00ac021800d0ebe460c3bb8bc903d6028e051805a858f0f740e7800d21d600b473282c71af90f760068ddf07ba003421a84b109d2488461544e986de073c2db800d06ea2c1423f848109aa2f246be8b3f1bc201040f58ed708a217842f18d570da208fc66c81990056049c07784d900b61da4404879b091a48242d944d5801a348a258c00d191d10d600682e918550f7687581cf839e00346ef42ef8052160a0e7c83107ba073c1df90a10b0e44cc021800d04c639f483b867b05de10066478bc919b24ae46f043dd87ba00346be43f987be3e521f1c14321ed0f7674d829d001a0efc1ee802d1d36073c732800d058f355c2518d22851b10043af41cf8b96073a11bc4d9268d07d63008ecd0521073e0e78c3503ea42840e783bf24820a320fac1cf051a0efc0fa928d248107d60e78c33039e30741df8237039e0a340fa8435058e097460183e3181207b4611839118262dcc0cc804100523f6c3b787bf07f110d62db82651cfa41dc2a09341066610d437643e387c62dca1fcd03f056d0b1e0e781f51d3608dc0e7821d1cfa41dc33d85470a3e16dc1df9341181207b45578aad0af60b1c39e8ab0858f18ac0e78c3883eb16dc18d877102660efc1b7847f089230bc21c8c2d17f6451461841cf90620fe41df81cf053a019c14084b1011a3d0c047800f00720504743841900f2106c1eb812302fa134c0ab8113063616fc2b5860523161d1c16381e909aa13a40fa80ef0aa113a662d8c691962117c65e44d5972a312c3e68bf4839f0fe425881cf099d07d60fa8cf2899f0efc92041cf9e1a1dc40e783bd82fa106a0e7d10123d60efc133802d0ee244040228f0d02a6043c0dc8015004601ac0de81070672073c1de44b1801a3792256c66f1af110d639f83fb0829073e0e791ff15910fe61fc82631f690fe61df837507f20b949204309a6823e5c184870e87ff0ffc4d5441186661bb21ffc99b06a226721fcc375001a0efc74d82e507bb0fe42c3839b1f590b961728f0c87370e6c5e443db86de1c3c0aa91c9002e04621cdcbc51b2a07c468742979aae090c6be4237847e08dc7438297186a08fc1df85b71cfa41dc33d85470a3e0a349a0841b0c021cfc1cd428d801a30aa11bc3dd001a0ffc11b8c1d181209346114237882208dc8a58d86846f08fc1df8e7d0b6e41dc184867b0a8e148428f82370c020a3403d83db001e2be2208c057043a00341df83f90b0e35f45e289a087ff0ffc11f910116e50ffe11f83bf07fe440403d800f23ea022c1ed8ba5177209045d643ff847e44045e443dd847e3a62184c3091d2a3b321edce7d0b6e106c9a08e5320ed0f663178e4287974bfc046437b886a3fea18cc477063508f600890bc83a316ec2b7418983124c8a0ddc47706850596008906881cb49fc13a8f1c81bf0b744d740838dba1d4a006c0831d0e06ec204816501061034072800d00e601f41318e0e801b039441883cb010606ec20483bf02ca075400683db081a1dc42b883f901be2dcc2ea8bfa81cb20c41e58083037610241df816503aa00341ed840d0ee215c41fc80df09aa4b8c25640df88ee1dc41df808103a208f43bb8e850282046c0089199261a039406f8bd2847b3ba43f2911d193649bc5ea41d180863e043b892e317a636ec6968c991ac205840138aa11fb607c42c941bb826e0f2a0b2c083079620c408ecf07002201f412a809188ee3e12041c3cb077e020c1ee83db01222ec47ba800d0812361c04ac1371f9d02461e590ff012a020c1ee83cb077e04740e8813d1f9e024208ec08307ba02541df8e8b07b62f441e5800d027a10245e990b904ba13a204ac08307b60f5c1e583bf012a3dd40ea8ae7001a059408e836921d63f3c6198db91c02048c2084165808a0dec72d8b50823b020c1ec84091be1025604183dd0129020e1e590ff037604741e5813710620efc0b28fcf010648840ea800d18ee2ec48038d888107020c08e8c1c83770f2c23b837502cb156408ec3cb21fe0f2c09b912b023905868668dba823b020c1df8165023a00342b8821d081a0efc2b883f90c5a2b040f68bc5173904761e58831077e48841a284b117f605840dd811c82f704dc23b84a50bba3bfc8344165881a0efc0bd922102ca00320ddd29316e505ee04184ac82c3303c6008c1916fa05ec6db411d96f2305c606817b1b65020e1e58137077e0ffc2e58fcf010604740b0802d1eea465c11e8d890a9e184c0dd8d4482c3047404183cb026e0ffc7e785cb106210341df831903aa058411e4319877e0f2c1ff8345010604dc23b8fc71b160c646c184b1826e12c218cc11d0106138418c84130c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x98c73e911f0a7614d47d440a3817e01a45e480691a46447c03481f51fda02b46d881d7025e11fc24080bf073616dc41880a304ba465c007801325ee09a416683d7079a0f442b1865d16221142166c02918560a3e01d92ac814700a46be8c2b1aae028c64741d788fa01a405f839b0b6e20c40eb823984ba399c950807c83eb3fb40348db1017e02b411c922108fa0e6c41881d7805237846be8ddf19b2355c14b8c8f025213641c8819905ba03bc0bb9285035902b60348d23223e3f34056806908c6098c73e90770cf616dc5828fed017e3ea4097856303ae098c88c81f507ae0f44108c00f201507d601d8029080215420ebcc2b00d3121c03441c9849a09046a741a98d9a0d1a0d0c1a9034101a603482e0838f03bc01d9296815b16dc18d81c704c62c14056406980d215ba0d0cfed08fe12042db855d160a4a0c76b8451034217820dacff122ca0d1a0d0c6e303423ea20d4cfed08fe120411c84d70b6e3ecc2ae8ed7051e419c2f09215068e139c0d483da80d302fc034809683533fb427385b70bbe1b8c2b540ad836a02b206bc05503e902b62f18ebf1ca101a657384b70b6e2c147f6847f090202fc03480ad1dae087406b81c90cf61a0c34085e51e8e097427681a907d2075c61785ed1b01075e1fe8ac309162afa0e4c0d71fda16dc5828ae7015a12dc03481231f52147c0e485df00f907267f6847d0b6e11fc2f2825d03ea053e187844b0ac9035e05f84b71fda12042db8b0515ce11fc0568ed7043a01a4910814f0cf61a0c3408f4709da06a406b81c90c5a2c220e4cd790252331a0a7c0bf1fda12042db8b0515ce11fc0568ed7029e3ea206bccdd1b6a049464940ad95ce12dc03485b7160a3fb423e80bf08a21784833823f01ae06847d486e30cfa19fc18b929d043a13b40d483e90a422b1455a80ad190a324c63b81c9193906a66dc8df90256325a06bc5b70bc2048c7f6847d096e2b9c05f92210ad61b8c33e867f062e15ec28b83b3043a035c0f88521157a2b1c55a835719a5035e1d980d703d606a472183d903ae37220d4c4370422335455983571571035e6d28d7902563202034c5b7160a3fb423f848115ce02fc06b85e31ca23b5c33d8fa900d2053e1fe90ee81af16dc5828fed08fe12dc2e58ae7017e097406b814f06d23da42ef81a90ac63ea432f86750d061a047a384ed135613c408981151352269c4c7899d07fe1ca41b882cc89e313b45468a8909e218b46bc82dd18ed13c60148c331abe361464b80a38076028a276cbc503e236120d4c1f5061e4a1c2b2414f81ae09742db8b051fda11f425b8ae7017e17840d08fa90dc619fc94e821d029e04bc28b81a91c8213c467341a99392268c0d489f8829f053c20383d88343158c29381a103e9035e7f6847d096e2b9c05f85b72442139c27685df0ad61b8c33f851701ae15ee7d9855d051e3d6490a40d7843a053c29083d90422035c54543d98a420f646d2456b960a3ea42b190ad0a4d13b67f684e70b6e12dc57380bf0bc20da47b4840717e636048528df889cf044c42c44b7817e025c2db82631fda394419985e30cf6118c034c5b7160a2b9c23f8fa91dae147c30082690aea00ec04287771dd23a0c03443e3871241d21b4c5b7160a14ec29a8fa91fd90d8e5e2857c82e73c0c15b40bf85d202fa07dc62d07ca47b205fc0fb248a0d8c05f80fb210a42846be8de31a4630ac6ef81ed214235f42db836f1b623784094824d0722050c26c81730f2a1e343df875b055a4c2425b4363817e4a3466c40bf81f602fc9228574817f03ec92280fb210a01a494680fb03de4284025836f06c60f5c1e78441017e139c40a87bf017a18b42038db50b02349a1b1c36f251a07bc85083690fea1e5c1b18d271a5234641f18d0a86c74284946836303dd139e0a184e309690da62038df70bde36021b1c36f19de0d8c3f987ed0f7e39643ad83691b6e164c6c143698286021e04384b704d21bd48164363880e43b46c0431f81e211ba07dc583039e30a49468ae701f6073c1b4825d08a241dc29d8535063e3484368802d03aa42840e78d7b232e048c12e8dcf1ba613d40a18daf049a0e44797878f0f1a1f4472c83630ad6021a1b4d28d03aa42840e784e706d215ec6aa8daf1ba609ac53e8143010e32343bc8f1b09d915ee85081cf1af5139e0e78d7b03aa35546e78daf1ba2139c135836f0af6374a1f1c4ef07c513b66bd84ed1b9d03ee2c180fb039e00b412e8407228e37422c1c1cf1b9915ee0a1900321ed0fd617e83ac81f7428494681cf0af60fd46998c3b1b6236346b38e1719d20e440f6826b01f60ab21fac1cf21420fd42bdc57b1a1a346c1218d068af715ec6a882411af115ee123824d1a8d0fd60e785b7063a4a340ea90a107ea34ac6868c0b1a36341c69a862d0722119e1358143229d0fd60e7928d03aa42841fa8c1f184a30f4620862d03da0f942c591ec87eb16dc18e81d5039e0fd42bd858714fa04cc2898cef153e119c70d81291b85119e67785830fe61efc23381291ba1161e0e7857b07ea16dc18e85a108ee04dc26a8dd503aa073c2c88587024a36ba2c3ca9b05ba161a2d0c1cf0af60fd40ea851319de279a2c9c62d0b01164663c8c71194618b40f6826b206d161e30f8aa08b07101c8768d9088cf35446bc861f03da119a2bdd01b1ba915be0e780aa8ad7) (q (ReplayFast.packedGroup 6 0x86e01284071b0210246c3821b1d36342a10dc409183a00ec6c4821b068a361a10dcd45043635e219ec3b3072a296a177c471239a0d6c78a4025804a101c5ad8bcc8597091c7f7428985ba03c44b340db9492296c1a48a50804b1034012806901b6102429f40db881a009403484072226102461a8dfb051238241f482cb1932009c08e8ce301de49bc77892951dd2050470187f11e26036c70842cb827e3e3c696921905dd0a262068069222630d401d87ad14fa358464c8027023a338c07781371be243547c78fd91de234b43b4814120be16ca114c2490451037e07780f518c9009601290e9080e20cc2048dfb201600cc64982631d0e43a46ad922119ba03bc6498d2701be36d212fc3d9174508ae0928db4804b101c20482cb0802009461a8c2d17f6098c82b80f3020a097c82b8c0308ee04dc6048bfb184613542584025880217ac0128df31be2098c1158d2504bf00d48a3422b84c604dc77f90530de60cf40a08ad50eea39ec12f8273033208aa12fc47703463562012c401051200942ee825f228d0a261f384010a3a079c94a8ef105120504134859104e6383c09b86f304c63bfa2c8c141026e1bcc2c880112332358228ec3e719c631546728263209603cc8788269198a147497b45eb881a415c78390b91c1e37c486a8c99004a095407990f11ac11006019813f261a46647c78dbb1c1e30d46b084011a590b2e6178dfd1bf637ac1f385eb1926009c82580f321e209a41658d5a8bd7098c88c45dd8052009c63045d58052009c63345cf8052009c63545c585ba28a21b3c05106ce111c90990c88b6319f458a45538c26434c2a945ad88ee127483445a786fe0f6a263c05110b241f48cf918502a6043c263415d82ba027c0798c5083c3480402884d705260bf40f183d51d6207822b7ceb1089611fc08d42578b7a095a00fc01f01ea15ba1edc3470d960f6a24dc47d09350a6e589829a8b430b741674593a0923dfa167c2cf0f5d164613180771dfe004c7848fab1ab9163e61a8fcf18111556124901281bf091c06f4531808a14c42aa806a8b171c541064587825213642c344998c1e12622c3c143268a40822bec77d24a5128660d826d189d108621084a08847381426d8df281933f2421180c88a7f00346eb44ed870211e2233c3df15e5115630d862d1c15083604e820d1b0d0e16092919a86bf11dc18d885f23be09a419e823504563512121c747039d083604e84091af9057607a809f99922ed40778c7c813b13b42c1809d1bca0e146f2800d1bae11dc121861b041a383c1a1809f02b9090e09b8ce31b760e446f884551ac2090c2338c3521fe0d7c5e98161020a079c50c4455826e338c03f90ff1a5a11545e943859c220e1430d858b1c1d0e169108c350a1a3dd45e9813d00fe06ec696857d1c1d083630d862d1c1e421470441e781de079a04ec409013907d612882451a9d079e07a8c90813f11dc09b90b303ea0c847588ced219102762768583070a161c6f4815d19b236c41c8825117922d0488f8477216604dc2c785910c424bac6f181f506360d7c1908c8f0022007404f809d01de01dc798810504ce1b9429f8a5f03ce08349134591826e336489581371b6229f41338c8f024a2a422c7c13708ee33646d8839104a22f2403f8d2303d60d0c2c792e9056d163e23b8cd91b620e445e487bd1e36377426f80f50abe05d482c8c8e8b0f10242c183851bd248842c3458b837614322c3c50d1b6209445e48c2b027a01fc69181eb130606ec6f3456b826e11dc83284a50dca499c8344385a1fe160a117c55d0b8615aa0aed011006a404409b801100fa414c379931b02ba0c3c10c82671e9e08bc14f415d82ba4c4495f8385053d143609e850d08ee41948db86e520d202649334583a22215dc32c4581998a341422a8d588a4b0b548428c36884f170c1458e4886fb0fc492e91090a4a0df208fc425084e047a2bec03b03d6163c586457b97162fb40788b948adf03cc62d419b80a2467c911921d033515ae94183428ad30bf414c41b183da14ac0d84217842e496a2b2cab5156e0d2455e456383e6171489c455590ce3c922a8c7731eed12c60928a10845339ec0cc85b3096208a2293c5cd12f51486078921117bd145e98d916c89db13b470144f1a292483423442d5805a0fc416a44ed88123782273c6f70e2113962598a06896f050c8c88fe709c912ce969870b0d8e0c6a245c61709c21bdc25940ab801a02aa1ffc3ff228511e614a89be886f09bc01d910e885301a407e44018076086a1ffc7b50be90a860068d7a853f448414f933305410a7e4ef829f137d0f7629792d087b706a418d43cd89ae48ca08ec12f023904ee238813a875f09141e6438984820eba0bdc5bd02f50c16182838887b311e421443cd8c1e4bd21d7c61525f103e61a880f887130c3c41f4371830a01c2150c2a113710da632186510dd90d662db83dc862f35fc26d8d82839f0ebc0e740699d3601a2166c9df0aaa28120ebc1d7059a1cdc3928a08859b280c3908a0685230e240c141f582aa4722070c69701c1020e0418fa50ea5075e4ef89e10e3a27920e7d3250522180a0d0c9cf139a0d3c1ac89c0817f0e241c28602815b15a450540a39f52433a034c069039e373492280a3015a16dc2ae8ecd1fda11f423f81a1060e0c1477790b4815b3fb405185b7160a) (ReplayFast.packedGroup 6 0xf761ee83bf03dd0f761df8397069610341cb8069004a33946618ce1198a42840b98cc6879b07541dfd28d00490e5e2038409004a43fc6fd438f9a5a36ec6fd8c990872450417382dd15c50bde23b82f686e71e6c0d8436799c20f9466d43638c7e192c2a49050863f3d2c81887b685ef04dc25242a39bb2010c61b423d981242ac61141d9885e0c7a098c13124fa11720e4c74d059107161869195041105ce0f681c880c707a411e40258812009201ec1eb03b10096006803d178e00f40068dd7001a00f420680691bb2018c01e8025001a05cc74d8d2082e7186c00681c3068a3552031c0ab007b00f40318bd2812f4a4418d406382e600f457380971d360094206806917aa2dcc5ce82a3179e018c5e881ed038a07245d441c5804a2e740318bd103da0a7410e82230b7a09742ce85e317062e740128bbd1f820712031c025081a01a45ea861b04de2c6c17b8ba904820ffc7f786f702862f5c0318b9085ef0094206806917aa186c13785bd04ba3efc5eb8bbd228e04dc126839300221bcc0a0914e85470094206806917aa186c5b9826f053a0d2c23c4173807a05cc5e941c9833209048154173807a2b9c04b8e9b081a01a45ea802506e62ea41368173179e186c5ce9143048221041ff87b31d12153437a86f70fe61edc88d8bd707ae1b9c012840d00d22f5430d82b308260e2c2698754812f00f404b4173880e2f3404a840d00d22f540128407179a0d2c5d4826d21be2e4414e8b9d06ce450c1208bd71d121edc8da41699e060ac206cc1f30a3901d6250826f04d635d201fc03f01ea03cc62e403f996603bc67a403d807a3a6c01a8407202237ea01ec3dd004a103401e803f1ac234b461a90d5230d00fe01f840d00d234bc012861b053a13b2031c13d058500fe012803f053a10340348381186e358c01d8e56807f00940f5861b0386304c0e49136807b0f74012829d007a08742808025081a01a422a803f00c634146958d2f1a52488466184e302d21fcc3df92071a31018e012840d00d20a7410e806306c6382a031c025081a01a422a829d043a070c1b18d5e807f0094206806908aa2f1486f803f19864384692403fa1be10340348455178a109c86f840d00d211540e18580807b0f7401283bf15ce0a74206857100ea2d4c5ab8d611a5a09040f58063079a135404e81c31c1e157487a83d702e6103c1cb838f007e00f417b882d0aae27fa031c02503d60f746b0824121be129c2738ce31be218bc30d80f51c22383c03187050aba1da421a860480eb01d42068069004a03641518d051a5e349469483e709b6104c3f987bf1a32481c9108cc28547009403a80d9081a01a40f5843707ce108c151840d00d2036421b83e709ae070c6ae858109b604f420982c30916359221bcd59038637ca211c02503d6103403480d3038637cc151c423086e432a06cc40d00d2135c14e861b09f234bc6b18df3084600a40f5824107ce10dc03187690eda1e6c73d8f1b207a101c29480d91f463dfc97282a1054636f4672855f193510de07980f5193604e46724075881a01a4012829d21be01d42c084371a5e3494661826d07ce03d420384f523da349c3f987f508e20d9c3df87971a620f648da91fd047e0504945443783d6070c213cdf321c2339203ac40d00d20a7430d84f900ea03f21eecf2107ba00942138e09053a08741b1442787ba109c7908d2c884f109c1ee8c35004a0a74206852f079a380c04e8715045e10dc707452f804a0f74213857703d600a461a840d08e243541a1898b1c1d109e7908025053a109c10e83dd0a030d8c70444e7a1be14ba213c3dd004a14046dd8081053a1034696842703d6383c30d853f1c06027438a839309cd14fe893852f99c643846f845018aee0f761b98500839b0f74297856903991476013898a8a033a6c1a28500886f1bdc21b4501804a103403482e103d614042038c2f1bfa13846da4519999a09346614425884a2e8a280c40d00d20a741b044ff853a2f1410e89a689c3093489b4427884e30d226ac29d081a380c270809c894f103486a44018aba3df457f844a87d304dc84f43cd853a1034317809c80ab09742de801900aa08ec7e89188843711c418d85b903a204f42808fc708623c0410d436780d201d637384d7064a40cc82085b900ea179c1b392dc80eb014426b807520fa21648cf918502b2043c17e832286e70dcc42c437b82ae216209ac477026a127a1afc38b05890c5e1d2919285d707440ab847d1362023c0d18ffc854304fc2a2905c82cb11dc09b901102ca1292144c5a3059107de09e8eed210614042388f01077607dc11241e183a2114417581a2804b07840128bb083c3009420681e100d215620fbc3250b7e04f484185011dda405c1dd844703ed086e223901683c300940f084090ba5078601282a1004a342c2048d87043600946c484071b022ccc206911f1afe0f9c1af83172442331c07a85531b0a11dc0d1831b026e05ec28c86e7094e3f7c63b81050512217c8ef86f306fe00440f04289826e11dc37384a7063605ec2dd81a300a2103488f815520e22d8c86483d50ac2167c14983cd0ea60c9c1448d7886bf00946bf83e7043636242038d811666103488f9127064a331c07a84f506be185c6c5904109fe0dec082897086bf0d2c6a2819908261fbc73d815706bd0f66091839502ed))) (q (q (ReplayFast.packedGroup 6 0x7402481e11bd601b45e68139192646fc8dd8dd1252637da036c77107e608541b8841c8093007403680bb0091036627e8f5d077645aa05dd1bf03a101260248c0321fe336c0388a7d198e31540c78b90809307448d185e90176011c024407199ae0f845c84047906200b410a8e63008e01c205dd1a307e6012666b8cdb1062315466f92931721011e024804724b20aea036c01d00da0f5c79681cd06e63dd485890570176067413785370ef6205c09e85e906ae447c161821b017a0f9c1be40bb827a3f3c82b8f750bd20f7458c80d901760b0c10d826f03aa0a6c1df41cd9eea43541b980e1027a17a408e92eb033a09bc29b877b0f7e4c14060807f07a607d415983930a1a02f208ec139023901b6840813906e6038409e912b039a4c4c036818f04b50a6e30c86f707fe174414d43e78c323de2006c00d0a410a5e0068296873700341cd43e5801a48421eec00d16390f4e0068db087a3003431b43cd801a38921dfc00d17c10e5e0068de486fb00346f04373801a30aa1b3c00d191d0d860068ddc86af00345a0434b801a2e12170c00d19490b560068de685970034710429b801a2eaa12dc00d1a6d07560068be681b300345d940c1801a348a05dc00d173d01b60068c6280c30034623401d8182007466e405d80da443405d401d818237e4060801d251a2f341f58dea803b030400e928d1bf204e402e825b185e2f346c092fb01b24c4c11f8e9918cd017609c806100ba2f746508c3f01b2364202ec1d510ca2ffc624805d16f5075663f8d9b00ba2eda030c13907f648dc03040c1803a03040ea90ff19c208165c883eb19b50756102829b106230145c9803b19e231640ea8f771e22332a14dc205106207546018cc71722036462a420599c229f477d8205198e335c4328c02840b29f47438e6f2142071696081c4831f00ec2a885368183420400e405d808229e200ec00d1bbe074409c800d1eea0a6c00e8d951952311470f8be30a6e00ec3bb8ee915963dda00ec00d053604f47ba85e9003a00d47e7807f00ee36c414a8205047e01745bb8c4317fa308430a856280bb003411f80c100764bec0428c7b1b261ddc07980271dd20fac02e40c1801a04f47ba8bb317ca2eac30a9031152e1edc902838b07260d5c04e8adf2106052c060818e803b0034615800d1eea4cfc00e42a1801a2f2200ec00d1eea0a6c1cd82a101c200744c59313004e318a00ec00d18f6364c07980271de20a3c0a08269040a427400e92f6854300347ba839b043a0ff415042c5961a0ac400483730f710a860068ac10c1218546cb429b853a073212dd1b919ba3c8c0308df883df3a1c7e6841b04c60b1c0c382c905360b12030ce871926349c6178deb179a37fc01583eb01e600ec308869b00c244cc6fd41e1801a377a0eace8703aa106c1318b5500fa12742f38529038b31546018cc3199a071466241d59ee63a1c6738c551722336c6708c031986338c308869b0076009c1f580f300c107460068cd8839b04740cec00d1af905a60068de281f700346ab40e1801a3dd45e440d39076067412d81cc80c307c42958061256e165a05ec00d1bd102ae0068dcc804b09cc233400d801a02ac05e80d3081a0e5c03480250a4a3762055c1d1004a038405e82d50155038606980e10aea034c0128c2d251a300c27a861b00ae308c1c883671826481c3de8f1b026e29f42af852c817b03ec05e840d072e01a470540fb817a034c206839700d2009461b806702d239c49468d891a5e358c672845503da09046de90270f7e1fcc07d8df281c3034c1cb80252142307205ec16903a202f414e81d501c21034012928d072e00b40f0900f1ce244043b885130a6227641c88d191b7205cc6a741e181a615d20eac40d004a4a34069839715ce01a40ea8b25180639c401684c700f102f61ee80bd03a343fc01241699d360e5a069c3971d36034a07ecdeb1b02324c2348db481c3057c2778e2681a70384206839700d203f40b4840d072e01a4070808101a60f746978d8908aa13e40e88025001a37641b3837c83a30094206839700d200346ec83f100962d746c48ae703c249741e881d11ac60e04223855b1dae0664120865d0d4a36f42da839103d21d7415640e1881a03841ee80d3072e01a41b040e187ba0384069861b02d2342c0f78d8281c30e5c069861b0c2e009485085431b15034e07080d3081a10a41cb40e182d20f7406980e105960204206839700d234bc70281431b7a0e44126914f068a0e02070c16907ba034c1658471072e020401282e100960d2c070839715ce10340348df31a5e0e0427a831b1b7a0a842788c9a85c30034206839700d23762165c397081a01a46c441ef9af2050c1b382cb1a89034e0f782e107ba02f41df80ab004a012c1e683f107a2153442080d2879b101c6fc81731ab50efe0128e71072d07be1ee808106ce10341cb806909d905a61df8397081a01a46728169077e00941cb90a10c36331a0b4c3bf03de0e5c01283cd077e07541ee816907e2012c206806919ca330c663851906ce0f94662854d1fde0f4c0a08eb1026e1bca1b3c345072d05a6206839700d233946618ce119be336c663836709b607b4137851902d10f761cb90a100490f361df81ef079a0f741df802500960fc41e8854d072e0d2c1f2c40d072e01a40128ce5198633148508841198d) (ReplayFast.packedGroup 6 0xc3424184eb1af204a436c900102de360c0a0905b020a10e40598a7314da140c377411b8266026408d81a922ed1036040848303a90ffe18683ff03a110262058ce287ff009407a83ff033a0d140c780c106ce3a6c53e8582880f102c0f043ff81ea015c01285e9033a09bc29b83450ef603043df8e9b21aa4bac1afcf4b07a50a1669091bf1a5509ee8008e0084a713dc27583cc842b001c13d41c5a38637e2012ce87004902162178366804b0854131802504a60714418807d0bba048c20c83d701ea00ec7ec87670eda396478d841b010a134c134835f02ed071610a8263004a094c07a8057061a071424180c11062041421c8367085e28bc1e98285048e1b4412b80fa858311fc24085f720cd0a1627580f5007610bc09392d5091a0e2c403880b1cb23ba404282c1036d094e10a8025061a020400e8e871062120c21c8057020a098c6618c5501e610bc5178253050a3312129cc5519860edc12b867b05da44c46664215804a015c1868e871062041410a801f04a6120c1f3d141056710e44b64253810207546fd4215881600941ff80f5061a015c41881051d0e00ec04081d51a4e15546ad825512c6094c6da41c5810207540f0418da55236fa012c8311d0e0c3410a848307ce0094082843917222e0c023c42f2175009618680810bd242848dc8e6f0ee2048c02381c5004a0acc64c8c6f04e60632159c2b30816375a159c40b1ac236ec70481310565009669680251a55011e8dc804687cf08541f382a0842b0c3404081d503c22f342f490a1237239bc6e88d5b1a4e37ec10a8df9008f0fcc023430d8812101c241830d010217a409c82c7052a10e4097840d04de26ec244897e881b120c21c85e91af202cc14a838118ee04ac54a41efa14207ba204d1330619101e0af808100390fd641d80fa861b057c040928d027200741fa8bd3193245040798ef5025e00d403e8d2d068a361c12a8d611b760c3409585a087ff02041f8418d991a119c64b409d9c5202720a5c1390a0a052c23e812f21f606321fac08102be0fc6205801c87cf42841f2c40b072d0f7602b84fe816b04cc05a41d989d607621dfc12b08b90eee034858a8737007c2bd415d80ae0572179c39305e5027614e809c86f3100c941430585fa0c121b8c41500d10dae20d806886cb106403442f382560d92170cdf925663742147c269051d0ace1ef85c68327143c0c9413b9eba10cc09d425ba51a0a82012cd05004a3482032c13702be0f4c15a834b024a0b741c88065153102e600e815f03aa0bcc12d813708ee02e41618d25026e17a415a82e104de0acc0f58537068a1dec07787bf19120d3e1c8824d05590ace170815f17820acc5c342e182be041404f8c7d096236ca12dca7d04b6057c082800d05c20d2e09b83d3056a12c2179c04923860d82159c12505ba0e4454c834b1525075600e815f21fe0bcc09b847703aa02e60638ff51d2213f478080b883ab0bcc161815f020a07541a780f5068a0acc63b434f85e60b0c0af810503aa057c0828137056a2e0c0748bbc856704dc15a80e91af107560ea834f0076342c137853718c21dec3bc818f102e3c6c1eb91a91a620e6430c84f71ef2443c0ba82b31a510d3e0ea81370bd22e645c0826f1732057c5cd8391024a284c507834ba3660de41fa4345805200ec0f58fb085e729f409b815f020a00344af8367024a0f4a15ac2ed0cfe1a148f1400d87ca00341a541f5947628b41a78a2a83e3049480041d581ea03c45c040e981e212c2032d1e724e501260248065185a019461980651d0e0dcc0748e9b183a3c8461a86150bd204d45fd838116e607d42b140e9806a17a474d8f2101d2307461a8c1318520f7c1d74065a1fe3a1c0328bd11b0a36e429b83910ef61efc09b807f1f9e357c90b8e0880cb3a1c87f8065179635fc6d9853703e609bc30a839105690196743813700fe3f3c2f48295070201940ea8f0f03e1019630a8065177a2f4c18f8ba883e3057c0828d79176231dc0f38125141d07566c384671af505ce2f4838080930b0c0248c33185a05cc10e8c09183a07b453e815f020a258407a80f116dd05ce619802d0bd20dcc8808a7d01d208fc6168c09183a30a41ef838902e642dc7328c1282e7153c0f686150b2a20bc3cd823d035d012616190ff009234ac0b98beb1b3e00ec0f59305005214dc71c87750eee39ec774914300b635a4077825d20ba32ba0b9cd8503aa2f42024c04903e234946bf81ed02e62f2c6ac803b005214dc12e877720ba3ba40f3805a83e334946bf829b1be1012616781f105e60dac0248173068a2ea21b5cbb101ea00a41f592951b060d5e27e817b064907c617981f1053601245e941f185e6043410e8bb11b0e07c44e942f39a162e74024c0f5178a14dc1f58048859f08741cd83fd134207fe0ff8aca858b050c8108fe723350b0e418813708ee40441f4807d0022095482990691f0642fa15dc0f10b890ace37a8141227d0a6e0f68615049e0a6c0008b0c853707b41378615049e0b1210dc4fd22d503a6935910b07de443487280e8842b182412482f283ab00ec29b80f5005207ac7d741cd8ee63d8205dc12505ba0b3c186406d80420daa032c3eb0a6e03d495a404980ca1dda00ec04919ba007402481e100da30bc05d813d806a3bd205dcdeb1a4e470c8df8d811ba22f341f0931280db)) (q (ReplayFast.packedGroup 6 0x4002052c06500aa01b60788439014e1dc48e18efb00da25b42178dd11bee0fe46fc406d88724a240528df7085e01b2052c0f1038a02946e840a781020df40f08143014d019602a90ff00ca03dc08d847106862f4c6b090e507ae461c05d8d2c823703c40408bd31c06009c9499001252a375c09183eb0236382207bd0ff00ca04148d180f6823f3d742d8821a81ef0154040813708ee0d0c07b811b023e35745d492931aa9047e08f8125177a36dc9498dae823f03c408f80272002374c0e68f9c823f2f3c8ec8bc681ef11dc1a1813701e203dc6af80fd8c4225da07bc0f104d603dc0928db9048a18842b18bbc81ef2864310827b17a101960788055026e44ac03280c0814b02040a184431326145c4b7406d853a36dc1c8806d13a902561c886d925a9015600280f71b12029407b811f00aa067427e8ee5027d015605280f701fa047c04a848300a904fe23884fd1e020c942df8b31026e3d7410d9017044a441a04ac471068604dc09f84fd012904fe89582ce823f02940e980f701fa35e45d88d8303e231da08dc3ed08023df4029811f24aa15ba07ed0ff014903de16180a481a338145ea85dd2529032600282d4814b02946c082bf014b029406481e1000a3a1c4188e6f23721dc48808d271926356c6da8dd1024608fc6fd8dfd05ba10648e183d7259e08243cc879f1d121f843e991f12136426492582691bee11041108dfe8193029420583971d0e20c47379141087236ec0b08d2d193235848e182dd01e23824098838f14de0cac57140a78a2613ac1b3843901e210bc5368517154d02960528dfb014a20c4082839b07cd02960028407081637f45e68419007603d4743883107ae349c2ea81050872324c94a8fd712da37dc3b48f1f0fa209dc6ff8d5b049216cc05280a7249636d202ec0d11f16100c3f5857d0999012664b8c9507f23232012c03f01e22e32002c0490102007402e848308720c342f480250102001414a8049019209bc88b8c54800b001473880f680bb03f4002c049000a0c345c8404b8ee200cc8e183ef0096017207bc049061a1022064c049004a0c3466340b5a60644640998a7d0ee2063c04c8133006602d406490c5237a046a05dc4fd026e01fc04ac56b01b1012604080490176120c04a40bb861a001409f81d5009202ec07b80f104de00942f48081055a3bec8e1816f05c103de5c18efb22023234132825d18c23d7c63740bb809204fc0028025176231dc88080f104ca0974685840d1af2351405980ba809303dc87f830d000a04fc0ea821501ee020414d804917a62ef424c8125178e0b141f68bcf026e46a406c429b970632646428efb0932323207bc21504de075409f8005004a0c342f4808101ee03c414d82ad1df6440411f816f1bf60b846e8860f07e6438c23283991bfd0ab607885e902de2f3214dc0f104de04fc0028025061a17a404082990ee2048c0b782c51bed0a665e681c5179d03de09f80f6842b00140128bb11b0e43fc012931e83ab020414c8397042a078404ac09503a9085609f8367004a067427583d308d21e3c3c6876b1cb239dc000821482df120c2178439137605bc4b642998816078400281dfa1fe0a820e2c42f024e03c494b800101e23faa0b7d26905320c2c17d8106827f04fc0b7818f82660264981849a82df05bc002818f01fa29f45e6418f81fa2ef42c38bce831b16f4867413f800a04fc07e8bd2827f05bc002840b031a03f4307826f179a2ef409f8f4b00fe1edc8188ba8831b102c0c6816f000a10346938bcd053607120c6c16f04de00942f48081072e4bac20581e103aa04fc03f83d3063e03ea0b7c005004a2ec407ec1330ee1015653e8d80800b015c012830d0bd20204002801d0906331c5928b2304de03f402a810518aa10e4079842f147e0d1414a81a319860964160405581fa01540998fce80ab03f41868005004a331c29b877b0f7e1dd473d826f16462c9402b85e90102330c28c931303d6450c97d82ad07ae01c46628ce11eae097402a81a319ce10941e740fd861a001404084090039001607e816f0a6e063c3bc8f1b000a06347e7826503be446409b8c9283bf12bc88c8c84831b10cc0b7400581fa05bc29b877b0f7e063c137818d000a10dc64c860f1e963212002c18d01fa05bc29b87771dd23f6400287791e361dd473d818f01ea015c18684af03be041464c860f12ed077e6dd8491026610a20c6c42302df0094040816f1b0207540d4816f010200946c081d501fa00ec2f48c771eee04dc3b3807f03bd05be07a803b00ae0094186848302de063488c840f04ca342a0c6c10501660aca07ec0f507fe00941eb84130a6e1de478d8427086a09940c6911901fa3f3c8d4841509a60f6207ed24d01f90636213843504ca104c29b87791e3603d41ff803b00ae0c342579119031910d620984338a6e1de478d80f5068a103469384af1a31109e186805701ea104c29b877b0f7e109c2198437020a09bc0128081086a17a409b807f052a283c0b0860f148110de13781a9086b37ec9368db48867104c29b87791e3612bc955418d820a120c21c84eb190a049c94b842f227a0634536442980fe353a213c413084703d41a28d2d081a1f7a209c3ff07d60f840128d7b237e3612207c5e901024464981823f070239d46a241a9827e01fc09a416f804a361c1ff80f500ae) (ReplayFast.packedGroup 6 0x2467e583a0810f00940638139010e120c21c80911e4604bc6dd86ef1932384436b80b2810f02446fd8087018f02441cb40b3885e2a8a048c40b01ae031c0128f230272024405980e1238610641f683d7179a349c01d85dd230e07ac6ad805f0b861d9c7de8dd081c31bbc14e810d01c20874578863b09f62b3a070d28d004903660168771039a061484a40b3810e031a048c0c7012209dc0438d808123035c06380251e4604e477a812f251a004403e814b0122099c3778419083602cc06c83db03060c8408c83790302167c0568dfe81b34a34097830b05f60e8c0a48e9d031502ce04886ef021a36d405983db030604640c08dff0daa02b469386b1259e1cbc57440d7827a0092063c0c7004a034658581f7080d0326312820c818f03241dd83d3018e144427986ef13f61b5436c83cc818f0f4c06380c9077600ec1be819d017a09443128393051a03ec2e191c114fa02ac94983668193009408e8406818f101c070802480eb091403a40b3962609fa043d081004901d613580d0809308744d24025800a00940248ce480e333f42058d0280bb1c14281805c809300940388b25164601241a1825d08a241dc199807519c211fc76b4075804a01d45c880710092021c661802904ee331c0f5845104ba41dc33d85c30ae20814147812c810f0d0c2e18f49022a01fa03ac0711ce20122038c087004a020466280490b6e0c6c03a8b91018e331c0598ce121d603246618071230d02ce5c88b23164a08148c38cc304ca0b0203ac049004a3314043808100ae44048dc90a101663a6c11f8cd700ea331c6668cc3033207b41b780b519be315484d82dd005649843f140d185621edc3dd8e591dd24a9c5804049804a338c02488388193157406b885a818f16dc18d829d0832106c13180590cb639f483b853b0a6a16a42cd835905921d341bc40598b6e0c6c74384190836098c80583fb1cfa41dc007805907aa17fc766873f098902965cb80f318bd01562178c54809300140128ce50092468c0434049804a02940648057018e015453e810500923382063c081018e032401282c3198e021c0528ce119be338c01d8c552526335c1f691a919ce08bc3128cc503ca3d5c14640c9814a0094059c1d11722470c67040a594fa0b0c05283eb004a06ec62a8cc7198a009c0f990fc814b009487f8b90810f00940e8407587be335a02cc67b25b101562db8059063501262db8069063611cc024837900aa112403a83b9092a10141b840758b6e17842cd836480db16dc18d877100b3124c1b5405587da48fa029c68f039d012603485330dce1424252843b0951009602a8081016a01240028059020a0094029818f1935014e024805501920d5c002804900b20154012805301b201b41f08dd880db001409b8fcf01a1014e002804900b20154082802501920b0c09b8fcf08ee47040c6817b0a1201b41f6805300ea362469780f71ac501d60408295000a2eec5fb931d02c2050c9888a1c80db00145ea85cf00da0fac705406d8076001494a8f551b52460c6b9405980aa01240028081214201b4064877122023bec091826504ba0a5402c831d238616e42ed85671e3e0ecc1ca808713b627744dc89df0ae601d2043c439016635346d38d791b5a345c641813115dd016602c813480db012406491a3000a381400291b908320f5c7ca8dd880cb16dc18d848106de02649818133036a0292024c06500aa16dc18d847706de020405a8439027e0124082806d008e3252036c129200207145c14049827e015403490a11df610641eb80871b0601b40244087825213ac0a18f951af63cbc043878c827f01546fb84df0286021c3c683851925021e72c875b010d019602a8081016a0192052d177017e0652032c13f00aa0dbc03281c51b6d0196032805500d20dbc052413f80aa16dc18d84771b69019602a836f00ca35e46db826300fa048c8008bbc80cb01541b7805500d246e420c83d71b6e3e546d74055800a019402a84dd026b00146fe40d9800a2f5202ad0ff027e019402a800508ee04dc0e9821b01b204d4012810503aa0e440f88a13024a326a0f8c4fd0e82047c2644135826e1ff409d813483a743fc09f806500aa0a740028081018e009408281f1072208240928cbf03a62e32104c13714260ecc0108f4f0a1215bc17b8a17142a459c22d8a1a83e300140328dbc83ab00146de41d381ea137c0a191911fce05d20e6c3ef1f1901660028e0500b237620c7c43912da05be2178dfc82c30a740408295000a4c7451e83991c2504fe002806505a9046e1f58f6a80cb20c403240f7807607ac8c181b6814f25a44eb845913a902564ca898f05562642032c06519321f9c05391a30129029e04a806500aa029664a84df028601245c180f523221de478d817507223212024d1c31df6012204ac36700cb0254078842f014a019421c80a7020a25b204ac09500ca37ea052c397012b0254052806501e2015421c80a7020a2a740788bcd004e03dc6e88f610ece39641a08f9d1ab503de07b84f7259903de07b8dff0c4a25da07bc50314f63b943108df8814f019421c80a500aa0a748e18f1f07662c5c053842f088a2752053cf671bfd025603280f100aa07842758127085e02541e940a580ca02946fd81c51c0502960328055014a0a6407880a71bee13ac093842f012a36da053c1c50456)))) (q (q (q (ReplayFast.packedGroup 6 0x34fa04fc43101b21322021c5cb053a057c24186ef07660e547b280d4804b00dc096804302be020405a813d0162010c0af8005004a2ed404f8148804b02c400280d3027a34440968025220239c4070823f1a9640146c7414980860014058813d18fa04b42f4815f0102015c0e381051b3a11f40d182951a9609cc4b2413d81a60014692812d214200146d98bcb1062010c0f380430076034c4188263026a3f34091815f21420414002900912ce258c0d5835d05ba25cc4bd8cad0bb20c7209ad0f905ce0c9c164412d881601d2058c12d01a602c409a80051b764c1468e41358a6e1dec3df826f0086034c002840b1a7a04ae0f5834e816304b4095800501621d8c096826f0086034c0029101106204d41c88587081638cc69e8cb1063a0b741188148826b4aac096c12b000a04b46ac8043000a16f47388bc1063a161c5f4412d825604b413780430a6e0d140f5877b01de1efc1a7800519124c0c6a9412d81a6010c0028d09260616f47388c65063a2e840e38d3a8257034c002812b0a6e1dd473d91431a4904ae0698025000a2f2c41880e11b9e128c69240d988f61b1418d40d3881600d4743804302be0014040805d006e35fc6f8826f04ca02d4069910119220a540828bcb01de2592058c005081635aa021c00519b602c4021840b000a37c401291bf058e3a6c2f48139000a02040978fcd052a04ac6a58d5318e609bc06c412b82720014139813501b231f463284a3193d0366095897e816303640028dee8087036400280b100ba009409c840b000a38f46598e9b237e0b1c69f8e191ada010c946812f17de3f342298da281b3102c01b800501b237c42f48571004a0014040813d1d3607bc1638d591afe153c00286151082349206cc0750ae205a430a80d88097012c07040d9804a001466d8dcf1d360364692812d179613846d941698bd215c40128005010235fc0f78cda82c302b4673414f8816052e0608e9b072d05264dc84bf136d051607781cb03f904fe201849e827b001466d4135800a36ca08cc1191fce3f8a08dc1150a6e067208ac05d05a902c602e8e3a810b15b4100403780ba00146f9400d86e607841b0803707ca019c80580330872021405883f72162488408281d1001a298a058d00b0066021421c801104c6447c03384d7026a057c275800d020a046c058811504be144a09ad2af03a1046e21c808514d900de01b81e0822b094c28d8a6c806f0d849108036816307fc1fe8a62806f0f940ce83d303a213ac1c8803701624404016900f0ee214c42898439010a2bb2058c1d1006e04541e98129001a0e4427581770f1e0a841b382d501f60a5c013842f016104561e98129001a04141c884eb022a00341e98391025213ac0bb87911dd23a6c09a82a0822b097477783d309ae068c23e8513142e295c5198f93022a0ecc3718a4f06a629fa01bc3d303a20e442758037005e440480787710a2614c44ec403785aa074401982a107a612bc07a878f0f2239ec774811b006e43741e984af0f223ba43c78e7b1cca03ec95180aa826b030405581eb008206da01bc3d3006e093474d80c0806f0144981816901f6450c73580c1032e3f3c132853d006d02c6136876b1cf602c2096cbc517d607b45d0405d9062017207bc069072d03567a88dbe81a304a42c6406580664464132806480ff39f475f907680bb01741b780051bda3244068805d0102014c66d807f038e37aa068c05d06de00145e580051bda0174034808100da42843b880e100a637ac6bf8db30246373c11b8cda81670984160405380d216dc029407f890e0172029c0b31e460c6c029836506f2167c987405d80ba01d60028df080bb02f402e807f2376034403f405d825a009c03f803b00ae001406a836119b604146bf81e701ee37ac093805d1bde07cc310805b0eda3c6c89e8df50682438c6ac83d700e901760028d7f19b601746fa86250679017600283610a06438c77283d700ba373a07bc12d03ce00141b084710686356407b80bb1a49035603f812d00ae00141b08cdb020a106c743827703ce13f42818d251ab237ac6fa82490da6258c4bd92e7063902f60028c9080ff001464880bd000a0d848408804807b06743bd87bf007a1dec3df826b026a0f4a01ec0fb00fe0f4c06080d5007902f609680bd004e001466d8ded13ea4ac205ec03b06fa07448c881c70eea078409e837d033a0eec09880bc827b04dc7c08f8f01f608a4060413584a22c3a098c0ef028646447f3922e825b021c0028df1000a43fc402411982864792070c0d91df5035e2058bd2810f00145e5402586c20016070848301ae021c0128005010204e464d843902de04b41638118825b009489980d681c3021c00280e11bf9035e04380051c1e038406b4119852a0e044dd40e1810e0014012908105a9035e2058dfc817f05bc65d4087810e16dc012808106360dac05985e101c2014a059c06921023c8c16391bb027216dc1998ebf036a39f477a812f251a098c00880d7023202cc05f8ec52059014e03485b7063646ec791837906d60d941638e9b02722c1483b85e104c63f0428f859b0a8e3e5c18486450c8e014c0da80d9029e3bd40978f690022046405f817f028a0cec18940e180d216dc282850f0d5616641bc40d783f6073a063c5b70b3e169490a8ecd15a61782059d07507c60c2c17d81090315) (ReplayFast.packedGroup 6 0xda000c18f008215c42e5810d036a00042f4829d03da02c402580488083017c08e83ed0162063c0f5804080bf050c1f9811c80830fc40b4824f0002047430780410286017c53e840b0075017e05e83f3038a0bfc5704041805201041c88f3900bd000630785e9053a153c0008ef700e63c841c040738c1e153c0008ef90fd21d8416f818e80030ebc2a7860f008201cc0c78001001207b429583c3036101ce0d182592202050a031c3e10161009e1239158802318540bc400d82be000e00180c101c2000c26580c0801704540f04003801610ac0e880bd07a600340ce8067054200440f08129004e0b7407780030f0e1e0c87487b30f22202c07d8073048e06640a080ab06fa13640b8915d0919009e00881e1001a06741b3803320160f92008c0bd001a067403382a1034e074453e836701de04141a5400d801a0d9c0088a7d03c10046006836702660f4c0e883e500d24c0c16a877101f60a848a1826d1d121edc095400d83a2002c215800d01e20d82006c3d3001a0a8416e812500061e0c3c880bd008a0e448c6816c801b0b74092802b049a07ac0778007000606b43c280090eda016a005c1d101c60a8407b807706ce009c07783d30022067409f800d018207ac16e8007035a0024005805b0f0202ba003c0ef0f3e1e843c2876f015e001c0db400d87a604fc07182a101de0df40ce8391024a009c01a814b01f6018c2e58265001a451c0f084d902ee1e3c3c8876b1cf63ba411380090016065c0a2406381c6067415080ef07a60e440a5813f024a0e5c064840b03c241948f184d30da216b40bb80930f1e1e5441a876b0f7e175c0fe82b70a520b64031414b806a096474d91470b0504fe0ce8251049a052a008c3d3017a43a407d81cb017a43a409f8263072e102c0f0906523c6404400885ac827f0744039807706ce0f4c09280e3054203bc83681e1027e04440a783d3034e0b740e38a2914860b9c19381f4838f071c924413f87a60d9c7c78a0d0182449491e4077806604cc7a380990f2607341cb8ae500ee3f3c09f902522ae17820e6cea3080d072e1258247029501ce05e886110b201ca055c0bd02ae0dec4308073815601cc16a40f7817a03dc23e8157063626c4364808e81ef02f40ab847d251603dc09b8406838f0cd419882c881ef02f41758396801b03dc16a839704d209b41fa4005800a00320e2c005047906ee002858e836b001485b41ab800a2c7a0d4c0051821068e0028c12832b00145ba418f800a30220c6c005180d062e0028bfa80c30014030417b800a30920b7c005184d05a60028c2282cb001461c4149800a30da0a1c00516e504f60028b7c826300145b8412d800a2dfa08ec0051865046e0028c0a823300145bc40e3805a4044002800d01c602f4033806923d647da08ac06907c9038e016901101c33a6c2c140d581aa28c456e846b15b1035606a8a2f08c22b6a06ac45908ae28e2053c0a701aa27b44fb89c712de1e244c940d581a627c4230896c81a7116422b8978817b00141b940bb89662c1a05cc005180502de0028c30816b001461640b1800a30a204fc005186902760028c1c806f00dc6c08005179a019c617408781e229aa040c30521261e940a98515040e2d6203ac051230a216418283ed2192039c22591cb074a191432986a9240500f602291851e6a00b4738841f007900de5e68075006e00ec022808100620a742f48f35230a021c20f9201052601ac18882fd0646027405b8078813b011417e841f00d6424408340879e4202062e5829d23ee02048e181e0810337e404085cb021a18ec4d94081800a30bc01681e1008a0cfc2e5829d0bd23c3479a8d27050608b429581ed1cc20e7c01183ef15f62d246e8828701c637ac91689a50a9e0cd419b897480eb01d45e6405d80ba106a03ac075000a106c2f4800c80eb00142f48c2f053a37ec02ec7711ce201140168f0d1e6a107c8c2817d007b01ac149883124d100ee0028c2e806f2f3411f9100804b027c18d4005804a00146f5800506c243fc01b803d0102009400e80b900ba09bc03a860f0076172c04385370ef61efc7a580bb1b6d017601b8081004a06a405c403d800a35fc0408025013a00da01dc831007a04b47b9803a807b017401e805d004a0014040801d1afe050c03a80b101a64d5202ec0bd00ba3a1c05a40bd825a069c0128081017200da058c445016100f601e803b00ba020405e877101c2048c6728d890546046470940bd807a02f402e8ce51b122f540988e12807b04b4840803b804a078401d803d00ea017408a81d125d6067413790210ef61efc1af403b8076077a04ece87017100ee05e803b007a01d40e88115026e3e3c060855501f609541e982b505e100f625580750b96009406a820d033a12ac03a805d0b96027401280d5025e01d412d803d0235035608e81e0816301d4137927480eb01d409680d50162069c0128005010229f402e813d0a1213f405c8dc7196638d471f8125096e43fc5f7413d8836035203ac12d004a020405881a70172017409e8075000a33d41638d6c827b04b406a80050446017467a850b02c904b601280051bd5034e069902081ab02c406a802503c1035602e81a7000a0b2c0408025017102c60588e9b00e9034e3bd88170c3209bc7bc40b5804a00140408d39017234fa058c025000a020469c80b900ba)) (q (ReplayFast.packedGroup 6 0x10410e861503da4cc41d683271569016e1508143106248840828b9117062f3c0298037237e2f1c10b8bcb0872110c217808680b3004c02d80538466050a020c04100122ec45e8861505422f5c02980610a0a3d9c5c8405397ae2f3c37b800917622f4430a85e909c9010615080610a1e2e440048bb117a218547a98bbc80130a8420d81430542002402981590bd2140c4d8837b08fa055c1c1808f09a209d42268653068d00260a182a1060a2c6c58c8bcf00822e4402f808b011a46147cc814104d22ea4030805902a62f1c02e83a5179610648d283d707f61f344078203001239ec7f282c880bb01040308059178e050c02f808b060a054c7cc8ba9011a09a40a08bcf0bd212cc5eb86f7089e018c5e58443097202ec407860b1cf62f4c0d9805c80c72f1c2f4808517a1018620d82a080bf003c161900b00b7035c01b40418542050c0208bd308363f34805817d1e2d0106150841b0542142c020405997962e440068143237e2f447cd8ba910b20c140a0907d04d201445e784d30bd2016401b85150832016c1ea854d073a4a4418d811300be20dc2f9860917a6178c2f08bbd05721d24068405f9cf6035c58d8b19016601765de82711739016e006841907ae2f3c0a08441096a204440181d910622e0a02ccbd104d2134c2848bd70dee18444098f7880a7056c680404b82ae26c418e808f046a169a008c37508fe120424385b710620042010c70d02b60082024c40b013d00e604483cb021e0774011401d870e060a009c0130b76120418d4013802608cc000401380260bac0004013807200041e98e9b002616e42db8db7004e00746da80491af23464131883100ce0f0420c83052016087c1eb8847001e022c0a08db9190a36f407787a31b5e0f546d9844123d24454401881080933a6c2db829d00962ef40248db8809716dc02e8000809336f401ec61507b900762db85b90b7a000401e805120fa216484683d501ce112c00e8d791f9a106c8798ccc803b191414e8ccd233e3c8c17e8699003900f601e8db70002085c0248db2807b00048509091007901261fd8ccd027210e46428daf239e09e457a403980020f4c8e1922110620bac0828db7199a46fc8e18e9b087200e46d98047190900e668f8bc31b82117c6e24027a0e21c4c010c387011d004e1e9831b08fe004a00ececf1b7e1abc056401380020c6c009802b00423a6c01391bf0832106c1eb8049009608fc02985e1003a1d2401c8155022601e4007808d07963f4c92f40398116023c976803905264afc2d7854d00b21f8c1e38dae80b339ec68c85931a9d0076000841b237e008474d801d0a2a1bb41b484bd0ce6023c9768afd05264afc2d740538096012420c841b0bbe16940298dbf003a0ecc28a836d0159014e7918b3701da3b5a025c001063601f403d800f0226022a024c41b0832098c2f185e50b52072475f402780020c6c009802b0042133c0138263201610641829241001e178c1ce84e910b1009e00e8026805708e418d40279d360084256821d0042000401388591b5d009e000883102a6044c03c800f011a0f2c17e81e3020613a46678bbf203a321a010c2e5000100769108000802700042318b051d360ba49108831020a2cdc00885e11dae08742568ccd190a40745de4011820a290c18e8f4306ca0dac2318b0500220fec28a86e30e7e483c32e4011a37e216410e85150f4a1d243a6833a800305a401085b70636120418c80010022004c1318419083641dc03f873f0e9a012414485fe80273a6c04e818f00a6012c00980a100560b740a1801d03d614a40038451004e068a029c0210b6e0c7402980b88097008488082650026028473890a10b6e01b41b5836f00a61454025824302d202e402c89c30722027202cc0a10389012e2db826514863f042f04049a1420162010c0010291004e00081490026057c032818a8027062c09c80b8802301a403040019062062c0b480011d0e063c16e80011d0e00441db82571f9a402c00982630b7a08ec08883e9106219ec17682c72142050c01d80b901de10e408280b5085e2912008c0011f9a04bc00090a10286004400088311d0e098c09a90a1038a063c0d180b902d203bc123810514510046418818a8003000488081430022000488c40119d36027400080110b7a0b1c05c85e30a5200760c781eb031605a40e2824d000e06ba008c5e9052a3a6c04e80012202062c1c081a3031e02d412081eb01e62aa48948a2680030274008815f003a00440008021025e06ea010c0bd00223c8c008825d0272068c8a187b102d2062c0b287d305e50046132825d047e02f42f480210096027405c805b07ae0fcc02483910346017c08d80111a55017e13691431d121edc08e86151e990126024818c80b7106405e4049835205bc1c4817a804309940c78169013a17a412e8295017a01240f481ed03d604b409891bf04da065414f83b300423c7c09e844f0232110c4de4049809209740b940498bd2097414a826513323dbc4dc83910171000605e840b0076132c0c780630092007401d8143013a02d430781c303d6093c01481a70092000407a81ab0346059427b8399056e1eec3de8ee91e363cf402d83d902ea0f5c02f8039079e01cc09d811e80e70504534400180e600048d4407387ae46a2031c2c30075017e03181428093015c87f80418816) (ReplayFast.packedGroup 6 0x14c92790ce812f032402980510bf20f54260841a8043036401040938976130c1ad80868117100c04d8fc4807300e406b80b08073012c01c80d1016d00e6059808b0fc202e401c80092186024c04b80ae807302e4045875b016a02ec07880bf005a050407291a50071022e04580af881602f2045c08b009602ca045c0bb1d36022c00980b90efe045c79180b7077e20c40574117817612ac2418072812f03241348e89002600ac74d809704e2022a01cc3ef0125009611680228003009401c80008043008400040118022000208ac217000104068f7800081fb009417140fb804a0e5207bc0251fa503ce998800081e3009459840efa1260002076c417000103ae0128d7881d3064400040dd81ba0002073d185000103961d5800081c72d8400040e1829a000206dd1db0001035e119800081ab45e400040d1a4420002064d07d000103067a18000817f3c34000404f809e000205ec0251b0d02ee012819c817300946bf40b7804a331a05ac025166502ce0128d82816300946c040af804a31da055c025052502260448000814b0a2c00040a3804a0eca04fc025076902760128266812f00946a24093804a35ea047c025043101160228000811b009410e408b804a342a043c08f00010216045800081070234000405180a20002026c001004a0c3c02683ca810300040278538803b0004148801d011d01de012808102ba01dc512408192c2007c03a80f501e62b243108c53159a1ac42b24077804a05740138a1f01d6288a03ac0f501e63162034c0012192446c83e885906ee025a033c333092e1bac02e831a80c303cc66d405b90660002003c0070359014e42c8000804b00049108003004a014c6f8802500ea3dcc402405980b20002013c05b004e28842c48a8080b72a1451185791505009e2b9857f143d00960008075004a01b4029806100ce014402d83ed004e4a6c32783d4804f0004033805110b241f4029806d004a01d4030805b07da01dc1ea9291060a135c1d280690626211c3288f730636045c01386430de21d4c19681a1258901de000806d00ea135c029802500b6112c1e486450cae01dc051405b80023dcc18290c922364a6c225805b24f1019e000807500ce02044188f23020902064188075010200040a381928103000401280751ee6020c033805308320fec030806d00d20c1474390e901021924189864b06c607e42e482bd26560c6c047811300f9020e000806700122cec5a38b2103822d2a040c3a704260bd2030c00100ea00940368069060a019c8898281011e0a9c0a08061074a395492040618002019c004829d0cb62cec0308b4a80ef00040288f9b0a460f5203ac025058601ce000922100c901b6000804d02a6022a032c5150835014e000806d028e106c012805305861452029c06d00a60c6c0898fcc80a7000420c806700d201941fd84d723b63dcc38a80e500b201b40a38153004a0f5c20d84d308c6172c1828009080616e416d83d508824a6c758844b0202472c1d283210c8a0c5409180730a8e20c40098263020a0bb416485e714ea1b44029804919b601d467d8c5701e601da03ac48d1016200c105846e80a7000403381050012014c03a8def03ce01da03ac00100ce002414e80f501b601d403b83d11086213c96b8a711496294c52e842f085a1f62029c07f00ee32dc6958e2d00a635c203fc0f5090901de06d80750ae616145434075946a291c1aa8a5880e70004036802508360984040406d800201a4032841900ce21641fd4069800209f40aa808e80cb000403482110116054c849806700ca0c040858691004a46fc10b930b01ca0b0c3268b2b165e004c123826301a901a65a28065800208440458153060a46fc98580652126009420d823304c60c5c28a4065800200940338009053a2ca432d8b3b1686117c5a5406392ee25a415589608097012c0004055817e38ba024ccdd00aa336a012c02523a20002012c00108fa055c00b8121011e09d402c400b8002056487284fd08e20fb47b9802500161132000c00114fa0122030c4df078900ee1f780088003000401d40498002018401d400180020122030c061017a420405c406180c2000404f406180c6047403091c3017901860c580b501e2018405b84df02be041403280bd026e0b0c50b8a19013a1424312816480c7062c0af80b501e243fc082806280cb04940b44063858603f404e4061a34602f202fc18301590176320927680b7107426b911310b2432403a8ea70ca6009a02cc3db02aa0dfc047402b8b7a00aa029c247057500168dd80048017441c2104005817a46ec029800b000a0364010400580163c54002405382a2002c0298f190009014e283841a80170bbc8dd800a8083015c02080ef01ea32d2020c0a519ed00de910816480233c8401a8e87033500260a1823302864884020800917aa050c5e6840b17a60a8401b8b1b16320dd42db841b083211fc2409241018e3b5c28a85e10e9a1cfc008819f010501060048bd502862ef45e6840b17a60dd4150841b006e2c6c58c805120fa21641bb8bcb07aa42a42fe8041172214548ba81531f52044c37186a7209a1d4c2a0848f0d060ec45ce8f4701d22e0a020d2af028500de01b8bd30542468c4fe403780120dbc5ea40098286012c029803701ae01640a18e9b173a20c45c182dd244200245d8805b17a2))) (q (q (ReplayFast.packedGroup 6 0x330c0f5838b01b601bc042899d069a044c4be403f803a339a01dc03b081200d2016c011008a0214034802d00f601e41188113063500ee022801e806b035c66e4033978a00e2010c419000500760018021003a00cc0c3841a80670074010800301aa060420d401d806600840028715003a02b401080050e2a000c00e80330072106421f8035059a26ac15589e2806b1c54002801d059a1cc438c89e48067035c38a80330ce61042019c0210e2a001401a81d68043035c0018715006600fc010803b06661bb433981d68077000c01f8715004200e40568419059a10fc01d82ab0e6226aa020c41b000500fe06b80030e2a019201dc0030e2a278c38c802113c900d68af83e3010d00ce38a80a280430084049841a8063324416e8db2803f00ac0418085005a01e4000811306e9006619c80b680133c84004400b8836007c00590810a120c0c27e86550e1e0be418380b70606027c32386af01e22d0c5918b5f01ea0e645308a5b0e3a2972007cf211d360042005cb43003e006400791d30c8e0be4168841b001600c4002817d0a1e061c0c2929b0d5e029a018c2f9060e02dc4b680f51645002e16989d105a227141a4835113aa27cc0c3874d0015007e022802d067d006601a8019008a00bc19f4019806a474c17c830705a20b5c00c80b70066033200cc1390069003e8e982d10032007c88280cb001e02140bf841a803f474c17c830705a200d44c3801f017200c45904035968e2d0c2178b20803f0114077801985f20c1c16b82d123a60064083801f164200c40248127168d00c64e280a912d9007e17c830705ae0b448e98019020e260459040198196033c05b802e802f03cc1d480e080230024001c0d10005002e17c8303013d002600480d1002246fc04d800b002e00e420d80192346028c377804301f613ec4f140198072145453e808f03ce25dc3128ddb193a37d49498e06802f004404d800b237e3dcc78f804f1bee37446f5845f2526349c64981332255002e068800900163dcc41c400b8022026c01c80d1001607ac00b8cc28017002c00bc0732255002e0688ce70022002c02580d108361454060809b002e023419b832f05f6017c24e801e802f00e40048625016a0274557400b8022026c068800b001e00cc01a808301ce00c407b80170032008404f804d017600e401d81eb198500ee4d68961133e0104390871b135239a44d54019802e03440058033007200247b9843900e2012430789ee802f004404d80d1001600cc026800f010600c405d80e701ee00d401c91bf0012005c7b98f1f0872106c08a801903d600ea00cc03901be018c4bb896d12de1d3c30780d31a7d005e008809b001600cc01a800f0106039c07b80d1009a00c405d809f01f600e44cf896903d6037a005c0090072005c00580d10816006401f80a301f6277a01fc60f0c4a35da00ccf731ab5005e06880110136005c005803f0032013e2058008807f00e453e8f73011e028c07d8969137209b401f401980f204cc00480d10022026c03c8017001600e404381130636017423a843d011e01fc4bb896d0c1e0152005c04f002246fc0688cd7002e021c0688011001601ec03c809d1ee60074051809b00ce050404180190832024420d80ad09a6381c1e28cf6802f005c20c404f81a220e4004401780a6013c055838701fa0064018807b00f20134008809b01a202dc00b8a7d1ee6019c04e809100ae03ec056804112d1015e7b98160802f01ec04e804d01a2004404d8031016e014c02780ab070e03f400c91bf0012106c02b81150a2a20e420d804d01a2004404d8031016e014c02780ab070e03f4044801700f200e4004805b0b561d242d28063012a058c4ef89db0b9a278a02dc7530666152c378867f019a102c03f8deb017a029a02bc0391e3e1bbc04880ad1b7e339c05e804301ea38c2029c07900020212008c0110996016a028c06118a900ee0f389608023004402d4027811e2582008c0d10012016401d8011004e014c0354027a25604cc20c80570836036c0418085007244ac74c8035011e01b4089810f0636008c0dc92910b8206f4028844b0c8a1bc403a8621012e009c56b807703ce334203ac08f1bde01d44b9852712ed004601d804b002201ae02b841880773a6401a8045010a00ec89580d1001220c40878023037206240de806b22da0ce456480fe80b702d404e807b005a01f401c400980b6002205ec039072225a203ecbc500de265a00fc07d22560272004c0d119c60024418801f1bf50026016807902660114042802d00f601e41de809d001201a402280850226043c18d81b900464a4403581bd22da0ce45648e08803f057c24191410872023c00f896c816b08fc74c8039016a093c1228d04816b08fc01c8e991ac2090469640b3865206fc0464073826e01ca018c2fd05f602aa004c031016a02cc0044069808a020a012c045005e0094041403b807601a202bc05707f502ee02b81028173015c08440b780ae042a047c0570209023602b808e80df015c046400980de0022035c06b001102d6107800881670fcc004402d805a0022017c02f001100c60188008808b0114004405f8e2a017a048c5a5012101ce02580728163146401c4021804212ca057cf3f0071006e00d80ea80df0114037406b808a01aa04dd1c30011025e0f9803880a301441ea4053812e) (ReplayFast.packedGroup 5 0xcc086805300de0fac0578001001600d2003c007008e013c01e4007808e00142e580030092006c01a845f005d00160068015000a012c004802b1d36004c01c8007095e1e343c887e11dd202bc79e81eb00aa430c69440079a4a35640f58029049a06644188c910062001a002c015000a005c007804119ae006401d40179d36005c024883100a2009a00bc01d007d00261eb802080070024001400b8016005a00ec01d006d0156142800280a7035c31d404f9e3e000a026c0d701c5012679180028003000455d404381ae37f201ec0d71bed00ee00e8dda8067035c6fc402f81ae37aa012c001055d008e06b8dd08037035c69340198a1e000a002c01d0032339c6fa80050272381c0e08c9c8033000c7918f1f19be012466d4015802a000c06b801d1bfe3c8c66e4015802a007400180d71d3637fc6f58d271e3e11b200ac01d0006035c01c8dff1bd637440098e9b1e4603248df84190066349c66e826907ae3cf479b812a801f46fc001400d80060074004800d1c2234b46f88f23237e3c7c0148ce31bae3d14701400d800600e400880e90012383c01e8e088017002c0014001800200340074001801e00041c880388003004c0218001005e01ec0088099004900060219119001e00e41c88015001e00e41c88013001e010c01c8391000200642b88081016602846dd841901d216ac02c860f1b790066790806e8003003c01c839107160a7c02689a700020054052801b002636ea00ac01300210006007803900ae01541c5829f008615c400c806302ce058c4be8095011202640008053002a030c8ad802303ba08b40d24001803a003c01d8039072201341c585710032018c0b3897d02c60254088899d02d6268c1c6804301423b4c02786a50e9226ac07c82230002004200cc01d001e057c01c83910086028406e80b700320cac0278ed300a501360078039072207ac00980091a3100068df803b1e3e04541c581db0832003c01c829f0086002c0af86a9018e169402685e1016e022c031816702c625f404a80c50001014e029803880b300745018ed31395015e01c82a50552269a02ac9b50071014e4cd82ab1395013e01c89a90556280a023c01d01ae37fa013c03900de2f140134043801e010c01c839102be023c06b8439190a36d40238db28087011400f802c807703ec007c0d10072074406b8cdd0812007420d8ce70a06337c66d800f19ca00ec6668e9b0056106466180b1198a016401481eb228606643d7879d0fca06b4861834919ae26741f6806e801f007406b8cdd0836339c2818cdf19b600ec666841901d20164008800f06ea010c8df8cd7009307044188c548087)) (q (ReplayFast.packedGroup 1 0xe0018001003d000e0228001800a102c003804d000a172c01c80470046004400180c9020203b400d8269005e010c12781eb0c1e00943dd8ee9001e) (ReplayFast.packedGroup 0 0x180010059))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26767 : (runProg 6 (evenMask 217) (s26767,get4 s26767 0) p26767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h77 h94 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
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
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s26767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R (R Z4895 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1899 101),Z7048,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7759 u34 34) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R (R Z4012 u8 8) u72 72),Z300,Z300⟩,⟨Z1184,Z5042,Z1184,Z1184⟩,⟨(R u101 (R u77 Z2322 77) 101),Z7234,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z608,Z4504,Z608,Z608⟩,⟨(R u91 Z1382 91),Z5793,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2465,Z7482,Z2465,Z2465⟩,Z3240⟩,⟨⟨Z813,(R (R Z4755 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1591 91),Z6750,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2655,(R (R Z7646 u34 34) u98 98),Z2655,Z2655⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4947,Z1041,Z1041⟩,⟨(R u121 Z2093 121),Z7110,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2872,(R Z7801 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,⟨Z1208,(R Z5153 u120 120),Z1208,Z1208⟩,⟨(R Z2376 u102 102),Z7259,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3075⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4592,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u27 Z1401 27),(R (R Z6194 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2523 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3271⟩,⟨⟨(R u65 Z872 65),(R (R Z4789 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1632,(R Z6799 u108 108),Z1632,Z1632⟩,⟨Z2682,(R Z7670 u108 108),Z2682,Z2682⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R Z4975 u120 120),Z1096,Z1096⟩,⟨Z2170,Z7141,Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z7836,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z501,Z4304,Z501,Z501⟩,⟨(R Z1249 u120 120),(R Z5378 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2415,Z7292,Z2415,Z2415⟩,(R u121 Z3137 121)⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R Z1470 u13 13),(R (R Z6540 u34 34) u98 98),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2585,(R Z7551 u108 108),Z2585,Z2585⟩,Z3294⟩,⟨⟨Z921,(R (R Z4826 u8 8) u72 72),Z921,Z921⟩,⟨Z1773,(R (R Z6832 u94 94) u108 108),Z1773,Z1773⟩,⟨(R u101 Z2740 101),(R Z7699 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3563⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z1134,Z5011,Z1134,Z1134⟩,⟨Z2233,(R (R Z7205 u34 34) u98 98),Z2233,Z2233⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z550 91),Z4412,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1330,(R Z5613 u120 120),Z1330,Z1330⟩,⟨Z2443,(R (R Z7449 u34 34) u98 98),Z2443,Z2443⟩,Z3192⟩,⟨⟨Z780,(R (R Z4735 u8 8) u72 72),Z780,Z780⟩,⟨Z1521,Z6580,Z1521,Z1521⟩,⟨Z2630,(R (R Z7594 u34 34) u98 98),Z2630,Z2630⟩,Z3326⟩,⟨⟨(R u91 Z979 91),(R (R Z4856 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1827,Z6858,Z1827,Z1827⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7743 u34 34) u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3743,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1027,(R (R Z4902 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z7085 u34 34) u98 98),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2860,(R (R Z7763 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z343,(R (R Z4028 u8 8) u72 72),Z343,Z343⟩,⟨Z1189,Z5075,Z1189,Z1189⟩,⟨(R u38 Z2347 38),(R (R Z7241 u94 94) u108 108),(R u38 Z2347 38),(R u38 Z2347 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z615 u108 108),Z4520,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1387 91),(R Z5853 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2475,(R Z7494 u108 108),Z2475,Z2475⟩,Z3247⟩,⟨⟨Z822,(R (R Z4762 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1598 91),Z6758,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2660,(R (R Z7650 u34 34) u98 98),Z2660,Z2660⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4953,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2112,(R (R Z7128 u34 34) u98 98),Z2112,Z2112⟩,⟨Z2876,Z7815,Z2876,Z2876⟩⟩,⟨⟨Z471,Z4180,Z471,Z471⟩,⟨Z1216,Z5313,Z1216,Z1216⟩,⟨(R Z2381 u102 102),Z7268,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3096⟩,⟨⟨Z687,Z4612,Z687,Z687⟩,⟨(R u91 Z1422 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,(R (R Z7526 u34 34) u98 98),Z2541,Z2541⟩,Z3275⟩,⟨⟨Z898,(R (R Z4796 u8 8) u72 72),Z898,Z898⟩,⟨Z1651,(R (R Z6808 u34 34) u98 98),Z1651,Z1651⟩,⟨Z2689,Z7680,Z2689,Z2689⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R Z4987 u120 120),Z1102,Z1102⟩,⟨(R Z2217 u108 108),(R Z7152 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z507,Z4332,Z507,Z507⟩,⟨(R (R Z1253 u72 72) u120 120),Z5403,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2429 u103 103),(R Z7427 u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 Z753 77),Z4688,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1501,(R (R Z6548 u34 34) u98 98),Z1501,Z1501⟩,⟨(R Z2592 u98 98),Z7570,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3302⟩,⟨⟨Z927,(R (R Z4831 u8 8) u72 72),Z927,Z927⟩,⟨Z1799,(R (R Z6840 u34 34) u98 98),Z1799,Z1799⟩,⟨Z2748,(R Z7719 u94 94),Z2748,Z2748⟩,Z3569⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,⟨Z1148,Z5019,Z1148,Z1148⟩,⟨Z2238,Z7212,Z2238,Z2238⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1355 u94 94),Z5641,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2447,Z7453,Z2447,Z2447⟩,Z3201⟩,⟨⟨Z793,(R (R Z4740 u8 8) u72 72),Z793,Z793⟩,⟨(R u27 Z1558 27),Z6694,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2642,(R Z7614 u108 108),Z2642,Z2642⟩,Z3352⟩,⟨⟨Z989,(R (R Z4862 u8 8) u72 72),Z989,Z989⟩,⟨Z1837,(R Z6864 u108 108),Z1837,Z1837⟩,⟨Z2806,(R (R Z7747 u34 34) u98 98),Z2806,Z2806⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z4908,Z1032,Z1032⟩,⟨Z2028,(R Z7096 u94 94),Z2028,Z2028⟩,⟨Z2864,(R (R Z7767 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4044 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1195,(R Z5098 u120 120),Z1195,Z1195⟩,⟨Z2358,(R (R (R Z7250 u34 34) u98 98) u108 108),Z2358,Z2358⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u77 Z647 77),Z4536,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1391 91),(R Z5865 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2482 u108 108),(R Z7505 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3262⟩,⟨⟨(R Z827 u72 72),(R (R Z4773 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1620,(R (R Z6783 u34 34) u98 98),Z1620,Z1620⟩,⟨Z2664,Z7654,Z2664,Z2664⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,Z4958,Z1072,Z1072⟩,⟨(R Z2138 u34 34),(R (R Z7132 u34 34) u98 98),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2880,(R Z7822 u108 108),Z2880,Z2880⟩⟩,⟨⟨Z481,Z4260,Z481,Z481⟩,⟨(R Z1224 u8 8),Z5324,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2401,(R Z7275 u108 108),Z2401,Z2401⟩,(R Z3102 u108 108)⟩,⟨⟨(R u77 Z701 77),Z4632,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1426 91),(R (R Z6454 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2564 u34 34),(R (R Z7530 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3279⟩,⟨⟨Z906,(R (R Z4803 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1655 u94 94),(R (R Z6819 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2696 u120 120),(R (R (R Z7689 u34 34) u94 94) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R Z4998 u120 120),Z1110,Z1110⟩,⟨Z2222,Z7190,Z2222,Z2222⟩,(R u121 Z2939 121)⟩,⟨⟨Z511,Z4360,Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5408 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2434 u103 103),(R (R Z7437 u94 94) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3158⟩,⟨⟨Z759,Z4704,Z759,Z759⟩,⟨Z1507,(R (R Z6556 u34 34) u98 98),Z1507,Z1507⟩,⟨Z2606,(R Z7579 u94 94),Z2606,Z2606⟩,(R Z3311 u120 120)⟩,⟨⟨Z934,(R (R Z4840 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1814 u103 103),(R (R Z6844 u34 34) u98 98),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2768,(R (R Z7735 u34 34) u98 98),Z2768,Z2768⟩,Z3599⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z3980 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1163,Z5026,Z1163,Z1163⟩,⟨(R u101 Z2304 101),Z7218,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z578,Z4452,Z578,Z578⟩,⟨(R u27 Z1364 27),(R Z5747 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2451,(R Z7470 u108 108),Z2451,Z2451⟩,(R Z3209 u94 94)⟩,⟨⟨Z800,(R (R Z4744 u8 8) u72 72),Z800,Z800⟩,⟨(R u27 Z1565 27),Z6735,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2647,Z7619,Z2647,Z2647⟩,Z3359⟩,⟨⟨Z1005,(R (R Z4873 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1854,(R Z6868 u108 108),Z1854,Z1854⟩,⟨Z2824,(R (R (R Z7751 u34 34) u98 98) u108 108),Z2824,Z2824⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1036,(R Z4917 u120 120),Z1036,Z1036⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z7102,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2868,(R Z7780 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4080,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1199,Z5116,Z1199,Z1199⟩,⟨Z2367,(R (R Z7254 u34 34) u98 98),Z2367,Z2367⟩,Z3052⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4552,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u27 Z1397 27),(R (R Z5990 u34 34) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2486 u108 108),(R (R (R Z7512 u34 34) u94 94) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3266⟩,⟨⟨(R u1 Z836 1),(R (R Z4785 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1626,Z6794,Z1626,Z1626⟩,⟨Z2675,Z7665,Z2675,Z2675⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨(R Z1092 u69 69),Z4963,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7136 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R Z7827 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z491,Z4280,Z491,Z491⟩,⟨Z1228,Z5366,Z1228,Z1228⟩,⟨(R Z2407 u39 39),Z7280,(R Z2407 u39 39),(R Z2407 u39 39)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z708 70),Z4652,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1430 91),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2574,(R Z7546 u108 108),Z2574,Z2574⟩,Z3283⟩,⟨⟨Z910,(R (R Z4815 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6826,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z7693 u34 34) u94 94) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3546⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R u70 Z1127 70),Z5006,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2227,Z7198,Z2227,Z2227⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z541 91),Z4380,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z5473,Z1307,Z1307⟩,⟨Z2439,(R (R Z7445 u34 34) u98 98),Z2439,Z2439⟩,Z3178⟩,⟨⟨Z768,Z4724,Z768,Z768⟩,⟨Z1513,(R (R Z6560 u34 34) u98 98),Z1513,Z1513⟩,⟨Z2621,(R (R (R Z7590 u34 34) u98 98) u108 108),Z2621,Z2621⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z967 91),(R (R Z4852 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1823,Z6848,Z1823,Z1823⟩,⟨Z2784,(R (R Z7739 u34 34) u98 98),Z2784,Z2784⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R Z3996 u8 8) u72 72),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1180,Z5034,Z1180,Z1180⟩,⟨(R u101 Z2313 101),Z7229,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z589,Z4468,Z589,Z589⟩,⟨(R u91 Z1378 91),(R Z5775 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2455,Z7474,Z2455,Z2455⟩,Z3233⟩,⟨⟨Z804,(R (R Z4748 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1584 91),(R Z6741 u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2651,(R (R (R Z7633 u34 34) u94 94) u98 98),Z2651,Z2651⟩,Z3386⟩,⟨⟨Z1013,(R (R Z4883 u8 8) u72 72),Z1013,Z1013⟩,⟨(R Z1867 u98 98),Z6879,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2845,(R (R Z7755 u34 34) u98 98),Z2845,Z2845⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1022,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1022,Z1022⟩,⟨(R u101 Z1901 101),(R (R Z7072 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7760 u34 34) u98 98),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4016 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1186,(R Z5043 u120 120),Z1186,Z1186⟩,⟨Z2329,Z7236,Z2329,Z2329⟩,(R u121 Z2981 121)⟩,⟨⟨Z612,Z4508,Z612,Z612⟩,⟨(R u91 Z1383 91),Z5799,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2469,Z7486,Z2469,Z2469⟩,Z3241⟩,⟨⟨Z815,(R (R Z4757 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1592 91),(R (R Z6754 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,(R (R Z7647 u34 34) u98 98),Z2656,Z2656⟩,Z3415⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1042,(R Z4948 u120 120),Z1042,Z1042⟩,⟨(R u121 Z2096 121),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2873,Z7803,Z2873,Z2873⟩⟩,⟨⟨Z462,(R Z4108 u120 120),Z462,Z462⟩,⟨Z1210,Z5163,Z1210,Z1210⟩,⟨(R Z2377 u102 102),Z7260,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3076⟩,⟨⟨Z671,Z4596,Z671,Z671⟩,⟨(R u27 Z1403 27),(R (R Z6310 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2525 121),(R (R Z7523 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3272⟩,⟨⟨(R u65 Z875 65),(R (R Z4792 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1640,Z6800,Z1640,Z1640⟩,⟨Z2683,(R Z7671 u108 108),Z2683,Z2683⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1097,Z4981,Z1097,Z1097⟩,⟨Z2175,(R Z7145 u108 108),Z2175,Z2175⟩,⟨(R u121 Z2932 121),Z7839,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z502,Z4308,Z502,Z502⟩,⟨(R (R Z1250 u72 72) u120 120),Z5380,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2418,(R (R Z7401 u34 34) u98 98),Z2418,Z2418⟩,(R u121 Z3138 121)⟩,⟨⟨Z733,Z4676,Z733,Z733⟩,⟨(R u77 Z1487 77),(R (R (R Z6542 u34 34) u98 98) u108 108),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2588 u98 98),Z7558,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3296⟩,⟨⟨Z922,(R (R Z4827 u8 8) u72 72),Z922,Z922⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6833 u94 94),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u101 Z2742 101),(R Z7701 u94 94),(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3564⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3877,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u70 Z1137 70),Z5012,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2235,Z7207,Z2235,Z2235⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z554 91),Z4416,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1331,(R Z5621 u120 120),Z1331,Z1331⟩,⟨Z2444,(R (R Z7450 u34 34) u98 98),Z2444,Z2444⟩,Z3195⟩,⟨⟨Z783,(R (R Z4736 u8 8) u72 72),Z783,Z783⟩,⟨Z1524,Z6618,Z1524,Z1524⟩,⟨Z2632,(R (R Z7595 u34 34) u98 98),Z2632,Z2632⟩,Z3337⟩,⟨⟨(R u91 Z980 91),(R (R Z4857 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1828,Z6859,Z1828,Z1828⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7744 u34 34) u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1028,(R (R Z4903 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7086,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2861,(R (R Z7764 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4032 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1190,Z5081,Z1190,Z1190⟩,⟨Z2348,(R Z7244 u94 94),Z2348,Z2348⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z616 u108 108),Z4524,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2476,(R (R Z7502 u34 34) u98 98),Z2476,Z2476⟩,Z3258⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1606,Z6761,Z1606,Z1606⟩,⟨Z2661,(R (R Z7651 u34 34) u98 98),Z2661,Z2661⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4954,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2117,(R (R Z7129 u34 34) u98 98),Z2117,Z2117⟩,⟨Z2877,(R Z7818 u108 108),Z2877,Z2877⟩⟩,⟨⟨Z475,Z4212,Z475,Z475⟩,⟨Z1219,Z5314,Z1219,Z1219⟩,⟨Z2382,(R Z7272 u108 108),Z2382,Z2382⟩,(R Z3099 u108 108)⟩,⟨⟨Z690,Z4616,Z690,Z690⟩,⟨(R u91 Z1423 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2554,(R (R Z7527 u34 34) u98 98),Z2554,Z2554⟩,Z3276⟩,⟨⟨Z901,(R (R Z4797 u8 8) u72 72),Z901,Z901⟩,⟨Z1652,Z6810,Z1652,Z1652⟩,⟨Z2693,Z7682,Z2693,Z2693⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1104,Z4988,Z1104,Z1104⟩,⟨(R Z2219 u108 108),(R Z7155 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2936 121)⟩,⟨⟨Z508,Z4344,Z508,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5404 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2430 u103 103),Z7430,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u77 Z754 77),Z4692,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1502,(R (R Z6550 u34 34) u98 98),Z1502,Z1502⟩,⟨(R Z2593 u98 98),(R Z7571 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3303⟩,⟨⟨Z930,(R (R (R Z4834 u8 8) u72 72) u120 120),Z930,Z930⟩,⟨Z1811,(R (R (R Z6841 u34 34) u98 98) u108 108),Z1811,Z1811⟩,⟨Z2753,(R Z7728 u94 94),Z2753,Z2753⟩,Z3570⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3883,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1151,Z5021,Z1151,Z1151⟩,⟨Z2239,Z7213,Z2239,Z2239⟩,(R u57 Z2952 57)⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨(R Z1356 u94 94),(R Z5713 u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2448,Z7462,Z2448,Z2448⟩,(R Z3206 u94 94)⟩,⟨⟨Z796,(R (R Z4741 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1559 27),Z6696,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2644,(R Z7615 u108 108),Z2644,Z2644⟩,Z3353⟩,⟨⟨Z1001,(R (R Z4863 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1838,(R Z6865 u108 108),Z1838,Z1838⟩,⟨Z2811,(R (R (R Z7748 u34 34) u98 98) u108 108),Z2811,Z2811⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1033,Z4910,Z1033,Z1033⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z7097 u34 34) u98 98),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2865,(R (R Z7768 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨Z406,(R (R Z4048 u8 8) u72 72),Z406,Z406⟩,⟨Z1196,Z5102,Z1196,Z1196⟩,⟨Z2359,(R (R Z7251 u34 34) u98 98),Z2359,Z2359⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u77 Z648 77),(R Z4540 u120 120),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1393 91),(R Z5869 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2483 u108 108),Z7506,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3263⟩,⟨⟨(R Z828 u72 72),(R (R Z4776 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1621,Z6789,Z1621,Z1621⟩,⟨Z2665,(R Z7660 u108 108),Z2665,Z2665⟩,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3800,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1077,Z4959,Z1077,Z1077⟩,⟨Z2150,(R (R Z7133 u34 34) u98 98),Z2150,Z2150⟩,⟨Z2881,(R Z7824 u108 108),Z2881,Z2881⟩⟩,⟨⟨Z482,Z4264,Z482,Z482⟩,⟨(R Z1225 u8 8),Z5345,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z7276 u108 108),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u77 (R u70 Z702 70) 77),(R Z4636 u120 120),(R u77 (R u70 Z702 70) 77),(R u77 (R u70 Z702 70) 77)⟩,⟨(R u91 Z1427 91),(R (R Z6456 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2567 u34 34),Z7531,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3280⟩,⟨⟨Z907,(R (R Z4807 u8 8) u72 72),Z907,Z907⟩,⟨(R Z1656 u94 94),Z6821,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2698 u120 120),(R (R (R (R Z7690 u34 34) u94 94) u98 98) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1113,Z4999,Z1113,Z1113⟩,⟨Z2224,(R Z7191 u94 94),Z2224,Z2224⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z518 27),Z4364,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5409,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2435,(R Z7439 u94 94),Z2435,Z2435⟩,Z3172⟩,⟨⟨(R u77 Z761 77),(R Z4712 u120 120),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1509,(R (R Z6557 u34 34) u98 98),Z1509,Z1509⟩,⟨Z2613,(R (R Z7581 u94 94) u108 108),Z2613,Z2613⟩,(R Z3312 u120 120)⟩,⟨⟨(R u27 Z941 27),(R (R Z4847 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1815,(R (R Z6845 u34 34) u98 98),Z1815,Z1815⟩,⟨(R u38 Z2770 38),(R (R Z7736 u34 34) u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3602⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z3984 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1164,Z5027,Z1164,Z1164⟩,⟨(R u101 Z2307 101),(R Z7220 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z580,(R Z4456 u120 120),Z580,Z580⟩,⟨(R u27 Z1371 27),Z5750,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2452,(R Z7471 u108 108),Z2452,Z2452⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z801 u8 8),(R (R Z4745 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6738 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2648,Z7625,Z2648,Z2648⟩,Z3382⟩,⟨⟨Z1008,(R (R Z4874 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1863,Z6870,Z1863,Z1863⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R (R Z7752 u34 34) u98 98) u108 108),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,Z4918,Z1037,Z1037⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7103,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2869,Z7783,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1200,Z5117,Z1200,Z1200⟩,⟨Z2368,(R (R Z7255 u34 34) u98 98),Z2368,Z2368⟩,Z3069⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R Z4576 u120 120),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u27 Z1398 27),(R (R Z5992 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2487 u108 108),(R Z7513 u94 94),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3268⟩,⟨⟨(R u65 Z859 65),(R (R Z4786 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1628,(R Z6795 u94 94),Z1628,Z1628⟩,⟨Z2676,(R Z7667 u108 108),Z2676,Z2676⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3822,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1093 u69 69),Z4964,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7137,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2916 57),(R Z7828 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z496,Z4288,Z496,Z496⟩,⟨Z1229,Z5367,Z1229,Z1229⟩,⟨Z2411,Z7281,Z2411,Z2411⟩,(R u57 Z3118 57)⟩,⟨⟨Z710,(R Z4660 u120 120),Z710,Z710⟩,⟨Z1446,(R (R Z6534 u34 34) u98 98),Z1446,Z1446⟩,⟨Z2578,(R Z7547 u108 108),Z2578,Z2578⟩,Z3284⟩,⟨⟨Z914,(R (R Z4817 u8 8) u72 72),Z914,Z914⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6827,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3868,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1128,(R Z5008 u120 120),Z1128,Z1128⟩,⟨Z2229,Z7199,Z2229,Z2229⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z544 91),Z4388,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1321,Z5478,Z1321,Z1321⟩,⟨Z2440,(R (R (R Z7446 u34 34) u98 98) u108 108),Z2440,Z2440⟩,Z3180⟩,⟨⟨Z770,Z4728,Z770,Z770⟩,⟨Z1515,(R (R Z6562 u34 34) u98 98),Z1515,Z1515⟩,⟨Z2623,(R (R Z7591 u34 34) u98 98),Z2623,Z2623⟩,Z3319⟩,⟨⟨(R u91 Z971 91),(R (R Z4853 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1824,(R Z6849 u108 108),Z1824,Z1824⟩,⟨Z2786,(R (R Z7740 u34 34) u98 98),Z2786,Z2786⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R Z4000 u8 8) u72 72),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1181,(R Z5038 u120 120),Z1181,Z1181⟩,⟨(R u101 Z2316 101),Z7230,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z596,Z4472,Z596,Z596⟩,⟨(R u91 Z1379 91),Z5776,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2456,Z7475,Z2456,Z2456⟩,Z3234⟩,⟨⟨Z806,(R (R Z4749 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1585 91),Z6742,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2652,(R (R Z7643 u34 34) u98 98),Z2652,Z2652⟩,Z3388⟩,⟨⟨Z1014,(R (R Z4887 u8 8) u72 72),Z1014,Z1014⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7043 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2847,(R (R Z7756 u34 34) u98 98),Z2847,Z2847⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1025,Z1025⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z7078,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7761 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4020 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1187,(R Z5047 u120 120),Z1187,Z1187⟩,⟨Z2341,(R (R (R Z7238 u34 34) u94 94) u98 98),Z2341,Z2341⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z613 u108 108),Z4512,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1384 91),Z5820,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2470,(R (R Z7491 u34 34) u98 98),Z2470,Z2470⟩,Z3245⟩,⟨⟨Z816,(R (R Z4758 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1596 91),Z6756,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2658,(R (R Z7648 u34 34) u98 98),Z2658,Z2658⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z1044,Z4950,Z1044,Z1044⟩,⟨(R u121 Z2102 121),(R Z7119 u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2874,Z7807,Z2874,Z2874⟩⟩,⟨⟨Z466,Z4112,Z466,Z466⟩,⟨Z1212,(R Z5179 u120 120),Z1212,Z1212⟩,⟨(R Z2379 u102 102),(R Z7265 u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3089⟩,⟨⟨Z683,Z4604,Z683,Z683⟩,⟨(R u27 Z1404 27),(R (R Z6312 u34 34) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2529 121),(R (R (R Z7524 u34 34) u98 98) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩,⟨⟨Z878,(R (R Z4793 u8 8) u72 72),Z878,Z878⟩,⟨Z1641,Z6803,Z1641,Z1641⟩,⟨Z2687,Z7674,Z2687,Z2687⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,Z4982,Z1099,Z1099⟩,⟨Z2193,Z7148,Z2193,Z2193⟩,⟨(R u121 Z2933 121),Z7843,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z503,Z4312,Z503,Z503⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5386 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2420,(R (R Z7413 u34 34) u98 98),Z2420,Z2420⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z751 77),(R Z4680 u120 120),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u77 Z1493 77),(R (R (R Z6544 u34 34) u98 98) u108 108),(R u77 Z1493 77),(R u77 Z1493 77)⟩,⟨(R Z2590 u98 98),(R (R Z7568 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3297⟩,⟨⟨Z924,(R (R Z4829 u8 8) u72 72),Z924,Z924⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6835 u94 94),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u101 Z2745 101),(R (R Z7712 u94 94) u108 108),(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3566⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3879,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u70 Z1140 70),Z5014,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2236,(R Z7208 u108 108),Z2236,Z2236⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z555 91),Z4420,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1353,Z5623,Z1353,Z1353⟩,⟨Z2445,(R (R Z7451 u34 34) u98 98),Z2445,Z2445⟩,Z3196⟩,⟨⟨Z787,(R (R Z4737 u8 8) u72 72),Z787,Z787⟩,⟨Z1526,Z6622,Z1526,Z1526⟩,⟨Z2639,(R (R Z7596 u34 34) u98 98),Z2639,Z2639⟩,Z3339⟩,⟨⟨(R u91 Z982 91),(R (R Z4858 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1835,Z6860,Z1835,Z1835⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7745 u34 34) u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3750,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1030,Z4906,Z1030,Z1030⟩,⟨Z2011,(R Z7088 u108 108),Z2011,Z2011⟩,⟨Z2862,(R (R Z7765 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1193,(R Z5084 u120 120),Z1193,Z1193⟩,⟨(R Z2352 u45 45),(R (R Z7248 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z617 u108 108),Z4528,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1389 91),(R Z5857 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2477,Z7503,Z2477,Z2477⟩,Z3259⟩,⟨⟨(R Z825 u72 72),(R (R Z4765 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1614,Z6762,Z1614,Z1614⟩,⟨Z2662,Z7652,Z2662,Z2662⟩,Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3792,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1069,Z4955,Z1069,Z1069⟩,⟨Z2129,(R (R (R Z7130 u34 34) u98 98) u108 108),Z2129,Z2129⟩,⟨Z2878,(R Z7819 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z478,Z4228,Z478,Z478⟩,⟨(R Z1222 u8 8),Z5322,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2388,(R Z7273 u108 108),Z2388,Z2388⟩,Z3100⟩,⟨⟨(R u77 Z698 77),Z4620,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u91 Z1424 91),(R Z6406 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2562 u34 34),(R (R Z7528 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3277⟩,⟨⟨Z904,(R (R Z4798 u8 8) u72 72),Z904,Z904⟩,⟨(R Z1653 u94 94),Z6815,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2694 u120 120),Z7683,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1106,Z4992,Z1106,Z1106⟩,⟨(R Z2220 u108 108),Z7160,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z509,Z4348,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5405,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2432 u103 103),(R (R (R Z7434 u34 34) u94 94) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u121 Z3150 121)⟩,⟨⟨Z755,(R Z4696 u120 120),Z755,Z755⟩,⟨Z1503,(R (R Z6552 u34 34) u98 98),Z1503,Z1503⟩,⟨Z2594,Z7576,Z2594,Z2594⟩,Z3306⟩,⟨⟨Z932,(R (R Z4836 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1812 u103 103),(R (R Z6842 u34 34) u98 98),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2764,(R (R Z7733 u34 34) u98 98),Z2764,Z2764⟩,Z3579⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3884,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1152,Z5022,Z1152,Z1152⟩,⟨Z2242,Z7214,Z2242,Z2242⟩,(R u57 Z2953 57)⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R Z1358 u94 94),Z5718,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2449,(R Z7468 u108 108),Z2449,Z2449⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z798 u8 8),(R (R Z4742 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),Z6704,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2645,(R Z7616 u108 108),Z2645,Z2645⟩,Z3355⟩,⟨⟨Z1002,(R (R Z4868 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1850,(R Z6866 u108 108),Z1850,Z1850⟩,⟨Z2813,(R (R (R Z7749 u34 34) u98 98) u108 108),Z2813,Z2813⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3755,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,Z4913,Z1034,Z1034⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z7099,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2866,(R Z7769 u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z408 1),Z4060,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,Z5106,Z1197,Z1197⟩,⟨Z2361,(R (R Z7252 u34 34) u98 98),Z2361,Z2361⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u77 Z654 77),Z4544,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1394,(R Z5870 u120 120),Z1394,Z1394⟩,⟨(R Z2484 u108 108),Z7509,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3264⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4780 u8 8) u72 72) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1622,Z6790,Z1622,Z1622⟩,⟨Z2670,Z7663,Z2670,Z2670⟩,Z3473⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3811,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1083,Z4960,Z1083,Z1083⟩,⟨Z2162,(R (R Z7134 u34 34) u98 98),Z2162,Z2162⟩,⟨Z2884,(R Z7825 u108 108),Z2884,Z2884⟩⟩,⟨⟨Z485,Z4268,Z485,Z485⟩,⟨(R Z1226 u8 8),(R Z5348 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z7277 u108 108),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3105⟩,⟨⟨(R u77 Z704 77),Z4640,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1428 91),Z6488,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2568,Z7534,Z2568,Z2568⟩,Z3281⟩,⟨⟨Z908,(R (R (R Z4809 u8 8) u72 72) u120 120),Z908,Z908⟩,⟨Z1657,(R Z6822 u108 108),Z1657,Z1657⟩,⟨(R Z2699 u120 120),(R (R (R Z7691 u34 34) u94 94) u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1124 70),Z5002,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2225,(R (R Z7192 u34 34) u98 98),Z2225,Z2225⟩,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z522 27),Z4368,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5412 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2436,(R Z7440 u94 94),Z2436,Z2436⟩,Z3173⟩,⟨⟨(R u77 Z764 77),(R Z4716 u120 120),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1511,(R (R Z6558 u34 34) u98 98),Z1511,Z1511⟩,⟨Z2616,(R (R Z7588 u34 34) u98 98),Z2616,Z2616⟩,(R Z3314 u120 120)⟩,⟨⟨(R u27 Z945 27),(R (R Z4850 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1817 u103 103),(R (R Z6846 u34 34) u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2771,(R (R Z7737 u34 34) u98 98),Z2771,Z2771⟩,Z3613⟩⟩,⟨⟨⟨(R u70 Z290 70),(R (R Z3988 u8 8) u72 72),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1177,Z5029,Z1177,Z1177⟩,⟨(R u101 Z2310 101),Z7226,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z583,Z4460,Z583,Z583⟩,⟨(R u27 Z1374 27),Z5753,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2453,(R Z7472 u108 108),Z2453,Z2453⟩,Z3211⟩,⟨⟨(R Z802 u8 8),(R (R Z4746 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1571 27),Z6739,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2649,Z7628,Z2649,Z2649⟩,Z3384⟩,⟨⟨Z1011,(R (R Z4878 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R Z1865 u98 98) u108 108),Z6875,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R (R Z7753 u34 34) u98 98) u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z4923,Z1038,Z1038⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7108 u34 34) u98 98),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2870,Z7791,Z2870,Z2870⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4092,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1201,(R Z5123 u120 120),Z1201,Z1201⟩,⟨Z2371,(R (R Z7256 u34 34) u98 98),Z2371,Z2371⟩,Z3073⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4584,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u27 Z1399 27),Z6000,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2490 57),(R (R Z7515 u94 94) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3269⟩,⟨⟨(R u65 Z862 65),(R (R Z4787 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1630,(R (R Z6796 u34 34) u98 98),Z1630,Z1630⟩,⟨Z2677,(R Z7668 u108 108),Z2677,Z2677⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1094 u69 69),Z4968,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z2168 u98 98),(R Z7138 u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2923 57),(R Z7830 u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z497,Z4296,Z497,Z497⟩,⟨Z1232,(R Z5369 u120 120),Z1232,Z1232⟩,⟨Z2412,Z7284,Z2412,Z2412⟩,(R u121 Z3132 121)⟩,⟨⟨(R u70 Z712 70),Z4664,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1447,(R (R Z6536 u34 34) u98 98),Z1447,Z1447⟩,⟨Z2580,(R Z7549 u108 108),Z2580,Z2580⟩,Z3291⟩,⟨⟨Z916,(R (R Z4818 u8 8) u72 72),Z916,Z916⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2736 101),(R (R (R Z7695 u34 34) u94 94) u98 98),(R u101 Z2736 101),(R u101 Z2736 101)⟩,Z3548⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3873,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u70 Z1131 70),Z5009,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2230,Z7200,Z2230,Z2230⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z546 91),Z4400,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1324,Z5485,Z1324,Z1324⟩,⟨Z2441,(R (R Z7447 u34 34) u98 98),Z2441,Z2441⟩,Z3186⟩,⟨⟨Z775,Z4732,Z775,Z775⟩,⟨Z1518,(R (R Z6564 u34 34) u98 98),Z1518,Z1518⟩,⟨Z2626,(R (R Z7592 u34 34) u98 98),Z2626,Z2626⟩,Z3320⟩,⟨⟨(R u91 Z973 91),(R (R Z4854 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1825,Z6850,Z1825,Z1825⟩,⟨Z2788,(R (R (R Z7741 u34 34) u98 98) u108 108),Z2788,Z2788⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R Z4004 u8 8) u72 72),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨(R u101 (R u77 Z2317 77) 101),(R Z7231 u108 108),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z602,Z4488,Z602,Z602⟩,⟨(R u91 Z1380 91),(R Z5783 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2463,Z7477,Z2463,Z2463⟩,Z3236⟩,⟨⟨Z807,(R (R Z4752 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1586 91),Z6743,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2653,(R (R Z7644 u34 34) u98 98),Z2653,Z2653⟩,Z3390⟩,⟨⟨Z1015,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1015,Z1015⟩,⟨(R (R Z1870 u98 98) u108 108),Z7045,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2850,(R (R Z7757 u34 34) u98 98),Z2850,Z2850⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1026,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1026,Z1026⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z7084 u94 94),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R Z2858 u103 103),(R (R Z7762 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4024 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1188,Z5048,Z1188,Z1188⟩,⟨(R u38 Z2346 38),(R Z7239 u94 94),(R u38 Z2346 38),(R u38 Z2346 38)⟩,Z2998⟩,⟨⟨(R Z614 u108 108),Z4516,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1385 91),(R Z5834 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2471,Z7492,Z2471,Z2471⟩,Z3246⟩,⟨⟨Z819,(R (R Z4759 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1597 91),(R Z6757 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2659,(R (R Z7649 u34 34) u98 98),Z2659,Z2659⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4952,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u121 Z2106 121),(R Z7124 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2875,Z7811,Z2875,Z2875⟩⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,⟨Z1214,Z5278,Z1214,Z1214⟩,⟨(R Z2380 u102 102),Z7266,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3091⟩,⟨⟨Z684,(R Z4608 u120 120),Z684,Z684⟩,⟨(R u91 Z1421 91),(R Z6324 u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,(R (R Z7525 u34 34) u98 98),Z2537,Z2537⟩,Z3274⟩,⟨⟨Z883,(R (R (R Z4795 u8 8) u72 72) u120 120),Z883,Z883⟩,⟨Z1650,Z6804,Z1650,Z1650⟩,⟨Z2688,Z7676,Z2688,Z2688⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1100,Z4985,Z1100,Z1100⟩,⟨Z2207,Z7150,Z2207,Z2207⟩,(R u121 Z2934 121)⟩,⟨⟨Z506,Z4328,Z506,Z506⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5399 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2421,(R (R Z7424 u34 34) u98 98),Z2421,Z2421⟩,(R u121 Z3143 121)⟩,⟨⟨(R u77 Z752 77),Z4684,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R Z1495 u94 94),(R (R Z6546 u34 34) u98 98),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2591 u98 98),Z7569,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3300⟩,⟨⟨Z926,(R (R Z4830 u8 8) u72 72),Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6839 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u101 Z2746 101),(R (R Z7716 u94 94) u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3568⟩⟩,⟨⟨⟨Z183,Z3880,Z183,Z183⟩,⟨(R Z1143 u94 94),(R Z5017 u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2237,Z7209,Z2237,Z2237⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u94 94),(R Z5639 u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2446,(R (R Z7452 u34 34) u98 98),Z2446,Z2446⟩,Z3198⟩,⟨⟨Z789,(R (R Z4738 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1554 27),Z6684,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2641,Z7597,Z2641,Z2641⟩,Z3351⟩,⟨⟨Z985,(R (R Z4861 u8 8) u72 72),Z985,Z985⟩,⟨Z1836,Z6862,Z1836,Z1836⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7746 u34 34) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z4907,Z1031,Z1031⟩,⟨(R u38 Z2025 38),Z7090,(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2863,(R (R Z7766 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1194,Z5089,Z1194,Z1194⟩,⟨Z2356,(R (R Z7249 u34 34) u98 98),Z2356,Z2356⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u77 Z645 77),Z4532,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1390 91),(R Z5863 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2481,Z7504,Z2481,Z2481⟩,Z3260⟩,⟨⟨Z826,(R (R Z4768 u8 8) u72 72),Z826,Z826⟩,⟨Z1615,Z6763,Z1615,Z1615⟩,⟨Z2663,(R Z7653 u108 108),Z2663,Z2663⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z4957,Z1070,Z1070⟩,⟨Z2130,(R (R Z7131 u34 34) u98 98),Z2130,Z2130⟩,⟨Z2879,(R Z7821 u108 108),Z2879,Z2879⟩⟩,⟨⟨Z480,(R Z4240 u120 120),Z480,Z480⟩,⟨Z1223,(R Z5323 u120 120),Z1223,Z1223⟩,⟨Z2392,(R Z7274 u108 108),Z2392,Z2392⟩,(R Z3101 u108 108)⟩,⟨⟨(R u77 (R u70 Z699 70) 77),Z4624,(R u77 (R u70 Z699 70) 77),(R u77 (R u70 Z699 70) 77)⟩,⟨(R u91 Z1425 91),(R (R Z6412 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2563,(R (R Z7529 u34 34) u98 98),Z2563,Z2563⟩,Z3278⟩,⟨⟨Z905,(R (R Z4800 u8 8) u72 72),Z905,Z905⟩,⟨(R Z1654 u94 94),Z6817,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2695 u120 120),(R (R (R Z7688 u34 34) u94 94) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z4995,Z1108,Z1108⟩,⟨(R Z2221 u108 108),Z7168,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z510,(R Z4356 u120 120),Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5406,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2433 u103 103),(R Z7435 u94 94),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3155⟩,⟨⟨Z758,Z4700,Z758,Z758⟩,⟨Z1504,(R (R Z6554 u34 34) u98 98),Z1504,Z1504⟩,⟨Z2600,(R (R (R Z7578 u34 34) u94 94) u98 98),Z2600,Z2600⟩,Z3309⟩,⟨⟨Z933,(R (R Z4838 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1813 u103 103),(R (R Z6843 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2766,(R (R (R Z7734 u34 34) u98 98) u108 108),Z2766,Z2766⟩,Z3589⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z3976 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1158,(R Z5025 u120 120),Z1158,Z1158⟩,⟨Z2245,(R (R Z7217 u34 34) u98 98),Z2245,Z2245⟩,(R u57 Z2954 57)⟩,⟨⟨Z576,Z4448,Z576,Z576⟩,⟨(R u27 Z1363 27),(R Z5721 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2450,(R Z7469 u108 108),Z2450,Z2450⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z799 u8 8),(R (R Z4743 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),Z6731,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2646,(R Z7617 u108 108),Z2646,Z2646⟩,Z3357⟩,⟨⟨Z1003,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1003,Z1003⟩,⟨Z1851,(R Z6867 u108 108),Z1851,Z1851⟩,⟨Z2815,(R (R (R Z7750 u34 34) u98 98) u108 108),Z2815,Z2815⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,Z4914,Z1035,Z1035⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z7100 u108 108),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2867,Z7772,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z415 1),Z4068,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1198,(R Z5111 u120 120),Z1198,Z1198⟩,⟨Z2365,(R (R Z7253 u34 34) u98 98),Z2365,Z2365⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u77 Z660 77),Z4548,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u27 Z1395 27),(R Z5871 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2485,Z7510,Z2485,Z2485⟩,Z3265⟩,⟨⟨Z830,(R (R Z4784 u8 8) u72 72),Z830,Z830⟩,⟨Z1624,Z6792,Z1624,Z1624⟩,⟨Z2673,Z7664,Z2673,Z2673⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u69 69),(R Z4962 u120 120),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7135 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2885,(R Z7826 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z486,Z4272,Z486,Z486⟩,⟨(R Z1227 u8 8),(R Z5359 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7279,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 (R u70 Z706 70) 77),Z4644,(R u77 (R u70 Z706 70) 77),(R u77 (R u70 Z706 70) 77)⟩,⟨(R u91 Z1429 91),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2571,(R Z7539 u108 108),Z2571,Z2571⟩,Z3282⟩,⟨⟨Z909,(R (R Z4813 u8 8) u72 72),Z909,Z909⟩,⟨(R Z1658 u94 94),Z6823,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 Z2729 101),(R (R (R Z7692 u34 34) u94 94) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1125,Z5005,Z1125,Z1125⟩,⟨Z2226,Z7196,Z2226,Z2226⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z531 27),Z4372,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5413 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2437,(R (R Z7444 u34 34) u98 98),Z2437,Z2437⟩,Z3174⟩,⟨⟨(R u77 Z765 77),(R Z4720 u120 120),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1512,(R (R Z6559 u34 34) u98 98),Z1512,Z1512⟩,⟨Z2619,(R (R Z7589 u34 34) u98 98),Z2619,Z2619⟩,(R Z3315 u120 120)⟩,⟨⟨(R u27 Z954 27),(R (R Z4851 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,(R (R Z6847 u34 34) u98 98),Z1818,Z1818⟩,⟨(R Z2775 u53 53),(R (R Z7738 u34 34) u98 98),(R Z2775 u53 53),(R Z2775 u53 53)⟩,Z3614⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R Z3992 u8 8) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1178,Z5033,Z1178,Z1178⟩,⟨(R u101 (R u77 Z2311 77) 101),(R (R Z7228 u34 34) u98 98),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z588,Z4464,Z588,Z588⟩,⟨(R u27 Z1377 27),Z5774,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2454,(R Z7473 u108 108),Z2454,Z2454⟩,Z3219⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),Z6740,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2650,Z7632,Z2650,Z2650⟩,Z3385⟩,⟨⟨Z1012,(R (R Z4880 u8 8) u72 72),Z1012,Z1012⟩,⟨(R (R Z1866 u98 98) u108 108),Z6876,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2831 u39 39),(R (R Z7754 u34 34) u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4946,Z1039,Z1039⟩,⟨(R u57 Z2067 57),Z7109,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2871,(R Z7799 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4096,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1206,Z5150,Z1206,Z1206⟩,⟨Z2374,(R Z7258 u108 108),Z2374,Z2374⟩,Z3074⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4588,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u27 Z1400 27),(R (R Z6130 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2516 121),(R Z7516 u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3270⟩,⟨⟨(R u65 Z866 65),(R (R Z4788 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,Z6798,Z1631,Z1631⟩,⟨Z2681,(R Z7669 u108 108),Z2681,Z2681⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z4970,Z1095,Z1095⟩,⟨(R (R Z2169 u98 98) u108 108),Z7139,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7832 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z498,(R Z4300 u120 120),Z498,Z498⟩,⟨Z1238,Z5373,Z1238,Z1238⟩,⟨Z2414,Z7285,Z2414,Z2414⟩,(R u121 Z3136 121)⟩,⟨⟨(R u70 Z715 70),Z4668,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1469,(R (R Z6538 u34 34) u98 98),Z1469,Z1469⟩,⟨Z2582,(R Z7550 u108 108),Z2582,Z2582⟩,Z3293⟩,⟨⟨Z920,(R (R (R Z4822 u8 8) u72 72) u120 120),Z920,Z920⟩,⟨Z1765,(R Z6830 u94 94),Z1765,Z1765⟩,⟨(R u101 Z2738 101),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3874,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u70 Z1133 70),Z5010,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2231,Z7201,Z2231,Z2231⟩,Z2946⟩,⟨⟨(R u91 Z548 91),(R Z4408 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,(R Z5517 u120 120),Z1329,Z1329⟩,⟨Z2442,(R (R Z7448 u34 34) u98 98),Z2442,Z2442⟩,Z3187⟩,⟨⟨Z777,(R (R Z4733 u8 8) u72 72),Z777,Z777⟩,⟨Z1519,(R (R Z6566 u34 34) u98 98),Z1519,Z1519⟩,⟨Z2627,(R (R Z7593 u34 34) u98 98),Z2627,Z2627⟩,Z3321⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1826,(R Z6856 u108 108),Z1826,Z1826⟩,⟨Z2797,(R (R Z7742 u34 34) u98 98),Z2797,Z2797⟩,Z3620⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R Z4008 u8 8) u72 72),(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1183,Z5040,Z1183,Z1183⟩,⟨(R u101 (R u77 Z2320 77) 101),Z7232,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z605,(R Z4500 u120 120),Z605,Z605⟩,⟨(R u91 Z1381 91),Z5789,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2464,Z7480,Z2464,Z2464⟩,Z3239⟩,⟨⟨Z810,(R (R Z4754 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1590 91),Z6744,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2654,(R (R (R Z7645 u34 34) u98 98) u108 108),Z2654,Z2654⟩,Z3412⟩,⟨⟨Z1019,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1019,Z1019⟩,⟨(R u101 Z1898 101),Z7047,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7758 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26767 ok26767)
