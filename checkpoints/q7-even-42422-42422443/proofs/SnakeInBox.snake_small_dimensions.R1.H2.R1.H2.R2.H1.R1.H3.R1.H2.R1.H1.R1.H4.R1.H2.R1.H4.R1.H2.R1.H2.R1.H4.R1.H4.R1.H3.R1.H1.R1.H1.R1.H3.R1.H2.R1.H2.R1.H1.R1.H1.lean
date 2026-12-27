import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s21983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212585435160) (lf 57349) (lf 57349)) (node (lf 10625756967207516209176) (lf 122054918258696) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 56630687899719) (lf 8657952817)) (node (node (lf 221195) (lf 107214866432044) (lf 221195) (lf 221195)) (node (lf 128104984289417) (lf 1163278) (lf 128104984289417) (lf 128104984289417)) (lf 184724396556360) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 1135030264486920288) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 122056126218266) (lf 1515687) (lf 1515687)) (lf 139103322218653) (lf 3178761)) (node (node (lf 51131384569877) (lf 7379535384781250838556) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 127558113624156) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1071984270166999238) (lf 3162443))) (node (node (node (lf 4630618117) (lf 138551552508028) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454609) (lf 6936669403027247153164) (lf 123708011454609) (lf 123708011454609)) (lf 7047028805) (lf 2056403)) (node (node (lf 927828394321764486) (lf 878304193998700596) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318524477583) (lf 87970862596116) (lf 97318524477583) (lf 97318524477583)) (lf 134705007206597) (lf 14093889002893577404478)) (node (node (lf 1253401) (lf 837755302262030364) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 120957017227296) (lf 8120639513) (lf 8120639513)) (lf 123710025162911) (lf 3277077)) (node (node (lf 121506840682637) (lf 8265096200508301541416) (lf 121506840682637) (lf 121506840682637)) (lf 17114341567) (lf 66527500738633) (lf 3178845))) (node (node (node (lf 4764852231) (lf 878304192388087836) (lf 4764852231) (lf 4764852231)) (node (lf 3154452519) (lf 8117414146134136815628) (lf 3154452519) (lf 3154452519)) (lf 1695949) (lf 16712114389)) (node (node (lf 792721505079378060) (lf 1116999922454822970) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4362477615) (lf 127553281785876) (lf 4362477615) (lf 4362477615)) (lf 118211594469526) (lf 70927023808609)) (node (node (lf 828746454143238280) (lf 837761899331797032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819341499) (lf 120958090969136) (lf 12819341499) (lf 12819341499)) (lf 141302345490653) (lf 3457321)) (node (node (lf 52228882882575) (lf 9298276029010826690656) (lf 52228882882575) (lf 52228882882575)) (lf 141300197744817) (lf 1117020816129425576) (lf 3424615))) (node (node (node (lf 84122371432583) (lf 1135014319085289502) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 81373390077966) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 778319) (lf 140754200461496)) (node (node (lf 46731190542357) (lf 1035937878545055816) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460931514421) (lf 8191147086930162090010) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 14698569883) (lf 141304358772929)) (node (node (lf 33537319477275) (lf 1144037460319125600) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977645) (lf 108864805060676) (lf 35738221977645) (lf 35738221977645)) (lf 15638241507) (lf 3522875)) (node (node (lf 8191075032088930599054) (lf 96766150443016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1614019) (lf 7449960495) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087408172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 140746616209416) (lf 106113677910169) (lf 106113677910169)) (lf 8486466157489772093634) (lf 1056817)) (node (node (lf 9887652997285959254020) (lf 123158389325868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1917102) (lf 127552879132686) (lf 1917102) (lf 1917102)) (lf 14295916691) (lf 114852675792889672658288700)) (node (node (lf 5838675991) (lf 1135032463510175844) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 140747824168986) (lf 1368215) (lf 1368215)) (lf 9298167940976811344028) (lf 3178765)) (node (node (lf 103914654638235) (lf 9371909845535072895004) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592303) (lf 1900648) (lf 4362592303) (lf 4362592303)) (lf 1071983720075411622) (lf 3244369))) (node (node (node (lf 1122437) (lf 107212584615960) (lf 1122437) (lf 1122437)) (node (lf 8265006124671624741008) (lf 8559982881516640485388) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 128106595147973) (lf 8389599349)) (node (node (lf 79724190736521) (lf 1008913530995081268) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221903) (lf 8781370836397368541204) (lf 131403519221903) (lf 131403519221903)) (lf 990909030104334484) (lf 141304358985951)) (node (node (lf 31338296188937) (lf 1026906486611935260) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622837) (lf 130852622024736) (lf 16711622837) (lf 16711622837)) (lf 8265145767599913156766) (lf 3522841)) (node (node (lf 121508719730837) (lf 1008923970718318636) (lf 121508719730837) (lf 121508719730837)) (lf 12819226783) (lf 7047028777) (lf 3162463))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 120955675049996) (lf 11745435815) (lf 11745435815)) (lf 1695939) (lf 16980549813)) (node (node (lf 1812127763) (lf 954870336271843392) (lf 1812127763) (lf 1812127763)) (node (lf 4362477609) (lf 120956211920916) (lf 4362477609) (lf 4362477609)) (lf 6376104027) (lf 8658067577)) (node (node (lf 85232590831888008332066826) (lf 837765197866680366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 127555160834096) (lf 12819325083) (lf 12819325083)) (lf 123709958095008) (lf 3375413)) (node (node (lf 105014166282395) (lf 5460875831733246869512) (lf 105014166282395) (lf 105014166282395)) (lf 106115288670369) (lf 1925227) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 878304193193394216) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749927) (lf 87970459942926) (lf 15637749927) (lf 15637749927)) (lf 7449731143) (lf 8523849851)) (node (node (lf 83418980732527781374738436) (lf 1008922877850550356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622741) (lf 8560136011600552755226) (lf 12416622741) (lf 12416622741)) (lf 68725987057749) (lf 141303956119745)) (node (node (lf 51129237069845) (lf 1117019161089736806) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810909) (lf 120959433146436) (lf 68723570810909) (lf 68723570810909)) (lf 15638241477) (lf 3440961)) (node (node (lf 8191210140077751713934) (lf 107761266884616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1613893) (lf 61030076833839) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 107215269789760) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 5903624713299868942348) (lf 106113677893785) (lf 106113677893785)) (lf 8486466157489704943750) (lf 1007715)) (node (node (lf 112160656195725) (lf 139651063988268) (lf 112160656195725) (lf 112160656195725)) (node (lf 1433647) (lf 5903651739295679725588) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 141304224768189)) (node (node (lf 10268893319) (lf 1144040762276560998) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 8560136014899087638560) (lf 3825639465) (lf 3825639465)) (lf 1826911) (lf 3326221)) (node (node (lf 121506572230805) (lf 7822176178857304195102) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 127558113624156) (lf 4228341791) (lf 4228341791)) (lf 57731273498665) (lf 3473749))) (node (node (node (lf 13221601413) (lf 954870333587488792) (lf 13221601413) (lf 13221601413)) (node (lf 15369412741) (lf 87970325725196) (lf 15369412741) (lf 15369412741)) (lf 127556839325892) (lf 8389566565)) (node (node (lf 97317584773263) (lf 1135014320561684532) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040452239) (lf 8117414150532183326740) (lf 16040452239) (lf 16040452239)) (lf 1098999269653250196) (lf 141304358756543)) (node (node (lf 84122774184073) (lf 1144000076923781148) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 107763951239216) (lf 12416524441) (lf 12416524441)) (lf 9371950412022486253726) (lf 3440927)) (node (node (lf 1302559) (lf 8486457139288823463994) (lf 1302559) (lf 1302559)) (lf 35738221944865) (lf 136904835915977) (lf 3490145))) (node (node (node (lf 13355901063) (lf 1116999920441557020) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 8560280119092047478796) (lf 15503581351) (lf 15503581351)) (lf 1925315) (lf 2039929)) (node (node (lf 14161191059) (lf 1035935129564659776) (lf 14161191059) (lf 14161191059)) (node (lf 106114751733905) (lf 130851816718356) (lf 106114751733905) (lf 106114751733905)) (lf 6376087579) (lf 8658034785)) (node (node (lf 837756402579759250) (lf 1116994971833925690) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026805) (lf 107764756545596) (lf 35738222026805) (lf 35738222026805)) (lf 6913040483) (lf 3506485)) (node (node (lf 122606352326799) (lf 81372987424776) (lf 122606352326799) (lf 122606352326799)) (lf 7121298999747529801888) (lf 16040943843) (lf 3391859))) (node (node (node (lf 6198790635083801870468) (lf 963877533915988008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416589993) (lf 103363622961166) (lf 12416589993) (lf 12416589993)) (lf 7449731087) (lf 8255266875)) (node (node (lf 99516339626131) (lf 1008923977362178134) (lf 99516339626131) (lf 99516339626131)) (node (lf 16443154581) (lf 108861986488346) (lf 16443154581) (lf 16443154581)) (lf 12839366271999406669852) (lf 1157564758855778496)) (node (node (lf 18143888187405) (lf 7895918118056491204636) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472891) (lf 8781695121958818873412) (lf 139101174472891) (lf 139101174472891)) (lf 57731273482311) (lf 3195205)) (node (node (lf 53328528793629) (lf 108860778528776) (lf 53328528793629) (lf 53328528793629)) (lf 11953940559313576148996) (lf 1144045712696983726) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 123158389719136) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 8559955859918876213260) (lf 123708011454621) (lf 123708011454621)) (lf 40136939708425) (lf 2056437)) (node (node (lf 9961593105863866925062) (lf 954870335063883822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702695) (lf 8191048004439824875540) (lf 11879702695) (lf 11879702695)) (lf 12544308438262509879316) (lf 141304224522429)) (node (node (lf 10671546503) (lf 711654512695427100) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 127554087092256) (lf 4362543129) (lf 4362543129)) (lf 69825364418591) (lf 3260687)) (node (node (lf 88521223348365) (lf 9150539910550412492830) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341855) (lf 130856782774366) (lf 8523341855) (lf 8523341855)) (lf 66527500754985) (lf 3424599))) (node (node (node (lf 1105927) (lf 878294296783290396) (lf 1105927) (lf 1105927)) (node (lf 125356406538372) (lf 8117360102938608271372) (lf 125356406538372) (lf 125356406538372)) (lf 127556839325832) (lf 7852564533)) (node (node (lf 97317584773257) (lf 954870335869190202) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189365801) (lf 8781532965983954173972) (lf 26941189365801) (lf 26941189365801)) (lf 122609976631495) (lf 1148555359906676926)) (node (node (lf 101715094446217) (lf 1008893187614048286) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 127555160834096) (lf 1531963) (lf 1531963)) (lf 8657838173) (lf 3359011)) (node (node (lf 34636831121423) (lf 9298167925027583557696) (lf 34636831121423) (lf 34636831121423)) (lf 96718788228420168508112928) (lf 136904835899561) (lf 3457381))) (node (node (node (lf 9740205143286557491204) (lf 878300893987373086) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339370061833) (lf 130851279847436) (lf 31339370061833) (lf 31339370061833)) (lf 13758931085) (lf 1693419988130267192)) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 105564995960976) (lf 8117288053041151606810) (lf 105564995960976) (lf 105564995960976)) (lf 14832853147) (lf 141304359002337)) (node (node (lf 981886983952621714) (lf 1135023663994601556) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 1540156) (lf 68723570860085) (lf 68723570860085)) (lf 1053968771944571074) (lf 3522871)) (node (node (lf 122608365592731) (lf 8781343808202534502408) (lf 122608365592731) (lf 122608365592731)) (lf 9445602264933327044768) (lf 2056427) (lf 3375481))) (node (node (node (lf 7379454317793767399558) (lf 1116999921246863400) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15637881001) (lf 8560172033800502018062) (lf 15637881001) (lf 15637881001)) (lf 16040845519) (lf 16980598971)) (node (node (lf 99516071190661) (lf 1144031966183538774) (lf 99516071190661) (lf 99516071190661)) (node (lf 516135) (lf 130852219371546) (lf 516135) (lf 516135)) (lf 121510733455517) (lf 3252619)) (node (node (lf 51129505521677) (lf 8486258964412544385052) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472861) (lf 1622086) (lf 139101174472861) (lf 139101174472861)) (lf 131407277777123) (lf 3162439)) (node (node (lf 35736342732825) (lf 127552476479496) (lf 35736342732825) (lf 35736342732825)) (lf 8412634141899923931268) (lf 9372022478413690945710) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 107212853870620) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 8781650052977196253192) (lf 88521357631641) (lf 88521357631641)) (lf 98530627489893313900199942) (lf 909361)) (node (node (lf 1155085) (lf 107215269134380) (lf 1155085) (lf 1155085)) (node (lf 128105521160329) (lf 120955809267726) (lf 128105521160329) (lf 128105521160329)) (lf 5839167571) (lf 70926889361469)) (node (node (lf 7822230218758660702340) (lf 1144037463741677664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 8781650062872800903194) (lf 1515671) (lf 1515671)) (lf 139103053717661) (lf 3211529)) (node (node (lf 51131384569869) (lf 8486403079600620503068) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135011022429913244) (lf 1802332) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1071984270166999206) (lf 3195211))) (node (node (node (lf 4630683653) (lf 139651064135806) (lf 4630683653) (lf 4630683653)) (node (lf 8264866511433774596240) (lf 84671790792716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4899512329) (lf 1859795)) (node (node (lf 927837190414786694) (lf 878307492533633076) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131403519221927) (lf 8117288049742616723476) (lf 131403519221927) (lf 131403519221927)) (lf 121510330671253) (lf 14093889002893577273406)) (node (node (lf 18143619768329) (lf 900805697045331996) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 122056528871456) (lf 12953526453) (lf 12953526453)) (lf 140202833862815) (lf 3375385)) (node (node (lf 121508719763613) (lf 8486529186987256873000) (lf 121508719763613) (lf 121508719763613)) (lf 12819325103) (lf 66527500738601) (lf 3195229))) (node (node (node (lf 9597689991) (lf 878307490923020316) (lf 9597689991) (lf 9597689991)) (node (lf 6912548903) (lf 8560136003903971360780) (lf 6912548903) (lf 6912548903)) (lf 1679555) (lf 16712114357)) (node (node (lf 792721505079378056) (lf 1135014320964337722) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 35737416605737) (lf 1212436) (lf 35737416605737) (lf 35737416605737)) (lf 122060220711062) (lf 70927023808577)) (node (node (lf 828750302635278472) (lf 1035920282936459304) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107355) (lf 8781641067768174051376) (lf 12685107355) (lf 12685107355)) (lf 123710025212065) (lf 3506473)) (node (node (lf 86441664369572614550798358) (lf 9150621013826612281444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557105825) (lf 1049465172316979368) (lf 3457383))) (node (node (node (lf 110511187370119) (lf 1144021518340046878) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920940896786848227336) (lf 8781316789903305113614) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 909391) (lf 136905574121656)) (node (node (lf 46732801155093) (lf 1117002671837872200) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950966136852) (lf 96767358402586) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 16846119067) (lf 141304224751841)) (node (node (lf 51129505521691) (lf 1035953268285292644) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311925) (lf 120959433146436) (lf 68723839311925) (lf 68723839311925)) (lf 15369789637) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 96766150443016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630403) (lf 8523735143) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 107214061830190) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 8117206980551277395980) (lf 123705863954585) (lf 123705863954585)) (lf 7896134315035445444742) (lf 1657395038999347248)) (node (node (lf 85771571798148) (lf 125357412614188) (lf 85771571798148) (lf 85771571798148)) (node (lf 1917114) (lf 8781695092272004923406) (lf 1917114) (lf 1917114)) (lf 14698602707) (lf 14020102025499227422780)) (node (node (lf 5838725143) (lf 1144039662764933220) (lf 5838725143) (lf 5838725143)) (node (lf 104465954029718) (lf 96767761055776) (lf 104465954029718) (lf 104465954029718)) (lf 9298167940976811278492) (lf 3195149)) (node (node (lf 121506840682651) (lf 9371954881531346681884) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592287) (lf 1949806) (lf 4362592287) (lf 4362592287)) (lf 1908841) (lf 3260753))) (node (node (node (lf 13221568645) (lf 878300893584719896) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 84671790792716) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 110514274869385) (lf 8121131109)) (node (node (lf 88520417992845) (lf 1026927929504596020) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040452263) (lf 8117360107336654782484) (lf 16040452263) (lf 16040452263)) (lf 1098999269653364884) (lf 141304358985919)) (node (node (lf 10330428900450345598996) (lf 1035913685866692636) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526441) (lf 103365904662576) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161194654) (lf 3162395)) (node (node (lf 121508719730829) (lf 1144031961552699436) (lf 121508719730829) (lf 121508719730829)) (lf 17114325167) (lf 136904835916005) (lf 3211615))) (node (node (node (lf 10134610055) (lf 1008913529384468508) (lf 10134610055) (lf 10134610055)) (node (lf 11342766215) (lf 1146892) (lf 11342766215) (lf 11342766215)) (lf 1794255) (lf 16443547861)) (node (node (lf 5570256915) (lf 963877535526600768) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783081) (lf 122055723565076) (lf 106114751783081) (lf 106114751783081)) (lf 6241869907) (lf 70926889590881)) (node (node (lf 85232590957989897477251082) (lf 1135002773273673774) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16845856923) (lf 8781695110963702595632) (lf 16845856923) (lf 16845856923)) (lf 1153045214564941984) (lf 3391797)) (node (node (lf 122606352326811) (lf 78074452492296) (lf 122606352326811) (lf 122606352326811)) (lf 141300197695665) (lf 7449960547) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 878307491728326696) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824393) (lf 7231916388498450808846) (lf 97318121824393) (lf 97318121824393)) (lf 5302181903) (lf 8389615723)) (node (node (lf 83418980840616371454885892) (lf 1117009268907638868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685058197) (lf 8191237158922709663770) (lf 12685058197) (lf 12685058197)) (lf 53332555767837) (lf 1157564759124410592)) (node (node (lf 33537051025421) (lf 1135043455203901560) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 122058944790596) (lf 68723570745373) (lf 68723570745373)) (lf 16443547845) (lf 3522881)) (node (node (lf 1318945) (lf 8117450172732132589576) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 69826438291503) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 109964250185800) (lf 1597575) (lf 1597575)) (node (lf 123705863938201) (lf 6936642381429482881036) (lf 123705863938201) (lf 123705863938201)) (lf 1646665) (lf 1007699)) (node (node (lf 112160656171140) (lf 878304193596047406) (lf 112160656171140) (lf 112160656171140)) (node (lf 61026184060943) (lf 6936669407425293664276) (lf 61026184060943) (lf 61026184060943)) (lf 51132995625029) (lf 139105067049149)) (node (node (lf 14429659287) (lf 1135043458626453624) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 103364830920736) (lf 3825639449) (lf 3825639449)) (lf 69825498701911) (lf 3162383)) (node (node (lf 103914386186381) (lf 963857187447603230) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341883) (lf 130856648556636) (lf 8523341883) (lf 8523341883)) (lf 8121032807) (lf 3490133))) (node (node (node (lf 1220741) (lf 1116999920173121560) (lf 1220741) (lf 1220741)) (node (lf 12080971908) (lf 8117288045344570212364) (lf 12080971908) (lf 12080971908)) (lf 110514207752328) (lf 8389566549)) (node (node (lf 88520417976457) (lf 1144021519816441908) (lf 88520417976457) (lf 88520417976457)) (node (lf 131403384938639) (lf 103364025614356) (lf 131403384938639) (lf 131403384938639)) (lf 1761367) (lf 1153061709118554302)) (node (node (lf 88520954929289) (lf 756691608480841758) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 8781532981377116962864) (lf 16711622825) (lf 16711622825)) (lf 1843297) (lf 3178785)) (node (node (lf 18144022454287) (lf 9150539925943575281722) (lf 18144022454287) (lf 18144022454287)) (lf 96718788228421268288241712) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 15503515783) (lf 120955675049996) (lf 15503515783) (lf 15503515783)) (lf 1925339) (lf 1693423836756607080)) (node (node (lf 10403111059) (lf 1116999922857476160) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912512144) (lf 140747421515796) (lf 864788446912512144) (lf 864788446912512144)) (lf 14967087323) (lf 8658034753)) (node (node (lf 981871590655615122) (lf 1135009370343440442) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026797) (lf 120958896275516) (lf 35738222026797) (lf 35738222026797)) (lf 6778806307) (lf 3522869)) (node (node (lf 87421577519247) (lf 8781316786604770230280) (lf 87421577519247) (lf 87421577519247)) (lf 9445602264933595545776) (lf 16846282987) (lf 3424627))) (node (node (node (lf 7379382255801213173892) (lf 1008913530189774888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653513) (lf 8117414147233648443406) (lf 11879653513) (lf 11879653513)) (lf 14966972615) (lf 17114833147)) (node (node (lf 86321931657349) (lf 1026938375871692886) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675520925844) (lf 120956614574106) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 12839492374438441861148) (lf 1157563659344150720)) (node (node (lf 33537319477269) (lf 8264852999531353325596) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021045) (lf 130855037943876) (lf 139100906021045) (lf 139100906021045)) (lf 61029942616135) (lf 3227973)) (node (node (lf 35736342749209) (lf 108860778528776) (lf 35736342749209) (lf 35736342749209)) (lf 125908377215173) (lf 1076488969238724782) (lf 3473789)))) (node (node (node (node (lf 1409359877) (lf 125357412974692) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 81373255860236) (lf 106113677861009) (lf 106113677861009)) (lf 7047028807) (lf 2007267)) (node (node (lf 9961593105864873598986) (lf 1026927929101942830) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819243183) (lf 84672327663636) (lf 12819243183) (lf 12819243183)) (lf 121510330785989) (lf 139104664395965)) (node (node (lf 14429708439) (lf 756690508969213980) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 1310752) (lf 8120705081) (lf 8120705081)) (lf 105784551419033653416149022) (lf 3326223)) (node (node (lf 103914654638229) (lf 7822257249148155150376) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575611) (lf 130857453863016) (lf 12953575611) (lf 12953575611)) (lf 8121032805) (lf 3473751))) (node (node (node (lf 1006706695) (lf 107212853051420) (lf 1006706695) (lf 1006706695)) (node (lf 15302295684) (lf 8191147079233580695564) (lf 15302295684) (lf 15302295684)) (lf 745551) (lf 7852433461)) (node (node (lf 6493974569610265067656) (lf 963877535123947578) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416622125) (lf 108861583835156) (lf 35737416622125) (lf 35737416622125)) (lf 122609976533143) (lf 2105473)) (node (node (lf 101715631349897) (lf 1116979578671136798) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414197357364871227) (lf 1441840) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 6510321697) (lf 3375401)) (node (node (lf 52229017165839) (lf 8486529204579442917448) (lf 52229017165839) (lf 52229017165839)) (lf 106115691421857) (lf 128108474212521) (lf 3539301))) (node (node (node (lf 9740205152082650513412) (lf 900827138461597726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920940896786848227366) (lf 6493920524759159963662) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 14832738445) (lf 1693423836756508728)) (node (node (lf 46730922074131) (lf 963880284506996808) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446912512144) (lf 8560009910810986151962) (lf 864788446912512144) (lf 864788446912512144)) (lf 14967070931) (lf 141304359002305)) (node (node (lf 1286173) (lf 1008923973939626070) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 8560280145480326545468) (lf 33539064438813) (lf 33539064438813)) (lf 1876069) (lf 3359035)) (node (node (lf 122606218043535) (lf 87970057289736) (lf 122606218043535) (lf 122606218043535)) (lf 9445602263833815416992) (lf 1957999) (lf 3408249))) (node (node (node (lf 7379454317793767399556) (lf 1135014319756378152) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749897) (lf 107761669537806) (lf 15637749897) (lf 15637749897)) (lf 14966972559) (lf 17114816699)) (node (node (lf 117110136316053) (lf 1026943873429831776) (lf 117110136316053) (lf 117110136316053)) (node (lf 516119) (lf 8191345245313766752282) (lf 516119) (lf 516119)) (lf 123709890928845) (lf 3514795)) (node (node (lf 51131384602653) (lf 9150341751067296202780) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905971869) (lf 120959567364166) (lf 139100905971869) (lf 139100905971869)) (lf 128108608643271) (lf 3211591)) (node (node (lf 53328528777241) (lf 1114120) (lf 53328528777241) (lf 53328528777241)) (lf 8412670170696942895236) (lf 909417) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 107212988088350) (lf 155655) (lf 155655)) (node (lf 88521357631633) (lf 127552476479496) (lf 88521357631633) (lf 88521357631633)) (lf 98531217785703672605851654) (lf 1056873)) (node (node (lf 1206980094170578948) (lf 109964249595948) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8560118009301034123400) (lf 8781641049076476379150) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14430150867) (lf 14020102025499227619420)) (node (node (lf 7822230220957683957892) (lf 1035953271707844708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 127553684439066) (lf 1564839) (lf 1564839)) (lf 9298167940976811344076) (lf 3227913)) (node (node (lf 88521223397525) (lf 9298059818845317169180) (lf 88521223397525) (lf 88521223397525)) (node (lf 1135012671898681500) (lf 127558247841886) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 1044962122311188646) (lf 3178833))) (node (node (node (lf 9463472261) (lf 878287699444989976) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 8117261023746805940236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 57729259970569) (lf 137455329886418)) (node (node (lf 927837191354318991) (lf 900827139937992756) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015240155279) (lf 8560009907512451268628) (lf 105015240155279) (lf 105015240155279)) (lf 134704470204565) (lf 14093889002892771967038)) (node (node (lf 18143619751945) (lf 954848892573876252) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622761) (lf 8781650066171335786528) (lf 12416622761) (lf 12416622761)) (lf 140202699579551) (lf 3473689)) (node (node (lf 103914386137229) (lf 9150611973642008690728) (lf 103914386137229) (lf 103914386137229)) (lf 12819325087) (lf 8121032777) (lf 3277149))) (node (node (node (lf 10134560903) (lf 900827138327379996) (lf 10134560903) (lf 10134560903)) (node (lf 3154436131) (lf 107761535320076) (lf 3154436131) (lf 3154436131)) (lf 1794253) (lf 16980549861)) (node (node (lf 792721505079361672) (lf 1144021520219095098) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288703017) (lf 130851816718356) (lf 3288703017) (lf 3288703017)) (lf 999917328870719638) (lf 8658083937)) (node (node (lf 32437673631771) (lf 1116985076229275688) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 122057602613296) (lf 16845873339) (lf 16845873339)) (lf 141302345490593) (lf 3522857)) (node (node (lf 88521357615255) (lf 76974940848136) (lf 88521357615255) (lf 88521357615255)) (lf 141300197728433) (lf 1117020816129196200) (lf 3441003))) (node (node (node (lf 84122371432581) (lf 107213658357800) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879653543) (lf 84671925010446) (lf 11879653543) (lf 11879653543)) (lf 647183) (lf 140754200363192)) (node (node (lf 46732801187861) (lf 1135017070347386952) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460663054356) (lf 7231970438291049119770) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 1810525) (lf 141304224751809)) (node (node (lf 15944730714125) (lf 1117018061578109028) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 127556503011396) (lf 68723839311917) (lf 68723839311917)) (lf 134705812644037) (lf 3375425)) (node (node (lf 8191210140627843104910) (lf 103363220307976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1728707) (lf 7449927727) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 107214464483380) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 78074720927756) (lf 106113677910161) (lf 106113677910161)) (lf 8486430125394151096454) (lf 1007733)) (node (node (lf 918820095555379332) (lf 136352529055788) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15704998062) (lf 130851414065166) (lf 15704998062) (lf 15704998062)) (lf 14430134419) (lf 14020102025498824769596)) (node (node (lf 10268893331) (lf 1117019164512288870) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 103364830920736) (lf 1515577) (lf 1515577)) (lf 9298154428528259072156) (lf 3244301)) (node (node (lf 86322065875085) (lf 9150620974244193681436) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358271) (lf 2097280) (lf 8523358271) (lf 8523358271)) (lf 7047274597) (lf 3342673))) (node (node (node (lf 10000375941) (lf 878307490654584856) (lf 10000375941) (lf 10000375941)) (node (lf 159435763007523) (lf 6936696424625011425292) (lf 159435763007523) (lf 159435763007523)) (lf 128106595147913) (lf 8121131093)) (node (node (lf 97316511015053) (lf 1035935128759353396) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819226767) (lf 96766955749396) (lf 12819226767) (lf 12819226767)) (lf 1098995421161226388) (lf 141304358887647)) (node (node (lf 10330428896601853558792) (lf 1116978479159509020) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 107763951239216) (lf 12953526425) (lf 12953526425)) (lf 9371954918371161129118) (lf 3195163)) (node (node (lf 6936696433977169445004) (lf 1144037459110920236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 17114325151) (lf 128108608659657) (lf 3342687))) (node (node (node (lf 11208351879) (lf 1026927927893983260) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 130851279847436) (lf 15503532199) (lf 15503532199)) (lf 1925327) (lf 16443547829)) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 97318524493969) (lf 8781650059574266019860) (lf 97318524493969) (lf 97318524493969)) (lf 8255152219) (lf 8658067553)) (node (node (lf 85232590957988797898440714) (lf 954865385248292922) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004373065261210) (lf 130853695766576) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 140752589668512) (lf 3424565)) (node (node (lf 88521357582479) (lf 5682263782215928414216) (lf 88521357582479) (lf 88521357582479)) (lf 141300197695649) (lf 8255299691) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 900827139132686376) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289447) (lf 96766553096206) (lf 128104984289447) (lf 128104984289447)) (lf 7449862223) (lf 8389615675)) (node (node (lf 86321931657363) (lf 1135023667417153620) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443220149) (lf 107762474844186) (lf 16443220149) (lf 16443220149)) (lf 68725987057693) (lf 1157564759124410560)) (node (node (lf 51129237069837) (lf 1144052853481914492) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187765) (lf 8781650085962545086532) (lf 106115557187765) (lf 106115557187765)) (lf 1099005867797004484) (lf 3547567)) (node (node (lf 18144022470681) (lf 107761266884616) (lf 18144022470681) (lf 18144022470681)) (lf 11953940565910847266882) (lf 140203773452463) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 116561319952468) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 81373255860236) (lf 106113677893777) (lf 106113677893777)) (lf 4899528773) (lf 811091)) (node (node (lf 1171471) (lf 878307492130979886) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 84672327663636) (lf 61026049777679) (lf 61026049777679)) (lf 64327672045637) (lf 141304224719069)) (node (node (lf 10671546515) (lf 1144050657881211000) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 107762877497376) (lf 8120639541) (lf 8120639541)) (lf 53332690001951) (lf 3211535)) (node (node (lf 121506572230797) (lf 1008893184392396830) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 140752253354076) (lf 4228243487) (lf 4228243487)) (lf 7047274569) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1135014318682636312) (lf 13221666949) (lf 13221666949)) (node (lf 15302295720) (lf 8560009903114404757516) (lf 15302295720) (lf 15302295720)) (lf 1044945627757707400) (lf 8389566517)) (node (node (lf 97316510998665) (lf 878307492936286266) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 107762072190996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1540282755446358038) (lf 1153061709118423230)) (node (node (lf 88520954912905) (lf 783713206245113886) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 108863462883376) (lf 16711622809) (lf 16711622809)) (lf 6510338141) (lf 3277089)) (node (node (lf 52229017165851) (lf 8265096213702441074752) (lf 52229017165851) (lf 52229017165851)) (lf 96718788228421268288176160) (lf 128108608430249) (lf 3375461))) (node (node (node (lf 1122313) (lf 1144021518205829148) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 122055186694156) (lf 1384489) (lf 1384489)) (lf 1053962173398220994) (lf 13872528070710125199416)) (node (node (lf 14161240211) (lf 1135014321366990912) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961000) (lf 6936696432321592819738) (lf 105564995961000) (lf 105564995961000)) (lf 14832853203) (lf 8657838145)) (node (node (lf 981886983952629915) (lf 1144016569598197818) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311931) (lf 122058407919676) (lf 68723839311931) (lf 68723839311931)) (lf 15504023779) (lf 3359031)) (node (node (lf 105014032031887) (lf 84671522357256) (lf 105014032031887) (lf 105014032031887)) (lf 9445602264933595545760) (lf 1958123) (lf 3473779))) (node (node (node (lf 7379454313395251101828) (lf 1026927928699289640) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637815465) (lf 107761669537806) (lf 15637815465) (lf 15637815465)) (lf 16040714439) (lf 16980599019)) (node (node (lf 99516339658901) (lf 1117010368419266646) (lf 99516339658901) (lf 99516339658901)) (node (lf 516153) (lf 122056126218266) (lf 516153) (lf 516153)) (lf 12839492372788973043740) (lf 3162371)) (node (node (lf 51129505521685) (lf 9371657643955939688476) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557138589) (lf 140750642741316) (lf 106115557138589) (lf 106115557138589)) (lf 13208364209916567371814) (lf 3260741)) (node (node (lf 53328528793625) (lf 8781541966586139164680) (lf 53328528793625) (lf 53328528793625)) (lf 8412670172896167502018) (lf 1144045712696787118) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 126456924602470) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 5903651734897633214476) (lf 123705863905425) (lf 123705863905425)) (lf 4899528713) (lf 2007251)) (node (node (lf 96217938927759) (lf 1116999921649516590) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702671) (lf 8781343814799604269076) (lf 11879702671) (lf 11879702671)) (lf 121510330785941) (lf 1139548161054572732)) (node (node (lf 14429642887) (lf 85771571003420) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 130852622024736) (lf 3825541145) (lf 3825541145)) (lf 105785658228184424664121374) (lf 3195157)) (node (node (lf 121506840682645) (lf 8412616109902717845544) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 140753058660456) (lf 12953575599) (lf 12953575599)) (lf 7047258185) (lf 3490135))) (node (node (node (lf 4764803079) (lf 878297595318222876) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 96766418878476) (lf 1368103) (lf 1368103)) (lf 647179) (lf 16980582645)) (node (node (lf 720655664502898824) (lf 1008913531397734458) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3288719405) (lf 120956211920916) (lf 3288719405) (lf 3288719405)) (lf 122060220809414) (lf 8658083965)) (node (node (lf 6789122479188201341064) (lf 1134993977180651550) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104751533025091610) (lf 140749300564016) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8657838113) (lf 3408169)) (node (node (lf 52228882915343) (lf 9150611991234194735176) (lf 52228882915343) (lf 52228882915343)) (lf 141300197744829) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 9740205152083657170950) (lf 954870333990141982) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10920940892388331929608) (lf 7305577264003856629774) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 120960037978252) (lf 141303956283625)) (node (node (lf 46731190509587) (lf 1008916280780783688) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995911824) (lf 87971265249306) (lf 105564995911824) (lf 105564995911824)) (lf 16846151899) (lf 141304358969569)) (node (node (lf 18143888236565) (lf 1144031962760986710) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860077) (lf 120958896275516) (lf 68723570860077) (lf 68723570860077)) (lf 1603345245998456930) (lf 3391803)) (node (node (lf 122608365592719) (lf 87970057289736) (lf 122608365592719) (lf 122608365592719)) (lf 565315) (lf 7449960551) (lf 3424633))) (node (node (node (lf 106507) (lf 1144021519011135528) (lf 106507) (lf 106507)) (node (lf 101716705222793) (lf 8781532962685419290638) (lf 101716705222793) (lf 101716705222793)) (lf 16040714383) (lf 16846119099)) (node (node (lf 117110136348821) (lf 1035951072684589152) (lf 117110136348821) (lf 117110136348821)) (node (lf 1396149973103722518) (lf 8560280126788628873242) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 139103322218709) (lf 3547567)) (node (node (lf 33537050976269) (lf 900805692213264412) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730676) (lf 130855172161606) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 131407277777095) (lf 3227975)) (node (node (lf 10625756950164884652056) (lf 8560280116893024223240) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8412670172895966150788) (lf 7449944113) (lf 3473791))))) (node (node (node (node (node (lf 548883) (lf 107213659177000) (lf 548883) (lf 548883)) (node (lf 88521357598865) (lf 130851011411976) (lf 88521357598865) (lf 88521357598865)) (lf 127007083520135) (lf 860209)) (node (node (lf 1206988890263601156) (lf 116561319460908) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1523886) (lf 122055320911886) (lf 1523886) (lf 1523886)) (lf 14698586323) (lf 14020102025499227619388)) (node (node (lf 2080579607) (lf 1117018065000661092) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 130852219371546) (lf 1564823) (lf 1564823)) (lf 8265136760400524181660) (lf 3326217)) (node (node (lf 88521223397517) (lf 8265105201110486532124) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 1818718) (lf 4362592315) (lf 4362592315)) (lf 1071984270166769830) (lf 3211601))) (node (node (node (lf 10000343173) (lf 878294296514854936) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 8191048000041778364428) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7047028745) (lf 2007157)) (node (node (lf 927837191354310790) (lf 954870335466537012) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458762415) (lf 87970862596116) (lf 131404458762415) (lf 131404458762415)) (lf 1098999269653364932) (lf 141304358985967)) (node (node (lf 31337759285257) (lf 1008892088102420508) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 127554087092256) (lf 12416622745) (lf 12416622745)) (lf 9371954918371161194702) (lf 3490073)) (node (node (lf 121506572181645) (lf 9150620980841263448104) (lf 121506572181645) (lf 121506572181645)) (lf 17114325179) (lf 8121032745) (lf 3342685))) (node (node (node (lf 11208302727) (lf 954870333855924252) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 108861046964236) (lf 6912598055) (lf 6912598055)) (lf 1925325) (lf 16980549845)) (node (node (lf 1812111379) (lf 900827140743299136) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 8560280123490093989908) (lf 4362477613) (lf 4362477613)) (lf 1794139) (lf 8658083905)) (node (node (lf 85231410240267290920763402) (lf 1134999474738790440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138001394393243) (lf 8781650074967428808752) (lf 138001394393243) (lf 138001394393243)) (lf 141302345474209) (lf 3457327)) (node (node (lf 88521357615247) (lf 76974940848136) (lf 88521357615247) (lf 88521357615247)) (lf 141300197728417) (lf 1117020815994978472) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 878297596123529256) (lf 110511187370117) (lf 110511187370117)) (node (lf 11342766217) (lf 87970459942926) (lf 11342766217) (lf 11342766217)) (lf 6375989319) (lf 2056315)) (node (node (lf 83417800140907063963435012) (lf 1144024269602144328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090997) (lf 8117414153830718210074) (lf 12685090997) (lf 12685090997)) (lf 53332555816989) (lf 141304224555201)) (node (node (lf 33537051025429) (lf 1135032460087623780) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 1605700) (lf 68723570810925) (lf 68723570810925)) (lf 16443580645) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 7305793433487435923464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1859779) (lf 8523735087) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 107214867136570) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 5682263784414951669772) (lf 123708011454623) (lf 123708011454623)) (lf 8486466154191170060422) (lf 958547)) (node (node (lf 112159850864772) (lf 138551552344108) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538393350157) (lf 140747018862606) (lf 33538393350157) (lf 33538393350157)) (lf 8043744303020015894674) (lf 141304224768221)) (node (node (lf 10671562903) (lf 1135033563021803622) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 8117414157129253093408) (lf 4362543157) (lf 4362543157)) (lf 9298167940976408625308) (lf 3260685)) (node (node (lf 103914386186389) (lf 9298275991627431346204) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341807) (lf 122060555403356) (lf 4228341807) (lf 4228341807)) (lf 66527500755045) (lf 3391829))) (node (node (node (lf 1155205) (lf 900827138058944536) (lf 1155205) (lf 1155205)) (node (lf 15369412777) (lf 7231844329804901122060) (lf 15369412777) (lf 15369412777)) (lf 128106595131529) (lf 8121131061)) (node (node (lf 97316511015049) (lf 1116999922052169780) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583343) (lf 7231970434992514236436) (lf 16040583343) (lf 16040583343)) (lf 9003002017000365523092) (lf 141304358887615)) (node (node (lf 10330428900450345598984) (lf 1134992877669023772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711688377) (lf 8191237171017337569328) (lf 16711688377) (lf 16711688377)) (lf 9371954918370892693662) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 8412670162993851039802) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 128108608659625) (lf 3440993))) (node (node (node (lf 13355835527) (lf 1035935127148740636) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 8191345237617185357836) (lf 11745419399) (lf 11745419399)) (lf 1794243) (lf 16443416757)) (node (node (lf 10403094675) (lf 1026927930309902400) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783057) (lf 127553281785876) (lf 106114751783057) (lf 106114751783057)) (lf 6241869851) (lf 8658067521)) (node (node (lf 102815008792731) (lf 1035930178541109306) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 107764756545596) (lf 1548349) (lf 1548349)) (lf 140752589652128) (lf 3473717)) (node (node (lf 105014166282383) (lf 6493920521460625080328) (lf 105014166282383) (lf 105014166282383)) (lf 141300197630113) (lf 1630370142700265570) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 954870334661230632) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 96766553096206) (lf 128104447402121) (lf 128104447402121)) (lf 6375989263) (lf 8523833403)) (node (node (lf 99516071190675) (lf 1144030866671910996) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 8781532969282489057306) (lf 134702859460757) (lf 134702859460757)) (lf 68725718556701) (lf 1157564759124213952)) (node (node (lf 51131384569883) (lf 9371756720948718764056) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 127556503011396) (lf 106115557187741) (lf 106115557187741)) (lf 1892455) (lf 3178821)) (node (node (lf 35736342749213) (lf 8781532959386884407304) (lf 35736342749213) (lf 35736342749213)) (lf 11953868501719538221060) (lf 1144045712696983758) (lf 3416479)))) (node (node (node (node (lf 106662426886276) (lf 117660831580246) (lf 106662426886276) (lf 106662426886276)) (node (lf 123705863938193) (lf 8117234002149041668108) (lf 123705863938193) (lf 123705863938193)) (lf 57729259987013) (lf 1666398940121808978)) (node (node (lf 9961593097067773902854) (lf 900827139535339566) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11142328850567662002214) (lf 8117261028144852451348) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 51132995510293) (lf 141304224719037)) (node (node (lf 14429642899) (lf 1144052856904466556) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 108862389141536) (lf 4362543145) (lf 4362543145)) (lf 69825498701855) (lf 3244303)) (node (node (lf 121508719730843) (lf 1144001175226777630) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 127558247841886) (lf 8523341871) (lf 8523341871)) (lf 7047274537) (lf 3408215))) (node (node (node (lf 1613957) (lf 878288799225069596) (lf 1613957) (lf 1613957)) (node (lf 15302197380) (lf 87970325725196) (lf 15302197380) (lf 15302197380)) (lf 1044945627757707400) (lf 7852564565)) (node (node (lf 97317584773261) (lf 900827140340645946) (lf 97317584773261) (lf 97317584773261)) (node (lf 1450033) (lf 107762072190996) (lf 1450033) (lf 1450033)) (lf 1540278906820018198) (lf 1153061708313116862)) (node (node (lf 101715631349909) (lf 963857191340261406) (lf 101715631349909) (lf 101715631349909)) (node (lf 9150449853405299277976) (lf 120958090969136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6510338081) (lf 3326241)) (node (node (lf 18144022421519) (lf 9150593972437638709312) (lf 18144022421519) (lf 18144022421519)) (lf 96718788228421268019740704) (lf 136904835899593) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 878294296917508126) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 127552744914956) (lf 26940786663433) (lf 26940786663433)) (lf 14832738501) (lf 1693423836756607032)) (node (node (lf 945840594210685075) (lf 1144021520621748288) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318457376912) (lf 87971265249306) (lf 97318457376912) (lf 97318457376912)) (lf 16846135515) (lf 141304359002361)) (node (node (lf 981886983818403986) (lf 1008922874427998292) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504365) (lf 127555966140476) (lf 33539064504365) (lf 33539064504365)) (lf 15772459235) (lf 3473719)) (node (node (lf 122606218076303) (lf 84671522357256) (lf 122606218076303) (lf 122606218076303)) (lf 9445602264933595480224) (lf 1925347) (lf 3252619))) (node (node (node (lf 7379454317793297612932) (lf 1035935127954047016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524425) (lf 8117450176030667472910) (lf 12416524425) (lf 12416524425)) (lf 13893165199) (lf 16980599003)) (node (node (lf 117108525703317) (lf 1135024766928781398) (lf 117108525703317) (lf 117108525703317)) (node (lf 466983) (lf 1261594) (lf 466983) (lf 466983)) (lf 123709890978005) (lf 3195139)) (node (node (lf 33537319477261) (lf 7379454319987958022172) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 127556637229126) (lf 139101174472885) (lf 139101174472885)) (lf 13208364209916567142438) (lf 3342661)) (node (node (lf 53330676293663) (lf 122054918258696) (lf 53330676293663) (lf 53330676293663)) (lf 7822338331541218279556) (lf 1144045712428351662) (lf 3359103)))) (node (node (node (node (lf 1409392645) (lf 136352529252472) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454617) (lf 6493947545257412608012) (lf 123708011454617) (lf 123708011454617)) (lf 57729259986953) (lf 2056419)) (node (node (lf 783713206245908614) (lf 1135014320159031342) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040468655) (lf 6936696429023057936404) (lf 16040468655) (lf 16040468655)) (lf 117112149942421) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 783712106733486108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 8560280130087163756576) (lf 8120639529) (lf 8120639529)) (lf 140202833862871) (lf 3227925)) (node (node (lf 103914654638221) (lf 9150485872852442087464) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 140753461313646) (lf 12953575583) (lf 12953575583)) (lf 7047258153) (lf 3539287))) (node (node (node (lf 1543626759) (lf 878300893853155356) (lf 1543626759) (lf 1543626759)) (node (lf 2751782947) (lf 103363488743436) (lf 2751782947) (lf 2751782947)) (lf 12175328519692063621130) (lf 16712114405)) (node (node (lf 792713258540826760) (lf 1035935129162006586) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288719401) (lf 122055723565076) (lf 3288719401) (lf 3288719401)) (lf 122060220809366) (lf 8658083961)) (node (node (lf 828750302635278484) (lf 1144001176435408926) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1414197357230645274) (lf 8191345257408394657840) (lf 1414197357230645274) (lf 1414197357230645274)) (lf 12987084341976450695200) (lf 3424553)) (node (node (lf 52231030431771) (lf 9150620998433449492552) (lf 52231030431771) (lf 52231030431771)) (lf 106115691323553) (lf 1117020816129425608) (lf 3408231))) (node (node (node (lf 9740205152083657170948) (lf 1116999920575774750) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10920940896786378440712) (lf 8117234003248553295886) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 647239) (lf 1153058410180968632)) (node (node (lf 29139004497941) (lf 1026930679290298440) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8117360110635189665818) (lf 1482805) (lf 1482805)) (lf 14967070875) (lf 141304358969537)) (node (node (lf 18143888236557) (lf 1135030261064368224) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 127555966140476) (lf 68723570860061) (lf 68723570860061)) (lf 128108474425541) (lf 3440955)) (node (node (lf 7010483411371519295630) (lf 7231916385199915925512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 581699) (lf 8523735147) (lf 3449251))) (node (node (node (lf 122891) (lf 107214463729708) (lf 122891) (lf 122891)) (node (lf 128105521225897) (lf 127552879132686) (lf 128105521225897) (lf 128105521225897)) (lf 794697) (lf 9372081034554964132026)) (node (node (lf 6641530511650192507012) (lf 1117015865977405536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 120956614574106) (lf 1564857) (lf 1564857)) (lf 123709890928797) (lf 3383707)) (node (node (lf 51129237020685) (lf 7379481341585722294300) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401697948) (lf 122060555403356) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 128108608413863) (lf 3342663)) (node (node (lf 10625756967207516225564) (lf 120955406614536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1630279) (lf 1056879) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p21983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f46474ced826a33b267dc3c919dd33e601982368133010403f83df0e061c543bd805900b6025c04c840302120e541208bc899ef19e41454cf580fe1c0c38a8059012e04840d8822299df01146774cf3816e116c0d0809099e300a4139823699d702cc6754cef808e0c2a676cced0201325e05b845b192d2f266468059063a2f22676c01100e133ae22d81a119d3009404647078ec61c1a03dc28100f301e4005807a99cf17546414ce5807a323213cc27906150ace02682b30145338e191832d01fd074e0e9830a99c313543124cdf998617ba141c28306151d6617e876d0eb132de3778cb70de11cb63f4872c95f7171c2e285550b112b562ad856f0866170a527ca4f145a28840b18a40949f293c0af817915cd293e587816d15a91f1e381870b8fd21c2a3d2c7a50f8e1dd2513cafb149e05bc5134afb82d6060c57d4cdd959e125c5b74cdb8ab608e266cc3a50699287650e817702c205ec5124a1d99b2060c0b78a1c99b328cc0b58ad899af187c2e985850bf11f063ef87c099ab12143124cd399961892666c7a30f0d32660eb8c988e3b115c666405f8e061fa438e405d80be000402e4cd1860e0f42666c3e1199a1412667c4a10936330a5f5c10f17d53336250849b19891c7e3eb871e8f5f1f743d7472b8e561f9c3b747998fbe1e62665c3e70bae1152664c5d9194d331e1f38016994f175c31247338e561f9c39942b18562329a39bc7630e6d331622a8cc38ba6174431243b1876207fa660c32307a132fe0908100997b0ce41454c878a8a321a65dc6ad0be932e641b820d108532de31e869c996b00bc0494cb387ce1892658c291194131460c38c51011932be19683d0995b0cac1e94c51888a054a21ec43d08763142655c13500e532a601782328e6b1f1c39a47a38fd21e8a653c5d50be932962ea845499470ac4650c5d50511327e1f08459006215a41fc4c9d819e300a64dc5d50519326606784df02a5325e0d0808c992b00640434c938afa17ca648c1a30455323e15480a2991b006402d4c8b86860552644c10106ea040a397c7c70e5d321e356852c8d2f00ac03b46918d221a5c3124c85809210ac2064c83853e0a22640c57d0852103263fc1d10a51311e0108c4698fb0f8c5da840d081e11cc00b848d097d31ee141813900ed31e601a845709460fda63bc07d003e05c40424c7580ea01cc198813e98e707340e7830a98e3090c5d0452f806e0fea295c52f089614aa637c44d08a614a2636c117097d1d561d3875498d719a435e85e70d4131a607a8c67864e0bca632c0590e271c4c3f3870098c71dc43c34c618042317e0438c5d89021c4638887630f1930ce1d083d28e0b1f5c38247f798661fda609cc1305c5316e0a2833c98b31d9462bc7f90fed315626881bd0291314e18383d898a3031c0a44c4f988a021a626c7150ee31fa43b84c4b829231265de8708988f311c04244b18b7a12c2623c3ef188b1c443b1877698870c240ef4c418efa1f5c38b476b8ed61db43fa474d8fbe1d3261fc0e305c51d6e3fc875a987b09342c24c3b83ca0b8a607c333181d30e62dc865e98430c5461047958c5a2edc32c8c330f292f2612d82fd17921cea3a9c18114491bf637e87528f1f1fbc3c74c37985a04b261ac377064619241794c338ff21f62615c31f18551d063e78740986303942758145152d30be3b487dd8fbe1f72616c6fb0fc530ae1308c298cb2309e3a087cf0fc1309619182f298470c7c3178c218cb20b840f2c74b0fb507860f0830703c9307e0b48a1c95272a4c0b68ab0983b1bf43b547c387420f623cdc79b0f9e1f0a60dc63f182a0c0432f4c198c860ca432f4c17980e1c8a60ac5550b09304e3b3874b8fde1d2a3aac67b0d691bfe37f875505f91cfe3ef873e8f7b1fe43de4c1182560bf45e48722981f18f432f47cd8f9e1f32548c17915211c9618e8261025e1d043e78724981b19cc312472782da057c55146fb8df61c9a605c67b0c4930261c7866d0675301e3fc8794980b19cc35947218f8e1c82601c4d902a530060898bff890a12fa5fec3b705fa2f243b243db8c32188425543d787b60bfc1eb4bfb83962fe6067815297ef00c40464bf58c9615b25f9c6e107421ad25f8c33105092fbe0cc8bed805a02325f5c32d0412050a1e5c3cb07820c2a5f4c02f011d1dce3eb877297cf116c01681a7011919961978664976300c45d8440d87c6103230ec03108b2023a258c3330cc912a6254861d09612f9630c8621094d1d1e3e7874697c70ccc3314be181f612b25efc2510b0715542c14bd5883e2f5237cc0870e1a1be43b983f097bb0c8c1ea4bdb8f8e1e925ecc04105270a4c5e84bd789be1152043c07d010d2f5601e805a97a718f43304bd180fe02625e7c29d01452f36140807497970cb41ec47d1896a185c3cb87ef0fa11de63f387788e930bf43a48bc98ff21d525e3c04101312f1613d807481e70eb433980f297871c245e0c7e70e252efe099830a977b1f9c3954bbb8e5a1fa438a47b18f661ec25dcc38706a60cea5dbc483096903ce29186d90d6903b607680f3002d2ed6126830a97670e9c33d834c976311641fc4baf865a086c0a145ed8bda2eb61288588934f16342cf89a6975709342c14ba98b1a15442ae4ba7861e0d841704ba5822612fa136c27f04da0c2a5d1c30f06a20eca5d0c5510ae9) (ReplayFast.packedGroup 6 0x1cf63c0873c9ba3114c2834dcf80960f2a6e6c6551b9730bc1d94dc98a8234d26e3c02d034e024a6afc01b1abd37162528d169b87137c6e0c18d17f136fe6df87111b5136fe00c8dbd82f202126ddcda7090134d623c8d349b7334cc3804bfb830a2fea6dbc47b03a202826dac1d1044d36ce1e782dc9b6334cc3c24daf8e361e326d6c0b717dd36ae3c28bc1184136a629d84809b4f1c1c3c64d9f9b3e10126d0c45f1b41369601e8d4b8032352a6d1c77d0f11368601e80850e121c343bc8705080a165c6724c73899e10fa5e4c0b117920aa463983c904e20b4a6cfc59117a9306e1f18555002e103c206847318353676239840c9b37137c0f34d99816a34a26cbc77107dd313600e846b0832308462683f09b2b005c078823a9b27095416b4d3f9a7e0fc20edc1db0141364622382889b071dc41f844dd89ba360a65fc04108d6025a3e8c01d07de32fc02c44cd899a132c00e84190806016408487d0997f124465f47d187de0fc42018405092a15443e84d8f887231e26bdc0251af50a4e23882929b1b0c5432a4d8b8a16141c32386750c4936260638d709b0f19ec1d386b2874b0e940ab4d438046350a6c2c7830d0d360601884591b0134ee01e801b083e075469d8d5e8f4f1c6c3d34d838bb2115221ec01b0076357c38187010e5a2f0421e4d81815a023a6bfc459196935f601884591af702d40474d79898e1bda141c26f05051e865de87a09a0b028468280a29aef076c0ee830a9a0b0ea46824d758e061c2c62a4d738972123a6b8c1b509a205226a5c1711a96357a3cbc037088a138c27085738ad60ff20eac4690ae5074e0ea81d28f23120c2a884990aba1ea43c8478f890612d424c878f0f2d1cce39981fc9adf04e46774d6d8d5a153a3a3c1290eb21e7a14bc747052d1c6639a87189ad700a4039807704e603026b4c0530615359e2378d66887b06cc21e809681d3031c0744d678376025a5e1c04108d606cc0af8097178602126b2c49d091d358e19381429ac300ec02c4c45988a02126afc12500b12f5e2ea8bd68fcf11d43f34d5d8c863552044c1bd011101ee05c807a9a7300a469c4d5b81fe193c0804c45988a0fc26acc405052215bc2f9434b89c60d2c0ab4d5784aa016a30bc46f0c2d15662bd85589aab0ca43304d5381a2123a6a8ccf905e509b62028c41178d073e64a87c7191907360588bc905520acc0e781cd18e609b41e482da9a9f154412185750c6e1efe3df87810ab935360e38d1c9a971f1c0424d4982fe125c3e94617837a025a2e7c6170b9d351e5e18bc69a6f00ac69b4d4584d601c26a1c49707dd350619282f29a470e9c33d86b88e7315743d48738977f11c4691413b82762efa69fc7790edd34f61d1834c9a771de43804d3984f601c269bc42b009201ca3dcc7b90d5a348269ac6ad0a4d046606381690291045618581150232005a699cbc1012d34c60638148881315f42044d2f8ede133c37b4bd788f22f5a696c49107f90536145828905220ce45e88bbb029934ae68883f09a5300bc04547a18f4213c2693c0b70c393496677807097ef11645fb4d2380760a4a690c4530bdd347e2ce859f00b534760c28bf89a371884260475d8eba1d9a68cc2910511345e24f86249a0f00d41fe47ef830a1fba2b5c5630ad6189267dc4df0f71324e099826a826f00cc09b4c878056012421580749903133c063814c8ae715cc2024c7b805209cc0384c6d877e33ea62ac0190109128e22b803509460ff2623c4751925308601d809697c315842bcc5790ab12f2605882a908fa02925d1c03b17a11fe623b804f014d1fbe06781008fdb06f43db87e9800a025a3f3c57d081909f6027876284d709ac13e830a8fbf11dc02780a08faf01241f18d068fab00645e447d380fa311a37cc0210df1022600f80888f9f18bc61047c5804e31ea3dcc479190d1ede0408c548e4f059439347b38c9e2f821f7c3dd07dd0fb61ee83ec87e30f741f841478102051a0a6c0810299052e040814a880b0f7c20241498102052204dc07f0135025e03f809688070f7c201476d870e2e8a042c07d01090ac623e82b08ec711d464047618eda1d823a2c76d0e891ca63b687288c2f1f7c30b471b8ec61c6a21fc7e9087d00263f480088f3b1ecc3ce47938f661e4a3d4c7cf0f711e0e3f787ec8f031fbc3db475d8fde1d72116c7f904591df63eb877c8def1f9c37b46f58fce1bd23abc7e70f51185e3e986168e731f5430b45cf8f8a173a21fc783087d1bde3c0843e85fb1d5c17e422d8e7208b2004c6f700111bd637a8008978f11ac03f8bc698d700ac1fc4c39872e31aa60dc48d18d90cce1998c388a5f0f842974ba78b56306a208c3e3082110261f18408891f0f9424743f787c20fda31cc639174d103e1f1840e88170f8c205455987ce15621fac3e107e90ff61f083fc87f70f841fd43f987c20fe2685c3e11a150ace23e82b298f30f8463c4bb187c22ec268ac0b1053a071c0528d13889a0a22625c4910a0d2f3e058804f08ee2f3a044c07d02ca031c6258088826f0c2c09b82e901fd34463b887029a1f08cc3268c249a1b09d411b4d0b806e115c250856b07f9338626b8ce09a13156c11b4d078052005a682c2a1061531fe23d8c7e9a07157c2b286249a030f8421c83f899ff0a741438289089a176466c80a499fb11f415485f2991f)) (q (ReplayFast.packedGroup 6 0x6443e84cb387ca32ca6e3c45b1b8d36260ae8d88998b063406787d081d305740744cb199622f1a27bc3e1093613dc6624cd98bb233626c9c2911b2534062f985f1075a174c35ac5230d6900d601a8d0097f7137c5fd4e8781623a1a77ac02b08560fda6d5c4651b5636a2779c76f0eee2f043838bd1057e016a6eac45b1ba93bc66a1812a9ddf14dc2404ecd88ca36a22fbc4911c3d075620d81d4883f107c0ea45f18bee11342f841e59d9a07946c64eed819e0542775c3e300a7014c00b4ee98cda1a22773c6310cda1a1a527c16502d2294a50eca1d149d3b9628a8e849dc7193c07d8c669dc3091c2f28ba09dbf0d943434edd8c56168c76dc31f0ca93b661908e509daf0c7c2d3865a9dab04240954dcd862e169c31786d31b992f8e3208be29da718a42d386549da318d41714ecf8ed61a1a766c62f05c12f4e372832f17a53a0e3178e828d4719a43514ecb8eca315c3504ec98f061f6a763c6990a153b1633786a29aeb006401d8d7500b53afe3218ebe9d870e7c1ea4ec186520bca75fc3290cc535662358d589d7b193c07e8c2495433af40af816515413af654a817115ad3aee39f825a944705a45114e6787c60f947334eb99032005a619c32f0dbe30ca628c1c7030e314404680110882028275bc5d516e51eb662081d48e371c6c3d64eb586620c2a759c1b302be026c38a870b0e5a021400181469d6300a4173827704652d465a8828f14893abe0d58cb49d5b06540494df989b237e2645c4d9032e322a755cbb30a5537ee0c78dfa9d530bac01982329d4f142c28384550d361a4c24e8cb29cb711bc72d4ea58d1e1892751c04900e93a8602081d49d3f111c1454ccd999a13ca74ec451002d00fe01f81b7012d3a6e6dc80589807033c68e84e11806356e6ad84a702012f261598bc89d33002c11b4c91878632420e2c0d3038a054a74bc19f01153a560c78c989d27099c1194e9184e602e416e4dd988be3762747c02b07f51d661c887589d1b0c9c07d81409c230e643524d9f803a1e1c3c287890ee21de43828d9f07e11ce62358e108b9b173439c4d5980822f043bc8d5917a1344e056829d1d1a023c0058d1301453a3614e8d9087070b7c19c868107050526267816302913a2e00e842307dd387e01083ee9c231de45e080411c22025c2598e1e9d1300f42024c4b82b6312a743c1d10fbd312662480849d0b042c5db4e83862a195a6b4c0191ced01460288d689d0311641fb4dd5832a375273fc069066204f273ec17d02e22c4a656c2d1195939ee211803b08ca1c243868bc10e0a2f4404b805b1c7a041c1ca8241063a304273cc03107f939de01d84651b7736ec02c4e759852096a739c0330475317662e80849cd739ac5b34e718076119461087131c7939be0af8dfc9cdb013c23b840a881311d42044e6b884627ea734c32d07a9399e08984c09ccb0c1c17f81429cc71e043ed4e6188461202172c1e505c9397e2358e109cbb11942404e5b837a308272cc17d0109395e22b83f49cab1a545c64e53924624941f589289ca318b432b46b78a460eb435b4d9d8982367425f4e4f889e00a402380169c9b00dc1fe4e4b807636e402d4e4996f2391e20a8b668703068c1c04b61883a108c5b04e4596ce390e5bc841913f53906085879483d3043c0f44d2b803a34ac71e410d8222043400b4573806e15ca71fccef002d38f6211801d00b138ee01080869c7311945e84c65807631945e84e378b6e08e271ac2ab055e0c2a3f6c1a30d3214222bcc55f0af11e2e5de8bc108de1fb2397c72f0f1538ce19080e3185931160108c449c63045c00b4e2f805208e24f3c4210836109c4f34e2180460fba4cece21133936363178d8c8f971f743e54e2d8eb61faa627c021189e0fba715c03b00b538a6028840c9c4f00cc07f46f987ba1be2712c41d13f1388e5e08bc697772eec3db4e218b4a16a42ce89a4933f114c145499d933a167c2d389bc933b267c2cd899c9a6734cc3844e1f836214a270ece07082a386e3c387711a853866145828907460aac1854e178992118421f4e158e1a1c2c3b9878707de120424885330a11143e02084048a131424222850e887b057421e40018e162f0400080849c2700846de4e118082100a707c4df039614a26a2c13b1a89383664080eb06b213d208cc4cf0231382e1f787a58f4a13c2704c01900762e8c04b8c8d00b20e5408382b904821f52703c4151b51351605c8d448003000404b4e05888e380e1a1828a9c03007c0bf80849bff00f42014dfd804202126fdc0cf1bf30d0c0ab4df78c3219825f1c5bd17c52fce33986778a3e2fca33ac10703ea04ba103c6750cee11520f3c207013a079a1cbc3970d41163e2c78ba08fcf10b402487e69beb10542404df387c2115c22a4df187360d326f7c21906ea0f526e5c6690d4130fe319831906c630fa616c62d025630b432b46c38c5a1b0c6e586569bdb053c66c4deb8ce61ad26f4c4d308f211526f3c0371a2b15a46864cff9a2a33fa6f2c45309b2135c144828b05360d326f1c60b0f9637863e087991bbf15d430a84b49bbb1c143e844cd807a13242664ddb8e821d3a1d2c3a517f11cf612d873d0ab9376601e8d4b003a0f74381877b0f0e01642018481024614dc0fd80850fa61c343c787730c6e0fc2114c0b103a208a26ebc18b1bab13642834dd39752) (q (ReplayFast.packedGroup 6 0x2794586819b16ad31b67c6879a83370084593819b017204d41e18f1f045614cc72e87870ee20fbc2488f45195609aa586c28118da11945868ced804e008405c813505ae01c4148803917a21c543858771010a0fbc0ad849119d9326e38a8bc10ee21e141f784eb1cb931b61408f1f163529c605c813500e231b416e41f183e207ec74d49e59b062d7c6c18a7108ca00cc13a802113ca326c7bc4d839ef6360a739c3f10ab639ca6c1c2eb004228145448e7308ca156c6c18f78844b35842328e5d012e048429982249b2700ec71584651b262f4271fcbc11745155e3808ce4853709cc0148cf104660ba4326856d07ce187c2ab8d3d0512033c14d8e3e9adf009c03a8d6f00f13b962b78f528f37143c72f8cbf178e091c5d0879b1dc90b6e18582a305b63cfe1d085f49c27342437c4c9b8ee23dc2153cc9b07e10a8e15182a6815f09cc0578f8e99173cfc64581b10522026a153c2a706151c463888e129ebf3d7c1f84f8f853a0b5a7c6cbc70bca143a64dc55b19f11f4606787d0853f0a7c64d4f8b853a3cfa7c4c0870e161e1c3848bc108ca1f1c6108f8783ea39727c2c29d0ff13e0e3718d5c9f030f1416a4e75853a0b625bbc31f1ce927e60588f1d19fd27c61e182d2882f2ddc4fc841713e127e64fc8b77884a10645bb4f7f88de1bda633c64d18cd3df613a80b90052365a207c049081d3dee13a8ea89a5f34bc6a14295852a021274dc03b1d350dce1b981569ef31c0c38a8e089eef09d478e4f75833a33b203dc13500f53dce0108f719a120fc23e3cc950f8e35827b7c4d9038a04da68ec295192904de0ce803309b2347406781369edb324c1f8429588e200ec384870d17821c1404b8bd1052a0162751c22b021e089a0e5c1cb0311365e2168ea29a4b04ec69247d58922365a112c1b104490a560838395052a1f527b5c24f002d065e26c81970a15389e1758e269ed309ec11b4f6784f600a421687d701de01da682c6991a0932660e887b88323064464c4f6585be08d27b1c607171135c60ce85088f6b106467240db81b60162116c22d0f6931260af8c4902be35c27b0c65b0fee1a827afc55b039117360d185088b97172c2e64f5d8bb20a227adc1c703113bfe191830a978b00a45e24e97805e3a5a628ceff18a117262e48c708313380c1a1818908a605527acc1991a513bfe005800d0156071c0c38efe9eaf13042984ef199d62e0a3cfc79f0e523bc27a8c03d003a016c6ff84051e0e04247a84c058db630120c5c18b04453d5677182f30c9214227a6c39d07a537562998dd4997b3d341f844cd87ba1de426686f68b93172465e4f53852217c279acf4f1675353e01e845f003a1e1c3c287891e6a1dc43bc87051d160fc47448d4f00b53d465db879b0b213d3e6518f489e8f00bc7a34f4d8ab61bd6017823681b7036c37a47bf8aa21efc2ba40d381a6005a7a5cda917053d263018b8a9e8f06940454f45804e04c406681009e8709dc133830a831f063c0ab4f41821e0c2a756c6030c0e2e6a174c02904ee0ba2698c15d1a6113c626784f085631ab415844f182c613c213cc45b1d5909a613482789e7f0d0c14342e985d208ca28dc1b509a2146a79ec45b1e77065465a4f39819e06340804e27819e063c7134f3181023cc2792c4df1e49362e6c584549a0b065c2844ad9815200940474a91884210545bb40a5854a02941cf82d88e4f1c9c548817102fe2b62548c72715222a5a587c231002d2596006823692c7258c2c9896483b7012c0ed4aa387c610d44094a9f809a34123d2c7a5030605fc54f47a5961e05f4551472b892e1e946a141199a861cac08c427f879209fc16e4aa5963e05fc5524f37886201d279ac45f007a367a631cc631ddd3cce2308f3189a21bda02ec25500b90b9e13882e6829713440da814a9e5f13646fd4f2d819e063c01982eb020934f61458d3d05113cae2278016839300cc175823a826f072477581369e5311ec0e880a49e4f003c11942e785ce08d2792c0cf02b13c8e1be814f07093b0e1918ec29927156c6784c038172324a0c2c18518051b0e18d86c29dbf18c476f4dcd85923732703c45f1c0d34ae2118d2a811313440444da180323682616c32118591ee623c87b883cb0c540f24ed38d923b4a72cc0231cb13b8620d8e2499ff02c467f4def864637ba0f3c3a903cd35261ee8d489d8b16347704e9380523a4a628c0ab18a13af605b8e968a1f11ac2874cfb87263b122bcc5d70af11fb62a387ec9903072c67d4c7182d232022c8c59118e13abe22d8eae9d030dd475e4e7980623a025f0c4591cf117462e88be0866718fc1994f218c4a0bb411d4f1f81723c761e182dc9aa3354411a4c6398c60fc278dc1c919153c661ce82b49e2f179c28e4f158bc22f42789cdfb0686267a788c64d0ad91ed63da855c8fdf009c09a87ee9e1f15542d78baa9e1b150c2834c4b9c3e312c6fe4f0b87ba1f4a073c12501cd32760c88c9c9e1310ac6354f07807a38f270dce1b1b513c1622f841d1d11324e7828073192601d2782c047008a04ec135807899570d0414d828697b3009c65547ad808211ac3d68bd89e070cd43304bcd805610bc5e64f01838a0c2a397ceef0e5e362277fc1530896028277ec76f0eee2f043838e0899eb00ec67a4efb81de005a77cc4610a6a1202777c4611ddd3bde01d8d668fa3) (ReplayFast.packedGroup 6 0x146c28e867103fe3bbc1c386c70d4210743fd8799096d007e00f8c5c893b0c3c1a88c130ed911a631a8ee8868f0c0418283d484e3013c23b826504e211a20c7c0cf068e063a234cd7714e1075e0eb8f8486e7193431242a79a2602bc2eb89db0bae2ad46f385d7156a0dcc7bd8469083a175c1b9849d162a08b4153449d8bae28c2234c41d0bae0dcc2348a3700320bac5898b151a2239ca234c41d0bae0dcc2348a3700320a740198275046e2c5424e84b30ab634fc6ff4a2f8ee23d7a2ebc5d7145d176620a89e88baf344c1b98469083a175c2ec8dbf0bf62b7458b8b808bb3175c20e837308d22b7458b85d90f0a1de420f8a5695bb379c2eb45d99b52294a2ebcadd16cd127601982750512379411985d90bae0bc4312849d1aa52c5e1ff80af1b1d2c4e67282551d512c3663c84a30ad210e256ecd1306e62c3420c846915ba36fc5254b0d86e600cc2fd801d0832292c2e58dd90e161dc404283f102ee156c6868b5e95bb2b745868a5295bb10646ec877115b92c3600e841909ca3d7c3b88dd914952b7600e8f5e9487124473c43739a260dca3ebc3271ea90dce52587d7015e0dcc58685fb156a290c5674ab58bf62c9a1b9c7d706e628be05789fa86e709d40108415007a2c6c2e58d4b1bb21c2c3b88c5507e2056c2ad896515921a6c6fc8372938b1e1c3c4870b0ee21c1462a8e8b01c23c1a3ebc0af0fae28bc55a89c515ba17ec50c4add9a76295a55ac7d71bce2912517c7d7145e17ec51a4a2f9bce28ba3ebc0af156a1f5c56e8b0d8bf6281256ec0af1bce27a23ebc41d1b4a17ec560841d015e379c3eb4ab58bf62c9c6f38b14956700f420a87870f0a1e243b887790e0a0fc4782805b0ab615bc549c2550b81107e01e841e94e3029c16680a094d310746d24a43883236923f4c31f04b51f5e4f48da51569130e0c68bf688db13440da815f00fa11b46248085000e1c243ab8f330bbe147223dc1130985076e23d81da8fa7290c0b08a348fa3059457347c582f232aa388ca9302d6060c54b469b82be05c454d45cb8e22381a2a9c4eb157914f67508ad0833b06747b744cd9b36055a1e5c2730052343c6784381892e2e0a1b9ce7d154e05dc5594343846a25941b942458bf62b4211fc27104ca0c2a0a4c1b30fd20522116c22d02ee060c590422d962605e45ae40dd81ba0022112cce70bf62e4a06ecce70bf62e2a004c0091711036e22f8df481ab005c127830a807f117c730845f004201f43c387850f121dc43828d4f07e20fbc26686370926172a004c03f001203545618d4901ba036c5c140dd8042037438687731ed9037663b8e591625036e01f80091502119406a828100420f7406d87d3010a1244384870b17821e1c72e8533163614f45c68f811a0a0a4457b81b30135036e5408ac308ca05c40b28add01ba036c3b740dd89b2037438487851cba14cc7028c4a81bb119406dcbc11915035601f800915860a0478f8b5902fa1f5a004c9fb007e0024540803b1586352c58d400980122a040f582b713f600840438c4f0e1a1dcc1f886370e0a1c241ee807d0f8e00ec715831d1cf608fc06d4009807e2a0406a80dd0042119400480850e163de2004c009078608946a4817d16b908965598183159103764e88d4913fd00260ad846500420f7403e803b044a0fc41f786370686038406e8d6118ca1c0c0048553048a08b21a1c46500422b2464d84eb1c12369c72e40d581aa00842328381010a1c243868bc10e0a0d0a1c0cac302fa2d6206ac0d50042021438687050e122f0423283439c1227ea112c03b0ede1ddc3b98bc10e0e1e2411240d587860d0c4e880d502ca275a1a1c3c30686059406a8af6868711940108f790ee2339c1f78ad1092217fc3f68ad281ab13640d183430702055c349869b01aa329c1454295863a00ec5d1809704820a5209bc4d3033a3c3203dc45f1e0a3d442ee84cc807f04dc3e88a81171200840438c4f0e1600fc3c38b0d00f62de4098c021010e1c343b983f10e161e1c38487791782313c6368e5c80f710b403d8b1a807f0a042488a6916360084043870d0ee60fc431b855b0e161e1c38487791782139406c84651cba3bbc01f85330a7a1e3c72f8b790502009c21680490b8e170c03b87c50af615fc5c38b8d02620c2c23986b10796197420586ef09723a92534c02701723dd23e8c13700420adc3e88a89140a34746738b9a847f08fc2a9873c8fa309d401981371c250d2e64a80211f1239ea14ac107072a30420cdc18316b104de0cd834f00420fa415b81371512339c019829b17362814238803b052a3de40b581830ee22c145c88c9d0fa206c46dc4137833604dc1a581770fad0d2e1a587d7992631121a5c34b02d6060c140802108ca33c4676855b15ba2c841f880cf193a1dbc3eb81b1178232fc58b434b8502009c5388a68826f066c1538177026d0a9e01982751a12311209bc19b069e056c0b5818315020a9c4ee89d713fe00cc13a8de5019e2fec11b81c5069615842b381370c4a130c6b242a78042119413a8efd054d11be2378e9a9957057c57f49e5964205b456e419b9502066c5ac802113ca056c0d480850e161e1c586c4651e952796232802113ca2c34042870b0f0e3d2a586c15f02f23c4c57f49e588ca00844f280850e1638543c386991cba14f45c649e59e5e057c57b419b9502)))) (q (q (ReplayFast.packedGroup 6 0x26224d2c99313470c9c09f499d8ab626723a9c9a30ea6283c0b78a168ea7059c3a949a382fa1c424c9c21b077e156c4c38eff04a20b5a4c5c98b0b2a16944e1498b937a164c4dd44cd899a05424c4c8790b3e241a4c3c9a3134e26944e14975864e0f8c0288c0092e713bc27688e892e3094c60047c780321f1a4b6c4ef09da255a135c7e90c5209aa245c6310bd61efa135cc270ca5034e193839b01a60f44135830b05323d72135c3270736034c1e88d3505e2122c1358cb3180233bc5f5448b864e31a407a8c4a86d733c409e426b92da0c9c1cd80d307a20a6469a8f5d12e637c2069c21f0412084406980f901de0dac4c3848b04d625d44b88211043634a452a49878736261c7758efe92eb0e6c77f836b1dc6087c10480d3193a084410d89731a522924515816f147d0dae771821f0412034c64e80ef01f208440418b5306d625b4775898712ea289c4b9c97317f1261e5fd89871a3637c24c3cbfb1d5525d610d82090422034c4b6897317f237c47ae824f100630024b9c44f08a63004127828892db0e6c77f436b96a63b8c10f820901a63274108821b0a22122c135897105e20a844c9836b12be24f428b896c8917034c10882090736122c77f497192e225cc4c38519131525ce28b8515131125c64b989710a2625d25a9c21f0412034c7718c9d16a635c4771821f0412034c64e82f10422086c1508d8509d213b44924d719dc6087c10480d3193a0bc4108821b124e255c2778d85054319e434e409f809a0a8404f4c9d993a35c433c8df09b1f361449384e912493616497895909d6257a3d8c7d90fc6301c3d88e8512722464275853e9aef0c7c3ca40d387360c9c17986191be219346bb801501a605026c1c5e50f7d35de1048211064e0bcc1cd8eff0c3237c40a98e4f0281122e07c80ef1dd61314310848b17f237c269ac32705e6312e09e8aa58c9a33c2135c3231a4638d4650424b864e0c2c1358aa50496300607c8efa85770e2415d4a438826290a5eacda31cbd1ede0b68d348f43133c3db85350f412ee66258c008f5706ec26484650a761c543d58f1701351e7e20a8c9a88df06ec237461b8bba3a22249c45f003a106401e80db0c361e1c3c287890ee21de438283ef1bfe016c2498109063a1e7c25a4a358b2e2f52088c47d00860acc0398075146a044475a475d88ca1dbc3b98bc10ef21e2465f8e5f0a2a120214acbc10e0a0a5464643ed89d20fb215dc2bb17721d741d94d678c56166c32a4d6584920ad22b9c56b0ae61894327823a9ab3111c6e84d538c5e36346a7cd850fb519f633e8d3c886f0f8c1f08436894b12945f041e3821e148c0f149a58b2e26924d1c5a70b26166c4d145b38b6630f26a5c5db1759105e20b8b648ffb1f343fe414988ca052476641a5834a35fa69ac021091a2ff67858c450e162ff469a4d3f997e36bc06d4d358f0e036a690c7711bb91e2e0af878b0e1239ba68ec0b30865326e0208d10803f05fc00f4c6d807a186a61dc4531ab12ff638487791782326c636476b8d9e0d541d9876b1dcd26b6716833c8d1b090415c825a8d171a2c306868c935716ac2c143b9862e090c5fe43b587720bd41da49a984420f424cbc62f187636324cac3b3185e36324c9c9931352265428c89ac932726ac4c98513132d26ae28a851713553006024842b005634dc03a8c011e1e103a688ceef1b5e359a558c17902e22ac21a4c1b5069111a61ac84689a1f109c6d0475781661d5a1d2c0cf0749342618f8ed283cf043c0f3409988d6026227dc1a91d4d13de27d84f698fb014463e4425884a367a682c5cb1bb133b60198d9499d3192411c47df838e02c43ef4bcd81722f3266cc28919b20a1a3cdcbc10ef21e6a667c0cf031a137c0d881529977119401d8db11cc132ae05b8f58994f14545aa426d80821ab423c85f50bde0a442b7826c8e671ab469a84791a410d266c4853702ba049439941d983b20d247924ae597f62b9264dc7090e1a1de43b9850f0b1a0fc2098c4150261324e0248bc4885f10bc64f41498f0e05243c241a188b6068465a4c8f815a3cd2311cc8f0566373a30dc45f083a36ea255c6230c3612aa5ffce2917fd322e6208e5e98f30dbc14546c3871a1b0a0c7c4e3031d31de6898f3498cb3cd405f4c5d81620a9a0a4c72d17820522625c473189301242068f0f00e9304624f848e97df1c543bd8f8c94a3333c5284b5f82da31525aec7f50d0d2c9e0d98cbe962f06640598bf6962b0cbc31f86e90cc12b1e10f8e6907ae0e74732806b05ad097e1708ddb04bd04460878111014128865208a1302d22882552c30906020502528c3e108ae37a251ac0a30752028250cca19154a28d250cca1914a205c45634a1982ea05e450c4add85860eca069c029046e0c947a18cef01a512360b68084822f107422f8dbe81af123408b80d6956719043304a7187420e6c33f4a37809e11dc2064a3188b22fba4edc4651745250e23c8cba8f3302c416c476d815e3cd23abc459030e33a239ac5930b4e250a387c01d156510ee29d80231c36125c21d8e0a8697108c1a545d788be387228dc27b0ad9134674f808e88db10746af41ff81861872000c78700021e120a5c41501b9032e22d8d7a81930b3c143400789a206d429b8461003211b4624815f000e032c0648c550e121c3c3858bbd0eae3cc439a87870296) (q (ReplayFast.packedGroup 6 0x46193804d01ea0c141e8821b043e257c193804d01ea0c141e88209043624f42458587064e013407a830507a2086c1c8894701a6013419380f5060a0f4410d82090422087c771850900223bb4125401181a6013419380f5060a0f4410d82090422087c771850903d60f4c11e82f30c4e19340088d290fa1004627586bb02a20554006801108961114050808d12ce25ac2d18edd0e220c7c3ec86ff0382104450542db95be3bb40a8815505b60034222808c8b0f0c9c02680f5060a0f4410d8ee312b20c9c02680f5060a0f44108821f1dc6142410d895709160c9c02680f5060a0f4c35d83d1042208240698ee309da161c4cc89b3072205141af866d067a2b9c3b08eed0fea0bcc31385a88b0f122c2768327009a03d418283d30d760f4410480d31dc618a42c3831f0f5e168c2cc87fd0b521fc441ec7dd0cad1ff67718327117226bc4d8864d12e20bca3d7c21b0d7613b43148edb0fb61e0c4a685a986be3ba22c3c99113360e440a2835f0cda26b4774448b864e013407a830507a2084410d8ee3124a0c9c02680f5060a0f44108821f0b0e1a0424585a907a61aec10d80d30fee249c49684e90ca61f6c3c189210cda1a12388c6530a7f1ebc29f4587891616a402680f501a60c9c18283d1043608241e98211043e3b8c49786db124e1ff42c3448b8b520c9c02680f5060a0f4c1e88211043608f40698ee30c8630cc37282f301f204d475f871112ea0bc4064884f107a24bc48f89311252122c495484f8b8615a4045884f16c2390c4ef8b5112391c4612982f08b53162c75f85a9064e013407a830507a2084410d87108b530c9c02680f5060a0f44108864d05e604d42c58ebf0b52258c21b8970909f25dc4b4897f12fa0ae45954845908a005a3fec9250c5a24b21cbc5e7072d161e4908587125a123c498459d8ffa182a247c6c1091d03d607a859c907b16dc75f47f78c5a18cc4c747d7863e39423e9cebb0ff51d4e79a80c28e2324a449685a31235161e49389190a2e24c2247c6530fee33ea203c40713150bc617880ef01f23004663844f08a2399c24744d1805e1342270c15b12da3612208ca5f02fa29ca16dcb2b155605f451c42a382d628e214ccb2b030605bc50f424b82b6254c6c2814515e5077e22084450a59057e3e9815f127e144c49b41d3944e2d520d6cd590519057e28a851712b903d61ce8efe81930e741278efe809b057c07a80ef01f20324026829905460adc771832703a608bc0d6801700c6050c5d783bf01de03e412541ad9072211c0d6862d128a2ddc121884e83a703d407c8299064e074c11b827500de10dc60041d380c63a640a183bf047d06b641e88390782211a0afc0f501f20a640af8ebf02c316dc2de823682bf0324026829902be086c496415f864e050c035892c81eb0c9c0a08327154a0bca064c0c90532084407a81af02be06b422d806b17d1057e19385868193034c19380c901de03d4776820903be02bc0a140c9864e04fc19382f30c9a034c1df82090422074a026c2a301a60c9c0ad80c902be058402682f305b61d4c50c864d077e074e11f8710809b057c064815b0532034c771832701de3bb40ab820903be112c227844509be138405781d3174a25c40268b0f0822341c21a416182be056c14c80d3064e34a410d806b015a04f407781df1dd9057e064815b05320a8c193815f1a52086c03581611b8e04f20afc0c905320a8c0af821f077e086c3e880f901de04d421b824b9dfe092c7b582d68fa3056c3eb83ca8ea70c9c3eb821f027d1c464b28150899b110c227850681930c9c13a87110c9a0bcc2b0815b05323b8c2668ce101920b5c1ce8eff049e30042218cb30a0e14343478ac6899b09d419387110c9a0bcc2b484cd0193034c06444cd81de056c14c80d3064e0b5c1ce8eff12ea133409a84328e230c9c38885c10c863542388c299128a269416b43cb8ea60f2c388817f0fa10f2e3a98a20878309043f4831f0c5a30a21b5c5191d090a6619383c10c9a0bc41e5836b077e3bfc11f829905ad24e6127828687970c9c10d83cb02790f0619383c104360bcc1e78d5d12720efc07780f90b3a0b2c77f824f046e331c4bd8b0e927309d42e2894505ad1f4e4b0895b0a3224e20afc15f0fa628a20afc15f15d205dc56d415f82d6057c58843c1878225e20b0c16116222ba40b18b5a82c3058456d816f163d25e6734839d0b390f0619383c104e6050a1e0c32707820bcc0698d63019235ba0b0c17b02c22bf2266cd2909990a8e2c58ebf0545133650e8157099a112c54f45a98b5225dc422859712e2260a2d4c5a90b2a20e44b8897892f70f842b64969930a26041ae897c8547034c06482a292c7258c2d3859312f1258e4bd85971319077e1cf81de891f123c33f86248e6b0e8477f42db841234d2151c2a305b60b5a151c2a305b6251439a42a385b616744a282a3130d25161ce82511dfd0a8e2ce82db0b160c9c15189450b2e25a2151c2a317bd077e26681de8b3b034c1434587842203d409e42db84e6358c11782d105b60c9c1df8bb512c50b6e06982db05960a1a203c58d0b3a166c4df42db8ab6162c7718327132626744d2840707c239342208447134e26ec09f897105b6161a4ddc55b130d269e2158142934b01ac5d74407933a156c2c58987131226946008063080e10d24c4c55b0b36) (ReplayFast.packedGroup 6 0x161204dc4c908ca01fc29d87ab1c2e17842ef809b0e361472310c7131c5517c63368d528ab3092414c44d78a8e3b1a26ac49b19c2362a1fac45709aa135c68183f50942114c2ac8ce082cb059457b45eb85521e622e9c3c301620b722e1cce10936330c6f945a9957a05b454a436b86d61bd22d0c315132d166667b86248b0f031c26784971a861dbc3ba8bbd0e422f6c706452f88be10746d4452b84820afc3f444f9848e17ac5d044f788ca025c6d78ecc89c31ddc383876f1782364a25bc6bb03c912be00e803d00b6165c78240d384e6034c03c82330c9a31a224cc4790ede30ec1c7448b809210b403b448980562ee2029c053188d11ee01d8465003a108c779444b819e06340168d2080f7108c77c877900f5105e18b8adc88231b7c35941c18cda070205dc20d013a02ea19fc359067d0ef601b856b1e410e3e20a876f0ee61ce43c4853301b5033675480cd1e850dae6a0823a85af11f416b433d8c061efc782433b821a04fa16bc4ff09f2140c38e40a5894213da025c0a300960b5c052823e85e301fc7bf42ef87361b9c1b883d485b70cbc32f42a3865e1ba455941158752045214cc3a91e810a1631a836305c109be3208f02825f0424097426786ea3b0a129c33100d239fc18481e50b160a12127c51907320dac351879d0ffd092e36d837707a508c63218ec0829f053c104c09d03c1047608e8e3083ab0ddc37283d2835b1ea43a7416f8212120c07184b7182e04b20b5c4851b39058e31982e30ea21bf43c987f50932184c34440ad815a2fa20afc2811b2d055627f84a682a313f425340f583662462030c03b00c1018e02081d480c32f0471c40538ec6002c2148409088e174c1fb83f9090a340a028c03b1a5500460b7815100c200441ba8377064e014410d83bb026a08bc118805301ea018c0af40f58a1208c4117864d00ea0fcc25683e509122c3a029c06100a204d4118822f0436004402980f502aa011c03a405380220544028821b06ea0ddc0298b8282bf33bc03a415587e612a20a1c3e507c2110c28584ae827b08c43268b0f1d3a3cac09dc67f196504de1ce82cf07b103ee1c7833a81f33b2434540ef87421b7c1ec40658e4e01945128a1702ba28ca030c0611d1a004403080fb064e03bc09f80f5877604ea077c02901e9018600882eb00c102464f3841680c30c9c030813e80cb019460f8a1080cb05d40b18a0e80c30194008837506ee087c029801100ca018409b837506da292474f80908193009404540c58f8a2792033c0c50eda0302032c21b13450186030821b064e055473f80650279018619380f9043e050c008837501de03e410f806100ce3a3c0aa80c902be248c494892d1ca616845b7415f82f205fc553415585d6004207cc01106ea0ddc02980ee81a709cc06940ef826e019c077852f16d103be033813700220dd4729815504120e7c09b801106da2c8477f8171159203e4077415586ea0db40af899f02a9057e04182eb02d50186033806102bd05ae5648a4f15fd057e5d7816a80c3019c030821b02d50186321806700220c9c75f866102d604fc1de86df00d201840af85c282d7190c00883271d7e19841e383bd027e050c77f826f1add03be077816a82df0044193816e82a30044193815082d724e40b5406780220c9c033816f85d60502033c06f00ce08da028c011064e01420b5ce9d0515057e00882ef01de03e41b683771dfe3cac74e867f196625c209bc327002204dc0a8c21f00a104de008837506ee0db44cf8e9f0a1503d6133823681a700a474c8074819309ec74c8bc480cb019411b405389c2363a028c2eb027d013650a8a231491004606980f5002209241434011864e013407a830507a20844104821b043e0f4c0698ee3091600443248c350db603e40778eed00a22cac064813702be092c7338052826f2b840b7816b167e2f9c51d40c996563bb40ef8bed026e0a6415182da80a30c141e8820904220f4c37286db0d76086c10f81eb0192054400b805104a617c412581ad0a56077c26081370c421a720d6c1351dda06b451884330b8a3ab20d6c1ad03a5092e288847b02bd054640582bf100d032612780171cce205440f8807102e057c3d887d68023122c193804d01ea0c141e882110412086c10f80d31dc61424008864318660bcc776815101920bc4270824a85e3093c178424b84960d7c5738145126a0afc499424b92820afc4a440c9864e013407a830507a2084410f8ee30a12086c0698b2b06be0bc406482530be213844aa89490bce2d0a0a8c327009a03d418283d101a60824108821f1dc61424245821b12a605446c2824a82a30c9c02680f5060a0f44008864305e6086c0a8894684970b6c0a2893c82a303bc07c8327009a03d418283d10436208400b82bf0192252a008c327009a03d418283d10422087c77185090436034c2c3801112a60c9c02680f5060a0f4410d80d312a2122c193804d01ea0c141e8821b01a62504026832701ea0c141e984ef0c661aec3eb87d90fb61ef43c18b37064e013407a830507a61aec1e8821b047a034c2d382bf0c061a144a48611128a15d44a740118b0e0c9c02680f5060a0f4424583d30d76082410d801109de18cc1af866d0b521fc43f587dd0eb607040a8804d064e03d418283d10412086c49d41c18722316a0a8c7d71ca20bd419e81451265))) (q (ReplayFast.packedGroup 6 0x1bfc5c6821913121bfc10788a30c6a2e340b788c70fd612c42db858b0b6221ac46788d10622090c2a8873d0c021efa0b7c6ff1266235c4a988cb041623244bf83eb119e0ccc31f840110d63c0c188882d00ae05ba10fc1bd15ad083e6ae8988828b1bfc5c68145041e086636688cc841f1bfc0a2899d028a1bfc49b820b1192113c22188430a1a13bc4c788431192003c00a882d02021bd20a2c937089e110c1df820b043208842868863028a24cc411414587760d3c10c80150416087c110820f065e004c4a9811f061608f4189880f1aba0512189c4511c32361a0a2c015001e0404227815306262164415883f114e0514070871a8627005400781010886023422781530fa21c442d484ef1062217418981070e3a0e443a445a98b52051440247d1908e20dc41283910626041c3a487d090c7086400a800f043e04042218221011a113c10781530a660f2c4cd43bf926e24cc22783e508920f8c1df830707420e7c1cd813b0776240c46288630a5a190c26288b311f20d6465343bf877e24dc19783d308a2256c4a48936877f2e34499899f077e24dc1978ce71bee10424cfc6cd1205267610b8810926f24dc3648b8c9337266c10c82211005266e0078013002a212c10a8eb8926f2e3437f88d3133624fa499cb8d126624da4cdc221103d265e191839b06da0f5209ec36d027904ee228844f073604ea3d9c3e107ca1eca4c8c3e3152125f611083d8926f1afc35e8912926725fc5c6800f126624dc105897d1aba265c58a890907d6264447249978d7a2e324c8c4b1047125f635e88ec926f1af4362890092671bfc5c686bd11a91bfe5c686ff0d3e24da37fc3af171a24c44cb8917171a0f9c1f283e312fa0ccc31f8ba710f6302c4878991062e0b2412188c30b2e254c781838711ee20d408486ff0e76098449985b70fd525f64cb897f171a24244c8820b11da18dc1f588e50fd612c42c585b110f6243c18b82c904df090c2a8873c84170f8400783e5002a09bc3208ab304160ca44be498591ce242c1f588ee84170f841f284ff1309078e1d6820b03c51ad61d686b493330fac47d49978d9e2e32072c8a901ca23a2388c711114e037c41849938c7a253a4c8c6cf0daa24024c7c21d10212636323898b87c20f94253498992622e324c3c3e707c23c424a4c00f129208ea497c6d5125d254e1f283e312a5261632084a69307003c1998d5d046526061f383e10ada16e4793497f87c22d9a4bec0ff095925ee366884a92f3003c3228ce892ef0ddc5ee497588a211241ce8f3e92e311441b8496d828a07b456b496b86463c9a4b4c3230465259e228828892cb159c60546cb90a62144365884a92c7148c3aa4961801e08ea48dc98912350bb61f383e1001e15b4176823292bf0b3c144495d88a231e22c3c3e1001e004c1f18f370b0d256e1b6828a84c70f841f1843284bb098c17b825c880323545c683e507c624c45d386cd0d7a234446688d70802254c4654933926623920a8c64702a125661e9837186e20a2a4aac95510f5255e2288f4d07a60e6c14649558d9221e24a9c51f09792546486859b1209253e3398cb2850b0c3c142494d89d2212a4a5c3e107c601b421a4949866608ca4a3c89d0d92227a4a2c8e30b4e21b24a0c451089e0cbc53883d4927f24ec47f86c9120124f642986c910a124ee36686d1122524e646e86cd11c924d649a86c70da6245249bc6c70d9e245a49ac8d70d7e234a499c057106924c649888d50d92234a498c6d30d9e244a497c6d311fd24b640f86c91041109601e8424925730f440e468d86561a32494cbc10ef23e32492c5930b2e21e2491c24d0b11248640e85e31045247e45183591169247627f80f70951246e43a85a7120d246648c835306aa223a48cc88306ba235245cc4510515213e427887f11620d74450484f86ae22041b388c286af0d5c1ac888e8fff110c00780928ffb34645e347f5882a00841f78c4f0ede0af471147f1882a00845fe8dfc8fd70f8c1f084308f4b0f841f1858781222a8a1a8c8d511620d44461416782ce008c2c3471987c2003c1f28015026a356a2efc021051e34cc0434027804e02d40c6808a894304241908c370cad119e1818c528763134c1f084a10936177a04bc467008206ec04b8719076103f628280fd0a15197e18082f31d2515663d2865f02ee05ec0b98a16884f109c257441f94ba107c531440988521022198c3310ab11f5e3ed87830fc21ea435d859b0d0a18442ae47d181c61c722d1c6310b463b743f087db0f521e0c2ae86111dbd1f1661787288f630e7416787ae81f313b407c87928f5f086c65747a58f4a197c508818114651eae17f83010606351213bc277005201e419382328cbf1eac558865f14811eae3d28a2c8cb30c8461b86588f3b0dbc6f6479998260ed232cc62d0cb11c9608487248f2718a436586568d1b0e7416583d885c318d41708ddb0d191d8e1238d8286eb0dd461247618dd23c0a0d6c2e1035a2ea23a8c6cf05920eca3a7c59b03c91ca61c483b2896f169c0f2432d865a32bc1ec834f096d1c9e12182608c1f0c8436081091daa1c8c3948c070fca12d430786568b532a5c0b28a24809b01340b285a88e3b0c4c768471b89de2a5a388c0e501c220aa37ac0e115791a7610d8bca84a317bc12885f48cbf05d40bd8a128bbf1374669451d998e) (q (ReplayFast.packedGroup 6 0x207c404880d06ce07942c58593125501be41080bd00de0f9c1f1824d05c20a140b785ed0dd90a1605e86bb07ce0f9440088111036207418c863117521eec3c087a90dfa1f6c3f982851ace203440f86430c4a20243338ede85c301bc124843b05c20bde79a8f1885c301bc410824907ce0f8c170424d904201bc124843b07ce004c22483e3049a0cc40508f1905c3206c17b82e10b090bde31885db017a11440078013089200542f7881d0dbe1b842c68ba9103e3ae43df878105ee1f6c3c9424d849a0b8613d8410849b09340078ebf0475093641080bd00de0f9c1f186ed0bda09342c58437080d093641080bd0dda0f9c03783e30bda152a0e9c9510b1a164c48340a38a32074a037c44908a201bc2fa81ef1042208c405881d0d7a30e43fd87c10fba3b1440d8073103e164c6c6822f101901ce2dc84b080df01bc1d0852b0d62028c36e882100e62042051c06f07ce0f941d0852b0d56189435788210a5a202a037c821017a01bc37086df017a1aec22480130146113c1f0800f002a202c75c881f0c5209340f782e1103a179412385930ca61f643ed87bd0f063b142ba85771036184423f88130b762a2c5b8838f07da1a12126c45107ce11241f185f3049a16142da83b788fe204a170c629017a1aec691880f03de20742c986530fb21d6c170880883df0f9c1f1892280df208405e843b08a2003c0098449002a204440582c1076e01bc039816f0dba17cc40e8eb90bca14dc5a3407390160b041c480bd0d7611441f3844907c6207c314831b00e617cc12685850b1616d42d786550f961272039c31b0c5202f435d8d23101e0d543b583b310361da478787dd103a164c32a406f87c2204405e83e7001e0f9400985110d5a1aa4312852d0dba148c28f881f100a205c0378411063607bc08580731026200c48e85a50f2a20521dbc43b101620441608821017a0f9c1f283b70d5a1aa4312852d0a8a2c2a296c811058202f421d844f0886003c00980150de63ae40b78641103a141440a85e509d22d0a1dbc80b10220b041c480bd0892004c21d8451089e110c00780150a5a0edc3798eb902de17cc40e8d230bca203c5a383550a6a2cac1898b42876f02f435d86dd103e18a418d83b7107a1da2296c43b161501be1f08013002a0f8c21884330a5a0a0c03785230a3e047a2d4c24d0b6a1612296c3e107c61bcc2de84308237113c1f2844907c612f4260811b0a590b9618a82e51d0516761f283e3023613122aec3210cad152e29586bb1042207440f881b102218a418d85510caa398c2ae452b8dfe02f446a44d7817a24cc48b443780de10da258c3e707c218fc2b6446b8c321aca21dc43b08d60a04208449d8b1602f435d83e707c616fc2c485db0c1511ae3d2827308770adc40388210876100640f8d090b4e1f6462b840104c201542084401817a1aec1f383e305f209041218401101620744118bad0bb6372a21dc2b70b0e097612e841187c20f8c2198e45102509762c58807001e004c02a80750b6e16c440d881d0c62374c12e440187ce0f8c1208243101617b440e4359817a1aec47188b7114a0d642d04261863e09821f5c7e5183a0dd21dfc36306aa22821ddc8c1093a22ba1c8c31707221da41ba83bb118209861308c271a110dd618b837487770c5c17c82430ea20d5445f43918fba1cfc6848261048624321bac38706aa1d421afc58b017a1aec1f383e3175a176c2ce86a086bb0e1c1aa83b2828b169c0a243338832341209dc3a102750ca631f89808627068c26b414f840a053a188c5a70a5502ee16780ba84970e8412541d586520752186c02107e107061af81c081df0cbc07742e186ba3022136c02d1e71099e1d08c04817b1a0405e403f882a00fa04cc0190131097e235826c82eb05d421d40e78036039a11ac0491ecd082e05e86ff11aa082c167882084172e3405e890112761144007844907c617cc5d3823702df0f9c1f185b2817b2e3436480bc828b0f9c1f1858b124a161448640bd92ce02f40b78145059e207a0a2c0bd171a051410580550ea624b2105c0bd02de2e34499820b074205141ec8323115e18d41f183e70bda243419589550486249418683d7069e097a105c6c9122906b610c897e817b0584105816f065e0514499897f07ce0f8c05e894107aa0c141d0839b12ea32cc6ae88b3118a1624313863f06b2261425881ac817b05bc1978145126611441a780bd0fd612c42d885b71aba19843138619035a0e840778c83082106b643e8911121622cc18881ac817b0584105816f126625fc05e8b15130902f60b0816f074202f43ff8def129102f60a2816f02c20d3c19780ef12fe0c4c11a820b017a260c10c40bd828a05bc1978161041625fc2278443002611241f18137017a029c35b85230d6a34042a58619174e143416d82670b160ccc1ba83eb110a225c43682e1114908d6007801300ee1d846ae863f04690dd644d887511160b84455433390de226444388a705c30c441704313841625fc19982d10433206c40983eb102905865c68933133e05841f283e70c82083e60588b882c32e340b08939028a05bc1978933133e0e841ea844f0886141410783331d52252431f844f07ce0f9400a8c0b06ea055c3ff806512f5083e4bf8b8d0d9a26644744161971a003c107821902c2306210cc6cd1151083e16f894882df) (ReplayFast.packedGroup 6 0x1b4c46382d104420cac3e141ad835a239c36e80bd132623920d6c44908a204dc0b7869f0bde23842f18b8a826f21b40d688e3026e239405e86bb0dd21b7446388e7062e0b241c6825101e623842f1859704861f4c6e54251835a238c09b88e5017a1ba446386dd11ce0e34334886d05920c5c35d82510ea21d9462b8c390d42225c2f1835f11c1094609b88e5035a238c05e86e9118e0d944424137835a238c03784510dc62e344c988e70d8e231c110832f026e0bbc14641ad90da01bc0078651035a171c46f825111ca09745c686d30d7e231c4738221074225dc11c425d8d761b6476e88e701e61f6412e88e084a3237c2d380bd0d92094437088c70b462212128c8e701e6094447085e3173506b60d68b8d017a1afc47288e7054319144a741ad90da1aec0d688c70dce1b8447288e70c52342433487d90fb6315c3c18c390542225a165c3990a321a8a150c39d00de0b3c472868700de08840078013069e1ebc03b8752835b1aec436831f0b4e0f9c1f282c9035a239432286d911ce0e340ea87e5183a0ecc312868f069e1914150888506a622da133c3611109075632a862d02a223620d6c3af0d7619443408d090dda1f9460e8375116e19ec18c88a506c612da0aac3e107ca192c0aa408d8b160f9c1f1864506620b2a037c1ad171a0234037881103aa1b4c4c9881e84970f9c1f185a883ab06b45c6808d10221b1c41141ad835a01bc1f383e50d761b8c36c81d504ce0f3c18d83510c920f4c2088823071a10041d986250cf2092a208c56f124a08bc0e944018eca315c3b487dd03aa0e341e7831b04ce1aec32a860d0bc61a821a8c1ad00de1b6441181d506a220340ea838d079e0c6c13386bb0b2610444ca43cf835a01bc371881e84cf06b403786e304ce207a1b8c6490c49099e1b88267103a0f3c20081d5035a01bc36c8823101a201c1c68dcd08230d844044401879e075435d85af101a206c40483610e9d0f4e1a881d4879f06b403786d903aa19241f383e50c4a19e41c386670d760f8c1e787d918ae208c1cb86a11a96202a1e7c06f0c920f9c1f286250d1e075418d86bb07c219543168be51029099e0d6806f0db2099a1b8c1ad00de1b642c5826781e620720d6c00f0026005475c81ad04ce2e3216ecb8d0d1e32ca133c06f04ce1a3c34a8cb284cf023413382dd04ea09cc3d24267811a099c408432985420a2a133c371171a01bc1f383e506a21a4419486490542099a194c371001e0f3c194823a879f02345c6806f001e1bc44a7864504750ede462835311210e1e1c6838711890dce49788cd0da2234a1b8c1ad10310d46163880884cf2cac125c80906a6203a111c3e707ca1a441db41d5811a20420d6c08d0daa2042051c00f002a211c08083ca8143003c00a8ce2811b099c050806f001e004c00a881506e207ac1e783511dc630d4191824b10020364411808d03aa0f4c40f86e71d7206b4307811b102d0236133806f06a20c8c1258823186a0f3c05088151dc60dc41b988030886003c046844f07ca11241f18307073e0e947ab8223100a131427e80a3102d0d461e7806f014220543238267001e004c00a898b09fa3ae41a8840105fe255a1a8c015001e004c03780a1102a191c1b8898b09fa3ae4272880d03d61aec36d8823035a14fc1a84401879e01bc05088150c8e099c5c683d3065e253c40f86c110450f3e4b8806e86e301bc05088150c8e0dcc40182670886003c046845106e20f9c1f283b707ad099e221800f06e60234050806f07ce0f9413383cf078a20544018647076f189422780150cf21a3c0ab8a1c84cf01bc1db8647129e099a1dfc6c50d7e23fa0a8c3e107ca05421dbc0a110290dce03780a107c20f9440a86470a06129a1a8c06f171a3a0c372881e81cb039442542cb87ce0f941a8891b01e6191460642198d7e1b4448140f387ce0f8c1288580814301bc1f3800f07ca004c00a8219171a0b2c33980a11d721b44312863d103d028603782cb01e620145f9881702160e8410c8deb0a2219cc050825507ce0f9431286450c7a246c6bb881e85970864133cb8d00de208c35f8bd3103d0866050825500de0f9c00783e50026005436d86e70dca208c75c881f0b4e18b40d6848f101e19e44bc8624835b0dcc1df40a1892201bc1f383e1001e004c00a8807035a099c0f78823103a248410c86bb0dce1b9475c881f0c5a164c32987d90f7a315c050881b0c8a0b2c2dd856c859701bc00a800f00261b9c1db8eb8814307bc40e806f04ce208c009844909f2163c40582f905960e746b286a506e6028210cc06f171a25fc35f881f181e16f42dc8218835b201c24884510892100412881ad0bdd10064ba8401065601bc22886db12b1100622883e708920f8c16585f3187a06b62d785b503590fb67568b4886e71444289859d102d01be03783ec84bb1ef42f1859080df0dcc75f840100de097441043ed88020fb2203c3e107ca193c253437386e610060378807058a20221b9c37307db01bc403840110410b9631782e486a3249443b85a712190a161428350828b05144928876877f145c402425188a2003c0098449002a0f8c128851d0bdd0dce037858700de003c11c80130b6e01d42084331987a074a18cc3e707ca0dca170c88306c621fa142c3bf123d09360b38af680df208405e86bb07ce0f8c0378073045e))))) (q (q (q (ReplayFast.packedGroup 6 0x2274449886707d634220a1c0bd06321a9c0f7814305820afc435414387c60f9c05e83190d4e16042c58589047a07bc33d86670d76050c469826b10d5050e05e86bb0286230443c8317057622320a1c62906361f1432a40fb87ce0f8c48988b1063203ec295893111aa1a9c18d8143069e05bc2f681ef113e21ec1608729185e3b5a0a1c14302df19341f383e10ada08bc2e24143863214ac35388d50cf6230c1f383e30bda07bc44f82c105aa246459540fb863219ec461864d00d2244c2d283e707c20f8c07d822f0ada223c43d85c506b60b142f68853113e3a041e088ec81f70c8c1d083190cf6230c333891300de0f9c1f1816f171a050c49f85ed0442251c1ec82d110f603ec3af873f062105be03486e1028b11fc4804143864601bc5c6893f04420f541ec82d10b8a0bb209bcc2310f5044e3258142811b01dc7214073932201a609b88dd00d2231c36a8b8d00e61bbc378863d07ce0f9434886250cf222dc1988b5880e7044c034813711ba231c36a8b8d011a1bcc47283e707c20f940a280730c7e15b44368c0b0b1616ac18b88b711c20d741218ebb0ed10516089808d00d204dc46e88c70daa2e3437988e507ce003c1f283e311be18c40a2886d062e05bc47085ed112e0e243b588b71816190c11c416f91be21b42cf826e828b02340898069026e237446386d5171a1bcc037816f11c2163459d82cd112e3b142f287bd0f92182a089c08d00d204dc46e88c70daa2e3437983e707ca0adc16482c110da225c0b780730756238446f858d1e6a359435386250cba2e22046c069118e04dc46e86d5171a1b5c471894f0c8a192404688df114a36343ed874b0c722212034c13711ba01a408988e7028a06b444b82bd110906b603480f9026e23743628b8d049e1b9447181d503820cac14681ac849f01bc221800f06f20f1c124c09300cd07060ea8069026e23743628b8d0dca03e403783e7001e0f940098248828b01a4473813711ba1b145c686e501f201bc1f3800f07ca004c0a281d5038209264a286911e6a1ec40d68077079a030a0eac3e707c6176c2f18bad11c107063628b8d0dca238c146832b07ce0f9434881ad873a238c03787b107a220bc10683210cb6216c3ec851718ae38420a2c8e7089203e422888970bea179c5a640f981f201ba089c6db129e2e3431e86d111c501a6037806901f30b3c4b3406981f2239405e81ad07ca0f8c03486ad097901a647280bd035a01a444b86df11c60f8c1f385ed11c2164c17b82490b8a0fb2034c0f911ca02f40d686df11c618a41d086bb00de1144224829100d21ebc417855d0fb21d6c0e083d106020cac089814510da171447085f3057e0bba0e0c06f089e003c0098015041a085442d884502a607045d988b682270f9c1f283e306060c0426286ad0b1101a647280bd035a1b7c4718629026e1aec46e834f078e01a4417855d0fb61e0c0ea406981f2239405e81ad0dbe238c1d0811300d200444a2832d114903e60d680f911c20f8c1f385ed12cd03e647280bd035a1b7c09b88dd11b6238c314844908860e8435d806f089e003c00980150b26194c3ed878301f20b44195824f041a0854294885b0a16211428a84ed16fd093e47280bd0d760f441a781d5963614ec345406980de0b44034821b0ea503e647280bd035a1b7c47185930ade04dc46e88db00de171407c851510b60834087c537163103e62b788e5017a06b436f85c510da238c31486bb026e23742c986530fb61e0c3ec8c0711b61124037844f170a14a4354820d01f220bc58c81090a7612d4309868481f3239405e81ad0dbe238c18f86290d76164c32987db0f061f643ad813711ba003c0098015021e004445281d50cda22dc3ce884506d203e20eac8a50362239405e81ad0dbe238c31486bb026e23740078013002a07543ce884509da0da434441d5914a02f435d88b706b211a408c833e835b04dc47388dd0236236c289844f0892149c5c34137826e06b4471825111ce1afc5c681d506360c8418a88c7105e229437387b30022239446c8113021e236c127885a83ab238c47386bf171a0a3403781d5118e0b4411086e70656239431486690caa1f643ed8c570f0630e444b839d07a20d3c34341d591c6239c35f8b8d051a0ebc37681d50fca307412e8331116e19e413388a506a30f9c1f2837086630d4c442425d871a1afc19883b284a304dc0d688e3051a094435d86d90dc223944638629063619543f28c1d04ba01bc15b82cd110a225c1b28728851b0f9c1f1858b0b2630f4470425d826e06b447182510dc2231c037845107ce11241f1825d00d20a3461e8bf111c209242c985f3112e0b04177c5e516950a3612e8137035a238c12886d911ca1b84463862906361aec2c586550fb61f9460e878300de01a41f1888506ca0b1c1da868b166a278c3878e0684bb06b4471813704a21b84463831b0db2239431486bb051a2364177858b0caa1f843e6825d035a238c09b82510db2239431486e1118e0c6c35d858b0caa1f9460e83e707ca192c60588b706ba0cc6163888485df239431483e707c20f8c61e88e10b2619543f087a905de2fd446f42ef87c60f9c61e8ba911c10a3641788c711ca1aec4718ed90fc21f6c3e6874b187e229411788df04ba166c5c4425d87ce0f8c2c585bf0bda07bc44b85db0582182a128c06f171a) (ReplayFast.packedGroup 6 0x3c00a81030c86046c09d83d105a2354209ec3e707c6074c61e891a826f2c6c0928ac2825f23341648872809b015c09b8151009a0514037826300da003c31e823702370f9c1f085b70ad9013608d804d00de085402b806d05a21d4a08dcf27035a0d42039c96907a101ae4eb89ff13ba05244e5404d82a204dc037845100e605144af804d088601bc65a8066809b015c03783e107c634740a8805707c2003c1f28015009a133432381e300d612b407f83510d1e3572035c04d02a21334323813702c60b72026c151026e015c03581e7009901ae037844f002a055c0a98679041a04f40a2404d80ae04dc0a881eb00de31940358719009901ae037806b00da01544128839063a212c42a898d0236211c4248513021204bc60b8bb682a307bc7c18057026e07bc0f98219002a078c0078151020230d422180930c92113c49a8b8d02de0bcc19283510cf21a3c0ab80a30796215441d81c110a221041a986c282df07bc00a81f300ae078c0078151020230d409b893502de2e3210cc1ef002a07cc02b81e3001e05440808c350886024c324813704322e346aa8934843300540f1800f02a2040461a864907ce0f941f186e311a6086446584c10d220c0c1794219905a042442186bb1192038461681eb044507ce0f786490a020dec228832883df015c1f083e3086601bc02b806d1e4d079e03783e107c602e4219413d8c7a32ca09bc13d0ce60d4402b800f026e16ec11d41378ce604da0f2c26300ad078e03781d587c20f8c0358432827b19cc02b806f129604de4bc8cb2822721cc438851510ad029e46a82c910f5023604688d5026e228a046c08d11620d84447408d86ca0b82039c63d07ce0f940d6862480af03ec0344011814e023403783e707c603cc008807300ae171408986ed0dd604f42c4897512d626a20e0c8390592210a0d6c45119ed044e22881130c8a0f9c1f2859880af01cc03483e304f6390a008c2b7014e1aec089808d07ce0f941f181c103aa06b432689870b161714312866700221bb416a8679175a176c02b831f03c630743a287e903ca0be446b8891076e105a0f2c31f0fd20be47b04057922a234c44688c1070e0d4c3508c59082d004608981d5035a0adc1f3808d014e07044c385c50b161aec034806f08a2003c009844907c60b3c2fa8589061208f4008807703ca245444e88330bce015c20a89f483cb0c7c3f4874503c71f9432d41d5811a044c05381c100d201bc22883e707ca1124793887910fa19344c385c50c4a075437682cf0bea219c2f38b8a83ab199c35d867910d20754373847f10e507561c98865056e0f9c1f182d510d62eb418d83530bb63b2c1d941c180de0f9c1f082d10dda191413a856c835b003c12a8232827b0c0418289a881e7029c089808d00d204f41a786bb035a159c0798b890b4a165448641ad88a20f9c1f0844907c615b4117858b04f616bc2f781c103ca24540d6890c8383112422885ef07c622cc45681ad8bc62df420c8a06827b029c04681ad0dda044c0098015027a3c9a0d6c0a702df0f9c1f28690814f044c046806f07ce0f840098449171a135c322893502c608840b782d10d1a0cac4be839f014e146c061416f811a044c26b864507ce0f842b68b8d02c601bc49a822109ae114422483e302de0f5c16785f5068e2bea0b7c3771e4d044e089806882c70efc10c8914828b0dcc3788b8c8287245c47b851910c10236034808d02270f8c5488e4304f6171a07dc3e107c63922072c06f12fa14aa046c2a100d20f9c1f2808d05be039407d811302860514475864b181605541bf414580d21694034808d01ca03ec4988113069e07920a1c113069e01a404680e501f624c40a2814302c6234a0a1c08d00d2039407d8113028a0d3c498816f0286058e2d28e830b421f6c24b87830d15050e187863b069e058c41981430ed21d9c3a6878305c6125c345414380de050c1d9889d0716217c29181e682c70c3c31d82df00de30fc071874b02c61e641dd876709de07cc0a1885110be2274291814e82df01a404680e501f6044c49882b705920b1c446834f00de16942d080d901c62194414821d04a505161a7893100de244c46a85a50b4203640718835043a051415b82c904a621ea0a2c31511aa0d3c16f89950716218479181e282870b04394411380d2023407280fb02262d6409bc2df06ce0b82089c93100de244c46a888f063616941638361096e2654595887b07120b3444f40fb80de0e8437080bd1226169418a80fb1186044c6568357026d044e1a785a50f9d03ee37080bd07ce0f9433d8c0b0eaa258c33b864b0a22218447b8e4111d903960348145127e2e34379808d00d2044c47f85a501ca22241b38b5881cb36343ed874b062a18d416f834f05c603941b785f11179039606c80fb01c9044e23f806881f7113c089408d80d203ec05e81430dc2023423f88a8811b03ec05e814306321a9c326806907ce0f84007801307c608bc2b68afb06120044046414381f606b445183190cf622d40b78919028506b607d81ad063219ec0b7814306ca0d5444041ad81f606b443f836516b106b607d80690382228c45781ad0b4a2e220d6c069115e16941f383e5035a19b44b288a0835b0d3c05e86bb035907061a7814302dd06b6314831b1a9e19520a1c0bd06321a9c0f783e307ce17b433d8143112a)) (q (ReplayFast.packedGroup 6 0x24c06f887910e2019c4134093809a019429586bb0126234a06fc2c90721029e032804d11aa21ec47b890f014e20d4429824303f21c9205ec073009a019429586ed0b6e015a05dc2c91191028610b8548811b0f9c02680650a5601cc02b85b70dda0f94046864d041d0236026805700ca14ac03985b70de61bb40f185ad0b760cdc05080bd017602345ac40bd809a0194295807300ae16ec2db86f30dda078c4a9833701420e9c00a800f0206162c1f0801307c615042918433023e0154185823d035a23b4475886f110e0b1413040bb874e19ec026895300ca01bc22884490d7217cc05d814f070902ee02b81e30026005408f8e3481430274026806506fa2d6204ec065009a0a12049c62911961284416407387c20f8c218805680cf18a42504065809a0194049864b00ce01cc4b04093809a01940338073012602f402b809d0dd6104c248844f08860f9c1f083e51816129c256850b0352069c0ad8f0b109e28fa04ec06700ca01340378451089e110c1f083e50c820cbc09d84a7095a142c0d4821512be0f42049c06700ca0134007809312261904197805717c6198c0398e3681270134032806712021944008893f171a1bac03988b1062a18bc328806f07ce0f841f283e30862078c219858b106a01540368d8d10f61f843f187410df619d4430809311ee128406c84ad0c9617042f68311113d024e1f283e30a4a12f2039c44f08863a04285840680cf0194151801107c20f8c037843300da01540f1804d001e019c26b8073122a21e4419831d012602840aa823881270a8c04989130d7601bc110800f07ca0f8c2038541097a23d4084812d0e46315c61c82cb113a217c167809d03c209e4060409387c20f9406c84ad0952193c27f88af01be2142039c04d00ca0a8c008806f03c60f841f184310b16019c26b86bb086601b402a80730c52194c3ec87e318ae1bec04980a1009a0194151801103c60f841f184310b16019c03984d70d7618a432987db0f06193c20384e509ae1aec65986670d0902861f0800f07ca005407f84ad0c9608e2049c4d70d7601bc11083e11d0213fc254854901b2144404982f506420c54351896e81270b94459882b0d460bec0964073809a0194151801103c60f8403384d70d7601cc74084ff116212a406c82e480e7013403282a3002201bc0f183e107c6019c26b86bb086601b443d8ed70fb2315c41a89170442113c00a885300e6055c4618cfb0cde25b4288839710c2082444f4073809a0194151801100de078c1f083e30862162c03384d70d7610cc036887b1dae1f843a088350642015400783e5002a0e6c03980930b5a192c48784ad0e4e028407f82b706da26a2049c87b0b160f9c1f185c112122eb42c4862b113e08f415f8c2a80e701bc11084510886003c22485f5059e0922033c06f04420a8c3708b8d017a153c2a6883509fe148c49e886103da2c6a032c04d00de019c1d080650b1601cc07c809304421b844be83d7171a02f4191832b12aa0d3c4898c231161024e026809301c2028e026844f088614145c1409388a231e407c806f042a024a039c067009a01bc228895f0dbe02f4476832f074201bc0778c3301ca1a7410a85cd02a2028a032c06f08a2257c03280730127019c1d083d106460cac793406580ca11440078015012631e4082409385d601960398067074201342278443001e005405d86e1017a23b407188b1132e37bc0ab850d0126019442940e38dc202f4332804d00de0f841f180111226254c0f188f7086a252c41a810900aa21ec07185a70cb102ee4ae804d017603860b088ed10a613ac48040bb80ce01cc07086df01e6104c026844f0886141405d8101027a2e42080c4430ab6311465a8a5281770404033807301c21b7c079804d089e110c282806f08a2112400a8163196a01940a982ed049601b405d85f282c7019c03980e10dbe013422784430a0a058a080c06700e603841e286df009a113c22185050202058408d4163827a1ffc50c416192e62534423411b97222d042fe8b9282030f9c1f18581089e110c28288ed10a62404489890f09d6164c5c840e1874201345c6893f01de0b6c105846a80e70134037844f0886003c00a822104360854282810100e60f1c05e88ed014720d4429890101c2154a039c06f042a113c00a820d02a6003c10d8101009a110c110850503d6019c1d780730022046c1e580a30d96266c65c8853104a21443fb84e9171a041c76c81630fae261c426407380de08542278015041a054c5d9800f0436040411086df04620584039411b80de0f841f180b3086901ce227801502a6110c28288ed10a6230c4808861186222c2033c04d09ae046c374801100de088407c875300da019c0b781e3001e259c1ce81c103a607540d681ab00e50756443886f058a2cea0e9c00f002a040c0a88cc0838301342278443001e0054080850d108e06b61c08ac282df046c037804d09ae1ba400881e30442113c221800f002a056c080850d02de0f143ff855882df110c0ad811b00de088400782488237015c03781d50235058e4288825108e38cc41f411b809a135c08d86ea828b0c0c668411b809a135c1f083e302361974218411b809a098c037806d028a003c08d8238828b01bc228844f001e00543218cb30cfe0db41188101042a05120a8c00f002a32220a2c32f00de) (q (ReplayFast.packedGroup 6 0x2e0c723845f0253038c6d440e9882a10744f640cf99462a0202fc05f01d1024e020809313de2bbc20e852f1b5634443c481b116da1c1426f846d1b822ae2049c53b008210542eb8e07012634fc68887870f0a06c40db81b90ee22f043bc8bc71cbe091c0a789d913a6370c50140118326055c0088a5714b2180c6f38a3c8023064c0ab8b1b07be29645298a0d148a14ec20a85d70022052450d8a55025228ac01989c7019e07641748cef002d055e58d815708b22e0c0e08b9b151201040b08603160a2d2430e80b5196a28140c6852f159e1e24382846c838310bc6f381fe837f117c6d487890e0a281c5468b07007a11b427b8d1115a206c46e18b9882af055c0df83df163605640e08b6b002229ea0e0c45f07be10542eb8e070f0a2f043bc8a8100fe01040a484f71a222f1c2878b0103622b2c2f48d791b8106fe0ab8b1b171e2a0c3cf8b6882af055c5c18b1b02b206d45b38e070f0a2f040df80b517d2111c3fe8a80837f175c20a853b1502180c69f814915c6333c55641b58a76272c4f68d3f082a175c0d8806b1b8627420acc1591519055e2888b1b083a00f45c1853b0a5e04a43c4870508da055c53d41a9803a318a0c9cc7714b20a9c3018a3c8253036c3c487050f0a1de43c38771082a00740b18e8b07e2125409441238a6e10540c98d6103ea048c65f878f1915069e79a8a888203175408041938046010420a8d5f024a1c0c3808d2b1cee1dc43cd8e2082df0a9c79a4163807a107422f801d01b6024c63687870f0a04943b887791d160fc420186370f21032605a80c882c314ec0a48a43164e1e9c27840c9832603220abc14909ee06c40ab4159808214ec5b984150bae34fc688814915a206c45cc8dc3160d055e55b8aed1b862daa0aacd0302a904165c7810515fd05565f084a51a2d054e68989ca82a3272c1538a0680a331340fa8050829f00746368e8b0e8e3a12046c7890e0a10541f4803d003a355c0464143824a31b2088c02501520442094c415007a31b4782805b0252154412187bf0c061cf209ec08118e504ee23c80fe822b114c6378d6d0a6103460688c10822711e4089400f801e045208ec00f023904be007833a821b003c086412d801e3002089c00f194904160078bd68207003c1034101801e37a207fc00f09b903f60078454802f003c00b40fb8ad23da2004c5fb001103b6013800f004a34a4268808f05d2111c1448d3d0746186430f8cef19da03b469c856c81f32eec30b40f39b5e3be2077c5d504bd03963418539199a3972071c785178232c2033c1bd00cd03861d48c430569035633e828a814b003c685845708fa0fe41fb856305ae029426a40bd8d5a027205dc4391cf1028e3c287890ef21c1451a8f04814314d400f409d807a2f043bc8e391dca3c1204dc58d1e09023600e841d00aa1e1c3c287710ef20fc456a8f0480e7134c6e4406f8ad2128c1b5406d8df604aa034cca303fd019612b833c80af133c56b404d93d202bc53a40158c963352009c00f07560352008c1bb0135003e4bf806f001e07940368056801f0194026852b001e1bbc02b801500e6004432e8443089e0f8c131876d19661aa4009850516f22e0c5c38a8100cf14d469f401387ce0134032852b00e6004432e83e5001e1bbc605844308a2113c1f08449094e12b407e84fb013a2d62007c08d07c2003c00983e300ce01a403b8e4480cf0f8c5bc8533002a098c3b68d3f15010056039804d00ca14ac008865d0886114422783e707c20f94224801501421bbc60580a300ce21ec434886f06aa129c25684fb16b1028e05e80a3014201944668515170d019e05e80a30142015c209801500e60134032852b00221974221844f07c20f9403382c3017604bc62784a7095a145428581a714a9019e18b80bd02160f9c02680650a5601cc008865d07ca02843778c0b00ae16c435d8cb30cce038c072835500ce0d743188ece80cf0e2c033804d00ca14ac35d88fb01c22412072c38b009a019429586bb121e038448040e38716042c02680650a561aec45e88bf01c307dc1dc40bd80e60134032852b00220f941f180a3097a0f9c32e80a10dde302c03388cb11ee21c447988bb05920e2c18b876a81470194026852b01421bbc03980110cba1aa465940a1809a019429580110dba00540d880730cba113c1f083e50892028c2598531170e146447784a70a8e038402b4015802a0284051c53307c62de402b80fb04c61db45408bd501b5028600a8491009a113c221850500ca14ac3778073002219741f283e3170632cc35484bd11ee13a44784015836201cc02680650a56004432e86bb089e0f9c1f28449002a12cc08580a100ae1bbc29485b118162e1c0ac81130a2a2bdc466812f11fa06d40df83b88143028c27284b303620134032852b002201bc22784490dba14c45c38519028613bc0508854814712cc24881b1009a0194295801100de113c22480bd01461b742988057042e0386131876d01bf2c6c5c381bb150102f6248804d0886113c2868b82811b078c02b401180e6019c2e0856f00220134032852b0de614cc209808d0126010400883e107c610cc053c76d1501024e22f80db1b461012046c3e316f1019e1f3808d0c960f9405e8c0b07c212b406c80730b160134032852b0d760f8c02b81e3086616ec2db85ad00aa1bcc0aa8953014e) (ReplayFast.packedGroup 6 0x349c04d40238136008c07c8b1b15da05246898a7a81f3026c02880b717d2111c74b802f1a7a186430f836b0ada09d4654827f05e503be20f89c88137008c02280ef01f22b8c22f83df1662026c58d81151b51026e22f83df021618743c380ab1df218142fd809b14dd0456085878681f3181c077c0450046020c0088b3b15ee117c26780c702d2180c077861d01562a04020814d0baa2e2a077c0ef01f1042e39685c9027903e653d8ca30c062dca077c169018e133c22f80410c063adc0a6409b967a2d140778b4c80d7006c29d814280b7067c6bf404580a22b0a011c08300b62c6c008804501f2022c01189ff0eda2a0a011c05b1636011404d80f900460104688806b016a2fa45c78441088a0e3c7b6406b8106016c0088b1b012a011407c808b00d503e60288ac88137020c02d801103da0116041805b00222c6c028845f1b52175c212809b008a03964e8876d14c1011622f8da90f0a1de45e0853b005e162c02883ff012a0104688814900c604a454c89cd08f202d46cc8be902b6111c022409b8106016c00880511636175c22f8da9084a026c30389cf0eda296a04dc5d700a2052454d408b807a11b409287011a561de404d4081821204ac39187bd180e377a033ccbf178e143c72f8395048e042c0e18de10e61016e5c1802f00b63af45ac824d010202dc5f48445088234a40ad802f1d7a2d640288a9b01fa133c00e803d03d6019c072849315962b4c29987391b661c046ab4081805e3af45ac824d016e34a40ad802f1d7a2d6402889d115361db413984cf14c203946d98ad280b7014422f83df011600f400e8f3501f2350c3b787770ee61de438387891bfe3c1471e805b01b63be40848127048614e40758a6502d2020207ccf35155a2a6c53086030c12019c5688ad301de2b2a075c76f0ef23c1400e803d0eee1c1c02d82431c7a117c6ff8109084e11ec4948de28103350c3ba8bdb0e421dbc5de84970102133c063811902ce34bc63884f501d61d64338863516b9022e0288f3501f22b8c0458a650c061d745838499160103e626780f90046350c24b80c702d2059c3b7877516b22ef43908bdb033e31c4075838309e903e602889d101663a5c07c8b5881fb344c53040f982ce2b0a068c04101f1022e54d8d4315fd01466e38083029e014420a841b00223b8458b8b6480a303f4689814f01fa014404580d1022a17ec6738a84822b045405a861d016a3d1c14d4115822a344c22c8dad163632d40ad818d08be36a43c387850ef21e8c29d83df139629942fd8dff1e0a133c09e84f10ae213cc33586330906173a08acd130bf6339c53e40fd8116034407e8a6f0bf6328c5a640fd8c0e0342071c4f1092202ea068c08b00a2053c0418011033235fc0b08a78814f339c5c940939af627fa045cb8300a2022c04980a70bf6117c04e8459162e2c6c6d481490f0a2f045e38291196a06346508b06814f024c05a8f470082022c2fd805108be2d645b38459162e2fdc2618b1b02b636a468884f702921e1458081b1160e2f043bc8479178e397c14884b3022a11e44a180fd036e2c22049c041011617ec04a814f08be0ffc0538cab163636a468881490f0a1de472f84b30126116401a8d7f031a11640df8b01027615ac26d80d0812732ac58d81490bf6339c04940a78116025402880a70186187404e40a7811601440cc8d7f013b181c598408b810600440cc802d0116053c1f680830022053c04e80e31cba14e40ec8b9c813b038c77c405180a20fa40a7802d07fe027405a8f471b3210c4069409d813a07b40e0409d813a029c028409d8382014422f809d163636a43c28bc1163617ec3b683e9196205620e0c0510106004404ec199032501460f981ef01060ffc0e080111636053c22f89ff084a17ec3028eef01b62e4c5ca8b8f0a6611e435680511506323c15482b31e8e188c66b8cb680a3117c21280db003a00f4028809d0e02347a0f9c1ef038206d604180111636117c6d4842502a6117c0418011163636a421283e9012a06d20f7c1c103c7117c0418011163607b46d484251e6a0fa44e581b5836a01046888a00838307040f18cab03db181c5a041c19956078c79a81c103cf181c53741c183c6117c2fd81e5084a181c3028ef9169a2d140e08b3c83cb181c4f141e3829e2e220ecc1c1172d06de26380e4829f020c2c580110332064c0db814f083a27ea0a7c1d903aa053c5c189fb0b16078477c8b870b16176c0f080db003a126474583f10ab61e6c3808e2b04aa33e20f0c01d0f0e1e143b88bc10ef23a2c1f88bc70a1e12543b141d98106162c00881991afe2d9a0eacf35150102361ff808d1395074e79a8a6c8383066412f8447196906e620a841d13d506de01680830b1600440cc808a832702cc6944161815634a20abcd911969053e5c580830b1600440cc802d0c062cec045c0b7011501be0178eaf0246342c037412994c62c9c54e405f807a006c092805f08d9048e091802f1b8e09d475782371952159c2b0823105e60c042c484330b89048e017845b1e6a023e061808e81f727b455b8aed06922daa067c02901f5004600880cf1495011e0b1801d1d16014431b8122808b09cc3c2878d17821cdc5e3829105a60ebc100812118f601140238e990466305439a85f8819f2e2458d80cf1706117c0a78c9f082604a20a7cb1b019e)))) (q (q (ReplayFast.packedGroup 6 0x2d545728aae80670af45e387150ee23dca007c00f16ca0274007c06300a200cc3f8808d02622d245cd87f5051e18242488b59173a175400787ed1c062a82046c6071675018e5b38063163600cc028808d0fea181c248841517221edc66e87ef1609023602887f1082a2d043db8d4903062b8c5568b2b026a389a031c05100c6023404b860716e1025e2e58b9280c700cc0318b310c0e2dba031c04100a2004420a80210b9634445e1845d020900ce03181a6801f0bac01985d505163ac41448e93068238d40078cef019a043408e811e8127138c6a6409184ea27e2047c5fb07d902365a185cb1665022e0588db4810b107449487008107105422f87090e1a1de438287731d121ed47838e1f061a090c18e85510c6e1cf2037c9d11bf62d62035c41d00fa117c1ef8bef0e160214273843f0bc217745e38c411d11019e1ef806680cb38ec38687050e121de420a8c4f0df218dc03287b480cf1bdc3bc861a80a300445254047857e351a022c1171636006420e804108be006c02184810a6633d4385848d192a019c162855680871e1c3c4870b0e0a32541628c8c80373be429a878518be2f0415e8bd080230ffc008845b0036010c0178be9192e09e405a80450122339c09140438036004422d803117d209e405a80470089006e00d841500862cb4021801b0836107459c842f13c1010e00d841b082a104c008845b00a201ac03780831d5e022c65a8195011a02a40218bc516dd022e008801b0836020c757806f00d6105422d8051196a065404a808b16dd023653c808b804a09ec11b8ca90ace0bcc32f82ff056a3d741a68286810701bc074801a80df01ac00d8047085e3ab2035c0510022006c209841b00d60ffc6758b1b1c923abc6758e79085e2b045ab8a51022205cc5c28a7f021e025a035c01b083a1764023c413193e3b82011c47d014a011c21c401b8022116c79d80448023020c1ff802f00d6026c00d802300d2366405a80c900221874069858b0861017e79a8a828047017c00d806b0136020c00881870325006e035809b00460144046808f00d22c6c00d8ac913fe022c5b4401b811e008c6c08a8308b20104035809b011e01a458d808d0046014456489ff00de006c6af81250e0218142378b95017a2e3a047c05f011b01ac04d8023005e01440418011030e31440348a8316822b244ff801b1afe2da4301847b17260fc465a81570ab608ec22282af055608dc1928f0080d7008c20a841b00d62d8c2178b8080d7106c20e84130372327c4fe4069816e01aa02fc1ed004701a41ff8e4900be0144041845f011a1db40118b1b002236a40ba878517821de4530805108be024a046c06916cd008e02f80b3004601ae0c38d2880bf01a4041805f011a2c6c008841b036a014455b806b13d9023605b8d29030e03a404d40639e6a079a02fc08300be004420d806903c6027202fc06901d2017c034802318a229ec0e981e7034e180c0468a8d0c123be45478c81150d017e03480e900d20144011805f00c6181c556405f804601a4028805f00c7061c020845f02ae32d4148844117a21c5438b8bc10ee21df43c28d431cbe120477c84b30a66383c5b5405f956e2744556860300be018a034c08300d2023c0088b1b015a116456c8a80815b106c22f853b09021e143bc8bc100822f441488ea119422e2a049c04117a23a841488ca115a1023e21787570136106c5c44069810601a469380111a4e106c22f8b1b0a7612043c28779011e01ac6738a071d420542047c0511b02106c22f8d27163614ec24087850ef20ffc673853d01dd01a6049841b0046023c58d806900d627ea034c05100d20912049c0ad1c4a024a056c58b193e104c049c04501060044047c1871afd01ce5c68c81170d01be0288b9315921eb469d80931681018e22f806315a1019e5e0877900cd017e23d81e10c12350c02f406383c2350c2408ef90a7203aa02fcac915a63be46408aca808f342c2e885690b860ff2022caf70136116c07c8d7b008e03e402280e303d6026c031805f02a234ec6898a8c80bf026c0718045008e018c07c858b00a2117c1ff8153007a11b402f808b0e0212443bc8dff0c0a12cc05d8b7500e603ea031c15d018e2c9c21e80d10e2e28043be80631cbe181450384b300e62822023c0f9008a038c02880fd00a22c9c38b877d00c6339c568404581c6026c22d802f008e01bc6c08cb50c3a056c05a8045011e272c544805f0ad234b2047c0c703d610f406880e1140901be02380e3005e023c04d845b00a22ab45a4842f0ad227ec1fe849100bd011e04d80e308b603e40568a8108b607ac1ff8be9016a32d40ad8b2703661c5438b872d0ee21c1402380c7087a051c5028339053e01ba023c1eb07fe13940288acf156e274403785db008d03e60478b3a81c7038c58d40e18062116c1ff806f0ad22e1c52883fc811f026c07080e308b63d3c0178055056e023a070c09b01c2038c58d845b13ae1db45328c9b0c062c040808b0681c30adc0ea80e316360adc22f8095164e06cc38a871717821cb43be87851cbe12cc02280c702ba36246988147098e0ce430184810a660a1c145844d0baa03842948b9881c7068404dcb830047014404d802301f22c6c6be80e3153601ac4eb40e38136008c07c845f07fe2c6c6d487870f46020c008858b0a7635f407140f98046) (q (ReplayFast.packedGroup 6 0x2cec00f8f48806700f40288033030605b400f83ff0136107422f8dbf163600440078b591d5a2a040228034807b004401e8de700a200cc0bf801f00972b44021c5fb159d00f6028803302fe2ab4028803302fe007c3018ac48067007c04d8f4900cd007e04d841d08be01446df8b1b0032007c01f8021091a120477c853900b1007e04d841d08be01446df8b1b003e0adc033818316b20f0c2f58a80803f007c06c85db0136107422f80511b7e2c6c01e80110096162c2e8804d02da060c5ac80330086182477c805980e62bda019c03315c5013604d841d08be01446df8019007a315403387090e1a010c3bc87051df237fc7448c8d00b2090c12c80808097007c1ff809b083a117c0288dbf16360044007804702da2a047b18035806a2b8a023c09b00a2343c5c4401f8136107422f80511b7e2c6c5618e010142007c38485390ef23a242b78a81171a32645c340359a9a024c2228797090e15ac01a4045878602c473a402388ae008a020c2c5057a33943898bc6807f014401e841d08be1c24386870b17821de43828bc71d12323415f8597013100860288c95003200f420e845f0f0a1e245e08705178e32fc64680590572090408383951c120c7417e85fb052d00465b38021083a0144008809501ba0084008803f167500460108041056e031c028801116b2052c0bb8cff16350106008802100a2011438580411c75011620e805108be1c0c3bd83330f6a3c1c2138dff1d12042418e8243008a2cac041825b1cb201b43a1404580a21dec38184270f6a0b14032404196b20a3c0e9401180a20084020814b00221ddc3b8870706661ed458d82550ba500460228021056e031c0ad8051003200440a5841d061a3d7c2ad82e7008e036c299804b01620f0c78e8c91044e0b64132829880972c6c0b78a6915a1011e022805100420adc06380110296139422f89c5084a033c5688acf163631747bb404580a2052c01082a9008a1ddc3b8870706661ed458d8255016227c2022c0510022052c154847d00420adc063815b0032107422f8e1f1ebe124402280db0a66356467e856f00963a24058877f16361c1c066404580420adc063805102960044272845f138a10940678acf039a2c6a020c0510022008401e841d1e6a074c30380650c120b1402180ad151e1ed406d815b0d321c0c29985090ee217da010c0bd001e0144010809502960104503860313c501060288021012a052c008800f0082278c0288131001e117c3fa8609051e0af42488a0916b217541458e030fda0ce44eb8eb3163501060288021012a052c00781e48043014400780bb0296339c0a88a070bf6024450240118042017c0088b63008200fe301803e8083014404a814b168100fe20e804100a2181c23d87f5008604c418680db058a1e6c38087b48023017c20e802100a200fc0268011008a2c4c0428b72808b0144010805f008e05fc01f8ab68023339c010805f008e056c01f8051012a003c00880bf008a2cb2026c0510042017c023817f007e107422f8dbf1636010403185351df235a43c282950f11011630386030089011e20e805118aa019c0238d74807f107422f80510fe202cc0268bc1178e00fc15e807a80bf017c00789fe80bf008400789e900a21fc40268bc1197e06c400784150f6e27542e58b1b030606245ac404d882a01443b787851c3e13ac06d402180422da40108a7500a2017c15b804d00ce107422f8dbf1636008403e80b102da056c2408ef90a66018c1e1808b044e071c575407d80be013420e845f00a236fc58d803d0f121c14646825513f1019e0288019007a107403e845f1a1e3154384870d0e161de438287871bfe3a2464680591df2090c18e810904b61cec3de8c07096a185426580670ae90136010804d00bd008602f82b700a202a404d80c7029600840588097172209d40e68b931b6617fc5ca4097816217ec5e48b92804310540108b1b045a025c5178332819f117c3c484250e0a058c066c1fb1e0d031e0288dfd1a1e020a054c05f056e026c01f807b80a2117c03d841500fa139c27585390a6a387c3b787770ef2019c3838dff1d121ed478384af0212090c6f1409b801e27ea02fc05f01363cd453b409b80be0144054809b00be2d8c02880c7083a117c62a870b0f0e120429987090ef23a242b7805f00fa36fc77c8539163603345ba8a7b16d632645b940cd883a117c3bc8dff0966180c0338a6b165e131c63f40c780be02f600789e880bf02f405480510336017a05ec05f001e01ec05dcf35139502a605480bb16d201440bc816d163629ec7ad8aec817702a405d805f00a2008420a800f0b9605b458d8f5f0eee1dcc383878916263be44ea8bfb13ed02ee02f841500a2352479a8a60807f014422f80db084a00fa059cc4f09d63182054cb67001e03a40288c450ab60724054805e815b01446fe870d0e0a105401e8d0f191a0b1404140a980a210540078d4913a201ee20a80511bfa1c2438587870e1a1dcc3828c451e1601f403d409b83062d3a007c0a9001e379c04d40a980a2026c057814b16cd026e04d8b3a801f003c052c5fb171102762fd8b9102fe2b3a04dc603001d025e0bc81711591003e5c58ce7001d02366128e90801f2cec00780cf1ec500ce0c78dc51e59003e5b3800f03aa2cec2c580510262105413d80290065018e0c1817f02da) (ReplayFast.packedGroup 6 0x1046db81db013e0a940058039047e0c2c1e4822902420c9c66d8d2a80870a747548cd91f0901060588f28805f01ec0048043008201840328dc714c204940178423150e017c777855b0f1208dc382805c80cb33cc53340618082010c004807b00c200ec2118d111b8e00bc13c8065087a2bd2032c03b0846344455f40618012010c6798b1a80832a0403d80090086010467980091b8e134c22d807b00af044c00e842300ae0fbc2488b1d158a049421e8e771baa2be202bc4650ede1ddc3b98bc10e0e1e246108d611f0e2c72020ccf3003a108c6e380410e0604dc6b04041803a108c3b883ef07e212442ad806b1b8e134c22d86bb0a82141c28281ab1caa0102021c07b0846037452540098012344c673804280a3119400e84231b8606c47388c2102421c543ea826c80872a045c1800900f6108c01d8061008601440328b25010e3be456b87870f121dc43828d4300ae2aa2032c03b084605d40a48ecd1a222c0c3c3878908962b32028c07b0076108c02881491d9a344458087870f121dc4382805702ea2b2a02bc02d1989014601d842307ba0144591404380f600245c180610086108c5948175029236ac5688ccf160d010e03d800917060184032805708462ad40ba804280af108c00e83dd00ae0fc401d8ab5029236ac76681b10f12370c3828d1f160901960328423163605d4561406584ea007421183dd197a015e01d846500fe1dbc3b98bc10f12308471c8ecd036217846e180570ded018605b801d084632ac27081ad07dd0026673800900f6292c5c18b8b0846118c6df8b1b001e2de42118e870fbe01843c3870b16be2bda030cef9170d002603d800908460372004ca4d00f6108c0048a4a80a3132477c80610f090116214847708ae0fe41fb856509360114032404b801e291a006c42908ae11cc02580ff07ee395c00680511a0501ae2ff8b8c80cf01ac5c340118bfe004201ac015085239e424f8a37176216ac7368549097e019c00884670069021e0798e5a80f72cec5b3803d80f600f2042cbcf1635020624f815480f7379c052403d99ce2e2a00bcd29002e00f40d7406f88560124642840f02d601ea036c47301fd00de1478b588037007c59d40038a6a132470580030f41004659d8001806e2d9c0ea801f003600dc5c3806d0ea6000479e8be7002201bc0358cba80df27744eb89d11cd61cba000c01f00da006c01b8b87010227744e3878b13ae1364735878b13ae06ec29b84611dde3184000828f02e201ba040c4230076344458d406d803606845c380370036007c5c68c651e6a003c2a3808501022d640d18699078e1bbc115822700da0eb40ce81e88103118473589fb003a020452540858a8e118472189f3148e00ec23d8e1f09221fb45ac828f0bbe1f1c1a58089036204840c58af0810300ec1478087039e1c2415f8e3e80ef09ec245401b806e2d9c5c18f35006e2e1c00d801f1cd6020477c401f810602147b1401b970e3cd401b807700362a0401785351cd63be43c3877113f6007400f8cbb1d1639dc57b81b1035a04840c2401b9e6a2e1c54089fb0036292a042c7e71e9101de5c380370106012401485350c0e2e2413d842d192601dc09a821d043612a40d689b50592268201bc0370107003c5bc40818f0a2f0458d89fb1dee2a02035c537163500de7b18603085200dc2b483fb00d62e2a03ec0ab0c3901ee2208ef480e7116465a82170c3901b62a381a3078e1a64751822b0de60cd40a0406b885215f423a8bff081100562148bb11cf239b42af83db0029019e22c8477085239e45d8804f081a15ec7368015020612142bf827d135615241ed84bf0de606940a24065999237ca031c42d192501862388bc11e2a0bc202fc4230351016622980d480a3136c6b9404d806e15ca025c4570761011e01480d2808b10a41fa4041805e0daa01fc3f3091100f6078800d046500d601a89c10da626e201ac6cf0d9a1b244db40338c3a35fc0c380c2804706043954021992a073c38482bf00c1006e232803b0032108c00d401f837a14d465d40118376087a007c01f00a2026c20e8011001e0ffc011803f192a01040108b0d168200cc6f38b908067007c1ff800f0022026c20e8051004600fc0108b0d192a01041128b408043117c04d841d00a2008c01f8c550032008424081f1163614cc0ad80110066115c01a8569158605f40b28b591e3613640cb81c504d20d0a01ac0110066115c1ff845f013610740288023007e315400c8021090207c458d8533006e003c01a804b02fa05945ac81971bae10e4349849b0ad60fe201acce7013610740288023007e32540208b3a8067026c20e8051004600fc64a8041003e004401b8b411a2a026c0288023007e315400f841d192a01045a0809d014d008e008800f07fe008c5868035003e00445a08de7003e2a0c01180510136006420e803317222c6c68780a31dde08b40628e95171d00ce01a801f17222a0c04b8b408047004401b80230ad2343401a8b3a8047008c04d801100a2012c5348b1b0066115c023817d02ca2d6426c8313007a2e6c2ff8b9c807b17ec3028b9e8067007c5c88033023500d60118f488067025c54140238022007c01b800f07fe2e0c0118a80803f014404d8019083a117c6df8b1b003e00cc01f80211c0212342408ef900d62b445cc8bfb160d00ce00880331bce))) (q (ReplayFast.packedGroup 5 0x9dc02380791e8e04ba009c4450f5601c409982130422080c16981df0a52035c0094011800a02d40008d99069e011c2188049001609cc01280168017001405a8be91b3209cc01280011d7a32ac0238431009231ec3d582130422080c0058d2505a60eac0ef400d84e600a411a8232801733c46338e928003000400280830fce3d8c01e8b3a8003003c000800780360012000cb79000a000422b8ef51e1200fc05c800c8003020c00c8007001600045a6400b800e006400840079706005458d8b8b003a05e429d8005002a006400380210016023c002842b009211cc20584bb190a15fc141830b0d2e0c9c2b48e2e80430014215804908e6102c25d802b018234dc6438c4918ea04e46358e8f18fa111407b83a5124e180c2908a6f01ea2b8a00ec005000e292a00cc015000a0036057800c802b001421580490056006c5e680b918062f646438307060a01bc2c18bab09563a3a006c049085600546b58273009200ac119810d064e003200ac42b016a2ec401f8e78801b04b409f400b83ba0ab43fc400788560124239840b0972321422c8bb11cf2155432580ff0c49001604189fb000a01ec15b8007002a003422c8cb500661874061805b00e6081402c800b08e601b42948ccb0972013200ac00500f6005400086090c0e3ab41588b9c802b001c002801516ce00c40224015800e001403d82b7001a01f400a8429176211640278477005a0fdc60d808100da040c0338034801b00145b34007800a01ec7b1800500f6001c5b38a4b003a00040068b8b0baa15e4204828b09720d141de400d801a006401d82930e2a1c2c5c18dbd091a2c6c0e58af6803b292c01b8c950e122f044ed8bbf0522014c5c54007800a001c5b3827d1501002e002800100f500265c18535170d001e0028f4900f500164fd8009000a0adc01780070ea600740058be70002134c22d8056803b00bc0028007003a000423d8e8b084606b40288b1b1706052457b401d800a00bc005c00b1495001e00280070001002e01d842300160082003c00f16f200143038b89001200140178b8b0afa0074211847b07e2156c2328609171a1ab42a287b90e6606c40038e4b0cba2a4a000c2b70c120002017c02f0009002600489fa805f0adc0ea400b803a108c23282bd058a18845d140098c060012003c479097215f466f4005967600bc689807b005e00140048a4b08462e1c77787870e1637f40bb8b59000e3e2c57b4009810a020a002c00f16f2002c017807b0012292c13881d703d604dc211869b188a37f42ad870d0e0a1c7c71e800515863d940734009805e09c400481910085002e017800900f62c6c05881d10a86) (q (ReplayFast.packedGroup 4 0x1c0018a0d001600745304003800e002400280290006003c00d80110b16004c0a48015016a018c55d802715e100560028011001a012a009ca53016a004a008c01b000e002400282730006004400a8149002e3aa40648a9a802f3aa450d40159d522b22008c005002a0124001800916b2008c0bd8ecd0f1a1cdc0088a4b016a31ec090801680232d64002801b000e0084008802715850086002800700020082011c01b000e00040028a531592007605a80ec802b000c0f580050002012c2188014803700140658a4a802f07ac002876d00ce037c0fe401396f6057c5c8400b941a298405a8f46800f0024001801902ea001a004c0190002001420984211c922e2452580490502009405a8074800f001452580cb1705000e00280190eda001c00180dd1636001401480b90039000e00380050006292c05a8e971635000e0038a4b1636001400b841316b232ac03480051af6116c6cc815b003201540d6800b0012006c00980e51536000c565401382ce008c2648b0080170014009800a80430a6c50d401d8032000400284211c92057c5c4401b800a2c6c7788a4a803300045b3400d805201dc7be827304660034193812e802f02d40238d98802702d45f484411b3209cc0128ebd00d232ac00982731d3208cc2b3808c802b366413980b5004a) (ReplayFast.packedGroup 1 0x801f0009000659d8019000a1db400180dd08420004724800d1711000e002876d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21983 : (runProg 6 (evenMask 217) (s21983,get4 s21983 0) p21983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h54 h56 h82 h85 h86 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6641 u44 44) u54 54) u108 108) u118 118)
  have u89 := (R (R (R (R Z6642 u44 44) u54 54) u108 108) u118 118)
  have u59 := (R (R (R (R Z6643 u44 44) u54 54) u108 108) u118 118)
  have u123 := (R (R (R (R Z6644 u44 44) u54 54) u108 108) u118 118)
  have u40 := (R (R (R (R (R Z7800 u44 44) u54 54) u104 104) u108 108) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s21983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3976 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z803 u8 8),(R (R Z6875 u54 54) u118 118),(R Z803 u8 8),(R Z803 u8 8)⟩,Z1773,(R u56 Z2868 56)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4324 u86 86),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1034,(R (R (R (R Z7155 u44 44) u54 54) u108 108) u118 118),Z1034,Z1034⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),Z3158⟩,⟨⟨Z507,Z4668,Z507,Z507⟩,⟨(R u91 Z1380 91),(R (R Z7389 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2371,Z3351⟩,⟨⟨Z690,Z5128,Z690,Z690⟩,⟨(R Z1550 u86 86),(R (R Z7819 u44 44) u108 108),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2641 u123 123),Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4044 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z823,Z6921,Z823,Z823⟩,(R u40 Z1830 40),(R u121 Z2940 121)⟩,⟨⟨(R Z348 u69 69),Z4424,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1180,(R (R Z7195 u44 44) u108 108),Z1180,Z1180⟩,Z2160,(R Z3233 u59 59)⟩,⟨⟨Z565,(R Z4756 u8 8),Z565,Z565⟩,⟨(R u27 Z1404 27),(R (R Z7476 u54 54) u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2415,Z3417⟩,⟨⟨Z712,Z5383,Z712,Z712⟩,(R u91 Z1586 91),Z2661,Z3742⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),Z6986,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1889 101),(R u121 Z2975 121)⟩,⟨⟨(R Z403 u104 104),Z4504,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u56 Z1210 56),(R (R Z7274 u44 44) u108 108),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R (R Z2220 u108 108) u123 123),Z3270⟩,⟨⟨(R Z615 u108 108),(R Z4787 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u85 Z1475 85),(R (R Z7675 u54 54) u118 118),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2464,Z3512⟩,⟨⟨Z742,Z5850,Z742,Z742⟩,Z1641,(R Z2695 u120 120),Z3787⟩⟩,⟨⟨⟨Z172,Z4248,Z172,Z172⟩,⟨Z1014,(R (R Z7050 u54 54) u118 118),Z1014,Z1014⟩,(R u40 (R u37 Z1960 37) 40),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z472,Z4572,Z472,Z472⟩,⟨(R (R Z1329 u18 18) u25 25),Z7338,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,(R u101 Z2320 101),Z3300⟩,⟨⟨Z674,(R Z4888 u8 8),Z674,Z674⟩,⟨Z1511,(R (R Z7734 u44 44) u108 108),Z1511,Z1511⟩,(R u82 Z2571 82),Z3596⟩,⟨⟨Z772,(R (R Z6822 u44 44) u108 108),Z772,Z772⟩,(R u101 (R u65 Z1692 65) 101),(R u56 Z2810 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3992 u8 8) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,(R (R Z6882 u54 54) u118 118),Z809,Z809⟩,Z1812,(R u56 (R u40 Z2879 40) 56)⟩,⟨⟨(R Z272 u38 38),(R Z4344 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R Z7167 u54 54) u118 118),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,(R u121 Z2100 121),Z3181⟩,⟨⟨(R u27 Z522 27),Z4688,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R (R Z7396 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2378,Z3372⟩,⟨⟨Z700,Z5171,Z700,Z700⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7827 u44 44) u54 54) u108 108) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2646 u123 123),Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4064 u86 86),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z828,Z6928,Z828,Z828⟩,Z1847,(R u57 Z2947 57)⟩,⟨⟨Z380,Z4444,Z380,Z380⟩,⟨Z1184,Z7200,Z1184,Z1184⟩,(R Z2165 u108 108),Z3240⟩,⟨⟨Z582,(R Z4762 u8 8),Z582,Z582⟩,⟨(R u91 Z1424 91),(R (R Z7486 u54 54) u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2430,Z3439⟩,⟨⟨Z716,(R Z5481 u86 86),Z716,Z716⟩,(R u91 Z1596 91),(R u56 Z2666 56),Z3750⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),(R (R Z7016 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1894 101),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),Z4520,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u56 Z1219 56),(R (R Z7280 u54 54) u118 118),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u37 Z2278 37),(R u56 Z3275 56)⟩,⟨⟨Z640,(R Z4814 u8 8),Z640,Z640⟩,⟨(R u85 Z1487 85),(R (R Z7682 u54 54) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2483 u104 104) u108 108),Z3563⟩,⟨⟨Z753,Z6731,Z753,Z753⟩,Z1649,Z2700,Z3826⟩⟩,⟨⟨⟨Z184,Z4268,Z184,Z184⟩,⟨(R u82 Z1019 82),(R (R Z7079 u54 54) u118 118),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u37 Z1970 37),(R u57 Z3106 57)⟩,⟨⟨Z481,Z4596,Z481,Z481⟩,⟨(R u82 Z1347 82),Z7349,(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2341,Z3309⟩,⟨⟨Z678,(R Z4895 u8 8),Z678,Z678⟩,⟨Z1519,(R (R Z7756 u54 54) u118 118),Z1519,Z1519⟩,(R u82 Z2583 82),Z3616⟩,⟨⟨Z776,(R (R Z6841 u44 44) u108 108),Z776,Z776⟩,Z1712,Z2819,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z815,Z6902,Z815,Z815⟩,Z1817,(R u57 Z2923 57)⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4368 u86 86),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1148,Z7173,Z1148,Z1148⟩,Z2117,Z3188⟩,⟨⟨(R u91 Z546 91),Z4708,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),Z7440,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2382,Z3380⟩,⟨⟨Z704,Z5199,Z704,Z704⟩,⟨(R u27 Z1565 27),(R (R Z7837 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2651,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z929 82),(R (R Z6939 u44 44) u108 108),(R u82 Z929 82),(R u82 Z929 82)⟩,(R (R Z1865 u104 104) u108 108),(R u57 Z2951 57)⟩,⟨⟨Z387,Z4464,Z387,Z387⟩,⟨(R u85 Z1190 85),Z7242,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2169 u108 108),Z3247⟩,⟨⟨Z593,(R Z4767 u8 8),Z593,Z593⟩,⟨(R u91 Z1428 91),(R (R Z7649 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2434,Z3463⟩,⟨⟨Z724,Z5675,Z724,Z724⟩,Z1620,Z2681,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4180,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),Z7023,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1899 101),Z3052⟩,⟨⟨(R u65 Z441 65),Z4536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1244,(R (R Z7290 u54 54) u118 118),Z1244,Z1244⟩,(R u37 Z2291 37),(R u56 Z3281 56)⟩,⟨⟨(R Z665 u69 69),(R Z4846 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1501,(R (R Z7694 u54 54) u118 118),Z1501,Z1501⟩,(R u57 Z2490 57),Z3569⟩,⟨⟨Z759,(R (R Z6761 u54 54) u118 118),Z759,Z759⟩,Z1653,(R u101 Z2738 101),Z3835⟩⟩,⟨⟨⟨Z188,Z4284,Z188,Z188⟩,⟨(R u82 Z1026 82),(R (R Z7121 u44 44) u108 108),(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u37 Z1974 37),(R u57 Z3123 57)⟩,⟨⟨Z491,Z4624,Z491,Z491⟩,⟨(R u82 Z1353 82),(R (R Z7367 u54 54) u118 118),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R Z2351 u38 38),(R Z3315 u120 120)⟩,⟨⟨Z682,Z5065,Z682,Z682⟩,⟨Z1530,Z7764,Z1530,Z1530⟩,Z2597,Z3633⟩,⟨⟨Z781,(R (R Z6849 u44 44) u108 108),Z781,Z781⟩,(R Z1735 u38 38),(R Z2854 u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4024 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z819,Z6913,Z819,Z819⟩,Z1822,(R u121 Z2931 121)⟩,⟨⟨(R Z323 u8 8),Z4388,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1175 85),Z7183,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2140 u44 44),Z3200⟩,⟨⟨(R u91 Z555 91),(R Z4751 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R (R Z7470 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2401,Z3386⟩,⟨⟨Z708,Z5282,Z708,Z708⟩,⟨(R u27 Z1572 27),(R (R Z7846 u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2656,Z3719⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,⟨(R u82 (R Z933 u81 81) 82),Z6976,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,(R (R Z1869 u104 104) u108 108),(R u57 Z2955 57)⟩,⟨⟨Z396,Z4480,Z396,Z396⟩,⟨Z1202,Z7255,Z1202,Z1202⟩,Z2207,(R Z3263 u123 123)⟩,⟨⟨Z605,(R Z4777 u8 8),Z605,Z605⟩,⟨Z1447,(R (R Z7669 u44 44) u108 108),Z1447,Z1447⟩,(R u40 Z2449 40),Z3477⟩,⟨⟨Z732,Z5736,Z732,Z732⟩,Z1632,Z2688,Z3780⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4204,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1006,(R (R Z7034 u54 54) u118 118),Z1006,Z1006⟩,(R u101 Z1938 101),(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R (R Z1251 u86 86) u120 120),Z7301,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,(R u101 Z2311 101),Z3293⟩,⟨⟨(R Z670 u69 69),(R Z4874 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,(R (R (R (R Z7715 u44 44) u54 54) u108 108) u118 118),Z1507,Z1507⟩,(R Z2537 u81 81),Z3579⟩,⟨⟨Z766,Z6777,Z766,Z766⟩,Z1657,(R u101 (R u85 Z2746 85) 101),Z3858⟩⟩,⟨⟨⟨Z192,Z4304,Z192,Z192⟩,⟨(R u82 Z1030 82),Z7133,(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z499,Z4648,Z499,Z499⟩,⟨(R u27 Z1371 27),(R (R Z7381 u44 44) u108 108),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2362,Z3322⟩,⟨⟨Z686,Z5083,Z686,Z686⟩,⟨Z1542,(R (R (R (R Z7779 u44 44) u54 54) u108 108) u118 118),Z1542,Z1542⟩,Z2621,Z3642⟩,⟨⟨Z789,(R (R Z6865 u44 44) u108 108),Z789,Z789⟩,Z1761,Z2858,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3980 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z6876,Z804,Z804⟩,Z1787,(R u56 (R u40 Z2869 40) 56)⟩,⟨⟨Z247,(R Z4328 u86 86),Z247,Z247⟩,⟨Z1035,(R (R Z7160 u54 54) u118 118),Z1035,Z1035⟩,(R u57 Z2067 57),Z3174⟩,⟨⟨Z509,Z4672,Z509,Z509⟩,⟨(R u91 Z1381 91),Z7390,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2374,Z3352⟩,⟨⟨Z691,Z5152,Z691,Z691⟩,⟨(R Z1551 u86 86),(R (R (R (R Z7820 u44 44) u54 54) u108 108) u118 118),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R Z2642 u123 123),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4048 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z825,(R (R Z6925 u44 44) u108 108),Z825,Z825⟩,(R u40 Z1831 40),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4428,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1181,Z7196,Z1181,Z1181⟩,Z2161,(R Z3234 u59 59)⟩,⟨⟨Z570,(R Z4758 u8 8),Z570,Z570⟩,⟨(R u91 Z1421 91),(R (R Z7480 u54 54) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2418,Z3432⟩,⟨⟨Z713,Z5403,Z713,Z713⟩,(R u91 Z1590 91),Z2662,Z3743⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z945 27),Z6988,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1890 101),(R u121 Z2976 121)⟩,⟨⟨(R Z404 u104 104),Z4508,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1212,(R (R (R (R Z7275 u44 44) u54 54) u108 108) u118 118),Z1212,Z1212⟩,(R (R Z2221 u108 108) u123 123),Z3271⟩,⟨⟨(R Z616 u108 108),(R Z4794 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u85 Z1481 85),Z7676,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2465,Z3514⟩,⟨⟨Z747,Z5854,Z747,Z747⟩,Z1646,(R Z2696 u120 120),Z3789⟩⟩,⟨⟨⟨Z176,Z4252,Z176,Z176⟩,⟨(R Z1015 u18 18),Z7051,(R Z1015 u18 18),(R Z1015 u18 18)⟩,(R u40 (R u37 Z1961 37) 40),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z475,Z4580,Z475,Z475⟩,⟨(R Z1330 u25 25),(R (R Z7340 u54 54) u118 118),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u101 Z2322 101),Z3302⟩,⟨⟨Z675,(R Z4889 u8 8),Z675,Z675⟩,⟨Z1513,(R (R Z7748 u44 44) u108 108),Z1513,Z1513⟩,(R u82 Z2577 82),Z3613⟩,⟨⟨Z773,(R (R Z6826 u54 54) u118 118),Z773,Z773⟩,(R u101 (R u65 Z1698 65) 101),(R u56 Z2811 56),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3996 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,Z6895,Z810,Z810⟩,Z1813,(R u56 (R Z2881 u54 54) 56)⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4348 u86 86),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z7168,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,(R u121 Z2102 121),(R Z3182 u54 54)⟩,⟨⟨(R u27 Z531 27),Z4692,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7427 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2379,Z3373⟩,⟨⟨Z701,Z5177,Z701,Z701⟩,⟨(R u27 Z1559 27),(R (R (R (R Z7830 u44 44) u54 54) u108 108) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2647,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z829,(R (R Z6929 u54 54) u118 118),Z829,Z829⟩,Z1848,(R u57 Z2948 57)⟩,⟨⟨Z381,Z4448,Z381,Z381⟩,⟨(R u85 Z1187 85),Z7232,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R Z2166 u108 108),Z3241⟩,⟨⟨(R Z588 u44 44),(R Z4763 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z7636 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2431,Z3441⟩,⟨⟨Z717,(R Z5487 u86 86),Z717,Z717⟩,(R u91 Z1597 91),Z2675,Z3752⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z970 91),(R (R (R (R Z7019 u44 44) u54 54) u108 108) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1895 101),(R u121 Z2980 121)⟩,⟨⟨(R u1 Z424 1),Z4524,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1232,(R (R Z7284 u54 54) u118 118),Z1232,Z1232⟩,(R u37 Z2281 37),Z3276⟩,⟨⟨Z642,(R Z4824 u8 8),Z642,Z642⟩,⟨(R u85 Z1493 85),Z7683,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2485 u104 104),Z3564⟩,⟨⟨Z754,(R (R Z6745 u54 54) u118 118),Z754,Z754⟩,Z1650,(R u37 Z2712 37),Z3828⟩⟩,⟨⟨⟨Z185,Z4272,Z185,Z185⟩,⟨Z1021,Z7108,Z1021,Z1021⟩,(R u37 Z1971 37),(R u57 Z3110 57)⟩,⟨⟨Z484,Z4612,Z484,Z484⟩,⟨(R u82 Z1350 82),Z7357,(R u82 Z1350 82),(R u82 Z1350 82)⟩,Z2342,(R Z3311 u120 120)⟩,⟨⟨Z679,(R Z4901 u8 8),Z679,Z679⟩,⟨Z1520,(R (R Z7760 u54 54) u118 118),Z1520,Z1520⟩,(R u82 Z2587 82),Z3619⟩,⟨⟨Z777,Z6842,Z777,Z777⟩,Z1726,Z2824,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4012 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z816,Z6906,Z816,Z816⟩,Z1818,(R u57 Z2924 57)⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4376,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1158,Z7177,Z1158,Z1158⟩,Z2122,Z3194⟩,⟨⟨(R u91 Z548 91),Z4724,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R (R Z7441 u54 54) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2388,Z3382⟩,⟨⟨Z705,(R Z5214 u86 86),Z705,Z705⟩,⟨(R u27 Z1566 27),(R (R Z7840 u54 54) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2652 56),Z3713⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4112,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u82 (R Z930 u81 81) 82) u86 86),Z6940,(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,(R (R Z1866 u104 104) u108 108),(R u57 Z2952 57)⟩,⟨⟨Z390,Z4468,Z390,Z390⟩,⟨Z1193,(R (R Z7245 u54 54) u118 118),Z1193,Z1193⟩,Z2170,(R Z3259 u123 123)⟩,⟨⟨Z596,(R Z4768 u8 8),Z596,Z596⟩,⟨(R u91 Z1429 91),Z7650,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2435,Z3469⟩,⟨⟨Z726,Z5677,Z726,Z726⟩,Z1628,Z2682,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z982 91),(R (R Z7024 u54 54) u118 118),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1901 101),(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4544,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1248 u86 86),(R (R Z7291 u54 54) u118 118),(R Z1248 u86 86),(R Z1248 u86 86)⟩,(R u101 Z2304 101),(R u56 Z3282 56)⟩,⟨⟨(R Z666 u69 69),(R Z4847 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1502,(R (R Z7712 u44 44) u108 108),Z1502,Z1502⟩,(R u57 Z2497 57),Z3570⟩,⟨⟨Z761,Z6762,Z761,Z761⟩,Z1654,(R u101 Z2740 101),Z3837⟩⟩,⟨⟨⟨Z189,Z4288,Z189,Z189⟩,⟨(R u82 Z1027 82),Z7122,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨⟨Z496,Z4628,Z496,Z496⟩,⟨(R Z1356 u89 89),(R (R Z7377 u44 44) u108 108),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R Z2353 u38 38),(R Z3316 u120 120)⟩,⟨⟨Z683,Z5066,Z683,Z683⟩,⟨Z1533,(R (R Z7766 u54 54) u118 118),Z1533,Z1533⟩,Z2600,Z3635⟩,⟨⟨Z783,(R (R Z6853 u54 54) u118 118),Z783,Z783⟩,Z1752,(R Z2855 u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4028 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z820,(R (R Z6914 u54 54) u118 118),Z820,Z820⟩,(R u40 Z1824 40),(R u121 Z2932 121)⟩,⟨⟨(R Z324 u8 8),Z4400,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1176 85),(R (R Z7185 u54 54) u118 118),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2148,Z3203⟩,⟨⟨(R u91 Z557 91),(R Z4752 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R (R (R Z7471 u44 44) u54 54) u108 108) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2404,Z3390⟩,⟨⟨Z709,Z5354,Z709,Z709⟩,⟨(R u91 Z1580 91),(R (R Z7849 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 Z2658 56),Z3721⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4132 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u82 (R Z934 u81 81) 82) u86 86),Z6977,(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,(R u37 Z1879 37),(R u57 Z2956 57)⟩,⟨⟨Z400,Z4484,Z400,Z400⟩,⟨Z1203,(R (R Z7262 u54 54) u118 118),Z1203,Z1203⟩,Z2214,Z3264⟩,⟨⟨Z608,(R Z4781 u8 8),Z608,Z608⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R (R (R Z7670 u44 44) u54 54) u108 108) u118 118),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u40 Z2450 40),Z3508⟩,⟨⟨Z733,Z5774,Z733,Z733⟩,Z1635,Z2689,Z3783⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4216,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1011 u18 18),Z7041,(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u101 Z1940 101),(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z463,Z4560,Z463,Z463⟩,⟨(R Z1252 u120 120),Z7303,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u101 Z2313 101),Z3294⟩,⟨⟨Z671,(R Z4876 u8 8),Z671,Z671⟩,⟨Z1508,Z7719,Z1508,Z1508⟩,Z2541,Z3589⟩,⟨⟨Z768,(R (R Z6786 u44 44) u108 108),Z768,Z768⟩,Z1658,Z2806,Z3859⟩⟩,⟨⟨⟨Z193,Z4308,Z193,Z193⟩,⟨(R u82 Z1031 82),(R (R Z7134 u54 54) u118 118),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨⟨Z501,Z4652,Z501,Z501⟩,⟨(R u27 Z1372 27),Z7383,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2366,Z3337⟩,⟨⟨Z687,Z5085,Z687,Z687⟩,⟨Z1545,(R (R Z7784 u54 54) u118 118),Z1545,Z1545⟩,Z2623,Z3644⟩,⟨⟨Z790,(R (R (R (R Z6866 u44 44) u54 54) u108 108) u118 118),Z790,Z790⟩,Z1762,(R u56 (R u40 Z2865 40) 56),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3984 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z805,(R (R Z6878 u54 54) u118 118),Z805,Z805⟩,Z1788,(R u56 (R u40 Z2876 40) 56)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4332 u86 86),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1040,Z7161,Z1040,Z1040⟩,(R u121 Z2093 121),(R Z3179 u54 54)⟩,⟨⟨Z510,Z4676,Z510,Z510⟩,⟨(R u91 Z1387 91),(R (R Z7392 u54 54) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2376,Z3353⟩,⟨⟨Z698,Z5155,Z698,Z698⟩,⟨(R Z1552 u86 86),(R (R Z7823 u44 44) u108 108),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R Z2644 u123 123),Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z826,Z6926,Z826,Z826⟩,Z1834,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z350 u69 69),Z4432,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1182,Z7198,Z1182,Z1182⟩,Z2163,(R Z3236 u59 59)⟩,⟨⟨Z576,(R Z4759 u8 8),Z576,Z576⟩,⟨(R u91 Z1422 91),Z7481,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2427,Z3436⟩,⟨⟨Z714,Z5405,Z714,Z714⟩,(R u91 Z1591 91),(R u56 Z2664 56),Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z947 27),(R (R Z6998 u54 54) u118 118),(R u27 Z947 27),(R u27 Z947 27)⟩,(R u101 Z1891 101),(R u121 Z2977 121)⟩,⟨⟨(R Z405 u104 104),Z4512,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u56 Z1214 56),(R (R Z7276 u44 44) u108 108),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R Z2222 u123 123),(R u56 Z3272 56)⟩,⟨⟨Z621,(R Z4796 u8 8),Z621,Z621⟩,⟨(R u85 Z1482 85),(R (R Z7679 u54 54) u118 118),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2471,Z3515⟩,⟨⟨Z751,(R (R Z6724 u44 44) u108 108),Z751,Z751⟩,Z1647,(R Z2698 u120 120),Z3805⟩⟩,⟨⟨⟨Z178,(R Z4256 u86 86),Z178,Z178⟩,⟨(R u82 Z1016 82),(R (R Z7065 u54 54) u118 118),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u40 (R u37 Z1962 37) 40),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z478,Z4584,Z478,Z478⟩,⟨(R (R Z1331 u18 18) u25 25),Z7343,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,Z2329,Z3303⟩,⟨⟨Z676,(R Z4891 u8 8),Z676,Z676⟩,⟨Z1515,(R (R Z7750 u44 44) u108 108),Z1515,Z1515⟩,Z2581,Z3614⟩,⟨⟨Z774,(R (R Z6836 u54 54) u118 118),Z774,Z774⟩,(R u101 (R u65 Z1703 65) 101),(R u56 Z2813 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4000 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z6898 u54 54) u118 118),Z811,Z811⟩,Z1814,(R u57 Z2915 57)⟩,⟨⟨(R Z295 u69 69),(R Z4360 u86 86),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z7170 u54 54) u118 118),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,(R u121 Z2106 121),(R Z3184 u54 54)⟩,⟨⟨(R u91 Z541 91),Z4700,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1394,(R (R Z7437 u44 44) u108 108),Z1394,Z1394⟩,Z2380,Z3375⟩,⟨⟨Z702,Z5184,Z702,Z702⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7831 u44 44) u54 54) u108 108) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 Z2648 56),Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z852 u18 18) u21 21) u25 25),Z6935,(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,Z1854,(R u57 Z2949 57)⟩,⟨⟨Z382,Z4452,Z382,Z382⟩,⟨(R u85 Z1188 85),(R (R Z7235 u54 54) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2167 u108 108),Z3245⟩,⟨⟨(R Z589 u44 44),(R Z4765 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1426 91),(R (R Z7645 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2432,Z3443⟩,⟨⟨Z718,(R Z5493 u86 86),Z718,Z718⟩,(R u91 Z1598 91),Z2676,Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4168,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),(R (R Z7020 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1896 101),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z434 65),Z4528,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1233,Z7285,Z1233,Z1233⟩,(R u37 Z2284 37),(R u56 Z3278 56)⟩,⟨⟨Z643,(R Z4840 u8 8),Z643,Z643⟩,⟨(R Z1496 u89 89),(R (R Z7685 u54 54) u118 118),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R (R Z2486 u104 104) u108 108),Z3566⟩,⟨⟨Z755,Z6748,Z755,Z755⟩,Z1651,(R u37 Z2714 37),Z3829⟩⟩,⟨⟨⟨Z186,Z4276,Z186,Z186⟩,⟨Z1022,(R (R Z7111 u44 44) u108 108),Z1022,Z1022⟩,(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨Z486,Z4616,Z486,Z486⟩,⟨(R u82 Z1351 82),(R (R Z7359 u54 54) u118 118),(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2345,(R Z3312 u120 120)⟩,⟨⟨Z680,(R Z4903 u8 8),Z680,Z680⟩,⟨Z1527,Z7761,Z1527,Z1527⟩,(R Z2588 u118 118),Z3620⟩,⟨⟨Z778,(R (R Z6845 u54 54) u118 118),Z778,Z778⟩,(R Z1733 u38 38),Z2850,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4016 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z817,(R (R Z6910 u44 44) u108 108),Z817,Z817⟩,(R u40 Z1819 40),(R u57 Z2926 57)⟩,⟨⟨Z300,Z4380,Z300,Z300⟩,⟨Z1167,(R (R Z7181 u44 44) u108 108),Z1167,Z1167⟩,Z2134,Z3196⟩,⟨⟨(R u91 Z550 91),Z4728,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R (R Z7450 u54 54) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2389,Z3384⟩,⟨⟨Z706,(R Z5215 u86 86),Z706,Z706⟩,⟨(R u27 Z1570 27),(R (R Z7841 u54 54) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 Z2653 56),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),Z6942,(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,(R Z1867 u104 104),(R u57 Z2953 57)⟩,⟨⟨Z391,Z4472,Z391,Z391⟩,⟨Z1199,(R (R Z7250 u44 44) u108 108),Z1199,Z1199⟩,(R (R Z2193 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨⟨Z602,(R Z4770 u8 8),Z602,Z602⟩,⟨(R u91 Z1430 91),(R (R Z7657 u54 54) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u40 Z2437 40),Z3472⟩,⟨⟨Z728,Z5718,Z728,Z728⟩,Z1630,Z2683,Z3775⟩⟩,⟨⟨⟨Z141,Z4188,Z141,Z141⟩,⟨Z989,(R (R Z7028 u54 54) u118 118),Z989,Z989⟩,(R u101 (R Z1904 u69 69) 101),(R Z3074 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4548,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1249 u86 86) u120 120),Z7296,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,(R u101 Z2307 101),(R u56 Z3284 56)⟩,⟨⟨(R Z668 u69 69),(R Z4848 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1504,(R (R Z7713 u44 44) u108 108),Z1504,Z1504⟩,(R u121 Z2516 121),Z3572⟩,⟨⟨Z764,(R (R Z6772 u44 44) u108 108),Z764,Z764⟩,Z1655,(R u101 (R u85 Z2742 85) 101),Z3839⟩⟩,⟨⟨⟨Z190,Z4292,Z190,Z190⟩,⟨(R u82 Z1028 82),(R (R Z7130 u44 44) u108 108),(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R u101 Z1996 101),(R u121 Z3136 121)⟩,⟨⟨Z497,Z4640,Z497,Z497⟩,⟨(R u27 Z1363 27),(R (R Z7378 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2354 u38 38),Z3317⟩,⟨⟨Z684,Z5072,Z684,Z684⟩,⟨Z1538,(R (R Z7767 u54 54) u118 118),Z1538,Z1538⟩,(R Z2616 u59 59),Z3637⟩,⟨⟨Z784,Z6854,Z784,Z784⟩,Z1759,(R Z2856 u120 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4032 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z821,Z6917,Z821,Z821⟩,(R u40 Z1825 40),(R u121 Z2933 121)⟩,⟨⟨Z334,Z4412,Z334,Z334⟩,⟨(R u85 Z1177 85),Z7186,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2150,(R Z3209 u118 118)⟩,⟨⟨(R u91 Z558 91),(R (R Z4753 u8 8) u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R (R Z7472 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2406,Z3413⟩,⟨⟨Z710,Z5376,Z710,Z710⟩,⟨(R u91 Z1584 91),(R (R Z7850 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 Z2659 56),Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R (R Z6979 u54 54) u118 118),Z936,Z936⟩,(R u37 Z1881 37),(R u121 Z2973 121)⟩,⟨⟨(R Z401 u104 104),Z4488,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u56 Z1205 56),(R (R Z7272 u44 44) u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R (R Z2217 u108 108) u123 123),(R u56 Z3266 56)⟩,⟨⟨Z612,(R Z4782 u8 8),Z612,Z612⟩,⟨(R Z1470 u25 25),(R (R Z7672 u44 44) u108 108),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u40 Z2455 40),Z3509⟩,⟨⟨Z739,Z5776,Z739,Z739⟩,Z1636,Z2693,Z3784⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4220,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1012 u18 18),Z7044,(R Z1012 u18 18),(R Z1012 u18 18)⟩,(R (R Z1957 u104 104) u118 118),Z3089⟩,⟨⟨Z466,Z4564,Z466,Z466⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z7304 u54 54) u118 118),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,(R u101 Z2316 101),Z3296⟩,⟨⟨Z672,(R Z4882 u8 8),Z672,Z672⟩,⟨Z1509,(R (R Z7720 u54 54) u118 118),Z1509,Z1509⟩,(R (R Z2563 u18 18) u54 54),Z3591⟩,⟨⟨Z770,(R (R Z6790 u54 54) u118 118),Z770,Z770⟩,(R u37 (R u1 Z1666 1) 37),(R u56 Z2807 56),Z3860⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4312,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1032,Z7135,Z1032,Z1032⟩,(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨Z504,Z4656,Z504,Z504⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7384,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2367,Z3339⟩,⟨⟨Z688,(R Z5092 u86 86),Z688,Z688⟩,⟨(R Z1548 u86 86),(R (R Z7794 u54 54) u118 118),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2626,Z3645⟩,⟨⟨(R Z799 u8 8),Z6870,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1763,(R u56 Z2866 56),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3988 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,(R (R Z6881 u54 54) u118 118),Z808,Z808⟩,Z1801,(R u56 (R u40 Z2878 40) 56)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4336 u86 86),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R Z7164 u54 54) u118 118),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,(R u121 Z2096 121),(R Z3180 u54 54)⟩,⟨⟨(R u27 Z518 27),Z4684,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),(R (R Z7395 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2377,Z3359⟩,⟨⟨Z699,Z5165,Z699,Z699⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7824 u44 44) u54 54) u108 108) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2645 u123 123),Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z827,Z6927,Z827,Z827⟩,(R u40 Z1837 40),Z2946⟩,⟨⟨(R Z352 u69 69),Z4436,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1183,(R (R Z7199 u54 54) u118 118),Z1183,Z1183⟩,(R Z2164 u108 108),Z3239⟩,⟨⟨Z579,(R Z4761 u8 8),Z579,Z579⟩,⟨(R u91 Z1423 91),(R (R Z7483 u54 54) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2429,Z3437⟩,⟨⟨Z715,Z5409,Z715,Z715⟩,(R u91 Z1592 91),(R u56 Z2665 56),Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),(R (R Z7006 u54 54) u118 118),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1892 101),(R u121 Z2978 121)⟩,⟨⟨(R u1 Z411 1),Z4516,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 Z1216 56),Z7279,(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2276,(R u56 Z3273 56)⟩,⟨⟨Z639,(R Z4797 u8 8),Z639,Z639⟩,⟨Z1483,Z7680,Z1483,Z1483⟩,Z2477,Z3540⟩,⟨⟨Z752,(R (R Z6728 u54 54) u118 118),Z752,Z752⟩,Z1648,(R Z2699 u120 120),Z3823⟩⟩,⟨⟨⟨Z182,Z4260,Z182,Z182⟩,⟨(R u82 Z1018 82),(R (R Z7075 u44 44) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u37 Z1969 37),Z3105⟩,⟨⟨Z480,Z4588,Z480,Z480⟩,⟨(R u82 Z1344 82),Z7347,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2333,Z3306⟩,⟨⟨Z677,(R Z4892 u8 8),Z677,Z677⟩,⟨Z1518,(R (R (R (R Z7751 u44 44) u54 54) u108 108) u118 118),Z1518,Z1518⟩,(R u82 Z2582 82),Z3615⟩,⟨⟨Z775,Z6839,Z775,Z775⟩,(R u101 (R u65 Z1704 65) 101),(R u56 Z2815 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4004 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,Z6901,Z813,Z813⟩,Z1815,(R u57 Z2917 57)⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z4364 u86 86),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1109,(R (R Z7171 u54 54) u118 118),Z1109,Z1109⟩,Z2112,Z3187⟩,⟨⟨(R u91 Z544 91),Z4704,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z7438,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2381,Z3376⟩,⟨⟨Z703,Z5190,Z703,Z703⟩,⟨(R u27 Z1564 27),(R (R Z7834 u54 54) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2649,Z3708⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4084,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z924 82),Z6936,(R u82 Z924 82),(R u82 Z924 82)⟩,Z1860,(R u57 Z2950 57)⟩,⟨⟨Z385,Z4460,Z385,Z385⟩,⟨(R u85 Z1189 85),Z7238,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2168,Z3246⟩,⟨⟨(R Z590 u44 44),(R Z4766 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1427 91),Z7647,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2433,Z3446⟩,⟨⟨Z720,Z5674,Z720,Z720⟩,Z1606,Z2677,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4172,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),Z7022,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1898 101),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z437 65),Z4532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1235,(R (R Z7287 u54 54) u118 118),Z1235,Z1235⟩,(R u37 Z2285 37),(R u56 Z3279 56)⟩,⟨⟨Z647,(R Z4844 u8 8),Z647,Z647⟩,⟨Z1500,(R (R Z7690 u44 44) u108 108),Z1500,Z1500⟩,(R (R Z2487 u104 104) u108 108),Z3568⟩,⟨⟨Z758,Z6752,Z758,Z758⟩,Z1652,(R (R Z2722 u21 21) u54 54),Z3830⟩⟩,⟨⟨⟨Z187,Z4280,Z187,Z187⟩,⟨Z1025,(R (R Z7115 u54 54) u118 118),Z1025,Z1025⟩,(R u37 Z1973 37),(R u57 Z3118 57)⟩,⟨⟨Z488,Z4620,Z488,Z488⟩,⟨Z1352,Z7360,Z1352,Z1352⟩,Z2348,(R Z3314 u120 120)⟩,⟨⟨Z681,Z4990,Z681,Z681⟩,⟨Z1529,(R (R Z7763 u54 54) u118 118),Z1529,Z1529⟩,Z2594,Z3632⟩,⟨⟨Z780,Z6846,Z780,Z780⟩,(R Z1734 u38 38),(R Z2853 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4020 u8 8),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z818,Z6911,Z818,Z818⟩,Z1821,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z322 u8 8),Z4384,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1170 u21 21),Z7182,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2135,Z3197⟩,⟨⟨(R u91 Z554 91),Z4732,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z7458 u54 54) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2392,Z3385⟩,⟨⟨Z707,(R Z5221 u86 86),Z707,Z707⟩,⟨(R u27 Z1571 27),(R (R Z7843 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 Z2654 56),Z3718⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4124,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R Z6943 u54 54) u118 118),(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,(R Z1868 u108 108),(R u57 Z2954 57)⟩,⟨⟨Z393,Z4476,Z393,Z393⟩,⟨Z1201,(R (R Z7254 u54 54) u118 118),Z1201,Z1201⟩,(R (R Z2194 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z603,(R Z4776 u8 8),Z603,Z603⟩,⟨Z1446,(R (R Z7667 u44 44) u108 108),Z1446,Z1446⟩,(R u40 Z2444 40),Z3475⟩,⟨⟨Z729,Z5735,Z729,Z729⟩,Z1631,Z2687,Z3776⟩⟩,⟨⟨⟨Z161,Z4192,Z161,Z161⟩,⟨Z995,(R (R Z7031 u54 54) u118 118),Z995,Z995⟩,(R u101 Z1936 101),(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z455 u89 89),Z4552,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R Z7300 u44 44) u108 108),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,(R u101 Z2310 101),Z3291⟩,⟨⟨(R Z669 u69 69),(R Z4869 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1505,(R (R Z7714 u44 44) u108 108),Z1505,Z1505⟩,(R u121 Z2519 121),Z3577⟩,⟨⟨Z765,(R (R Z6776 u54 54) u118 118),Z765,Z765⟩,Z1656,(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩,⟨⟨⟨Z191,Z4296,Z191,Z191⟩,⟨(R u82 Z1029 82),Z7131,(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z498,Z4644,Z498,Z498⟩,⟨(R u27 Z1364 27),(R (R (R (R Z7380 u44 44) u54 54) u108 108) u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2356,Z3319⟩,⟨⟨Z685,Z5078,Z685,Z685⟩,⟨Z1539,(R (R Z7778 u44 44) u108 108),Z1539,Z1539⟩,(R Z2619 u59 59),Z3641⟩,⟨⟨Z787,(R (R Z6864 u44 44) u108 108),Z787,Z787⟩,Z1760,(R Z2857 u120 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4040 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z822,Z6920,Z822,Z822⟩,Z1828,(R u121 Z2939 121)⟩,⟨⟨(R Z347 u69 69),Z4416,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1178 85),Z7191,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2152,Z3211⟩,⟨⟨Z560,(R Z4754 u8 8),Z560,Z560⟩,⟨(R u27 Z1403 27),Z7475,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2414,Z3415⟩,⟨⟨Z711,Z5379,Z711,Z711⟩,⟨(R u91 Z1585 91),(R (R Z7852 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2660 56),Z3724⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4140,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z938 27),(R (R Z6985 u44 44) u108 108),(R u27 Z938 27),(R u27 Z938 27)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2974 121)⟩,⟨⟨(R Z402 u104 104),Z4496,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u56 Z1208 56),(R (R Z7273 u44 44) u108 108),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R (R Z2219 u108 108) u123 123),(R u56 Z3269 56)⟩,⟨⟨(R Z614 u108 108),(R Z4783 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1472 u21 21) u25 25),Z7673,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,(R Z2458 u44 44),Z3510⟩,⟨⟨Z740,Z5780,Z740,Z740⟩,Z1640,(R Z2694 u120 120),Z3786⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4244,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1013 u18 18),Z7047,(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R u40 (R u37 Z1959 37) 40),(R Z3100 u123 123)⟩,⟨⟨Z471,Z4568,Z471,Z471⟩,⟨Z1307,Z7337,Z1307,Z1307⟩,(R u101 Z2317 101),Z3297⟩,⟨⟨Z673,(R Z4887 u8 8),Z673,Z673⟩,⟨Z1510,(R (R Z7727 u54 54) u118 118),Z1510,Z1510⟩,Z2570,Z3593⟩,⟨⟨Z771,Z6819,Z771,Z771⟩,(R u37 (R u1 Z1672 1) 37),(R u56 Z2808 56),Z3861⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4320 u86 86),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1033,(R (R Z7154 u44 44) u108 108),Z1033,Z1033⟩,(R u56 (R u40 Z2028 40) 56),Z3155⟩,⟨⟨Z506,Z4664,Z506,Z506⟩,⟨(R u91 Z1379 91),(R (R Z7385 u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2368,Z3341⟩,⟨⟨Z689,Z5105,Z689,Z689⟩,⟨Z1549,(R (R Z7818 u44 44) u108 108),Z1549,Z1549⟩,Z2630,Z3651⟩,⟨⟨(R Z801 u8 8),(R (R Z6871 u54 54) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1765,(R u56 (R u40 Z2867 40) 56),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21983 ok21983)
