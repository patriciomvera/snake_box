import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s36209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 8560181040999756775438) (lf 57349)) (node (lf 8412526040113757855876) (lf 963877534184423468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 9371846801737359360040) (lf 7047159881) (lf 7047159881)) (node (lf 13282128667113555558440) (lf 13289021510) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261111943) (lf 3260743) (lf 84668301262874) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 900827140743299136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679561) (lf 8486367060699206123566) (lf 1679561) (lf 1679561)) (node (lf 1958125) (lf 8707529810309797806088) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190661) (lf 3473785) (lf 1044938474622779434) (lf 99516071190661)) (node (lf 8120639541) (lf 1144040762276560998) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 9298167929425630068808) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 6051198665889813790732) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478164998020038606860) (lf 125353654517788) (lf 1062971565098647640) (lf 10478164998020038606860)) (node (lf 1135012671898681516) (lf 1035930175722176540) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 141302345490653) (lf 1112518859460280328) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 1062926485121859596) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1204363) (lf 3309861) (lf 84672327663636) (lf 1204363)) (node (lf 57727112224777) (lf 878307492130979886) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695949) (lf 9150368781461153497132) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 16577822828) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3227993) (lf 891797394520850458) (lf 1155211)) (node (lf 417827) (lf 954873085252239432) (lf 417827) (lf 417827)) (node (lf 51133264076821) (lf 9371954891426951331886) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056439) (lf 9127149576) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 3309953) (lf 120959567364166) (lf 10268893319)) (node (lf 1531963) (lf 7896161310237346398232) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 8486511196778003169364) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 8117261023746805940236) (lf 16846250171) (lf 16846250171))) (node (node (lf 14966841503) (lf 878300893987373086) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 1035944469373550620) (lf 12819325103) (lf 12819325103)) (node (lf 7047258211) (lf 666610813599121422) (lf 7047258211) (lf 7047258211)) (node (lf 141304358772929) (lf 9445795892225754628108) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 172037) (lf 3391797) (lf 108861583835156) (lf 172037)) (node (lf 8560118005452542083208) (lf 878304193998700596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 761933) (lf 8265042159511796252716) (lf 761933) (lf 761933)) (node (lf 13429788191944845590572) (lf 135804584968280) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 8707908122574102265882) (lf 81605370723245044522893318)) (node (lf 134702859460757) (lf 1026937272601968724) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215052822) (lf 9298023806540972556346) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566565) (lf 140746616209416) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 963877532842246168) (lf 140752253354076) (lf 10268893333)) (node (lf 33539064504365) (lf 783718697226534940) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 9298185957018279116896) (lf 69825498701915) (lf 69825498701915)) (node (lf 139105067180253) (lf 9395585036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11208532131) (lf 1144001176099864606) (lf 11208532131) (lf 11208532131)) (node (lf 17248559293) (lf 1135033558256893980) (lf 17248559293) (lf 17248559293)) (node (lf 1062977070778040484) (lf 1112479277846396948) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260675) (lf 7305604285601620901902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 8560280123490093989908) (lf 11208302727)) (node (lf 59927477723179) (lf 878307492936286266) (lf 59927477723179) (lf 59927477723179)) (node (lf 7449862223) (lf 8486511174787770613804) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 8190984947447971807240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 3342701) (lf 999889283538681892) (lf 14161240211)) (node (lf 1515671) (lf 1035951072684589152) (lf 1515671) (lf 1515671)) (node (lf 48934106505241) (lf 9298276011418640646208) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023543) (lf 8781650052977196253192) (lf 2023543) (lf 2023543))) (node (node (lf 981871590588432522) (lf 107213926793244) (lf 990900775847395398) (lf 981871590588432522)) (node (lf 95509714830349899516968988) (lf 1035922479140667420) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8265145767599913156766) (lf 1112470480947937288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 130851279847436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517145063587) (lf 1116985075893731368) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736546106405347334) (lf 8265096195010743402526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266394278) (lf 1112511164086730778) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326221) (lf 78071231496206) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286727) (lf 3195163) (lf 999877188910776334) (lf 286727)) (node (lf 6912598055) (lf 1026927928967725100) (lf 6912598055) (lf 6912598055)) (node (lf 15638012103) (lf 9298113868637915480104) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 2023512) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261243017) (lf 3195211) (lf 10335485978) (lf 110512261243017)) (node (lf 11142328850567594819598) (lf 1008913531800387648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 8412616113201252728878) (lf 5839167571) (lf 5839167571)) (node (lf 2105581) (lf 8117261021547782684680) (lf 2105581) (lf 2105581))) (node (node (lf 810731505810817156) (lf 3219847) (lf 1062971565098647594) (lf 810731505810817156)) (node (lf 8120639529) (lf 1144050657881211000) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 9371972920119112007752) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315186360) (lf 666609716570521612) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52228882915343) (lf 136348770959388) (lf 1153049056546455640) (lf 52228882915343)) (node (lf 4362592287) (lf 900825483422728220) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 1112473779751305228) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 8560280119092047478796) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597587) (lf 3424553) (lf 8117261028144852451348) (lf 1597587)) (node (lf 10920940896786378440712) (lf 963877534318641198) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679499) (lf 9297969755648862617644) (lf 1679499) (lf 1679499)) (node (lf 7449960491) (lf 17180917811) (lf 7449960491) (lf 7449960491))) (node (node (lf 1946263557) (lf 3244381) (lf 999883785980543002) (lf 1946263557)) (node (lf 1466531) (lf 1026930675532202056) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 9371972905825460846638) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 1044909887320309768) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 756688309610414104) (lf 130855172161606) (lf 10671546503)) (node (lf 105016045559963) (lf 9150548914451132366872) (lf 105016045559963) (lf 105016045559963)) (node (lf 105181121531399715726983244) (lf 8486529211176512684116) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727732019293) (lf 8781343810401557757964) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218043535) (lf 878307491057238046) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 1008923970718318620) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971941) (lf 738668407637180430) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249050849) (lf 81373390077966) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 127553281785876) (lf 11074084997)) (node (lf 32438613270563) (lf 963877534721294388) (lf 32438613270563) (lf 32438613270563)) (node (lf 6241755149) (lf 9298059827641410191404) (lf 6241755149) (lf 6241755149)) (node (lf 13429788191944442740780) (lf 135805524607064) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 927837191354310794) (lf 3391845) (lf 103365099356196) (lf 927837191354310794)) (node (lf 9002857885867424759956) (lf 1135023663659057236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 8412670162993851039802) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 8707754990291166740488) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1026927927625547800) (lf 140752387571806) (lf 12416393365)) (node (lf 68723570860077) (lf 1008898681950502940) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 9372063005305799114848) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719037) (lf 999876089398771724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1351717) (lf 878300894658461736) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 6346436652957855711262) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1112516661242298388) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 8559982882616152113166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 8560289130689348747284) (lf 13355835527)) (node (lf 59926403915789) (lf 963877535123947578) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827023) (lf 8486529189186280128556) (lf 1827023) (lf 1827023)) (node (lf 110621361574202983892762670) (lf 9445363544462503018504) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46731190542357) (lf 3285391) (lf 9445777891021384646692) (lf 46731190542357)) (node (lf 1466519) (lf 1135030264486920288) (lf 1466519) (lf 1466519)) (node (lf 53332287332377) (lf 8265096218100487585864) (lf 53332287332377) (lf 53332287332377)) (node (lf 974935) (lf 9445795890026731372552) (lf 974935) (lf 974935))) (node (node (lf 15944730714125) (lf 102263909990428) (lf 8781641079862801956934) (lf 15944730714125)) (node (lf 103916399665325) (lf 954858784151683100) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 74770213584904) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747966) (lf 8117414146134136815628) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 95119098552453) (lf 1144021519011135528) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 9298275992726942973982) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 16577232932) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 9530179598) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 8560280120191559106574) (lf 1138821)) (node (lf 15503532199) (lf 1135001673426501676) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325832) (lf 9298167911833444024360) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638241449) (lf 14898937907) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454317793297612932) (lf 3342667) (lf 129752707727386) (lf 7379454317793297612932)) (node (lf 130854635823270) (lf 1035935129564659776) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916691) (lf 9371846805035894243374) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 8781343808202534502408) (lf 958563) (lf 958563))) (node (node (lf 954862087049461892) (lf 3441021) (lf 12617187388) (lf 954862087049461892)) (node (lf 12416622745) (lf 7822194189957278826520) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 9372062992111659581512) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 8707529812508821061644) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579287) (lf 139647305891868) (lf 8781695135152958406748) (lf 10671579287)) (node (lf 8523341883) (lf 1008916274136809500) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 16577036300) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238152835136) (lf 8560289126291302236172) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 872488965) (lf 3195179) (lf 8781343814799604269076) (lf 872488965)) (node (lf 128104447402121) (lf 1026927929101942830) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695883) (lf 8412553061706957799468) (lf 1695883) (lf 1695883)) (node (lf 16040943843) (lf 891816085010481203) (lf 16040943843) (lf 16040943843))) (node (node (lf 112159649513604) (lf 3162463) (lf 8191345245313766752282) (lf 112159649513604)) (node (lf 93091568025198314593337380) (lf 1117002671837872200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 7084387492795500675124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859763) (lf 103363220307976) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 878297595049787416) (lf 15570108504) (lf 1253401)) (node (lf 9224227824150620029082) (lf 954849988058529820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218709) (lf 9372081013107238862932) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 6936714439023520940044) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15101075615) (lf 1008893187278503966) (lf 15101075615) (lf 15101075615)) (node (lf 11806492703664705601592) (lf 1117015860944044060) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 107598678076773038304280612) (lf 12013649934) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249018049) (lf 8117234003248553295886) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3506487) (lf 8117414150532183326740) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 1026927929504596020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679501) (lf 8412670155297269645356) (lf 1679501) (lf 1679501)) (node (lf 16980484325) (lf 5239505895649074839560) (lf 16980484325) (lf 16980484325))) (node (node (lf 18253725704) (lf 3457383) (lf 122056797306916) (lf 18253725704)) (node (lf 466983) (lf 1026938372113596502) (lf 466983) (lf 466983)) (node (lf 53332287348821) (lf 9371900854828492554298) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114389) (lf 999873890375893000) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 130857722298476) (lf 1269787)) (node (lf 68723839311925) (lf 1134999473395925020) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 9372063007504822370404) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527069) (lf 1152998479011069964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528357437477) (lf 900827139132686376) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459212463857270788) (lf 7895981169550786134046) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 108203214755541699262988326) (lf 10335182874) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260681) (lf 6936714440123032567822) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3195205) (lf 9445777882225291624468) (lf 1122313)) (node (lf 103915460010125) (lf 1026927929907249210) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 9298276000423524368428) (lf 16040714439) (lf 16040714439)) (node (lf 17114718439) (lf 5682263782215928414216) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 720938) (lf 83418980732527781374738436)) (node (lf 1368215) (lf 1117018061242564708) (lf 1368215) (lf 1368215)) (node (lf 66526963769417) (lf 9298113886230101524552) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023639) (lf 7305550241306580729868) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 109960491499548) (lf 9445777909713082318918) (lf 51129237069837)) (node (lf 139101174472885) (lf 1135002771930857500) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329689) (lf 9127780360) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445881521099734106334) (lf 8191246158425383026700) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229502117) (lf 878300894926897196) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 8412490009113151242280) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 2023466) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 129751902421006) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8707863079980758712334) (lf 1138823)) (node (lf 15503581351) (lf 878300895061114926) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 9150620980841263448104) (lf 745551) (lf 745551)) (node (lf 16712016041) (lf 15570722920) (lf 16712016041) (lf 16712016041))) (node (node (lf 106507) (lf 3408215) (lf 846761398247063578) (lf 106507)) (node (lf 1071961176664227982) (lf 1135014321366990912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 8412724199592309817390) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 738665111585325064) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 3383707) (lf 129754989428796) (lf 5838675991)) (node (lf 16711688377) (lf 7896107267041817853976) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 9150548947436481200212) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 84671790792716) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546511) (lf 878296495940796446) (lf 8781713150650979549278) (lf 10671546511)) (node (lf 12953575611) (lf 1135017065582231580) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 1112516660705427468) (lf 15772475619) (lf 15772475619)) (node (lf 17249067257) (lf 8707908114877520871436) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 738671708655091732) (lf 1409392645)) (node (lf 128105521160329) (lf 1116999921649516590) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794187) (lf 9298023798844391161900) (lf 1794187) (lf 1794187)) (node (lf 59930565189677) (lf 1062958370958917683) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 2080497671) (lf 3293535) (lf 9445723842328297963546) (lf 2080497671)) (node (lf 103916265447573) (lf 1144024269602144328) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7896107282434980642868) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 122054918258696) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330573028832560988180) (lf 878307490654584856) (lf 122060555403356) (lf 10330573028832560988180)) (node (lf 35738222026805) (lf 1116979577059786780) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520908) (lf 9298167937122211463254) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852565098911132447113276) (lf 8560027917512914272268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15033958558) (lf 1116979578335592478) (lf 15033958558) (lf 15033958558)) (node (lf 1441222253865304120) (lf 1117018059967332380) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 134705812644005) (lf 1112497969141694478) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162371) (lf 8781316789903305113614) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 990873288056700948) (lf 4764917767)) (node (lf 33538124898341) (lf 1135006071473012788) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 8412679162496524402732) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 6936606350433440595976) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 3342697) (lf 140748495257636) (lf 10134659219)) (node (lf 93696104730989123072213014) (lf 1135024766928781398) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287348809) (lf 9371846814931498893376) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 8707854069482969071624) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590831888008332066826) (lf 107212987154460) (lf 990895278289256508) (lf 85232590831888008332066826)) (node (lf 33538661785629) (lf 900814488306286620) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862815) (lf 135800021213210) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 120955675049996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274378863047984037892) (lf 1008913530189774888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7822320294045380313118) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1112497969947000858) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195149) (lf 8560027918612425900046) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 738675007189975066) (lf 40134926082057)) (node (lf 103365704188044) (lf 1135009370007896122) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714383) (lf 8412526041208705155118) (lf 16040714383) (lf 16040714383)) (node (lf 140203773485231) (lf 7305577260705321746440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371656237060) (lf 3375481) (lf 15838576682) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1144039659006836836) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584173128) (lf 9150548940839411433544) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950943288) (lf 8559928838321111941132) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 117657073008668) (lf 1062970465587003480) (lf 51131384569877)) (node (lf 9298023808194401697964) (lf 864793387331960860) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1585337444088922204) (lf 1112497968739041288) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9408965512754617893054) (lf 9445624755439914237964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855906) (lf 878307491996762156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528713) (lf 7822320299542938452008) (lf 4899528713) (lf 4899528713)) (node (lf 66527500738601) (lf 12616958003) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293461) (lf 846754801177296910) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 8781541969884674048014) (lf 155653)) (node (lf 1368103) (lf 1008900883859898412) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 7896161319033439420456) (lf 5973286921) (lf 5973286921)) (node (lf 13282196222757233557544) (lf 16577511494) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 92919001325701) (lf 3293511) (lf 990876586591207450) (lf 92919001325701)) (node (lf 1433647) (lf 954870336271843392) (lf 1433647) (lf 1433647)) (node (lf 1843405) (lf 7822320302841473335342) (lf 1843405) (lf 1843405)) (node (lf 1958121) (lf 84671522357256) (lf 1958121) (lf 1958121))) (node (node (lf 117108257235077) (lf 3506553) (lf 120952453791786) (lf 117108257235077)) (node (lf 4362543145) (lf 1135043454868357240) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 9371954905720602493000) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 81373255860236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164998020038557708) (lf 125357412614172) (lf 1153043558988234840) (lf 10478164998020038557708)) (node (lf 1564735) (lf 1116994970222805020) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 1112467182681440268) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 1071933684510818316) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335435) (lf 3326245) (lf 6936669407425293664276) (lf 1335435)) (node (lf 10920940896786378440740) (lf 900827139535339566) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679555) (lf 6862999537914772619308) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 15972810803) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3277145) (lf 8191246166121964421146) (lf 1171595)) (node (lf 417811) (lf 963880284506996808) (lf 417811) (lf 417811)) (node (lf 5973385237) (lf 8486529190285791756334) (lf 5973385237) (lf 5973385237)) (node (lf 2023651) (lf 74772696612872) (lf 2023651) (lf 2023651))) (node (node (lf 14429659287) (lf 83572212072472) (lf 122059079008326) (lf 14429659287)) (node (lf 33539064422427) (lf 8265096191712208519192) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555767837) (lf 9150593983432754987092) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 8191048000041778364428) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421577519247) (lf 837756401438113822) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 1117009263874179100) (lf 12819325087) (lf 12819325087)) (node (lf 7315693667) (lf 666610818162524174) (lf 7315693667) (lf 7315693667)) (node (lf 17249050873) (lf 9445804899425009385484) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 303109) (lf 3424565) (lf 9932832788) (lf 303109)) (node (lf 1044936279962468488) (lf 878307492533633076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 893005) (lf 8412616112101741101100) (lf 893005) (lf 893005)) (node (lf 13429720636300764741676) (lf 127550328864819) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 3490145) (lf 9445777885523826507802) (lf 783713206178758790)) (node (lf 134702322458773) (lf 1026937276360065108) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 8486403096093294919738) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 891787498916200456) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122774184073) (lf 1008889888743620632) (lf 127558247841886) (lf 84122774184073)) (node (lf 33539064504349) (lf 837761893560287260) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034719) (lf 9298194964217533874272) (lf 53332690034719) (lf 53332690034719)) (node (lf 139105067180221) (lf 891789696731267084) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15235063971) (lf 1144021518340046878) (lf 15235063971) (lf 15235063971)) (node (lf 17248559289) (lf 1135043453861691420) (lf 17248559289) (lf 17248559289)) (node (lf 1099005867797004452) (lf 9932529684) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293443) (lf 693632413846421518) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 8707854076080038838292) (lf 13355786375)) (node (lf 59926403964941) (lf 900827140340645946) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989263) (lf 9150593961442522431532) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538450182222) (lf 8559919828922833928200) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 1062939679261392932) (lf 7748434236364146507923)) (node (lf 2023609) (lf 1117015862219309152) (lf 2023609) (lf 2023609)) (node (lf 66526426882073) (lf 9372062987713613070400) (lf 66526426882073) (lf 66526426882073)) (node (lf 991351) (lf 8707908112678497615880) (lf 991351) (lf 991351))) (node (node (lf 981886983952621706) (lf 95666840125468) (lf 1044943972181147718) (lf 981886983952621706)) (node (lf 106115557187765) (lf 1116987273641295900) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 693629112828510216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 140746884644876) (lf 2089087) (lf 2089087))) (node (node (lf 125905424130211) (lf 1116999921246863400) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 9150539910550412492830) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 1112516661644951578) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162383) (lf 1152999578522697742) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 1044913185855569934) (lf 286739)) (node (lf 11342766243) (lf 1035935128222482476) (lf 11342766243) (lf 11342766243)) (node (lf 13490512009) (lf 8265105207707556298792) (lf 13490512009) (lf 13490512009)) (node (lf 15638257833) (lf 14764703795) (lf 15638257833) (lf 15638257833))) (node (node (lf 756688309476966532) (lf 3244363) (lf 120956614574106) (lf 756688309476966532)) (node (lf 131403384938639) (lf 1026926277485690944) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470404365078758055954) (lf 8486403089496225153070) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2105577) (lf 8191047997842755108872) (lf 2105577) (lf 2105577))) (node (node (lf 954846693886673028) (lf 3375485) (lf 1062977062656868394) (lf 954846693886673028)) (node (lf 8120639513) (lf 1144052853146370172) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 9150620998433449492552) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 8117234002149041668108) (lf 2056315) (lf 2056315))) (node (node (lf 10551816850382935736334) (lf 136352529055772) (lf 1071986461069115480) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 954868679756480540) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 9395658764) (lf 1843421) (lf 1843421)) (node (lf 70926889590849) (lf 8707854071681992327180) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597603) (lf 3457321) (lf 8191048004439824875540) (lf 1597603)) (node (lf 10920940896786378424328) (lf 1008901983371526190) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1695939) (lf 7084387488397454164012) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 17181335680) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020136461) (lf 3277149) (lf 1044919782925336602) (lf 3020136461)) (node (lf 1466515) (lf 1026930679290298440) (lf 1466515) (lf 1466515)) (node (lf 134705007206549) (lf 9150620984139798331438) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056403) (lf 1062924286098227208) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 878294296514854936) (lf 140750776959046) (lf 14429708439)) (node (lf 138001394393243) (lf 9150593950447406153752) (lf 138001394393243) (lf 138001394393243)) (node (lf 105180088500219139439820828) (lf 9150611997831264501844) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926889558109) (lf 9445426597056309575692) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 1144031961552699420) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 738668412200583182) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 6936642382528994508814) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 129752305074196) (lf 10000375941)) (node (lf 58827831877675) (lf 1008905281906409524) (lf 58827831877675) (lf 58827831877675)) (node (lf 7315496973) (lf 9371846803936382615596) (lf 7315496973) (lf 7315496973)) (node (lf 15906726117) (lf 1112516666074136668) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574514024582) (lf 3457381) (lf 108862657576996) (lf 7600842271574514024582)) (node (lf 9002839869819446395028) (lf 1135023667417153620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 8486457139288823463994) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 8781541966586139164680) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094446217) (lf 1116976279800709144) (lf 129757942218856) (lf 101715094446217)) (node (lf 68723570860061) (lf 1026913080728420380) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 9372081019704308629600) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 1044912086343565324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 29139809902627) (lf 837761898996252712) (lf 29139809902627) (lf 29139809902627)) (node (lf 1859779) (lf 7822176178857304195102) (lf 1859779) (lf 1859779)) (node (lf 57731273482311) (lf 1062947928283119636) (lf 57731273482311) (lf 57731273482311)) (node (lf 3547567) (lf 9445426598155821203470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 9445732846229017837588) (lf 13355901063)) (node (lf 59927477723149) (lf 1008908580441292858) (lf 59927477723149) (lf 59927477723149)) (node (lf 1958095) (lf 9150611975841031946284) (lf 1958095) (lf 1958095)) (node (lf 16040943847) (lf 5460875831733246869512) (lf 16040943847) (lf 16040943847))) (node (node (lf 46732801155093) (lf 3309935) (lf 9445795905419894161444) (lf 46732801155093)) (node (lf 1564839) (lf 1144037459983581280) (lf 1564839) (lf 1564839)) (node (lf 66526426865737) (lf 8412670170690432434248) (lf 66526426865737) (lf 66526426865737)) (node (lf 2040055) (lf 9445804897225986129928) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025429) (lf 107214866432028) (lf 8560289158177139441734) (lf 33537051025429)) (node (lf 139100906021045) (lf 1008901980485435420) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 135798813179912) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 8781496932788888633356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692598437) (lf 783720902490964012) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 6862963506918730334248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1112497970618089508) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440913) (lf 120955809267726) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 8781641049076476379150) (lf 1204357)) (node (lf 11745419427) (lf 1135014320024813612) (lf 11745419427) (lf 11745419427)) (node (lf 647245) (lf 8486529186987256873000) (lf 647245) (lf 647245)) (node (lf 136904835899593) (lf 14899634270) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812294652502150) (lf 3162451) (lf 130852219371546) (lf 900812294652502150)) (node (lf 130853629116558) (lf 1116998270033264704) (lf 130853629116558) (lf 130853629116558)) (node (lf 14698602707) (lf 8265096203806836424750) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 9445426594857286320136) (lf 958515) (lf 958515))) (node (node (lf 954862087250813060) (lf 3506557) (lf 120958896275516) (lf 954862087250813060)) (node (lf 16711622837) (lf 7895981166252251250712) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 9372081006510169096264) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 8781316788803793485836) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579279) (lf 139651063988252) (lf 9445804943405474496604) (lf 10671579279)) (node (lf 4228243487) (lf 1026930672914726940) (lf 4228243487) (lf 4228243487)) (node (lf 7181492323) (lf 1112492471449255948) (lf 7181492323) (lf 7181492323)) (node (lf 17249067261) (lf 8707863078881247084556) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 9445426601454356086804) (lf 1409359877)) (node (lf 101716168319113) (lf 1035923581135798318) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 9297996777246626889772) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 1112510066856788028) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3211615) (lf 8560280126788628873242) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1135017066589290568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134154714497172) (lf 9297996781644673400884) (lf 134154714497172) (lf 134154714497172)) (node (lf 1728691) (lf 108860778528776) (lf 1728691) (lf 1728691))) (node (node (lf 48929945329673) (lf 878300893584719896) (lf 15838576728) (lf 48929945329673)) (node (lf 1126003273486450842) (lf 963857187447488540) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344076) (lf 8412724221582542372950) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68726792364093) (lf 738667310608580620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15101075609) (lf 1008913529518686238) (lf 15101075609) (lf 15101075609)) (node (lf 11806492703664705601592) (lf 1135030259721961500) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108474425509) (lf 9530433550) (lf 128108474425509) (lf 128108474425509)) (node (lf 141303956119745) (lf 8191020979543525720078) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 891794095985967124) (lf 1006706695)) (node (lf 90068884532266470469812234) (lf 1035935128759353396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611405) (lf 9150539918246993887276) (lf 15906611405) (lf 15906611405)) (node (lf 15906676941) (lf 5682227753418909384712) (lf 15906676941) (lf 15906676941))) (node (node (lf 18253709320) (lf 3539303) (lf 127554355527716) (lf 18253709320)) (node (lf 466967) (lf 1026938375871692886) (lf 466967) (lf 466967)) (node (lf 48934106603593) (lf 9298167921729048674362) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712114357) (lf 1044909887320686600) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 1143997877564981272) (lf 140753327095916) (lf 32437673631771)) (node (lf 35738221912093) (lf 810742494416699420) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424395685918) (lf 9372081021903331885156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527037) (lf 103363488743436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894308389) (lf 954870334661230632) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221259950292996) (lf 8264916051025648255006) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 108203214782563847118569510) (lf 12013748250) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293449) (lf 7305649321597894688782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751668233) (lf 3227973) (lf 90170288537626) (lf 2751668233)) (node (lf 130304812884133) (lf 1035935129162006586) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 9372062976718496792620) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 6051198663690790535176) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371656237074) (lf 3391859) (lf 14764703786) (lf 83418980840616371656237074)) (node (lf 2023591) (lf 1117018065000661092) (lf 2023591) (lf 2023591)) (node (lf 53332287234073) (lf 9371900862525073948744) (lf 53332287234073) (lf 53332287234073)) (node (lf 2039929) (lf 639588118806249484) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569883) (lf 109964249595932) (lf 8781713137456840015942) (lf 51131384569883)) (node (lf 139101174472877) (lf 837768490630152220) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313305) (lf 16577003528) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445881521099734106302) (lf 8560181039900245147660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905692565637) (lf 837764098019508268) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 7822257249148155150376) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 108856349188138) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195157) (lf 130851414065166) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8781650056275731136526) (lf 1204359)) (node (lf 15503515783) (lf 837765197531136046) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 9298275998224501112872) (lf 876623) (lf 876623)) (node (lf 15638012073) (lf 16577790056) (lf 15638012073) (lf 15638012073))) (node (node (lf 122891) (lf 3473751) (lf 8117414153830718210074) (lf 122891)) (node (lf 1466419) (lf 1144019867797536832) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8486511175887282241582) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8117306057544056471560) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 3441023) (lf 130854501072956) (lf 5838725143)) (node (lf 12416524441) (lf 8265042148516679974936) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 9298122900026426048596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 6936669403027247153164) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966579351) (lf 783713205909569566) (lf 9445795942803289505896) (lf 14966579351)) (node (lf 12953575599) (lf 1144024264971190300) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 1062926485121556492) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969537) (lf 8781695091172493295628) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 8707601874500905631764) (lf 2483134469)) (node (lf 828755251310133384) (lf 1135002772938129454) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925259) (lf 9371810775139363586092) (lf 1925259) (lf 1925259)) (node (lf 68726792478765) (lf 1112518863621029958) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3154239495) (lf 3318163) (lf 8560289133987883630618) (lf 3154239495)) (node (lf 101716973625493) (lf 963886881576763476) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 9371846808334429126708) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 127552476479496) (lf 8121131109) (lf 8121131109))) (node (node (lf 84628054252196339615170568) (lf 900803497686532120) (lf 127558113624156) (lf 84628054252196339615170568)) (node (lf 35738222026797) (lf 1134993975837704220) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763703500) (lf 9371954913417183887446) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 114852675792886373586534460) (lf 8707601870102859120652) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123158188507288) (lf 1116999920575774750) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953575613) (lf 1135032458745249820) (lf 12953575613) (lf 12953575613)) (node (lf 134706081079461) (lf 1044913185855266830) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195139) (lf 9445399576558056931342) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 1044916484390453268) (lf 4765048839)) (node (lf 24741897609229) (lf 1135014320561684532) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9150548925446248644652) (lf 6375989319) (lf 6375989319)) (node (lf 9298226494919463764140) (lf 7305541231908302716936) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 3178861) (lf 891802892078989348) (lf 10403094675)) (node (lf 1515699) (lf 1144031966183538774) (lf 1515699) (lf 1515699)) (node (lf 66526963769431) (lf 9150593972437638709312) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547861) (lf 8781641045777941495816) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957989897477251082) (lf 92368305192988) (lf 8560280145480326545468) (lf 85232590957989897477251082)) (node (lf 68723570810925) (lf 954857684640038940) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 2023475) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131196) (lf 122055186694156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044026257412) (lf 1026913083346157608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 8486403080700132130846) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 84668301336602) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244301) (lf 8707601871202370748430) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869319544422404) (lf 3162439) (lf 8117306067439661121562) (lf 79791760605869319544422404)) (node (lf 129754989961380) (lf 1135014320964337722) (lf 129754989961380) (lf 129754989961380)) (node (lf 15101190345) (lf 8486313017503677579310) (lf 15101190345) (lf 15101190345)) (node (lf 140203773255855) (lf 666607517547266056) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516071190675) (lf 3408249) (lf 15972810794) (lf 99516071190675)) (node (lf 4362543157) (lf 1144039662764933220) (lf 4362543157) (lf 4362543157)) (node (lf 103971162662587912732344344) (lf 9371909869724328706120) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 113643749955258445950812216) (lf 8707502790911056789516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 117660831105052) (lf 1071977664975962200) (lf 51131384569869)) (node (lf 1135012671898730676) (lf 954865381221548060) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1585337444088922200) (lf 74772696686600) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2105473) (lf 990868890010189836) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 900827139401121836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745223) (lf 8412616109902717845544) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139051561) (lf 12617932860) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375385) (lf 891790797451083790) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3522841) (lf 9445624756539425865742) (lf 90119)) (node (lf 3154452519) (lf 1008913530458210348) (lf 3154452519) (lf 3154452519)) (node (lf 7047028745) (lf 8265096200508301541416) (lf 7047028745) (lf 7047028745)) (node (lf 15638257893) (lf 720947) (lf 15638257893) (lf 15638257893))) (node (node (lf 110511187370117) (lf 3342663) (lf 103364428267546) (lf 110511187370117)) (node (lf 61026049810447) (lf 963877535526600768) (lf 61026049810447) (lf 61026049810447)) (node (lf 1843401) (lf 7896107279136445759534) (lf 1843401) (lf 1843401)) (node (lf 2105583) (lf 6936669400828223897608) (lf 2105583) (lf 2105583))) (node (node (lf 117110136316053) (lf 3539321) (lf 129749620555818) (lf 117110136316053)) (node (lf 4362543129) (lf 1135043458626453624) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 8486529204579442917448) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 6936642381429482881036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 126453166161948) (lf 1062977062656868440) (lf 1302559)) (node (lf 4362592315) (lf 1135009369000722460) (lf 4362592315) (lf 4362592315)) (node (lf 1843423) (lf 1112470481216372748) (lf 1843423) (lf 1843423)) (node (lf 70927023808577) (lf 1152998479011446796) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597579) (lf 3375401) (lf 7305604288900155785236) (lf 1597579)) (node (lf 10920940888539839889416) (lf 954858787842981934) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1794253) (lf 7084360466799689891884) (lf 1794253) (lf 1794253)) (node (lf 8255283307) (lf 15973376110) (lf 8255283307) (lf 8255283307))) (node (node (lf 1269899) (lf 3178845) (lf 8560181047596826542106) (lf 1269899)) (node (lf 1482931) (lf 1008916277022687304) (lf 1482931) (lf 1482931)) (node (lf 6241820693) (lf 9150611976940543574062) (lf 6241820693) (lf 6241820693)) (node (lf 2023635) (lf 990866690986557448) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 107212584484888) (lf 127556637229126) (lf 10671546515)) (node (lf 94905178124558541550665770) (lf 9150539907251877609496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 9298167936022699835476) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372081034554964132026) (lf 8559982881516640485388) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031887) (lf 878304192522305566) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 1135023662652096540) (lf 17114325179) (lf 17114325179)) (node (lf 6778806309) (lf 693632411363393550) (lf 6778806309) (lf 6778806309)) (node (lf 141304224751841) (lf 5682263785514463297550) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 120956211920916) (lf 9463472261)) (node (lf 1044936279962452104) (lf 900827139937992756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 630797) (lf 8486403088396713525292) (lf 630797) (lf 630797)) (node (lf 13429788191944845393964) (lf 135805256138840) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 927828394254614662) (lf 3514795) (lf 11006197796) (lf 927828394254614662)) (node (lf 6936804533563976614036) (lf 1035944475614822484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 9371846811632964010042) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8117459179931387346952) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 1008913529116033048) (lf 129757271130206) (lf 10268893321)) (node (lf 68723570860085) (lf 900812289282998300) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 9371981940512506298464) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067049149) (lf 76971719868428) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15235080355) (lf 878296496611885096) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231151800) (lf 1144050653250650140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260004) (lf 16577101844) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 8117261024846317568014) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 8781641052375011262484) (lf 10134610055)) (node (lf 33538124849165) (lf 954865384912748602) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 9298167914032467279916) (lf 7449731087) (lf 7449731087)) (node (lf 13503516619794991923246) (lf 8707493781512778776584) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 3211631) (lf 8707863092075386617892) (lf 1220629)) (node (lf 1564851) (lf 1117015865977405536) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 9372081002112122585152) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040503) (lf 8781695088973470040072) (lf 1040503) (lf 1040503))) (node (node (lf 981886983751221386) (lf 107214061027356) (lf 1062958370959065158) (lf 981886983751221386)) (node (lf 106115557187757) (lf 1135001672419213340) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161129118) (lf 738665109102297096) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023726687) (lf 7305757406889440149516) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229436579) (lf 1134999474403246120) (lf 125906229436579) (lf 125906229436579)) (node (lf 118210990497927) (lf 9298113863140357341214) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 11006271524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211535) (lf 103363622961166) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9518673074317735018500) (lf 3277083) (lf 1152999578523074574) (lf 9518673074317735018500)) (node (lf 11745435815) (lf 1116987274916986924) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 8412724196293774934056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016101) (lf 14765416540) (lf 16712016101) (lf 16712016101))) (node (node (lf 900803497552822404) (lf 3260747) (lf 122056126218266) (lf 900803497552822404)) (node (lf 131404458745999) (lf 1026927930309902400) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 9150485876150976970798) (lf 14430150867) (lf 14430150867)) (node (lf 140753462198504) (lf 8559982879317617229832) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 954862087250813074) (lf 3391869) (lf 1153049056546455594) (lf 954862087250813074)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 9371981927318366765128) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 8191020978444014092300) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 138547794247708) (lf 8781650099156684619868) (lf 10551960982613777399830)) (node (lf 4228341807) (lf 1026926274868150300) (lf 4228341807) (lf 4228341807)) (node (lf 17248821469) (lf 12013633548) (lf 17248821469) (lf 17248821469)) (node (lf 70926889394241) (lf 8781641047976964751372) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7158066364012550996100) (lf 3522857) (lf 8559982885914686996500) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1008913530592428078) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 7379535393577343860780) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 17180917879) (lf 15906726115) (lf 15906726115))) (node (node (lf 5167620109) (lf 3293533) (lf 1062934181703254042) (lf 5167620109)) (node (lf 1482805) (lf 1035937878545055816) (lf 1482805) (lf 1482805)) (node (lf 134155184283858) (lf 9298194936729743179822) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 1071931485487185928) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 774702708119928856) (lf 14764703832) (lf 14429642887)) (node (lf 855787295844221082) (lf 756691601501437980) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105181121531399715726917660) (lf 9298185950421209350228) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926889492573) (lf 738667307521572876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953313433) (lf 954870333990141982) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 1026943867054456860) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1112479277443743758) (lf 7852630117) (lf 7852630117)) (node (lf 141304224555201) (lf 7305577264003856629774) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 130851816718356) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1008913530995081268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1810637) (lf 7896161321232462676012) (lf 1810637) (lf 1810637)) (node (lf 16980484331) (lf 1112518865231642718) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739465) (lf 3359079) (lf 11006574628) (lf 1006739465)) (node (lf 9002857884217955877012) (lf 1144030866671910996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 9150539925943575281722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 9445624753240890982408) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 130857453863016) (lf 12416393353)) (node (lf 35738221977645) (lf 1035920280117379100) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664186958) (lf 9150621013826612281444) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653501) (lf 1062926485121482764) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528088969251) (lf 878307491728326696) (lf 55528088969251) (lf 55528088969251)) (node (lf 6778691657) (lf 9297915704756752678942) (lf 6778691657) (lf 6778691657)) (node (lf 61029942616135) (lf 1112518860265586708) (lf 61029942616135) (lf 61029942616135)) (node (lf 3383707) (lf 738668407033200654) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 8707908119275567382548) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 1008913531397734458) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1695887) (lf 9298185928430976794668) (lf 1695887) (lf 1695887)) (node (lf 17114718443) (lf 78074452492296) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 3342703) (lf 12616957994) (lf 46732801187861)) (node (lf 1564823) (lf 1144037463741677664) (lf 1564823) (lf 1564823)) (node (lf 48933972287513) (lf 8486457146985404858440) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089207) (lf 5682236762817187397644) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069845) (lf 105562444922908) (lf 8707908146763358076998) (lf 51129237069845)) (node (lf 139100906021037) (lf 1026916379263352860) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051161) (lf 9127223304) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358756543) (lf 891789697939456012) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517145063557) (lf 878297596391964716) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 7379472340983537303592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 417834) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457297) (lf 122055320911886) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 9445723835731228196878) (lf 1335429)) (node (lf 15503515811) (lf 1144008872681259052) (lf 15503515811) (lf 15503515811)) (node (lf 745549) (lf 9150611973642008690728) (lf 745549) (lf 745549)) (node (lf 136904835899561) (lf 16577708126) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812294652502148) (lf 3391829) (lf 140747824168986) (lf 900812294652502148)) (node (lf 130854635823246) (lf 1116999922857476160) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430134419) (lf 9150539919346505515054) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 90169080578056) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 3539325) (lf 122058407919676) (lf 1237015)) (node (lf 12953526441) (lf 8412490000317058220056) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 8265105231896812109908) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 9445399575458545303564) (lf 16980599019) (lf 16980599019))) (node (node (lf 12819095707) (lf 878294296917508126) (lf 8707908159957497610334) (lf 12819095707)) (node (lf 8523341871) (lf 1035937872303685660) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 135799081992204) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002337) (lf 8781650055176219508748) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 90169885884436) (lf 2483101701)) (node (lf 128105521160357) (lf 1035935128356700206) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925315) (lf 8265006130714777223212) (lf 1925315) (lf 1925315)) (node (lf 1126030764565946594) (lf 108857557303347) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 112161729912970) (lf 3244383) (lf 8707854079378573721626) (lf 112161729912970)) (node (lf 93091568007182266614972436) (lf 1135017070347386952) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098999269653364884) (lf 9298023803242437673012) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056518695862450) (lf 9127526408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428896601853558792) (lf 837753102903230488) (lf 15972810840) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 1008893184392282140) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197329612) (lf 8486511197877514797142) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 114852675792889672658419772) (lf 8117306059743079727116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12886196376) (lf 1026907585788018718) (lf 12886196376) (lf 12886196376)) (node (lf 1441222253865320508) (lf 1144037459110920220) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 130307497681061) (lf 16577052686) (lf 130307497681061) (lf 130307497681061)) (node (lf 17248821441) (lf 8559955861018387841038) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 8117459186528457113620) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 1116991672963498036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 9298113870836938735660) (lf 14832738445) (lf 14832738445)) (node (lf 15906676909) (lf 630578717441228808) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 3211625) (lf 129753378816036) (lf 1204243)) (node (lf 516135) (lf 1035945575126450262) (lf 516135) (lf 516135)) (node (lf 66526426882133) (lf 9298276008120105762874) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 1071931485487562760) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673615379) (lf 1144021517937393688) (lf 140753461313646) (lf 32437673615379)) (node (lf 68723839311917) (lf 837764092583575580) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862871) (lf 9372081032898448162936) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 108861046964236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894341157) (lf 963877533915988008) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221260487163908) (lf 9371720695450234617886) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 131407277777095) (lf 16577151002) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326217) (lf 738668410120208398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151881) (lf 3260741) (lf 6936714446720102334490) (lf 4899151881)) (node (lf 130303739076749) (lf 1116994971498381370) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 9372080991117006307372) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 81372987424776) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 14898937898) (lf 83418980840614172431630340)) (node (lf 2023575) (lf 1135032459752079460) (lf 2023575) (lf 2023575)) (node (lf 66526963769369) (lf 8265105225299742343240) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926621024345) (lf 8117206980551277395980) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 33537050976269) (lf 116557561364508) (lf 999920069864292440) (lf 33537050976269)) (node (lf 139100905971885) (lf 864790088797028380) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348696) (lf 846751500763291656) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 8707754992490189996044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229436549) (lf 878304193461829676) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973286983) (lf 9297996775047603634216) (lf 5973286983) (lf 5973286983)) (node (lf 57731273269289) (lf 135804450734122) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227925) (lf 140747018862606) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 8707908115977032499214) (lf 1335431)) (node (lf 8486285992611741450374) (lf 878304193596047406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 7379481350381815316524) (lf 876635) (lf 876635)) (node (lf 136904835670185) (lf 15838576691) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 221195) (lf 3490135) (lf 8707709964190497603610) (lf 221195)) (node (lf 434227) (lf 1144021520621748288) (lf 434227) (lf 434227)) (node (lf 5973385299) (lf 9150593962542034059310) (lf 5973385299) (lf 5973385299)) (node (lf 2007251) (lf 8781388844198808289288) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 3506559) (lf 140750105870396) (lf 10268893331)) (node (lf 16711622825) (lf 9150485864056349065240) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 9371909876321398472788) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 7305604284502109274124) (lf 17114816731) (lf 17114816731))) (node (node (lf 12819095695) (lf 878297595452440606) (lf 12819095695) (lf 12819095695)) (node (lf 12953575583) (lf 1008922871206674460) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 1062926485860220940) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249067233) (lf 9445777877827245113356) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 106501) (lf 3440943) (lf 9932455956) (lf 106501)) (node (lf 1044936279962468516) (lf 1135014320159031342) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8634058124478226382986) (lf 7822320301741961707564) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792429613) (lf 120952453791795) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154370575) (lf 3342687) (lf 8707863086577828479002) (lf 3154370575)) (node (lf 103915996881045) (lf 1008922874092453972) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 7896161325630509187124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131093) (lf 129751499767816) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330573028832560988168) (lf 900827138058944536) (lf 129757136912476) (lf 10330573028832560988168)) (node (lf 35738222026781) (lf 1144001175226662940) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471756) (lf 9371981935014948159574) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224768221) (lf 8781388846397831544844) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15033958552) (lf 1134993976845107230) (lf 15033958552) (lf 15033958552)) (node (lf 17248559295) (lf 1144039658134208540) (lf 17248559295) (lf 17248559295)) (node (lf 1099008067021611234) (lf 1044913186862333966) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3227907) (lf 84671925010446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 1062930883168370708) (lf 9597689991)) (node (lf 59926403964965) (lf 1144021519816441908) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 9371909854331165917228) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 630578720528236552) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3244397) (lf 8191246171619522560036) (lf 14161191059)) (node (lf 1564857) (lf 1026943869671735392) (lf 1564857) (lf 1564857)) (node (lf 53332287348761) (lf 9298167925027583557696) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 8560289124092278980616) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590957988797898440714) (lf 107213658325020) (lf 8707854098070271393852) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 1008900880973791260) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 135805524607027) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 127552744914956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044227608580) (lf 1026927928699289640) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736550504854519879) (lf 9371846796239801221150) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407143297191) (lf 135800021516314) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 9529802766) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92919001325703) (lf 3211591) (lf 8707601877799440515098) (lf 92919001325703)) (node (lf 129753983254668) (lf 1144021520219095098) (lf 129753983254668) (lf 129753983254668)) (node (lf 1695945) (lf 7379562416274619760686) (lf 1695945) (lf 1695945)) (node (lf 9372022478413690945710) (lf 8191020976244990836744) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108257235091) (lf 3424633) (lf 17180917802) (lf 117108257235091)) (node (lf 3825639465) (lf 1117019164512288870) (lf 3825639465) (lf 3825639465)) (node (lf 103972048137830297584074776) (lf 8486511190180933402696) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 113643491687329514818043960) (lf 9445372553860781031436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478020865789331144716) (lf 123154631229468) (lf 1153042459476590680) (lf 10478020865789331144716)) (node (lf 1135012671898730668) (lf 1008908577555300380) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1585337444088905816) (lf 999873890375589896) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 70927023841401) (lf 999876089399148556) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526037914533249156) (lf 954857688331354156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964745) (lf 8486403086197690269736) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 16577429564) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408153) (lf 8117459183229922230286) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 990869989521817614) (lf 155655)) (node (lf 6912548903) (lf 1026915282369413164) (lf 6912548903) (lf 6912548903)) (node (lf 57730333745161) (lf 8412670153098246389800) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016103) (lf 1466456) (lf 16712016103) (lf 16712016103))) (node (node (lf 110512261111941) (lf 3162443) (lf 108861986488346) (lf 110512261111941)) (node (lf 11142112669538808283150) (lf 1008911878976176192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 123159128408264) (lf 8265042160611307880494) (lf 123159128408264) (lf 123159128408264)) (node (lf 1941737) (lf 693629115311538184) (lf 1941737) (lf 1941737))) (node (node (lf 117110136283269) (lf 3187075) (lf 140746079010858) (lf 117110136283269)) (node (lf 8120705081) (lf 1144050654123114616) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 9150611991234194735176) (lf 6376087579) (lf 6376087579)) (node (lf 1121531563521933496) (lf 7305577262904345001996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915351) (lf 126456924258332) (lf 1071984262045827160) (lf 52228882915351)) (node (lf 4362592303) (lf 1144016568389681180) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 806229005090111500) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 8191345237617185357836) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3408169) (lf 693635712381304852) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 954870335063883822) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925325) (lf 8264952087519248678956) (lf 1925325) (lf 1925325)) (node (lf 7315742763) (lf 16577839214) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3195229) (lf 990876586591584282) (lf 1155085)) (node (lf 1532083) (lf 1008916280780783688) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 9298185929530488422446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 999873890375516168) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 878288798956634136) (lf 129755660517446) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 8265105198911463276568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 9371954912317672259668) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 8707556834106585333772) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 864777999202385950) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 1144030862041055260) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 693632415926796302) (lf 7315726437) (lf 7315726437)) (node (lf 141304224751809) (lf 6051198666989325418510) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 122055723565076) (lf 10000343173)) (node (lf 32438747504683) (lf 954870335466537012) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315628109) (lf 9150485875051465343020) (lf 7315628109) (lf 7315628109)) (node (lf 110016824868412175078228012) (lf 129749620555827) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927837190347636870) (lf 3539297) (lf 846766893926006820) (lf 927837190347636870)) (node (lf 9002857885867424759972) (lf 1117009268907638868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 8265096210403906191418) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564565) (lf 8560181037701221892104) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268876937) (lf 1026904287253135384) (lf 130856782774366) (lf 10268876937)) (node (lf 33539064438813) (lf 954855485616750620) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 9298276029010826690656) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 990868890009813004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1017911383462019235) (lf 878297596123529256) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630403) (lf 1144052852273938460) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611172) (lf 135799618863124) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326211) (lf 8191048001141289992206) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 9445723839029763080212) (lf 11208351879)) (node (lf 59927477723173) (lf 954870335869190202) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695943) (lf 9371954890327439704108) (lf 1695943) (lf 1695943)) (node (lf 13503584176538449985582) (lf 8781280757807751200776) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 29139004497941) (lf 3244399) (lf 9445732855025110859812) (lf 29139004497941)) (node (lf 1466535) (lf 1135030260728823904) (lf 1466535) (lf 1466535)) (node (lf 66526963769429) (lf 7896161336625625464904) (lf 66526963769429) (lf 66526963769429)) (node (lf 974951) (lf 8781713103371979554824) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 107214463729692) (lf 8560280150977884684358) (lf 8043618172539877081226)) (node (lf 139101174472891) (lf 1144008871808172060) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 806234502379896840) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747998) (lf 846753701665669132) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 99517413531813) (lf 1135014319756378152) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007083520135) (lf 9298167906335885885470) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870067985174806694) (lf 12013830180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326223) (lf 108861181181966) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 8191345238716696985614) (lf 1106053)) (node (lf 11342766215) (lf 1116999921515298860) (lf 11342766215) (lf 11342766215)) (node (lf 15638012041) (lf 9150593959243499175976) (lf 15638012041) (lf 15638012041)) (node (lf 15638241481) (lf 16577691740) (lf 15638241481) (lf 15638241481))) (node (node (lf 900812293645844612) (lf 3293515) (lf 127553684439066) (lf 900812293645844612)) (node (lf 104465350049934) (lf 1035933476740448320) (lf 104465350049934) (lf 104465350049934)) (node (lf 14698586323) (lf 9298059828740921819182) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 8707556831907562078216) (lf 1007733) (lf 1007733))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 108864268189756) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 8412471985918548705304) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 9298276015816687157320) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 8559955859918876213260) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777367054) (lf 138551552344092) (lf 9445732885811436437596) (lf 10551960982613777367054)) (node (lf 4228341791) (lf 954873077803057180) (lf 4228341791) (lf 4228341791)) (node (lf 2105569) (lf 9396215820) (lf 2105569) (lf 2105569)) (node (lf 70926620958785) (lf 9445723834631716569100) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1089541) (lf 3162411) (lf 8707556838504631844884) (lf 1089541)) (node (lf 128104447402149) (lf 1026916381881040942) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925327) (lf 7822257251347178405932) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 17181892736) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136196747268) (lf 3342685) (lf 1153006175592841242) (lf 81000834017453136196747268)) (node (lf 33538661720085) (lf 1117002668079775816) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960574963860) (lf 9371981913024715604014) (lf 120960574963860) (lf 120960574963860)) (node (lf 1859795) (lf 1152996279987814408) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 878296495538143256) (lf 14898937944) (lf 7895918115861830975622)) (node (lf 1126004373065261234) (lf 837756396002066460) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105181121517887267174711324) (lf 9298276022413756923988) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70926889492541) (lf 90169349013516) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100797081) (lf 963877533244899358) (lf 15100797081) (lf 15100797081)) (node (lf 1441187619047702584) (lf 1035951066443415580) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 9529876494) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 666610816082149390) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 140747421515796) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1026919680415924276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941709) (lf 8265096202707324796972) (lf 1941709) (lf 1941709)) (node (lf 15906726061) (lf 1112518865902731368) (lf 15906726061) (lf 15906726061))) (node (node (lf 18253725708) (lf 3408231) (lf 120957285662756) (lf 18253725708)) (node (lf 516153) (lf 1008923977362178134) (lf 516153) (lf 516153)) (node (lf 9076798001593970114710) (lf 9298113878533520130106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 990866690986934280) (lf 16712114405) (lf 16712114405))) (node (node (lf 828746454143238280) (lf 1134990678310223896) (lf 140753058660456) (lf 828746454143238280)) (node (lf 35738221977629) (lf 1116985074618007580) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 9298276031209849946212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224522429) (lf 1071933684510441484) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29140078370853) (lf 900812293779554344) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221260487196744) (lf 7379472335485979164702) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 108203214782563847118798886) (lf 1112479278249050138) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211529) (lf 90169483231246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 8781695095570539806740) (lf 7305658333200028598407)) (node (lf 11068532865973856010252) (lf 1026922978950807610) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966972615) (lf 9371972904725949218860) (lf 14966972615) (lf 14966972615)) (node (lf 16040943791) (lf 639585919782993928) (lf 16040943791) (lf 16040943791))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 13288128554) (lf 83417800140907063963435012)) (node (lf 2023615) (lf 1035953271707844708) (lf 2023615) (lf 2023615)) (node (lf 66526426865689) (lf 9150539933640156676168) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023655) (lf 78074720927756) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 107215269134364) (lf 8781695123058330501190) (lf 33537051025421)) (node (lf 106115557138605) (lf 1116988373152940060) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 12013600776) (lf 70925010329693) (lf 70925010329693)) (node (lf 140203773386943) (lf 8117459182130410602508) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229469349) (lf 810742500255236140) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 8264916056523206393896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 1466410) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522833) (lf 127552879132686) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 8560289127390813863950) (lf 1597573)) (node (lf 11745419399) (lf 1144021519279570988) (lf 11745419399) (lf 11745419399)) (node (lf 876621) (lf 9371972902526925963304) (lf 876621) (lf 876621)) (node (lf 16712016073) (lf 15570108467) (lf 16712016073) (lf 16712016073))) (node (node (lf 1138699) (lf 3359063) (lf 7305757414586021543962) (lf 1138699)) (node (lf 1071961176664227982) (lf 1135012668542779456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 9371900848231422787630) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 7305649318299359805448) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 3359103) (lf 127555966140476) (lf 2080579607)) (node (lf 12953526425) (lf 9150359763266782461976) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 8412679184486756958292) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 693631311247785996) (lf 16980599003) (lf 16980599003))) (node (node (lf 14966579355) (lf 774706006654812190) (lf 8781695136252470034526) (lf 14966579355)) (node (lf 8523341855) (lf 1117002666804314140) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 1112510063635562508) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002305) (lf 9445732841830971326476) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 73733) (lf 3326251) (lf 6936714443421567451156) (lf 73733)) (node (lf 128104447385737) (lf 1116988374428614702) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925339) (lf 9150449846254446313516) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 1044943972181000243) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3277151) (lf 8781641055673546145818) (lf 1171471)) (node (lf 103916265447589) (lf 1144024265844047944) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184283796) (lf 7822320306140008218676) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007157) (lf 120955406614536) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 878304192119652376) (lf 17180917848) (lf 10330573011789929414664)) (node (lf 1548349) (lf 1026907583170199580) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 9150593984532266614870) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658288700) (lf 8191093036038052151308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15033680024) (lf 1026927928028200990) (lf 15033680024) (lf 15033680024)) (node (lf 1441222253865320504) (lf 1035953265466703900) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 130307766132901) (lf 891811142040076302) (lf 130307766132901) (lf 130307766132901)) (node (lf 9482770506747171569856) (lf 8707529813608332689422) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 8560181044298291658772) (lf 4764852231)) (node (lf 1417261) (lf 1116999922052169780) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 8265105209906579554348) (lf 15906480269) (lf 15906480269)) (node (lf 16980484301) (lf 76974940848136) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 3309929) (lf 130852890460196) (lf 1812111379)) (node (lf 516119) (lf 1117010368419266646) (lf 516119) (lf 516119)) (node (lf 48934106603545) (lf 7822320312737077985344) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980549845) (lf 8560280116893024223240) (lf 16980549845) (lf 16980549845))) (node (node (lf 85231410240267290920763402) (lf 86870746972188) (lf 8117459208518689669180) (lf 85231410240267290920763402)) (node (lf 68723839311901) (lf 864785690750451740) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025162911) (lf 135798813253640) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 9395961868) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88253503491431971867082756) (lf 1008898684836642856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221260487196676) (lf 7822257243650597011486) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 131407277777063) (lf 1112492472388780058) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178765) (lf 8191093037137563779086) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4899282953) (lf 3293509) (lf 7305649328194964455450) (lf 4899282953)) (node (lf 130304812884109) (lf 1116999922454822970) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 7379508373079091216430) (lf 14966972559) (lf 14966972559)) (node (lf 17114718383) (lf 6936642379230459625480) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 15570108458) (lf 83418980840616371454885892)) (node (lf 9076653869361316282518) (lf 1135032463510175844) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426767385) (lf 8486466154184659615816) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950943320) (lf 8190993956846249820172) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237020685) (lf 116561319460892) (lf 1044956066809086040) (lf 51129237020685)) (node (lf 864795044787683500) (lf 954862082686615580) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 12987084341976450695256) (lf 891787497708085256) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445881518900173848766) (lf 8781541968785162420236) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6641602578041397330052) (lf 864785695783780396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 8412580081105698816040) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 135804584968234) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277077) (lf 7305757407988951777294) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 9445804900524521013262) (lf 1597575)) (node (lf 1384489) (lf 864786795295408174) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063703050) (lf 8486285994806401679404) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 9150634525732254580904) (lf 15839158380) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 352267) (lf 3211609) (lf 8781496940485470027802) (lf 352267)) (node (lf 483379) (lf 954873081494143048) (lf 483379) (lf 483379)) (node (lf 6241853525) (lf 9298167915131978907694) (lf 6241853525) (lf 6241853525)) (node (lf 2007219) (lf 9445471630853560107016) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 3539327) (lf 13288276038) (lf 10671562903)) (node (lf 16711622809) (lf 9371846792941266337816) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 8412724220483030745172) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816699) (lf 693631314334793740) (lf 17114816699) (lf 17114816699))) (node (node (lf 14966579343) (lf 810734803673841694) (lf 14966579343) (lf 14966579343)) (node (lf 17114341567) (lf 1026937269984591900) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1112518859728715788) (lf 1876069) (lf 1876069)) (node (lf 17249067201) (lf 8781713105571002810380) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 103364025614356) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1144021519413788718) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 7896107278036934131756) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 135804450734168) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5301854223) (lf 3375457) (lf 8781650062872800903194) (lf 5301854223)) (node (lf 134702859460773) (lf 1008922877850550356) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511405016791359471638) (lf 8265096207105371308084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121131061) (lf 130851011411976) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330573028832560971784) (lf 954870333587488792) (lf 130856648556636) (lf 10330573028832560971784)) (node (lf 68723839311931) (lf 774711497837576220) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 9445471633052583362572) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 2885984291) (lf 1135014319085289502) (lf 2885984291) (lf 2885984291)) (node (lf 12953559225) (lf 1117019159478976540) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041039229092) (lf 806234503185203220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3252619) (lf 6936669404126758780942) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3309885) (lf 1153002877057957908) (lf 10134560903)) (node (lf 33538124898317) (lf 864793392365174842) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302181903) (lf 8412724198492798189612) (lf 5302181903) (lf 5302181903)) (node (lf 61030076833839) (lf 8117197971152999383048) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403111059) (lf 3309933) (lf 990882084149723172) (lf 10403111059)) (node (lf 1515687) (lf 1026943873429831776) (lf 1515687) (lf 1515687)) (node (lf 66526426882121) (lf 9371954901322555981888) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443416757) (lf 8707863076682223829000) (lf 16443416757) (lf 16443416757))) (node (node (lf 837756402512576650) (lf 94567328481308) (lf 8707908141265799938108) (lf 837756402512576650)) (node (lf 68723570745373) (lf 1026915279751708700) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194702) (lf 1112466082901360648) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513899808129212) (lf 129751768203276) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95119098552483) (lf 1035935127954047016) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512367419398) (lf 7896161313535881281566) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9076870068535266394310) (lf 1112510064575086618) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293453) (lf 846754799298101262) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187370119) (lf 3227975) (lf 10335109146) (lf 110511187370119)) (node (lf 129754989961356) (lf 900825487919087680) (lf 129754989961356) (lf 129754989961356)) (node (lf 1843407) (lf 8412580084404233699374) (lf 1843407) (lf 1843407)) (node (lf 16040960233) (lf 8559955857719852957704) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283283) (lf 3449251) (lf 990895278289027114) (lf 117110136283283)) (node (lf 3825639449) (lf 1135033563021803622) (lf 3825639449) (lf 3825639449)) (node (lf 103972048137830297449857048) (lf 9150593976835685220424) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643749955258445145505848) (lf 5682263784414951669772) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020038606868) (lf 123158389325852) (lf 1044957166320730200) (lf 10478164998020038606868)) (node (lf 1135011022429913260) (lf 1026922976333217820) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101321437) (lf 1112511162878771208) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841377) (lf 1044912086343942156) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113556504708) (lf 954870334929666092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 9150485872852442087464) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 13288128563) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424537) (lf 8191246159524894654478) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p36209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d8c7178429086225f406691371d82121c207840b257206f449191fd09ea262295cd1371c5e051c0a291ef209e262425184db12ea25e495bc48d09954abe0518ff5014a42540508f6302de05a4957911d209e4ac40a380cd1d814ad61e892b38fc2218443c52b1802200840de8371021124b627a892ca55f029484a80a11ec610e42148539255b05c48a052ab91fe210a42ac91910a94aa61c283871435254e16e823c9297252c3c28952a54f184491852a58c16178a951c0a506d648822f1c2110bc54a8605581531dfd4a7e1cd9296a53b039c478c8f105654a6e37586150e054a6636a86510eb14a5e106828ea4d71b8c180926a85330ea433b820d05314a56375831d0d9a186438152938c32495a937c6d524dd4a460509270a51f0c54543c39f078912de54384b68ebb10e421482a50db20c44164875d251b041429a48978dc61af48d486fd250a225a945c387075d4a2636c82ca95d70e141d74a87950e2baa941c1791e412ace4be8789131921261d292828f971f2c42442b3853a0aca4f2cab313c949e637687130ee1225648788949cbf029405092791cbe05b4729527982ee05a4744527780ee49da09dd27902754a1e1528371061a1b641645285923223e293bc3090dc649da415c8ef10554a0e0529281854e1c7c19a527f814209fc0508023002219540fe8278a4fb19643af4aeb95361e3c575527b90ce23f647f88fc9e633cc4575877d15cd3cc63c487831615292e051907493af25f44eb82570046008400881f7149604240e78f30a4f31f2448142cd854a0b3292dc0eb00e639ca543c7830f0a2a1a83ac677052540de05282a724b53cc605280a1206e41d40b48f30a4ef08a437e9275905623bc4805273854a0c3416452718cb209fa937c6510eb549b64eb878913c949ae37e82b124d3210447d5267a4ce2b9c3c58a86a4cf1e243c78a96a497280c3c48a10a4931e0458352318daa19442de86a90eb1278691889e0a0a30eac9244a5593122954052905106ba0d0c92550519312295405280a1004200444a5810901ce3c14811d02302e24142932c6d90eb9498e1918a74a4c31f2c435525f8b2a16f292ec8ff0ffd496e1cc832ca4930294051812b24914966039813c91a323bc46852578dd61b4c189870291e3495409c47cd8f9a23c434a525590821ff2929c5950bc546fe16c91bf075d49464328841921e2102927c71f0ee9212e3e6884b05b120a647f8828919b2464466524d843219cc2f24e7d8d5a0bda559c077156539ae36e82ca900702940518e6b1cfa062473847c98f92200a925cb03244229d2924c55d0355491e38c8758a48b0a9c376871f0d690b1e15282c685970a9416552438142008c00881fd03f60dd413f5241814639b475082851d7d48fe0b88e82a46b028491a923da47a43e41348f40a47b096c12e8f5ea4772c0c5838781152548e605090f91e8248de13590ec93c32bc44f08023002207ec50681d1246b0284919d0d51e5e098c86252318142008c008827f04fa07f41b78375152648be3c68b02955f278403b8aaea45b112c13186270c8948ae48c8896852b1c4c3b9429385260bac14a5229a44a03c2913c31b0246053a912c8750fef23a43fb5223891a12ca3b0c50f02c10b1615282c48ebf1d8434c875ea4430a9c38c8332a43f1bc4091848d0991487637586cf23e5486e153832ca42b1bac90a5219870e0edc16c91bfa37e218a8f6c6eb23d9171e34c86ab096117062e0869b0b8d485e24f84a31f61485618e86d10e0d484e62c84db18bd484636d85bca41f30d43c28c668f431e841cf8774a41b0c6c121520b809a46ba904c14f23ff02848ff48d790ee18043e2c7c511ad481e050827508ae0134059520591ba21ce47b8872a4070bac1e244c18dd21302900c45523ff012c05851fd86321c2241ec8711212227a144c28905b220f447f884e87db0f1c1f651fb8dd647e618e8708896f2c1c57187871525091612282ed0eed12be257869d096d47de34c86ab095947d618d82ab023a469a122c6ed09921aac3b8423f847e0b7c12251f3863a1c1a592c11f023a158421c802c96472c8c5928b2909a22caa8f8c105096547be18f8708a3db0c7c3834b2396422c9c26a8b229643136c2738b20a3d7028c06351e9843216542f051e78d9e1c028f2c0a3018a031c047808d02560e9c18d91a6a35f02848d747bf87a621cc3df88dd0c85093e04f824ea3c7241c41751e18886169c01b83d2a3bf110c2d38642a3bb1f748edc8e9115547662d783d2a3af110c2d7804307a520d63e28834a3ab18ac21e51d3828e04228e8c04307a6076c8e7c877104322ec4104831921220c23f2c7e51061473628a843ca3971b3438251c9811e023418d823ca38f243c479487b920e21ea8e2c01d002a023a8e1c6270c85470616c883f237f246442551bd8fbe1f1446f8642a37720bc48387d6a3730e9c14851b7846e023a3cac3ab0e261e523f1c9070fc546d60a282f6a367241c40347e592121f928d8c8df11761f7a8d7c4510165207647b881ca35b11b406351ab85a60b5c1d948c3918a230a192c385053e091c19d8324a353122425e47958dda15643ca8774a34f1bbc10882f6a34b0e9438f8330a34708642f351a1842217828cfc2fb053a07541a682b0a33b048c26441e98b22173a0efc1df03d200b237bc6e30ded) (ReplayFast.packedGroup 6 0x1ffc4248a5f14f21e2c53a47ffa476252c54b877d15351c1651589b100220084375870505821b440884155936228ac49180a11e6248e415e87ff07460df413e8689124626c43ff83a306fa28ac05089e11e6248e415e827d07560e9c17582ef058200440108097133605540d7810b090a1a1c34084ad0d5e178450f894b24922c0a4a5c7850f162c2a3ffc9b11456248c0508f3124720b0415e80e5066e029401280190862028c0d5811505e20bd40958141051e492c1be827d23f2025c4cd8a3b090a1a1c34083eb047a1ddc2f28a1f2552252c18283af10ce23fc3ff813513ca1e2c55751f9936228ac49180a11e6248e415e924b23f20df2925c923136228ac4f08f3124720a9405283350042004405181ab028247dc0855239814a004401080a306f604241d1814103553cc651589b1124602940d08f310d3e1a64160833506f548be2d591d09e633cc437587070d161c12798c923245e3cc404b522f814228ac4d889230b0e1edc424837d06f60af48fcc68904f93cc62c28a3ba52e499c9178ae2945728dc21c8429014228ec781816d14563d62583c6ab0d3212ca559c2e105ba06aa547c9a7137a1e2c4dc4a3b946e10e4214817102d228ac8224a37887210a405280a11e3228dc8468a3b204205dc8458a558b0614e251dc0a5146e42340508f1901463ef449180cd1d06051c2c281bc946f02840528f1901463ef44d8892300220064010853f13c2422c0bb9021019a3a0c0a3808d036a0424045840f05720af411e82f105d606aa448c891083d278621c8429145526c621c842913c228ac4d849e1885210e405089e11457162c29c432d87460cb24f0c9e102e605c47a949e19eb205bc88949b1814a0284942499b8dd61c124a7ca8f1335250e37591f8924748e404b8439085210c44a78a3b1246121c4a181ad0a724b3455989b113722b8c969877f017a2c1c5258a369363029405187891e6226c44248a4b14d628ac4ebc153017a3ef24a1d239012e253c49184310852121c9668943147610e429c81b7073a2acc96a9037078a0c3418a927f14aa4b2c925878913ad250e2148431090e028c341840f0d0e186c307829313c21e24936894314564906039924093c3278457152d5814a4b548459089211e149437a8ae2a5ab0044010817102d244b489d90450dea04241b780ab14192ace5598988a5a702940518fbd1fd63fa40b8857312f94b3637592d4924728ec4a792390b1606cc0d880110032028c242808d12463fac961c0cd1d6d248e0088019011a025c05280a30e5a4b0c7de8e6d02e2248c03a8970a587029496692c3019a48fa966c0a305261a0452cc0cd1d7928ee4a79239012e029405080110042028c78c8eef1e8228ec2c2858b036606c47ad8f5903121cc439689571ea63d7c0b68f0302120d8c1b789a3132e091c3408293133528ee4a79239012e02847a080a31dde10e421485391eb21cb47af868105263d841428a2b0a4a258a4a7d239012e10e421480a1129e28ec57385391eb215cc7ab4a3b8142028c77780a51e3216140d88f5b031226f24a7d2cd014a00440108a3b036606c44c6894f137a02ac508836506de29e452c8109259f054c073902094774b3491c84290862121c9698a3b087210a4051898d0a7205c47f54a3ba5a60efc04b80cd259e4b5c51d8b02a5af35cc96ac61723f94b3e9698097081e28ec58187098dd61c2251dcae7087210a47988a4b147602f44de81ad131a14e44a7817109ea44b2966d239012e10a4050843101464b3424392d51bfa3d4c7f280cd1d62103c88891fd259e445a96ad03714f2029405092d51e320c8c7a052d5885210c4966848724724b4c0b7898ca5a7025c05280a31baa3ef40668e83081e42248fe908f259f1bd458152cda06e29e405280a10b1606c44c689bd02a64a168428f1902f6422a91cc3c1250a4b340509239259e284291cc3c1206e4a14966923914f14b4605e82471fb948e605186890d0a48e4149824714754a1605080a31ea63f9487686890d0a09fc88c82932236098c94252cd878240dc05092cd259f1a2413f52cda59625a41a4895ea5970d2c1af89f2a587255c05e8962a50b0a144f54a938022006418b831501152a3e4cb82471345245e942891694ff028c9614a1f9536287c5498a7f151e19842f8914ca3971bac8e552c9863e472a963c59524214b160e790c4a58743dc7f7828522994b0605190f11fd20a1489a52bf8c32286a592c0250046004400c843102462c9295cc1cf048e4312193c29f02a60c9a957c29f064d4ab648c8916a52f499c5494a1b8dd60c7438148718a0e06240ac41558e0a12da05fc90910e1025e04b80a31fea029484a80a11ec6004400c80cd1d8202fc95c858b228205c44ab81af074e4a5c04540bf81423d8c0518ff521fa10a421880bf050a45540aa84870d061a041f9914f22a6112c13186270b4e190c01e920507a505560518ff5012e02847b180cd1d82029484a858b228205c44ab8011003206bc242808c817f02847b180a5212a4ae42c592ad12c5025e0518ff521fa029484a80a11ec610e42148097086206140c49149019a02f405f80b91d821614243840b255e15942b083f32256212425c8a4b007a11141ef8a1b10fa055448487d90f7602bc124800ca57b056495dd1b30fad47e630e91f8a5734abc0518ff50142)) (q (ReplayFast.packedGroup 6 0x23de06d810a8bab17541f648f588e601a4062456988ee15a2479c05d23c921ae04c886a91df00e495e48e98d7e49aa44bc4d5112d1dbe23a876e90e3027443848df8dce237a471c6df23e109163768244919713d4590424d813e0932129c09f04a507a637381e88ba31b9c2e845d38dce174a2e7c6e70b9d095604f825484a3027c12844bd8dd212f2462c6e923511bee37186fa8dff1b8c37f46f98dc61be237ec6e30df912fe37484be8ed71b943b547678dca1d9a3b4c6e50ed1055e04e815682bb02740ae415b813a056a0acc09d02b10ac614e82b0856b0a7415a40c181360302057c099015d21b61538b0a90c311dc933485d90da2172416c86d1059201643688048fdf21b43f7484d91fe21323e3c8610f8d20de430883690472184411481190c220423f3c8610fcd221e48488868f7724243dd489d918a227240ac8c51029232647788ca907323bc41c47ed91de1fb245dc90f11e522c6487890c9147243c4644857921e215a409c90f102520ee48c883a914322ec490485f9176217a449c8e911451ef647b87bc911f23dc450487f91ee21fa245c9070915213e483884e8f73241c3dc488d920e238a445c90711611a5647a86948917224c245441f911a107a444c88b083d221e444841e90a3223c20f484f910e107a16cc85105b1213642782d88f83213416c400d8f8200323ddc7bb00191f1e3e3800c8f871f0c00647bd8f7a00323dcc7b900194bc620285a7006e1efe22187bea59b02c42128160a5931bac96452a58f624b322f1c6ef0bc54a6e37792a49087125442142958dda0a52947c31d25354936377924ca4a71bbc92951fd8f3e4a3a3d0c6ed0f411d860528760a3cf1bac8f351f38dd647f28f4c6eb23e5478637791e882c702940b1415f814a057a0b2c0a502c9059e0528166a35b10148f043f1878e0fc2061c0a30185032e05180ca8ee31bb43b84335854e0cd2199c2a706651de637687788ee71bb43b94161814a058224cc3c9093102d605080b48e0f1bac38347038dd61c0a380c6eb0e011dde376877681c70aac07142c9854a0b228d1c6ef2345179e37785e68bbf1bbc2ef519f8d92467a8d0c6ef2341178637785e08bcb1bbc2f243eb878e0faa2cec3cb0b39071e15481c6818b028c062519d814646b2059c0a1016502c605080b093731bc48ce44c78de2131a267c6f1099d132637884c8899b1bc426640c788f2031a353c6a713714a5623689e4a43b1e8c94a46158c2a4872977c50125db126c29a48b791d222da95ec09902d2035c95e80aea5d70bdc0a482bb02111f3e05f87cea5b3143496c4a1f8146287a974c4bb083e0f7c444890910f94b9e210842d0a6923ae45d88eaa5cb0264313826310d54b8e3b28666a5c304c40c281b6a5bf017c03082f6a38f028422a80b08fab028422a80450161025643087d48127024c007809485171ccc296423585b21a548e3884c840308d417b41f9840200540fc40c78146019c14580c6a5bb0c3418b8108a5b70c3c08452d98a161ad296bc23905ed4b5641a880e90a70b644368852901324244045267814614540d392668fb324243ec52d3879210f28d2c2a723494b2e5448a9d0f062a52455c8ab11d221d2933d26702c142c68588f8702e63c8a858c16f02f642c250fc193143d2a3e38e8774905f2a3c41752b780ba4aa6023808aa3df1bac8f74331854e0cc2197c2a7065d4a5e35a8633079610f2265c6f10792132a942c51124ff1bc426548f391e61a52936c01d03f5499e00d80c49033231440c5201814248023f9c9090fe5493e3e7807aa497083414852498abe1bc409584ca8feb23dc3fa48c191fa2302403c807151f241c4374569814615a42b080c5091a2a3a52ac50914a948ee022808ea4731bc495b46338c6618c435a40c9814603228fcc5731a4946f62b98528a36311342c584868edf1dbc2b24f3180920534119809496171c641974b0387961ad2557c56f0a592a6e0a3808c952f013413d47e190c21f82453c909114d2a3e03284ca94eb028c4f0800f018928ee2848564946f1b5c3ad4a2b814a287e06d876093cb028c02e80c493c3115405180b08ad31bc437685689383109421089bd8de21bb42af49b985ce1ac42f048d791ae0f4a406c8e910191cfe39f87490d6926c61de83c305ed269e15582a90059268e8d8864487df0f1c8d382f707da0fbc105843108de00b424a84c8933f06640ce82f691bf081c0f4486b889600e48de80ae8acf22ec46f45638ace10b42b14675885e10dc2b0466d8cea19b421e4843824e13223ffc6ed074a493a3bac6ed0ee91c161b687190eb50cb605282a7065905560088021136228ac0aa82b9029204220aac1550e0a1ffc42189b90f5e248c0aa81b890871c140aa8a371246268c0dc47ff8e0a055451b89230de621ac3ff89a702a6268c4218a5e90d71c140aa8a37124626f40a989a314f2210e42487b68fff1c143bd89b1066e0c1c1dc886b10da245443388ff10861bcc0aa8a2b01ca28dc49186b905661ffc42487b71346267c4e082bd06d21c344cb87350c6e48d24d1c0a30b0e16344d181711fd6062489c49a38142028c777894b83123d6a3ffc7050ef605545158a3713620cdc49180a101460df41bd82bd04fa18dc39d873502e214943878eef14d6268c0c485871eb51c160aa8a371246025c3828a8f02a6) (q (ReplayFast.packedGroup 6 0x13ce27b84f31a6d2cae26c84df09c22caa3e5c7cb0d2907ce0f985c0a433081490c547d80ae117c06053cd8d7e4f32a3dc855121551e602b80531d6551de0278108a8eb036408454739c0e38641fd8e0096472c8c4659471a8e2137426b8d22a8e334642748d36919713bc46584e31a2951be7ad84bb1ead51b68ee852aa607027c981546b80ae0f8229bc537084a14f2a34c4510161519e094811f0119519628780b10a72004ca31c16527ea0582a30c46d090d517e3b28550a8bb203c41a8250a8b7004c0585459911621ba4d1c44b134602baa2bc4bb28ab015c1ef5453889e121aa28c515032e1582a27d1a901ee0d14297544d8e6614ba992c50526494bfe24d92fea8970a0c8ce544989424c1aa23c8ab0a5d51162058486a88711448ff48af902222baa20c7d7015d50fe1e888ab0a5550f6236943b83260312a1cc2df029d50de0c99294a6374c6c0b05435829650ce15c8108a863189c129542f8c76213aa16c05507bd50ae1b6886ca85300dc201934ca84f07dc0fd860d24ad50963bb877105ba1a644cd54238c3a47a2a10c6bb0ded507e339941d843217823d0c7130aaa1e82a0dc51502c5506601689a704260bdaa0bc7150e2e10f2329c6530c1e16f23b4c3950ed150562f581e8851b0a340ce80c8a827103403185d4a823115429a540f8d7e1bf2a06c711255d4d460349350a8171c343b454098f260ea433b8294a80f1a6434e855509920bb43ba54058ce21ddaa01c3890765342e3368772918b13544624d078d2e1a942594d0589ce1bea5ffc0eb02712ff66828bff17fa17ac5fd4d059a0e17e42f98d049a0f342c2f78d06a4f71e2c18386fb24f60ecaa00c7130ee92abe2818aaea7ff142423a843c8f8f1f1c44246018c021f1444153fd87561de29fdc8db0c8919d621786750abe0eac3b953f9905621129ded3bd121d209e11188270b614fde0b2853b27eb0e8c43648a38a1e14d2413c8a3104d4fce21b8534a7e3143c0b253ef82e2141429553ed883e476c29453eb832e243a9b7c51526dd13961ef84e509ba03c29f4c477033e03129dcd3070a064ee29f3c6af0c694f9614180c89047208c47053e3897a188c9e941d9837e076299cc0d726714f862c08538a7bf010c41791d8a7bb11bc1f651d9888647629e8c6dd27a14f6e8e781d8835306a406253d98ace21429ebc0430b5e0f5a9eac627109d4f4e43f8888a7a307c416353cf89720faa479c47300c623ca9e6c3010df14f2e2d387bea793110c1e853c7911622929e2c5390a6a1b5c38a86b4a7871f1c43c83d2a7831c7c9dfc3a50ee54ef61d18164a68f01049a353bb912622023f2c2850fc94ee68ed841ea6a720249a944e589ca13441ef53b790fe202a9dac80d00194ece3f080aea76304ac266483d87a220f427d52d784624b5a9d7c6d50b7d4eb631391dea757118442748f387d623cc1f653a986220b229bbd377015d4e9e2549374a74b125493f53a3850647aa9d0c0db02c94e7e21e81650e420cba9cec5090a654e6e0f2802c9617141c0ac424f8c52093a44cc47901892256032806705ed12f622e8b0a894f122425e84a7112a22629ccc3a50e3e0cba9cbc01d03f94e56425882504514e4e03682f6a723188c32151cd8c5602948e645d588e217529c7c56f0a514e3602280b0a7171fd4405535b8da64d6a9c4c18911dd4e1e25d937899ef173467b5385862a08f29c1c177171d4e0608486df02154dfe0cf847713c94df623c80c7133e27929bdc58d0a714de622e85cd07b94dde95983d2a6eb18bc31686b4a6e7042408593718dbe0b1a9b7c19702c14db606b816910e14dae12d92f4a6d321fc454536789760f7a97ac629037e4bd29b2d2d90d6a18bc21e53638bee2d3a9b0c88711654d7e35784c8a65f1174997535d812a01ea9adc31313354d6601381fa822712e41ef410d8226004c08652d38ea21d0496c92d30d694d5e0c9890ea6ab0e84436531d82d24c729a3c441268d4d4e459854ea6a311cc8f5534f894a03c29a6c4a307a14d2e1fb93498b560f4a9a3c4a507a14d162ca85e0a687031403282f6a6830fc499fc48d09914cf6406841ea67701541fc87c710f20f4299cc507112220440ac53378a0a05728dac14d23694c1e2819306a66b0f7c999d33107a14cbe2d583f7265d4cc643d886ea65f0f4c2e6886f10f60f82996c54f116e2202987d30f26494be602092f8a6571244071532980c60232993c7c710f14c9606b816d02b14c8e2d780d70886027431381bf083e2244444880d104621cc0ac81db01da0f5a990c2f7263f0494094802ca63b035c0ac531b832a0594197886d0d561a64259853aa6331c9c32347e581821f94127531788aa02d298ac04b235d4c4e223872d0c914c462528041088e18ec31c852f1156499a987c80724cd4c3600d808ca61706fc1275309a3ca21ba983c56d0a55473623a91cca60b018c01653038c4e221a980c7c711214bfe1fc83d0a5fb003c06252f7a5ee093a97dd2df01154be6321920524cd4bde41b8890a5eb0a1412752f390ae2192975c50311214af624f83d0a5530704016491f90ba247a935c177007202ba933c4a507ad47c602792eaa3cb141442751a98a0a2c8606b815c961717341f0492187c2199448cc8eb1105243e06d8160921b051c95449098a0e23ba483c14102920bda47fc4790191) (ReplayFast.packedGroup 6 0x23420783f3245e42aa4b4c96304960ab4008801902de05c47b3915922060af486f81bf04b654b4056808d081e0fcc917917692c7092c4b189690b16092c1868439085214e495881b7073a26363d583c492d3092c4b1928702a9258e2c581bc92af263457385271579253e12d825f20f20af484c424b814202944a78f1f01463f0c125814712ad253ea99894f049604140b88147115254b24a7c94f035e258a4a7c24b014a02840518147129e3f0c78f8957819a3a1a4a7d533049604144548147014654b40b8896312ae16147f48189019a3b42454c4390852524a125c0a52112253c051824b1f5e05a44b181af0146092c7d7894f02d204c4156803901ae03bc3fa88a90fee1f743f891b31fc2258c592858f0b0a06cc803900d2012141422491a924d62abca70832104ae1c9c1be8ff88497253c1888429002210c4125814f12d206bc4b1848725123d9a4b4c94f164a3d9c4b452e5890a023a7b3c16902e24162592c4390852162c29c9287037125a64ab896303121614897424b828a253c1258169019a39ea125c11f028a253c4ab8963031203342c28ed0849309241259300929f25a405080a51e3e3c241888439085200442188f6702da3dec2c5853925464a1c1ba874f23963e1425b9409129e2c940a784872513103c0449536929f02840528f1f01463bcc7a28f7d280206241d5894e9ecf02840528f1f01463bcc4b18585035e3df40c4895692c725f4008896292d302840528f1f1e8a3c2418882c91ece1a64191816b066625a2918c2631f07112c0574ac982da3c7a4b1d5350852029405080230862028c18884872a5e02242079537095e44b44c686d925120b241ba81fb0b3e48c432885bd0d0a1e4c2ca829315923e0c7848f1f02da258a564d04321e244cc0bb92e4931b26342918525159126364ba8521131954de21c842900460c4429a85390dbe2ca425982c90d5e0dd488581faaa6b051ca97553381423d5aa98c873111154be05080a31eae264675a80cd1fd1258e4b189850cc22642a96c0a101463b3c7bd80cd200d2a1e1e383c929311e6e18c879b150d4b360c992cd0162006c21080c4aa571b448f655298eda06842b25527a3de47ec04955258fce22f2a91c2f1052154864a191ef0115547e046861b011554761e0837caa371d5435a55178a1211a4a8b551980d200b2a8bc57f0ac9544e0269512aa2b0134a34467d886a19f2a89c27101655446028944aaa1f0614064550d88e601a447a83eb030a12e42a7550b8b0a121aa83c4772a0d54263d581bcaa0f067c53a550586220b12a81c063011d540602b84bca9ff128427d54fd8c1e1702a7dc435005953e606d890f0a2e1d849c084ad021549b6007926ca9ef1174a5c48ed8eca352241bc665106e23b2a7ac467081653ce03183eca9e3119c8d854ef8b2a177aa76c6f519dd53ae098856b037553a602e919ca9cf01148d754e5901e538e41a8252a9c30c8c0b9815c81bf037c0c88160a9bf0c3c16254dd857a07daa6dc0690ba9528e31494a2a9b316ec2da86b4a9af0c0415a54d588ce1042a69c7330c46268aa68c29f071e214aa67c311020a053aa66c2070ba1532e02782bd03fa009c15481c123e117462c885d0a993100c95e54c7889e1d5c2c5865b0a7216ec2da92d8a98b189c978543183f607e40e182bf0d69214604e862704c20c8c20f8851101a20d40ae800b2861476602191d910ee20d42b385af088606fc12e862723a250c432382ad06421c9c1bf54c388ae09dc05a54c187fa015425d932d07bd52fe0c293e4a97b111401e83d0a977114c21b864d0a7552e602a83e0a96f15fc24354b587a252ce4558528a9630e6c14854af90ee52b62b3863ea9571234a54c12b0991478630291e0a94f1094243546da8da02ba5ffc19f11e90b4e43983ce827f0bfc5ff4137827e0b4c09b54a586021bea9c9c451271901ae0359392a9471d9433154a18dea10046774ee388023b8aa4fc50908de157aa4ec44d0a69526e1118b8da4ea1bf211ac59104692e2e034847307d52e265c48b8b079a2e32a4cc12324fd4e5e0079396a92f009c0fe5495a72e022aa49c58b0a69524630d823ea91f117ca2a548d933e4a52a45c4bb07ea339aa44c46d01894f763a8874722a54aee2d5905aa2171d5c3aa85bc8eb314c436b8758a03b15647edc3ab0eed3f6680e8fd90b4e3f6a80ec5ab0b5e4072880d27f27ba1322081c6e30616045c42640fd820603f40164b5789922c8a5aac35306b20d1c6584b5396aa30945a9833916ad30965aa833d06863092615cc2b221609ac8804c2b84c6097c8af4c2381ae00e40ae92bb015d2d565aa8c23069e30aaa43c25f246e43e2863d0c728df48dc7a982611e81431e5938f5e9e5b51bc7aa4c3384d2098c8634b1d985230cc58e8f3b04b23d32619cc2904ce09841358f2c9853521c61c8c29067230caa43d48718560d146125487867e0d44611523784c648da253c547094d521608f81aa965304145944649a0020624852412187b6458a08ec121023a00b2320c641082e1922a41c74f0a6d5206251906ca8ff4acc05751cf9042075a79cc3d31a6f473c0ee4b2b824e00b2594c6df05952c9e88c8b1d84ca435258dcf390b5e3e6258cc4f316322c9c58d84db16392c9e27184dd19fd2c662798cf5163213d467c44f3965613cc59384f11651)))) (q (q (ReplayFast.packedGroup 6 0x390e0668d6c9c73013ca9b4e37819a35b49e1840f1c7238dc7218e4710de550a71cd3c308160fccaa486811c71391e9e1840b007a026c15182a12a8938e601e809b05460a8471c8e4700ae4c9caa15549807a111404d82a30542169c1e9886f2a8b1ee402b8dfea787026c34095452a9255349e180632a954f0e3408dff27863872aa6c0512a972a6c6e15549807a11140bb952f0fee21d493385a71c39551e0b89336aa8b1a0c70b4e37881e102c71b5543893e0fd4a5e55418dba16f247bc047028e23da99bc2a3053e4cdaa9fc3f71c2d4f0e22582a3054200f42d383f7278554f6233840b236154ee151829d007205dc07b55398a12160c29a54dd809e5372a9bc2bd15ea241ca3b55358e4e1902a99c2a1053a00ec0ed400d85460a84a9787f7001954be151829d094a03daa79c46729e554b6287853aa94b0ca40ca815ea9271734332546ba63a128c405887329792a6e0238a9aa36f01248db5455863e266aa11c46707d54fae2e6828519154f8e0b0842d01894f6e40e8832a6cf127c983535588a614d2980c0fb00594bf625c84fca5a310f4581c3c9160506962878451014211b4a348013002e1d840d2939ea5831b4438047c78f8e12f2958c50308b6213a954c5590ee94a8e1ff93e2a51314549f5527ba7b60f4a934c3f928a9012e02580b2a4a3026c02b83fb27c5490e24684c6a48306bc04652358a064eaa917c4692a1540de1b693549fc3456493493cc9ecf51a423692fc964b036c0af4af982820644a7c4af5878e01b4954467b88b64d9a33cc6790cf610f2578c70f0e6d1cd6360873495bb1b7c08293a8951710e421881ad0ac929fe35d85f914970c2437c47358c7a1c3c1a48734945f02941b39220926b0e4449a4139823204e2503d02102e23c0a4edc079045126d63689422928f081411148038d8a0aca33fc8030d1219fc4a38af08cff200c33f8af512462a2c3c589da8cff19fc40180a30cb2281c4da8a8b0f56025c34386811ece0a4c4a78a2f0dea29fa4dac659140e26d44edc689012d19fe401867f14962bc44ed865915ea29bc545878b012d29be32c89229497200c4a389db8e9a3f824a3c947130318648fd4947802200644ed8947011640dc04749479006028c343868123de0a4c4a39241145d19fe401843b0852196c3a687530cfe2bc434387008cff281c401843b0852196c3a680970142028c4da8a8b06ce260453780ab1e823d9c123867f164926d6051878f0f0a2b7457c884914961e545378a2f25a226d2913c0bd1fb9456635f82b0a2070c3484cc6d9058d42063d38319239540de30b91ee9ff313d478fc6bf29493a1e36687009cbf3d447d0825d1e7d2bae38792ae95530ea43bb4a4f8f02252e386876a9007293c5458aeb0b0a06c44c089b51006281c055894a9007293c5458aeb036226d40d9858b0b0a251c4c080a10022006401084851552023413f827d00ea0dbca3b8e5f10052bae5278a8b15d610a40508431090e3a1c13f837312453a1e743861b0d1a1eac4914e87940e008c00881fb2469293e57580a30526293a568c37b15830e8419a4a4f945e0e1c575802300224b0478f8a4f1ff207ea527caeb1e3e072421480a1004600442188e870ef6163c3458add090e2b0452781ff05f609fc1db833710ce4aac15886b70d7e47a45784ac195822bc436991e89583136c27384f515a22b044a381050112489a743c0971d0e4d6c578878b0f0a1e3c57a8af915ba161493c4e879e3e072405080230022293c17d8e8703fe09fc19b83af24a20ac278fc0a1246a09f45034e878d6e1afc95f8af0964b0a4c5174aeb9d0e1a1457545c78b8e1d62575c0a10d0609fc13e833703923c7c5788ff903ce293c18086bf05622104432898102aa0dcc5928a8b15d629ba7fcc0a104fa490c7f0c15513013c7e011801126b647ec0fe4e878d0a02843418f1f1d0e12145548f5d08023d5a743c42908622b742438e8715164a945788f6781423d7404b86f51ead3c7e50380ab13013a1e5038023002248d404b81fb0f1e3a1a768ceb508023aea4a5c0a50142028c777894b1e313a1e4a18af09cdf00f49e54b25814a0db49104abd84ba3cca50ac38b108221941d94251a3c646cc128824d083a002c0ae4a11916223ea4c2c5f31309092e050824b1ead27de12d826321c5273e35c927a9397126c1eb49698e9e14e2388c7110ed5258e18786dd03de0b2a4a7d0f104be444249ac7110a921daa2eac4090ba90c4e36983130e0d24a618986d3058d092e0518fe91252253c125825721e2098c12d82a50876382489990cd298e0af48969043095e12944ba424b819a3ad44a7824b00220064046808b07e6103c2059131223e015c22f803d088a02bc3eb87db10f621cc25e946b26960f4c89a90cd0bd61a140f38943141924a6888892904be43c2494c9630496004400c8929126a25a4045893b819a3ad249ac93513e60c8c8784935814a0cb490d8997074202f44f5492992c6092c0518fe1064624a44b489f3109240dc951832d142a27dc5088781201a163c0dd492980220064051808b1cde24a40398077127624d481b832d090a06ea494c9cb125240dc1968075037612144e749698142079c13c4963814a42224a7c0a512d242044b190a702ee409c0bd9099057a41e40df894f0892028c7e1824b055a004400c80cd1d0e) (ReplayFast.packedGroup 6 0x221a933c44124cd558e1cf8776aac30a0ca9b8ea0aabf1c84199555d8386167269ec09f1a794f8628493e0aab7188c32248df83fa009c08848cf9176233c46f53df906a54da15dd3df2a6d052e0a582baaa470bb4a91555990ee159c3205339813a4ce2aabc5af24f5555635785bcaaa716bc3df4fe186a23f82aa8c5af2a655176a2e8156a4eb49d437c554f854a0aa40fe554d8c4e188c87d554b8c421912077c7f501dd552602084a310794d260219348aa8f011c0a180d902155516119822d05ed54fe08f82f685770aeca3b43a387460deaa9dc87b097954de313825d261554ce31187be90a314140b9885087430e841485529809208cca94552f857a0432738c4731ce1474623b81a723a2059a100c22f040154a615d81f6aa23036ca3b54f38a1e058a6adc09d1ab553869e2843ca37323d48dc9350a9af1d5496c54d38a1e4e82a5dc0a300ba01244d353ab80ba01a4208539b83ea4e6a9acc01326b14d9615282a903fd4ad6222803d02e214b48ee80ae835301940d4452d8a0a05c42964e718dde1bc403483f09c2f114ca5d865a9c2305bc0ba8e709c0b05d42518dffa56a02ba6fcc5050a063a2a403d347100e4c926f6c147256d37969a392b31aed374637783f0849f06fc1274dc388a64d926b4c45d2859356e283884e9a7b140c31493aa943f17bca5c42a380aa0952150c2a5054e0dfa14dc2ab054e0592092c125023e51da006c29b001a36ba14dd4e10536095c151829f0542111401e80991a7a37b46ad80af143e37e26adc7df0fae20d43dc9511049934f614d825705460a7c150803d013209cc69e8ded1bca1f0c028919d05060934419881d2a6616ac3438e169a7b20d412b8ded1ad2534a50fc17502de370c50f8dd0901311dc0d380c48537003414d8dae8f8f1d9425d8d3c8537356c14d82a3054200f404c8df908da1a1c34486811c2e38a471194871ba205bc40488f5018a37fc02887c6901311b4a438dd105460a7c0c2819f02ae384440484610eca141c45985510ae23812a43c1930ec2474600d80c49c1708cc0454d5b8536111401e80991bf2382c0bd8d5b05460a84a6b4d5b9ba2551c40687dd290e02ba14dd4e10eae114c151829b053e0a8414e8445007a356c23691b10b160fcc29c8537086e1404287849b0cb6531c6e883d10b3e379443791d1236602ac0ae54e185460a8401e80991c1653846e8954702e2202c8d987bd114a01449f48e11264e3812a70c2a30542111404c94d7832623d46ff94371ada4cec24f8e04a9a71a0471154cd81b6013c15e8110a993017454d54c1884a528e21b865aa90f37e412f8deca907065457a91f0a8af1bd427f543588ee067c064540f8eca3432217c421085e196a436c39910d9503636e82c6a7af1a6435485c2a687267c9a153c38de204ac17b53b588a61d5c52a52e388c24b8a9c4c3f707a549ee021927aa4a311749284a158efe28529b3c26b29a548661819218a67700dc99d530f80824c3a97cc44725f115a647a8568a697116ca604c2588c2528a5aacb5518494cde2839388984705a4611532f80864cba988c41d26214c9e2209366a4d3117c9344fe186023f82976c50529c14a3e2c39528a4d7117ca2b5267806e53228d4c337290d232e09888caa2b3011ca1a4c3384d630ca682c6bd1a09440e021934a9c87010493348e9853a23a2527c30122b11c461c58a4e87230e443884e378bde5332718c6bf29ad38762c694829be7114405a4ddb88864f5a6bec301281d35ee1c8940c851b11e41464d77889249aa6bac16d2351237e2f788de9acb0dc488147a58f4a4b22594c3111651210e09192388a7b1bc442140b98d9e4a3a006c00d089e033405c803d01360a8c1508d6d1c161d5c6b2858b00ae14f429c87b9093610b4437848707e652f26b4c29f0542358e31482528173358c0668d6d1aca1a1c6b18453017200f404d82a30542015c3dc886f1ba254fc28794bd0b164bb26b2d53d1bfd358e0068e0a9aaf0f1c21e425587ee12f205cc0b902de37e205cc00d1c1600f404d82a3054202e440587bd00ae11146b187d7015e355c718825f1be502e601e809b05460a7c150815702ba02e405e841d0f7a20cc12a8dec9ac7026c151829f054246cc3dc80b902ad355e066953d1ad92be628785388ff30e6c14b400d801a21d43fb93271b8600f404d82a30542003443787b900a6015c8d9954710ea476c71b8e23088a1fe46b18d77251235f42818d571aea05ec9b38d7a8ff30034437803d01360a8c15087b900a2015c54d840b1bfd00367218d69001a35946ed87f90392036c023829b028e2be404993810212356c70b823925ae52941634ddb91ee2a6c24d8063297a0fdc6ff47f99bca385c0a380bb846e024a006c00d02ee370a006cdc31c8638dc7118465007a026c9a3952f001a0fcc3fc87f100a2015c05c80bb11d6222c6ff846729e60fac2e484b91bb63874227922f090e38442b58e358a06153a6edc6230cc935a66b48dd1007a05c499b880b0fea54bc6e14d699c86026c6b48d659c8600f4222809b05460a841f9840b07a2127c6b28e3502e24cdc02b93b49ad300f415182a1153601443de880b2a8e37426b2c49b093e23dc6ed47c787ee1f1a6abc0db014a355c232844501360a6c15094a51c7235946b48629050a096c97b5327894a54ea723c56f28bd)) (q (ReplayFast.packedGroup 6 0xa9c155964aacaf12cc29956558eae14dab29c2211add594622b91feac9309ccb24564f850a37baa8cc25f1bdd0aa605182a905560f1ca8c564d8b56379ab25c19702cd592615382a50eae0dfab23cde704b637bab22c8d11089590e3628a15942a0ac2b20c2a9055658fe041807d0059076e0df803f03b54c1615482ab078e4c128e8c51523a158f634f86b309590a6e287829aac2f585c79b432b81b60cac0b2563b89924f9e35593e6a5fb17242f992fd07e154eeaf391df000254ec46d563989b623a2b1bc32f02c958d61918b20ac6757641e85577862255dab0cd6190fb545b6229916cac63117425d956d0eca58be44088b70a9958b61fc85ab0b9a088430053b391b6190a951c05508ba4a8a470d3b311c1576e22395daac5746b499882a2ac534cc48d654f784d23b4a300c60129ed088e1848222ac4f4dd4afd53538a0e4d4c98e562582ee35dc8ee9448ac4711743b285710976154ab10d3d3270d587e32c853891db1bd447648bd902222f29c3c3fb270d20de3148837049d58764f881d31411309e6138bef03a6317a091c12309995396681824519e9358e0df8d62a5ab141c0b58323037e18a412c94e51641076e15781da83b309740ec48e791ca239c05f887f07a6000425e4157a5aa055a0d4c4770351586eb0d8f7308023db2b0dc3f707ea3dfa6c4c25d0f7d361e6c48d8705ed071e35181c6ac3321cc1eb481f8fee207ab0bc7651e7d31a66348bf10be631aa69bd3490b5634da73ec169213530ce73e8c32960f30cc58392e6aa37064c0da5023a04605bc0bd9028a2db1d5c57c515da30a0fd48b650b58e9e2be2742c7452a3539f63508e7c986710b421092e7146e14e2593cc33164d39de25480dd021538467088e8502d239da129c6db095a1abc2e1415b815e094419187df0fae02f441a91b30017055c0ad800b083a094a84ed09d02de05ec85a509da13a05c48ae5615a4221abc25950638946127c8315613a42631aaa2bc57328ad58465a38ba10be62e8ab07c4a5094645e2b06c057265d582e0ca832929e558262428b22a9d74d1c43a91db0fee129440380d72b060614a7580f0ac0f21fc4195605a6624d32a11c0630816508a70bc3d307a2167c24d8e169fa3506410b82f69f9b3f4412f82651f995356031840b1535355ea6a8d570821106e96490810379057620c841b02ba002c1295603897658062b887651a753f7e06d81089fa33f4412d8fdeabff0dac08855fd82864beaafdc75708a6196aafcc6a50959517e23285070312517aafbc7571c2d57d69ad899b0d9e07f2ad0c2ab2b4157ce34f899aabe30a9415481f6aa07102ca815399a7324742756c6271d5957be11081d8abdb098c9d655eb8e4e5702af4d1cb13361b4429d53f59456534c9fa952cab2f0a94acb55e78c464f2aaf2d5c52a65578e397955aa9370c24a4d55e188060fd476555df8eca349aa97c5af2add3b16762840307f24582959c2eb0bcd459e483952ea1d316bc2d390e89da711146bb92b31c853b1e281846327d93b0e761840107ee4582761d17707ea459a74cce991d8e10041fb8ec29d8f3a6476983f51d8d3a66202840307f2458a74bce9907ea3a5aa59d4b31bb55776231884eab9f1184ae755db8e5a556aaecc8750fee03e2aebc5c50c3d575636e93a8aba7107cae8d1db0a5d4cf604c8507267a4db2ae7c72d0c46111404c856f0a0648d49f688db079a5702ae6c16917694c269849346ab9713bc37e55c9aab20f4aae3c72d0c7d57162d785a721a5570e2c5844d0a715706311863eab7f0ae417b51f181b647c2702c03d088a3812addc6232b7556f62d7955923ad56ee3978175134556e60de90810a6d520e28780df009e0294287890f01b6520aadbc5a72b0d047e0de811f0371191e25d8e348a3f026443b886f10f2159c42787e10c8e147c05755b588421582206c40d2a0551fe01e84452a8605eca3f55b3828e06f29b3c17b26cd3b3e99893c88b7316e436c81f884a30c8c0b7825128813b1676783f51d89544615e9510a73b11342bf939cab63098c87855af82d25644a2055ad80ba382c9be55aba30a16ac87151df8c46477a9c4c445007a169c9c4544d894a140ca2655a982ee1cb44d155a788b6356aad2c05d236d568e1e581c300595686152810e8f971f2c158559f84321792acec6270c8d566e393922c8a8315043315599a08205a48435597861a0bdaacac26321dd4c3e282930eaaff0134abf559380d211cc1f693e3a6a208648dc52cda7c64b32ac8c4611ab555f693385052af94d36020934cab1f04cc0b680f0ab1b0374256558b8b0614243b7557daace21ba1b0c6232af903be06b816b055e05641b0880b026203ba9ccd3990ac922beac188af264956269a388ab2b054f8e007801303264f8aac3c6270f7d203e8eb85af04ce203aac2c0c50036042418681b4ab071414252816d0a55560689d91210b9a44faabfc271235d55f66ad886e90bf1bc43768562901f1cccaac436182d6035c0db81bd030a0eb40ac880f1016217c3fa836101ee55ee393849b0a6d4f5696b91b50125232604f93d48b6323242d855798f2e0a52abbcadd05921b6429b55758a7a0fc2705c049029a382aab9c20d047955c61cd83c4aadf110c1e992050c8d55b602a867aaad7188c91a5569804e51daab3c62308ba213aab2c62308ba) (q (ReplayFast.packedGroup 6 0x4462986c2370819176e0e185db2cc94ade31193d92721479631191e4a48321bc43d8254a3c3095caf3518588da162c0a389e529d24adcad98199033a0c54aa29572a2ef162c22685350a16051caa395b916ad459633991e0a1cf19449d74317836e06e418b814ea1bb11b4a4350db8aae4cfa863c72d0e6644727b4c04129d538fe009930c9b2b0a94187899e9a534a5402e92409a4f1c6419a4d1d828e06d268dc4830d6534669ad81089a2f05dc0db8147208d33b624f856d0a06116c25d883d25c2153a48cd5011232300a673c20d26860a3a601c5cd0c4611743324bf98a0a15b40c4932c97b321bc43d948e963b189c87846b3889e11342288423085238fc0a38145163a2f6460196410d662fe489995b11ead2fe66ca8bf92a8932de7fd83f720151ace6018e3f00fa11340a384af028a12043598425084232dc1d383a92cc615942669053197e26043428292996f38fc0a38c030852108cb20820d236a120422684af0dd61bc465f84a31b89300e58e80490902023c6018bf987362fe2601c06100ba0a3a5fcc3a703712f6658e84812b4a1a0c1494b1d9c7e053424086b3089e109421095df163a2f6434586831806266c5fc91a32bad2fe635786a917f1300e34e869917f352645ef855e97b32c74aef8e3f028a051c24086b3089e11342288425084249345ec8bf923de47b43cc869d2932157a5fcc5c1249a12bc7b44bd98b8212bc8298bd924fe1a748f68bf92b8a300c5fe914a97f334ac67584f11a3d2f7e33b83a90ee52f6621284210abe32fc3cc91ee963b34a471f81450d661334aef844d028e12bc0a68481089e11440388b1d1c8a32fc3758cb70d161a0c303860d26b64b244cd8aa917be1a7c35b8bd9074e06b48da820317f2335e1fa8f5497f333c45c78cd706ae2fe265bc5c11636586c6754c038802457258ecd291c7e051c2269053089e2c743598d291c7e0514266844d028e12bc2408451197e47bc18987a30f62339c601464987ea1004324916a97f32fe46758ced196e17bc0e98cef85fa2de2673c44f08a209f41c04c0385022c9c6018c4e963b34a471f81450d6613342268147095e12043419053197e2c74a1b8292997f59dc65f8ce709e2346265fc4d909b633ba65ec0130036023a601cc4d09b230f258ec68b0d06509471f92c926b6183430384812bbe34a40a286b3099a11340a384af163a414c82d8bd917bf2f7c6908d1f1a4e301465f8d1519d20f6c0e9854b21b92f7e60184d90a8e2fe46758cb719e62f7c6784c039a2e300c68e8cbd1a3615245efc1d30efe439a5eccbd917c213645ef505b874e5212829c4a3093e411258ec14d13361a64964935b089a051c257844f08a2108494a805d2cc606b413e833506fe2c74863911d22263cce24f8573189d34a6aef8e3f028e1acc227844d08a210fc799844d095e120422784510d1649342e095ab225a414c7848f7f094a34a2829c5c1095e416cb348d2999d6301c2fa8d289ed33da42e0924d2b56414cb0d9176a0a749342e095ab22ee416c1fb916520a653dc86d505ba1a6416ca7b9184a2ef2ff4b388cea9ed345dc7618bfc9e673ccc89690cd226609a42d78ed320853cce7be8f851ef63c247c08f330a063da439684a52965577e71f814d028a051c24086b3089a1094210807d041a55cc34586190d0659cc14b83a7075215942669679095e44dcb34912d225e44d42b795deacf312bcb3c9139208a450425185712ced59e624f96770ae615b48a456779a2a33a426f8d22ace71084b37d663052138fe24086b301260834b378e3f04721864341829726fe4a540cc84cd1632382470382f69c8b128c24f8f0a9c7f1204049966f041a59cc1474d959b8e392471f8d951c8a59d62d38ed2ace71204049805d011a0124ab98315037956aeae295aaace3129482d566f87360e9c0dd566d8d5e26e2b35c3a7052d4f0e1d393c299bb1df43c18cdcacd344b42529042a83f0c54ab846b38d6653d433982928d6753d410c86ef0816108403183eb26fe4a54b31819909921abc35991b501264b5ca0f5619807a586258dd5f916355866b0c80aeabf3169c2d58f3aa8b3115c9c6542b808e53e29afc50f0ec20594ae1819528552e2e5c5806908da0fb447a919d02564d7ca0f537b897615b4aa194591c690cae28c832aa3a357e4a9648098e964dea2cbc5970b7d069e40481a723a20e8603383a1019152de23494b6ac7b065c3b056378da21c1aaffc8f528c2155c5c544cb8afe14240d480a329d219dc337855f09964ffa296c4490a5957e606d95ff29a54cb623184bb265a523a7f0c2b302fe205442347b38f66266a6ebc78b1fc12de615893f9044d0ad617f80eb05691c0630387010e121a6c16f85e0919f1b9c2c888ce828712bc06d814b014a2dd4b1e91f700924b7c5bc810502860bdcaa281c103fa00b436d8b0296f312bc06d91f727025444256848f2c6d2dd634b95f896e705c46eb4b5582de05d47d24b5396a62d545bc8b7306762dd25bcc34d06822de2b33c26504b643b27b4c56f0ae23dea78dc04f057a07fa782cf691e0a05b478d56658c5a1672a1cc2f12871598e8f583a70189125624a812701c55986368899aacbf017417382e529760a4421591eaacbb01a423983ecacb70a9c155819302bd596634f86b3054a0aac2568110a3a7011c8e9564b8a2a) (ReplayFast.packedGroup 6 0x3d8c0ee9141068a3b040209137026603bca34804d21b24c5c12b8ec108b2453c208823f2b4a51ec2d5865517f51166341868722aa55448a940ef883e3d8c0ee9141068a3b040778ff528d2013486c8013262e162c22a805301360104233848726be102484a914f01ae51ec92787bb037e43f220fc3451d8203bcaef440d81ae05ac07840ef868a3b0489b84030266128c0ee9141008211b486e858b212a0f847b1950713c229d498b9149001e01340c282570a0e467486c80ef05064474a619153057643f21f0c0d7008205a491494bc868b07748a08041012e11341f0912b068a4524284857f08d24dfc3ea91b11fea3d8c1f9840f00ae117c2229137229e4d34251853510de21d45ec887b0fee12e425e94510abe455484a866d0d0205a406b83cb22a6484427285a715bd0f860ee953d22810d161f0834510f646cc0ee91412256116c89b84bb07ea0e941ef8ff5000e4a540c28b0b21ba42521f0c34510f607748a093931ec605a4a9e9095225643747fa9137074b0fd4935434583ba4504226886f068a4e4c7b181690b1654f41d29094868b21bc0ee9141089a0d1484a87d51ec6162ca9e83a5914644ac24d8e2d29790d1606b8507068a0f840ac43458a0e027443787d703ba4504020880d068a3d8c22280af2a7a095c895845b083e16b488e83a522a6188c9c491550d06453a1d2c7570d0e385c1fb914e868b07743ea914083bb0e948a4840d068a3d8c9c981dc87c321c40c292951fe907761d29149081a0d147b184511d82140c22085a3268e21bc43a91db07c251c484a81dd229e1a0c87e8d3d22a90f8643d87e30ad651842438ff508b211ac233809b28f2213c8aa912b07be0f8432f854701810e966118451245e0e947144e2d87ea44da64ac451245d0e969c984a500823d8c0bb834526fe0fcc7fa934710de21d443d87f7074a102c84a912b226e035c479805708be1392206c3f30a064d1c4378441192a10340b68179212a44749668ff521fa026c231884f0c4e530c8a9440d87e610349a34e299d8238a42348ec107e64d1c43a87f710de21ec25280410b0a56948a784090d0644ac89b91551ad212e4a2894f7212938a664a83f3268e21d43fb84a500821a1c8a781dd212a035cac79136992b3d8c64a8c23229132561f9934702ee103643a91db094a11049839136868b029c2068345245d308e7b18177094a1474222804101ca23bc7fa80cd1d820d142c28469074a48bc84a83f317b253ac4798807226e12bc25c84db254a061405e919b192923be5ff87f588ee067c0d494350b0a4f0c93f919a881b103489b47cb84d25622206d1490a063d8c0bb84a5088a01042b6943f0802100c8a78ec1094a14748a480e50f96436411b804901261034091912b226e12bca4547cb9ec644dcac182690d0e454a394d11d0b5b097c87e434582ee113c2528345212a0e949fb8ec11bca168e2019136868b113c8a985851c5a38a4b0c80d70a0a12940bb8039084a10842248d772b12308c47787d70fb61f742d685af0b4606143fa91db0ac203c407b852f09720d1417f872909161f2a1d2d37f1fea16142348e2b1c5e065c28a85650ac212e45ec922f089e454c9fb95890b4e16bc8a790d9236e3cc400d92df074a059a5ecc3f3081652f45ec912a93cb44dc8a0849f271a3d8c222803d0132535489583f52a8621bc43a887910f6476c3f0959d081e453c4f2914925124dfc84a8ff50a0a05c422f95010a5e213c05791550c7633b6340915293cb550c437888b10f60fd4222803d08b64dec9358ced030a3fd423d89e4ab3b5354895922f299245249358ff4aaaf124424781648097115c13b804aa7ef58648a941dda8f611440ee90d9240e0134a8991530166471c88e8443235a169c12b914110ee43f439985672b3907768ff904f006e101405a80b104ae004c0ee94c321fa454c0df84432aad077612b85ab223a0abc0ee8d371042110443b914107aa143c3b0849b27ed5696ad291532bae3d8cb0cc26321f9577e0668ff4abaf095c8a991ad10ee20842d3803728f6482c86c81d921f956968a992f10c4e43f2ac5d201209d51ee11090d9240e482c8a990fd04ae53129e1c6ab0a222f7c2b2519ba336158291ec19f286a06a491c85692337158c2898bdea1d351ec9574dd78bf2074c6eb4cb1840a01dc1144c5d861e426262bd0e923351c0610693c287731ebc38043b5854a0c3c17b42cf87720b3c1da4bd586b60d246584bd3a47a48ca5e8cbd118ae2f4c2a58c6697a331745e8854517a931762a3854918b932ce19d8355069a32ca996cb271ea522be22088aea35346a49964cdd8f0a3372ac4c4452c3120262298808aa770fdca9d558388925892a38c4412b0523ce22095889197232ca3842a9855223ca987c441261d176e2da85daa77b036c9de42b58d960ad2a5bc44d296d4e960d0958aa73f103cad24e438882390a86dc12b21b5049e09393a48493027c1245323814a4e7a1f7c041264501ae03583eea5ef027c97b54c784e6531aa18d54f28614f1621b93c4aadb1c6c21e47d38f8a1f4aa7fc3fd2ad916e613f85b8a9ef035cac754b388b64deaa42c3c70cde19cc21e83f10a161322a12c87d017e499a67bc3fb19ed4f662b885072c614ebe2b694fea2bf16ac2d7915ea723024c71f937303ce042299fc479018e0a349a1532da46e))))) (q (q (q (ReplayFast.packedGroup 6 0x44549c99111099a4bce25d8c2505024cb41fa8c3ea5b7051ca15527b812638fc96d9390a387102c887868500ae1a2488d9119097a21ec8e1524f88d2113ca8551dfaaca446a612cc2523bd14b62b9872d0a592abe3968aaea3f316ac110927aa3d31a0488d8c251fca53249bf9176a18f03347a94d699ad2481c864845727263ac48ff80b50d0e40fc12b911721da10142d58bd9104221dc1ea84a3222135a601e80431ea6481c8644c258d0e015c88b8c251ea6481ca7390c904ae43b412a960725e9309688b805707ee12f443e80bf297a4e2488c8c252226127c8884cf7819a3ac22b4c57f0a12067ca1a95170ad250249ce4c2599ee3f946b491150d0e1a2488b911d2a02173444188eb184a43b26b4ccf71fca113c34391172a0221f405f94bd093654e267bc3d926fe33da40dc58b0d02446c0668fe50d0e1a2488b911d0fea443c9a88bff1552444488a86f50ae21d946a491ef258256e23fac58b089e1a2488e946107e64374842868122360f6488887f527b24452320ceb107f2510c81f8641240e35a4864887d106202fc9a39113238e4c5c00782570d0243b488d92f5049e512c7f24641a88640fc758911923d244542c28641222e1a2c88e91111036128c889875f095e431c8fc464187f2510c81f9119249e21bc43d88770ace114415185a722361a1454b9113218e1904968c25701692a5e8e38a97262d47a675883f9288640fc92791e910dd493e9a391d72226432491ec04d238d35a6340868722360a8c88b481ba40240fc758911109460fe401b845507b2206c88a8469296e15fc28484110d0e1a0c345911922364f24437887b1ad212e42af856107561dcc14a86ab0d32595a40dceb107f200dca7f881b10fa445c05f93c922bf1a1c88c481b9d62206c88c85e921da471c02690c9047e170413d915f044209745f8481ba1da4c5c13a90c91036095c914c5ab17b1206e40d91e990f653fc88851df8d02446a8eac44507a533de88a910f222212ec8bb8687252a53a488b93b1249a33da154d115055254f488942a98a06111404c80630816535481f84a502ee1f2c86491b70092445c15485a723aa3f94769886f08c64c444275177881645da8eac5a72712390c88794d5207d470e2d3844311b621bc9c48f5329ce095c8e190eca2ef4454887840f22ee21f48ea9184a2ef02fc8bb93931ea545de888910f07e61114aa194bd269a444c24d9177207d475688a840f222e4e4c7a991d510fa02fc9c4868122313da62208f68a3ab475434091a8a3ab44441f9867b21da000420791170d0256dc88c5185a222443c88b9387223545560f38c5c8273138c09c5153841600b28a7c32525e60ec28a4c60f2c294506a9394f52a0647a434d8685234144de38d8770a257127c2b9943ea1fb12ec2b884f88f9716bc3e550d9888234f2827c03d02f64dda470c03d089623848ef4ff5814611e48ea4f6982da3da2760c42727e538be47a80c500ca1332716c3192bd138ae8678e29a276088475b4e17a4d64cc48eb47e58c521f92676c3c70821155e2ab93b097f71abc354851a97b300d4af74b0b808654ba406c3c71019279623680c5003e505a406c46708790fa629e802d07d204b426647418bf61ca60e990d28a33486c19780db0a324c8a32fc2eb05ba08ea22cc0ef209e510c04b41dd8e8219343a892d0812f025c32f9141089a07748a4857f08b248f4a9c445983ba45245ff80979fea197c8a0844d03ba45242bf850908d23d8c077904f1c56025c717953914aa126c25584591d82051ca5b95b3036e2f641ce84b90abe1c4c5818d0a8cbf44dc394912b01de413c4068ff50cbe1f6c439926729aa3b02406c729225607745ff91488e531ca47fa83d903ba1fd48a447299ec6197c3ed88732a8644da32fcf630a3a03bc82780cd1d82197c8a9844f13c9197e7b1865f088a00f4b0c80ae8cbf07748a480ef209e05c4944909483bb077432f84451ec5197e40681dda26e07748a0856d0cbe44ac28180ef209e535476094431ec600c4233849f080650fc0b89095019a3fd42edc069287507760ee914f0cbe44ac2d6c467081246c20eec65f225603bc82794d51d8256942d6846103b916b6077904f0cbe44aca6a8ec1080a2c2c7b18467089a02641e38e2b012e38bc2ed849b095212aca5e937510de10f4280884f0b5a43f22edc63701de413c32f912b29aa3b042028b0b1ec600c42c5844d1c5638bc45185370a6a42549ee875725b24474394816f015e1f5c3ed8d5b10e64d2486c85db22aa18a487e4b0b81de562a32fc0ef209e197ca218f62901b03bc82792010882450232fc65f1d8203347fa846d226e53fc43e80bf161646c44064b0b8cbe3b040668ff517f644dca7f887d08b62c2c8aa868122a6112c98190fc9617197c76080cd1fea2fec89b94ff10fa026458591531847112cab24bfb81de413c280850726ae4252585c65f07b221c63438410901b499c8a0465fa26e197c8a0856d0a06112422d80ef209e0fd401e89e5093e4dec212943f030a243c0b890948cbf14fc077904f22ee126c1fa865f0f774cc4a5e465f81de413c7158e2f29fe49ac33d8ec11fea014402381472a3e46122d6c6290c4e33b48aa45a3873a0f12272c18926a511660668f62883f4c9445e8e34868b097497a40ef868a3b042d180ee83bb1a048aa40ef883e) (ReplayFast.packedGroup 6 0x3a2632885bc9aa71bb41cf9596977f1e0c3c48d5291ff01fc1f3806f11fe17925cbc39b0dde0864acb4b4f972e2d3c2fa8bbe9bfb4b64a4e4d4d9a9a37f477f81731e1537f60b592829a9b05d48114b439a9a2cfe5a18b5106922cfa6a6c56321622f441af834717e9304e5a285f9172d2ff66098bfc98330b2434e80e29827304c2f685fb0bee3062609cc130be217d460a4c13982617f46a64d69977e17bc5a74d5196fa2e0c3c18b869a9f35446a7877f1a7d243e10a890e9867149c2928abe921f086c3fa4519835a30cc1cc8519121e486a687c0cd1d7114662168433084a146267ec0ab17a12eae3fa842b086603144878e89019a3f12599cb330a8f151c5d4854b1769151e2a4854717552cce59a8b330a8a2cf267bc067291130ce188839905921a641974c2580ce030a5b2cf5b04d6451241ecb5d16ca14845ad481ba73650323fac1012601190610791528bb70e1c8a7454387ea4c9c9b4867a8a8300cc250958e883f50741f8436185523ac420f836122210fae31d92b086c30aa475883eb21920d847f29515218d0d861548eb10a8244541b0911324ce21bc43d94ff221e119c2818037093e11042b6943f00d223d4a1d8185210a201c0b8903f28863d4a1f5c2a91d62150488a83612226499c437887b29fe443c2338503006e127c220856d287e0fac81f94431ea605c484285430bb63f922a1cf53055233da1f5c2a91d62150488a83612226499c437887b29fe443c2338503006e127c220856d287e05dc47981331ea6421441e9469259a12e40078fe507d6014c20487f486c30aa4758803706c23d4c9008641238e40fc887804d2192150c7f2805308ce46c488883f3081204cc25187f5984a445a2a1c2a906c23d4c320910f11ea06642399351238e4c5c12b800f08aa028475880370a8246c4a4283f30812446c88b95e71ad244621b0c2a91d6230cc226858b088a150488a82a91d62028c86e846d28c242142a1806911ea4d442048199222e521488d8361103644621b0c46106c246b22a1c541222a437484285070b161134a3082a91d62443c3fa9119221e111404c8541222a0aa47589111082253fc34191df10f915062a182a91d62510c7a980cd1fca15042b491128a8344442a19289210a510c7a981710a0a2ffc88784450a820aa4758803724ce44ac437911d10f61a1488d82a30d16445a2a1c543207d044e0899450986703347f24543a2220aa42a1910f0c823d4c75885410b0a11a409984a307c203348428fe5032614549cc45438a820aa4758803317fe3f9402991110266128c2a191190d0e445c61290c9240e431a612c22117b716ac3e7c07b0f9e0f522a1cbff2222128c1548eb102663f94029854100664f2443c8095019a01ec7a98c950812445c2d382212192482c12b958721d915061548eb1083f100c88842a9a7260aa48888585083e0fcc1fa8401296e48bc88791172226113c03194d50d1646dc257911d05024cb4799441f85521614234937f1fca107ca9e91b1089a1424887840f222e470c2a0903f028e54e48f495c3036e12ac0cd875b24721c4c2af4541855211a420f91b1081e445ca9e910f27263d4c01e84450b0a44449bf8fe5269a21bc43c887b0fc2523ca8084b9223651443409085223205a491890ec883f4e4c7a982a9007a11142c2846922224dfc7f29113093e0f44437887510f221cc43d91db0fc2107c81f8de50a824214a2884b9291e443c205924f2351150601e844507a221bc8d9850507c24b8498e441fa2220aa424f93931ea600f4222937f1fca026494494d5210a443c282817108be47a4444852f015e18ec88c42a9a222107c2a08fe51bda40fc154911d222a4e4c7a98dfd1bf615c48bb8093029a4df488d8765286e4a54a749085035e2aa4ae64541a2220aa488e841f222a15c42a0903f22ee024c098854307ea1004887915f222d150e9c98f53088a4d34437887b24d6443c0318467279e55222a0c41f028e45dc04942a98a820aa48874541a22a116c1ec841f27263d4c04c91770d16163c04991170d121a140919119223644448c2844b0b9a188c25d83fb10fa220c67a956511d6150220fd11527263d4c6fe8dfb1866012411b8233045a445c8bb8543030a519c4cf95451fca06548428507083e0aa43448685221e446488d844b24a2444220fc463223a2f6c887953d00c653542339113207e0fac2b784b9083d150e8bb8c33046e445c02492951fca150c88e8bdb221e54f403194d508ce4504889808d207e0fac88884a1243e52825edd11d222e309488c8bdb223611ac8d891130ebe1cb4888952707f61bd46874bdb984a19743464543a52a3f948bb8c33046e445c116911527263d4c2c786890d0a446488d844b0552443c2f291110b9a0fec9288cfd0a862f6a154c68922324e4c1548f5298674c1c6fe8dfb22ee2a6c81f93530d1608e4118915f186652347f24c33a21e4e4c7a9844522ee432488a92f3184a38fc88c932d0b5e4cdc76990852226162c8d88761032a0644619515fa7263d4c154915ea5e744448bb91152726443c09192f2a6a7445c8bb9307153640fc86485ab26a63f94a1b929508da42140c291b1261e444a9a9d0c9222e16ac8bb93931ea64d4c887953d2226599c7695353a192445c2d59393184a0fdc140932d0b82310a983c05d1fca018c887808100be)) (q (ReplayFast.packedGroup 6 0x1f459f40e19d62445493f85110ac901f6b08900d20d62e547b388c10af501be32985e906260aa40708c190ca601bc2f48311047a4834041807d011207bc0f080c3038617dc4c589890059070e4c1867f0059030e4b88973005901be0e186530bd20aa442f839d05de431c56e82a5036614dc03785fb1b261fd403f88ff01860f941f38b4116a22cb45a387890a4202f44d8901487cf17e45dd8b6d166e2e7c29080bd1fd50f965d18bc3219214847f5407f80fe35a45dc407f80fe2d2c2f58b4c80ff17cc2fc8bb680df038459e81c315ba06cc29b86530bd23064154885f073a0bbc8638d530a320c449e8871507ce19f438b807f08fa032403783e51d6240345a185f317022f041a48b608e2f0c4436e82c9281a079456e82c28cfb26244c2895a893310ac33e43e78dba0a949298595268a0f1c1f383e30cd6206c21c84988e2b1b7432985e905522d1492f86812689070e0d992870ca6038460c82a910be0e7417790c715ba1eac0e1926f0ca21c5ca4e875e83872b744ba85e90622051c12185fb0fea33b4080831121321b6456e82a50386120423e941724c9194e1888b990db2194c3d3899a8ca72e643d58b9903664a1c080831121321b640708b3d18320aa442f839d05de431c6a98add054a051c4ba81c30ebe499422787170e2a203487689e48387113429a92e7090e143496c86530eb6568c0e1868711fe59924f2c75f24ca193432b86870e2e27946ab922f1e652e66154885f073a354c28c8add06222e649e881b31dfe35445bf4b938a922f1a5bfcb7f166e2ef45cf8bb9175a15247198b929aa33bfc0d982a910be0e746a9851915ba441c8898d511766443c7e28bb0a22f2e743c48ba2a20f1aec3638ba2978f1bdc5c988f9170a4ab44a54bb3978e2e948838bb317262f0a889c85f077a1162876c53f02462cca5c9c4e70f062e4a77fc3110da61ec44cd4b9986c22cf4154885f1aa6146456e8b9903660ef429b906b26b640342739113207e3bfa806cb8317860d245b14e338d7a1b0c5e14391a55a0e4259ecb3d08aa48047194f678612341259ec311167a426490387ab0ebd2cf6154885f073a431c6a9851915ba43b40d98b3d26b63d9c8068bc309ce2eca806d35b201a2ed45d8877d08b14036273852116722f14864877f0a924054a1a918e9ecf2e745d28ba70efe116259ec1b315ba2cf45bd8b31173a2e945d3877f0a9224d448e88c30af52cf60d98b3d26b63d9c5e18bc716e22ecc8838783017a460ca1a900c9ecf4d6c8898bb516d62ec405e877d1ece4032889c52122fa443e3c4877f17892cf659e8b3b166a1dfc290917ca20f2ecc59d8549178d41ae5be906b176543b6152885f05de26c25a7c5fb0fe92d165a28b4ea1932ce405e8b6e8bf743242fd9362a1932ee42fe8b4a9c675414615c04d0161038642f839d0a32038421b816281c3217c1ce851901c210940b14c1398563d72070c85f073a14640b1842d01c23e125c9c6f7122e0e423facc131725038628c885f073a058c0af8311164a0b2436e86d301c25414287928728360aa46a983f313721fd4903865b04ae0e740d983bd1d622ccc89c8e330e622f0c81f8bb29b272ec45d685f916911fd628c885f073a0c44592814f06222c9416486dd02be004c04480b104fe364a154c1b305511d763ae85230a4a34b23aecd1f0a4e3502161c2c301f6040415287f52b4610cc21a8a8709310aa63ae95052a2a0aa2858c361208a05ac84542a9aaee0c440a790a7216205ec15450b986c205d482250b186c205e478150a786c241140ba8f588ebb217c1de839d05de431c28c8b250eba3b04a218361211605bc7ac4ec1a8860d840bd81731e31225e6a08be71a9634946a38d390bf2225a6fecc050a4e304260dcc1b1bfa429c0a98be51d822f32853cccf1d822fd260dcd2f18363b062918e2a9bfb37f42918d310f0642526fed0b3214e1bd485c4df789ce1e248be4421884210942b24b73a16244523aecadd06220a9429b86d921321d740e18dfc8ebb2b7497380c915ba4b9c73e8ec10a6e1d74286949c8ebb0c4484c86d9028e2b74152875b0eba114c9aa87f50a164b6403794d90b3a0f9c243485f8622565c34b82c90a3206b459281b31aa62b7442f83610d2e0b246ea816f16e648046c8485f90be1bac3788df6a18f354c28c8add06220e6cab89597036606b437886970dd6217c1648b25218e2dcc6fbcb331d6239046f08df706463c125b9d44316e5431e3d585369133217c3788b331c290a3e14788990521094612f82509e673ccc7c842178736085cacb4c19862203ec60c4975931225d4125506b86922d7281fc783178d3f965d88bb31f8b1df45da4f0596f62e0c2738b7c92eb25d4273897c8f6725dc543897b09aa13444c587b312fd38ce7cb8de520d5364e592815f26b254126c3c1c103f52dce6c38d9316e638ca6c9c17b02de377a6c3c2f305de365c6c381731b2539f621184330a6935366a68f05204605dc73e4f059a9a3c127c2c1b3090d2e36102822306121af45c64f538f62495a799cedd019a405a5cccb5b16f60d245d248978612046c2a58896971f2e3c5cc852117213bfe8be91071f0a097c41e46538a6e49bc354850d0ca614d2758c563166644525cad61109ce2ebc2f98b48968b2d142f885fd16992d165a285f31729126624c87250d69) (q (ReplayFast.packedGroup 6 0xf3442e42c38586508242ec67d189e31546178c5309e21e24360942111fa2d6c48881868feb17dc1e68c528e6b1b4c107806f06c60dc43fa80e101562e3c1e68b9d174a2dec5d184f1222e17dc39a8a1128411fd6117807d0fe920f641e8eb68da71b4c03783110782266a40dd5c521a9083e117806f06de0dc4188820f1036053c0d981ad020219f41dd91af1c1e3d6475b9597107b033467b8fea9037083c037836f06e2206c242867c90370214044820f045e01f4037836f054a383c40d90cf0776361c8da481ba27a44b40a390450b5e128c62847f5a27a1d7613190f281c31d74070420f80de0dbc18887f529ce083c8d747f580de01f43fa8089010a2f4c1dd836f1b0e565c7108d9104c637c23fac06f0622053c15e8bd28cfb20f43fa867d18c91fd62938525189d1c5e3fa87170a4a14845a347f5981230442918b508e2f37f45a4467d8a46315221dc43b29f5196e21c8433005908be0d9822e894f129c7a2465399ae3d5a253c9f7157a3e02217c50f0a16038a1f3c641047908be03783710a6e533c03783710a6e2ca41b78049045e08b61168d86845f01bc1b88537020a0a941dd8d072369057e231933c82ab08dc93691b680fb01f46a9806f06e20dbc0d981ad0776530c11795970de238545998bd10156364203ec15f00de0dc41b794c107ce129c1b1831129861a1c7a981550ca657dc0a793a1057a243c0d682eb085e0d1c0d986890d02113c32d862f0ee60a4c33e807f00fa44ea33ec67d1c563d6484580ab17d6054c5e4467d8cfa37f438a81711d0603347de47159cae3d741108f2e8cfb149460d407d907a01f40704653a99e05560af806f06de055459481c1009207ea0aac68102a917ee6918c531a5e02ac2928f588aef1e2422c45198a3205c40b68f148a333e3c0b4906687cf10a421d865a82ab01bc1b795f706e21a1c7a994c305d606cc0af84a7085e0d8c344844f0cb6121c0d68147087610dc316862f08160d1c0b18d0b0aca177c149812307ce146403f815521da45fc25190688a3302ac5e88d1722710f9e7ac85190a920f9c2b9856d1f2d15267848ac91ef5146603f8f5c894f108c21a865a87cf37f444b8527189e34540558f2c868f019c062422f885e1084a518564841f04040a7415f8d0e01bc188815f011208fc15e814e82bf01bc1b8836f036610bca294155974a2d6c0aa8b9e81c32eec5cf8521175901f607081550a422ec45be8b6b00fa2eba0aacb7b1746445c5b48ba1048e17ac88640e196e22f045c28bc300fb091c2f590f680df0c4428c806f036606b403e80e102aa5414116814e82ab2b7429b820b041e039408080fb164a051c0af822f1d820d1c0aa802c868f108c8ff80251eb22eac0b78360845f25d43208a8712ee25644c7897f131625ec719852109ce046c253415f925208bc18940e180de0c44175898c80fb0c4403782eb078a1eac188806f05d60f143d8831100de0bac0d98add0a6e01f41e2877b0a3203841a3815f19a633545fa852307cd057e03e8527035a14641b0815f02a205bc8588425a8863d621a3c07d0aee0d1a193c38f064d0d1e14f80e1062201bc17583c50ef606b40d98203068e351c6088ae917ce2b9c37186bd06120e3c212890f1a8617cc52588f912022334425882b023634e42a482c70392088a2a4c69d0dba49fc6a083d90ba1109618483112a0a0b240e486dd1a8217e453f89011056089c038814e868f01f40708523062201bc17583c50ef606b41a38be9179a0f9e27382c31ecd0d1e03e80e102a614640d681b315ba14dc291815fa1162c940af8163214e004c21280b081c301f4188806f05d60f143bd81ad0366146456e80e11a4a34bc6678be51812054c1f3834718aa4f446968a7f11f24ab449a879f1a610f9e3bd879f1a6224d448f8d7a81c306cc56e853700fa14640708577198d038603e831100de0bac1e2877b035a146456e852501c22f8c666838f02a60d2c38792af21362174592891505921adc0c340e180fa1494188806f05d60f143bd81ad0a322b7435c80e107ce17e42f985490aef0d2c1b0454995ba0c445338a651992332c36e890f05910f9e35c85250ef606b452588f911f64ab4458818717ae1e7c66882a98a920e5c4a5418786962bc2070cbcb17e60e3c0a9834b0e1e43a4578407d862201bc17583c50ef606b40d9851915ba01f407082a9030e2dec5988b9d17462d1c35c8a4b11f24ab449a879f174d061e188806f05d606cc15480e100fa0f140d682030a321e7c0c343e3918215da0c3c7271c661dec56e8187165e2e1c5be8f0517060e5c5c941878e4e38cc56e8311053e1c3c1f38b3517622ed45a4838f0dc60c2452588f91202233442a92ad109620ac3b5940b030e2ccc32e8d7b20d64f445bf90ed07b223d471b8293175e2dac1f18cb117210f9e29083e716722f142a48935123a230c2bc43e78a421c9c71984e70dee0b0e48188c30af90aa6070807d062201bc17581ad03660f1428c8add0f562e145d28e330f3e2eca070c31100de0bac3d883c480fb17a4189807d062201bc17581ad03660f1456e807f172e30943d58d930a6e0f941f38b4116a22cb45a3852109ce02f4803407d8bd20c4403782eb078a1dec0d681b305e6146456e86dd281a07949e881f5059203ec189897515ea1e7c3d590ed0586086c5a2847d01c2) (ReplayFast.packedGroup 6 0x183c91745779ade387c9788e18854f061c1bc81871c4a0a5c70f86231b62119404082e50d5a16fc70c868b0ee60a9c70094f50b921814332857711ca1b4c6f342a788b2387c3118443054e236c321859f0b5e15dc6f342a78c46026c15382ab0fc62234ab3947d25c614040c28e1302ce545c6e985051c191b4e418824f1bdd16fe7128e1f0bd21a9ca7a8e0128e6246214bcdb1030e389423280810d0e1a9c70c83791bde0a5c6f392071b1a03346b780490aee1954af842979c4a20dc127865b106653d440e92291add07ae4168905149502062df8e19030e16dc16d82e70b7e090ca7a823d00920b9414b81eb01020de438b865b9c4a173470041eb8cb60b9c2df818705ca0a5c0f583799c4a593c6d841eb85b60b9c11e81870b6e1a7c369868d06f21e6460e8c8d191607ac44c47998f321ecc2f88c2103d632923d9cc1f03d6328a3ccc5ed0bee32aa1bcc33703920a9c15287b10f461e643d7837903d620f43d985ed18f632046578cad19360bec3648a148f6731fc6538c9919521ecc63c483d98ee31f46488c8f190e1ece17d96428da71a2450d87b28cb7061c2db82db05ce16fc12194f50cb61b4c70c47b38f6620f460e8c8d0caa22662f58c88907b17b42f88c210caa32923d9cc8b183e32ac32a85f719451b4e17382e5052e38946d88e011bde0fdc9f5465b85b60b9432d8689078a16fc34f8a1b0d5a061c3b982e7047a16dc12194f500920a5c24280811c4a11646d88e191c0237bc25b85cd050a1b4a38bca330da728d44d3465b830e16fc16d82e7048616dca7a8e191c4a387ca9d8e0084e3013413893648b7f061c34385bf046e36c46b780cd2a2a36322fdc77d0efe32722dfce251bce36c470f84430b5e188c32188db23c64bd46f745b78c161a9a2bbc0492a9d125615282ab23a5092e2d78de6830f1a0470f86810496061c34184951bde38646f380490d621a7c2de8577260a169c33f45778c4e3634700855d87ee39ba24ac68305b61a7c34287030d02092c35881c90b7e110c13e81c92b8a37bc31382db05ce072411e864318d62fc446e88731c3217f49a443e58be22bca125d393030d085e2428cf8841f0134aa741879ade1a0c70c8def0d02531470f41018c8a236c958884f1c261414b258dd281f715741d5812b0eea1aac267407d8726045c425406f80fa01bc1b7831101f655fc8d781011cd503ee037820f00fa0c440a782bd01f6184411f40fb841e533c03783bb035a0f940d9836f06e2061c2db867d015603ec376889881f701bc1b781b306e2083ca6783e5035a0eec0c385b70cfa0c440a782bd01f6433412d90f081f701bc1b78311041e053c07d810106c60eecacb83c103660dc4a6783e5035a061c2db867d08b21b4c0558495057a092c03e86dd0f6615cc10b8c251182489c32d4187830e01bc1b881b3041e533c1f28311029e0af403e8f590e2e183c38a4187841e533c03783e503660dc42fd8f590e2e15dc0c345fb80de0dc41b781b3041e0f940d683bb299e0c440a782bd0b6e19f438b818700ee3a5412d8ea08b6f20f470795968aef01dc72b44b19d6e395c0bb8e74892b2cec59c857716690f9610781b300de0dc4a678536841f06cc03e806f06e20c4415283bb028e39ac107853707ca341c96f43e58a6e1b7425983c90a16124429c84292735083e0a384af054a0c440378363035a0eec0a3807d1cd607940fa86d303660f041b794e7096212544b1837108b2083c2db8e0f1eb2411496f808f0bf6244c2b8860f227244ec9bf846923361bd41f245fb82d2422ca0d8163151e33f489c45b788b219f42b9891301563c0c25085fb1a4a1bd411685b71eb9244e5ce8ba909aa2ec2107c59f02620ab489690431eae05dc10744958de22a1c96f802d0a7a506c24a44b186e2248a125c9750496255c25889fd1406139c5064911881e170a487c6dd0b8523fe8468169208d196e5b58b710f122dba21dc1f503ca1b74152939b0876196c44b48c196ba2df41238b6a8b2f192c2cb48978e4a2c0a42fc40f0b81012e02585c08feb0c2427585fd0df91cde2fe927689633d64867825b21e5085e1cd82172831083e0208e43094a576203ec07d041e533a117d3e9052508b67b1872d1ebd083e037836f00fa2ca410781050dbe08bc258822d2b2d12c61dd806e845b1a94258420f809208b20c3c7f5171d055633e81d10e2d01f6037836f00fa061c0aa82bd020246bc1078f5f0b5e3cba107c06f06e2083c0d980e0841f05540378187045e04041b791af1eb1055642f8187041e01f4037836f06e20a940d983bb0e6e37cc0aa485d82da3c620aac67d01c218f45e98f031b22169c2528f5d19e205541008e5700ee1c5a39bc06f10be061c117885d1eb255fc39b485d80de0f040d98187041e08bc1b7836306e237cc7c7935b1ef63914a508c3d10ba314242fc18700fa01bc1b78df31ebd1fd63fa85270a4634023faccf10a4a33a239bd0f304ba433a0c3c1b3030d1cd60bb87ca830f01bc1b783710e6a19f4369820f06c61cdc6218c6d18a230c46358c5f16be1e2436184eb030e15f446189128e6f01bc1b783710e6a19f4369820f06c60cdc18882a50fea31045ac8c2d187a3124623870f0d8e1e2427387371222242c47e88550dee3d9c19385eb17da2f3c622839d234d1fd6037836f06e21cd436983630fea)))) (q (q (ReplayFast.packedGroup 6 0x1ba416c889d09812af6ab68d0a94cb00840088108926b40a404b8f20830305fc04b81808a93152404b8934831b054c0c64895912a032a525c2ff100528ee2939028946f03b407489328d931b240e98b7880fb1b9c03e43e387c61bea03ec20900f928d635f929c9467045ca684a1b89ea1bf250ac30d06de0f12508c14100dd27f6377821905ed27de1c3820506064e524f2c4a909564a5a4e7c09d088655f245fc055026601ea1c8c391117d266e12b94e717a5248e86a85ab2295247e491891e92d310b4a53465b841a196a476c5a708025722359c2732c4d179628694170a7505a62c68968812f05a40bb8097211503bea3086b329d1025e2f28169012e3a0c22681690b1654f4476840f0d161a0c9179093081e1a0c077498587ea4d32077d087211a03bc1fa8983897615c43b294e492b71404af595c292af1404ae148ed81ca05a401c88ed1306255ca9e84a3211a256c22583d710de423c843887b270d260e31b844d0b16142452a84692a7248bc36b91490966488c1e486ab0ac2157c0d087931a1619fc4adc5a7211d255e0b4953d11da05d44ab895b07e6128c843908d212652f425d8875112618dc05386850102260c94a93b11baa56b42e08bd304fa571462c49839f92107c7e5495b82d254f40ba80e512ae0fcc84388ff24d61eee25187ba92af46c4216846b2b8625d484f48ed82d205d42f2895711da42444ad875706c1256e2c5844d0d0254f452a95c30a6e142c28684c70d124b043b89093211a42542b887651a9234ec37a84bb214923b64ab85e502d2162c04b80e51c223a347478757276a570c29b8e8b0a1a1a243408e9325821dc4748857111d9255e0b48687212117960b49088883f1bd487e44078bca493410d919c812f05a484480cd012d02b696c94e0812f0204099895702d200e40ba80e5014e02644ad8407083e01547de8569210a23fca7f84bb015a22044428893012a01ec11090731306424c342809709fb1bd42b884fc930737542f4865d12ea570c21b8501298e4a8c848441f9f7a17a4226858b014611b42b49085210e01a447a9351033252144ba95c30a6e142c259855b0d36107a4bac7570e9e1a324adc957089a05a42c5895b1f7a51848478409210d256e0b4895b1f7a0ff44ab81690266423c0b4856901ca029c345909111fe025c22584bb12e315c4aa4495b8d0e423a4abc16902ee422a4a5cd491a961e2c66f4935a0b205c4813492981da0aca491c92318721df461b49238f0a1e04638491f98ea30ec3c58c72923b189c12e86429233108c00b80b2922b09cc78d49138dae12b23a1c7430ea62c0a46fc5030e5a4e3a164c6d90591235e06b8505094a4d1c437887523661fdc8ed944e9183505c51b489985d60b74121455b8ab652a2448c2090cc207a20c6c38f255e063440c885a907b140c23093ec86f70cd41bd48378a1225a2381c5030e05150606b85409067103c16d48318e1e0c9a40ec20d04751ece06e804f057a12a408845dd88d2144421e43ed88024d32036c06d0bba0fb23ccc04926191ca6222932e8e2f00f40b88505287d1c0e04d95dc8da757fc5c546b1860e500a356c4e3139d1a7e18c87028ccb0af402788de874f0e9c990465b874e54fa30ec6c506a20ac2300c6d128a9172615a9255027d16fe023808c8b6f046409e45778d7613dc37e412d825a2caa20bc61d06250ffe009816086f3107420b856d093e14a216dc2db00c2017c9ea42db811a023c11891b4849f15c412742a78a6212b2151c09f0c52117444842a1888a5832138d3310749093e1fe9630849706c406240818542387c1258e190102095c1278de71bde098c1308d8d06c2013413886112be1093e12782a184961a1c70c424b8102095c151824b2c8e54642f482e705b60a941b082a7048607e432882a0854f17a415186810d4e092c04082572c8e111401e804929ea57c49b28e010cb6087c2cf83f711ad0a8e12580811c3e098c6f7424b8bd20a8c153808104ae0b9c16d8d8d1bce092ca738242854f0a8c6c692071bcd0a8e15180811bf609646f742a3849e530c6c6424f9c3e020412e8dee84971ac434f82a50b7a07e2107c4770b06067c51d41878bde1ca2080c03d2bcd0206040818705ce0b941078081030e0a8c0808d8d05ce35bc153824f0d0e481c70c91b91bce594c125424f830e0a8c0808d8d054e35bc70f95151bce00d412787be854f0a9c70f85af2a2a379a153c687240e593470c42a39c4a18a46f74297977e353a080c081030e0b9c1728101041f0a44a7441018202061c7128d6f0062083c3438e1f2a66093e2018e06841f35bc08081870102083c70c424b9c4a380432d83ff0c01083e0188e2505ce101422283d310de21ec15191b91c010406040818705ce0b9416d859f0202387c3438e19041e090c2d58de72a9e003c148919c841f597cb264101841e167c04081870202092c23682e705ca553c007829123d504063458459089602640c38e25010211b42db861b2cba380422e91b11c1a1cb4080420f8b4e3862040c0811b620a5c1538d6f049e083c0668d8c841f167c70f820f0495093e14b8e1f030e389431182a7049e1a2c2bb424f852e387c0c38e250c46093c46d84430c85093e14b81870d1a11641538d6f1b6237bc1bc8e1f1c4a188c0668d8d08a202048f1888d049e4b8c6f38e13041e) (ReplayFast.packedGroup 6 0x32ec025890524c23364681878f020d03fe07f8c011a06336458f8d1109ea05f465d804b120a498448187c90f1e0c1c1db82d724b103fe6818cd91a2205f465d804b120a49843c780ff03ce312c083c58d059d03fe0be8cbb061e340c66c8b1f1a2213d4025890524c2240c3e4878f060e03fc19b82c721321b7c68987b719e6148429b8df681ff0ecc8d58387027a3244038881c80973364681878f060e2ae455b8d0519e6012c58f84f50df61bfc35d85e91a1204746008963061e07bc07f810707cd047618386fb0d76342435c8d130dfe17a4349868f0dbe0a9437185f31a1a1bbc8b285951922439c1c3921903e20edc08c8c4b10c633ec42a848d064a171c35a404b99b20c1c681878f1a0a33cc55c8ab706222ca456e81050096300453f81371a12312c0f281f5023a049453f8d09066e0c1c37d86ff0d1e1ae42f98d131a1a0dac8b28cc50bb632420becd1119b2340c3c7830702fa060c6828cf2830734446818cd90f1e05f45968183009630020c1cd11279a17a435f82ad060e0b542f98d091a1a1b6c2ca916519220ec443392ab056207242e1417d99b2340c48292611a222cb43c782ce826f341453f8cf31a1207c4594412589b6053c67d808f00c6210a025ccd915722adc1a18c4b063a3444183804b1a061e3c0928cbb173606f40dc8353059e219c47e8d0519e62ca408281ef03c207b468486bb0df61be426d85eb10da33ec68691f5034214f2092c78f060e1afc1a682cf10ce4aac47e919f0566341437d8d0901ca33cc26d86db244633ea025c1370096336418e8d11060e0d0c62580811736482c1a980ab02fa0b3c1d7878b07060b5c1c483851a262f7466281af06c2364458f836b197628d407386f51e063d74092820082fb0d4c0e48d09060e2ae455b886710c621a443292ab11fa215441c8813233e09bc1368cbb0c6e18f418781e103da344c3d4817d0eb21a843858719198a091c1938c9117ba08341d3417d9a121aec67985a70dfa127c2518182826f0c74688804b1a121aec1a18c4b19b20d6465d81370dbe1b646798d130f160d5431e82cf10ca22c459b873a826f0d6465d830f063a34441a18c4b19b20b1c165833701ca2e6c0558137198a0dac689878b059e219c432925d1026129c0c1852719e504de1a18c4b06b232ec18782c705962e6c05580e5066e0c74688804b1a121aec66c8307070a0ebc433886511fa497440984a702fa33cc0a98bdd035e2c7c27795cb026e17a42f580711a1a084412043598096342466c831d1a220c1c1a18c4b069a467c0ea884110ca0ebc1c48bdd035e2e6c58f80ab01ce3cbc98a9034809733641a18c4b06b20d8466c804b19760c7468886bf060e0d0c62583590d62219c95582b3173603b467980e510ca204c1c086ad095d21b618d811d2c7e053a025c31d1a2233641a18c4b06b21ac443392ab10da2194409925d11fa0c1c187940d12c603945cd80ab030605f42538cf30d7a149c689836b198a054c5ee81af163e572c2f486510095129e66c830716522c7c0da813921b633ea025cc4b06b21ac44b1830f10ce4aac436940d173602ac0258c4b06b21ac443392ab10da3cbc2538a4f1f321bd42c78fa0949f09747a586f50b1e397a436c1c903de293c65d46ad8a3a14c45cd8cf301561af40c189290d591ac6167877b0f16344c36a858b060e0b3c1d7878b070a344c6628651248d0d661aa83591a251ab665d80e512c50c7618e87af1301171e38c8cc48b1b0d4c5cd4359866e0d3465d81ef18b90d0e0408cd90b1a340c1a18d11060e1e3c22c87b7166a32ec2e38867255623f45998f1f1a0a136c6798cfb0dae12347fc8b1f06b2072471880e50965171e4368b3115cd0d6618d878f060e2ae455b9573047a08fc64882f105e60bac105808310da58fc0358867024e23f467d84db1e3d0d0e2c6831d9a06020466c86eb063a487430c8d130f1a1164595835919761b141a882cf10ce4aac30e82b30392039411e823f05e20bac1a1808323da4854035869d19e614dcb34949909a233ea2c6ccd90b1a0bec1838cbb165e34422c6ccd90b8e32ec18781e7166a344c5978d110f1611642c686ad19e62ce458f81af17362f741ab86b106c2218c1b488551062331259cc4ef225a2cde2938b9a8d5b336436f8b29058e2c7c19b8369198a06d41c290db0d5a33ea597c7af2525171e2e386c50d7e344c90e8d108b8f33642e38d1306a22cbc3bd858d059e219c95582b301ca2cdc2578cf2966f24a45cd4b2f88b21e2c4c08d108b8f1ea432c8b2f066e0db45cd8cc5070a171a59ac37522a92cce2f486190c22344468486bb0df12cc61c283b3066e0ce419f8cbb22aa344a436c387076d0d0e1a181bc86b31864189434381260c541de83c117360d0c62594e701560d840408d9106b20d7c96f8cbb1a262a6c9434343812621b45988cbb06860d82598c1e729bd21b6023927a86872e6c19b8343069e0d74662886d19b1171e1d7886725560acc49480e519e614c42e343b1870e0ec216accbb05aa2cbe596836085ab0cdc68885f91976074c18486bb05622114415884110ca0b541114b2d869e2e6a436c86d1a250b561028c9105a20b546eb83af1a260ce41a68cc5206e312a595c2fb062632ea575c94715cf331481b8c90844f081c2fa82269593142429c417f95d605fc40a885a913b)) (q (ReplayFast.packedGroup 6 0x436c33b8ad703e2046410491be8b6303941ab80170052295c08482fb100620fc42a883116990e1e373845915ce29fc1d6878b079212b48fb86df280e2f7c52b8ad703e20a7417d8803070e082441f884b023626ec18fc3ab25510b4e18f82d30b6211643c584af0d1e187452b468f86ae0bec401884110ca116457383ad079212cc34c8bdf251607c22d8c4590f1610cc211853b158e149c82242d3863e1a3c16985e926b62db4257835708b2181c30c860d0d8a1cb43958527148e2b144e98ac305f6200c2c881d30b622112362c423002e02c4785448f957e18341e68ade85a71a3c18f935b16da12bc1e3848f0e721b14787939305a51b161fb84051e0e4e4c73c468f863e4d6c5b684af078e1a3c362905520c20fdc39c848f891e33b239cc35708b21e345538a4515422ae48f782fb10062d0449e884715461f2408346c5878e30cc2938171159a12145af8aa1204a0fdc816468f863e2db425783c70d1e30cc2938171159a181c30b8b5f16822b14550902507b62aea347cb6d20890c7e18f935b08b21e2c1d68a7f15ce2d7c04b861d0d1e2b1c25280e9149e1b1436e8af3079a2d82362c31108464ea416595131eb11a3e1e486df09691876219842307921a3a18fc35708b21e2c1d6843308460f2c1e483c7063e147429c853b16da2b9c52b829d05f61b140738a4f10862b5c25986e90d321b6c5ef8af303e20e1c529881d2536204c1048b711096214c41f890b11a618742d785ab0e7207a4387865d277e29da5b8c11b169b06bc4dd4a53870e0bec0e9861d075f210443283ae863f0d5c22c878d0056005c1e38b4d16e212bc51b831f16f22d7c5a0848528aa47bc52986cf130257d4303852702da2aec5618a471542274c56281d307b641da5bcca4d01da2afa529ca37078e1214a2a91ef0d6e1b3c4c085e90c0e2de425180ed14a645825bcc3c71586291c55089d3158a0bec76281d3040e01c45bc4b718f16295c07684af158d28de51b8a4701ce24fa5a6c4af16992dbe5788a9d15321dfc5444b6d8866108c1e4853b16d71b442594b61890a1e9a5a2cb4525950b061e583c9234a0b049224b5f886600a40b28b2d02c12b9e573878b0f0a2c32347c68f0a752d6e376871301022c0a5acc6d716a30f242564b4d959a03b452e4b498796550259bc3cb166d2d165a28aed0f0a2b925a2c78f0f0e2c225a1c4850c3d2d061e483c71241294e1e483c7149a29745298a4507b624845244b3f875219dc9254b3d8796073c0e88a5b15ee1b742e24b3b803e10ac06291eb0cee407259cc6d109592cde367860d0b792cd622c84330846005c1e48029131e14ec3c5898b166718049ad86d1021212ca598c5850ffd1a4e01580170daa1a4a597c78314092cb62ac87fe93f30f2c1e389f88e83279c55a8af70e82296a595cb2b165a2bb43be8ae8965b1e0c3c48b0c96572c14584877f15c9092e00f842b04950b461cd828e84570f2c1e386732345089611582d104492c7eb0e81cf03a2294239dc73b15692bc65788b0d0f0e2ba2578c78d0f022bb253fca7f160a1e3c5744aeb89aa2b3a153c6d7054d2b9e584878116090a561d5829495bb116453f878b0f0240745844ab788b22a6454a877d0f122a7480e8a8894ff1e2c3c68ae4949f25343c5893893f319c42ef4241862a00ac00b824103fe55ca4a3c2df2405178e1e583c715de178c4ee49218aaa131a478c6ed0e262c0a46bca950bd62a3230ec2fb0c3922c6a0f91fd093117b657b85ed1569217650785eb14110f9642e83e5155521762f6885c90db2a842f68ac290d32ac455a877d157107c60f88a20903b20744f34863879600ac00b94270d9e170a42ec5eb1561204e4098afe9073283c50585f3138920764e6878b13c5204e57e878b15211e9e5408ab10f162ad239dc07912a1002e191800a818700ac00b801f0052030a349c6d903f90cfeae2869286771cec19d833f14251cee4fc834915311ac6211801701611ab6497896101ce27c2349cc570b5643aa347c6df0965196e0df862925ed176e27484ef181d171e211842b19da121a2cad5c50f7d129e0b584a68b1b2afc1f38ac6894f110402088d6891f005c00f952087cf0f241e384f509b624fca4c8aba8763025c81943a788660f2425784b307071b5cae1436992de29841a58a9886b3018c02f927e86a74eec27d434d988230fc26d8c468687160cad9433d821a563408443258882140c2b794b4863b1104a5a431b8882511c72142d58f4e1a7a169ce7f07f2415a167c0cd1fd50b1e1899215021d0b0e22e8920855b0c6c32d426f812e21747ac426d81d6292a120c3710f560c34ab841f58db658520f8ca3d0f1628e20f6d529004e052a0f3c7930529079693a822a82770c2c09d817c83c30b4c4444183891e12b20bec6bd2b9504fe35c87890df504de36281cf05624fe44a3412585fe039c362835d11e104769b08550820f135c08c813e81ff1a74aaa404b9a2233640be8cbb0096240441580ff020e312c08e81251a260d5c5cd412586220cdc9e88d09060e2cd484c8b9b1802072419e85f915d504760838c4b02fa32ec07f83111a223364681878f023a2cd41ba8b9b18022b749e88cf31a12139c29185f9058504760838c4b1a2205f465d804b11f622c466c8d030f1e344c3db86b9223a0da46628b9b0a4a2bc2083cd1102fa) (q (ReplayFast.packedGroup 6 0x5c57b81fd079a17e40e98ab50c12434a083c45900f21d8c5958aff020e043c57b83cd090a2ad2087c079160a11643b18b2b002e007c1e384850c2221a474c84eb0be20484046410795fe296c22c80790ec62cac4f38107090a21a403b8079160a1afc3fa88fb1082240441583010846005c11381c9039e284c32a810f05660cdc0588280821f03b44c7410795fe2d0c0c34079846a4a941c3807915ee08d418c8ab5079a59845654079870e08d422c877f020e2b7c9ad81b3070e29442428aab03862b0c00b801f0052252408784ed01d647cc30c809113ba01e473d4107846a4a9422c877f046a0c6408382b505a6598455f42d3846a4d6c0d981c30632291c49f802b002e007c1e389812bea274c04881d300f23a5a15ac1c31541041e22c877f046a0c6437283c9078e0f3455391f30bd2181c30c8aad13a2081c9ad8a45053a0bf40e98107154649fc5438557022a24f44d582b5072e4702083c4590efe0f3455386c10e1a12241698107036624f2169c5910dca234c34a8891053a0a7c5118a4514c60d8cab84107900a041a11ac763017211645b7810583862a0c1c380cb890a2a341e68a80817311641d680b90ec61e045b78ae7090a070c1c38ab515960f3457b40b981722c3422c810514fe0eb4582830701962bdc5b08b0508b20f241e385f7079a2b2c10288f9120a23349158235203a26fc9e08a7b05a6248456c42d38dc6137c08d94d108b20f2c1e382030bce204c10483db03e2130429f8aa8846b197433b867103e2204c10481e8840b17dc35d83c70aee1bf44a884df10862b62065c0cb08b20eb408280b9161a0c144098a7f160a0c1c11a82d3103a08143d383a90cee2f7c3bb901d0e3e14fc2aa89bf14f62b641c4829f09be0f6c08d889c819711641d6810501722c34182881314fe2c14183823505a6207410287a70bfa007c21581f100ee08a419d865d203a26fc06582fa867720b44828825119a173c2e9869107ea1bf218fc951150e2b6217dc017003e023c03b82fa860b18144fc4205840e0814409822b03e10b4e22c83cb078e4a6c40982d304122cfc0f842d3960a11643d383cb078e4a6c40985f10c220c1418f8acb10860b4c19cc4df15b10c7e2f884eb02430f1c5438120860b2c1422c87a707960f1c94d88130be21844371895109ee0b4c565817d120a0c14090c12115b10c161e3855501f61ffc4df8a3314f50b4e30883cb07921b6c90892450b86195453d81c903de0cec4748a5a846b041422c848514fd04161c381048387005c1e480291665041605c8b0d03862bfc57b83cb079208d430c861713ce2ad41e68acb0da249140828a7a846b02e458681c315fe495c11a8ab51286061e52d8af70056005c4f381fd030d08d692b8af70056005c1f983cd15961b4495f81fd0e81070e30389f8826f185c96041058c0225441828079020a4d6c52d41058bde081c19c86c8817311643c6810512fe02e408282d30d1e0e1c242822b075e2d041d4867717be40743bb86990e161c7c29f9455257e04dc1ab8389046a274c562893f1576299c1818207023213840e14235879a2774577894915a629c418182070232135c0e1c3db053e227209bc9d115422aac49e8aa314c62ab418182070d8604643748489053e0e1411a40b9820a0b4c09b81c30d1e02e418f8485070e0eba18fcb41165a407418f86990e16515424283870cba123c4e88aa115562a8c53186710d86122414f88cf1559123e3388559079a28c44ee8aef12922b4c53886e70bea123a2acca2713a62b1449f886d1576299c373848f80f204642ac40b98172250c1d7831f0d324afa1d7cab915f60f3456641c388b21e341e38af1145a03ec567898108b22bc44ec81c3060608142f486070c1a185c5708adf154e123c1ed86010ba22514469882d13b504de08282d308b21e3409b8af1145a26cc4c089d90b62070e0e18adf070f0e1c1d745b188b22bc41e583c90bd2181c30b8ae1154e1b9c24786010da22514922811700f229b42acc29f13ed070e2cf89d90056005c92b89f903fa29340c38ae0826f04141698981020a0b4c34781c304ae0ebc1aa84850ab217a430385b114622774181813726b629422d8c6c10c7a16c41e6861c8d1f0f243688b35095916c64e88a230b622ab230eca2713a62b142d8c303040a07442c888268ab304140e1825705a60ebc2428017003e0f1c8f79257258202442ac8e9906aa2ae44e88a23148a27e418181370bde2ab22accac3136e2aac4a489dd14a2045c27681cf0b910ebe05c860d10c5070e08282d30056005c1e4801f0052121459a896112e60e1c0e183cd167225da1c3c655166d0d5e4db83cd13590bee05e8e6c85a711643c5898a85830b043388677102608240f842c1840611641e583c70bce204c104820703e220741d4924a820b11643c583ad002e00a41ab82d301ca16c453f8ae716be0414084938102160b0453b838505f626ec1d58559280a0e1a17dc3c902a605fc28e84ac820b11642d88a7f15ce2d7c07283570f1606bc4dd861d0712041452b82fb075e200a30ec0e506ae005c0148111158e0b042938a77070a054c0bf45b1802e00a42d8860126b604422d8c017005234621c3c813070e1b9c22c8a7f15ce0eb407283570f160f2c1e4851d0956491453b829f070a16c4082894d060a05fc0a989bb15ba) (ReplayFast.packedGroup 6 0x26644ce89a125722692092c07300ee24f2087cb1f13ba27240ea89c480fb043c05c807d03862a0c2198423002e00a44b7853b0a4e4d6c5218111025d043e03e80790866108c00b80290632043c0e181b30a76042c09a81392be6049209cc423038610cc29d807926b62b344c98a5d0a4e04be0769044824b0eec19b8029038606cc21981b102c20c64375801f168204bc17b8203250204949ad8138824b070c9ad89a5126e2904533896b14d2045c26b8124827300a400b810b0866058409c89a11266259c523815301d228ea09cc29f0052005c0858181146e4114293893f135a2aec17f811714960e3c09c4181853e25dc4ac892512f60e3c17f811704da04e637491c0826b00a400b81b30216108c0588433036205846a6879b1325043e03e842308564a9424341078866108c29c4103942e29741ad932c81f703ec4b0834b13e903ee1af834912d50246468941480fb1164048878900f202e403e8a9d15122cc422c80910f1202e403e8a8900f22a7437183c714c20a7c0818ab701f606bc33b8671150a24e40f888130232138c185838d04120b643e4813d020e01d43d3410380fa040c048410788b21e242428a88820700a42198167017226a4530870f12de0da4193815310b2216c9558815030214742938a83020624e40878a43095e0c04072880282070e3c14f807901722a7422c82c1020501f622c80910f1201f4083897f0dc601e40d881b312b2264c4b58925071e04e40c5829f0616045c32e867112ca261c05e82090511041e03c8433005225fc0d88161026a264a03ec45901221e2403c8433005201f40908107165629341ae820502c204d2083c399086600a40d88161020e06cc09081b1049608ac0c58a17015608ba090c399061a0482117c9550846005c0588029021229740738f02845700a421981610732108c00b80b1045e0cd438f8a17138628fc05e822a845f0e64083c365243501f6211801701621164048878900f2041c5368a7d036206cc125839f134a24dc185818b143a02f409c867114e608ac4fa8a1514820a741ae80e700fa20fc525422b81563bba0c5c67702731614ab14107805210cc0b2810706960a7c04886e300f2116400f8139165606c40d989c312aa0e3c0a988310616045c42d88570f822064101818b017a0b4451f4139869611640488789003e10ac1cf8a150272293410280c5031a41d4516420586020f1c0d680fb128a2b3c08c84e3146906364eb89b282730d2c211801701620f2401483c7036206cc125810920ea06340e789a1124e0c040738a4b108e1f2409c8921135d073e0a980bd1dda025c7d2418d802e00a4084899d12624b3c50c410786960a7c22c80910f121b8c03c801f020e281450b81b103660e7c4cc892f071e054c418830b022e216442d884d1032080c0c5828f017a27b2083c0290866059422c8079039e108c00b80b10156041c00f8b2b147e06c40d9824b253e270c4aa89e9011606320e7c423002e02c405581070846005c058845901221e242198f1902a6073c29c8a2d1eb22f7c8fb8c32839f06c41259075133906360a980731d05024603c80b9152a2c241cf8091061a28541e28a0f12320d8c53b898b02ff007c0558107147219dc1178aa8820f091c7a0409194ae02441ae898a812302e454a80791612295c048810702fe25340c68a4a82ff2b9405c8a9500f22c242198423002e00a40d689bb02c2262c29c80b10a4a04d453b838f02a624d4072817e826b0e7c940410781722a5403c8b09073e10cc014883f10aa041c4a681ad137605844c58831250229da083c07916120f1c0838117023226ec07d8ad6820f211c3e48a57020e0bfc09a818d81ce262a083c07100e601d44f18ab10c3633b2048c1b1036626ec4c5894d06ba0bfc0738803107e21544188b3114ed01e605c84590ec601e459580910efa2a540838a57036206cc4dd894d1316045c17f80e706ba200c42387c9026a01d42428ab0830f283c52b802b002e278c0fb92c4820f01e405c845901221df454a8763165611643be8433005206c40d989bb02c225344c58117020e29dc1cc83632435041e38683c9078e0d2c0c6853f0a96131c56b409188b201e43b18b2b090a061c56580b91532041c22c80790ec62cac43483cd15ee06cc4c786dd15960c3400b8025003e00a44a8810b01d249cc4b18e6b06c6279c048843b0e7635820c3c76308b201e404080b91532041c36f818716561214434810f12a2263c18684350866108c00b801f078a28541b18a130166023439280ab00ea357c5814187886a10cc1778399112d04861b183c4821f0f24471410780f22c1405c8a9908b21d8c59583cb078e296c18086bf020e2b2c087929b15fe04842f486110c362bdc434820511f223ec4668841112228f4a0f81b3066e254415980e7131d048622c80790ec60f2c1e3810f25362bfc0838acb160a2cac00b801f090a21a42f88e99011a210c19c8120821f01e422c87631656043c2428869002e007c1e38186821f041c565807914b611643b18b2b021e12144f38af70bd22c1418088690c3e08141158901147a20ac658410f820e2b2c03c80b9153211643b18b2b002e0f2401486db096606cc084410780f22c1422c876316560f2c00b801f078e041c94d810f090a18144348187811e3a62087c3cb078e4a6c4f38a5b0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74452b84bb141e238c09f8ac7152a13441818ae504521e744128b09255a1c42121c68b21a5079603e868b03c907ae89985af21990796083807d078e1a1488f91310b9a44d2083c0eb00f2005c00f8115011e01f4158868900562bf4068861715de0c4c0be81fd103503ae03c8017003e0454047807d05621a240458a8701721dec03886b9020e03ac18481eb053244cc12185e90c1e07942d78aee84871a24342824285630f2c1e3860905531a142ef41eb8612081c2f981eb04510a6657084db15a9090e1e383cb0bbe00ac00b911f226644c489a85f30bf254ec577825729fa2d240fb40eb820e01e400b801f022a022c54380b900fa023c4ea89d909b6090c075913084871a2c03e40eb878e0f2c34285df13be27644ea84db0de61a243bd8433084610ac2f580eb13ba1e7c908855f13d2274c29982a8820f01e400b801f25ca045205cc079002e007c08a808f090a01e400b801f022a022c1e48ae9028e2a1c56c80b909b613445828b6b159502e608a8079002e007c04581470866108c29c84af2cd22b2a03ec079002e007c08a808b011e10cc014807d017206cc95286b115d22c140a381ad020e12bc0b0898f06961522075c9cd13ce17a44f18385060e17ac37d89dd11f653f45a488410392272407582b0831f3a644e8413f86de09ea08ac07907960f1c08a86890d021a1c03e80b906c6177c4f3839f15fe1dcc34c869f160a17cc75d807719da2ad208ac115027d05f62d585af229504fe09f81c900f20f1c03e80b906c6279c1ae839f1426285452d81d315ee53f409e8ab4827f01e408a807d06c6279c09f85e913f22bfc2f785f315ee0e1c582413f80f2045403e89e701720f1c09e8ab5090a33b49528ae90c12183c5828aff15ee081c35d949b09b613d418f413d80ee046675983f51d6904562c7868b0b8d03ee01e937681d70d7c4f340d18d9e005c00f808f0116184c8f64079848603ec03c83c9078e33b4038848501d62b64263927f02560b5c29f8115035226fc14c8a3d072602f40c788170fda0342075c0fb048601e41e3848515d233b4044895100e20f2c94d8aff08660f2408c84dd01d62c14185813d0ff61ff4402922b120a05f41638ae90866108c1e4833b0d6e04fa163c5eb15ee1b6cae184ac82fb2c141858ae909ba04643738433084614cc56586bd09123414462817d097e1dec595853f0ade172c05c839f0eea38f438588ba81d733b40448951002e00a44da84170c2a0b1c5658a5b15ee172407592ba848703ec03c83cb078e4a6c55a838d04862b6427084df09a62544582952b1595090e00b83c9003e090a1c6c0fb156a0f2c1e3929b15fe01e400b83c9003e0e341ed8ad904872a1c880808d04850e3655a83c722c617b42f88615160903ee03e858f01f5090e17082f104850cc62c6833109de13a45724331928a0d2c4a642d788660f2421583c7098e040e93f812b0ac903ee211842b090e01e41e380fb0112104207dc1bd00fa040c2118689002e02c403e83c104fe03ec1b0410380f201f434481bd0f620e141e083bd0f3e1a143bd83cb078e4a6c081924b071e0cc41f283e715aa2b6c4a08acf15ae28a438684f5071a245c16b43e787920f1c263438f80fa06f41e081030f3e1ec4344807907960f1c94d801707921a642de838f28d20f94263827f15aa2b5c5008ad30bd6304a1f2c4330856065c2b2438f80fa06f41de83c12435040e03c807d0d1206f43d88385077a1a149258102870b0f2c35b86b90d8216f45794103885610cc03e81bd0f3e12e42af83c10f621a241e583c725360e1488a81030866108c2998b2322ea1ccc8c041038866108c1e481030dbe04fe29c84ac820701e403e8689086610ac0de879f0972157c1e583c725361ec41e08385222a005ca348b65003e47ac040838f047e09e40388103141e24bc5028a0b09c604fa1c2c38512aa15144a2438587ca01f43bd8385071a23e448192ad11860f9c5708aed145a1c3416b43e780fa1dec2a2857d0a4a264a1f2cb090a8a2b921c7c02928ee0e9a1c6c30b0df50e260388410870b138c26e8ae485531514290917483df0f942f18aad0bee2bf209fc315027e1ae403e877b07960aa448d88fd0dee3c7c2f58933129207bc48742a98e1a01f43bd82a9124e0b5c49883850e0219744a085450ecd0b5e3308768827f1c3403e877b07920f1c185813f11f2240c95687c9027a16dc08a82d70ed6502c29f865d0cc2133c514820d0ff101e630d838908461a2c341807d00f22c341cf922f0eed0e2634580b8870b0834b354369878e16bc8934365acde47aa05cc0b900fa2a621b1c07d00f22c321afc9c906a227321aec1c916790d6e21b8674838705e40e143558f3a2cea1a5c4e707cd0d2622388de86770c2c50d43398d9624a2193c3c90bb90c162c0883685ff111c55740ef9a5203ba17ec35517a9060601c818085f7025c81142d9807a4752154c77f055105f6185817c85ab1af43fa42d3889a54e2168c6cd05a90b06249855a80db11c403642b5873e55e203ec72700f90a7623684ca851317d497e426d888e147a123c441261108d60a49584845f00e4ad7422b84ba0fba102c0412c65080e0218d3683e31104a1f41d5807256a20e1c4472899062e21393c4830f0a6ca41418184d656ea09cca77141e28e41238186826b00ac00b81f7132a) (ReplayFast.packedGroup 6 0xac00b802902ca0dac1b681ff17a608f44f88a0f140220e40879638820f041c01480790866518a076c0ed20b1041e03c84230856041c2438ced0d161a1c3af4117950a151454e410780f2051c5438b591a9a25ec4bb897f09a259a203ac0790846005c058811b24e2045c08d802908660e640b28423002e02c403a8079020e06cc00b80290b162d644bb810b1a99041e08b83bd08b200ac21a839907360e7c1ce842b05ca0bbc1768423002e02c403a807907960f2401283c7036e01bc09f86d70c022d4425992d3020e051c208860f0c3607fc09c8bd3165e285a08dc117073a0e6417282ef0846005c058807500f20f2c1e483731d0a05fa08bc07902760dcc1b383710846005c05880750792046c08b81ad026a05fe489813f805210cc0b28977135a299c4ff815301563c6209ac42b003e045c0d680c500f20d9c0158373005210cc0b283710846005c1e583c9078e1d5429a88430ac212cc083814708221a0c040860f0c360a4c74281fd021e04d470a8dcf031236b208bc07906e60dc42118017016201d41e583c90052042409f86d7096a1d5c0bf8bd30b8a1ab450481170b5e37346e58e8482ff01e403a8423002e02c41b88373005604fc36b802902120f2425a8757079607fc0fb86110b7904fe0148017021225dc4ff8a3701563c0a08dc0290866059400b81b30362046c0848977135a299c4ff8a37254104ee2118017016201d403c8433005204fc3d683c503620c3409d8161023625dc2c58d4c827f01d403c813f157e05fc566898d07860c6422c8783158d05fe09f8e7d00f21e5c15a86810ebd04fe1d38079131a04ee00b802925b9046e36b8017079200a40d98531021212d2075c07901670f24153407580f201d4943849b002e00a4508810a80eb046c03c87ab002e126c0148111016639f403a821f005604ec1b980ea8277087c03c802b002e49f4075c1f701d640d208dc4a500f21eac24d80b31cfa01d410f802b002e04ec93e811a8277087c015801706e6046e0fb80eb219d04560668fa88167126c03c80b300ea01e408d81b3027603ac08a413b8f5a162c93e411b80f201d41b980eb0366045208bc3cb079236fc6e08e84822b087c015801703ee126c0148111084602c400f808b022a259c92d8924822b087c015801703ee28dc7398f0100e602ac49740eb843e00ac00b81f70796043c36a80d18ca21712059d287002e00a40d9810a812313bc4aa84d5150e2b6a03ec71907320d9c197407580ea01f43bd807908460f2c00b83c701024a6c90e809115fa034415a80eb16122bcc1e68ab10c361a3432c80b3141e090451c86611c4e3d8487d874301d3097c1b040d180f248741e583c72536020418a849b002e10ac01488b106e21ac41b383730776295c4c5811114ee283c076817f015612646c2820d26864a7a048c07900ea48741e583c72536020403e877b0936005c1e4801f0052024447880d1116212641b883bb041a044494f828f27d2092c0cc81ad16ae39f4b3440d1810201e403e8075012223c418a877b093610cc0158017003e10ac01480eb01a203a41b8836706e60bbc179816503fe08f411d924b0c36547c8f583af035a06cc3c18a2d12fe063453640eb8c22194434640e980fa01d4048877b093601e4068837101d1034618a877b0056005c01483c501d60bb406881ff00de042c9394107884610ac24340d1820e01e2048c0790ef600ac00b86970daa1b6404880d101d203ac0ff81078cb21ac413f40eb8ef60c541e2842b003e251c21180170cbe08f4a8f861b1f0903a604080790056005c35883730e8607fc3468bd30c3628241e689fa81a30f2c1e3929b01020c5421588b109320eec673409180f21b6436a8697243a0f2c1e3929b010200ac00b82b523fa502432e83370d620dcc3a181ff17a6282c4f889ed12c2282442e830104120ce4b2281e880eb01e41e583c900ea27a43768713056a02444ec80810ce2034435a89df119a1b5436686d911f227744f189c90bd6139c6be40d18cba1c4c37683cb07920204a0486710d6a271c4ef86d50d9a08244ee941513c5024603c807513d20e7c03e877b280214fc15a865d0e261bb41e583c90f2a1e844ca89d50236020405c94090ce21ad44f189c713be1b54462820913ba024444d407580f201f406889d900ea005c00f83c7090a023c0c7407580fa01e406889d9090a17a403e877b0172278c4e8895d09d606cc0d8892b132a01d40748117027502e61c3848501722772068c77b0f06278c1c382d113ba185c05cc3cd13a101f603c87ab08b101e605c807d00f2005c00f81150116023c038843308460f1c08380eb0f5e1ec406886172a560c4c8f685330d6e1a140f2813f0a42560209fc9d915be293454482070bde074c09f41e580f2005c00f81150116023c075861723da1adc189952b01a201f43d881070d1202e403889d315062b0c52382070bde05f409fc35119dd03ae0f280eb00f2005c00f8115011e01f4344808b150e0f2c56b813f090a183c572921109a22b1a09fc0eb00f2005c00f811501162a1c56b89e303ca041c05c807d00e200ac1e48af30bde04fc0e481fd11c62b1c11284d1104a2b9446692ad0f6a1e7471b8a95161212ec388413f820e01e407589e30bde02e41038017003e04540458a8715ae079403e868900e20f2412181d306d2)) (q (ReplayFast.packedGroup 6 0x81443b8073239d0cce9338331a66253fa166c453059a1b7c3a8853a825b04b4266432f83262c9218fc1a10edd0c6622d84bb0ada38d2189d3d706250c5617882df00c2038c0bf431397f6146c34e85c281bb037406d851a8613029406d802c8607127c0f842f9a7164c92177c49701c50b967228f7b094a3c22074c0e91d410b5e0f7889485ab0af4a3b42d182f60d82164c915057a051cab442c781d243ea161c1472a210ac60938b22854f12ac9d342a5893e169c1e7429f8026525a114c62f045103de06b816b01ed0a66286813a851f3fa424f8fea8517143c98d42678b9a0492125d13d240e433a121c7c3083a538a120c16b01ae02740df83230f7a202c590423b87821162114c5130275089e78c8a2b1e0508962ce92d882cf049c0b3413f81b64ef409f412580ae049200bc0170bc902b600b80ac8437005c55e4209802e23020ffc017263d07be00b8fd0825b005c09641e9802e58fa0f3c0170c81079600b8ff483bf005c1f441db802e47320e9c0172975073e00b8dc28393005c33c40fd802e03f20d8c017134d063e00b9416831b005c9ff417f802e506209fc017264504f600b866c8277005c21e4139802e077a016c017005904d6285850d29b25302092c2850c520b0a08dc25925e9045eaa292fa821f129429541078646035ca2e41058e460cca07cc25903b503ce0bd828a81db414cb34400381f2000c07940eb86ea0432068c45327ea1d5ca9640cb8a1e4d52061c017042a086c01640b9802e2a3cab68774816700e404b80ae8123140c974407983961ee203bc061043901d66308c5f0bde2fba015c0a3052500a61338360804b583c831905c803f110caad401787960f241e38079004a03b404080eb00521bac24286cd0f4a48741c391cb0d6a23c408b82e105f21c2c38c83af017201dc93f86e5024a005c5518aab09ae02ca00bc0ed004a00a403c921d090a045c05c8017003e1e9404683c7027900a6012858b01d604d40768079003e0f1c0148ab1158e041436a80d1020e4a9c8db813d13c500a6075813500ea03b422c878500520ebc5668091019500a60768079005204ec34192788053043c10f811b01d604d407680790e264a6404088f10db200941aa94090f2a15ac3938433084600ac00b801f00520f1c0f7813b0ffe49e43ba868102ce04e444c875f2a2607fc54d825701860d5c761961b0c924ad485540c3805210cc0b389ab1446298c0e780c282771614012413985d6254a087c11b01da01e43899299010223c409a86930c3e2ff408790d2823701e41e583c70ce24acc0f3410f81da01e43899299010223c434980170db2108c0878659016209f208bc017003e023c07583c713a604f455040cb810201e436a88f101da0e1c065410595620f3457940cb957201e436a81070c0a184404088f1161227a458086bd040e1cda059c3cd0d8e298c551829f091216dc3fd88010f9a20ac2d085a5044901de49e83cd129101d6012807500f201dc36b8a830daa032a03bc025090a046c03a802500f22a0403b89cd0c22045a03bc07502362a0409c8a9101da00940828a9500f2087c18480770c3e03440e48227105a241416a80b2827301d401280790c0a045e08b8a8c8237046c09ac4850049046e03a8107151a009403c8a81022f0f34059c0b31505041e03c83cb1d1103ae075802481db01e43d4802580ea01e4012810708b21e8c54a8075004a041c22c807901da1cf43a38a8908660f2c1e4842b01021e4c35a86f1137a2a1408b818c820f01d401280ed00f20f2c1e4877b026a0204742811b168a2a5438988f1281249bc36b86d914422a345418107148604e44e685f903a62e3209cc02500ea1dec03c808102362d1447886d7079603b409a83c91d0a1c4c9378a8d0db2290c54a810728122884544851d078e4a6c54888d7041235f447c8903119a230ca0a865d24f214fc2ba411b80f21b3403a802502362a543bd80ed0866108c29a860103790096076807500f210d421984230796005c1e48025085604e43bd813502760cdc04092d3016214d436b88f10d6a2d1438c935b04fe2d4a09dc13900ea04d4076807907960f240408e8506c104e6076807907960f2422c874f0e8e1cf409c808111e21ad41b08433085626f437586f10a3a04ec0bf834f1492295c09f818d89b639020bfc98b12ce264c4bd83070d7e151426d83e2827f29742a28a48827729341a7897e827301e4076873d0e8e1d3c03a83cb07920a9435a82e3059206f42198423251903b62118017016203b2097c68b082103461e580d082371bcc09c41078662163454384e715d503b603a81bd00ea01e400b8029020e0cdc08d86d70e921b3436c8459022204ec097896f15062a54521852309ce03b2097c017005204443c78ac71316295c291812e827701d45a28079151225fc55f8ae5149a0c1c19c8841281221949458a2c8237041c03c811b027601d4544833700f20f2c1e4877b0e9a020439f88f10de21bbc3758aed159e2b84572838b060e0ecc43388fd027e2b7c2de85e90c1e1bfc26f8aa6827f1aec2f586f8823701e408d813b88b24b2409cc07500f22d6c5a241358dd61bb45a2411b820e01e421183cb079210ac3a680810e7e1bc437782e305e61bac243868b0b7a046c09a8089241904d637586ef1baa383c6c88e1b02e201fa08dc3370866) (q (ReplayFast.packedGroup 6 0x3d747778f5507f61552143c2851e81034e069863f224218fc76186370c023fac822913b01da092ca808041050d180677a8f890b9a180231fc6611eaa18fc330c4530faa4c5c2c5841112d2587a31fd61b1eba15547774613aa024e1c77b40d38c264484309913b0c26198476180d322790a1e43e85ab0c7d034ea9d962b04ae034c90594e70fd23a6c41d82868cc33b0c77a8f891e163e2c7bd8f6f1c8a19d2309c6130cc6449488f9041224e4c5c20086608cc7198c8a591312092471c98b83f50082013412b95e48ceb010476795008cc70fdc3ea91c7262e00bc02682572bce3af4b1690d48c7f02fc1ea4613ac36184c7b68f751e0e3dcc77886230886169c251809b08ca4d340f088770a02159c31f87272b85184eb0d8f571ebe3d747778f030886197a1cac6131e910a1e3368c0308ba17343118663072a169c22191d7265e21dc02b805b0ace2474143466d8b4e110c47346618082478232fc5192699192611085a900f61f4c30146418c46588c05e92e28c5b1044a5b461d8afe113423485092a2e157c0cd92392a711866021934907a23dfc24f8f8881f316ac07c461588aa2be22d1c3610b461162309c7651ea117c628385f08c2312bc68f460d9f223df41528f8689f70a1487844c3893e13ea172cb1b0b820b9426145d190462472295c52b2c7a065c2e893c1024e158a08dd0f1219a410c89792d5211103e608d93db01f118060928f468bfb0d248a345fb9fda43441a290f48bf31c9caa545f786e609fa0ebc81f03ad17d6393838087ff143c1ff91c6846b04cc1f04229818a003c11a420f88a602842378509027618b4114858310120d6c4de820e8be7127c1f445f18136188c9b0945e8bdb478c2f6413f8a1e04fa2f7c16f1d05130601485af098117b646d891c8a43148493345eb88aa51922f3d0c10b5641f20aec32304c20572198c33123ad130e2578cea841f130c0c541c981461424a1a81c9041d17968a6828521ed01f62c181972836295403e81b88b9718a42e545e381ae06240ac88bd28bd177636b92228ba704cc1a9d4ff09760d4a2e8c19729e5053e0a781bc8a7b14741378a068a2f23fc7ad4473aa4611cc0348e7101460a4416f821907e214f40f741618a7a132428b81608b970a1497143778e42172a188c377062206f22e7c5cd281d172e391813a8b930fd495e44758a1229542c18475137a3a1218ac2f30629171e13195828b6f23243eb92308b630124aa2808a8b4b02fc1f645a38e5e1cc489e45a184da376a1bdcb290a1a0dea2c8c5051e45060e9c08183021516363d49508884716bc2114581a37635da2beca9b095d15de8f7935b23f6479ca4a455bac160b6a2acc443295e390a0eac1770e5a35dc0ea87dd083a57422abc5a7063515562e681251e81152e1df83bb05ed15261498b688a87127cae9453b880252f2298c197037114ae2c381972c7a14ac09381b90f2e158a295c509032e58f457c81272b69149e20085258b4e03ea291c03d082d148643790d91e81147e99893868a373e2479288071e1d1466998950089ef221427ac7e728f913b6000854289d7127c18e44e5919221ba152c40105491386a098f5c89a744eca09913e899f4cc44c2433985ea0ce2265c49b0e4e1306aac8dda897f116c9e994fe84e309c44c244b58882127c1d283f5266512ae1fa8e16891f127c6ed88ab091d0de602b809b08b60fd41d2809126d20de224cc06908e646e49f1957515e9125e9d88e2e85f30be42a044898a7a12240884329832a0ca40b1448f8a06111c2b687330a51122690f8108815b12ac25480ac87b712241ed8f128913025c7c6816d1e51002e12f800a88e344dc3b8871d027510f645b8552821f05dc6bb91dd021d10ee2dd833c886b11940c4945f2a4a0302219c367128d0f6e832817120610f261e483db012e4152087c441021d0a9622382a481e7111c079442b888e2142123c09d048d0ebe22283ae87df0ff41f741d383a656b20eec08103b9108e0218f38882f110c47643ef806622fa1f4c4490e2d0f9e20291f8852f15ac14b43e588ca1f921f1c449209d07fe0ff81aa87b70f240b88097204905ce1ed817b02e63c721edcf65212e05c48ab43cd9eaa0b4489043cb98ce30d43c08c6487933dbc783816d1e390f1e1b08f5504be43ba1e2c46309c90ec628c83b11e5506d61e281b487872d9c5b1878316b90ef60db85a303790ece64f85fb19410eae1d580b8875f00f46ff43a79fca443c81f8bc28737013c05280db15ea47c21ccc94b19ba351c3c08cda86831bc46e842fd873230a417e8cb5068233021ccc3ad196630a21c9c5ab06d10e3e75b836102f239d21c6c361055e3ea21c3c17906ad0e16483810c86df05dc820436988820da2184c04706110dae1ae8f5486d3390c455810e8637129418d433b88020cea1b1c17702b50d7e0bc932686bb096c8774141809e0af40a09474829705bc0a5415b8ade140c1ab414b84be056a08bc1470092143c06d80df277a052c08b4357894a01040f8435582f605c47df4351956606ea1a7c09716aa3eaa1a5c45305150cee2d580fb888a03ea0f3d2fb03ce08f2102c035055e0812132c4490a0a05c4a36420582f212941024241813e0902121c2651c09050e024814711ee53e40ca8142848300fc0df832304b2090406b82428673011cafe4205a68e) (ReplayFast.packedGroup 6 0x1162194c58b081e113424392e70d1625a4ae1841b16322ca40a2868701020ca496b827d1336309c1a684f109b2316a1e2c0970f96449c8a29091097615c41e24243aa7a11641b0818104860fd4893433b881e162c3438969089a121c345953d160e570c97387550836488c13e899b069a0fd486541758a3a00cc19d81750bc7033475d41758676147401981750ac3033473a41758a3a00cc066851d00660cec2b08e950b1605d43ab93b522da570c3448eb9012e3a0c28084590ae2178a0bad66702ea0d82300d36b1d4115860668e950aaa3af219dc51d0066180432e953d067611342c59049224a11141fa934d048621bc1b0887b074a523c8a184b90a1211a4182856114a90cee19d844d0b1619742aa82a10eae59549da86892b864b0422c842d0872142c23884b30db61a3a2aac2690aa91a4e43d820885430a84893433bacce0d84150904102eb05d419d4601a1a654f481a90cb07ea1eec10445a3a1a62c9c2d1426b84d63e0a2dfcfe72a763fc207cd04306c203e487845a3a1aa54ec865455580861004af244f789ee0822260c58921690f96b0d8f550aaa3d720b3d3c102cd0cc63448458856b011ca1194f500c6102ca8185bf296e09eeb3691a084130feca8040d381a600cc1049515225a510c8229393219e114401f827b298602d412b8eb7227a100caa8427ba19e510c343868b227a03b42d184c0841300cc7ac411f8afe0b4c1048ac88067034c01983f304f611543ea858b28863254a349317236225a400992e72b861a2c34386d70e0a2c1c0b28373023d09ee069803304f616b415a8e5d07f23db215ac40307ea396a13dd53d0ca5012e1fa8f708067034c02582b50d0e00ca08fc1b9023e06f2019c65d072a16b4a8a80331cda3fc47e78fe71fd20cc47f640338cba0e5498b825728d2004c2d695152886162ca3c8601006609ec1f293f106da18521f2c69121f2451484881bf03120f92348c4650136188c22191d7161621bc3938957109d00ce81a90d5219a434401990ca8c033ad475e8eb31d7212ac74a45cb8a0e093a212c4432851047e08f8ab324110ad6069804b0b96394421282b51dee3bcc01b858b089a16b477894ff10fa02fc9e4849b0a6a1a2c280824f1df9172e069804b0b96395a2b0c6010ac1172e3438f570cba0e542d684651eaa3cb47af942d1106220447588b70b96176e34584588b9719047ad44358ae22a942388d02884b1a1c77d43958b5a0a521a5cf551ebe3b3c93542b58b5a197414ac5090d161874096c58b2b860a5415a81b880bf2be44518751096612441a54033a4d600cc2518ece80971f54207868b0b1654f4a5b896900be012c02381472b66570c05d8e3f1aca042202fc65d1de63bc477b89831df9012ea9e87d51eaa1f547ab840f0b161a1c04091b1086225a4a5b953d089a1a2c3ea865d084a08dc02491b701763cc48e2812d00c2017cafa8b070a6a570c683927905b6152c025960b0372416c1ca82851e5a3212212c58b12d252dc22684250a6a490c7ad84bb095633d42b88fa0884b197479b96171e7e12ec2b894e48497100c731411b8802101472e40d38236109408d920101a653542ed824b086a3bba2a8c13723de56e221acf5d08ca1a2423391b10b16113421a8e5d1abe39a433a86f51ca61a4c73087650ae2141c0c48551117223ac2e58e54886b1a2423391b10b1611340298f571b22116433a86f51e321a447ad8571050e10d2348c467089a162c6c886751e3214249da82d314aa0d8491086911e811a4e233844d0b16357c33a8e530a124ed41698a551cb2488472a8691826e498c0ee424b88ce46c41f994d52402092c3488ef8849748047ae92011ebe169c232809b24021a4c1258f5e8d27535472b467988ca19e2348cd831ca23bec0c386230886169c8d68eed079e21bcac88ef68497188c221824b235919e62b885f0879f110c22682d314aa126c39394af079d198e6a48ae308e1176e06984670236535490086631eba46c4a48868907e6162c9008eef24023cbc02185ab1cae014c1108f5708b21bd430188d511b202fc04a83d500f6126c09895b90bb5198e069846723620fcc08d92010cc657e4777809b08ca3cbc20a8f5e8cc73be48698f991636026c23284158c46110c8eb824b90ee21bc2b3895b109d046e069811b082a41147f5912d227603b4020840127263adc09980530cc6092c7148bda8cc746b4af3887904ae02549058e2b00f510560698f590237020420a80a1089a119c32e953d238e4c5c2c591b1001e01341a086632986083c34486750caa19641b0847108b214dc08d92c1074e19e4347904902d6423a347c6f50b56353a33cd03502d641ca331c3f304ae00bcaf2904b22963fc48998ebd21aa128c029813302fa08843e74415889a119c32e953d0b1646c41f986630d123c0c72b8f571eba364422c86f50cea3c6420a93b50eae59547ad95c325821d942b8843908e2352233ac0a50a1e077457c441586c2128c099804102d610343f887f7236621d49a68f41082a58d2331ceef08ce46c41f9858b2a7a113432e809b08ca3c0c72b8f571eba3d7c3468041235a04cc25186230886169c43b887503c2159c3fb85012b8205a4393836115f2103478c463f8d12162c226850908d24ed452a83bd15260772300c2950abd034e300842501a5180606992011eae)))) (q (q (ReplayFast.packedGroup 6 0x11042c2805324ce21dc43788eb0fc63d0414286290182213c0c285010aca1d8c333411b8236092a19dc0d306763d5472b839f1e064a2478c89cf07650cee7ae8f551cae509410442a1810205d4150879900c611bc024865d0b0a0b96205942329ea540c705922f12d213148d3844f251e1a32150c0d30a3a05d41f28267846e1614207868b245e024c22c849f1a36051c2b980bc84b7448c89390410b8e43ba129c3fb04cd091622485a282cf065c28a8166845b119404d8623067506ee0ca82da82eb05d40dd8253045a096c122868f0d0e119424f8a59007700ec31182690b5e1682122c253045a096c232868b08b215cc122849f0542508ca6a868709720dac281876505ca153482588b302ee229c993436ba08e1cd48a242a18076112423282a10a0612d41b590ef078b0a1432d42e5807609a4ae795508543448caa18877106a4dac87a426d807609a4aa842458d161164207865d21a200f424f8765096a432ca1194d50d0e091425790d52b9e33ca12dd2c3088a1a1c172422d81a6110434586870459094e12d825325861a3c68785030bc6127c2228465013603342d5840103c218a47504253847e034c7ad87151eba3cbc72b849f0ada046c2d5926710ee1f14129858f0541094e60682531809096e32e826d0842127c25683c5089e186423394f5081653543448487095e0ee422c94a12092096c87b4619807a186443b886f106a21ec9b585f3096a43ba30cc49f007a1114aa183d70b5644921b7c03d10de21d443d91db0be612d41b793268be7450c1049122878b12b424f803d088a026c2e083c502fa102ca6a83d7095e21bc6758401228655ac8a544ad893e00f486890d30a0615b425a8401219607c4a6a81772069108689d90cf0b56100416c8877106a4dac879426d88ca026c0698f5b1eba3cbc281856d093e16ac200804308820f4c0f084b510de188c7aa888b1ebe508c25c8690837709b40ba808103761084961868f095a4a24343849f019a3af491f87ca895b127c34380cd09621f2c75e442188ca026c0698e570882499c437839f1e064a2478c8505109e188c1d9c6871ebd0e7e933887511261fdc20184690b0a04cc2a08f1928a212e4261835d8ae6176a0ddc4690b0a103c3458687090e116421f89c11a3608b4172849f0ae602f4023814705b60684210839f037502f62578c93017a2f840cb853d17390b9601e90cf227a188c13485af2a66190c1fa88dd224221cca6a80ed1bb508b60698f2f045a3d7c24f86231bb616bca57426d82ea020413682e50d1e4b0c1ae83b3251212b428885318802100c75d4511893e0fa42b98330895b033474143b38d3e4b0a1aec0cd1d763af4200826902010b96232809b01a61c547ae8f2f1cae046c2d584410086127c30c805310ee21e43e2809500f604cc78192891e3214140f086231ebe1a24150c5c50c0509b6234858505ca1ab4358826d089e121c1f9840b0d1211642b982a125120d742f9908686bb051c023835d0563090c158810a86bb051c023928908b215cc32e8b7504a647dc09b835d0a6256cc0db83bf0776066c3b982f725f648e4106855f0a2212b43a983a7076605c435bc28520fd14c6a3f836086bb126c0a383f30076095cb3395b3036e0eec0cd87732472157c28094c10e4e0c72150c3f301da12bc150904106ba3792150c05705421ca482442a188b215cc0bb8b9c84db1ab435885850cba1704136840b29aa03b4257868d0542452c0be840119d50a8601d936706c20f04298853d0f9509b601d8465054244948a5954302fa188c134826c8d6344ec22285ab08024d24437887b0412448420594d5245e03b4257844f0b8233aa356d0cf21a6112401e849f08020f44437887910f61f8410490cb081653549179035089e48cc6bb42e581a63d74797840108821864437887b04123d5420594d5245e113c172469f819a39d412d8ea08c83222c44686408d2315343b283308d1f033474a463f9eb63d7c11684470c4620f2300c57308b1171637a84588b4705dca24458d9ef2160478a4167a8a2059c2b24581888209c220ac46501364f4c104433baa62376a12dc25b0b024daa0bac1750676147401980cd0d0e0d6474a84150ac316b4759441587ea3af4134869086b3162c2268047028e103cad9868b011a39dc4b48e2d06b22c6219dc1750a3a00cc066833b082a158475d85ab08020b6443b88350c0115862c58047028e5354ad98e77036e1a241d681850486136426384f31646155624d8459297a21dc43788a110f6222c2aa91432c4644922aac6f50412448c3b285710f2113662c5850908d226f431f44159d2a162c023814729aa56cc73b86890b1619746f490cb08b218fc26395632c06434219dc33b09b2119404d8ebb1d7a10042d5841489b319740a394d5069a0f161509143229612ac89242a18aaa0a821a6c44d14aa1634346433b9d2a162c32e94d52b66168c1e0868c8487495c960810c82eb1474019824302ea1582194c1890936228c81041758a3a00cc066851d0066090c0ba8e950b16113425183290d0e3af2194c4450c4609a43e58ddb0b5e025c43b8af90ace4c62121c17504861134207953d245e1a1c81a9041208e12ac82542438a3a00cc0ba844d081e54f42c5868b245e121c4b486870676090cae192e70eaa126c9118d0709661abc2e28329078a) (ReplayFast.packedGroup 6 0x19740608247088a061e82384c52c0a17ca091cab3077904060809515030e048c05b8101014e034c1168ebd24ce21bc86c90f8845b061c09180b70202029c069845101823b7c872926710ee20d405a825725ea44220c3c123016e040405380d30882127c232809b0c46061c281856d246a08b49f6886f0e5a5454152926721a61a2c74f4187820254540918101016e029c06980c11d72499c43b88350bf5048e9c981018202048c52c81868247040405b8175018219740918187007a091c8a284b5224d091e0248799048d061e0808f5e8247040405b81750182034c0918117888a02dc040913d1c42162ca9e912707ea0e94138887d209602fc0a381172b6652f40db839d0936551c0d5412381824512080c0b702ea0304232809b0c46110c08081230a3a127c0c3803d1a1e4ee491a84b502f621bc933808109623acc1b08d73247e050406d94a50735061e05b81750202048c24f84430c460304232809b1eb6140c2b6923527da21bc39682a524ce39a43458e62824702dc06980cd073e0a8409180b701a6110c31184651d6e35cc2c5844d08ae3acc0c3868b1d0619e422c445781360fd41d2887d017e221c97794bc873f02dc06980cd0542048c2218eb71cea09c42b042a1816e034c06680b701a63aec20084ce824702dc06980c11a1d04062218623016e05d4060809b0092040428e849f05421a2c2078799046e02ec79891c5028e048cafa84af197e15ac1cf883d0e5a11621cfc51d095e127c04d863f2246411c1fa938285431474221862308ca026c32e82470542140c91a888910de21fc15283a522490a8625682a0820302dc0ba84430182119406981010d16103c3cc80bb236e3cc409881470246020422c839f0ae217c422b84d92242380c843960b25bd13661fa8271097641142c58cf488af48dc1b095e30302236c3209040873f44e470a9123208e0e7c96f83f509464454b0583e121190e7e22c8181208d040605b80d302ea012422186230182197412384ad098a0e7c22b85a702020b6491b886f058621ecac883a5210d115e1cf80810886026c89d8e1b224a045c1d2908f10fa141cab2439f816e034c2218457073e449222bc443074a09c443e84572091131620083f5224912b68a185f3224621f422bc0bf27110a867b88f910c1a09ee02b92408497103c05d42478816018ca1194f52a0609ec04640c1848e03043438c9507e6530c34494430b0a115c05b80a701a61474050824b08b20d842b98731093e12bc2088d250cb219348d7880d005e140418e4247818232541f9824b0412510c05b80a701a6119412390f9209612b48484247818232541f98451016e029c0698441093e091cabf9469016a00bc12b83d12bca21dc34585672bb61162123c623018232541f980b7014e034ca21824b04121104232809b048e499c43b886f0ace213c282836108821ccc407864504ae482c83942479d06188c23282471ce90826a218585032e145406f831681831364343824b0a6202dc06080cd0542127c05b80c1297a21bc43d84d90a221614234824b1d763a0c10481972512514475984c5062d136605b80c1088a092c232809b054213642bb84031d7a188c2d09289247e3a0c28285430e5a176a2d0c0b7049615dc20182a1093e147432e84af09623a842a4c2850a9115de05b80c10542127c12594bd10de21e43f080cd0a3a111401e846501363af4311884f0a0a3a0c94484b124623a8226cc24b0a6202dc060824b019a3af475d84cf8202098c75042a1816e030406680b70182092c150865d072a3ada256c629048d092e05b93930495047e234811e806b00d4324446f88a619d2188c3bf0621108e0a094ca845b110c1164421808655421f2c0490aed0f1e221842286f3116c323433988820de2005c16f00150ba61748338853b113414e4243a3de090a1a6c3f70cd90b9622085c883cb113c0f241db889e076a102c4410409024622d809083bb195c0ee41738a3a05ca150c5e3019a100401e84451d6e0a849448e831d420a141288361276a3af413195e68543100473a82a11d7a4ed40748e0506c10a8620086230b4e0f3a133c4690b0a012403195030816508ca7a8e0b090e25a4262844f0d1a4a3c35391a6849703040ba824b0542147413342a1846e012432e858508d2103c3459503236202ec0b391210262051c84583f5208a03b41f0424b810205d402480c10cba092c2c2846905ca127c01e84490cba0a4c1509289069a113c91783f307a2144443790870d26423a1a6c49f007a11241a6912521ee452c84783f504c605c41d742a188d2161424f84490a3a197425783c70542113c344922f08b2059c1f985730a221adc64943c788920e7c892904921ee0fd41318de4873f1004080839f2b290d3624f8465013610041e8886f10f6082489391e5210d0b9603182e48497030432e824b29aa0d0c879958122423b0c0924343828e0d0c26c834c84971974125953d081643cc89d84af01da0a4c14284011905092e2c2803d088a197419d94b70a560fcc12593b506c20ecc1cf908f21ee179412843b386c241041e38e04873f0824129887d0b4a40f2125c44504960a8219dd04522764484761865e8497197422694b70d1a0fcc182824a8543449c8a5904b099e0822125c361007a48dcaf38e0520910306150833b08de034c232809b1cae)) (q (ReplayFast.packedGroup 6 0x44e75082630c4e00f4341853127963aea011c023023502ee01e9127227a116422f805707ea127c172857310de0fa443d8113212101ae893913d096a4512011c46b00d6008c08b80bb08021a0c8ae40bb81760b0c0a191a9213a0ebc24f913c8177418ca5e886f236621ec05d8585007a111489390f9227a412c22f805707be379425c94512122035c28282491ae902ee01e80bb228a12d412d411780925354a098063095e382c08b814b8802452a08bc3b3028a04c4a1184b929aa418ca8194f508162a7ca5e930510ea469c449913d20960c7c9d79144804714742c5953d089a020401180bb822e4512035c14b07e601aca6a814701761312035c3f3080201ac34184c480d711ac8d88f310092504c031950306820ecc0a281e3063e020403541ed893e128c83041e38136412489d914303bf118c20f414b8d060bdc0ef94d5028e0b0c0a191a904fe052c2c2868503d9052e01e844503c6127c1b090f30296422a0f1d4bd075e21bc5b9887b074a0f320efc44508d612bc07694bd10de21d443c887b1126476c3f081df03c6161434283e508b20e8c22f805707be12e4a2888cb08ea14b4a2b908e88eb1d740599044874756548208d772241078e0f183a5227243d482382631aed078e12d912083bf0124031840b284653d4a8183b31c1612e40988145153e4c140ef91a703c60c7c02594bd19d621d42d3889309a641249d7914285ef02dc2c5953d089a07fc34180810746008e30e8509274a1bb433b8671027a00640118e0b05ee05140cd81b685ef551403b82f6874711141d1843b269a4e24824443b90ee21bc2b3887b074a43d4af6914287470d2c251904086975654a5e88770ace43bc9d6912483bf11ac031840b06820ecc036930503be0c7c8da411b82363d7a16ac3a5277643f208dc2d505421a0c08d431f8b0a25a418f42d58696395c05b94d503fe050c1618f411eb23d5478c836108be10aa161c147009e050415e82d52cb2043419e801b16ea1b5c2d883bb074634720ffc1470b161134ad981b70d0a0e740ff827f03db07b41de41ff892a051c0278e77057a0b541618a65004e07fc0c6863108e90d2e72b834b0d06110c781934d10ee159c2218f411eba3d6431385a708750d2ea9e86831e06128c0208f411eba0d2c31385a7079e3d6a1f1d23707c60d8222bc57303e110eeae3822c883f140c2b6849f088e05dc1b4810f0c724ee21fdc3fb083d1056052850f0275077ea1181df29e90a9e0259129227e451c2c0904c81a3143c052813b054e03421d9c40b26510eb622684c0873f1134235813e87371a0c3164387827a157a1b7c44d05a6177452a433b8afe1424924951686530fd4200916e85930984397956e84bb16a412e8bd88543194c20084e0850f189c2d380431b1108b63428458840b143c05289e51145061e0c6866b29e905d6226813e8203098c01e88c928810306afd82a72bed012e02580cd0182012c11682050202127c75090d90d0e21bc29d8eba8183012c01e822d040a12d42b6865d016e030408080a702ea061c28e82470d0e050c24f84c507d2421a102c65d016e0304080804b014e05d40c3822d0a3a3ae41238687028608b40258449018243d4891908d228618a42828414830f012c01e822d030e12d424f8449014e1474232809b050e12c41028ea0850f012c05b80a702ea08b42248101018219741238687224a41041b783ec830f02dc02580a7045a05d422481010182197475c82470d0e061a129c86f2979081631493b8809708b41298101040a481c290804a84a70404102920701823d6a102c04b045a040405b81752886530c102856d0a060d842019267070e21bc86c903c840b02dc0ba9443045a0404a61804b089e030488a80b504ae43d48689047080606fc102404b82020a849038e5705420404903804b009e08b428e80c10cba091c34381470286094c14382bd08760b22143d61b050e18a428184650136127c2208889277221fc1d28172850f3d0c5fc8f1684a73dc47c882531e91012e150822d0202030405b804b1cae08b42b6851d016e12bc7228101089e030432e82470d0e586c1498287144a320c649847b0b1e11c42c68765192d012e32e8e611e1a110412386871ee2012c7c889852662184a150c22d0a3a040405b865d02ea510ca61829305423a8414284af071e03b45b442a1816e0404a2c8174845b02dc06980cd054208b475b42a1816e034c06681010d0e0a842c58101089e08b4060865d0d123ae475d8459048610042b887650dea198c23e8cfe8543162c11680b701a6111408080c11d7235cc73a8ea104e218a4759815f08ce11bc741422d816e034c22280a702ea0404060865d048e1a1c11683290542050c89d912121e6422c314850708290a8619481470cba040405b80d3014e05d434380c1048e01242c582a08653197408080b701a6029c0ba84450d0e0304123833b0b16197408080b701a6029c0ba8445045a1a1c0608247098a0ca482083b321de45b4314815f210d0ca608080b701a6029c0ba84450cba0304123822d07361a1c262858b089e0e94138887d209202fc27b832929790e6e14290ef04e240f2116c0c12272040405b80d3014e05d4343865d0182091c024858b045a051c150d5b31cee06dc34483ad23e6131c0c282b109e61552116c101016e034c05381750d0e) (q (ReplayFast.packedGroup 6 0x9ccb2485372b86341c09a421f80f6481c0a541df8096004c19481df00f5079e0258013065201ec9da81df8d12004c0258f951e263e6c7d18f7709461bd416a41b58026012c82640bd889602ca03dc0130096454403d80bd0026012c9c981d903be0fcc2018401192a3b84772856d0d163ab40da41dfa886004c025904d27260764221934d10f2025443a87f710de0104a8a849f2886004c025809b1d7e014caa6870300f208248a3407b817a004c025915108aa47fc3ea80130096545498b825700f61c9c0ef83f329e257820efc013009656f486b407b8faa110ca34802f2a2a162c009804b0136570c29b861512d2126c1f983d110de21d443c87f7012a06cc0298079a09a435c849813301ae03d403c807a8367004c0258ebe828b1abc31a8326817b052c0f18013009645440258013029602f40a2825b017a052c0a2821e817b012c0099151028a052c0d9840103b2102ca6a81df0b0a48bc68d80bc8367052ca6a822d028b052c0f181450026012c0d981e722a106ce2c581b283cf052c0a2953d0e4e004c02581e7051252dc2078975246e148c8a642898026012c8a34271a97a07b6437887b0026012c894926b228d06cead983590f561a320a2c1450026012c8a8414582960514009804b036607b410f825b840a096a125c1470495096e01e84450026012c04d9129227e117c24f9543096a21bc43a914723b64a2484981710a0a0ebca17852e843f004c0258205045907b60a5821f0296078c0a2814b0366119c12d83f30802121c68d81ed017b004c02580ed227e45341ae80bc84b705140a581b3043e08b6009804b209a44fc6f2826321f5087ea6a81e283db05140a581b303be07620d9c013009606cc0f6820587ea44a20f6c44d159206cc0f1803d088a07b429b835909360f4421d834a83db004c025914703cf1114009804b225209c482641b3aa7a078a0a5c01300963d820a2c1450b1616142c7814b0096004c01e81d90366466425a91728367127c009804b0366550c89441b38026012c43a91db0bfa11620a5c01300963e347cf8f951f463ddc3968338828b161402580130b1e162c0a580130096163c2c584850d1a5354a1194f5048e0ee4302860b012605340a281af036626e40b0869d07b60b2c25781d91712127c5a38ba3174a2e7c6eb8b768297052c0f1c0130096033475f41df8026012c04d914703be41320ecc013009644fa0dac0130096026c76d8ee71dd63b84223849f0e5a3b1a0a5ce6708063e347338f9f1f2a3e8c24f8037022d01ae035897c80271a04009406b9312136c4bc401380261a140a5806b036a32541f994432726082422c904b212215cc47941b58296004c0358683192a11442c2944301424e4c208913d023714241b7813d293d01ae009811b0a3a052ca218025002611449c6814b036a004ca3481d9088200bc1e888751126003c28e80130d0a510c0a58459209601ac09985d528ae452a0ecc01308a24e340a58ebc8237052c89e811b00261a140a587d50b161a0c2e0823f228a116486a8ebd229615c40be8221181906d634184031dc506361608493099226e417082ed0369052e0098451016a095ca34802f2726052c28e811b0d0a510c07684590e5a15cc34185312b8a55bc20e831c8297046c00984510d0a11aca219469272602d4017825708b21a0c0c68eb721e6100c0a5418da3620fcc0a590c5207a43dc75086f500a604cc01a414b8c4e165208dd51500250416aaf81050275045e396832481e747740794063895e116407694ec803b039425086108027004c066801c8047162c226839f0656081200ecf5f0046161400e801308d6110c7aa80631eb2127c933886f10ea21ec8ed92690972514478c850502270924116406380e20e6a011c01d00263d7c3418f551e5a3d74b149268803b3d7c00e80130d06110c01b840300e22c6c1e9887710423cbc38a81d91e8100767af86830026100c00e8f5d1eb246b42d3849f10ee21d43e288930d0a116437a945700e6180a00ec4031eba169c00e8f5b1e82189c1e7401da35a21d444988770f8a159c2d3858b080611ac34284590dea15c430185ff043e01cc14484ff001e007424d84a31e0614dca9a825703ee0af4a3740138046004c75e802300c6004c08940bb889a0632031c0231cae004e08b801300c6046c01e846b00d6161434280ba8237111423591b110be11ac8d883f30d06452c89390d502fa4d2433f886f023621ec1d2914480c7004ca6a953d2826102c25790630b82052c4918cea8027045c0098683098a170403195c508d60b64437887510f6476c0f185850d0a11640f3845f00ae0f7c25c945103da096c89d852d211d096e1348459050e148c39690f283db433c296907283cf432c892912104d21cb429141e3ab8a0b64040886f10f6170433f81e3074a385489c90d1093e0f8c3e5836b02e2051c023908d29f23f7c06d81950572079a0f1c2d910de1114891912108c6140c46490ee80c7571433f86850236018c86991250956450a031d5c508d646c41f982d90b1610ecae284590dea448c2b885511a7d004e08b94d52a7a504c031840b0b82571403691c90026096c20090d303da1f2c0f1904926de09ba12dc4af01da33aa08bc1171ebd092639691bc82371134284813d0c39045e3418f2f05423d741438f408047008c75e80230236) (ReplayFast.packedGroup 6 0x62428394d5223e43c414284f5054504960098035226a017c0c0844f29aa48bc88f868707e644c42e6812521e1015e0098035226a3824040805f008e111401e81d5223e015c96d88f70376065424d83d110de21ec12a883322610756a6a805e830300d4009913500be004c89994d50026447c1239131088a06040ea8013081e38240408465008e051c16d868b1c7e52941dd845921123474ad981a10ad617c489741d58026091c898840f1c120204023814705b638fc16e93728303004c88f8247049644c202fc05f03bd057e2818e46819b00e40bb934e80bf033402f4135a7fa1eda02fc079046a04d4207868b00be111407280130102382489984590c460604888825b009208dc16d8cbd294a42240af912f296e44b407695b103a9096e8998445007207840f592f90c8621ac89688dd012e11342c588a310e6272a09ac05f006a004c0da91330b4e091c88f953d026a44b40f08ed2848f09ec9c4405f806a004c227805f225a1a1c898825b0d1248bc22c8247225d096e00983f308164d1c28c911e848f44c40bb85030ade0d8c1c983f7219a04d488f405f889e0394a9e858b0d0e091c133805f04b5099e2278035002602dc2348509137a0a4c4a7853903ba196427d89ea84b7004c88f801300ae44c4897908904aa4edc9b642478b16113c01a8757276a2be4b2a86890a72025c960842d087211c41d38458846b00d40099134845b0fdc1b1421f928e52c2079c17b01e5083e2018234841348942a042058a0e12fa0ffc449013254c493340f381e609aa0f6c4bb1751079e05182d683c711249f741e184d243320dac0132261057631388c92765026e31388c927f500d604d803529aa078c08dc0131275026e0ae81e3088a00f404d80132112447c878845f023644b40b885050b6d046e0f180cd00263ad48788637006a510c23580b72362079c0ff83f3050e433204dc46b006a004c05280db0136046c0da80cd22663ad4315844f008e051c0c1813a836b162c226829b004606d4724411b813600d4a21811a8137004c88f845f03c6112c31b80352512004c04d80cd010244bc70481bb1d6a008c47b8143225a126c0f58503163a07820ddce0901020fcc1fc83f71d6a06ec89841e3806a510c0a541bb808e06ec96d402388d6008a08dc0130235057600986812265046e3408f80822f05c43e540cb872215ea03ec63704fa3d547a08f2f07f2476203dc15d0855014e22092ea80973d7c8d68f5c806b1a040d980132086012c0668683006a012c038801300a601ec2d38f5704121a1484484590a0a05b4396831a80f712942218f7f192a082434283f3215646249a3850502da1cb4a2340538b0a01c40098f570142114464a8411023644b201ac1df006a004c8974035806a012c009868303c612943428037226211642028116806b012c066804b0026410c226846b00a601c4009814b0b161a0c8d891c70d0a4c5c61595ab22620fcc0f9845904ae08fc8668221078e56f45a58c0d01ce1e2401a404b80f2077c025807b00fa004c88f407d802644cc00980cb00fa44b40bb86830d0a44c422c83f70b4e149439681ec80fb11ac009844d236201f41f9809703ce43c4131852483db4c442ac40cb802607b4896912f02ee032c0f341ed802611343419131225e162c9c4887710de159c8d9936d21122be4acd90f083cf1a0c89841e3802644b20efc0132085076631382c880ef175c03b41b3802644ca0c3c44d030d052e0098f5680f701ec03c40cb8a0611142d385571da6390c31d870310dd01ee03d8013226654f40099413208644c489685a72b623b4a03dc04b00f3004c75a404b80264e4c7ab401381960334009804b0366087c0a580cb24ce21e404a887523b61fdc437849f006e100c029807100f6004c025809b1ec201e482694c304120d841af91468297032c066814a836b143c06d916d28c62be20a5c0130096052c0d9d4431ec1052e03d81d90d0e06cc03d8661029506ce23380cb00e201ec2278013016e162c343814b01424c5ca6191c70bd61a243278659001e020440685370a1612cc34d820f031a0fc42f082f105d606ac18b40cb8026032ca21804b036a06cc0ef80cb29aa01ec0f392890d0e078a0f3c49f0026012c102827083bf004c025913f0366032c023835903bd06ce0d980ca83c701ec009804b0652144484941df828e535403d8013009600f41948445227e162c1a186890562126c0f683d08367510c0a540cb819606cc0ef840100f61a1c009804b2299077e24f81e3007a1124009804b07a221d48ed904d089201ec2278013009605dc0ef9449081648bc8a341e38026012c9c98f6083bf147403d801300960a9c288868908d216140b39092826b099c12340cb8026012c89f8135019606ca0dac1e31ccd032e03d8013009654f434383290026012c826953d03be06d412d953d03be162c03d8013019614ac24d8270836b162c03d93b50eae570c4b483f3045a06d20efc7d52a7a004c0258f131e7a3ddc02b81e71ed6077c79482411e9d077e02587d500263cf478981e71ed60abca9e8f7707ea162c03d850f019614ac16692431f2a077c25d840f1971079e3ea953d00f61a1c0f341358026012c89f821f03c601ec09a858b089e004c025953d0d0e017c0da832904b7025c009804b09460b1c1d7422d894609c209ac58b0eae))))) (q (q (q (ReplayFast.packedGroup 6 0x16b49cf83f304ae06140ce8199017a46749cb82bd056e28540a740bd8a16140422c829105e6084c96c84231d0a0afc29b83a703fa126c017851706da02f48489133040251ac82540bd86f2145c05e8e571e5a01542219334817b189c04f8097053e02f48214379ab323d521b6c45b08c244a20f8c27d0b161134a30856908da0c2c9d5919d018a07c40e9d3ab0146116434686730cde04ec16083f10822074c34b86a31c3638547048e031c4216f42d384bb0ae234ca185d2a5037a47bca958e1c83e31d3c0b4868507821edc28681f0853f112c7418e750a0e00e404b85b6817b112ca7f820510fa40843ec80bc84ef162cae1837b0a6d08067938f931cca3e847cf8f750b963e02054c2e101be0d84226858b01521d3c34581690d0a04d69f083c11c3a14340dc81bd2a5604d2054c3c50c4e095c04f8201059211ac34191b1067202a43938523074902a619c8459078a11342c58a550a6e0a1c96083a507e615c437a8bb101524f2a100c3c508960d14226858b0cba080452a95c3050e25a434685ad081e09bc1d282050765080632e844b068a095c393955b11b60e9429183392b220e5414340df889a162c86e850f11462be406f827706c209f41d183752c160eb41b693f12aae3a1434682010b660a7a13bc58b089a2be445186d721ba11ac20a8361074618cc1b6955681ef035c02084a525da4e2c07b40b788b602da13ac3a9017107c69fe8779075203220ebd4c306c1028603480a0824b44fc89090cf227658b475b40d380c63b6a050d3e307e1000e3408003059100fe05080a305c1000e0018df280271a1c19c4003800651641d9400384ea0c74a21835f007e0a840df827700260d8412b80a70d0e0e940698339094204cc0bc822103ae000a026c30b28860d7ca34804d08a2017c0f88447050e1184281831d024a21bc46482a086170d140f8939328860ecc1af83a50413082421241f1814e034a02dc8ab054901663aa85b8800b12ec22d83f5093e15b4281844110de21d443d888b1126476c33d83dd06f2153427c84c30a520014003805900b60e5c38686b906164ac424588530b261a520e7c50309da07c20e3c2630541030617981c680f301e406087b30b76073a009c01307190d560098354869f004c1a7442b80263f32147c013051d107e0098cb687ef004c7ec43e58026485a1f1c0131b490f3e0098da6879b004c7e143c7802636ca067c013019d0f160098ff08773004c7f543b3802639b21d2c0131fd10e8e0098db4873f004c7dd439380263eda1c8c0131f610dae0098fb286c7004c7d2435f80263ea21aec0131f550d6e0098da0869b004c6d1434b8026400a1a2c0131f790d0e0098fc08683004c7e3433980263fba195c0131f590ca60098db6864f004c7fd432580263ff218fc0131b710c760098fce8637004c7ea431780263e9a17bc0131b550b860098eee85b7004c80842d98026405216bc0131f690b560098fb8859b004c7d742cb8026406a164c0131fe50b1e009901e8563004c80942a780263fda150c0131fb90a6e00990088513004c7ff428780263fb2142c013202d09ee009900e84e3004c80c426f80263f9a135c0132001099e009900484b7004c7f142558026402a123c0131fa508d60098fd683bf004c6d741d5802636f20dac0131b7506ce0098da8831306245898c5b09de31320c4c1891622138c629418989ae135458b41638e462b02093c01b001e0422019c06301de52dc009812708b200cc0b1868b1fdd058e00983ad0faa3bbc009953d0d123fc491b85be8067004c09384591fd23fb42308fbd013a141c3458fef2a7a1a240198fe702c63fc20c0d23711c1058e22586232c41049e0098fe92a7a004c7f685710eca11847f384bb02c6049c7de809d0a0e153445988b510fe4e1c7f780330d0e308c7f8416380263fb47f384bb0eca1dec32e8fdb27620fd467d412780263fb4009850f1fce12ec3bd865d02c61d849e081270297162cb0040ef88da46c2031c0131d6e3fac89680ef227a1a1c89d840102965324344952700c5052e20580131fd603bc89e86870cba5604a74959f224244b494a846d0d124dfc22c8fdb2272125c3e340ef80263faca74828301de103c205913b03124482077c0131fd603bca648045009241140768f59219e1f2ca1b826e824722cc4729623297e06ea05bc4bb2c5e19ea02bc48519f50096012813a802702dc009805701a608d208dc5af0b1646c44b492e70996570a081c01f240a4f2207cc5a711462be424d872707ae48140c040b5824606da03cc6af0d3616d4359402586b600942af40358d56144c01281030abd0096289871b0275004e03c8035029603e422880130d0e110401290ad28d2017c02680b52302438c12b8503220a11941e2402581f2004c01a80790d0e052ca21851d004a4174257865d016e05b42a4910480f301e40da403580f2004c08d8035230d046e01a80f900261a1c8c540f9846a052c00980f92a2a433207cc14b2886147400980ed023643c203cc0f902964e4c03c814b006a11440098405006e44d496895e681f308d40d9814b2886052c0099207298603e4866414b80ae052a0ddc62325c5042e085810d01b256fa0c4c34d180506062d395c0824b16bc721411b9bb620bc1a2405fa8b64dba02bc11b088a00d4009805f226a015c8448125225e) (ReplayFast.packedGroup 6 0x564c08c40b1876611e40a980b123d6031414181070303510c73a41079d42189c1d9836104c2061431b80e5152e0e3c0838167a59a3a0a058c451001e02c20a9cea108a2544c74a83b308f2110c2d79469001e47ac14185ed2a6d04f6236868903ae0cdc00c931723621a1c34086590822570c0c680a0826f04dc1d3405f807a0d8c166839f0a0a05c401cc49f08ad00660cf803900060b8400c83a5027a144402f834525120d7a09ec4010025017e00c851d033e0a3c1d2803900060b84224844f0b0a11a49a6851110ea0d14449868928a2017c22c84b906721bd42b984f88073006428e819f078a00e41a283a5051e04241708c95288601341f9835f059223cc3428600821305c43e5831d02120d7c10483b3027a10041fa8153067104f67b48de511e648dc2b9823a82131f2c18e8109038e0eba084c40108060ce412583b28073067c1d2819f00720b84944835f00320f1409e8de502ee12943e5831d02120ce420183f50766054e3cc826e827b067c01c812d838e0b82084c019033e00e4170928906be05dc1e281c70a4d017e2c2851508d2065c2b280a5090e04f4345840902cd00e6228805e804315cc1cf4019803200840cf803905c211541828003152d00e601080190b0e067c096844d00720c140a281090591051601e8361089603e40c0816f068900e60cf8039078904b600c819f023f1a2c19c41098d0a006201cc689003100860cf83b88033067c1dc819f0a12160c00c803f05c2000ca0884550a721b5c98b84692886047c1b981b90342086c911855e8033067c1ba81c7296e11a40a280a50022008419685090b0626f4053853f2b8622a436b8137003217dc501895f141a025c01c834f0eb6251c38995171516066c0d09597021100e651789f312be0cdc1b889ef06021afc1598fe1108e054c46189970aea06b44964019a96e051445481370a12570c393819f06ea071c0528583003200e404b89a312fa25b44c486270f1e096a00cd4b7028a22a42c181bd037211a409b85092b861c9c0cf8375038e006422c84b7025a4144341867107e2062c166852305ad062e0a38410828b11342c18145031e11a4284813b0c6202040c5418f88d2113428481450b060e1a0a2c44d065a051423485090276063c31a869b0676037c3ad418f889a11a40c7833a806b11342348509006a00920a2c44d0b0611a42848025065a16b401ac035028a0c2c176927e86eb0cb40cf83c48317142423489bd03150cb60cf832d0541062e169848d03150cb619684690a12160c4de81dd0677113452a432da76a160c0cf80a508b20d84196834504be0c8c4f98a6b067629bc52f433b8f1a4a4453c432d865a2124a8b42ed85da1dca185c469296e1a34204833a833f067c47742bf8432187a0cfc47706162ffc0d49285251e50d40cf8cf7057e0a42185d3e90b0e067c2b1876d057e50d40338290857f1a1447742b988b20b243b28286853f15b4181427781461262138c16904574e4c170420188ce51120f9d4a5052106763b2819c824f0efc48381270b1e06f2093c3bf08da241c15c951b037a043409391f723d61d6456840bb814602ec3379351073507c6178806506c907262e68d44833b118425d85cd270e220c44088eb116e15342a9841d030a4f94334400baa1e002a0b4c0052a85058e9b0854c829f11b40a7856d0749053e2368469050d04d6001804d04e103f604d844d0ad2437423680a301020cdc06f80c7051a01f4054944313c248f453a800f002a07cc0c28199233a19cc337859d0276140428580fd1ce2375470a8e031c4237146f4845b045503f62c5854b1d0a09dc0de407da1ba020498b807c813743742c5808104ae4c5c5e980fd1ebe364404d946e81fb095c98b8bd321ba162c04082632352388404dc0df267e0a341df8311056e0cd43a2838080fb162c226807d0d0a11ac04d81c9051a028c05c845923621a0c0918d9101fa39c47014123851a4cfc1df83110616349c48f40fd87b201f404d858b089a1a1423581c9051a028c05c80c708b246c434193ab061610448ce80c50786074c33780970276058c188933f047a37b46e2409b8d060b841e2833904c6189c04d855d04dd026ea9e92f1076501f6226858b013e01f417083c5068a0b24131844b0c4e037c2d6826f08ba03f49178969050e570c2838727013503f62d6826f081e0ecc1d28395040a0a1a06fc44d0b161a344ba813502d101f62c5814f033a037c286833500fa1a344ba951c80fb037c285850d0a0210dc2c5844d28c215a41f9846d0b5a103c345861b0c12183c22c812317a603f403e80bc824749b40fc955d06ca0afc17986b480fb189c1b6809f17a601f4225803d2aa6221c86b90cd0246432a06fc58b029e067422694610ad20fcc23680a302d214d4ae1813b08b21a3436b87270e8a188431a85990b3616b4207861b066a1a8c35783110966267ca6e8067043a2f4c14180fd017a037c03ec07d1cad03f68a291470842434206fc0bd245a236c8f1888d26164b8c86b40bda24e42448998ebd0b964542054c44d0b16020406f80a9014611b4a30836104fa07c49cf86830c36183c0a780bd0a6a570c09d837506e61d1431a859b272e06f407e943906c9053e2368cf7019252c40dc40bd84fa162c226946103e2182430784372aba11b4051868b0ad21a0c23886170c36)) (q (ReplayFast.packedGroup 6 0x46c423580f32a7a177a079c6af0d3612ca03bc0770a3a03cc20780610af903ce03b840f0bb20bc400c84cd093e0a1c075d48b04dd01de0758071042a086410880770172103c8d8858b25cd03ae03882150432084403b80b900c2103c91d82e10bb20bac17892390d16181c00c83590b165014049813101d60d2c16582d5058e0fd425d844512e103ae00c8459050e034e2b887652c02340c26f8d488173018c15840a985e201bc0fe8049009e50e2018c0a901a600c4233868701721a2422780190b1646c414383a3074a116415c846f0ae21bd433192a50e1247bc1a8403181a602a400c82c9050e09bc1d28461097609bc00783a507fa01542c58031088a4cd424d93550d0e10444b440d380fa0ee2054c00f00fa0b2405480d30bd20b3c22683c50b16037c0a240d3877202e62d683388153003c00c807d059209bc16783c50b16113401880990c46112c14383a5040a53fc1a2887d114602fc97f4091823e116203ec00f00fa0b8416480910a0611840548629054102a60ff83a481230064143407d80060b2402683c480f74804170400f801e0eca014d66302fe4672007c029001e35cc01dc46d01e6596c0c98229267d00a608380a908920064014923f1bf200ec6c08e711afe35ac6bc845b020100ee75080291d7a00ec08380a9247e11240ab803d015e1f7c3eb883523660d8403d8e82807702a400c8df9020e48fc224800f08da00ec0c7807d009e0af42448111021a006c06a82ab0292598c062919d267e492c2118185035e11cc2cf809101723b54765856d03d902e623080a9003237e4083844902ae026495b409180523a3c7738ec90122056203ec0291d7a041c05c8627020e003c01480a9089201f404c87df0fae20d4958956b01a654dc74e8d670301034e1418162817300f491840a980fa3ada007c07d020e055c00c8029088a003c76f8ed91d563a042818d77021e1f5c2b78d3d1dd21a14773400f80fa003c054868301a502a673a8107088a055c00c81771aee1f748ed80a91d4e512475140a9820e39d40ab8d770fba476c6f283f30fae05dc00784450132189c345818f246a0bfc9588ecd29b63baa007ce75001e01f408381571d4a59d4754400f9cea041c01e844500fa055c313800f015e1f5c3ed91b310e602a4759806911ea50f40c280b90b4e3b4c75b40b99dae4c9474640a9820e111403e809900324e240b58ed6801f01f400784b080fb063473a813f014600ec0548e1d08da0064226807d051a02e4040858b0a6e031c34180ef21ba041c0ab8d6b1d5e241c0758122827f020407783f300fa031c341828d0152054c08381570076189c01e8d7322ce1652054c03b005201f4063846d0d0a1134051858b051a14dc04080170eb61a5c36c838480fb00a475e8ebf032e01f47508107089606340ab846d0076006475c8e7508c20574321850711b63a0c8f1817529a653341908d631d2901f60148107007a3a84225818d089a055c236803b0032003c2d78eb91cea3a54230804f027e3a0c28385b70bde0d84054807c832f188c756418d831a063c86e810702ae00a475e954d1d7e3a0c225822e831f006475c418d820e055c0148ebd1d6a437434180970a4e3aea0c5c193037104fe8e8813e80b7016c9934181a67e0a34063812682d74ac476e41678a060a7a0afc6210829040ea5e886f088a026408195670e4e140429c405780ae580a079c46d065e50f40c983a0807703cc24d80190052003c75c83b31ae6395c0408ebd1d7e11b4230815f01a6059c01d80531d2a12c40bd804f01b60d840c994a5028208a40f3416780323ae40148ebd001e395c91f80538a061184311844b013200f4029956b2ba61f8443780af0c7a0f5a0afc0191d7203cc75f846100523af4311849b02bd058e9a88eb282bf003c72b80291d7a112c1d980191d7243740778e8307e6356c12940f3820e00640148eb9076635cc0408ebd1d6a031c146933f007a057c75b84af0a0615b409380f306c1057e341847901de4eac208919d018a19cc0cc934082af3a8401482631d7900061fa800500020b9201ac57f0d1600d20a9c0291d79024640882a280030004048411d98c63a1c1e5411986ee0cd2083c00f1cad03de230815e81d3028c236813a81631d940e44029876611b401480b103b6069a058ceb901623adc01483b31ada35c40078e57032623d475981691d6902c601490dd076500a6750802901623adc34083b30d1211640078e57088a3a0c04c8ebf0c524ed475a8eb90ae2141c2308765023a058c0c284bb11ea3aca058c0b10d0e3b42058c68908b2006475c856f1d0614140078e57247e00f41818eb480533a0c75083b308da003c72b836101d217bc005c03d088a02bc12887df0fae0a0c41a91b30015003e0078ebd1d4200a4b288e7480530ecc0078ebd240e3a540eb82af00523adc07b81668053003c75e83b3240e3a540eb833708da48040d28e751d063a840b580d7064609040df825900a247ac0628283030a055c126400f87661144236810701620fcc01483612a263a54a348ea1001e4e8c15d40b181de0eca014c107066e480473a804101623afc31181191d2a16bc01487be823348f4083c181020e3adc1d9934710ee21d441a91db02320d840e184a71d7221847414119876611b422895131d2a51a4007956123d5041e1d983f30162) (q (ReplayFast.packedGroup 6 0x1b400483a507ca0dac16b8393054a013443a82d523b60d24342839e804301b41d28021001e499c43a91db0882014c0bb9449050d014e0108115001d00860378021074a01b41b5834d06b605a4195805328260b543458687073e573c1c9406f80420e94036836b069a0d6c0b4832b00a6504c16a8099088200241f294bd10de55ac343839280a700841d2806d06d60d341ad81690656102c2b68009095e0f9416b840119d2163ca938100804301b41d2800907ca00840bb803d067203c4143402180420fd40bb826f050e504c16480530d0e0f12010c177007a0082036c00907710186a2b8458807f05dc115402b87e615ac0a78486803f000c01882e080131134015806106be0f142c580410886007c17087d5247a0134007831d059216bc2358683090e0ce42e0823f07e646b411083e7040621e45a5800901ce4d7200fc02b078a110c00c828706be018400f82c908d61a0c19c806d001e00fca9e868510ea09bc22c83a51126128c1fd406d8672169c221844d235a101443b85250ace025c0af8642803f00ac1e2844306be01042c58019050e0184226865d0c4608bc1a280f9067200c4207858b12d21134243953d0d16111401e80190c46570c3939279003e236c46e8873160e4b9c08d841b0936490c68393c900da0dac1448985053501b6a9e868b081e162cac8806d07ea034c133406d881e020418d83cd0092156a035c44509464d341d78877012e159c57c85f90829018612b83c5262e04b201fd53d074a2614137402b805600ce00182e10d0200c2015c68706721a04a9e835f00060b842228019074a0a1c164826f0a3e0fb2013c07100660b2200ac5710ba500462d485d104b9001e003801129ea00541fa826e802b00bc00894f505e20064266858b089a029c03082df0056009c00a81c1041607148e2808b081e04c401f806b093658dc1af83e1068a162c2268af922da266c885875707ee09f4b09406b85ce0bcc29a94d70a6d00fe145842b069e0ebc251835e8057162c00c82eb05e200fc0d581b7007e0bc400c82eb035600bc2c5801100c206e4037806b00da103c044821d00ee00ac0fe81f70caa07d203bc58b05d60b7c17382f305e222a406a81ee80570bac01780f300560c542598439070500ae20780610d3a1244488802d005619fc34083f680db162c03082f12362023c21892e7265607a2035c061010a020c035403f805e00442c5844d00c202944518af901e61b5c25984912aae00b4024803f03d20214035c21d236211ac149403f802253d41788019099a162c05381bd21020d9c2198b1908561a2c3a5891107ee0a04b09402f8b16006403082eb05e2051c48681b704160c240d54007802253d4030800700322a6c48683f304160c241dc803d003a00860b38286800f0f94257801129ea0bc400c84cd000e017c143840f01d5001e00c83e5095e00f400894f5080252f443a88930042001c195828902ee059a003c401297a21d444985e9002253d41788019099a0b7c017836b000e1c2422c94a128ae12144654007880252f443a87f710de21ec00c858f0d0a0b2c2e69379097a348400384dd019900be20094bd10ea224c01e856d02ce12ec1fd8d1502ee163c1cf4021803253d403880b9064a09ec1fd868505b100760b8801906820f8c1e7816906850046008806104222432008c011015201dc10882df05e2024c2058019099a582438487070d360aa2008c0a900ee084403082df05e201c400c803f002248ec04782e1005e012401080c300d626e4266869d0d5e080403685c30e0e113c05c83f7003a0b5c1b580f18802059a00ec4a1003a33ac2788d2a80d7508c02f806b0d0a1c2408084a3197d030e4b480a929390086008803f0152008497391b080430184108801124760b8403b802105b605dc16b4021807e00440308211011e0124017923b05c20064054807705be0bc40388021099a0804036844f017205dc16a83170726100413495e48043508c03586850e120082035c5df0d361c1c010c3e5197d004601f801902620044054807705e2102c04280c300d64e4c17080d500be4e4c17083f3003203c408783c1020e008413d857105b100860bb8020821f42e40bb817b06b903c69c982e1081600640dc8185077205dc1b594b3065501ae0088085018600fc05482f100d60356226842f0a6901ae00880850186035400c840b07e604c4115803d07ca52f443a87f701e20e441ad834d06d609c4195403f80ee163c0d791ef00d600fa083c3e5297a21d444985c509fd01ae03b80a90032162c9c982e105e20584a11805f0b1e08440308485011e01240358b4f020205dc13d832507ca522a080c39f07ca5282035c5c10d0253ba02fc28505b607540da816904d500fe9c982e10b1e01dc8f7858b0ad6006400880a904220184242848308fe023c024803f00be2d3c14282db05ae434c281958309420da40e88b4680bf17043258313027500fe170809707620f94a5082d6802308440308011011e1214108810100320bc40089503099a018404780a505d606ac1f9803f014a06e4952806b05f6025c1e0805f072104062c58439085214d4054c10100ee102c108821500c20bac1788019121a12bc079844d0b16177c2358681258e19ac20a81ab020e022c0dc80a907ee19fc061842f0275041e04281b6820301dc0308a9b095e) (ReplayFast.packedGroup 6 0x1c4228868d0b1e02a620880ca80cf481c09a812480631a040668071004244f484590f3088646b428384e480431044077401b80424d1c43791b30032028c040801b0062423470a9325094e3da40c2836107760efc08a80d8806300649a3886f003600c443a91db0882056ca2484590d12019c1b083c11ed24222033d34710ea476c0e184a7212100c622080e50a7a05b40bc9087211a075c22d85032122232483f401ba68e0064066801b02ee363c6c58f551eb600147ab401b814602a405a80cd268e21e43f0801900623d6c6f2813f00360d8412f90f48037044c033801b0d0207ca09fc0cd00323d6c01b9145246243d2018c11300ce028c01880cd0102140c0ad835708b215ac0a08d91136204fa0a0c15b08b21a2422084a5268e21d48ed85030a5e512443780991bca44cc1f5911e818f1184063413785820282064c4090191044609b85368077028c088813a800700ec001413f8316000a08cc19d000502860508002800f001c08c413d83a6000a09dc365000503a60748002824f049c00141398302000a077c0ef0005026e04d8002826b04f40014035800e00d2096c49700050416003810482534f8c001412384ee000a056c0070159005e0038016823f001c10d411b800e07ba08ac3470005044ea1e800282230794001410f800e0772084c0071019041e6ca80028203437400140fda67e000a07cd65d000503ceb31800281e306a400140eb8452000a073d5930005036e738800281b34d0c00140d3a756000a068d4870005033696680028197518400140c9a9b6000a063d50d0005031600381b08187031c00140bb933e000a05cd1eb0005019e0338002816f001c09c405d80ba000a016c007005902d60648002815f031400140aba33a000a054c193000502960cc8002814711b4001406980d2000a048c5450195022628380b6810b000cb31924b057e0d92041c407000501f603e80028053000c003846d005101f66c3926d06c901ee0f8800280f3000c033820d233901de0038003075609d40644073800649348ce406f873201bc3c487830f1e3392037c06f0f0e1e346aa406f99c21dfc671406d800e09cc03c40658da6000a012c003000e11b42bf85090049017e00387790e360a6202bc45301a1014647a8002809b4d44001403f88b653fc25d843d110100ce3b283fd0976015a018c00300ca068c062402f889616da013c8072111008e8d4946f1ebd008620183f9223d007e251820e803b000c003857f089a11dc2848a5506de1d3c01240138012004c00180bb0006001c0c3829c80270074009400b8006097c005401d800600f4222801d233a0a0c00f9115211a094487a401f8d021a0c00180fd21e90076001847923621a0c9d540138d023d6c00190f50d0603f454b4009803244e2003c0a30007008434380210d0200740108681001201c405c80190042000c170800706721a2422c83a5093e550c43a889307f60a1a004c0210d020024242851d00060b84013803080130024009804700421a2400c8147005e56cc0288757016a0ef41868fde802700cc0104007800e004c0104007800e0b243408020800f002400f94d50652001a00fc65d003b007c01040078032008c32e802100060b841928327063e0a2403e85030ada00f42008007060605ec00e804d054d008e32e85e90042000c170800900620ad41374021874a002402f807b0046008401f8339081e1a0c013403f80be008c19c800f078a100c22680190b160a1c01f826f08ce1024341868b01220ae421a403f80320a1c2c5800f080600f42228099089a0154a7f845b09764cd443e849b0a6a1404ab2803e80bf00841dc402380420ee402f939305c2001c01140518012162cad98147036e0e7424a8019008e113429b8af92b862acc0d5842d08720ba417a80d9025202b4ad19384804700242c595b3028e06dc1ce8495003210049c982e12a7a17a41e283a3050e09bc9c484bb10de21ec9bc867b059201440118685121a06ac05a81412709017e1e28019001e0a1c02f84590012510c17086850061017e8d68875112621dc3e285a70012510c170858b006e10042f4877b0dea15c41218603176201cc05584ff2af6105a029c40b001d0086004802128860b8201fc683059100861e28021007e014c00c807d001e112424f926710ea0a1c8ed85030225014e1e28021132200fe01f83a4809b00240a3804701b64b6c7ef94a522b206441da92fa807f00fc00c81c7000e0134123823505ee06cc0b4404d893e00240a380470a3a16bc6ed87cb10ee05ec00e85672cb2036c96d88f71fbe4c4c0ca819116ea565c1da92fb037a50cc2c7911c807f53540044021878a071c28e800900422644a6a8143049600fc20f83550a4a0952010c009009e0f1428e80212cb200fc00780190012127c933810907460f1c0ef8287068a001405280db294a38e4137403f85860022010c3c5038e00841e281c7001e00f41688449015e1f6c43992668043006428e800929aa050c125805f06aa149a004c01900420b840018009007e0e4c026868305a900fe004802105c201b41d2804100a600fc0b3840300c34e4c007403f807e1a0c03e4053826a1a0c165400980120e941f2806d00420b84029806100060ce4143805b0789018601f800f00fa499c201813310ea224c34280610671014e01082e10006)))) (q (q (ReplayFast.packedGroup 6 0x7421b804d00d2434c00f803b0d121934317864b05be2f7c3848011128e044cae194c300fe41cc86781711e5d007e00b800921ae000c00d80f90812434c034801d0c42435422191ad10de007c00c90d0803f56440899072803b000c02880150037005c0948002802b01a40518014802f000c006c04d0cde005a004c003001201440518681026e000c004801b003a113c051868908b21a04343806507e6481c028818500d203cc026803b0212047c92582df0382193c325864d03f61c249ac81f9009e01bc090801902ca003200ec44f01461a0406d801d021e14e200ec13700a1006e004844f00061a1c242806480130024001804d0cde000c0048017809a014403480a30ce6005607c83f109020b0408440118f6e01bc22c400d801a41147ac908b003e44b2006c53d001a009c821400d806e059c82382f92119002600180e70902000c02880a301420b0403d810927ce00642644003801a510c00480031eaa3d6400c8f5b06663d5a004c00d000611349008021002200247ad80f1004a48e416940098006003490080111ec23d5c01084591eaa01541fc80090eca15c401f8089030a089a008c68300060034900807100221a04025886f10f63d547ab839b29fe3d6a008c0a300e2000c00692011eba3d541fc8d91089a02047b0811501061734b1680571e5e3c640368f4106c20414191841119850036001800900e2410478184512086004482280152092104400680cb0b12116200ac683001241048218011208a1a2c22c904d002a0a548234015801241048218011208a000c7818765049e15c401f8507030a0ffc810401186660064823400d8012000c781904107f200dc006904d207a1a0482584430b4e076400883612afe40d2006d62b2c5a412c90390348007002400190410032411c00690450666410a006c00900060034340904d0146006434480b508b2411c8209043025a12ec0a5400d8012000c00c904720820fe403880a3208604b4077858b02021044810868b0d06182430d860f08b202d400d400380320054006912322723854001908d02e2005c01a8019228a44e470a8003211a05c41fc8081093e273c1d79147027248da00bc0191c2a000c846850507f200dc3448459007244ba006c015001a383c001908b0a0e448400b868908b201c40518081003a44b42b5824f269644fc0c280eb01f9003600b868908b20064051844f00ee003401b80710066000c01781710062104474c868102ce44d4041911f0b9e44c2019c6e11c1205a470140318d0e005a017d0870666422200ec44f10e2032a00bc015006e005c88f912d1c1244cc22d8503000642240b8802f21e1005e00a8445006e100c00b845b066653fc707913d10fa000c8458507260643ca00bce032242000c0b38171210d005600c807101de00742088687225e007400a80ef07e604042c5844d088a029c04c803700e2028c84491330822141c34586830c36183c89a826d2ace433443792ff002d007600a80ef07e604042c5844d003200dc03880a3025a104434586870d06182430d860f08b201dc00e80330036424a00ec0ef0c1e186c34383f30b16113400c80a70146020470a9145228e09b4868804f002e126c25480ad02061aa412b9431246d005e00b85370cca01643ad401b80aa111404c803700e2116c25d8571006602f410293351a6a302c6998e230c4a1b1c24e88ce802b03bc1f981010b16113400c8445013200dc03880a32246421c018850708b201dc88f812d082215c434386830c2e449c894836d0c461d94b00884f1a9221bc26a93c8801705bc00540098036005400e8008806b0064897401d802a0074038912f296e00d42088687226500d600a801d225e52dc03886370069007600e8015012900d61cd80350821025600c81012119007609984a30152005401b809d01ae007c00e8443084a006499d887510f23d6c3fb8095247a03d41f781cb21a100760a880150036004c00e87f710ea033c2099428819f02a400a81510036004c00e87f70fa20fbc1fc84a3006e21d41ea87f110f6287c067401d803e04cc25180e5006e10341b0801d1eb6530c8a240cf82a2005400d80a90026007c06b809d0266128c226805507f200dc03887f10fee1fcc43d87b910ea1f4444f94b907be0f541f782070972073406787eb0fde20a4463822309fe15ac2bc80cb0ef610440128687228902a600a80192245005600d8015224202a488f81010d061a1c843836d2252449c04e85070c46110ca9884248153005400d91210b1601c400d8015224211340544031889a00dc2c4868b0d0a1a24065912506da44a489383f3235a188caf3844310de356c12b9087262e0eb491b8f54802b00dc03883f900aa116c01884a3026612ec1a98015266a15ac22c843f025e032a018c01b225a00c422c802180e21a2c01041159eba3d84b158f5e819b3d7404180b11ec100c6018801b00e21044077912c816b3f6c55480b480631dec018845b0a7e006c0518f57225a1114226858b02021a0c09680770d0e422404b91352266188c2a3933880630fe400d8037006203343458459002a1a0c3439317247a44d489981eb04ae54ca00ac3f909460052066c3f901ca44b4076813306a615c42ed4031806211441fc8071094604cc1a984110ad6032a033d0d323ae452a018d13108b6006c038803100ce) (q (ReplayFast.packedGroup 6 0x28c001804b00e60134079807e801b002c00086370146000c02580af022642240f58185261e410ca2180951eae0fcc0f0817101f50006005849f0006012c0898001002e007c006848f1bb60d8443a91db06924c9c22c858f078206f402680290a79007e0518003009602bc0c2811300323d6c84690d108a247fc2d7930f208d005e00080030096044c005849f0032005c846811721a1005e05380010146000c02580af030a044c005849f0c6e0034a5987cb001e14f2000c63700520004017800300ae012403280290096044c039800b093e110c00884af0a7a005c1d783f3003d00be00180650c6e00a40408d9101fa01ea00bc0a3015e029408980f30c6e020403c870101b21a5c35186a50dd616f407180b718a231340c48c530b4e04c426f8dc907c2378a008c03d0096044c05180f3093e0064040804d012a00741f9807907a20ebc06c81710dc2378400b8d590009003600580290a0615b424f86370146012c0578113030a004401790d3054a21bc4458319001e0f240068053018d00be051804b015e061403982830226140c02880950d160ec401788ad114a23ac44581bb06320f6c06483c88023028c02580af001615b424f808100b600c4869801100a20254257803500da06bc5ce403580ba016405d400d801e0f2400683da801f0204051804b008e013404a80f3003a01440298079047a00fc0b9400b8006110c31b804b00c6044c00783f300a200d4049803d297a21e43f0913f00460ebc05990450132189c00593cb2165002e31b804b0226024c03180a3001e0fcc0288053006a44fc01183af088652f443c87e10166411404c8627009a011c00980c310de03cc0b7800b2b4e02348ab40998102420c6fa816f027243fa049c0291eb100d607694431eb2012c0898093006a422a049c063227d00d602580a3001e0fcc02880ed009a011c00e8079093603cc31b80810046002c6fa80fd00ca024a005c03d0c4e002c9e5915b1c9600d2007c09501da0254051804b015e029408980f300e60204822809900ca012402b89fd001e007c07c8131055a3b0ca8a8d9707c2377a04cc0a3009602bc0c2811300c601cc89f8283088618dc0098029004602646ed887727be420c4848f46813341ec4848f34812b011c026800e8127000c24d805101da023e023804d003a043403c830f0479023604080a316ea12bc01f80d880f7028c03d8003009601cc0248065018a044c079813b24960bcc00f801d0236013417780e327ce12040744071a2d245ec25d918c802b023400a806701bd005604680ef00ce0026014827f0146006406980ab01e604ec92581c100120e24024801d00e207dc02695d4801302ac051813b043202bc03d80092c760052046c0a3089a0064342800d0d0603bc2c5838901a601cc09e80ae8113000c01040658092019202fc67700bd0196034806480cf000c02b406580ce0072014c00300c1008e00082571be50006000803d088a008c5e9825700ca098c6f890f10006015c87b85a708020f4c43a91db00520234131903d0eba006412290f480530004032826317a6008c0018257005237c4040808d02710196899802317a6095c03280030053028c025807300ae012409d80f300f601f403882f3041a084c01480ff29ba044c071406580462f4c12b8065000638840464065a27a019400c914480cb000400d8081007a008c5e980fd0272412c0bb816707e6100c0248069001d006e3708d5d02d2006a000c02317a6095c04480650102367c7c58f57011e00647c985030ada000407e8139056e0efc78180410bea13aa000cf931eae3d3404f8d9d1b363e7c31490d9000221bc7ba92670092048a047c4030802015c7cc406581122f4c7a080190146027c313808100063d646c88d8b1b1e3d6c025805702263d747ab805b0002019429e408d8102028c068858b089a012c02b80f301be001c045c31101f902265e980031e82015c04d408781d200ec337868c810b44948a19131229a020e242960280ff492c00e406580ca014c7aa407d85be0b7414840578092015c028801e80e7028c02580b880e3492c03e40658096011c05780b9003e0ab4007402180a60192007c021001d007e00f800e803b0074007406d8126003a034c14d001d019e119800e80bb08e400740598462003a02bc237001d0156043800e80a3103c007404d828e003a022c045001d011e023800e80930124007404b80ba003a01fc2e3024d00e6907811c806f021405c40018882000201ad5a1021500ce2b8811880630fd40e7402f888e0922013d5c50bcd0096304807280430174046401f80ba023a00ec05d0115006e06d8e3a802f036c6ec401181b637aa004c0a30141000e00b800900060134028806900e2028c00e8621003603e41f883f308121214a4880110042007c39394090c9a1a340be877b0f461eac0128221181a305c60a8bf700320c1c1c583b72956219c60388fd1a090096033914b10ee110ca5640218c96170200fc01100060144051806900360fc4095800900e203e4a4884850812007421b842700321324a55869d0a66165c00f913b1c5644b42d58c07181a13a42738b0f23da305200fc0190006014400b80a300d2006c1f8812b0992002400e80f908121a742cb848529560044038949127ce193c0aa80e0802300240388003003603e4a4884850812) (ReplayFast.packedGroup 5 0x19343288225021d001622680a3009603cc080800700e61a0403e8689015e06b410f95c3003a0dfca6080471cd5000600c80a300160004227868900ee000c0258687015e044c0108185025a1a040308005001a003c008961b1ee6146c7c88f9d01060252008c49f0022116485d916b0ae60fd41f44011893e15b4a5990a522e2078c9e380f6801f465c8b794b31f3500360319190800b000400180190096044c34380a3089e1a24010868100c204b40578185001610040028063231a42dc7c6919322d201c4283857108b651ac37a854f20ca22cc45a8047009a02fc447801d297a13f48fd849b042e232a002c00b0802000400180190096044c34380a3089e1a24010868100c202bc0c28073050611642b98005001a003c1ed83c900663c3400f8f22801f127c00780411e1a00c4783400f82ce1644181400d8ae6127c200803d297a0fa443b88eb001a059c18190a3217e106420e9492801b05dc1ed83c9006640aa002c0190002000c02580a3015e011c026801d00f200ec0c180dd0d421a64083833c800300a4005800100320204051800d1f16000c6ce8f931b36367c220804b0ada03cc0578113030a3c9c4578f11008e013404a801d00a2014c03c8f991eea0364002806522063cea006c001227a002c00080190102028c006859f0006012c057800f0022015c0288035012a1a2c03684af00d206bc07e802304fa00dc964867c8023012c0898445000200640118017217a009cac180650092004200bc49f007a05c413283af0ada10048ca400f80363932006c00b093e111401e83d710ea476c00680170006000400c80a3009602bc0898185217a52cc9938245001e40ba00bc0010016003422280231da6000c02580650092044c008c011205d003624f817100465622005c001001645e43408003007d002e000913300160034089400b889e002c34380888017005c00580030d12113c051804b015e0614015905f003e42ba015c0a3009602bc0c280572262481c7ab844f2086006400f90a9045a428200fc807005622ba00bc00b000200640518017003e000c02580af022606140178687226216ac340803f20864c3c844403f80c645ea017d18122f24174856856f115d007e00c90df21c240e42b7800d014602bc0898185115e41e200bc001066244ca005c00b0006028c0258073008e0134079801d0d02492a006c0030095002e89980018002003400580672261002e0008637001a002c2d38017003e18dc03d401f80523d5c040802300063b4c0328dc701f9005e2d380010c6e00340148f570016020400b80230006012c04a806502260fcc07e80fb02e2377200bc00d009e))) (q (ReplayFast.packedGroup 4 0x434c2b880fd00720c34613400b808a471a004c00101de0404001800500a2037c004800b07e6008c00690d30086007c00d809720da5794837401fa1a6010c7cc95e51f35006e07d83af0b5e520200bce4f1b9201ac6cc400980a20022006c00b000203bc0018051000a037c051804b00a6009400c812d01e601cc2c5800c80230fcca7e82810022317c62c921309a213746358c512a562c52006c3f300fa492c13f800929fa01d400680118b4e2c6c2d591191c0a40ea006cc6918b258dc2688c508017001400080ef00060144346877b01be012c02980250146006409680f3089a01cc02f858b020244c40148023000e492c13f800929fa56ac03a8c6f1862024462c40058146000c02580f300e61a0492580010b161a040518003009602bc0528073020204ec109800500920074016804d26560352002c00101de000c0258053004a162c34080a302760bcc039821300161a24028807d0e1211340798101000e006402f800d000a01bc1be911d05fa0b149b8808e801f44c48388f9d28d6430a006c081000211342c580030d02018413c96550096028c09d82f301de014c012807304261954b3280ad00161a24028807d0e12006409680f300be040422c80850222145c1bc800d0162033404b904c801b0a5c2b885ab2199002e04080a30ea2) (q (ReplayFast.packedGroup 3 0x4c00580a3003203bc029812d009603cc226805f00a2162c00a94fd04fa56ac00d8c5e800f000400280150006012c0008101014602bc052800b00121a14226807301de0144061808705de003401680f3000e0014011801900a604b42c5808104fa03040458010801b001400180730002002c004802302021474009868501de012c02980250146006409680f3089a017c028858b00920154a7e827d001a01d400d833f0ae256aa00dcc590a8a31ba006c0010006002c0398009000a012413e80ef29fa0154342844d0096014406180870a02008c080851d0026028c057818501e6006402f83f30b160204898800f002e) (ReplayFast.packedGroup 2 0x858b01de000c0288005000e013402381bd003a01e400a9384800f0004001800b000a028c02580af030a03cc226801900e6017c077805107e6162c080851d0102002406186850026021c0118501001a0044003800f002e15c407e806900ca007413e938500710046002800300e6008c00081010a3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36209 : (runProg 6 (evenMask 217) (s36209,get4 s36209 0) p36209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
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
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h78 h80 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s36209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,Z7141,(R u1 Z3 1)⟩,⟨Z935,Z4340,Z935,Z935⟩,⟨(R u34 Z1832 34),Z5381,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2670 u56 56),(R (R Z6458 u24 24) u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z177,Z3647,(R (R Z7325 u85 85) u108 108),Z177⟩,⟨(R Z1147 u88 88),Z4516,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5537,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6761,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z499,Z3862,(R Z7584 u85 85),Z499⟩,⟨(R u27 Z1398 27),Z4708,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z5772,Z2276,Z2276⟩,⟨(R Z3099 u108 108),Z6903,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4166 u78 78),(R Z7824 u108 108),(R Z695 u16 16)⟩,⟨(R Z1552 u78 78),(R Z5133 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2464,Z6020,Z2464,Z2464⟩,⟨Z3268,(R Z7019 u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7176 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1005,Z4380,Z1005,Z1005⟩,⟨(R u101 Z1889 101),Z5428,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,(R (R Z6484 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3727,(R Z7363 u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4556,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2130,Z5571,Z2130,Z2130⟩,⟨(R u121 Z2935 121),(R (R (R Z6806 u24 24) u85 85) u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z546 91),Z3891,(R (R Z7654 u24 24) u88 88),(R u91 Z546 91)⟩,⟨Z1447,Z5021,Z1447,Z1447⟩,⟨Z2341,Z5797,Z2341,Z2341⟩,⟨(R u121 Z3149 121),Z6926,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4204,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1590 91),(R Z5160 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u34 Z2544 34),Z6101,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3300,Z7035,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3564,(R (R Z7229 u24 24) u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1039,Z4424,Z1039,Z1039⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5466,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R Z2775 u56 56),(R Z6636 u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z326,Z3760,Z7392,Z326⟩,⟨Z1352,Z4598,Z1352,Z1352⟩,⟨Z2195,Z5661,Z2195,Z2195⟩,⟨(R u57 Z2951 57),(R (R Z6828 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4092,(R (R Z7677 u24 24) u88 88),(R u80 Z592 80)⟩,⟨Z1505,(R Z5074 u78 78),Z1505,Z1505⟩,⟨Z2385,Z5841,Z2385,Z2385⟩,⟨Z3192,(R (R (R Z6959 u24 24) u85 85) u88 88),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z859 65),Z4250,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1648 80),(R Z5185 u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2590 u98 98),Z6180,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3323,Z7059,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7279,(R u65 Z117 65)⟩,⟨Z1104,Z4472,Z1104,Z1104⟩,⟨(R u37 Z1972 37),Z5489,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,Z6726,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z450 65),Z3817,(R Z7547 u108 108),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z4656,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2232,Z5750,Z2232,Z2232⟩,⟨Z2999,Z6876,Z2999,Z2999⟩⟩,⟨⟨(R Z666 u78 78),(R Z4132 u78 78),(R Z7776 u108 108),(R Z666 u78 78)⟩,⟨Z1526,(R Z5097 u78 78),Z1526,Z1526⟩,⟨Z2430,Z5964,Z2430,Z2430⟩,⟨Z3210,(R (R Z6980 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z911,Z4302,Z911,Z911⟩,⟨(R Z1788 u33 33),Z5278,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2642,Z6276,Z2642,Z2642⟩,⟨Z3380,(R (R Z7100 u85 85) u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R Z7153 u108 108),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z4348,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 Z1850 104),Z5388,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2679 120),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z187,Z3663,(R (R (R Z7336 u24 24) u88 88) u108 108),Z187⟩,⟨(R Z1173 u24 24),Z4528,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u57 Z2067 57),Z5545,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6773,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3868,(R Z7624 u85 85),(R Z506 u78 78)⟩,⟨(R u27 Z1403 27),Z4728,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),Z5778,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3103 u108 108),(R Z6910 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z739,(R Z4178 u78 78),(R Z7829 u108 108),Z739⟩,⟨(R u27 Z1559 27),(R Z5138 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u104 Z2475 104),Z6040,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3276,Z7023,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,Z7182,(R u65 Z32 65)⟩,⟨(R Z1014 u24 24),Z4392,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1893 101),Z5441,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2716 37),(R (R Z6489 u24 24) u88 88),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u8 Z258 8),Z3745,(R Z7378 u108 108),(R u8 Z258 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4566,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,Z5576,Z2150,Z2150⟩,⟨(R u121 Z2939 121),(R Z6814 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4058,(R (R Z7658 u24 24) u88 88),(R u91 Z555 91)⟩,⟨Z1476,Z5033,Z1476,Z1476⟩,⟨Z2350,Z5802,Z2350,Z2350⟩,⟨Z3166,Z6930,Z3166,Z3166⟩⟩,⟨⟨Z768,Z4212,Z768,Z768⟩,⟨(R u91 Z1597 91),(R Z5165 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2554,Z6113,Z2554,Z2554⟩,⟨(R u120 Z3304 120),(R (R Z7041 u24 24) u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R (R Z7234 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1047,Z4440,Z1047,Z1047⟩,⟨(R u37 Z1914 37),Z5471,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2779 u56 56),(R Z6644 u108 108),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3776,(R (R Z7501 u24 24) u88 88),(R Z350 u72 72)⟩,⟨Z1356,Z4614,Z1356,Z1356⟩,⟨(R Z2219 u108 108),Z5674,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),Z6853,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4100,(R (R Z7681 u24 24) u88 88),(R u80 Z603 80)⟩,⟨Z1509,(R Z5081 u78 78),Z1509,Z1509⟩,⟨Z2392,Z5851,Z2392,Z2392⟩,⟨Z3197,(R Z6966 u85 85),Z3197,Z3197⟩⟩,⟨⟨Z883,Z4264,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5193,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,Z6220,Z2594,Z2594⟩,⟨Z3337,Z7064,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7283,(R u65 Z127 65)⟩,⟨Z1114,Z4484,Z1114,Z1114⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5494,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2832,Z6730,Z2832,Z2832⟩⟩,⟨⟨Z472,Z3823,Z7563,Z472⟩,⟨(R u91 Z1385 91),Z4668,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2236,Z5754,Z2236,Z2236⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6882,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z676,(R Z4142 u78 78),Z7785,Z676⟩,⟨Z1531,(R Z5106 u78 78),Z1531,Z1531⟩,⟨Z2434,(R Z5977 u85 85),Z2434,Z2434⟩,⟨Z3233,Z6986,Z3233,Z3233⟩⟩,⟨⟨Z921,Z4312,Z921,Z921⟩,⟨Z1811,Z5310,Z1811,Z1811⟩,⟨Z2647,(R (R Z6356 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3392,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,Z7159,(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z4362,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5401,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2686 120),(R (R Z6473 u24 24) u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z191,Z3670,(R (R Z7340 u24 24) u88 88),Z191⟩,⟨(R (R Z1196 u85 85) u88 88),Z4536,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z5550,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),Z6777,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z510 u78 78),Z3876,(R (R (R Z7636 u24 24) u88 88) u108 108),(R Z510 u78 78)⟩,⟨(R u91 Z1423 91),Z4957,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z5787,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),Z6914,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4186 u78 78),Z7838,(R u80 Z751 80)⟩,⟨(R u27 Z1566 27),(R Z5150 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R (R Z6056 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3289 u56 56),Z7027,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,Z7186,(R u1 Z36 1)⟩,⟨Z1025,Z4400,Z1025,Z1025⟩,⟨(R u101 Z1897 101),Z5448,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2738 101),Z6497,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3750,Z7383,(R (R Z295 u72 72) u78 78)⟩,⟨Z1329,Z4580,Z1329,Z1329⟩,⟨(R Z2166 u108 108),Z5587,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z6818 u24 24) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4068,(R (R (R Z7669 u24 24) u88 88) u108 108),Z565⟩,⟨Z1496,(R Z5064 u78 78),Z1496,Z1496⟩,⟨Z2367,Z5816,Z2367,Z2367⟩,⟨Z3174,Z6948,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z813 80),Z4226,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1628 u24 24),(R Z5175 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2563,(R (R Z6122 u24 24) u88 88),Z2563,Z2563⟩,⟨(R u120 Z3308 120),Z7047,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7242,Z88⟩,⟨Z1066,Z4448,Z1066,Z1066⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5475,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2790 120),Z6713,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3789,(R (R Z7507 u24 24) u88 88),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1364 27),Z4626,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2224,Z5679,Z2224,Z2224⟩,⟨(R u121 Z2975 121),(R Z6864 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,Z4116,(R (R Z7685 u24 24) u88 88),Z618⟩,⟨Z1513,(R Z5086 u78 78),Z1513,Z1513⟩,⟨Z2406,Z5861,Z2406,Z2406⟩,⟨Z3201,(R Z6970 u85 85),Z3201,Z3201⟩⟩,⟨⟨Z896,Z4276,Z896,Z896⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5214,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2618,(R (R Z6245 u24 24) u88 88),Z2618,Z2618⟩,⟨Z3355,Z7084,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7289,Z141⟩,⟨Z1138,Z4492,Z1138,Z1138⟩,⟨(R u101 Z1996 101),Z5506,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2837 120),Z6748,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z481,Z3833,(R (R (R (R Z7571 u24 24) u85 85) u88 88) u108 108),Z481⟩,⟨(R u91 Z1390 91),Z4682,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6892,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z680,(R Z4150 u78 78),Z7793,Z680⟩,⟨Z1539,(R Z5113 u78 78),Z1539,Z1539⟩,⟨Z2441,(R (R Z5983 u24 24) u88 88),Z2441,Z2441⟩,⟨Z3258,Z7004,Z3258,Z3258⟩⟩,⟨⟨Z927,Z4320,Z927,Z927⟩,⟨Z1817,Z5321,Z1817,Z1817⟩,⟨Z2655,(R (R (R Z6404 u24 24) u85 85) u88 88),Z2655,Z2655⟩,⟨Z3412,(R (R Z7115 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7164,(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z4372,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z5409,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2691 120),(R (R Z6478 u24 24) u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3718,(R Z7346 u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1200 u85 85),Z4548,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,Z5566,Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R Z6799 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R (R Z7640 u24 24) u88 88),(R u27 Z522 27)⟩,⟨(R u91 Z1427 91),Z5013,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),Z5793,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R (R Z6920 u24 24) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4196,Z7846,(R u80 Z755 80)⟩,⟨(R u91 Z1580 91),(R Z5155 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z6088,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3295 120),Z7031,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R Z7208 u108 108),(R u1 Z40 1)⟩,⟨Z1035,Z4412,Z1035,Z1035⟩,⟨(R u101 Z1902 101),Z5462,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2760,Z6589,Z2760,Z2760⟩⟩,⟨⟨(R u8 Z305 8),Z3755,Z7387,(R u8 Z305 8)⟩,⟨Z1345,Z4588,Z1345,Z1345⟩,⟨Z2170,Z5609,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R (R Z6824 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z588 u16 16),Z4080,(R (R Z7673 u24 24) u88 88),(R Z588 u16 16)⟩,⟨Z1501,(R Z5070 u78 78),Z1501,Z1501⟩,⟨(R Z2379 u78 78),Z5821,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3183,Z6955,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4242,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5180 u78 78),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2582,Z6136,Z2582,Z2582⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R Z7272 u108 108),(R u1 Z103 1)⟩,⟨Z1100,Z4462,Z1100,Z1100⟩,⟨Z1958,Z5482,Z1958,Z1958⟩,⟨(R u120 Z2794 120),Z6720,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R (R Z7511 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u27 Z1377 27),Z4644,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2228,Z5716,Z2228,Z2228⟩,⟨(R u121 Z2979 121),Z6871,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z640,(R Z4124 u78 78),(R Z7712 u108 108),Z640⟩,⟨Z1517,(R Z5092 u78 78),Z1517,Z1517⟩,⟨Z2418,Z5890,Z2418,Z2418⟩,⟨Z3205,(R (R Z6976 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z906,Z4288,Z906,Z906⟩,⟨Z1765,Z5268,Z1765,Z1765⟩,⟨Z2630,Z6260,Z2630,Z2630⟩,⟨Z3373,Z7091,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R Z7313 u108 108),Z161⟩,⟨(R (R Z1142 u85 85) u88 88),Z4506,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z2000 101),Z5515,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2847,Z6755,Z2847,Z2847⟩⟩,⟨⟨Z485,Z3858,(R (R (R Z7575 u24 24) u85 85) u88 88),Z485⟩,⟨Z1394,Z4690,Z1394,Z1394⟩,⟨Z2244,Z5765,Z2244,Z2244⟩,⟨Z3074,Z6897,Z3074,Z3074⟩⟩,⟨⟨Z690,(R Z4158 u78 78),(R Z7820 u108 108),Z690⟩,⟨Z1548,(R Z5127 u78 78),Z1548,Z1548⟩,⟨(R (R Z2459 u16 16) u40 40),Z5996,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3263,Z7008,Z3263,Z3263⟩⟩,⟨⟨Z931,Z4328,Z931,Z931⟩,⟨(R u34 Z1822 34),Z5373,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2662,(R (R Z6449 u24 24) u88 88),Z2662,Z2662⟩,⟨Z3418,(R Z7121 u108 108),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z7143,(R u1 Z5 1)⟩,⟨Z936,Z4342,Z936,Z936⟩,⟨(R u34 Z1833 34),Z5382,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2673 u56 56),(R (R Z6460 u24 24) u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z181,Z3649,(R Z7326 u85 85),Z181⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5542,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6767 u24 24) u88 88),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z500,Z3863,(R (R Z7612 u85 85) u108 108),Z500⟩,⟨(R u27 Z1399 27),Z4722,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),Z5773,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,(R (R Z6905 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R Z697 u16 16),(R Z4168 u78 78),(R Z7826 u108 108),(R Z697 u16 16)⟩,⟨Z1553,(R Z5135 u78 78),Z1553,Z1553⟩,⟨(R u80 Z2465 80),Z6032,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3270,(R Z7020 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z7177,(R u65 Z29 65)⟩,⟨(R Z1011 u24 24),Z4384,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1890 101),Z5431,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),(R (R Z6485 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3729,Z7365,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4560,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 Z2132 34),Z5572,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2936 121),(R (R Z6811 u85 85) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4050 u78 78),(R (R Z7655 u24 24) u88 88),(R u91 Z548 91)⟩,⟨Z1455,Z5022,Z1455,Z1455⟩,⟨Z2342,Z5799,Z2342,Z2342⟩,⟨(R u121 Z3150 121),Z6927,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z761,Z4206,Z761,Z761⟩,⟨(R u91 Z1591 91),(R Z5162 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u34 Z2547 34),Z6103,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨(R u120 Z3301 120),Z7036,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3566,(R (R (R Z7231 u24 24) u88 88) u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1040 u88 88),Z4428,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5467,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R Z2776 u56 56),(R Z6637 u108 108),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3762,Z7394,(R Z347 u72 72)⟩,⟨Z1353,Z4600,Z1353,Z1353⟩,⟨Z2207,Z5667,Z2207,Z2207⟩,⟨(R u57 Z2952 57),(R Z6849 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z593,Z4094,(R (R Z7678 u24 24) u88 88),Z593⟩,⟨Z1506,(R Z5076 u78 78),Z1506,Z1506⟩,⟨Z2386,Z5845,Z2386,Z2386⟩,⟨Z3193,(R Z6962 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u65 Z866 65),Z4252,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1651 80),(R Z5190 u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2591 u98 98),(R (R Z6185 u24 24) u88 88),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3325,(R Z7061 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7280,(R u65 Z118 65)⟩,⟨Z1105,Z4476,Z1105,Z1105⟩,⟨(R u37 Z1973 37),Z5491,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2827 u56 56),Z6727,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z455,Z3818,(R Z7549 u108 108),Z455⟩,⟨(R u91 Z1382 91),Z4662,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2233,Z5751,Z2233,Z2233⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6878,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4134 u78 78),(R Z7778 u108 108),(R Z668 u78 78)⟩,⟨Z1527,(R Z5099 u78 78),Z1527,Z1527⟩,⟨Z2431,Z5965,Z2431,Z2431⟩,⟨Z3211,(R (R Z6981 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z913,Z4304,Z913,Z913⟩,⟨Z1799,Z5282,Z1799,Z1799⟩,⟨Z2644,Z6280,Z2644,Z2644⟩,⟨Z3382,(R Z7106 u85 85),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R Z7154 u108 108),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z4352,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 Z1851 104),Z5390,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2680 120),(R (R Z6469 u24 24) u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z188 u72 72),Z3665,(R (R Z7337 u24 24) u88 88),(R Z188 u72 72)⟩,⟨Z1193,Z4530,Z1193,Z1193⟩,⟨(R Z2086 u33 33),Z5546,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6774,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3873,(R Z7627 u85 85),(R Z507 u78 78)⟩,⟨(R u27 Z1404 27),Z4730,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z5780,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,Z6911,Z3105,Z3105⟩⟩,⟨⟨(R Z745 u16 16),(R Z4180 u78 78),(R Z7830 u108 108),(R Z745 u16 16)⟩,⟨(R u27 Z1560 27),(R Z5139 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z6053 u24 24) u88 88),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3277,Z7024,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,Z7183,(R u65 Z33 65)⟩,⟨(R Z1015 u24 24),Z4394,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1894 101),Z5443,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),(R (R Z6490 u24 24) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z261 8),Z3746,(R Z7379 u108 108),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4568,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2162,Z5578,Z2162,Z2162⟩,⟨(R u121 Z2940 121),(R Z6815 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4060,(R (R Z7659 u24 24) u88 88),(R u91 Z557 91)⟩,⟨Z1483,Z5039,Z1483,Z1483⟩,⟨Z2351,Z5804,Z2351,Z2351⟩,⟨Z3170,Z6931,Z3170,Z3170⟩⟩,⟨⟨Z776,Z4216,Z776,Z776⟩,⟨(R u91 Z1598 91),(R Z5171 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u34 Z2557 34),Z6115,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨(R u120 Z3305 120),Z7042,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R (R Z7235 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1051,Z4442,Z1051,Z1051⟩,⟨(R u37 Z1915 37),Z5472,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2780 120),Z6660,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z352,Z3780,(R (R Z7503 u24 24) u88 88),Z352⟩,⟨Z1357,Z4616,Z1357,Z1357⟩,⟨(R Z2220 u108 108),Z5675,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2956 57),Z6854,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z605,Z4110,(R (R Z7682 u24 24) u88 88),Z605⟩,⟨Z1510,(R Z5082 u78 78),Z1510,Z1510⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3198,(R Z6967 u85 85),Z3198,Z3198⟩⟩,⟨⟨Z885,Z4266,Z885,Z885⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5199,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2597,Z6222,Z2597,Z2597⟩,⟨Z3339,Z7067,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7286,(R u65 Z129 65)⟩,⟨Z1115,Z4486,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5496,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2833 120),Z6731,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z475,Z3824,Z7565,Z475⟩,⟨(R u91 Z1387 91),Z4670,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2237,Z5755,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6883,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z677,(R Z4144 u78 78),Z7787,Z677⟩,⟨Z1533,(R Z5108 u78 78),Z1533,Z1533⟩,⟨Z2435,(R Z5980 u85 85),Z2435,Z2435⟩,⟨Z3234,Z6990,Z3234,Z3234⟩⟩,⟨⟨Z922,Z4314,Z922,Z922⟩,⟨Z1813,Z5315,Z1813,Z1813⟩,⟨Z2649,Z6368,Z2649,Z2649⟩,⟨Z3394,(R (R Z7112 u24 24) u88 88),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7161,(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z4364,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1873 37),Z5403,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2687,(R (R Z6474 u24 24) u88 88),Z2687,Z2687⟩⟩,⟨⟨(R Z192 u72 72),Z3697,(R (R Z7341 u24 24) u88 88),(R Z192 u72 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4542,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5552,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2918 57),Z6778,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z511 u78 78),Z3878,(R (R Z7637 u24 24) u88 88),(R Z511 u78 78)⟩,⟨(R u91 Z1424 91),Z4958,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),Z5788,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),Z6915,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4188 u78 78),Z7842,(R u80 Z752 80)⟩,⟨(R u27 Z1570 27),(R Z5151 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2499 57),Z6060,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u120 Z3292 120),Z7028,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,Z7187,(R u1 Z37 1)⟩,⟨Z1029,Z4402,Z1029,Z1029⟩,⟨(R u101 Z1898 101),Z5452,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),Z6512,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3752,Z7384,(R Z296 u72 72)⟩,⟨Z1330,Z4582,Z1330,Z1330⟩,⟨(R (R Z2167 u98 98) u108 108),Z5596,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z6820 u24 24) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z580,Z4072,(R (R (R Z7670 u24 24) u88 88) u108 108),Z580⟩,⟨(R Z1498 u85 85),(R Z5065 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2376,Z5817,Z2376,Z2376⟩,⟨Z3178,(R Z6952 u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u80 Z822 80),Z4228,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1629 u16 16),(R Z5176 u78 78),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2571,(R (R Z6123 u24 24) u88 88),Z2571,Z2571⟩,⟨Z3309,Z7048,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R Z7258 u108 108),(R u1 Z89 1)⟩,⟨Z1067,Z4452,Z1067,Z1067⟩,⟨(R u101 Z1939 101),Z5478,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2791 120),Z6715,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3792,(R (R Z7508 u24 24) u88 88),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1365 27),Z4628,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2225,Z5691,Z2225,Z2225⟩,⟨(R u121 Z2976 121),(R Z6865 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,Z4118,(R (R Z7686 u24 24) u88 88),Z621⟩,⟨Z1514,(R Z5089 u78 78),Z1514,Z1514⟩,⟨Z2407,Z5862,Z2407,Z2407⟩,⟨Z3202,(R (R Z6971 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z898,Z4280,Z898,Z898⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5215,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2619,(R (R Z6246 u24 24) u88 88),Z2619,Z2619⟩,⟨Z3357,Z7086,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3635,(R (R Z7308 u24 24) u88 88),(R u8 Z158 8)⟩,⟨Z1139,Z4496,Z1139,Z1139⟩,⟨(R u101 Z1997 101),Z5507,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2839 120),Z6750,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z482,Z3835,(R (R (R Z7572 u24 24) u85 85) u88 88),Z482⟩,⟨(R u91 Z1391 91),Z4684,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2241,Z5760,Z2241,Z2241⟩,⟨Z3052,(R Z6894 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z681,(R Z4152 u78 78),Z7794,Z681⟩,⟨Z1541,(R Z5115 u78 78),Z1541,Z1541⟩,⟨Z2447,(R (R Z5984 u24 24) u88 88),Z2447,Z2447⟩,⟨Z3259,Z7005,Z3259,Z3259⟩⟩,⟨⟨Z928,Z4322,Z928,Z928⟩,⟨Z1818,Z5354,Z1818,Z1818⟩,⟨Z2656,(R Z6413 u85 85),Z2656,Z2656⟩,⟨Z3413,(R (R Z7116 u24 24) u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7165,(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z4374,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z5415,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2692 120),(R (R Z6480 u24 24) u88 88),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3721,Z7347,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1254,Z4550,Z1254,Z1254⟩,⟨Z2117,Z5567,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z6800,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R (R Z7641 u24 24) u88 88),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z5014,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,Z5794,Z2325,Z2325⟩,⟨(R u121 Z3142 121),Z6921,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4198,Z7850,(R u80 Z757 80)⟩,⟨(R u91 Z1584 91),(R Z5156 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z6089,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3297,Z7032,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z7212,(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z4414,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1903 101),Z5463,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2762,Z6592,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z306 8),Z3756,Z7388,(R u8 Z306 8)⟩,⟨Z1347,Z4592,Z1347,Z1347⟩,⟨Z2175,Z5616,Z2175,Z2175⟩,⟨(R u57 Z2948 57),(R (R Z6825 u24 24) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z589,Z4082,(R (R Z7674 u24 24) u88 88),Z589⟩,⟨Z1502,(R Z5071 u78 78),Z1502,Z1502⟩,⟨(R Z2380 u78 78),Z5822,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3184,Z6956,Z3184,Z3184⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4244,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1635 80),(R Z5181 u78 78),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2585,Z6153,Z2585,Z2585⟩,⟨Z3319,Z7052,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z7274 u108 108),(R u1 Z104 1)⟩,⟨Z1101,Z4464,Z1101,Z1101⟩,⟨(R u37 Z1969 37),Z5485,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2804,Z6722,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R Z7532 u108 108),(R u65 Z437 65)⟩,⟨(R u91 Z1378 91),Z4648,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2229,Z5735,Z2229,Z2229⟩,⟨(R u121 Z2980 121),Z6872,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z642,(R Z4126 u78 78),Z7719,Z642⟩,⟨Z1518,(R Z5093 u78 78),Z1518,Z1518⟩,⟨Z2421,(R (R Z5906 u24 24) u88 88),Z2421,Z2421⟩,⟨Z3206,(R (R Z6977 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z908,Z4290,Z908,Z908⟩,⟨Z1773,Z5272,Z1773,Z1773⟩,⟨Z2632,(R Z6265 u108 108),Z2632,Z2632⟩,⟨Z3375,Z7092,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z165,Z3642,Z7314,Z165⟩,⟨(R (R Z1143 u85 85) u88 88),Z4508,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u104 Z2042 104),Z5516,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2852,(R Z6757 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z488,Z3859,(R (R (R Z7576 u24 24) u85 85) u88 88),Z488⟩,⟨(R u27 Z1395 27),Z4692,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2245,Z5767,Z2245,Z2245⟩,⟨Z3075,Z6898,Z3075,Z3075⟩⟩,⟨⟨Z691,(R Z4160 u78 78),(R Z7821 u108 108),Z691⟩,⟨(R Z1549 u78 78),(R Z5129 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z6001 u108 108),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3264,(R Z7016 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z932,Z4332,Z932,Z932⟩,⟨Z1826,Z5376,Z1826,Z1826⟩,⟨Z2663,(R (R Z6450 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3432,(R Z7138 u108 108),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3439,Z7144,(R u1 Z8 1)⟩,⟨(R u27 Z941 27),Z4344,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u34 Z1834 34),Z5383,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u120 Z2674 120),(R (R (R Z6465 u24 24) u88 88) u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z182,Z3651,(R (R Z7332 u24 24) u88 88),Z182⟩,⟨Z1164,Z4524,Z1164,Z1164⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5543,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6768,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z501,Z3864,(R (R Z7615 u85 85) u108 108),Z501⟩,⟨(R u27 Z1400 27),Z4724,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),Z5774,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3101 u108 108),Z6906,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z724,(R Z4170 u78 78),(R Z7827 u108 108),Z724⟩,⟨(R u27 Z1554 27),(R Z5136 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6036,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3271,(R Z7021 u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3508,Z7179,(R u65 Z30 65)⟩,⟨(R Z1012 u24 24),Z4386,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1891 101),Z5432,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2708 37),(R (R Z6486 u24 24) u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3742,Z7366,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4562,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u34 Z2135 34),Z5574,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2937 121),(R Z6812 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4052 u78 78),(R (R Z7656 u24 24) u88 88),(R u91 Z550 91)⟩,⟨Z1469,Z5026,Z1469,Z1469⟩,⟨Z2345,Z5800,Z2345,Z2345⟩,⟨Z3155,Z6928,Z3155,Z3155⟩⟩,⟨⟨Z764,Z4208,Z764,Z764⟩,⟨(R u91 Z1592 91),(R Z5163 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2551 34),Z6105,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3302,Z7037,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R (R Z7232 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),Z4432,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 (R u34 Z1912 34) 37),Z5468,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R Z2777 u56 56),(R Z6640 u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z3763,(R (R (R Z7489 u24 24) u85 85) u88 88),(R Z348 u72 72)⟩,⟨Z1354,Z4604,Z1354,Z1354⟩,⟨Z2214,Z5671,Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z6850,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4096,(R (R Z7679 u24 24) u88 88),(R u80 Z596 80)⟩,⟨Z1507,(R Z5078 u78 78),Z1507,Z1507⟩,⟨Z2388,Z5846,Z2388,Z2388⟩,⟨Z3194,(R (R Z6964 u85 85) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z872 65),Z4256,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1654 u88 88),(R Z5191 u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2592 u98 98),(R (R Z6188 u24 24) u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7281,(R u65 Z125 65)⟩,⟨Z1112,Z4478,Z1112,Z1112⟩,⟨(R u37 Z1974 37),Z5492,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2829 u56 56),Z6728,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z459,Z3820,Z7558,Z459⟩,⟨(R u91 Z1383 91),Z4664,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2234,Z5752,Z2234,Z2234⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6879,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4136 u78 78),(R Z7779 u108 108),(R Z669 u78 78)⟩,⟨Z1528,(R Z5100 u78 78),Z1528,Z1528⟩,⟨Z2432,Z5973,Z2432,Z2432⟩,⟨Z3219,Z6983,Z3219,Z3219⟩⟩,⟨⟨Z918,Z4306,Z918,Z918⟩,⟨Z1800,Z5283,Z1800,Z1800⟩,⟨Z2645,(R (R Z6353 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3384,(R (R Z7107 u24 24) u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3446,(R Z7157 u108 108),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z967 91),Z4358,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1854,Z5397,Z1854,Z1854⟩,⟨(R u120 Z2684 120),(R (R Z6470 u24 24) u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z189 u72 72),Z3666,(R (R Z7338 u24 24) u88 88),(R Z189 u72 72)⟩,⟨Z1194,Z4532,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z5548,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6775,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3874,(R Z7629 u85 85),(R Z508 u78 78)⟩,⟨(R u91 Z1421 91),Z4732,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z5782,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),Z6912,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4182 u78 78),Z7835,(R Z747 u16 16)⟩,⟨(R u27 Z1564 27),(R Z5142 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u80 Z2477 80),(R (R Z6054 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3280,Z7025,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3515,Z7184,(R u65 Z34 65)⟩,⟨Z1018,Z4396,Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z5444,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),(R (R Z6491 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z262 8),Z3747,(R Z7380 u108 108),(R u8 Z262 8)⟩,⟨Z1307,Z4572,Z1307,Z1307⟩,⟨(R (R Z2164 u98 98) u108 108),Z5579,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),(R Z6816 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4062,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u91 Z558 91)⟩,⟨(R Z1494 u85 85),(R Z5057 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2353,Z5805,Z2353,Z2353⟩,⟨Z3172,(R Z6946 u85 85),Z3172,Z3172⟩⟩,⟨⟨(R u80 Z809 80),Z4220,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,(R Z5172 u78 78),Z1606,Z1606⟩,⟨(R u34 Z2558 34),Z6116,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3306,Z7044,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R (R Z7236 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1063,Z4444,Z1063,Z1063⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5473,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2781 120),Z6680,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u8 Z354 8),Z3784,(R (R (R Z7505 u24 24) u88 88) u108 108),(R u8 Z354 8)⟩,⟨Z1358,Z4620,Z1358,Z1358⟩,⟨(R Z2221 u108 108),Z5677,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),Z6855,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4112,(R (R Z7683 u24 24) u88 88),(R u80 Z608 80)⟩,⟨Z1511,(R Z5083 u78 78),Z1511,Z1511⟩,⟨Z2403,Z5854,Z2403,Z2403⟩,⟨Z3199,(R Z6968 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z887,Z4272,Z887,Z887⟩,⟨(R u34 Z1726 34),Z5206,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2600,Z6224,Z2600,Z2600⟩,⟨Z3341,(R Z7082 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7287,(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z4488,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5497,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2834 120),(R (R Z6736 u24 24) u88 88),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z478,Z3825,(R (R (R Z7567 u24 24) u85 85) u88 88),Z478⟩,⟨(R u91 Z1388 91),Z4672,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2238,Z5756,Z2238,Z2238⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6885,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z678,(R Z4146 u78 78),Z7791,Z678⟩,⟨Z1535,(R Z5109 u78 78),Z1535,Z1535⟩,⟨Z2436,(R (R Z5981 u24 24) u88 88),Z2436,Z2436⟩,⟨Z3247,(R Z7002 u108 108),Z3247,Z3247⟩⟩,⟨⟨Z923,Z4316,Z923,Z923⟩,⟨Z1814,Z5317,Z1814,Z1814⟩,⟨Z2650,(R (R (R Z6401 u24 24) u85 85) u88 88),Z2650,Z2650⟩,⟨Z3395,(R (R Z7113 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7162,(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z4366,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1875 37),Z5405,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2688,(R (R Z6476 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R Z193 u72 72),Z3708,(R (R Z7342 u24 24) u88 88),(R Z193 u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4544,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z5556,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R Z6794 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,Z3879,(R (R Z7638 u24 24) u88 88),Z512⟩,⟨(R u91 Z1425 91),Z4960,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),Z5789,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z6916,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4192,Z7843,(R u80 Z753 80)⟩,⟨(R u27 Z1571 27),(R Z5152 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R Z6076 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3293,Z7029,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R (R Z7203 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1030,Z4404,Z1030,Z1030⟩,⟨(R u101 Z1899 101),Z5457,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2748 u85 85),(R Z6573 u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3753,Z7385,(R (R Z297 u72 72) u78 78)⟩,⟨Z1331,Z4584,Z1331,Z1331⟩,⟨(R Z2168 u98 98),Z5606,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2945 121),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z586 u16 16),Z4074,(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z586 u16 16)⟩,⟨(R Z1499 u85 85),(R Z5066 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u78 78),Z5818,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3180,Z6953,Z3180,Z3180⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),Z4230,(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5177 u78 78),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2574,(R (R Z6124 u24 24) u88 88),Z2574,Z2574⟩,⟨(R u120 Z3310 120),Z7049,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7259,(R u1 Z92 1)⟩,⟨Z1068,Z4458,Z1068,Z1068⟩,⟨(R u101 Z1940 101),Z5479,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2792 120),(R Z6718 u85 85),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z406,Z3794,(R (R Z7509 u24 24) u88 88),Z406⟩,⟨(R u27 Z1371 27),Z4632,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2226,Z5705,Z2226,Z2226⟩,⟨(R u121 Z2977 121),(R Z6867 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z630,Z4120,(R (R Z7687 u24 24) u88 88),Z630⟩,⟨Z1515,(R Z5090 u78 78),Z1515,Z1515⟩,⟨Z2414,Z5872,Z2414,Z2414⟩,⟨Z3203,(R (R Z6973 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z901,Z4284,Z901,Z901⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5221,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2626,(R (R Z6248 u24 24) u88 88),Z2626,Z2626⟩,⟨Z3359,(R Z7088 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3637,Z7309,(R u8 Z159 8)⟩,⟨Z1140,Z4502,Z1140,Z1140⟩,⟨(R u101 Z1998 101),Z5508,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2840 120),(R (R Z6752 u24 24) u88 88),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z483,Z3841,(R (R (R Z7573 u24 24) u85 85) u88 88),Z483⟩,⟨(R u91 Z1392 91),Z4686,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2242,Z5761,Z2242,Z2242⟩,⟨Z3069,Z6895,Z3069,Z3069⟩⟩,⟨⟨Z688,(R Z4154 u78 78),(R Z7818 u108 108),Z688⟩,⟨Z1544,(R Z5116 u78 78),Z1544,Z1544⟩,⟨(R (R Z2457 u16 16) u40 40),Z5985,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3260,Z7006,Z3260,Z3260⟩⟩,⟨⟨Z929,Z4324,Z929,Z929⟩,⟨(R u34 Z1820 34),Z5361,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2657,(R Z6428 u85 85),Z2657,Z2657⟩,⟨Z3415,(R (R Z7117 u24 24) u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,Z7167,(R u65 Z26 65)⟩,⟨Z985,Z4376,Z985,Z985⟩,⟨(R u37 Z1885 37),Z5421,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2693,(R (R Z6481 u24 24) u88 88),Z2693,Z2693⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3722,Z7350,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4552,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u34 Z2119 34),Z5569,(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨(R u121 Z2933 121),Z6804,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3885,(R (R Z7642 u24 24) u88 88),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),Z5018,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,Z5795,Z2329,Z2329⟩,⟨(R u121 Z3143 121),Z6923,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4200,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1585 91),(R Z5158 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6091,Z2537,Z2537⟩,⟨(R u120 Z3298 120),Z7033,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3539,(R (R (R Z7215 u24 24) u85 85) u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1037 u88 88),Z4416,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1904 101),Z5464,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2771,(R Z6629 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z308 8),Z3757,Z7389,(R u8 Z308 8)⟩,⟨Z1350,Z4594,Z1350,Z1350⟩,⟨Z2193,Z5617,Z2193,Z2193⟩,⟨(R u57 Z2949 57),(R (R Z6826 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z590 u16 16),Z4084,(R (R Z7675 u24 24) u88 88),(R Z590 u16 16)⟩,⟨Z1503,(R Z5072 u78 78),Z1503,Z1503⟩,⟨(R Z2381 u78 78),Z5831,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3187,Z6957,Z3187,Z3187⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),Z4246,(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨(R u80 Z1642 80),(R Z5182 u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2588 u98 98),Z6155,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3321,(R (R Z7056 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7275 u108 108),(R u65 Z115 65)⟩,⟨Z1102,Z4468,Z1102,Z1102⟩,⟨(R u37 Z1970 37),Z5487,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,(R Z6724 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3813,Z7534,(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),Z4650,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2230,Z5736,Z2230,Z2230⟩,⟨(R u121 Z2981 121),Z6874,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z643,(R Z4128 u78 78),Z7720,Z643⟩,⟨Z1519,(R Z5095 u78 78),Z1519,Z1519⟩,⟨Z2427,Z5942,Z2427,Z2427⟩,⟨Z3207,(R (R Z6978 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z909,Z4292,Z909,Z909⟩,⟨(R Z1786 u33 33),Z5276,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2639,(R Z6268 u108 108),Z2639,Z2639⟩,⟨Z3376,(R (R (R Z7095 u24 24) u85 85) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z175,Z3644,Z7317,Z175⟩,⟨(R (R Z1144 u85 85) u88 88),Z4512,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5532,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨Z2858,Z6759,Z2858,Z2858⟩⟩,⟨⟨Z489,Z3860,(R (R (R Z7577 u24 24) u85 85) u88 88),Z489⟩,⟨(R u27 Z1396 27),Z4700,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2248,Z5769,Z2248,Z2248⟩,⟨Z3076,Z6900,Z3076,Z3076⟩⟩,⟨⟨(R Z692 u16 16),(R Z4162 u78 78),(R Z7822 u108 108),(R Z692 u16 16)⟩,⟨(R Z1550 u78 78),(R Z5131 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6009,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3265,(R Z7017 u108 108),Z3265,Z3265⟩⟩,⟨⟨Z933,Z4334,Z933,Z933⟩,⟨Z1827,Z5377,Z1827,Z1827⟩,⟨Z2667,(R (R Z6452 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3433,Z7139,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R Z7152 u108 108),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z4346,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1838,Z5384,Z1838,Z1838⟩,⟨(R u120 Z2678 120),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z183,Z3661,(R (R Z7334 u24 24) u88 88),Z183⟩,⟨(R Z1169 u24 24),Z4526,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5544,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6772 u108 108),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z505,Z3866,(R (R Z7617 u85 85) u108 108),Z505⟩,⟨(R u27 Z1401 27),Z4726,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z5776,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3102 u108 108),Z6908,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z737,(R Z4172 u78 78),(R Z7828 u108 108),Z737⟩,⟨(R u27 Z1558 27),(R Z5137 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u80 Z2471 80),Z6038,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3274,Z7022,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R Z7181 u108 108),(R u65 Z31 65)⟩,⟨Z1013,Z4388,Z1013,Z1013⟩,⟨(R u101 Z1892 101),Z5436,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2710 37),(R (R Z6488 u24 24) u88 88),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z247,Z3743,(R Z7377 u108 108),Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4564,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2140,Z5575,Z2140,Z2140⟩,⟨(R u121 Z2938 121),(R Z6813 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4056,(R (R Z7657 u24 24) u88 88),(R u91 Z554 91)⟩,⟨Z1470,Z5029,Z1470,Z1470⟩,⟨Z2348,Z5801,Z2348,Z2348⟩,⟨Z3158,Z6929,Z3158,Z3158⟩⟩,⟨⟨Z765,Z4210,Z765,Z765⟩,⟨(R u91 Z1596 91),(R Z5164 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u34 Z2553 34),Z6107,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3303,Z7039,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R (R Z7233 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1044,Z4436,Z1044,Z1044⟩,⟨(R u37 Z1913 37),Z5470,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2778,(R Z6641 u108 108),Z2778,Z2778⟩⟩,⟨⟨(R Z349 u72 72),Z3764,(R Z7490 u85 85),(R Z349 u72 72)⟩,⟨Z1355,Z4612,Z1355,Z1355⟩,⟨(R Z2217 u108 108),Z5673,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2954 57),Z6852,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4098,(R (R Z7680 u24 24) u88 88),(R u80 Z602 80)⟩,⟨Z1508,(R Z5079 u78 78),Z1508,Z1508⟩,⟨Z2389,Z5850,Z2389,Z2389⟩,⟨Z3196,(R Z6965 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R Z878 u85 85),Z4260,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5192 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2593 u98 98),(R Z6208 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3327,Z7063,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7282,(R u65 Z126 65)⟩,⟨Z1113,Z4480,Z1113,Z1113⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5493,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2830 u56 56),Z6729,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z471,Z3821,Z7560,Z471⟩,⟨(R u91 Z1384 91),Z4666,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2235,Z5753,Z2235,Z2235⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6881,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,(R Z4140 u78 78),Z7783,Z670⟩,⟨Z1530,(R Z5101 u78 78),Z1530,Z1530⟩,⟨Z2433,Z5974,Z2433,Z2433⟩,⟨Z3232,(R Z6985 u108 108),Z3232,Z3232⟩⟩,⟨⟨Z920,Z4308,Z920,Z920⟩,⟨Z1801,Z5296,Z1801,Z1801⟩,⟨Z2646,(R (R Z6354 u24 24) u88 88),Z2646,Z2646⟩,⟨Z3390,(R (R Z7109 u24 24) u88 88),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,Z7158,(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z4360,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1863 104),Z5400,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2685 120),(R (R Z6472 u24 24) u88 88),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R Z190 u72 72),Z3668,(R (R Z7339 u24 24) u88 88),(R Z190 u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4534,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5549,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z6776,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z509,Z3875,(R (R Z7634 u24 24) u88 88),Z509⟩,⟨(R u91 Z1422 91),Z4946,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z5786,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z6913,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4184 u78 78),Z7836,(R Z749 u16 16)⟩,⟨(R u27 Z1565 27),(R Z5148 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R Z6055 u24 24) u88 88),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3283,Z7026,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z7185,Z35⟩,⟨Z1019,Z4398,Z1019,Z1019⟩,⟨(R u101 Z1896 101),Z5445,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),(R (R Z6492 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z272,Z3749,(R Z7382 u108 108),Z272⟩,⟨Z1324,Z4578,Z1324,Z1324⟩,⟨(R (R Z2165 u98 98) u108 108),Z5580,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2942 121),(R Z6817 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,Z4064,(R (R (R Z7668 u24 24) u88 88) u108 108),Z560⟩,⟨(R Z1495 u85 85),(R Z5061 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2354,Z5814,Z2354,Z2354⟩,⟨Z3173,(R (R Z6947 u24 24) u88 88),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z810 80),Z4224,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5173 u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u34 Z2560 34),(R (R Z6121 u24 24) u88 88),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨(R u120 Z3307 120),(R Z7046 u108 108),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R (R Z7237 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1065,Z4446,Z1065,Z1065⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5474,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2783 120),Z6692,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3786,(R (R Z7506 u24 24) u88 88),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1363 27),Z4624,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2222,Z5678,Z2222,Z2222⟩,⟨(R u121 Z2974 121),(R Z6863 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4114,(R (R Z7684 u24 24) u88 88),(R Z615 u108 108)⟩,⟨Z1512,(R Z5085 u78 78),Z1512,Z1512⟩,⟨Z2404,Z5860,Z2404,Z2404⟩,⟨Z3200,(R Z6969 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z894,Z4274,Z894,Z894⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5212,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2616,Z6240,Z2616,Z2616⟩,⟨Z3352,(R (R Z7083 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7288,Z139⟩,⟨(R Z1121 u24 24),Z4490,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u101 Z1995 101),Z5498,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2836 120),(R Z6741 u108 108),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z480,Z3830,(R (R (R Z7569 u24 24) u85 85) u88 88),Z480⟩,⟨(R u91 Z1389 91),Z4676,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2239,Z5758,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6889 u24 24) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,(R Z4148 u78 78),Z7792,Z679⟩,⟨Z1537,(R Z5112 u78 78),Z1537,Z1537⟩,⟨Z2438,(R (R Z5982 u24 24) u88 88),Z2438,Z2438⟩,⟨Z3257,Z7003,Z3257,Z3257⟩⟩,⟨⟨Z924,Z4318,Z924,Z924⟩,⟨Z1815,Z5320,Z1815,Z1815⟩,⟨Z2651,(R (R (R Z6402 u24 24) u85 85) u88 88),Z2651,Z2651⟩,⟨Z3399,(R (R Z7114 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7163,(R u65 Z23 65)⟩,⟨(R u91 Z979 91),Z4368,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1876 37),Z5407,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2690 120),(R (R Z6477 u24 24) u88 88),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z194,Z3716,Z7344,Z194⟩,⟨(R Z1199 u88 88),Z4546,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2109 121),Z5558,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),Z6797,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R (R Z7639 u24 24) u88 88),(R u27 Z518 27)⟩,⟨(R u91 Z1426 91),Z4963,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),Z5790,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),(R Z6919 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4194,Z7844,(R u80 Z754 80)⟩,⟨(R u27 Z1572 27),(R Z5154 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),Z6080,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3294,Z7030,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3525,Z7204,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1031,Z4410,Z1031,Z1031⟩,⟨(R u101 Z1901 101),Z5461,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z6585,Z2753,Z2753⟩⟩,⟨⟨Z300,Z3754,Z7386,Z300⟩,⟨Z1344,Z4586,Z1344,Z1344⟩,⟨(R (R Z2169 u98 98) u108 108),Z5608,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2946,(R (R Z6823 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),Z4076,(R (R (R Z7672 u24 24) u88 88) u108 108),(R Z587 u16 16)⟩,⟨Z1500,(R Z5067 u78 78),Z1500,Z1500⟩,⟨(R Z2378 u78 78),Z5820,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3181,Z6954,Z3181,Z3181⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z4232,(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5178 u78 78),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2580,Z6134,Z2580,Z2580⟩,⟨Z3313,Z7050,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z7261,(R u1 Z101 1)⟩,⟨Z1095,Z4460,Z1095,Z1095⟩,⟨(R u101 Z1941 101),Z5481,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2793 120),(R (R Z6719 u24 24) u88 88),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3799,(R (R Z7510 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R u27 Z1372 27),Z4640,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2227,Z5708,Z2227,Z2227⟩,⟨(R u121 Z2978 121),Z6870,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z639,(R Z4122 u78 78),Z7699,Z639⟩,⟨Z1516,(R Z5091 u78 78),Z1516,Z1516⟩,⟨Z2415,Z5874,Z2415,Z2415⟩,⟨Z3204,(R (R (R Z6975 u24 24) u88 88) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z904,Z4286,Z904,Z904⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5249,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2627,Z6252,Z2627,Z2627⟩,⟨Z3372,Z7090,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3639,Z7311,(R u8 Z160 8)⟩,⟨Z1141,Z4504,Z1141,Z1141⟩,⟨(R u101 Z1999 101),Z5511,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2841 120),Z6753,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z484,Z3854,(R (R (R Z7574 u24 24) u85 85) u88 88),Z484⟩,⟨(R u91 Z1393 91),Z4688,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2243,Z5763,Z2243,Z2243⟩,⟨Z3073,Z6896,Z3073,Z3073⟩⟩,⟨⟨Z689,(R Z4156 u78 78),(R Z7819 u108 108),Z689⟩,⟨(R Z1547 u78 78),(R Z5118 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2458 u16 16),Z5993,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3262,Z7007,Z3262,Z3262⟩⟩,⟨⟨Z930,Z4326,Z930,Z930⟩,⟨(R u34 Z1821 34),Z5367,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2661,(R Z6432 u85 85),Z2661,Z2661⟩,⟨Z3417,Z7119,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7172,(R u65 Z27 65)⟩,⟨Z989,Z4378,Z989,Z989⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5426,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨Z2697,(R (R Z6482 u24 24) u88 88),Z2697,Z2697⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3726,Z7351,(R u37 (R u1 Z213 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4554,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u34 Z2128 34),Z5570,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u121 Z2934 121),Z6805,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z5020,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2339,Z5796,Z2339,Z2339⟩,⟨(R u121 Z3144 121),(R Z6925 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4202,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1586 91),(R Z5159 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6092,Z2541,Z2541⟩,⟨(R u120 Z3299 120),Z7034,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R (R Z7227 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z4420,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1905,Z5465,Z1905,Z1905⟩,⟨(R Z2774 u56 56),(R Z6632 u108 108),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u8 Z309 8),Z3758,Z7390,(R u8 Z309 8)⟩,⟨Z1351,Z4596,Z1351,Z1351⟩,⟨Z2194,Z5618,Z2194,Z2194⟩,⟨(R u57 Z2950 57),(R (R Z6827 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z591 u16 16),Z4088,(R (R Z7676 u24 24) u88 88),(R Z591 u16 16)⟩,⟨Z1504,(R Z5073 u78 78),Z1504,Z1504⟩,⟨Z2382,Z5840,Z2382,Z2382⟩,⟨Z3188,Z6958,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z836 1),Z4248,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u80 Z1644 80),(R Z5184 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2589,Z6178,Z2589,Z2589⟩,⟨Z3322,Z7057,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R Z7277 u108 108),(R u65 Z116 65)⟩,⟨Z1103,Z4470,Z1103,Z1103⟩,⟨(R u37 Z1971 37),Z5488,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2819,Z6725,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z443 65),Z3816,(R Z7546 u108 108),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z4652,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2231,Z5737,Z2231,Z2231⟩,⟨(R u121 Z2982 121),Z6875,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4130 u78 78),Z7727,(R Z665 u78 78)⟩,⟨Z1520,(R Z5096 u78 78),Z1520,Z1520⟩,⟨Z2429,Z5956,Z2429,Z2429⟩,⟨Z3208,(R (R Z6979 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z910,Z4296,Z910,Z910⟩,⟨(R Z1787 u33 33),Z5277,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2641,Z6272,Z2641,Z2641⟩,⟨Z3378,(R Z7096 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z176,Z3645,(R (R (R Z7320 u24 24) u85 85) u88 88),Z176⟩,⟨(R (R Z1145 u85 85) u88 88),Z4514,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5536,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 Z2886 120),Z6760,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z495,Z3861,(R Z7582 u85 85),Z495⟩,⟨(R u27 Z1397 27),Z4704,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2249,Z5771,Z2249,Z2249⟩,⟨Z3077,Z6901,Z3077,Z3077⟩⟩,⟨⟨(R Z694 u16 16),(R Z4164 u78 78),(R Z7823 u108 108),(R Z694 u16 16)⟩,⟨(R Z1551 u78 78),(R Z5132 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u104 Z2463 104),Z6012,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3267,(R Z7018 u108 108),Z3267,Z3267⟩⟩,⟨⟨Z934,Z4336,Z934,Z934⟩,⟨Z1828,Z5379,Z1828,Z1828⟩,⟨(R Z2668 u56 56),(R (R Z6457 u24 24) u88 88),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3434,Z7140,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36209 ok36209)
