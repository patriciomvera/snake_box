import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s20544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999922052169780) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 8412679184486756958292) (lf 7315365933) (lf 7315365933)) (node (lf 66526426865737) (lf 8117306064141126238228) (lf 66526426865737) (lf 66526426865737)) (lf 9445881521099734106334)) (node (node (lf 1409156) (lf 9150485864056349065240) (lf 1409156) (lf 1409156)) (node (lf 4362543129) (lf 103366105989162) (lf 4362543129) (lf 4362543129)) (node (lf 9371950412022486253726) (lf 8191201130125690634266) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309861)) (node (node (lf 50031738724379) (lf 9150620974244193681436) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 9445426594857286320136) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 1153011673151111204) (lf 1941613) (lf 1941613)) (lf 3162463)) (node (node (lf 1351717) (lf 8264979109117012951084) (lf 1351717) (lf 1351717)) (node (lf 761933) (lf 6936669404126758780942) (lf 761933) (lf 761933)) (node (lf 16443547829) (lf 990900776652734534) (lf 16443547829) (lf 16443547829)) (lf 878296495806578716))) (node (node (node (lf 1597587) (lf 1008913531800387648) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 9298276029010826690656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853147) (lf 846758100785922068) (lf 14832853147) (lf 14832853147)) (lf 17249067261)) (node (node (lf 10403094675) (lf 6346436651858344083484) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 1153030368271532102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843421) (lf 1153006175592841242) (lf 1843421) (lf 1843421)) (lf 3506485)) (node (node (lf 1279072875734867988) (lf 6641602578033813061672) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 17248559293) (lf 1071931485487185928) (lf 17248559293) (lf 17248559293)) (node (lf 1957999) (lf 122052099637290) (lf 1957999) (lf 1957999)) (lf 3244397)) (node (node (lf 125906229469349) (lf 7822284274044454305838) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165199) (lf 846754799298101262) (lf 13893165199) (lf 13893165199)) (node (lf 140754200477940) (lf 1062971565098647640) (lf 140754200477940) (lf 140754200477940)) (lf 954870333990141982))) (node (node (node (lf 1543577607) (lf 1035944475614822484) (lf 1543577607) (lf 1543577607)) (node (lf 1466515) (lf 98415820488718) (lf 1466515) (lf 1466515)) (node (lf 105181121517887267174711324) (lf 8191345242015231868948) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3547567)) (node (node (lf 117110136316053) (lf 7822203199355556839452) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738221977629) (lf 1153051258992459884) (lf 35738221977629) (lf 35738221977629)) (node (lf 134156258156708) (lf 990882084149346340) (lf 134156258156708) (lf 134156258156708)) (lf 3375425)) (node (node (lf 10551960982613777399822) (lf 9297996775047603634216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736546106405347334) (lf 990866690986934280) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2023669) (lf 8117459208518689669180) (lf 2023669) (lf 2023669)) (lf 3424633)) (node (node (lf 11342766215) (lf 9298023806540972556346) (lf 11342766215) (lf 11342766215)) (node (lf 51133264076821) (lf 8117459183229922230286) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846250171) (lf 1062971565098729566) (lf 16846250171) (lf 16846250171)) (lf 1008913530189774888))) (node (node (node (lf 4899020807) (lf 1117018065000661092) (lf 4899020807) (lf 4899020807)) (node (lf 1515671) (lf 1153019920830693396) (lf 1515671) (lf 1515671)) (node (lf 69825364418639) (lf 7305649328194964455450) (lf 69825364418639) (lf 69825364418639)) (lf 3522841)) (node (node (lf 10671546503) (lf 8486403079600620503068) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472877) (lf 666607517547266056) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500754985) (lf 990882084149723172) (lf 66527500754985) (lf 66527500754985)) (lf 3162443)) (node (node (lf 15100797085) (lf 8486529186987256873000) (lf 15100797085) (lf 15100797085)) (node (lf 13490503816) (lf 8781713103371979554824) (lf 13490503816) (lf 13490503816)) (node (lf 8121131109) (lf 9445723861019995635772) (lf 8121131109) (lf 8121131109)) (lf 3539327)) (node (node (lf 92919873962120) (lf 7822320312737077985344) (lf 92919873962120) (lf 92919873962120)) (node (lf 1108003719927611542) (lf 9445732842930482954254) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664527069) (lf 878304193596047406)))) (node (node (node (node (lf 155655) (lf 900827140340645946) (lf 155655) (lf 155655)) (node (lf 15906349229) (lf 9298167936022699835476) (lf 15906349229) (lf 15906349229)) (node (lf 53332287234073) (lf 846758097832984596) (lf 53332287234073) (lf 53332287234073)) (lf 9408965512754617893054)) (node (node (lf 2080497671) (lf 9150539907251877609496) (lf 2080497671) (lf 2080497671)) (node (lf 8120639513) (lf 129754385449002) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329689) (lf 9445579727140221845530) (lf 70925010329689) (lf 70925010329689)) (lf 3162411)) (node (node (lf 85232590957989897410068490) (lf 6862945487022662680606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 8117306057544056471560) (lf 12819325103) (lf 12819325103)) (node (lf 13429720636300764741676) (lf 990895278289027114) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3342687)) (node (node (lf 55528894308389) (lf 8265096202707324796972) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989319) (lf 693632414920163342) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 8781650087062056714310) (lf 974951) (lf 974951)) (lf 1008913529384468508))) (node (node (node (lf 1409359877) (lf 1135014321366990912) (lf 1409359877) (lf 1409359877)) (node (lf 4362461225) (lf 9372063007504822370404) (lf 4362461225) (lf 4362461225)) (node (lf 16846119067) (lf 891794095985967124) (lf 16846119067) (lf 16846119067)) (lf 17249050849)) (node (node (lf 29139004497941) (lf 7084306414808068325404) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 135804584968280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181492323) (lf 8781641055673546145818) (lf 7181492323) (lf 7181492323)) (lf 3424567)) (node (node (lf 14832345243) (lf 8486285992607378423848) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 8117414143935113560072) (lf 1728707) (lf 1728707)) (node (lf 17114718443) (lf 140746079010858) (lf 17114718443) (lf 17114718443)) (lf 3211631)) (node (node (lf 125906229436549) (lf 8486403089496225153070) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695945) (lf 78072305238030) (lf 1695945) (lf 1695945)) (node (lf 140754200477880) (lf 130849266532440) (lf 140754200477880) (lf 140754200477880)) (lf 1035935127282958366))) (node (node (node (lf 4764917767) (lf 1008923977362178134) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 990890333842407438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218653) (lf 9445723839029763080212) (lf 139103322218653) (lf 139103322218653)) (lf 3211535)) (node (node (lf 7822230220957885309074) (lf 9297942725255005323292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 95507501207548606221221916) (lf 6051171642093026263048) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 108203214782563847118798886) (lf 1153011673150603300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 12819095707) (lf 9371810772940340330536) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 1071931485487562760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007219) (lf 8781541995173441486908) (lf 2007219) (lf 2007219)) (lf 3539321)) (node (node (lf 11745419399) (lf 9150539925943575281722) (lf 11745419399) (lf 11745419399)) (node (lf 120960574963860) (lf 990869989521817614) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926889492573) (lf 1153051255569743976) (lf 70926889492573) (lf 70926889492573)) (lf 1135014319756378152))) (node (node (node (lf 110512261111943) (lf 1135033563021803622) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466519) (lf 1062947928685772826) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 738675008263716890) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277083)) (node (node (lf 10330428896601853558792) (lf 9150539909450900865052) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100905906333) (lf 8707529810309797806088) (lf 139100905906333) (lf 139100905906333)) (node (lf 57731139051561) (lf 1071946878650351652) (lf 57731139051561) (lf 57731139051561)) (lf 3293515)) (node (node (lf 12953297049) (lf 9371981909726180720680) (lf 12953297049) (lf 12953297049)) (node (lf 745551) (lf 666610812995141646) (lf 745551) (lf 745551)) (node (lf 8389566549) (lf 9445732868219250393148) (lf 8389566549) (lf 8389566549)) (lf 878304192119652376)) (node (node (lf 90068884478223274941366282) (lf 9298113881832055013440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106603593) (lf 8781713106670514438158) (lf 48934106603593) (lf 48934106603593)) (lf 9445872513900345131196) (lf 1008913530592428078)))) (node (node (node (node (lf 9518673074317735018500) (lf 1026927929907249210) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 7449468971) (lf 9298276022413756923988) (lf 7449468971) (lf 7449468971)) (node (lf 103971162662587912732344344) (lf 999880487445282836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 70927023841345)) (node (node (lf 81605370723245044522893318) (lf 6198817663272125448220) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16711622837) (lf 990895284127760444) (lf 16711622837) (lf 16711622837)) (node (lf 1585337444088922200) (lf 891797395594592282) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3309867)) (node (node (lf 981886983952629915) (lf 8264979101420431556638) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 8781388844198808289288) (lf 17114325167) (lf 17114325167)) (node (lf 15906726117) (lf 1153024867290284074) (lf 15906726117) (lf 15906726117)) (lf 3514795)) (node (node (lf 88255274414894044026257412) (lf 8264952088618760306734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6375989263) (lf 6936714440123032567822) (lf 6375989263) (lf 6375989263)) (node (lf 2023655) (lf 8781713137456840015942) (lf 2023655) (lf 2023655)) (lf 1135014318951071772))) (node (node (node (lf 172037) (lf 963880284506996808) (lf 172037) (lf 172037)) (node (lf 532521) (lf 98415417835528) (lf 532521) (lf 532521)) (node (lf 68725987057749) (lf 8707754996888236507156) (lf 68725987057749) (lf 68725987057749)) (lf 17248821441)) (node (node (lf 83418980840616371656237074) (lf 8412471988117571960860) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35738222026805) (lf 1062970470351863900) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930430971941) (lf 9445732849527552720922) (lf 59930430971941) (lf 59930430971941)) (lf 3440955)) (node (node (lf 1810589) (lf 7084360464600666636328) (lf 1810589) (lf 1810589)) (node (lf 1459212463857270788) (lf 8781496930589865377800) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 17114718415) (lf 1071977664975962154) (lf 17114718415) (lf 17114718415)) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 9298113871936450363438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12470404365078758055954) (lf 846754801177296910) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8523833403) (lf 999920070535397468) (lf 8523833403) (lf 8523833403)) (lf 878296496611885096))) (node (node (node (lf 11208302727) (lf 1135024766928781398) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 1153019920428040206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520860) (lf 9445732846229017837588) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227925)) (node (node (lf 2080579607) (lf 9297969746852769595420) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187757) (lf 8117206978352254140424) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720846502) (lf 8191201135623248773156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3260741)) (node (node (lf 12819095695) (lf 9150485872852442087464) (lf 12819095695) (lf 12819095695)) (node (lf 4899528713) (lf 8707854069482969071624) (lf 4899528713) (lf 4899528713)) (node (lf 2056403) (lf 103361073053756) (lf 2056403) (lf 2056403)) (lf 3391869)) (node (node (lf 2751766537) (lf 9150548933142830039098) (lf 2751766537) (lf 2751766537)) (node (lf 1761367) (lf 1071934784022446094) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700) (lf 963877534184423468))) (node (node (node (lf 900812293645844612) (lf 1144052856904466556) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1368215) (lf 891811143516471332) (lf 1368215) (lf 1368215)) (node (lf 122610245099679) (lf 846761396367867930) (lf 122610245099679) (lf 122610245099679)) (lf 3522845)) (node (node (lf 10330573028832560971784) (lf 9371909845535072895004) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 693629112224530440) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 8781641061171104284708) (lf 1925227) (lf 1925227)) (lf 3490135)) (node (node (lf 105563720745112) (lf 7379481350381815316524) (lf 105563720745112) (lf 105563720745112)) (node (lf 12175328519692063703050) (lf 8117234003248553295886) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 16980582645) (lf 8781713131959281877052) (lf 16980582645) (lf 16980582645)) (lf 963877532842246168)) (node (node (lf 3020251173) (lf 9298113886230101524552) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769431) (lf 8117261028144852451348) (lf 66526963769431) (lf 66526963769431)) (lf 9445872510601273245884) (lf 1135014320159031342)))) (node (node (node (node (lf 1597573) (lf 1144021520219095098) (lf 1597573) (lf 1597573)) (node (lf 104465350049934) (lf 9150612004428334268512) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376087579) (lf 1153002877057581076) (lf 6376087579) (lf 6376087579)) (lf 70926889590881)) (node (node (lf 113261375897743) (lf 8264852999531353325596) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416524441) (lf 990900781685899334) (lf 12416524441) (lf 12416524441)) (node (lf 15101321437) (lf 999883785980543002) (lf 15101321437) (lf 15101321437)) (lf 3375413)) (node (node (lf 51129237069845) (lf 9298113863140357341214) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601592) (lf 990866690986557448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676909) (lf 108858631045162) (lf 15906676909) (lf 15906676909)) (lf 3539303)) (node (node (lf 125906229436579) (lf 8264979110216524578862) (lf 125906229436579) (lf 125906229436579)) (node (lf 1958095) (lf 738668411193950222) (lf 1958095) (lf 1958095)) (node (lf 113643749955258445950943320) (lf 1062970465587003480) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 878297595452440606))) (node (node (node (lf 11074084997) (lf 1135017070347386952) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 1062947927477813256) (lf 417827) (lf 417827)) (node (lf 105181121531399715726983244) (lf 81370840498196) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3260675)) (node (node (lf 99516071190675) (lf 7822194192156302082076) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860085) (lf 130853897093224) (lf 68723570860085) (lf 68723570860085)) (node (lf 134156258156770) (lf 8781713113267584204826) (lf 134156258156770) (lf 134156258156770)) (lf 3244349)) (node (node (lf 14832607389) (lf 7084387486198430908456) (lf 14832607389) (lf 14832607389)) (node (lf 1630279) (lf 891787499989942280) (lf 1630279) (lf 1630279)) (node (lf 2105583) (lf 1153043558988234794) (lf 2105583) (lf 2105583)) (lf 3539315)) (node (node (lf 6912548903) (lf 9298185929530488422446) (lf 6912548903) (lf 6912548903)) (node (lf 14698569875) (lf 8707709957593427836942) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 1062970465587101788) (lf 16980598971) (lf 16980598971)) (lf 878307491728326696))) (node (node (node (lf 13355835527) (lf 1117015865977405536) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123072213014) (lf 990890334245060628) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 8781713109969049321492) (lf 69825498701911) (lf 69825498701911)) (lf 3375385)) (node (node (lf 10268893319) (lf 9150422815860589019164) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 5682263782215928414216) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500755045) (lf 891802892078989348) (lf 66527500755045) (lf 66527500755045)) (lf 3211591)) (node (node (lf 122606218043535) (lf 8412724196293774934056) (lf 122606218043535) (lf 122606218043535)) (node (lf 5973286921) (lf 8781650052977196253192) (lf 5973286921) (lf 5973286921)) (node (lf 1728691) (lf 8191345264005464424508) (lf 1728691) (lf 1728691)) (lf 3359103)) (node (node (lf 89464347826474012186542088) (lf 9298167921729048674362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 103367511432038939215052822) (lf 8781641049076476379150) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067049149) (lf 1116999921515298860))) (node (node (node (lf 221195) (lf 9150395792063801491480) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 135800692736036) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 1062934181702877210) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490079)) (node (node (lf 12416393353) (lf 9298167905236374257692) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 8191047997842755108872) (lf 8523341883) (lf 8523341883)) (node (lf 16040960235) (lf 8781650068370359042084) (lf 16040960235) (lf 16040960235)) (lf 3244381)) (node (node (lf 123158188490904) (lf 6862999537914772619308) (lf 123158188490904) (lf 123158188490904)) (node (lf 1794243) (lf 8781316789903305113614) (lf 1794243) (lf 1794243)) (node (lf 16980549861) (lf 108858631192646) (lf 16980549861) (lf 16980549861)) (lf 1135014318682636312)) (node (node (lf 59926403964965) (lf 8486529204579442917448) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526426882073) (lf 8781343814799604269076) (lf 66526426882073) (lf 66526426882073)) (lf 115457138711704186634616894) (lf 954870335466537012))))) (node (node (node (node (node (lf 155653) (lf 1135014320561684532) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 9150548947436481200212) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972287513) (lf 738671709728833556) (lf 48933972287513) (lf 48933972287513)) (lf 9445881521099734106302)) (node (node (lf 1409180) (lf 7896161310237346398232) (lf 1409180) (lf 1409180)) (node (lf 8120705081) (lf 108863664209962) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 846761399320805402) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 85232590831888008332066826) (lf 9298275991627431346204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 738665108498317320) (lf 12953575599) (lf 12953575599)) (node (lf 68726792478821) (lf 9445795905419894161444) (lf 68726792478821) (lf 68726792478821)) (lf 3211615)) (node (node (lf 55528088969251) (lf 9150422824656682041388) (lf 55528088969251) (lf 55528088969251)) (node (lf 893005) (lf 7305604285601620901902) (lf 893005) (lf 893005)) (node (lf 16443416757) (lf 8707854103567829532742) (lf 16443416757) (lf 16443416757)) (lf 878297595318222876))) (node (node (node (lf 1597603) (lf 1026927930309902400) (lf 1597603) (lf 1597603)) (node (lf 1071961176664227982) (lf 9372063005305799114848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070931) (lf 8707709960891962720276) (lf 14967070931) (lf 14967070931)) (lf 17249067257)) (node (node (lf 10403111059) (lf 6420223628153316507676) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 120952453791795) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 8191345245313766752282) (lf 17248821469) (lf 17248821469)) (lf 3522869)) (node (node (lf 1286299) (lf 8412490009113151242280) (lf 1286299) (lf 1286299)) (node (lf 17248559289) (lf 1152996279987814408) (lf 17248559289) (lf 17248559289)) (node (lf 69826438291503) (lf 6980042794) (lf 69826438291503) (lf 69826438291503)) (lf 3260781)) (node (node (lf 99517413499013) (lf 8412580084404233699374) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040845519) (lf 78071231496206) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 1071978764487606360) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 963877533244899358))) (node (node (node (lf 2617319431) (lf 1117009268907638868) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 846775145766289422) (lf 31339638464533) (lf 31339638464533)) (node (lf 105181121531399715324264476) (lf 990873288862040084) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 3383707)) (node (node (lf 117110136348821) (lf 8264925057125391384604) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723839311925) (lf 1153052358504087662) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 999889283538305060) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 10551960982613777367054) (lf 9371783751342576058408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486466157489772093634) (lf 999873890375893000) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056437) (lf 8191246184813662093372) (lf 2056437) (lf 2056437)) (lf 3449251)) (node (node (lf 15503532199) (lf 8265096210403906191418) (lf 15503532199) (lf 15503532199)) (node (lf 5973385237) (lf 8191246159524894654478) (lf 5973385237) (lf 5973385237)) (node (lf 16846119099) (lf 1071978764487688286) (lf 16846119099) (lf 16846119099)) (lf 1026927928699289640))) (node (node (node (lf 2751668233) (lf 1135032463510175844) (lf 2751668233) (lf 2751668233)) (node (lf 2023609) (lf 846775146571595802) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 738675007189975066) (lf 69825364418591) (lf 69825364418591)) (lf 3162395)) (node (node (lf 14429708439) (lf 9150485866255372320796) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472861) (lf 8117233999950018412552) (lf 139101174472861) (lf 139101174472861)) (node (lf 57731273269289) (lf 999889283538681892) (lf 57731273269289) (lf 57731273269289)) (lf 3195211)) (node (node (lf 12953313433) (lf 9150611973642008690728) (lf 12953313433) (lf 12953313433)) (node (lf 647245) (lf 9445795890026731372552) (lf 647245) (lf 647245)) (node (lf 8121131093) (lf 999902478349353020) (lf 8121131093) (lf 8121131093)) (lf 878287699444989976)) (node (node (lf 101166412513416) (lf 8412616123096857378880) (lf 101166412513416) (lf 101166412513416)) (node (lf 1108007568553853078) (lf 1062927584633618446) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664395965) (lf 878307492130979886)))) (node (node (node (node (lf 286727) (lf 954870335869190202) (lf 286727) (lf 286727)) (node (lf 129754989961380) (lf 9298185950421209350228) (lf 129754989961380) (lf 129754989961380)) (node (lf 66526963769369) (lf 891794094777778196) (lf 66526963769369) (lf 66526963769369)) (lf 2105473)) (node (node (lf 3154370575) (lf 8265105198911463276568) (lf 3154370575) (lf 3154370575)) (node (lf 12953526453) (lf 130853897093162) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313305) (lf 891797394520850458) (lf 70925010313305) (lf 70925010313305)) (lf 3195179)) (node (node (lf 102815008792731) (lf 7822176178857304195102) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 8191093033839028895752) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845393964) (lf 999902477677985834) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3375457)) (node (node (lf 55528894341157) (lf 8412670155297269645356) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731143) (lf 8707556835206096961550) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 9445732873716808532038) (lf 974935) (lf 974935)) (lf 1026927927893983260))) (node (node (node (lf 2483101701) (lf 1144021520621748288) (lf 2483101701) (lf 2483101701)) (node (lf 385065) (lf 9372081021903331885156) (lf 385065) (lf 385065)) (node (lf 9224371956933029675162) (lf 8117459186528457113620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050817)) (node (node (lf 46732801155093) (lf 7379454319987958022172) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486450842) (lf 12013338712) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504007331) (lf 9445723842328297963546) (lf 15504007331) (lf 15504007331)) (lf 3506487)) (node (node (lf 1286293) (lf 9150368779262130241576) (lf 1286293) (lf 1286293)) (node (lf 1859779) (lf 8191201120230085984264) (lf 1859779) (lf 1859779)) (node (lf 16040943791) (lf 999920069864292394) (lf 16040943791) (lf 16040943791)) (lf 3244399)) (node (node (lf 6641602578041397330052) (lf 9150485876150976970798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1843401) (lf 1071934784022069262) (lf 1843401) (lf 1843401)) (node (lf 2056315) (lf 140746079141976) (lf 2056315) (lf 2056315)) (lf 1116999920575774750))) (node (node (node (lf 4765048839) (lf 1026938375871692886) (lf 4765048839) (lf 4765048839)) (node (lf 93091568007182266614972436) (lf 98415820996622) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 999880488116797460) (lf 139103053717661) (lf 139103053717661)) (lf 3457297)) (node (node (lf 7822230218758660702340) (lf 6862999529118679597084) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 95509714830349899919622172) (lf 639585916695986184) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 108203214755541699262988326) (lf 7305757420083579682852) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178821)) (node (node (lf 14966579355) (lf 7822320299542938452008) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1152996279988191240) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 9445624781828193304636) (lf 2056439) (lf 2056439)) (lf 3187075)) (node (node (lf 15503581351) (lf 9298113878533520130106) (lf 15503581351) (lf 15503581351)) (node (lf 134154714497172) (lf 999877188910776334) (lf 134154714497172) (lf 134154714497172)) (lf 70926889492541) (lf 1144021519011135528))) (node (node (node (lf 110512261243017) (lf 1144040762276560998) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564839) (lf 1153019921233346586) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 8707601877799440515098) (lf 140202833862871) (lf 140202833862871)) (lf 3293467)) (node (node (lf 10330573011789929414664) (lf 9298113862040845713436) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9298023808194401697948) (lf 8781316786604770230280) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500509225) (lf 1153011673150980132) (lf 66527500509225) (lf 66527500509225)) (lf 3342667)) (node (node (lf 15100780697) (lf 9298275998224501112872) (lf 15100780697) (lf 15100780697)) (node (lf 876623) (lf 6936642382528994508814) (lf 876623) (lf 876623)) (node (lf 8389566517) (lf 1062952873401057340) (lf 8389566517) (lf 8389566517)) (lf 878307490654584856)) (node (node (lf 90068884532267570048622602) (lf 7896161336625625464904) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526426882133) (lf 9445795893325266255886) (lf 66526426882133) (lf 66526426882133)) (lf 9445872513900345000124) (lf 1026927929101942830)))) (node (node (node (node (lf 1106053) (lf 1035935129162006586) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 9372081013107238862932) (lf 7449468943) (lf 7449468943)) (node (lf 1794139) (lf 81370840121364) (lf 1794139) (lf 1794139)) (lf 70927023808609)) (node (node (lf 95668115988614) (lf 6862900449926877265948) (lf 95668115988614) (lf 95668115988614)) (node (lf 12953526441) (lf 103366106349628) (lf 12953526441) (lf 12953526441)) (node (lf 1585337444088905816) (lf 8707755000186771390490) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3326251)) (node (node (lf 981886983818403986) (lf 9150422816960100646942) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 9445471630853560107016) (lf 17114325151) (lf 17114325151)) (node (lf 16980484331) (lf 108857557303338) (lf 16980484331) (lf 16980484331)) (lf 3539301)) (node (node (lf 88255274414894044227608580) (lf 8412526041208705155118) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449731087) (lf 738668410120208398) (lf 7449731087) (lf 7449731087)) (node (lf 2023639) (lf 9445804931310846591046) (lf 2023639) (lf 2023639)) (lf 1144021518205829148))) (node (node (node (lf 303109) (lf 1026930679290298440) (lf 303109) (lf 303109)) (node (lf 1369129474180087848) (lf 98415418212360) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53332555767837) (lf 8781541973183208931348) (lf 53332555767837) (lf 53332555767837)) (lf 9482770506747171569856)) (node (node (lf 83418980840614172431630340) (lf 8486258964412544385052) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738222026797) (lf 1153042462899437660) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258149) (lf 1062934181703385114) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 14832607389) (lf 8412526037910170271784) (lf 14832607389) (lf 14832607389)) (node (lf 1459221259950292996) (lf 9445579717244617195528) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 17114718383) (lf 1153042459476590634) (lf 17114718383) (lf 17114718383)) (lf 3342703)) (node (node (lf 8412526040113757855876) (lf 9298167915131978907694) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430150867) (lf 8117414147233648443406) (lf 14430150867) (lf 14430150867)) (node (lf 17114833147) (lf 8707863122861712195676) (lf 17114833147) (lf 17114833147)) (lf 878297596123529256))) (node (node (node (lf 13355786375) (lf 1144031966183538774) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 806234503185203220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135028616763703452) (lf 1062930883168501780) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3277077)) (node (node (lf 5838675991) (lf 7084387479601361141788) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187741) (lf 639585920856735752) (lf 106115557187741) (lf 106115557187741)) (node (lf 1108012517094375590) (lf 846766896878944292) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293509)) (node (node (lf 14966579343) (lf 8265096200508301541416) (lf 14966579343) (lf 14966579343)) (node (lf 57730333745223) (lf 8781641045777941495816) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056371) (lf 1062952873400926268) (lf 2056371) (lf 2056371)) (lf 3416479)) (node (node (lf 7046766629) (lf 8412724206189379584058) (lf 7046766629) (lf 7046766629)) (node (lf 52232775721031) (lf 1152999578523074574) (lf 52232775721031) (lf 52232775721031)) (lf 141304224768221) (lf 1008913530458210348))) (node (node (node (lf 900812294652502150) (lf 6641530511643681980440) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2023591) (lf 98417297260580) (lf 2023591) (lf 2023591)) (node (lf 140202699612319) (lf 990876586591207450) (lf 140202699612319) (lf 140202699612319)) (lf 3359007)) (node (node (lf 10268893333) (lf 8412724189696705167388) (lf 10268893333) (lf 10268893333)) (node (lf 8523358271) (lf 6936669400828223897608) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 9445723847825856102436) (lf 7449976939) (lf 7449976939)) (lf 3277145)) (node (node (lf 123155906789528) (lf 7822203208151649861676) (lf 123155906789528) (lf 123155906789528)) (node (lf 1695939) (lf 8191020979543525720078) (lf 1695939) (lf 1695939)) (node (lf 16712114405) (lf 9445795918614033694780) (lf 16712114405) (lf 16712114405)) (lf 1008913529116033048)) (node (node (lf 4094009387) (lf 8265105225299742343240) (lf 4094009387) (lf 4094009387)) (node (lf 53332287348761) (lf 8191048004439824875540) (lf 53332287348761) (lf 53332287348761)) (lf 2089087) (lf 1144021519413788718)))) (node (node (node (node (lf 1204359) (lf 900827140743299136) (lf 1204359) (lf 1204359)) (node (lf 130854635823270) (lf 9298185957018279116896) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967087323) (lf 7305757411287486660628) (lf 14967087323) (lf 14967087323)) (lf 70926889590849)) (node (node (lf 122889) (lf 9150296715071022415900) (lf 122889) (lf 122889)) (node (lf 16711622825) (lf 108863664488518) (lf 16711622825) (lf 16711622825)) (node (lf 1843423) (lf 84669375381530) (lf 1843423) (lf 1843423)) (lf 3391797)) (node (node (lf 51131384569883) (lf 9298167906335885885470) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575613) (lf 999873890375516168) (lf 12953575613) (lf 12953575613)) (node (lf 16980484269) (lf 1062958370958917674) (lf 16980484269) (lf 16980484269)) (lf 3309929)) (node (node (lf 99517413531813) (lf 8412553062806469427246) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695887) (lf 8707601871202370748430) (lf 1695887) (lf 1695887)) (node (lf 113643749955258445950943288) (lf 1071977664975962200) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878300893987373086))) (node (node (node (lf 1220741) (lf 1144024269602144328) (lf 1220741) (lf 1220741)) (node (lf 1482931) (lf 1071955126732570632) (lf 1482931) (lf 1482931)) (node (lf 105180088500219139439820828) (lf 1062930883168370708) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3293443)) (node (node (lf 99516339658901) (lf 8264916049926136627228) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064438813) (lf 140749501890664) (lf 33539064438813) (lf 33539064438813)) (node (lf 1099008066820260004) (lf 9445795899922336022554) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277117)) (node (node (lf 1302559) (lf 7822257249148155150376) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 8707754990291166740488) (lf 56630687899719) (lf 56630687899719)) (node (lf 2105581) (lf 140746079141930) (lf 2105581) (lf 2105581)) (lf 3252619)) (node (node (lf 6912598055) (lf 9150620984139798331438) (lf 6912598055) (lf 6912598055)) (node (lf 8043744303020015894674) (lf 8781496933888400261134) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816747) (lf 1153042459476688988) (lf 17114816747) (lf 17114816747)) (lf 900827139132686376))) (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 1515699) (lf 98416223649812) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 9445795896623801139220) (lf 53332690001951) (lf 53332690001951)) (lf 3408153)) (node (node (lf 14429659287) (lf 9297996768450533867548) (lf 14429659287) (lf 14429659287)) (node (lf 106115557138605) (lf 6051198663690790535176) (lf 106115557138605) (lf 106115557138605)) (node (lf 57731273498697) (lf 8117459195324550135844) (lf 57731273498697) (lf 57731273498697)) (lf 3227975)) (node (node (lf 8191210140077751713934) (lf 9150593959243499175976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047028745) (lf 9445732839631948070920) (lf 7047028745) (lf 7047028745)) (node (lf 9224480056518695862450) (lf 990895279094595644) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3383707)) (node (node (lf 92919941079177) (lf 9371954898024021098554) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609976631495) (lf 9445723835731228196878) (lf 122609976631495) (lf 122609976631495)) (lf 141304224719069) (lf 1135014320024813612))) (node (node (node (lf 352267) (lf 7822320290746845429784) (lf 352267) (lf 352267)) (node (lf 3825639449) (lf 1062947929356861476) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 1071941381091835930) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178789)) (node (node (lf 828746454143238280) (lf 9371954881531346681884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 693629116385280008) (lf 4228243487) (lf 4228243487)) (node (lf 15906726115) (lf 9445732855025110859812) (lf 15906726115) (lf 15906726115)) (lf 3277149)) (node (node (lf 2885984291) (lf 7084360466799689891884) (lf 2885984291) (lf 2885984291)) (node (lf 1925315) (lf 9445399576558056931342) (lf 1925315) (lf 1925315)) (node (lf 16980549845) (lf 1062958370959065158) (lf 16980549845) (lf 16980549845)) (lf 1144021517937393688)) (node (node (lf 59927477723179) (lf 9150611991234194735176) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332287332425) (lf 9445426601454356086804) (lf 53332287332425) (lf 53332287332425)) (lf 115457138711701987074490430) (lf 963877534721294388))))) (node (node (node (node (node (lf 286725) (lf 1144021519816441908) (lf 286725) (lf 286725)) (node (lf 12684992677) (lf 8412724220483030745172) (lf 12684992677) (lf 12684992677)) (node (lf 66526426865689) (lf 8707601874500905631764) (lf 66526426865689) (lf 66526426865689)) (lf 9445881521099733975230)) (node (node (lf 11544002692) (lf 8265096191712208519192) (lf 11544002692) (lf 11544002692)) (node (lf 3825541145) (lf 12013207594) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051161) (lf 8707709964190497603610) (lf 53332690051161) (lf 53332690051161)) (lf 3457321)) (node (node (lf 85232590957989897477251082) (lf 9372062967922403770396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575583) (lf 6936714436824497684488) (lf 12953575583) (lf 12953575583)) (node (lf 13429788191944845590604) (lf 891816085010481194) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277151)) (node (node (lf 29140078370853) (lf 9297996777246626889772) (lf 29140078370853) (lf 29140078370853)) (node (lf 7315628109) (lf 693632413846421518) (lf 7315628109) (lf 7315628109)) (node (lf 991351) (lf 8781641079862801956934) (lf 991351) (lf 991351)) (lf 878304192388087836))) (node (node (node (lf 873787397950718084) (lf 1035935129564659776) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154485289) (lf 9150621013826612281444) (lf 3154485289) (lf 3154485289)) (node (lf 16846151899) (lf 8781496937186935144468) (lf 16846151899) (lf 16846151899)) (lf 17249067201)) (node (node (lf 7748434236364146507923) (lf 6641584557038233780252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221082) (lf 120958292295768) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2105569) (lf 990876587396923418) (lf 2105569) (lf 2105569)) (lf 3359031)) (node (node (lf 12684861595) (lf 8264925063722461151272) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231151800) (lf 7305757404690416893960) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13503516619794991923246) (lf 129749620555818) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3309933)) (node (node (lf 125906229502117) (lf 8486367060699206123566) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966972559) (lf 990869989521440782) (lf 14966972559) (lf 14966972559)) (node (lf 1153058410315284664) (lf 1153043558988234840) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008913529518686238))) (node (node (node (lf 4764803079) (lf 1135023667417153620) (lf 4764803079) (lf 4764803079)) (node (lf 33538661720085) (lf 891811142040076302) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218709) (lf 8707854076080038838292) (lf 139103322218709) (lf 139103322218709)) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 8412499009715336232988) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723839311901) (lf 5460875831733246869512) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731273482311) (lf 90166933143588) (lf 57731273482311) (lf 57731273482311)) (lf 3440961)) (node (node (lf 10671579287) (lf 8265006128515753967656) (lf 10671579287) (lf 10671579287)) (node (lf 7896134315035445444742) (lf 74773770731528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007267) (lf 891816087292264508) (lf 2007267) (lf 2007267)) (lf 3473785)) (node (node (lf 11745419427) (lf 8412670162993851039802) (lf 11745419427) (lf 11745419427)) (node (lf 6241820693) (lf 891790798524825614) (lf 6241820693) (lf 6241820693)) (node (lf 9372081034554964132026) (lf 1153043558988316766) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1035935127954047016))) (node (node (node (lf 4899151881) (lf 1144039662764933220) (lf 4899151881) (lf 4899151881)) (node (lf 1564851) (lf 891811142845382682) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664186958) (lf 8117306067439661121562) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195163)) (node (node (lf 1253401) (lf 8265096193911231774748) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 8191020976244990836744) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500738633) (lf 90166933520420) (lf 66527500738633) (lf 66527500738633)) (lf 3244363)) (node (node (lf 15100797081) (lf 9371972902526925963304) (lf 15100797081) (lf 15100797081)) (node (lf 745549) (lf 9445804897225986129928) (lf 745549) (lf 745549)) (node (lf 8121131061) (lf 8707863105269526151228) (lf 8121131061) (lf 8121131061)) (lf 878294296514854936)) (node (node (lf 101166412497032) (lf 8486403099391829803072) (lf 101166412497032) (lf 101166412497032)) (node (lf 9076798001593970114710) (lf 1071934784022577166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104127525053) (lf 954870335063883822)))) (node (node (node (node (lf 286731) (lf 963877535123947578) (lf 286731) (lf 286731)) (node (lf 1433647) (lf 9371972926716181774420) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 81369766379540) (lf 66526426767385) (lf 66526426767385)) (lf 70927023841401)) (node (node (lf 5301854223) (lf 9150548914451132366872) (lf 5301854223) (lf 5301854223)) (node (lf 12416622761) (lf 140749501890602) (lf 12416622761) (lf 12416622761)) (node (lf 12987084341976450695256) (lf 8117459189826991996954) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3244331)) (node (node (lf 837756402579759250) (lf 9297915704756752678942) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 738665112659066888) (lf 17114325179) (lf 17114325179)) (node (lf 110016824868412175078228012) (lf 103361072824362) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3440993)) (node (node (lf 88253503491431971867082756) (lf 9298113870836938735660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302181903) (lf 8781343811501069385742) (lf 5302181903) (lf 5302181903)) (node (lf 2040055) (lf 1062958370959196230) (lf 2040055) (lf 2040055)) (lf 1035935127148740636))) (node (node (node (lf 73733) (lf 954873077803057163) (lf 73733) (lf 73733)) (node (lf 532527) (lf 806222407751811080) (lf 532527) (lf 532527)) (node (lf 1810525) (lf 8191246162823429537812) (lf 1810525) (lf 1810525)) (lf 17249018081)) (node (node (lf 83417800140907063963435012) (lf 7822176177757792567324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 130853897093208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 999883786651680794) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 14832345237) (lf 9297942731852075089960) (lf 14832345237) (lf 14832345237)) (node (lf 6778691657) (lf 846751503716155400) (lf 6778691657) (lf 6778691657)) (node (lf 17114718439) (lf 120953259130922) (lf 17114718439) (lf 17114718439)) (lf 3260783)) (node (node (lf 8412526040113757855906) (lf 8265096203806836424750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15034073288) (lf 1152999578522697742) (lf 15034073288) (lf 15034073288)) (node (lf 8523849851) (lf 1071986461069115480) (lf 8523849851) (lf 8523849851)) (lf 1135014319085289502))) (node (node (node (lf 9597689991) (lf 1035945575126450262) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 1062947927880466446) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232520916) (lf 8707863083279293595668) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3178773)) (node (node (lf 7822230220957885309060) (lf 7084360458003596869660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 95509714830349899516968988) (lf 6936615357632695353352) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407143297191) (lf 846766895805202468) (lf 131407143297191) (lf 131407143297191)) (lf 3195205)) (node (node (lf 10671546511) (lf 8412616109902717845544) (lf 10671546511) (lf 10671546511)) (node (lf 5973286983) (lf 8191345235418162102280) (lf 5973286983) (lf 5973286983)) (node (lf 2023603) (lf 990895278289256508) (lf 2023603) (lf 2023603)) (lf 3219847)) (node (node (lf 15503515783) (lf 9371900854828492554298) (lf 15503515783) (lf 15503515783)) (node (lf 1098999269653364884) (lf 78072305614862) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70926889361469) (lf 878300894926897196))) (node (node (node (lf 756688309476966532) (lf 1135043458626453624) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1564823) (lf 98417296883748) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 8781388854094412939290) (lf 123710025162911) (lf 123710025162911)) (lf 3326235)) (node (node (lf 10330573028832560988180) (lf 9371900838335818137628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592315) (lf 9445399573259522048008) (lf 4362592315) (lf 4362592315)) (node (lf 13282128667113555558440) (lf 8191345250811324891172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162451)) (node (node (lf 15101075613) (lf 9372062974519473537064) (lf 15101075613) (lf 15101075613)) (node (lf 647179) (lf 7305577264003856629774) (lf 647179) (lf 647179)) (node (lf 7852564533) (lf 1071960072790016060) (lf 7852564533) (lf 7852564533)) (lf 900827138058944536)) (node (node (lf 90068884532266470469812234) (lf 8412670170690432434248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106603545) (lf 693635709294297108) (lf 48934106603545) (lf 48934106603545)) (lf 9445872513899808129212) (lf 1035935128356700206)))) (node (node (node (node (lf 1204357) (lf 1116999922454822970) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 9150593984532266614870) (lf 61026049810447) (lf 61026049810447)) (node (lf 6376104027) (lf 1062930883167993876) (lf 6376104027) (lf 6376104027)) (lf 70927023808577)) (node (node (lf 113260302033030) (lf 7822131141761518780444) (lf 113260302033030) (lf 113260302033030)) (node (lf 12953526425) (lf 1153024867290284083) (lf 12953526425) (lf 12953526425)) (node (lf 15101321437) (lf 8781541976481743814682) (lf 15101321437) (lf 15101321437)) (lf 3178801)) (node (node (lf 1286173) (lf 8265096195010743402526) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 846751500763217928) (lf 1581121) (lf 1581121)) (node (lf 15906726061) (lf 990900775847247914) (lf 15906726061) (lf 15906726061)) (lf 3359079)) (node (node (lf 95119098552483) (lf 8486313017503677579310) (lf 95119098552483) (lf 95119098552483)) (node (lf 1695943) (lf 8117306060842591354894) (lf 1695943) (lf 1695943)) (node (lf 2039929) (lf 999920069864292440) (lf 2039929) (lf 2039929)) (lf 878294296917508126))) (node (node (node (lf 1122437) (lf 1035937878545055816) (lf 1122437) (lf 1122437)) (node (lf 434227) (lf 98415418343432) (lf 434227) (lf 434227)) (node (lf 68725987057693) (lf 990873288056700948) (lf 68725987057693) (lf 68725987057693)) (lf 3227907)) (node (node (lf 83418980840616371454885892) (lf 9150341751067296202780) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311931) (lf 122057804021854) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 1071941381092343834) (lf 7315693605) (lf 7315693605)) (lf 3522875)) (node (node (lf 12684861589) (lf 9150395800859894513704) (lf 12684861589) (lf 12684861589)) (node (lf 1459221260487163908) (lf 891787498916200456) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 9372022478413690945710) (lf 122052770775082) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3482023)) (node (node (lf 1368103) (lf 8486529190285791756334) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 8191201123528620867598) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 8781650099156684619868) (lf 16980599019) (lf 16980599019)) (lf 878300894658461736))) (node (node (node (lf 10134610055) (lf 1026943873429831776) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 846775146168942612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232471708) (lf 1071938082557460500) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3293461)) (node (node (lf 5838725143) (lf 7822257242551085383708) (lf 5838725143) (lf 5838725143)) (node (lf 103916399599773) (lf 8707502788712033533960) (lf 103916399599773) (lf 103916399599773)) (node (lf 1108016365720617126) (lf 8781496945983028166692) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342661)) (node (node (lf 14966841503) (lf 8412670153098246389800) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 9445723832432693313544) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 1071960072789884988) (lf 1859795) (lf 1859795)) (lf 3441021)) (node (node (lf 57727112224777) (lf 8486511182484352008250) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151126) (lf 990869990327156750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067180253) (lf 1026927928967725100))) (node (node (node (lf 900812294652502148) (lf 7822176175558769311768) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 9076653869361316282518) (lf 990890335318802468) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 999883785980166170) (lf 140202699579551) (lf 140202699579551)) (lf 3440927)) (node (node (lf 10268893321) (lf 8486511165991677591580) (lf 10268893321) (lf 10268893321)) (node (lf 4228341807) (lf 693629115311538184) (lf 4228341807) (lf 4228341807)) (node (lf 7315742763) (lf 999889284209819684) (lf 7315742763) (lf 7315742763)) (lf 3178845)) (node (node (lf 123158188507292) (lf 8486285994806401679404) (lf 123158188507292) (lf 123158188507292)) (node (lf 1794255) (lf 666610817155891214) (lf 1794255) (lf 1794255)) (node (lf 16712114389) (lf 990900775847395398) (lf 16712114389) (lf 16712114389)) (lf 1026927927625547800)) (node (node (lf 7315234859) (lf 9150548940839411433544) (lf 7315234859) (lf 7315234859)) (node (lf 66526426882121) (lf 693635713455046676) (lf 66526426882121) (lf 66526426882121)) (lf 70927023726687) (lf 878304193998700596)))) (node (node (node (node (lf 1335431) (lf 954870336271843392) (lf 1335431) (lf 1335431)) (node (lf 130853629116558) (lf 9371972933313251541088) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832853203) (lf 8117414150532183326740) (lf 14832853203) (lf 14832853203)) (lf 70926889394241)) (node (node (lf 18253725704) (lf 9297870667660967264284) (lf 18253725704) (lf 18253725704)) (node (lf 16711622809) (lf 1062958375723958342) (lf 16711622809) (lf 16711622809)) (node (lf 17248821471) (lf 1062934181703254042) (lf 17248821471) (lf 17248821471)) (lf 3424565)) (node (node (lf 51131384569877) (lf 9298275992726942973982) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559295) (lf 74773770354696) (lf 17248559295) (lf 17248559295)) (node (lf 139104127590573) (lf 1153030364848504874) (lf 139104127590573) (lf 139104127590573)) (lf 3178861)) (node (node (lf 95119098552453) (lf 8486340039101441851438) (lf 95119098552453) (lf 95119098552453)) (node (lf 14966972615) (lf 8781388847497343172622) (lf 14966972615) (lf 14966972615)) (node (lf 113643749955258445950812216) (lf 1153042459476590680) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878304192522305566))) (node (node (node (lf 1351813) (lf 963886881576763476) (lf 1351813) (lf 1351813)) (node (lf 1532083) (lf 1153019920025387016) (lf 1532083) (lf 1532083)) (node (lf 105181121531399715726983196) (lf 1071938082557329428) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3318163)) (node (node (lf 117108525703317) (lf 9150359765465805717532) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723570860077) (lf 1071986465699643500) (lf 68723570860077) (lf 68723570860077)) (node (lf 129757741858980) (lf 846766893926006820) (lf 129757741858980) (lf 129757741858980)) (lf 3326269)) (node (node (lf 52228882915343) (lf 8264979106917989695528) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027736550504854519879) (lf 8781541966586139164680) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 17181819116) (lf 1153051255569743914) (lf 17181819116) (lf 17181819116)) (lf 3375481)) (node (node (lf 11342766243) (lf 9298194936729743179822) (lf 11342766243) (lf 11342766243)) (node (lf 1744981) (lf 9445579720543152078862) (lf 1744981) (lf 1744981)) (node (lf 17114816731) (lf 8781713149551467921500) (lf 17114816731) (lf 17114816731)) (lf 954870334661230632))) (node (node (node (lf 1122313) (lf 1144037463741677664) (lf 1122313) (lf 1122313)) (node (lf 1564857) (lf 1062947928283119636) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 9445804903823055896596) (lf 69825498701855) (lf 69825498701855)) (lf 3424537)) (node (node (lf 10671546515) (lf 9371783744745506291740) (lf 10671546515) (lf 10671546515)) (node (lf 106115557138589) (lf 666607514460258312) (lf 106115557138589) (lf 106115557138589)) (node (lf 57731273498665) (lf 8707755005684329529380) (lf 57731273498665) (lf 57731273498665)) (lf 3260743)) (node (node (lf 10671595673) (lf 9298167911833444024360) (lf 10671595673) (lf 10671595673)) (node (lf 57730333745161) (lf 1062924286098735112) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007157) (lf 8707854098070271393852) (lf 2007157) (lf 2007157)) (lf 3441023)) (node (node (lf 101716168319113) (lf 9298276008120105762874) (lf 101716168319113) (lf 101716168319113)) (node (lf 1108007568553951430) (lf 999877189581914126) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224653533) (lf 1144021519279570988))) (node (node (node (lf 11544002692) (lf 7896107267041817853976) (lf 11544002692) (lf 11544002692)) (node (lf 8120639541) (lf 1071955128611618852) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 1153006175592464410) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227941)) (node (node (lf 1269787) (lf 8486529180390187106332) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 8707556831907562078216) (lf 8523341871) (lf 8523341871)) (node (lf 16846266603) (lf 1062939679261524004) (lf 16846266603) (lf 16846266603)) (lf 3293533)) (node (node (lf 11208532131) (lf 9297969755648862617644) (lf 11208532131) (lf 11208532131)) (node (lf 1925339) (lf 6051225688587089690638) (lf 1925339) (lf 1925339)) (node (lf 16980549813) (lf 1071965570348023878) (lf 16980549813) (lf 16980549813)) (lf 878288799225069596)) (node (node (lf 4094009381) (lf 9150620998433449492552) (lf 4094009381) (lf 4094009381)) (node (lf 66526963769429) (lf 7305649324896429572116) (lf 66526963769429) (lf 66526963769429)) (lf 141304358985951) (lf 1008913530995081268))))) (node (node (node (node (node (lf 90119) (lf 878307492936286266) (lf 90119) (lf 90119)) (node (lf 15906218149) (lf 9150593983432754987092) (lf 15906218149) (lf 15906218149)) (node (lf 66526963769417) (lf 8781388850795878055956) (lf 66526963769417) (lf 66526963769417)) (lf 9445881518900173848766)) (node (node (lf 1171471) (lf 8412670144302153367576) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 12013338666) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 8781496940485470027802) (lf 70925010329693) (lf 70925010329693)) (lf 3522857)) (node (node (lf 85232590957988797898440714) (lf 9372080982320913285148) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17114341567) (lf 738665111585325064) (lf 17114341567) (lf 17114341567)) (node (lf 13429788191944845590572) (lf 103359999082538) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3318163)) (node (node (lf 55528357437477) (lf 9298023798844391161900) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 8191048001141289992206) (lf 1695823) (lf 1695823)) (node (lf 1040503) (lf 999907975907491910) (lf 1040503) (lf 1040503)) (lf 878307490923020316))) (node (node (node (lf 1089541) (lf 1116999922857476160) (lf 1089541) (lf 1089541)) (node (lf 385069) (lf 9298276031209849946212) (lf 385069) (lf 385069)) (node (lf 14967070875) (lf 9445579723841686962196) (lf 14967070875) (lf 14967070875)) (lf 17249050873)) (node (node (lf 1220629) (lf 6862945485923151052828) (lf 1220629) (lf 1220629)) (node (lf 1126004373065261234) (lf 122057803939928) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 8707854079378573721626) (lf 6913040483) (lf 6913040483)) (lf 3408183)) (node (node (lf 14832345243) (lf 8412499016312405999656) (lf 14832345243) (lf 14832345243)) (node (lf 1630403) (lf 846751502642413576) (lf 1630403) (lf 1630403)) (node (lf 13503584176538449985582) (lf 130849266401322) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342701)) (node (node (lf 125905692565637) (lf 8412616113201252728878) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714383) (lf 999877188910399502) (lf 16040714383) (lf 16040714383)) (node (lf 136905708437688) (lf 129749620686936) (lf 136905708437688) (lf 136905708437688)) (lf 1026927928028200990))) (node (node (node (lf 4764852231) (lf 1144030866671910996) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 98415820865550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890928797) (lf 8781641052375011262484) (lf 123709890928797) (lf 123709890928797)) (lf 3326217)) (node (node (lf 7822122132367603810436) (lf 9150368772665060474908) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723570810909) (lf 5682236760618164142088) (lf 68723570810909) (lf 68723570810909)) (node (lf 61029942616135) (lf 1062939679261016100) (lf 61029942616135) (lf 61029942616135)) (lf 3522881)) (node (node (lf 10671579279) (lf 9150449844055423057960) (lf 10671579279) (lf 10671579279)) (node (lf 8486430125394151096454) (lf 1062924286098604040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007251) (lf 8707755018878469062716) (lf 2007251) (lf 2007251)) (lf 3506553)) (node (node (lf 15503515811) (lf 8486457139288823463994) (lf 15503515811) (lf 15503515811)) (node (lf 134155184283858) (lf 9445624756539425865742) (lf 134155184283858) (lf 134155184283858)) (node (lf 2072701) (lf 9445795937305731367006) (lf 2072701) (lf 2072701)) (lf 1116999921246863400))) (node (node (node (lf 79791760605869319544422404) (lf 1117019164512288870) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466535) (lf 98416626303002) (lf 1466535) (lf 1466535)) (node (lf 105784551419033653416149022) (lf 8191093043734633545754) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244315)) (node (node (lf 48929945329673) (lf 8486457122796149047324) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100905971869) (lf 666607518621007880) (lf 139100905971869) (lf 139100905971869)) (node (lf 66527500738601) (lf 1062939679261392932) (lf 66527500738601) (lf 66527500738601)) (lf 3260747)) (node (node (lf 15101075615) (lf 9150620980841263448104) (lf 15101075615) (lf 15101075615)) (node (lf 876621) (lf 6051198666989325418510) (lf 876621) (lf 876621)) (node (lf 8389566565) (lf 8781650081564498575420) (lf 8389566565) (lf 8389566565)) (lf 878297595049787416)) (node (node (lf 90067113590792198824411146) (lf 8412670166292385923136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287348821) (lf 1152999578523205646) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513900345131228) (lf 963877534318641198)))) (node (node (node (node (lf 286739) (lf 1008913531397734458) (lf 286739) (lf 286739)) (node (lf 3154468879) (lf 9371981933915436531796) (lf 3154468879) (lf 3154468879)) (node (lf 103972048137830297584173128) (lf 990873288056324116) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 70927023841377)) (node (node (lf 5301985295) (lf 9150593950447406153752) (lf 5301985295) (lf 5301985295)) (node (lf 12416622745) (lf 891816092325429308) (lf 12416622745) (lf 12416622745)) (node (lf 1585337444088922204) (lf 8191246166121964421146) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3260715)) (node (node (lf 981871590655615122) (lf 7822257243650597011486) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 8707601867903835865096) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944442740780) (lf 1071960072789655594) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3490145)) (node (node (lf 88255274378863047984037892) (lf 7084360467899201519662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 738668407033200654) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 1153030364848783430) (lf 2089207) (lf 2089207)) (lf 1116999920441557020))) (node (node (node (lf 2483200005) (lf 954873085252239432) (lf 2483200005) (lf 2483200005)) (node (lf 368681) (lf 806234502379896840) (lf 368681) (lf 368681)) (node (lf 68725718605909) (lf 891794097059708948) (lf 68725718605909) (lf 68725718605909)) (lf 17249018049)) (node (node (lf 83418980732527781374738436) (lf 8264898035527627112476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548349) (lf 1112511168515915868) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 8707863086577828479002) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 1548445) (lf 9371729708147047514152) (lf 1548445) (lf 1548445)) (node (lf 1459221260487196744) (lf 8707709954294892953608) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 16040911023) (lf 1062970465587003434) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 8412670156396781273134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839167571) (lf 7305757407988951777294) (lf 5839167571) (lf 5839167571)) (node (lf 8389615675) (lf 1153051255569743960) (lf 8389615675) (lf 8389615675)) (lf 1144021518340046878))) (node (node (node (lf 10134560903) (lf 1117010368419266646) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 1071955127135223822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008927827197329564) (lf 8781650059574266019860) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195157)) (node (node (lf 1237015) (lf 8412526031313100505116) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 639585919782993928) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108016365720846534) (lf 8117414159328276348964) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227973)) (node (node (lf 14966579351) (lf 8486403086197690269736) (lf 14966579351) (lf 14966579351)) (node (lf 7047028807) (lf 990866691792273416) (lf 7047028807) (lf 7047028807)) (node (lf 2056419) (lf 999902477678215228) (lf 2056419) (lf 2056419)) (lf 3375485)) (node (node (lf 1384489) (lf 8265105217603160948794) (lf 1384489) (lf 1384489)) (node (lf 134155184283796) (lf 1062927584633487374) (lf 134155184283796) (lf 134155184283796)) (lf 68726792364093) (lf 878307491996762156))) (node (node (node (lf 900803497552822404) (lf 1144050657881211000) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2023615) (lf 846775147242684452) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 9445471640749164757018) (lf 140202833862815) (lf 140202833862815)) (lf 3490077)) (node (node (lf 10330573028832560988168) (lf 8265105201110486532124) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 6051225685288554807304) (lf 4362592303) (lf 4362592303)) (node (lf 13282196222757233557544) (lf 990882084955062308) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3359063)) (node (node (lf 15101075609) (lf 9372080988917983051816) (lf 15101075609) (lf 15101075609)) (node (lf 876635) (lf 666610816082149390) (lf 876635) (lf 876635)) (node (lf 7852433461) (lf 1153024867290644540) (lf 7852433461) (lf 7852433461)) (lf 954870333587488792)) (node (node (lf 1417261) (lf 9150539933640156676168) (lf 1417261) (lf 1417261)) (node (lf 53332287348809) (lf 693635712381304852) (lf 53332287348809) (lf 53332287348809)) (lf 9335178535360133824700) (lf 1116999921649516590)))) (node (node (node (node (lf 1335429) (lf 1135014320964337722) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 9298167937122211463254) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 1071938082556952596) (lf 6241869851) (lf 6241869851)) (lf 70927023611969)) (node (node (lf 113261375774854) (lf 7895918118056491204636) (lf 113261375774854) (lf 113261375774854)) (node (lf 16711688377) (lf 1153024867290767420) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 990876586591584282) (lf 141302345490653) (lf 141302345490653)) (lf 3309873)) (node (node (lf 33537051025429) (lf 9150539910550412492830) (lf 33537051025429) (lf 33537051025429)) (node (lf 8657575997) (lf 74772696612872) (lf 8657575997) (lf 8657575997)) (node (lf 16980484325) (lf 999907975236206634) (lf 16980484325) (lf 16980484325)) (lf 3457383)) (node (node (lf 99517413499043) (lf 7822257252446690033710) (lf 99517413499043) (lf 99517413499043)) (node (lf 1827023) (lf 8191093037137563779086) (lf 1827023) (lf 1827023)) (node (lf 70926621024345) (lf 120953259130968) (lf 70926621024345) (lf 70926621024345)) (lf 878296495940796446))) (node (node (node (lf 10000343173) (lf 1117002671837872200) (lf 10000343173) (lf 10000343173)) (node (lf 483379) (lf 135798813687816) (lf 483379) (lf 483379)) (node (lf 68725718556701) (lf 999880487445659668) (lf 68725718556701) (lf 68725718556701)) (lf 3252619)) (node (node (lf 83418980840616371656237060) (lf 9297915703657241051164) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33539064504349) (lf 129754385449064) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076773038304280612) (lf 1153006175592972314) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178813)) (node (node (lf 14832345237) (lf 9297969753449839362088) (lf 14832345237) (lf 14832345237)) (node (lf 1459221260487196676) (lf 8117459179931387346952) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1958125) (lf 1062971565098647594) (lf 1958125) (lf 1958125)) (lf 3391859)) (node (node (lf 3154452519) (lf 9150611976940543574062) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 846754802251038734) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 9445732885811436437596) (lf 16980599003) (lf 16980599003)) (lf 878304193193394216))) (node (node (node (lf 11208351879) (lf 1035951072684589152) (lf 11208351879) (lf 11208351879)) (node (lf 466967) (lf 98416223518740) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 1153002877058088980) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 10671562903) (lf 8264979100320919928860) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021037) (lf 8781289765007005958152) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870067985174806694) (lf 9445579732637779984420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162439)) (node (node (lf 105014032031887) (lf 9298113868637915480104) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047159881) (lf 8707863076682223829000) (lf 7047159881) (lf 7047159881)) (node (lf 1859763) (lf 1153024867290513468) (lf 1859763) (lf 1859763)) (lf 3539325)) (node (node (lf 7046766601) (lf 9150593969139103825978) (lf 7046766601) (lf 7046766601)) (node (lf 103367511405016791359471638) (lf 8707854072781503954958) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 139105067180221) (lf 1035935128222482476))) (node (node (node (lf 122891) (lf 8412471985918548705304) (lf 122891) (lf 122891)) (node (lf 4362543157) (lf 98417297391652) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 84669375004698) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3473695)) (node (node (lf 10268876937) (lf 9150593952646429409308) (lf 10268876937) (lf 10268876937)) (node (lf 4228341791) (lf 8117261021547782684680) (lf 4228341791) (lf 4228341791)) (node (lf 7449960491) (lf 8707863092075386617892) (lf 7449960491) (lf 7449960491)) (lf 3195229)) (node (node (lf 123158188507288) (lf 9150368781461153497132) (lf 123158188507288) (lf 123158188507288)) (node (lf 1925327) (lf 8707529813608332689422) (lf 1925327) (lf 1925327)) (node (lf 16712114357) (lf 999907975236354118) (lf 16712114357) (lf 16712114357)) (lf 1116999920173121560)) (node (node (lf 33538124898341) (lf 9150593976835685220424) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106505241) (lf 8707556838504631844884) (lf 48934106505241) (lf 48934106505241)) (lf 115457138711704186634747966) (lf 878307492533633076)))) (node (node (node (node (lf 1597575) (lf 963877535526600768) (lf 1597575) (lf 1597575)) (node (lf 130854635823246) (lf 9298194964217533874272) (lf 130854635823246) (lf 130854635823246)) (node (lf 16846135515) (lf 8191201126827155750932) (lf 16846135515) (lf 16846135515)) (lf 70926620958785)) (node (node (lf 1812111379) (lf 9371657643955939688476) (lf 1812111379) (lf 1812111379)) (node (lf 33539064422427) (lf 1071965574978715718) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248821469) (lf 1071941381092212762) (lf 17248821469) (lf 17248821469)) (lf 3473717)) (node (node (lf 1279072875734867994) (lf 6420241649148895789096) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12953559225) (lf 1062924286098227208) (lf 12953559225) (lf 12953559225)) (node (lf 1135037413930598572) (lf 120952453791786) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195245)) (node (node (lf 125905692598437) (lf 9150422825756193669166) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040714439) (lf 9445471634152094990350) (lf 16040714439) (lf 16040714439)) (node (lf 113643491687329514818043960) (lf 122052770775128) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 878307491057238046))) (node (node (node (lf 1105927) (lf 1008922877850550356) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 806234502782550030) (lf 1466531) (lf 1466531)) (node (lf 105181121531399715726917660) (lf 1153002877057957908) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3514795)) (node (node (lf 99516071190661) (lf 6641611578635998052380) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860061) (lf 1112519965682810988) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155788370084) (lf 90165859401764) (lf 134155788370084) (lf 134155788370084)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 9150422822457658785832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027664488512367419398) (lf 9445624753240890982408) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 111830139851395718072385586) (lf 891816086218522684) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408249)) (node (node (lf 11745435815) (lf 7822284280641524072506) (lf 11745435815) (lf 11745435815)) (node (lf 6241853525) (lf 891790797451083790) (lf 6241853525) (lf 6241853525)) (node (lf 17114816699) (lf 9445795936206219739228) (lf 17114816699) (lf 17114816699)) (lf 963877533915988008))) (node (node (node (lf 2751537159) (lf 1035953271707844708) (lf 2751537159) (lf 2751537159)) (node (lf 1515687) (lf 1112518860265586708) (lf 1515687) (lf 1515687)) (node (lf 69825364451415) (lf 738675004102967322) (lf 69825364451415) (lf 69825364451415)) (lf 3490073)) (node (node (lf 14429642899) (lf 9298023790048298139676) (lf 14429642899) (lf 14429642899)) (node (lf 106115557073053) (lf 6936642379230459625480) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500755017) (lf 8781541981979301953572) (lf 66527500755017) (lf 66527500755017)) (lf 3293511)) (node (node (lf 12953313437) (lf 9371954888128416448552) (lf 12953313437) (lf 12953313437)) (node (lf 13490512009) (lf 1071931485487693832) (lf 13490512009) (lf 13490512009)) (node (lf 8389599349) (lf 8781641074365243818044) (lf 8389599349) (lf 8389599349)) (lf 3506559)) (node (node (lf 101166412513444) (lf 9372062984415078187066) (lf 101166412513444) (lf 101166412513444)) (node (lf 1108007568553951382) (lf 8707863079980758712334) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224522429) (lf 878300895061114926))) (node (node (node (lf 1278084) (lf 8265042148516679974936) (lf 1278084) (lf 1278084)) (node (lf 4362543145) (lf 1153019921904435236) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918370892693662) (lf 8117414153830718210074) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260709)) (node (node (lf 32437673631771) (lf 9150611967044938924060) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 8781343808202534502408) (lf 8523341855) (lf 8523341855)) (node (lf 1126030764565946594) (lf 1071946878650482724) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342685)) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 128657491869890) (lf 693632410759413774) (lf 128657491869890) (lf 128657491869890)) (node (lf 16443547861) (lf 1153030364848652358) (lf 16443547861) (lf 16443547861)) (lf 878294296783290396)) (node (node (lf 7315234853) (lf 8265105231896812109908) (lf 7315234853) (lf 7315234853)) (node (lf 53332287332377) (lf 738671708655091732) (lf 53332287332377) (lf 53332287332377)) (lf 141304358756543) (lf 1026927929504596020))))))
set_option maxRecDepth 524288 in
private def p20544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192e39a864a8ddb1d4c39b46e98ea61d42339c75b0ce51b9e39786f28c6b1cec31a46db8e761b6a1d8c74b07611aa63a586a88dcb1d2c380453f8e7214fa1d8c6ed07610dc637383708dc71b941b846e18dc60dc2355c6e906e11aa6370837084b31aac12c46398d520962008c639002118ee31d80108c6b18d40084e9586b612bc0168637870618da72cc12300fd393631783ce838716440e14e3b876e393210fc58f043d197e2c8865e9beb189471d4df18b1a37d26e8c35b1be10d26193834886870c9c1a146018b1e180243cc28310f10ab611e82ac855708f415546098b1e1822301c58f0c050eee19483ba8b4f16342d345a18b1a1682303c58f0c0d029612080a484a708ec1294dcf8b22374226bc59109ad133e2c884ce9b9b16446e744d18b22134226ac59109a90d1619383448e5b164c6e643dd8b260f721f2c59307c90f7e2c983de87c7164c1f14217874e085a2a6c54d1cb11c161cd8e5e8b4b189c2d244698a4e11a4396872f0e09398e20f8e948e630f4c1b8833f0dc61d3436c47078e0e1cc2028c5f50a4d013e027805104e9377e07281728d4f13cc293464782620db601a807e80eb1afc323407380e6004c03a41b384b214fc6ef86a6835b0db41b48e62802f06cc00b81ac842f015c10b80969d2f15e42f74e95883a156a749c6910cd51ab612c86c90d5919963a686649d230ca41bf4e8f904220ac30988269d1b00c41b48363078a110419886fb8df61cbc3684e8b852605e2744c5bd0c093a1e2e7850a8d1325ac4ae861312dd120624086889d0b05dc10d825d01f53a0e73b84509bf716346fd42a9847a0aa2153c23d054d3a0621183e18b260f8239bc7370a7d19e638886788c8b1914327c74d0c9d39fe0df821a9cd3164c07183e08ca31cec328470d8e821c32331c66309031d2c36543b3890211e404a83b31cd138d620d8e349c87164c7214e639cc60a7c3478669020939f62458a089cf7122c21c4e7989420eb273bc5b9054d39d6195855a9ce7121c21f4e6386da0dac7314e719be61c72737c0f700dd39b601e820a9cd71c8c16586bb8e5e1aea37bc74d0ded39a602a83e09ccf3974732c0130129398e14f81ea9cc315ec2f44e5f809a025272ec13100fd12062c9858f0901396e2c9858f08ed3966133855709a1395e01684b303aa395627683329ca718f436946698e5e19a2728c47f0df90c8e18e832304e9393e120823f00491a5e38386968e4b05340a8827488ff1c1c392447b88fe0dd423d453186ee0df423c45298a6214a41bf4e4d81be0f7a352c58f061a1a92302c58f0c0902ee11d80bb051e094a152c23d0549392e130825d02b538d624c84508dd71bac1b842a586160a921e7c58d079d16a62c685a88eb338d43ac471f8e9a1c7a361c6c304910a8e11b80ff0545392611b82a29c8f1d6c3ac45a38b1a0a6c2d14e45883204f408146cd8e9a1b32721c3b307c11a763a1869c9c8302ac12446af8eb61aba269c25d03bd070e0e184d29c7f16342d145178af2145c2f34e278b0a09f47134e3d862214cc111c1bf044516962c6829b0b4917ae2a885ea9c5315e47144e3b852638e618383248ddf030422746a39c6a1bba320c6410d45092611a82489c6f163c2d986009c6b1d6c39e46858e6a1a12719c23d0b7e0ab2718c21904be0c92717c51b0bd91b1636287418e861d0212ac23b04a938b6299821c9c5708ec14582529c53145c2f44e278b3e091c712c69b0e7d388e2bc85170972153c2f346c78c821b1a32ec7430cb91c5e39a87169c4316342bb82910b45387e34d865a9c3b02ac0c48ada8d871b0c34dc7530d351a962df86048c87190c35282588e2b1d6c38a465f839614bc26a463f8c7e197a70dc23d0b1e16fc2ad425184760942150c5af046e0a8270cc75b0ddd087e2d98602843b0874135821e927302bc498c6d10ca71cbc32948a987660f2a2f8c421021d093e11d824e8bdb17c42a185ec856f22a449882b71271385e11e85b9055538562c980db07660f7a444c58d0ae62222709c23d0549383e2c68e0e9bf315ec2f744c18b1a37e2255c591038e12ac26844bd897a15142604e11877e0f0c5b849479292251430989469c1f0a6c2ba85a69c1b15fc25c4e0b8532078a704c0fb1c0f04ac38dc03b00fd13b636984ed0c7b18f438d4e05840e380e01e80809c031c84367c73b0d9d37fe135832487b3162c1ec4137807604dc03f43cf852e16a21a3c327068d0f262c6829b0b5107961e48547079d07860f0825f03c9222614d85a6910b2214444888d07ce223a6fec0c1079537ee14e85a89bf30a742d348859106222c1f5888491070fc41fe88829bef126c23f4df58ae6168231bc3330d9e18dc390850883d301ec0f44df38e961a226f8c383095e00b41994def870612bc2844ded8e5e1bea6f5c383096a00cc19946918c7a1a426f4c4f906fd379e25983330d031b4c31e86811bc13796369868b8e0e1a02324c6490d15378e27b821103d116962b885a49bc300cc0e984b3031d377e3a987368daf1d2c36b4ddd89ea14226edc3511afd3766187821a9baf1d2c3314dd58cca19263a686488cfb1cec33e4dd38736025a387c7110e1d0f561d783d49ba3072c26b4dcf83861342443c3fd08160fc44438a011b9b036c1ef4dcb894e13220cec195033a00922ccc5850b3121e613b828110f1) (ReplayFast.packedGroup 6 0xe6c1d643b3813211f41d9821f08992c3600a807e863f049c2f841ad87a60546023833e8293052467781311c0e054418f820b010505460a48cef026201fc00981510da61c1c0d68b0d198a026c5cc839b1ba6399c10685370a76054c67f8d0119ea0e3c27b805094f31d6c05a82b908811d0e2e78440829305443658dd7035a2c347038c03029201fc009809b17320e6c04a813b028e31a4335c4171d5905260a886cb1bae381c6018149024604bc6348f2d19a505463358a790cd606b45868149026201fc0418013070633f41048cd3198a026c5cc839b012a051c0a981510a6e14ec6348cf51c26181c67f8d01053e17d446e466b9c0e300c0d68b0d1e6233920d6ce071806052401a864719de06b467e807f0102048c09781ef18d2334c662829f0eb619ac6eb86910dea3cdc5cc874309ee14dc67f4f379c0e300c0a4804d1cbe33d46728f2f06ce07ac1068dd29e5f0f0474f41ad8c8e33bc0d68b991cbe33d420a804d070a00d4382807f02ba04bc0378cd30b9e3cba0d6c64719de00d4040807f024604bc63481ad19a53cbe7038c03029233941e080311e5e3ade37d84408dff0d7c1d641ad83de01dc0a486ff198a023e047808d03591bfe20b83851c0e300c0a48cc5053e13d475b875a8d7b1af437f4eab8cda1bfa53cc38119dd29de19886fb087505260a481150e3505266018115029233bc08c8c6906da01fc586801301362e6439cc39b028e02520a4cc03022a020c03f8eab002a0c7c669811718d210842f881130292128439c431f80fe00640098647161a29e453b809b17320e6c7338dd3094239e40a8814d1e6e05e4190831f0a7a085c13a4f3782a605340a88f37043614ac297836106fe0d2420e872c9e6f097c07d4f35828e1c12755c20918060454669811d022e33bc63484211e6a0054755810e9e6b045403f4f3389ea07b2798c02d06b23afa797c34b06620f0c6724f2d8eb60a7c6624f2b9c4206aa794c52f0bef072c2684111884e04422dbc0d101dd16d62da85b706fd0bf617e85f69e4f13643644f25842207aa791c131089d3c862b2859e9e3f16c47244ec180b23b024fec5ad0bed087e31083110a66087a4fdc2f3063127e6294860285cf0fac1ea40bb85ce02ea4a8c3fd0b3903b605580ec929f27e44a8894f09b225324fcc9fb09ce13844fc49fb93fa13744fd4f1d8c360a0c2ce86c58d8a0c62739c4151ce50e8e20d83a306fd3c6e18986089e331aa438e850a8a630ddc29884770626180a34fc6850d3d1afe18586be9e2f10840894f159bda10e2763c4271d8d3c4e19f83fb07e602ba788c3a502a60252787ce9f082a3b92786c55509fd3c2e10680989e13039c05746838d061c9a783c17b031d3c1620b86e09e07125c2284de78066379a758c39d068d06962c081a48d0300b43408eb0855316e415446eb83fe13cc77f8ee2820701e427a86eb0cda1a4c0814f019bca063a778c1f51dbd05660ac809482073bc40814eff88fe1aaa77ec033096a0cda77dc4f50d513be636d86e2834b06941284ef789ea07d40f44ef5841e3bce27a81e89de3003c0f44eef825201fa776c4af0c6d3bae228844f0af616d42ad4ee98b7e0c343014ebb80623aea773c6e70db9192610a86488687016c26883429dcb37b41b843fb87f60f9c19f4ee3896a3b4a770c0e307c53b7e27a8dee9dbb0e3c3544edb851e094a32bc6570dfd3b661bf81130b820a9a76bc4f703d10d061c583409dab0c342df82a69da713cc2844ed1890e10e2767c207007a0212766c6510ccd0a4e14981de9cbf054c1d28e5e9d970e9c10b87251cbd3b2625184509d8f052c0874ec587a60cfa722c4f702f63912731ce630ab613f41bf40cd8aaa0f7a064c0cd002a0322748c5e10baa398c748855a9d870c2435f4ebb87023aea760c3a1012d3afe1e183309d7b12cc1994ebb878a0cc275cc30d0b7e182275bc66906e13a7e20a8e9e9d6b0cfc1988eb38dae1b2a758c4b306b60cca752cea51d5939de0188e769d5f014c0374ead813e046408140e181ba03840124eab8292044c15386bf0aa2150c1e584528c93024432481e89d5304c40414ea7870a17242874503878a00c41c286671bae1b3c37a8de30a061102752c6631bc53a8e0bd81e89d43220c3654e9f890a10ea74ec05300493a6e1c285c90a153a661a883309d07395c0f44e778a1238046f14e578d261baa722c21503d1389e20a86ea9bfb0efc198417d82fa00926fbc5c908811d8635a87609bc70f1419b4dcb8e0e1492441c4170d511d6e20b8753813e041a1a0c4c706811d461a085250e9b1c1c36f474b8142043a3a1c20f03d51cee1d0805901291ce611e8e8287670e941d9473786b6395a39ac5651c4d1cbe03c8e448e23160c6fe4701872e37da379c40b1105079e03d81e683db01ec0f646c98b12372a265c589099513262c484c883d701ec0f545f980f6378a1eac58b07a916762c2859c8b3716142cd459f8b0a167a1ebc58b07ad161e2c385f88bf7161c2fd45f78b0e17da084c0790211041e03c8106820b01e4082410380f2040a123c235048d092e11a824a812301dc04846bf847a39da35ac6c90d691a1e36486868ce31b2433846618d92198231cc7430c711af635f86bc8d271afc34946838d7e1a0a336c6bf0cd9195e35f86568dc31d3437046f18e221bc2337c7110cdd)) (q (ReplayFast.packedGroup 6 0x7ac5de866b0722121433386650db61c0c0d684671a960f4435f4243872a0d120f4cd5706ae35ba020c041191204260918f3d177a051c72c80150026039608783750129010604d8bbd00820d9c1c183811ae635847028ea91cba335c0f780131a22374c0bd820d1ade07a46f080b38cfa1a32020c0411c0e309c1e18d56808300b4020833106b2355a020c6d10ca600b47038c27013e010466b803d00fe045479f40419c0e309c04f809b177a0e6c36a80750da2194c3658dd70da61a5c0168a95152e3d2c08a8119010601fc7328d6103de004c09d8153094239e46e98d690696083420c81d10212313c11980e505da02cc033824300821b0418c4f4b9c0e309c04f86d10ca600b479fcf3f015d3d261df8e9e9e8f02e40124f4586fe39d61948e74825304a4210839b00fe005400c85f102ae3b627a1c5750b413d0620a83890d513cfe0738d569e033c041994f3d86da026c5994f3b882a3b7262ec39718b93ce6026870502ba01ba048c09f01213b0e16b8ec29ccb01fc1cd8e64821b0284086417d864e016c0be4ec587123b1276dc5af0ba103062c180c11db53cde2b084e70b370a1c2cd40eb80c603aa72fc2f91cbd3cce03280ee849315ac1244f2d8a86169a792c3070936181a78ec57d04a13c2e0998e92919f15944674edf8622181a758c5ad0b0d07ae5de813d1ad1079e6f98dd703d6079c1b7800f020d3ab62af8f1c9d27177c2284e858b62161a72fc5b108ba161a6f8c5771be1389614882529be30a442d34dd5875601c26e8c6cf0dc53406193832900bd1afe1ca86be99ff15d42604cfd8bfe055423e40739bf60f240394091827a1cbc6ea8090828b105c14f81451d2632f267ac3c91bf601b24f0c03513c117e609c8cc48bc705ec2fc40438bc6156a020c0410085331601e8cc499df00f4102808099cb00f403f4cd3882e0a7c0a2800f02093316102808485970c5c1654cbd89ee3c9262ec49b07592e661d28b98989f3974098801302f2374c18a820d04652e660a98e66942b0a3c1274a0f80a601c2501c0470681220e03c84f7110512ae1e08410803b0074255834693ff1494399c6930e6527de1ca835f00a60d1a322c0670c8a02b24fac0e5090605da4f9c04d1ba527c601a80808597173416549ed8d2207b20a2c29f0236041a051c0a3028a043a4f0c12f00f911a604a8097027608342344737846e0bdc35644cb894e132a334c3591bf9134627a8e94876701e427a81fb053e0dc435586690d22041c0078f32870f082404141059bae37cc08281e702763c2a1b1c3b309a2106c627838918660e445bc8059083a108439d814d014a0de44f0838707be0d24255802506c631541af8aeb09861cdc01e8c06876727841d9835f15d6315419384d1070e0dac754837f03de145474a8c5887671344250838718660e341c48b79189e054c1d949e189a20e1c73c44d189a230cc1c48c4f071a2de44f08e5f15d527ae19886fb087127862688c33071a2de41c38389189e054c04a805700aa026424d805d1d0a16a6181821a8a8b1b4c23f850489a30e1c2a28c4f07222de402c85a906be0d1c1a280970396313c1c88b790e0a038c1ef855509a1229607183de8b5315146278c4715d60e445bc8059070e0dac1b18c3d0b52009c1df835906621b4c368803d0d2237b460380971d3e083408a808303de3a8c60b45a986c60efc1ac802d06621b4403f8ded022a3a7a2a2cc470a8a07942d48c59070e126c37f8aeb18aa3744369847f010207bc76f8c168b5330f41df8035007a316460384b515d6315425e81d503c225522a2cc47187a07941df854506be2bac62a849b0a763174245859703ae281c1e489528a8b30f41df853b18ba30f462a835713d622944f685a1079e0f242d485430a8a15c44f0894b04be09744f884dd09a2180c3088a0e93d7315461e8c5d1be222921eac1530e75095e367832e81db09ec07640f181aa0f52075c0f104ae03aa467c27d0b3922962cb835713dd0cfe1ab8b5c8087010c32141b387160cfa0c1c4a70365032602c83a10689017e06d83e0802312842f185db0af215ec2f0857d13d603243238b6301ca35cc09b81311e46316c03f8421005200f465d8d0300f2027c08b8245015a2294467865300be060c00848739c4a092a064c57d0bc215ec2ed88730192316a439c9eb0bc617842ed8d730afa15ec3238b63026201fc01e8d03048a21cc08b8cbb08421284227487390e6018c45249eb8c8e04c403f803d03c1032609680c8930f002c0c6498587a60d344f5497f873602524bec4b3187111be23783130c0d25ee4bd8b99095e2e6a4bdc4b3096a2f8a4bcc3e11d620f7a447c5850512034431c488d98460f0c6a9488b9116261c4be82b11309222e445897f057225ea445c2b5058625e2440c20103ea07fc65e487f827605d2287c33b1af1141e28383670a1d21f609985df08a9064e0e982450325101e6f2819287df0fbc203887d10fe0fc4440487d87f20fcc4fb440787de27cc43e840b13e90fbe1f7888f1116101c446488f881a102450a43ef87de0fd41fb888e8e17391c38541a7834e12f2048c047071a0242442c1d703a62c3a3a7c6af0e9d1bce44286f313fe0fcc1f68a0693ff280c1ff8a148de7101437983f913fd31a63668eba8d7f014c1a24113884204a403f8451002a044c35f810e9807) (q (ReplayFast.packedGroup 6 0x30aa7daca030e9a3ece26384f3071614927d8c5330622180a6c6c3571b191a7e13c869e9e530edc10d43478aaa1cb2066cd9d078a30fa064c0c900b20e6c1a3873b1ba6038c0668f289d9317747644135826a1c6a7d7c4f31e7f0e1479f429d806a0a72236c73b180611b40644fab853e079c7cfc6b705913dae0f88f6a8d3f091c34f81d8849709ec055824a81b3035c06c8094876f025c1878094825704ac1b640df876e037c0524f0d8aea38fa336c66d0d263eaa75ec05907420d1a11fc1d31db906ae11f823b007a081c0d54e9d825e0e1a545c12306d92906545821104262902738ca9b03a629c2545ca4f041e2a2a0d8c0350aae152411f823b040a12e40d84a8183fa07c454048df8cfa06320c8c17b005e0642469c035047e09041938e9c9107237c15c88d286d3375c1c281fb06d2220a5dec5511e191d0e7d18743000239c438e4abf9f3e0cc252ec1f7053e297252fc11d0b9e110a4ffc51b08a11c2633687088fab13dc4ff8ea48f9b1f340c487d481b7036c1f14a5d82f62ef20c8c24503211cae0fc8f06885f10bc19743418e521cac36686db066600041a0427594be297413a4159874a0562084c4b3021119fe329867e880f3af42598406957b2af455f82748bd7151c2f54d8d9b4e0d346c645d988da0f7a021c5d9008535d66ba83c518513eb61e183bf188939f62e68e7c91cf22b447384e111d127d61e283c31b3121ee75d86d11bda194c1e28a59013e3dbc09d89f5015d090e029835f04850dae07383c310f50da614f836906d63eae083800f03d93ea62e68e729f4f08ec11f81aa941f0d7c5074f8184763e027d2c0b31e0d13fe27f837e9f4713cc7764f4b9f263d2a765cecb06b20d446ba4ddb8d9a3afa59fcddb16960d3459f4ddb86b2376a7d0cfa106ae0d3c6ba4fa19b2e0d346c04b399f422ce41ab834f16692ce67d08b45069a2ce27d0c35b06b20d446bc4f9f8da2194c05b437186e23e766f684409f3715442f34ea19d423aea51bca37146a09d27ccc4050b3d3d5e7ab83329f2f12842284f958b96141a7c9c4b5095e05227c8c4a1025a11427c7c4f30a093e361b784389f1712d47ab8dea9f1305e406b81749f0f13cc74a4f8587a6119a765cb41069a2cda6f7c29f03cd03e602680f91d951d0e2798dee8e170f1420a87428be30e242f8417f865605fc012448d8b0e1c2c2464f83826611527c0c28b04e935be20b8d6e9eff01641d083471efb3b040e58dd881cb039472c4f7b877e3adc3344ebf80623afa7bcc0e7023202ba7bbc4f31d76380479f4f759ede3aac3354e519ca2141a7b9cebb0df63dba7b8c20b1d5103960098015028e048c0724f6f882e0f1408c843a9e33105c78c4f6d9d4e2c8a7b5c21109ee05ec7414edd896607c476e4f698dc21ca277dc07b1df510fe2e7811b087d3a1616882d502f1313e627834881f300e407c8e849ecf06fc0ef450d9c0214327b2c0451d893d8e2798f3a9ec3002c0334f5f89e60e2c3544669870219a27aec2010b9e3c62669c11b19a53d6e2e082aa899b13341a44f59822e1d4a285c4f503ea142a093c07b024d39ae18b8e6a9e07106c7814f4980623bb238bc7170e8908961c582249cab3d243694dcb896a3d22112c4c7095e13cc1c183330c6e395436982251b953d4e2798f529eaf1b4c23f85069eab12d431b4f53806612d40ff86369ea308ec11f81ae9d7b00cc75e4f4f847608fc2a48557097206ba0eec1dd03b609d27a6c0d704e939c636b83408d4f17cc3534005895e13d40fa8e71000a18da7a5c4f30c6d3bde20b811b076539c67788e711ded3c7e27b8f1e9e9311fc6ee4f3f84023a1a6eec1f51bb93c662798f189cd708042e58e6b0a153cf60ff84f51e7a1422332c033096a1994341818e9e4308440fa8f209e7b39c47514f3988fe14322f8c0790be13c867528e710cc9142625a81ff0a11376639d8dd91d813c7e10885249c9f013401c8e4e9e03013402c83609dfb08ec11f81b082b301540ac4ee3882e105457c4a599d76198c3354a5794b20f141df8a5694b329641e18aa49dbb05ec6b94ed78b220d22752c17b1dad17c620c86a8824f105427b8edc8037049c0a385f100360252742c1dd00d939de1d28153013139be2c082509c77150c2a784be9bc7164c071827480a30e3c0284d7380663c020c9c02f032535be0188ea49ad30e1473b414583e60512281c36f0a0507ae1c181ea9ac30e047a44cfd893a33f20d6c38d035919a6016866889a307d426849518ac62542332c3830cc91cd60188de2846b08d439a4d5785f23a1237fc3950dfd21f6251887c9a970e0c77e4d1184fa3c8266bc2f91e3d1d6e08c875a817715f405d4c8981b6390a627c5931c75309e2b985a2977b13dc0f64b33869e0d0254bc421024e1142233c41508cd2a562c084b88e070e541af8e788d7f106c24c844e8ccb07fc7714101820202ba14ec209010100de01b8e6e83d70f0c77e41e98e0a37644f94151853a38fa084c4c71ca901060848c891c0e309c04f81e906960104599803500620db41af81eb022a355c6a586d9078639746b084171d760e0436586d11bae194c6f6866b015e10ec09d83f30e0a2ef4046815083d707a40208b33069600d43668e07184e3aec72e8d6083d3042464480411666191c6b084171aae07a401a836d1c0e317479c8c271ad2) (ReplayFast.packedGroup 6 0x93439e88db1c8e3ac244ec90711d6238c47c824d1205225e22b80db112d09361fe861304990eee46c8903057a22f2191c5630ad2240a0cdc169033604dc5134305850e25420cdc28f033602ec78e8ecf0c5617b20cdca2914320c14512890101420304147832302de05a444e8e2112c222e40cd890307fa23e20cdce21077623ec46188f70c1a010415e822b1176066c45743bb87fa10c444d89050776183c22e8bdb1cee36da45cc8e5118223ac476860f008222e411588ad0337066c0ef489d82d205bc060889d11aa225447288eb11da183c22e8e5f0ebe1c3c248489d82d205bc44e8e2111e2240c48388c911f2238c309808b1b4a39dc5e948f19c4223c447d88c311ee022c3068e6517a523c62188d9d113f18643078904913b227c44e88990c1e10c46ce48e391f2227422e89069157235c4b388f8864708ec50c826f06451d6645588e28777226c04588c6849b16643ac8d56832f23dc47984e7115d05fe0bf8433086a282a0bfca05086e286a088c24d017202fc11d81c102fe0de41bd8d010775021608a8a15022223c40428197004a0dcc1bc847c9453381c08a8a2799ca285250cc28f14312896147830314333e042a08e0704a523c614780b911e1259e15e88ba899b184c483439f91ee23e430688fa80b7016c1cf84cc92c3235446c83fd11ad253e1bc844e917322e446a82bd11d503c623180f091eb11ec44b803691c3239c1fe88f509c222ba455c8ab09be13ac45948ab9156138447043bb877617142ad49018b1e0c1c7c045918c26186451541cb860616440e58f8091c7238c45a84e31201229e306895e9143229c45b82bd114113a6274894e91e3094c2a380a489d323c426d84e909ca259a478c8f109be138c4b148f192c213ac51248ef9202137445a474b9452289c3078a18838f071c0e681c08143058c0b48d47060202843a58e1281430dd41bc80a0912f225c47888ef08c623ea478c45d08b623c244bc899112e116444f497f80ae25fa6a3c28f0602094c2a182a68127015c04941c1817e3d1a0dec1c10379350e01483c11ef133462fb834888cf0e3409e848508cd32162e48e72990314ec0394c239cba39b47544c1f807a397246fc38107c50a360cd828c8d7301ac70541bd837a0092164c17b053e3eac164822b11be1ae22ddc5bb0c012ee61c08126976b0e9c6f443e382323ee202ac73b012a01541f14707976a1c1c5844bb583a607445a7464989ee1922597c32706c12cae2aa854f08551c9e7ce87228e130c9c1ca837e8d07010465b829f1a7510a60c481488143384c15380a108523b62336c3811ef5178633687268bab1cac3418ddc8a27175428985e11e89119e1e9866b0e12119a4f7c09f022e02ba0d6c34d03591d3e04f8645008e0e34789447987aa0e940a981591cee126c3a783e108f122363a98eab0c9d21ee097820a8e9f15442118fb108f911e623c847b084a3ec23a1c74f1c910a361468f1c85430bdc15046c384ee1b0c4fd46f78dee1cd60e8870783ae052237bcb2d03a62c1236fc3811ee91a5e1a787428c9f0e047b7464587023dca2f1c3811add15be0f885e2849715bc125452587021cd2234c38f08d113fe03d8e82895700a4322448386fa3baa204c5bb06fd04ae1aa8f6480e7120c5dc807301362cba039c0730c8e3572039c07306be351c6a98d6b06ae120c5dc812b0d961b5c2048a03008214e46b844099aa635ac1ab848b0702381c5458409184504ae75d84fe80e7354c6b58357095612842528d5d008201cc1df859713de04ac0f244ab89062ee462e80370722354c6b58357075a0e641ca8d711a8e131c1098a030dbe1c1c29286471c0e0d9c6ae888d1d3d120e241839b1aa635ac1ab84ab006e3c4424d8f01075912ae6ae84ab165e19a436586d71eca351c39d813b028e321452c84ff9c0e308a255cf350e0a321409d8a590256308a241c4830c8e2cba241c05d073639e41b08f010e763b041ea814d09060c9c295852f06fe0d2420e83de89073b041938dd903960d241ef85510aaa107427f44099ee63212081c485095502361078391027a040a044c4f31dfe3b4a01bc089176a10245958705027601341cd808d06960eb42418cd11ab20e0479a803719023dd460f4409811a0d646a7408d81122ed41cd8cd11ab20e040468b2b005a381c0728c1f19020f1475d8119013e21ec52c86d30da20c5409d86970ca6025404c80af00260834031808103de08ca046c089176a1c1409d8cd11ab23cd46408a591c0e307a044ccd11ab20e0404d8b2b06da381c5458115183e3204018809f08121b643278ebb1ee6296436884830112023432986ff1a863c4c6a7464f81362cac1b6864f02d61bfc6b1464f8696026c595803500de014c6b144099c0e307c04d8b2b1516320404f8cd11ab200c41e2836d022a0e0437b864f0d9a3dbc0578ebb0812353a6b2c1d307023b726b1cd43069a353a668ccd10c8e2caa685c1ef1f453346668809b176933466b18d0b1aca359c7038c1f00523aa472e81ef002600f46e98cd1041a12cc75281d51f49359629b8d6509a2342a7c7c34b09060eb2370c17302ea0a5407d401b8736006a217c4af09e60e0c38f86cd0dc210bc7c74fbd8b92173c0204e9f869a121420a8e9f0db23b140008fbb14ed3a7e37b8e9f1f7704541b64fb9806221ea7dbc3c3077e)))) (q (q (ReplayFast.packedGroup 6 0x1524132855904d2317432384a50c120f942f78633062a05a411983ef0d2a2a945428bb9154d024655c8a4b1536084c1b681151c0e396462e8a5b14ce024455a41a380723d420cdc181041505fe21a85d0828303ec1338265042215bc10d891f125e37cc28d8695125a1844119412184ce099412d8269095e28da07dc53701f6048429c88d3153a2adc1a7836d022a00d4133826504b609a43238e071cb204bc558827514d20c941c08fb8824303ec29c86471c0e15642a483c70aae12e44f8836d11a600d4133825b024206c416f81df14ae3e4c4aa823113cd0486132825b064a39640bf812115762a845598a61028229aa0bfca9114aa2a4c5478a6302830e141a783e2824315642a483c70aa6179c2e5831714ae27a207dc53904b6099c0f180fb01ee04f409081410136066c29b817f156d066e29b825b04ca0c942a98549047a08ec2f481a500e505fe07b825b0a9238fc29b8ac1149a29ec259817e828314dc51c412184b6099c0f180fb01ee04f42a48e3f04ca09a40a08a3d146e28bc258812112c5050628080f70aa61524132825b047a08ec04d8141033617a419281a3034b082c44541a38a0229bc258820b1245066e12d85491c7e066c2688a8c833712bc4b1817f0b2e291a0bfc9630aa60994097807f1cca004c0a98dd30c0a14bc4b284e90c260eac4ac4141829200ac54383831f26175209ec73504ce099412d8269146e074c51741218b2e28ca07dc25b04ce078c07d81118aae15240d584be81f715242ab84b881ef00f47a840c1947e29242fc8a42817f11d418980e30c0a15441f240b985f60344321407d9e220872027c04f05b60b7414780b901f602fc03e40b9809e0b6c4f040a1827a1b7a049c21b0131022e1e283c3192d02161df83c517dd013e147819b02d2013c38d8a1503b603ea027c28f033609ac192862b051e066c13583250c5e0a3c0cd826b02de022c192860b0142013c049808513b227744a0843301ed0216045828f033609ac192860b02c605bc05084370172275c40a8913127e08bc1158983133e18940e481c513be07040608a1504a60f9c0d1854713a2021439640b9811610dc147819b04d60c94305816302de028405c893d12120ff40608625128503062d6845d05fe123205cc437051e066c13583250c16058c0b781b5014202e4060880f045e08ac4c08999034a18940e581c9038a274c4ed89d50382139c79b82ff142a094c39e81a30a8e1c54723808509963ac419c846307ca273a060c28f033609ac19284370c1603da05cc60b01ee2442049c04f051e066c135808b064a182c05c84370ad20afc08887570ce2030404940db85ee0a8a060c0a7024102e611b804f01160a3c0cd826b064a182c0b1816f036a0304510895d10b6246c2c28563050e0bdc07f817f017e02e40e38a1f09c2166c39e87450e2a19cc321868501aa285c0d48251030205f40ec80db0136115c0a041a98a8e16041f08a1b0672132a0bfc287051e285412981810b02286c2738f370e8a1a140ec810d80ba03ea060c08b009e10cc147819b04d60c9430581630182247448680f787fa065c18240c18116013c219816902de030422a8163014203fc07b896b07fa289c0868c9681ef02840b1816902de030422a84330126043407b8af703ae3292049c169144d013e045828f033609ac192860b02c605bc05080c1009e282450889cb1232255c07f8093057626340d28a0b1e6e1cf47238e5f0c4a284a049c60b0c4a284c72f876119ad013e147819b04d605a40b780c108aa022c192860b02c602840278953140e24544e1855f05ee03fc15f85af1c921ac435a822f0e821d5c4c48f37022206940bf404f81160a3c0cd826b064a182c0b481630142030421a804f122e272417b80ff057e16bc7248c7f0d6a04343ab82530aba0442027c08b086a0a3c0cd826b064a182c0b1816f04e60284060823b0abe024c14381a909ce138412682bf02221d540e981d70e82333c594859d009e00e407b82530a8e1604443862501090936060828f101627144e38581038e094a0d4c55f086a182c0b1859b0e7a1cfc72386e90222243c31289cd0333117417f8eb082230afc76d4093921624ec17b80ff057e16bc3a18eda81170a3c0cd826b064a182c0b4816302de0284060808b012604440cc88d5112a239447488ad0abe166c39e8e471cbe18944764199851e066c135816902de0444049808b064a058c05086250b8e0c8c30580c10332224c46e88d712c2236417f824c8333171c19185af0332226447b88fb115e0bdc2cd873d1c8e161c4fe8521112e1cec10e822b1185066621881991136241422e8e5f0ebe1c3c24741998862171c19183fd0b32065e3a3870f09250446049808b051e066c135816902c605bc19280a1018218ac46d88eb0646189444e4093851e066c135862f0649022e6f88111051e066c135816902c605bc19280c11166072c049862b032e115445a88b9114622dc44888ad08620ff40458bc882230a3c0cd826b064a182c0b4816302de09cc05080c10b0239bc0cc81a50352094c05c8df102fa18943158897022207343ac83a90e1a0eec450470d91ea00dc1f0842308f90eee47383bb11562384182870d092122e6273822b118922d6463822b116922ce45988ef11fd22ce45c88b109b222ca45cc4e109ce23f2126c45d0b32) (ReplayFast.packedGroup 6 0x17c421440b88161796703864703c9102e1b983ad081617941a58379003220fc421805f1e4601fc7038e59025e367408a8c3f19420104154c38100620aa2205c019003e33d202fc329064e102c1f8876f00be20f22f2c3bd06f23c8c2f245e78c8e179670380cd819a0f0c1df8c488bb30eac41745d1800a34e22d3c787100e0afc41445999dce10422c0c8830ab30ac416188da8aaf113406184508a9b0e0420a848713d514761c08eb70a4914166f88e0f0195139e7c68e9a89ab146c31385ec89970e2c3a841c5853207120bfc55f0b5a05fa264c7f10c361fba25dc61b0c2a25ba12bc2570dc5128e2b18f98891f157c30c859c81db0fb406980ec891b038c2ec444985d211220cfc19f0979112622486291c5d11d628e8e9688e3112c6fc42e582160c2c09e42d587e2233a146c2e50519068e16a81a288db106c22844458b16096437883d8886710244fc413f81fe04fa05cc589037602e2214c7170991108e068873687df102c2cf43bb85160b6c19240f381e6013a1d4c0331e0d07a64f981bf03d1023620c808c86eb0dd41d641c5837e07121c3c4af06ae3d5a191c4a31d250c161a68ebe8213074c08441cd89aa197c0e68dd285f717942ef853c85df0d3c15142d98da237b4369847f023a173c220836f0a090aee20a85c91da1094e2be82528553027c20b83c51d761b2c3688dd70ca637b453c42a58b6a3982151c4f503ea3bb214bc471114904fe17b8e49027e09d633c86b284e70bbc756426988363c2a133c09f1a8509961c285c91ca2321212dcfbd141509362d780da84971d6c331852484830e5c211837e847b083c0024233898e08443ea4221882a0e1475385c9090e3c5439141cf89ea07ec74341cb8012019a064c46d019103c62b183eb01e21a8c2ce41c9852e38fa0e3c3071d1107161878f4c838315d40a841ab8496387c07641a981a603ba0d2c5771c49068e08582a482831584206859e827b0b64154409382720e1a034c445078d005e0498069002e07c45434017802e024c0a44121825e020a00bce05024201a40f7826704b6078c00b412180d203060f789f08127024c060812100d208040f785570a92099c12d855913e2078c00b813d14de12ec041813502723e4c1e68a5314ea0f144aa412180d207bc133825b14f6005c4f881e28183024c0608e0514d9030604980c081f70e2c263804716661d3478f40c184b6152429d8e3f04ca14dc03481ef04ce086c4f881e31c0a29f453f813d042224ac2cb8a728127024c540806881273a74034809303e22a22049c1ff00d1005e2ab8549047612e400b409189ba10a2034c09100d20484760409180d20e6c07d826704ca0304049839b075a058403f826704ca0242060c06901f6099c13280c106c10486133826501f6086a088c9470d12184430d861d144503de25885d48183086c4f940918026086c04b406980d2099c13280fb0442152412d8269022229040608091157a14ec71f8ac3155a165c0d5892b03a629f2048c0c101f601a40d481110122290413382650442096c11e823b06da27c407b84c7125226744ca8231134a0b7c192853b0c5601cc15c89bc81ef03040d4809113ee01a413280fb0aa62a7429d81ab0c062a845418a711ce20502060c0fb00d206a4088809113ee0304520807704ce099411085010a7a03dc1c9836d0242191c545812f1532299454785cf070a3c62090c4c71f6a24a42758231137618bc4d240f78a02099c132822101ee00d47a740f78a02155c2a484bb14fa074c2588926818306a404889f7022201a4133826501f608845228a4101f6293c263823d047624a44ce899512ea074c51f81a3095a14645268fb30e521c7c7698507070a0ae4060409183520444034826704ca03ec11085530a92096c07b8121149a28b429d81d70c0638fc5288a41125e024449583ab0c262492090c09b01ee01a413280fb0aa628ec51c853b0c0628f451881ab027a050451740f7822203ec280806904ce099411085570a92048425c80f6824303ec0e081a5013604820d2c0fb038214042a48557097604f40d289268383293c7c38a2c835303ec2a641119496044404d8a34834b084c04d8a3a822306940d4811083630db443d89f0822301a4133826501f608842a9823b1572292c0a48213036214ec3018abb150e05041188111134606244c741b1842605242ab854909762adc25a89270462268a0d4c0fb14820694133826501f608840d480fb1d3a0c8429e41a98292155c2a4826504b608f411d8325152614ec31584bb156e12d44dc899b0572264a0d2c0690072068c7d385191e9d01a6034825b04ce33bc0ef4091812206944b889ab0a3213644d341a589b6137c4bb8519136d02464d489751376146427289b480d3096c03482671c0a077a034c0fb0a9a096c13381e313ee077c01c82650442155c2a4855904d2090404883ab00d212e42d383e11dfa067452087ef0fd61fb43f487e709b20fc4555409184b6099c0f181df0122067c4f8409181f6073c12d826703c6077c01c854d13ee024429e8265044209a40d2862f03522af454f84af069e278c11689a6835308f411d81a9153a291454784af0426268c4cd82b1132506a61a784c7135208b44f241a584ce0994110825b04d2069455e8a9f095e0d3c52089a6834b0694526869714890696109836d0aa6)) (q (ReplayFast.packedGroup 6 0x1a6435780a90eee058c0b487ab021e1e3c1268e33102902a609f886f064e02a406880d30f5602fc42740a98d4218fc0488827027e21bc400814110b20c1c0a8827b064e03a407780a7015602a41f988430f1e213c0f28e4302660984192415180ba019459788368283059c0b6816f0f561e3c3bb82c704f602a412486990d5e09343af8814827f024406685f30282184c0a8860d104e04fc400816702de05b43d587770f1e034413d80a9058e0924350863f01d201941d58836827f050404880cd02a2183441385f30c26033430683790042059c0b7816d0f56043c3bb878f01a204fc40a8301059e384a09fc5ad06520c9c15f813f08ae118c1ee884e83430ca43884151819a05042f9832b064e06840e1886902a2211443686130032007c1d5867909be2ce40378c89061a0a420d0c141019a17cc30983ab0cf2006400f8327034105460a080cd0be6184c1958019003e0c9c0a881c3075619e40d0c07116710546434814110da03342f986130032007c19383ab0cf22ce420084df052201ba0a0c3cf0be60244066888b0306207433980d58756208c196881a8123033418a80910be61844445874d0756060c3398839108a0cb4431409182a221c406680910e3e0c5443682830342218c443886d019a0ca419384e5065a21140a0873d0e921c5470c822908de1eb4774881701aa1ad442840d58b0a0fd406a8737019a0cac19381b509ae198c0dd833b09920f6422b8ede84531484299852d0992198c0dd86c8828313942b083270282167c3bc83f5191221420d0c229019a0c54048815110e21c34331871f10da0a0c13f81a10ce208d432f83110a663ec4303846f0b7e115c23587ad102e2144178823707ea0cec06a84448453033418a809102a221c438f886d050609fc0d086710452132211ac1b9036e198c0c384c88343033419583270386198c0d081bb0f9a13220d0c86d019a197c19583270386198c26f82350566211464481a1061b0fd442842b389be1004148c3271a020a4211ac86d019a197c19583270386198c26f85850ef210340d0884509461d2411a82918a1e214211ac32708d602fc35287ad0846205a0d0c32b065215fc7068e1b097e146440b818103420acc11a880284ff024406683ab0e3d02463398090830700641948021038215d4786844705220312048c15110e21c344348e210792200c431802300321f240d7809082a3033430e8891061a18e40a887571f62150c2d1871682a318e4448830d08a619cc1d581870ea21f3c18885331f6211bc30385430b5616fc22b81510b46060c33a82f10eea1ef4420876f107a202c13f81b901a60fdc3b64775865a1f0c42f87751096204413f81b901a60fb43b6c33b046e11120c1c7bb105e20cc3b68831101220d413f81b90ad2034c2c583af046e0bb40c147519076219419688468e2f1d4442a86738e2e19ca3a8c4ad0f82008c00c8e210e1a06bc3fe809110ad114e1948575088e114c1e34673984e19ca38bc5190ec1111e19484470f2119d63d3832d0f4118e6448830d045a0f2430dc2310f650c36066861b0f1e18e440a874d061a16fc76a8125055918e606683150c721c5c066816b0e3d18e611b8315019a186c38f874d0ea2224c3d582f10502034433a8639112f225429685330cc606ec2644895836a0334195832709ae198c0dd81b9099219c41888e7e8ea3033419583270b12162c331884f0a5a135c235826b0c0d19d6066861b11261eac06882f10e9a19d444a85331dbe087422b8750912b0c5411684c8912703340b0871e912304543ac488b8eae20ac414860f1041221e1d5865e8c2f185c747474d8e9a186c30a88709107163c2d980171ce921ee2bd8329078d1f561958a948ec30cac3b046178c2e217430a88588c2f187c30b886e8f9f0ca419386b48f9b0c442998e7e8f2315d41e347618ae612e2229c0cd06f2006419480210f22114c30d878f038238842ba80c5818a0f2a3afc49b0d490b2601180190af20b223acc01900fd1c3619583270e19184e3ac861310ba183442d46138c261864438475990da21bc3078858830f0cac193852f1b9d06163e68185030e1ffa3abc75710e2185c42d47578c3a184442e471f8e3e21b430f885a87d70fac42447558f82185c10f87ca8ea3021c0a140698af601a23a6c86f0c2221b23a1c0cd1052209c3068619105611bc41047238a36020238fc61b0c3a216238bc7770c361daa386c52d099d1bc612f8dfe8d6b11ac1ee46a38b1e16cc73a4695904e136441144db90c6136c41c44e389c2138c41b4679906e20e4306883a899313243f146718ce21f22339c32b004600647958573097d198e33188688ce31ee430d87c68cc7219c30d88248cbf206c41b861b10710b262be81ae84ab160c12a42bd845a1f92159c2bd05660ad43ed42bd8f9e0af441441e78032020416f807e831b0a7c0bd82c9046208b40c681e70cf5179671080ca819b03342f245d986e60f8e59783ac819b128420583e31c0e0c9c59f80cd0bb1180e7c986368bf304bc03f42a9822e0aa22f3c3611cf1179619383e306e60d841d6440b8032381c72e81e487c70f8c2f285e687c7102c2508019003e367403f8e071cb20e040b5816d187e3284037834b07c5179e00c807f06520c9c205849b07ba006400f85e702d620f4036876f07920fe442145e9907e) (q (ReplayFast.packedGroup 6 0xeac069885107ba0f84071814f02b238f43f8817702e637d416f82270fb5034e0678223064e0eac42d8b2f00d61de402e832b038621a41bc832901a60fcc0d5886d051203bc32c865b0cc238643a481b504e6216c1bc8329046a34442ae88030796155c1e3427389b2218c2bf83cb1f220f1a0dac86d0512216c1f980d30b120de422688450ac60ebc4a882e7036a0f5c305861308ae121c2628091060e181455185ab0dd906ae597806b0ef200640108e0f1be2222428288451006218c0d580ab12f9088e067832b064e070c41c8273044621441fb83f507d21de44368cff1089088e00c8329003e088a139c0cf10720cac19381c310d20064194801f04e60cec42882239a0225e4037822284e720e41938d7909b6137c444886c819f01f425280ce8447098413881e283bb17a40ee840507fe21620eec77300be1dda0cfc19f0ee20bc43b7419f833e0bc41f9883e833f21241ff883c829f0de41948373064e0f741f080e308f9042e13e8873119d033e1b983ad064e033c0358360819f0dcc03e85390a760cac19381c306f2007c067862f0c4a0c7419081db0536025423e822304e6053c01b810b10a6212422e87a2829f0dcc067837900fa189414d847d04e614e418e801f012a088c29d862f06560c9c0e182bb029e07740cf87d0829f076c085840b029d0aee00c81ef01010a6e067801902be01fa14bc329064e038c1f2427386520c9c1ee41dd909a214c424884f0fce212c3d1852309b211746e141db865615742af8567097221820a7c379089a1bcc6ca85cf1b41042e085877b08b21dca085c1a900fa182c0a7810b0e7a1d1c723870f03b6215c42e87e90b5a0aea0edc07d0c16116422d84930f5e10d40af8792835321bc22c885882170a242ce40cf80fa14e419580170652007c0bb80cf0c660a5c2c78313021606a422b8f110bfa052c111855b0aba0ab403e860b03b6053c13981dd0b3a1d1c3878491058d06a603e8539019e18cc0bb829702160dcc1d6853b06563ae478d854309721f340ed82730352157c2b3886084e70a2414088268353076c0a7807d0c1606a42ce81dd904e08b43f741a9829e0c9c3a3863f0351076e3b587730eee1da43b383f1056a09ca0d4c1a902b701741b0414f87f20fcc42c410b903e08b43e687e6819f05dc1b9807d0c16005c1bd837906560ca4193858d0536383c311844d021617142ad855d0aee033c136826b061e33f41f081df03020bd40a78847107e1dbc1f982bc829f0bc416982cf01a61dea067c373075a2cbc0bb807d0a72005c0678a8b02b5033e0bb807d0c1606040ed81dd0e4a378c067814f04460b4c17ac8530ee2207c41e87fb01560b0c36142d385a60bc441f83f30edd0bc61f683e70ee50b4e15e877b108e06ac40242bd859e0af440e42cf857e0b1e41082c1845a1fa215fc459086236520adc3790652007c1b9832703be3d9c138809707c211dc0ad410b82ee05e4185810b055a0a6c79642bb8a460bf2159cf2904390a5e19483271cd10a4679480968123024403e8828827f01f409f887084ff1ed416187b884d337c40d74169823605a212cc37d0a61058e08e816280bf0ff402f424d85821562124c133064509061c282ba846b0a241f74229865209020e7c385039d079e24b8268836f0e1464241998c1e06620dac289094506860df86b883270ed414b407d8b8e01f20c5c3811d4106166eb8cd2830701ec7b5416f80622afa0b4cdf306d1059e019840682cb0e0453b4163870a1c2a08fc3851eed043e1c186ea81ff0d641b540ed87061422074c3831e79036e0ff8664817f07f40c940b9830a1f0c3da818b0f6102a60db81b90fd901f603e8e21012201f405480b9104237ec05f87f7003200843b58f43103a032c21883ff015630d205fc07d01720de47a1844c817304fc04880a9105601f43e7881f0eb212840b58183003200842f28183103a05ac3b583ed0ad2033471087f704f603b4055865b186a1a6c2e68e408153393403ec0cd00fa186409f8091015220ac410875f019a01f430c80910152208409f882b0b0a0c9c403823701721d0c05f81650a6614b440f876b0992198c06983f905120bd40dd82590c7e03bc07480650cbd02e604880a9100e033403e861910421e7c06d816b0ed6034414480cd0122161405c865901d2197c2068f3281d3033430c83ab104102e606882f7046e04fc048882b019a190c44a85330a5a132405c866281b702443cf88070b5e1e1c2d380db01fe1ac4359869d0cde047c2168437103a03a43b581a10fee079413e80a7049103a617b8237027e024441580cd112e223a054c0cd00fa186400f8373112203a405486130f12057c04a8e2d0fd2089c11587d30f820b7c6fa40a98b0a04fc0b3816d02de1df43c987850ec63c9405482890a4214b43c1878d0376108c38c822704563c9c3c0877f0f1614640cf40e9827e0de4010816302ce05b408780e90f25058e06686130f120b4c76a40a98a663c9203ec13f0122209c437830701520eec3ec801f044e1fbc299807d1dbd02a64008091104e04fc43780a9055e0ae46fa88150f8e16fc7d8822b0fdd02a60488827027e21bc400856b0032007c05481630eee09ec12381e71bea1f1c03681d103a62cb20b1c09102a3209c0a0c01902d201fa074c3071c6502a60488827027e21bc18383790042) (ReplayFast.packedGroup 6 0x32c2b881dd045a14e4267805f0fde1f7c3f587e50ece1fb405584d9021612d4629405f819a06a40278019010201fc174809108e217bc2ae85710a7208c443c81dd1d86057c2ce87470e1e124402f81bf01a5057e400815f102902460d481a1012106a602780190e4506860278019010201fc17484d5034206a40af8800835316e40cc85530a960a0c0d1873d0e92391c363822d063208c40da41a1809e0064040807f05d213542dc81990b560ca440a87f503562064467873d1c8e161c22b84590e5a2032048c04f0032020403f82e90bde15c4048880102be20540c3c1231c2d057e13b886f056227ec3608e471aae397c22b81a902be1eaa048c04f0ae2157400c807f01220a0c09f859d0e7a1d2472386c7045a061c0cc8319046206842a48541036b0ac43da88050fbe397c0e2879a83430dcc3f087b703420eb20c3c04f003201fc048822d01020cac19382e51d86061c0e1861a8357053c43d880d07ce202a0d1c09101e6233c2ce85630ff1066617982ed1031030e061807c83130bcc39e8e470b0e08c402f418786e60ca41bc847d0e5a0a0c079859d0e7a391c0c48187045a1fca0c3c28305e611640c385fb1082148c3f24189845a1f9a0c3c45901e217ec3d485230f3105fe1748e2e82ef08b411887550f65057e14b884e82a30a5c406414188ae0a5c05440c78b2a031a09fc1dd01e717a468080f281eb21641f3884e81e70ff41f540ef84621f02063c071009e220c30b40bd8b1a163c30b40a9903e1164415405f80be1f2a034c32900d1024605e857b00fb0ca422583cc80e3006403f804f0c56013c171801901023974717406b8ce60eac3e1832d0f75017e0d5845d0f29013e079807d00d6006400f809100da017468080a9009e017c316862f01de37c4260855d018e01c41f387bf0462207a038c7c110aa1ff441081b909ba062403840c780d6006400f809100da017c67f807d0c5e1ef4118881c80e30b0c34f405f80d6017c3e38019003e0244036823102a1013e054805f00d6006400f809100e201f429d80f30696008c1938539075603d40a080c702be04fc25681af0f8e02440358231009e209a0afc09100d6008c00c80ef04d104fe1bc832b10b22184706844d02be210a07ac07d00d6006400f809100e214e41d5805f0a7601b4680837906e603d46d684af027e08c40d18827109e18940d484771b4504fe048806b027d03d6054806b0032007c048807100fa14ec193805f0696131c6bd84af01ea04fe3e380ef0f8503d61938d7b0456001468940a980be01ac03e80a90f8a219c3178231104902a619583270a72133a02fc0f501e601ac00c801f012201c403e806d00be1f0468087bf07e214ec195802300320ca41938539099e1f1405480c7027e05dc3888e0d035d05de3e083790f7a11340afc4311b2d04fe193832b0a72133c3e287c10f7e0fc42ca853b0c160de41b984d902ee1f0c3128e0d08ee1f2c3de844d057d031e0a48ce9098e3362054c3270656133c3e2834b0302050425e815e80bf08c407a837906e601ac00c801f012201b4680807d027e189423b832b064e14ec29c84cf00be138442b886b109a08bc22c83f11b42368c34b8d7680bf0c9c195807d012214e4267813f050e03d4079855f0c1601742cd87450d0a017c0ec81b90152215c117817e80bf01f40358019003e024403885390a76189407a859501e6182c1a5806d030212f40a0805f10aa08bc0c480c70ff9017e680832907e2017c425871103121fea0a0c1811b4e36a401981ff1e9504fe14380f50b2a01ac00c801f012201b468080f300fa01c41a5805d104218cc40f822f04560fc43f1848f030e14cc3a288250d0a06e427081d9030236a429d80331e96369a07ac06b0032007c6ea809081e703cc414806b04621f22079c06b0032007c048814100d90246079807d812204fc03e806b0f9208ac3f885330a7903ce07a80f30331068e31787611045066607a806b06e60f8c193832b0a72133c3e2862d07561f1c26f87ba82ef1ee43e487c703b60a0c26c859d0f861cfc25e87d50d3606043da8177048d03d60cc806b012203d43e480190a72068c5af8ad3042608743d941a381362f8c2fc8e5d176e173c5ea419980d6024407a87c90332006400f8373012a14e40da82970f7e068c2fc8e5d006e36c42e78dc0834711640d187cb0c4a1ee20dac01f1e2106ae22b8459052e1efa0d1c457052e1efc22c87cb0c463ae43e387b707e20bb415a8eac83331f0419383ab16721eea0bfc60b0032061c41287d70c4a18bc43588670abe166c39e8e4703321ea40bf8d571026068c03f417f88ae116414b884c81eb03d411883270bb20eac59c881a81eb18c42ec40c781ea1f4c3ec87dd1e6e1cf439f8e470dd206643cb80c7055e0b740bf878081eb0b6c10540918a761404035807d012204fc3e48307045e08ac3ed87f1077614640c3880310c621a413c81890ada137425381b9096e1c4c3208687048e0764157806301ea0a543bc415f89b21f0a079cb2f064e0cac29c84cf06e60eb431684e3106a13ac43340c7803200841458251049e057c2c180f3018d03d671c813e809f006400f806d01ea013a085c565021505de13f87c882e70cac25f8e05097103be2b98019003e130403640d3803e0dcc15940cf85523272035c223019e0ca41938b2f00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1922055c3810155016e13883df00b5037e1928170804b037c0124223994230fc1548d9c843f160446588d1056a23320f6c689114e256a0efc313009d07761cf889f099a240a0edc5931dad07664cc89b3057226420e2c96b127e0ae449a41c383e20ea20cfc4b3033d07061ad8d64837b170c15341bb8c3a0ad402041b5836a25120d0c11b053e06820dcc11d02c906d64ae861112bd067e0cf852481230e0429286fb012106be1e2851c835704746b04167853e059a0d4c487082a05961e2803102c9059e0f9811b059637bc35b406b822e01aa05fc02f048a02fc33f80b481ab03540ef415183a607f41228166829f01ec0a7406b83e201aa0a7c02f02f60a7c0fb814f013e05420d2c6691d6604aa0d1c11d062e173473986bd01e106867d486bd0595067e6f280be833b38ec595842b0a8e12fa0cdc3bf02c90666766866a832f0b1449b40a5877202920c8c3c5069e0e0475b8eba83130efc257832e81e708e40794187882e10fa0bfcc690db104f627e813c82ef027c08b80b482e704240bc413982720db20afc4c7016d054631d836f13d9053e08b809f00f205ec14f86350cce1d4a0a0c1231d8d041614f8104827f07fc0fe8072827b109405e412d841a1a9a085cba90ade2f92084c28b049d03d62c4858b067903ce11b81ec8007091400140f183fa09142e682cc81df01e478240b7808e02da076c0c70855006600c843281d7006415240e18032038206ac0190379034e00c8bb4819b006472740cb8032398a063c0190b69031600c83a28187006429440bd80320dfa05dc0190339009600c802481730c4c239804e816f085427b84ca816307dc72240ab9d6e0cba054c20f01d102461e2843a80fb105c00784fe80e3170c155406b805e09140c6406980660422031c1f70321017e2c18e2a800702dc00180b0809f006474484090c09010e20a8730804727d47d68c3a80432fdc039811b1889007e6a58e0101d90066027801f0042008c00c85a500d208c40354019803e128420580430042013c00c88431c46018a00cc40b0086008c01080cd0c2a006402f875080330064010804f0b6601f471b86050a6e01c467785ec80fb126c00f407184d6134a00cc70d0042013c2d98517002e1a8c02182c909d20524010804f0b66145c00b86a3003215f400f80b9089201fa034c40b01a6008a031c837065a218202fc04f0af205ca011c01f00e2013c011857b103a15e406a40238046010e1d5801e804701c40b98823003e013c40d832d00d22072010c04f0c52007e038804f00fa007c0668627104e01c403e801f019a013c02f85d30bb620841bc832b06520dcc00b86210ab6164c72d881f0152024200fc0ab00e201f402f804f06560ca430580bd002e010c00f8617104e16cc351821f1c5215ec2be87e3027e1fdc411882706560c9c11587b90386209429e8695094e06ec29084291a21007e305804f0ae2007c038807d018e209c305805f06f2113c0e08178803f01c403e804f0b4a1ee46fd876b00c6006400f806d01561d84411805f004600842258e21103a1fdc0d780cb1c3902ae02f8071009e0dec19583730bba033405e80171d2101f603e8071009e05dc11685a50c2e087c3f4861f0fdd01f602f804f0656006419480cd0bb6174c00b855b00fa112c03f409187e22aa203ec05f129e0334048807d0b2616342c780ab01761ff441f885d1092216413b80f102ba1e9205dc0cd0b1a024403e805f085a013c05d8283032e068a05dc58f0b1a09bc010815f05ca0c7c09e40ab8b1a164c07980f50bd1024604883791e46017a048c07d00be013c2ed80190652008422580c480fb013c02f85d30bb6177c038832b065208ec2ad826304a601f4048844b02f10246096894e80fb0de405d86ee80bf013c00c808100be08ec2be828d0d4601f404882310f95024603e805f009e0064040828d01de013c00c808100fe017c2be807d01760a3406180ab0122034e11887bc815708c43b24091809e0064040807f05d2017c2be809100fa06a42f785ab04761a8c146828103122544118804f00be006403f8081051a0ba426a87c680fb0244027805f047615f4351801900fe02ec069807101020a3406182e9104201f43b5881d0f7220ac403828501561d743a0865d12a203ac41380a70349017e038805f00320204027807f05d2042c41581a90c4217b2085c0190102013c28d85f300e2017c03e88070fee20840278019010201fc17485ed0c1602ac3ae8741029e207c08582d5104d02ae2d882f90be6397c2c381410f3d01f60278019010201fc174818680bf013c00c808100fe0ba402f87fd04ee02440d484d510b2159403e8471027e167439f869b0156203c76182c0815709dc158819b048d01f602f8091019a013c3fe862110ba0bcc00c808100fe0ba426a88590aca09dc2a185b9101e0ac403e813f0d8a02aa03ec04f00fa029c3614091809e0064040809100fd017e0278019010201fc02f80918c1605fa02fc04f019a1884027809100be150c2d585b90332034c085887902be02ac39e87491c8e1b1c18c8151056220142c38e5f08ae11643cd82970ff5054640c858708ae117422c81510f39042e0278019010201fc17484d481a7053c43d819e81571674467856102e61ffa02fc091019a06a40278019010201fc174832b00420c9c23884750bde) (ReplayFast.packedGroup 6 0x57e1098393044a01cc15c8c7902be324a15cc38100fa0aae1548c14844b13cc112800504d6302a0ddc08718ba00d403f81150c8e381c0f2808103de17e472c849b0dfe0e5c10980110a420efc16c8519027a14ec28d821d055626c44d689af132e06ec2458683008212cc15c8cc91f5631ba16cc34b05b201cc16d8cb30552314a16dc38105b630c40348c0485b7067c1548c6a85b313cc7c98f531ad205241128bfc84b73e4c12d402582320092066c385019903ae1cb80ea818300cc0604277806609da161c0291e110ad61c182b484fb0e14161416f86b205ba101c20304f90b561c48f8485a7105c44640f1862e03c213dc38104f5010e1c48042859b0e147ae40f1823a03c20afc35302bd0ad61c9807709e60ad215fcf5f0de9040e1e986dd0dce040a15acdd11a95096622183650879061e1c58186846b026c583406395c2018c58b422f869a3d4a113c3471b9903ae24a86bf01d611b20edc0310786027c49c833483b33c5c16b8a96838b045c7d541a787063cc205bc1751f12392c70440119c0e02dc2908011003a069c04d8bd517923844016835b038a38147018d0b17ad07165ea8b95003e09dc5eb85970a762f6a0d3cae3169e2d0401883c306ae069c7028e031a162d420d3cb4f06ae2c2400f827716a2165c00bc53b16a900461ca87031cba3aa42508e790026009c01e81ef0696076c7a580110292005c04d8b7517c6024c1138bb7171201ac5d440179cba00f40a48ae716ba024c1138b2d15f601ac58e40119d5207bc72e803d072a39e41a580270e06128400981db1e96078400b81310a42076404d81d70022024c12c853b044e146428a851b046a08743848455083a01c47a183cb0b06069c15a82cb1725069e290821d034e08bc16582111759069e5c88b9f0b2e0712008c1d70696009c009853d034e25ec5e78b9b16ee182c1e180c101ce255426188770692385445480111e05076675481ef1cba00f41ca8e790696009c3818f4b0a4207641098211159507663818e5d007a07841ca801303b6005c25081311d520afc04982590a76089c28c85150a360874119870908aa107403883cb0b060b2c0ec8b068597074c259892683b32c14589848903b10afe3818e5d007a078475482cf034e2214259821d124d09de0e984b309de394c19a401d872a00d4029835f15160072117c59709661d2a113c421045e2a5a05bce07016d08961658697044e3eca05bc0b7059a38141128bc11856336c74e809b005e350459b824506da2a2c08a8c8d031a3452112ce051f4208945b88bd5179238445ca8031098e0302112ce9d1c0a026c02382250426011c26382771406132c6708c010db20d9c6ed4225969e052454582be818312cc0e984ed066902de1698fa1016e36045e08d831856026c279803101822cda05bc0b716e22f5c5ea8031044902de04d8213016e36e46218d97169e0e0c1b689f115163afc08a812f03de32943658d5b1bde34b205bc213098e3ed405b42d385b20b4c16a40c181823bb216ac6471cba3aa459c802703de0b547d1809b16750b4e16982d98c8e39747548b39004e00f40f78f4b16ba026c5f142d3869e0b4c16ac6471cba3aa41b08027007a07bc25e897b03c23e8c442894c85a70d3c04d821304ee3ed4167c6471cba00f458742cd8c8e3aa409884a106c20dd44ff42cb895e0e0c1a040b7816e34ba02fc8bf00be2302031c4b300c50b264988176858f080c1e2811d04f90b161e283bf17fd0b0e1e08a5e85830efc20842799bde1b2a058c20304f1018e05880b300c50afe6ad8d2d194a053c62142bd965a12c458242839b020a0c648407d83e601f215dc41500a10ad65e8821117450a5e57780f915b508ce119803684b30e7420d80bd09f604f409884991d92096472d8296856701e403d8af085632bf45a888df15d10a065918b0105022c4a153cf930a0d05be1e180e702dd0a96697829f194d0a6e27a80f8852f0f6c24140ad813e00bc12281170e5e199c32880b5080602b2146c0e702560f4c2cc428b813e045c12284aa850f00dc5ab8af903162c6a142c03701622c6a13fc5c104fd06f615385c103790a0e68c818b1a890a0620b84f700f6395c52e427f8b8602f213ec5cf070212d46a5827d0da60dbc79c427d87023adc6a5427b869a37f213cc4b51f2909de1098069008e131c1b384ca84e7048c64d42318bea08c207bc1d301ed01a61a7806884e30c0c718426f8706151429241af895e06ba012c417013e19ac3ad8441015e02d4150827b0d6219742db401d868a007401240ef877e0dc2066c5cf082e03bc35486d90dea0332135c03106ae3bb20a2c34d05510496092817480fb13dc108807d028909a620b8c7484c7105c20a8c8e84a70e3c128c3810305091e04f814483130d5c0c4423b896a39546a5401f89e6007a11cc3891df204aa0bec059074237647be8c4f02f90156770805483330664133422d878a08b475d40cd819a0fec22042378cae110211ac5bb0c0216f405e423395f22c6c572806b161508c6108823080a301ec1c784f704223da4028423189ee15bc3998526837b06f405e4189870a06220c5c3851ded061e0f8823281f301e40c540cd870a061a061c0cd01f102e60618539074e14cc05c8098831b07cc0c6422f802e144a116c38505b108ae1c18386811b07d404641718726)) (q (ReplayFast.packedGroup 6 0x2840d8808a814314e41cc8e07002a39e41a5809b011b191c1678b6315d22d741e1859704ed022e04d8b5080b714e41cc8e07002a00f47018ce519de396472e81ef00e2045403985ed03ca016c011808b18ba126c1a58e7d1976023469e408b802a381c29c8cef007a396472e839900e2016c0398ce5022a380c0f780a1011602b61ac833e81430054703853919de00f472c8e5d073201c402d807319ca045470181ef01563634045c08b05560236107820302ce1b2c75d8c5a81172fdc65d81a9195d016e0f28073010e34bc6df82a5041e0c5c7d6899704e226fa028c193076a0f7c396826104da037a00ac015085a14e40288e0703ca02341df815e80a300540468539025e17e41b68083004e07bc1c283bf1f260cdc369809b08fe37747b64015811a14e400a808b0bda381c0f284bd00b602ac70383831f2601440508fa11bd61b4c23f80b11b76054462440ab806a0db4066816b0dfd02860208c1d1ab6165c1e180f080a307946798051199e172c505408b802a02347b84015811a381c097836d002a079425e805b8e0e07847c989550136022a00ac12f010607bc2fc802706da023429c83991c0e021c73c801501420d841a584a10732021c1c186031f2613c427a8333017a0314369841d08fe016c28385c71f060ef41e5858305d60c6c0e382190a6a130c05580c101362c72055c09b16050286250812f01060db474282d705a238d405b40158246020c72c801509420762046c08d1c0e00f472e81e519de396429c85ed19ca045470181ef0142317424d834b036e02b404784170b9e0aa405584af182502b62e783bf1412122c63e80ad196d06de02085c909160efc50440a1811a381c01e8cef1cb214e467281151c0607bc0db85cf0456023c20b8385077e110437c86cf0312304c69a8d3b09120282115ce070a7233bc01e8e5919ca045404681b70b9e08ac63a8bed18ee10540d7422b89ea0e1403b83bf015a32b41c88f0e836f0e1401b8041091206dc2e486fd08fe142c60480a118e102361cc8cef007a39640388e5d0a7217b470181ef1c0e09440468c5d0696098c140822b03ca34b40b8829f13950a062e58dbb047a34ca131cd5b015a3422046c25119de00f472e853919ca045470181ef1c0e0234115826284a300f472e8e5904a101c67ad80710179098e6d882631a5908ae11580ad0062303a046c2810b960e0c6db808d1a650a0601b8d0904c70e0c046425198e602b46524237878208dc1334215882e046c3364203841e37ba047c08f031506b62a38f9a8307172473d41778b92122c2734171877e0f0c62140b383fe05ec39580b31de902ae1df80aa82cb32a465a8c6d1aca31ea076c0ed017903c61ab8276819b0d7c75740b5870608ea056c3570479022e1e18ae280bf022c5f840518786300201cc09b0072381412d842d00720e4c04385211c0e3a7402f8415090a087405a81e5015a048c0668215077e0e0402889ad0306129458940cd885a07942908087043a2c5456e8213077e047446040ad80be02d401c825b090a105474e8e07072602b41288adb01422bba056cb1515e22c0c56e80ad055102d629080870072087412d84851d3a381c216839300ee0db400e8a8b022a079410983bf070235844d68f0f0dea12940b684f70dae02d44d081ad062e341205acc1918fa119c68e405f8072021c74e8e0704b603342908037043a05945858ae516360a140bd83c1005e091408e821303fa1a3434786510d7605dc05a80f115f200245ad812302e2129402f887e82cb148401c8e9d019a00dc703825b07260074545838102ca01f46338c8f00d232b20b2ccc31a2e01a469a4039819a0e4c03b808700220efc1c0803902ca080c672811504c63c3c27b809b163d098e04d8b568407059401c80870022080c04d841507020e4c5878183163d080e0b28039010e004470380cd16ae313467b86690da61b44348865304ce32bc091808303de391469b4165810e00441c083bf072601dc2798165082a3c3c79d82b5022a1b2c67281890291059601c8087002203341c98165007a33bc72c809b050d059601c808700220efc066809b003e2c2a0afc4bd085a057a01cc08700220e041df8e07019a0e4c03b8521006a0db454585f9022a00e403980531ac23c3c37a84f70dae06b400e8d1a81df358437a86d7035a121420a8cdd1862324c056816480a7313465782a906ae370201cc36d022a0e041df839300ee14842798f0f006e080c077841718ce2fcc01c8263069a047a01cc03900a5096e0438010844f0f040a5405386be014c12189f7141e089c0374225890a0282077c381072601dc27985cf01dd03361c980870a420334008842d044a126c70380a31c0a14ec74e81e10426087412d809b077e0e040f28281091626b212dc0410dee122c4924225810e004421680cd077e381c62e80a30696026c1128ae915fa0ac40dd864500e6122c1908b62844b381c1c984f3003e08946778296844b0894579811f15b10896279839300ee105c07c82cd15bd06ee57482a915f9057e2f6825a82970e147d785cf0e4d028e703849b0296109c09180a30dc103361c980870c8e00d4008808109361bfc703807f1cb217e462e81ef022a0d2c0dd8e0502be033403982b9196503361c984f30506033464180f91841033602384f3072601dc08f80cd17e9) (q (ReplayFast.packedGroup 6 0x2e52081c00f179d03ee0078bea81bf003c5f140c5801e2b3a059c00f172d026e0078bd2811f0e3c118408780660e0c2ea407d86120262031c00f16aa2b44244807c805f003c031807716a200bc5688087166e01641ea8739169a2bdc1c7807908322d3c1c184af0111021e007806300ee2d4401784f315a20e2c043800b007e374c7888739041a2d3457b8419070613fc58c4087801e0e2c19c8063168201dc5a88ad11d96021c36c87291d8a06cc5a683d102a639dc0968700810f018c03b8b5107061b341828e0715c501de007806315a214ec5aa8077166e0e2c58c8479169a08c47028b0880fb11e45a64077801e018c568853b16aa01641ea8739169a2bdc20c800f0bea018c568805907362c6427b846909122d02031c5210022011e382804d06da00d40ae81e900d9005e18b8016805f07bc0ff8e0316110056122802f0592352a007c04700c60054007864701f5011e023800f00c600546cd406384b6011e03b83930a42381c0318047085a003c0438da718723a746a8811d03ca0e041e282131a46087403e8273118101de023800f002a36a2031c047001e00546d4800f0136018c67785f9006a2c5c7908b0680c7018c023800f1aa1018e023800f1f5e1c7404d808f00c601dc20b841519362a2c0668b4280ef0e4c03b810e811f0e4c023800f007a39640478c9a80c70e14007807702262c1c7af8a8b082e318a023c0630166381c023838d002a003c03b834f01be0314081836d151604bc64f82a91aa9040e00a800f01f5037e1a780df166502ce0318015001e381c0598d7d185213cc257826f1ad2173c0f781211a7d02ce70380ab013600540078b4915c213cc25783c51ad2007c0f78e030469018e0598063001e00546be80ab01f7026c5a440b380c6003c059801507020d3c7028ce9047e349a059c063001e00546d6406380c6011c0078e0701f602cc60640638206026c0078e051d3a044c0318b27015634fa089cb0701563362031ce070136003c0cf8063015630a2081c00f1af602ac04d8b4681e310541c084f31dca058a077c4b50a49037e21786d8819b048c5868140818b003c00a8c3c81830d0c1a240b79e3618ca059cb33069e05fa058c6f10b5102b649882668153106411c40a381ce0d54081812a81430e8402c83d51d821cec595819319a1022e39a8b4503a62c1a00ace07002900761c08e26802b14dc04d808b003a0284045801506c23172050c08b001e2b840458015001e00c40508b4116860f1429c8b4b0b922ce42a640a18732022c00a85e681170054007808b1876003c61c8c29069e08f4606408b802a00d4323800f011602846d38d7b069e2a2c2fc8c9d055201ca050c00f1b31022e00a8647011614e41b68115001e02846bf8d79151617246458417035d02861e28383006227c40f7836d022a003c1c680a1095e0d3c1778eed0a4a08b41b785030da206443298ded0b9200945458ca0814300d454585f919363544047c18b1a45022e0078fa11b2e08f468f401d801e2d1a00ac0ab001e2d1c055800f15c20054055801c807308ec58b401d8062003c58384b5168a074c0598b16802b02ac00a800f168e00f403f8e5919de045457a8081164e07bc0478b16802b02ac0078c1f1681003e04d8e07002a00e4050808b003a2bac588800f002a00e474e8b31033e2d7a00ec0150072028c054834d003a30ca054c00f01460d2c62e853b002a00e41c0834d0156337c6c98d89053a068c6a440a3801e005401c80a3180e0efc1c08a8b053a0db44f8803317f2305c612811503de0cc41078278814702ac1b68115001e0a74545842d002a00e41c08ebf0d961b4436b865301520aa40b240a1802a00e404580a116a6311c6788039002a003c545829d195234c40358d5e8143022c00a80390c8e2bac01c8015162212840078ea9012614ec0f7811316622c845b28aff048a083c18b81c481173814007c015007202840078dbd0116381c62c803501562a2c2fc8d9119720514039400f8142005401c800f01460d641ab8b5e8147003c05680a3077e005401c809b07062c8411d8b108147381c00a8039007a33bc72c80a3002a00e405882a901362bfa058c0150072026c59840ad802a00e404d8b52801f005401c80351cb2381c055800f06960d3462e8c951b0a30cc1128d88801f00d404081ef00fe04540558e071cb217e400740a98062005401c8d490e9e321a007c0150072003c62380a386c630945fc818b182d003e1c18015007200c475f86d30d961b4434886d70ca637b405180a90b9e0aa413e8e8d192a31ec0238ef5001e3c4a054c015007235246438d0f071a0a6a051c0150072357c69882031951028600a80390c8e022c098864719ca026c00a8039162202a4590408b81362d8200ac5370029016e25981d312a9014e10f824d032d005629c8e07002a016c029849b011610b401181e5014201cc2f68e7d18b6340c0cf8dc881430e0462e834b1c0e04bc2fc836d004e028c19886d11bda026c5b18afd15d2122c327405380b614e400a808b014201cc703838100a6026c05840a18142022c097836d002a02b4097836d0a72381c00a809b16c62bf45748b57023206a2058cb6315d22d5c0d18b0e8143022c02d8a8b002a02b404d83811516005458f8b0f047e2d72029c36d022a2a2c0558e0701de014a045c05b002a) (ReplayFast.packedGroup 6 0xe6c70280c7017a16f40658c810a6e010402381e10dee03c407c80db0bea259407f80b10de2072476084d712da13644b440db81b6357a07fc949097616844b640f996522cc40e78b148197032c03b40e389fa08242eb851f0197381471d40c1874a04f2053c0770a9e150c2a985510a96003c1cd80ca80ef01dc3238077001e024c1cd853b008238140538e5d1cce3aa42508131002614dc0f08f1b0a36374c14886f708aa02c412f8f0d0221029e5cc800e80ef003c03b853b08f101de74e800f00ee13e41bb80c1014d036e687835b1aca3352053c0371c0a13e40538ccf1abe342429d808f0081029e27c84fb06ee011c0078e05014e0164760873b0bee3af41a480e307be151c6ec81e10dee14ec12f86f1008217ac71f83ab0221029e0238037001e381402a80f9014e036c68340a79c0a0d8470381e501fe029c1e1898481ff306c0d28ade81b710541298d5481833c6c3048311013101de007839b017a01dc1148e9d0182036a07ccb05199a0694665406180b20182060c037076a15542a3800f1c0a0e6c29d85370bd60104023860103c21bdc25f848701e203e41d580c1039a168427440f983da07240da40f1829234340478d6c81b701dc1148e05006e333c684853b0a6e01040478d5e814f2c946658d4503823412023c047001d01de007839b017a14ec00780e508f210aa035c02f16a501867be8348801f14dc00780611c0a04aa030c0a7001e01ac17180771d3a048c0988235059a0ad411682a900c2053a053c0db001e01ac1718077014e3b3c74e8109142a09540bc83ab01fe08c206dc00f01b63a7416640db9c0a01ac0f0800f1c0a04ac03b824500d60b8c0e881fd124214640a284b3126501ae007807713e2081c1048537059a04ac11a8035028a067c1168eef00d60ad2059c35906b6054203bc00f0a6e00ee703823c801f3a7405980db001e00ec7548083022a048c07c80f1021e07f41088076821f084c1418245070205bc0af40f181e2043a03bc00f01663aa4290821d03ca01da07cc521043a09c41688285050e07c410883c501f1036e0078e0280ef25cc1748239078a096a01dc00f0076003c4f88e9d04ee036c0c88077078a148410e8165042207cc07cc1e512e502ce007803b80760202007c011040e0824007827301e2033405981cf0a76044a007c00f1c0e148410e8207041203e462e851903c20d2c0b382110ade1a3436782cb030f3aec1264167850a069c10c40f98a76381c10480f9050a084c0f4817f024f0e040d140f983de05ec2b7868d0cfa3784093812c81e303e4138400f951602ac103820901e2003c07cc2730576091c14e400f8412081c05580f11516381c0078c5d0a7603e409381a70422061c0b382aa824f086404781d8801f14841a581b3001e120409341b39aca069e0cf8212824f06dc0a8803304f503e607c817e81e303c413840f9822604b40c381b281e30a1410f81870449036e2168010801b03e4091808303de396401e80cd1c0e00441c280f1024e064415d82d703a2036c25a838f082a003404441279cb200f40668011078a069c00883c51cb200f41c280f1003e09bc13981270d9619a413641a7803e02ca0b4ccef025e0bb40f0811f897a22c207cc0f9002203c4703811f0472099c1df801e823f0f1400f826f053a02b413640f999de004407880f904ee0b2470382d1045602b605681a681f300440788faf0e3a1c8436780f902d20ac433482e681f30594334815e81e327c40f780ab00ba13cc323802f1c0e03c407c8d69070a0a041688239069a173c174850d065d03e64f881ef0156081407c8281047208bc13340f989e635a2078ce0700ba191c017850101e20d2c1768cef095e093408f821e81e3317432381e501e20174017838506da0454055803509e60ba472c80f904060aac1c780791e1d03e61c5834d105a3c3c16b80f9052d03c602e8647005e02ac01a827d0472083c54585f907160b9c115807901e10aee703826685131bec0c441cf87020aea025c3991cf1012627a81f504d5001e1e98389069a0efc242841507021b2c36886d70dca1b9c6f68ec5067a0b54232840f058210e400380090092012c17f85ad0abe0a247a083b10d5a12a429f410b89ea073c20b85e0801f003c08542ed801e25ea174c00f1c210b9e0078b8485cb003c56a42e3801e2b5a16fc00f17ad050e007814285bb003c5bd42db801e2dda16cc00f16e10b5e0078b7285a3003c5b542cd801e2eea164c00f17010ae60078b7e856b003c5c642b1801e2b1a155c00f17050a760078b7c8537003c5c44297801e2e1a143c00f17650a160078ba08507003c5d24281801e2db213ec00f177d09e60078ad084ef003c5664273801e2e3a138c00f172109be0078ac884db003c5c94267801e2d9a04ec00f0139098e0078b8a84b7003c5e44251801e2f52126c00f16e908f60078b788473003c5b74235801e2eaa118c00f17a108b60078bd88457003c5d84225801e2eba10fc00f176d08660078ba88427003c5b4420f801e2f2a101c00f178507a60078ba683b3003c5ee41c7801e2f7a0e2c00f17c106de0078bc48367003c5e34197801e2fa20c8c00f158905fe0078bac82cb003c565415f801e2e8a0a8c00f179905160078be48283003c569412d801e2f9a095c00f173904860078b9a8227003c5cf410f801e)))) (q (q (ReplayFast.packedGroup 6 0x3942448aef083200ac58481191f260242015c0171c0e2b6c018826f01b60d2c0a482a31605006e703801700362c3c5838adb160607d427a826b0291006e07c80e50566381c0048cef183e3394701810b003201ac08a81ef1dc6006c1c2802b16622b7c01b8b25057e3cba015cee300562b641138afe805700ac5ac8b2101822cf2015c14b078202dc56e401b95d201cc58f8afd048e2d8200ccb41168e00645934017805600e400b80410302038c0f08ea901fe006c57e8131069604dc5748b4716ba02340e984b30a7222c4053811700e5010606d80e2807300ac01c8041009603e2020c03901b600aa01cc34b00720e0c1a58deb0da6372c31e84b50082005c0c084bd03fe14e45918b1d03a63e2c27783ab0172171c2c8860d143901061a58141070608fc0b24039870637ac7a986d31b962c82015c0171c0e00ac01c804105ca06441c2816500930f1411d40419c0e005c1cd80e500822ba457e8073025e399409d8a591f1e1b7a020c00901ca3b8c70381ff070a012456f8af3006e01e408c8089008212d41324089801200dc0ff81810a722cc415e838f01110126072839b1c0e17e409780131cca025c25a813b041a012404e8539094a300c074834b1ea62c8204ecb010bc62bb2024c4b503fe3a9c074872115ba1b3c07740398056005c5a8827916520e6c2fc8b190026032c04b402b9c0e005c0158b5104f201ac57180e50a722bdc58c8b55053e045c27a83831cd500ae00b802b163e00ac70382c715b900ae703801700560b94163819080570abc00b81810416020c09180810026381c1cd8dd3012a08340b08c03069603a40dd40178302003c02381fd00720e6c0158051001214ec0728e07002e0e040248ad915f2068c5804049855e046c0c286f51ac208ca00bc17b03fa005c5a68af715c610640244051801e0e6c29d8047055e00247548e79026214dc28d83611f2e01440304039808e0abc0078039026e0e6c29d812915e22b74591811700123aa473384a10262077c28d84551e86077201cc53700d6011c01c8e0715b900e60cf8b1c805703141cd802b168e38140238b17160e0abc0f9817b00720d941c08b410a7604dc0948b4b15c22bd4034c3170093091408b829f020a3e7a01cc02b168e2c5c7028b0702f607cc01c834b1bce2d1201cc0c50a6e3dfc5a28b4900d22cd2015c0c500562d0409b8ae1006200e4593812915ea045c58b82010706031427a829f1cd62d2c5a280f106963bb201cc02b168204dc5708031070633bc58b8b0701ee2d12015c38300322c9c6778135160e2b841e28038803303141cd85cf070a080458b850b0e3a06140728af48013002400780cd001200ac131829b00120b9c00c81890da611fc77882b88057381c24d8019001200ac16d83c50062046404f8c5d06963aec1548a590da201cc09d8653025e377c057402b8056012404e80190232105c0048c5d001a0d2c1c28145030e0f1429c86d1025a37b46fb409d8032046402e84170012075c0068169035e031c29c8fbc8093002411c800900920062015c019001200ac11c8049849a0624369847f1de2084a015c04901fa00641e0809f02320e1420b8457006231741a58ebf14b21b2c3688dd70ca6041c05782f7005619dc325809c81fb00240a8404980320e1407e8049078a00c425783370da61b2c368847f1bae194c6f68ef10049012600c8119082e06bc024801908ae03f408c84af06ae092c2f181db05ee0a8413a802a81fb046420b85cf035d03ae0168eb71d31034620b823680330064068800903ce003c61140d18012034200cc00900320346141800f18ba381c16f834b05b213d412881f51e910066004841b0932003c791813108a215ec75483971c0e03ac170817502aa00644548476805703440a1400988f20e9401583d502b23a0467e8e7702a625fc004821a80573c4424e815308f617fc0048e7700ae086a004c53908f100160ea818100ba002404d8c3f07360d6c259802b01fa328403f80830026025c10681e101fe22c408b80471b5e001469440ff8a3212f207ec0e5013500ae04d802b01ca3282015c35b01fa04bc09882230081002605f835d0056002416e80e501fe2fec08a813108323124084c485033503fe16e839b00fe004c0418097041a03fc0bd8c1881ff07bc25981d50056063c340867b06ce37cc7518c18801312cc1ae81d50056039c1e183350da61b4436a868b0ca601d4033800b0012063c05781ef022a020a05fcdc501fe2d6c7038c51038a039465880bf022e011c6e384d11a7102fe0848cfb1b8a12cc07f81e116b6075405f8041008e04bc08f40bf821233ec6e284b31c0e31440e280e51962027c05f83c31b49042e01e817c821338146e38d3901fe2d6c2688dc481ff03fc6e381091c0a33ea084ce0718a236941e18dc50212362c1a780310966074c19a86d30d16070c69c4109838a03fc6e389f30e0a090c4fb86ff0a6e17dc2aa848c81ff03fc0558d8a81ff37140e289f3041a0d3c2e840f981c6003417140f18a7201ac24f8c0281c7003c17240db873639e2065c20d01d1031e268823481830e240c540b7853e042a053c133094214f417d82491e060c8443e841f02ea05e467f80b680ef027c01889ef0c9a194c6eb86d1020e0d94198404f8622013a023c00f0a0201dc2a1854f09fa029c06080e3006e) (ReplayFast.packedGroup 6 0x337c66d8cd9071e046478740219846397406080a702b600d200dc01b004204d460a85f9025e027401a80a318f204ec6928199009634ba010c02b008a0454039801b001202746118e071a6e34bc0148c148037006c6118020808b020c672820a8043006c703809d004200240158073008a31146538db3054a106404f8f590cce194401182c31b31011600d8e07013a00ac039808701ae01145fb80990d9619a461d40458036381c04e8021001200ac0398029195e36841ac82a8805300a40628007019d00ae7038087009a024401a80810036082c06a807f0156025404e815d00da39fc05d852b014a02f200dc01b006a17e200dccef0e6a006c0228135010e01440258d99001231140f280e710ea02bc086828f052a17e4097809d04be0974009802b0186023417585390a5606b40764051826a008c025c0c1014e056a022ccef00dd006e09a8cef085a002403881e5008a04bc04e80a30276036c0e8808b013a01bc032894b02b6016403080a107be2ef400d4045885a04d40f2807119de0114025805100de1cd40458875021a016406c4045826a33bc016812f013a028c09d80db03a2011461d8c9d1af60d4452c404586b219a436a807500ce011461881991925036e6028ce7033231aa06bc1ef1c06020c06b812f1101035e0f7808301ae07cc097807281af07bc0418e03198e04bc09f40a780b2029a06ac26101ba035c070806d032a0352059c01b016614ac29e40d984be097410d4095810e013404a4011802201f202ec05d03c501be02e81e0802f01bc00b406d80da005a01ac035002d0136026801681a70e140bb400187020002068c38101d501de08b807680a7014c15b40cd870a3d8a065c3831b9503261c2818280e310b40114019803201c2037c04d00dd01b6026806c818f07e401984f51ea90186043806080b3012c295804b00a20164043852f0692064c38440c586b60d64044406386a20f0c03140b3810e02cc0614041801230da006c04100190186030800c8033006400640c38522003200dc01b0019030606d800c8173042c006405580aa0032050c0a1001902de39c800c8167034c00640af81b20032055c3b7001902a6780800c81473994006409d81ca003204dcc03001902660c2800c812f085c0064095812e0032026c04d0019024604a800c811b374c006408b829a0032043c39b0019016602c800c80af003402b81bf1ba5013e00681df009e026201dc03b004f0224098800d011204dc61c80870252326c6a8811719ca01fc0a48027048a06346914087811233bc04981390292369c691808b1f26021a044c00d1b2e00246cf80e51c0e326c61c80891b4e011c702853b0292049c6d540899b2e381c61c81190112354400682010736058c37a81851a4502267038c391b2e33bc097836d03ca078404583c5115901f6064800c804301cc010811d022e329a035c079015101a608d81fb016d014639d800c80973b04006403b9b76315c0518d8e807300341d380091946381c29c8c411a5636dc01c8e05008e034c676841302f607dc03440399a562abc6d98039002e13446d84039801a030c0d8401186be005a007cf61031d00367038009002201f401d81e505d200340188089001e005c334835901ce1b4436a80070ca601d40ec82c303ae072a007c07d0022003c006803100760ba40f28089009602ac01c81d900d60a8c0f44039800e00e4028404b838e012c06f4089822a3eec00b800f19ca12f417681e10e6a2552006c00f002200ec03e82e905ae093416d8189001a1b4411e8ded048214e416e401180760944008803b05b201f41ab803105060a8c29b82de802300ec008407d811208e40078103006201f2044c089041e023404885370205024611c83c5006202ac00b853901361724059854c811b003c118800d0205022601d825a80230044116407d84fa0544177815e8077003c004842d0076071c3238c1f002e04840e8807d0022065a03ecc1f0c8e128429c82ed097a078407d89590912040a01dc00f00fa0e0c00684a11cba191c0988c1f004e005c01d83990a720eb417684bd03c21cd41a589590c6e0ccc27a86d308fe0a9c2e384551e86258c30c817e80fb07bc754406b86ae0762031c489051901461a681b680970d5c0034043897a14440ce80bc8077005c021822d046200ec0258051025e0b32028c115001e065c1c285cf01a2048c15a404b808608b40288043045a00ec0078197198a012c0954051859a003c0cb8ce50e3604ac163823c809708d4024c3850091010e1188e07047a005c0738029001e065c7548c1f03de04ac0e8838303d612d41ac86d51ae601d47b04041828e049201cc2891ac1001e20a810880030d34003827b0002010a015c27f0559006e1cd80bc803306f40ab807c802f005c00c800f008e381458380511612002470380e516162b6c577848502320b4c14f8b028033002400b8e0700360e6429c801901c62ba45a38b0f059e2d5c5b180e519de33947018b51090a2bf40398115163e07bc1e081850b9a1bd412c4019803614e41cc802b183e33946778123003201c42f6803915ee2d540318b1916520a7c2e5831713b205b44e040398056307c00d853919de0064672812300123b8c7de8385022a0efc22086fd0df211fc36781890a162c72015c01b0a72381c004801704de2c1c56d8b0b1626)) (q (ReplayFast.packedGroup 5 0x24405b813b0dbe318a002c015000a339c29d8cea800b381c0f280150066009c25980051b3230ec0118daf03a60e040cf852500b6129403986d30d961b44037805705261a2c6eb86531bda00340e1802519390016703802703ca002429d8c3f1b3a00141e2804d0022016c05b8d7f00ae0a4c650834f11bd005e1ac8026802b1404000400f80ae0172005cd9d0bea3652000c01b01ae0084000800b002e00d40058e07013a003c0048015181a348465f83c5096a007c1108d270a7234a200ac0090cd20efc36986cb0da211fc6f680d3002a01e40568c111832033429c8c16802b317c63e801f0a7231ea007c00b1c0e02746078cc11a3e31cc01883c303d612d400a86d30daa342434580750bf200d407381d106b2003a005ce07013a00246728cef0016007408a80290056303c6958d1f1a66018c68a402b9f7a00ac20a8268805719b46068d13078a0342014c4a502b6026a00ecce5007a021c0268095012202ac015804a802f02042fc820a801700240054001803613d400480d7000201f4008834b1d2a031c0a4800b80b202e2000c01b09ea0084703800901ae00040058c2d1aee09ac6c3400b8706381c04e8009001631046ca8ca3007236d401883c3013e0c14017838b0da61b2c36880e70d223bec32981011979002e7038009002e002c020804919c601a467780368017105c1c1807b1c0e0024043834d077e031c00586cb0da202647af8ded006e032467780bf0a7233e200bc38309ea381c04e800917e6326404280b5060a319c3698cef08fe3cfc01b400b870606241828c4a8003006c1c184f500f6008406b80170712002c20a8f41003a1b8c38e86930db603cc014834d01ea0002005c03b071202740058c9708320112005c38907060f4c1a6805100623afc75a86d3001600fc3488ef3041a0232028c34d018e0e241c184f500f6381c04e8bf1180210640358257005e12bc0158c5480770e241c184f51c0e027401d805f083217c438e8ef102e201161c1807b09ea1aac0658ce119ca33bc08a83b31a9900ee1c184f500f60efc7a0871d00533bc404440178042381c00b8fb71ae9005e00d84f50042021c06b8029007a339408a803b002e01140268095012202ac025ce7f02ba01b2022c02d1d2a02240038d80807713d429c8ce5022a00f4703801700563a5401d8d81035230ba015c539012e380c672803d1c0e0274043804d012a0244045815d00da02ec05280b2802f0d2c062809b02d6005a014c009010e015400d838309ea01ec703802103ca027406b80290a72013c7c984bd13162834500820b08be11842fc8257018a00d2014c38309ea01ec05a8c6117fa) (q (ReplayFast.packedGroup 4 0xc2508087000214ec29b8137026239747548093008e381400380130a3600640048735011a02c40294009849e0a3c0b94007801e0a6474540038002000c002c5370015000e703800506b200b4000853b001202740238e05001a000c10a811b0b9a001c05f4003877e0d64016800317f62fcc2e6854c800719a43688ded0ca60efc0d580e7023a000c633400d8002381404e853b000a00240068ca318ca31cc5f88cab00c6023c6468059195100360008e05008e002429d8005001a31046008c49181e023c29b8c46801b0d6401683c301ce27bc03b8655053e1a2c66081d103fa09144c3828a800b000404e8009000a381404380428017021c02680910156025401a804b00fd00160008e051c0e00540048087000a002c0268091016e04ec0088537001a00bc6cd400d800a002c00480151c0e013405b8087012204ec0088027001a12cc305804f03ca0e0400b83c50bc6283464c85370bea327a008cda11b3230ec64e84870dbd002e7038005001a182c0f280150012021c0088d99009e009c0e8860b096601bc4b285370016366a008c381002230ec00bc041013a011c5f781fd03423032008c3c5004e01bc02d400d83ca00540048ce719c2338c5ff8415058a121c006804d0022005c0dc804680230134054835b03ae01bc4a5400d810e) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20544 : (runProg 6 (evenMask 217) (s20544,get4 s20544 0) p20544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h70 h80 h85 h88 h98 h104 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u70 Z1935 70) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s20544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1110 24),Z5790,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2237,Z7209,Z2237,Z2237⟩,Z3258⟩,⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z5018,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1400 27),(R Z6406 u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2434,Z7348,Z2434,Z2434⟩,Z3495⟩,⟨⟨Z628,Z5184,Z628,Z628⟩,⟨(R u91 Z1580 91),Z6778,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,(R Z7563 u116 116),Z2753,Z2753⟩,Z3750⟩,⟨⟨Z883,Z5447,Z883,Z883⟩,⟨(R u37 (R u34 Z1910 34) 37),Z7057,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R u121 Z2981 121),(R Z7783 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),Z5850,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2311 101),(R Z7244 u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z437 65),Z5073,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1469,Z6598,Z1469,Z1469⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z7382 u108 108),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3569⟩,⟨⟨(R (R Z697 u6 6) u16 16),Z5314,(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨(R u80 Z1648 80),(R Z6816 u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2806,(R (R Z7613 u85 85) u108 108),Z2806,Z2806⟩,Z3813⟩,⟨⟨Z924,Z5533,Z924,Z924⟩,⟨(R u101 Z1997 101),(R Z7096 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7824 u108 108),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4604,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6118 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2354,Z7278,Z2354,Z2354⟩,Z3339⟩,⟨⟨Z501,Z5106,Z501,Z501⟩,⟨Z1512,Z6706,Z1512,Z1512⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7495 u85 85),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3614⟩,⟨⟨(R Z748 u16 16),Z5361,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1788 u33 33),(R Z6863 u108 108),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u121 Z2930 121),Z7699,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3860⟩,⟨⟨(R u91 Z970 91),Z5661,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2130,Z7139,Z2130,Z2130⟩,⟨(R u121 Z3149 121),(R Z7843 u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4684,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u91 Z1381 91),Z6230,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2399,Z7311,Z2399,Z2399⟩,Z3439⟩,⟨⟨(R u91 Z555 91),Z5152,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1541,(R Z6757 u108 108),Z1541,Z1541⟩,⟨Z2656,(R Z7546 u108 108),Z2656,Z2656⟩,Z3661⟩,⟨⟨(R u80 Z807 80),Z5403,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z6881,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u57 Z2948 57),Z7722,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3886⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5708,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z2220 u108 108),Z7166,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3201,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4476,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u70 Z1141 70),Z5800,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2241,(R Z7216 u85 85),Z2241,Z2241⟩,Z3263⟩,⟨⟨(R u8 Z305 8),Z5026,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u27 Z1404 27),(R Z6438 u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2441,Z7352,Z2441,Z2441⟩,Z3517⟩,⟨⟨Z644,Z5196,Z644,Z644⟩,⟨(R u91 Z1590 91),Z6800,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2776 u56 56),(R Z7582 u85 85),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3757⟩,⟨⟨Z898,Z5474,Z898,Z898⟩,⟨(R u37 Z1969 37),(R Z7064 u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7789,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4548,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1206 24),Z5861,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2322 101),(R Z7258 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u120 Z3304 120)⟩,⟨⟨Z471,Z5077,Z471,Z471⟩,⟨Z1496,(R Z6636 u108 108),Z1496,Z1496⟩,⟨(R u57 Z2499 57),Z7386,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3575⟩,⟨⟨(R u70 Z706 70),Z5335,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6833,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2834 120),(R (R Z7617 u85 85) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3820⟩,⟨⟨Z929,Z5546,Z929,Z929⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z7103 u85 85) u116 116),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7828 u108 108) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4624,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,Z6146,Z1330,Z1330⟩,⟨Z2371,Z7282,Z2371,Z2371⟩,Z3384⟩,⟨⟨Z508,Z5113,Z508,Z508⟩,⟨Z1521,Z6734,Z1521,Z1521⟩,⟨Z2616,(R Z7500 u85 85),Z2616,Z2616⟩,Z3620⟩,⟨⟨(R u80 Z753 80),Z5372,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1817,(R Z6867 u108 108),Z1817,Z1817⟩,⟨(R u121 Z2934 121),Z7703,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3864⟩,⟨⟨(R u91 Z979 91),Z5677,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7152 u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3172,(R Z7850 u116 116),Z3172,Z3172⟩,Z4308⟩⟩,⟨⟨⟨Z177,Z4704,Z177,Z177⟩,⟨(R u91 Z1385 91),Z6282,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,(R Z7316 u116 116),Z2406,Z2406⟩,Z3446⟩,⟨⟨(R Z586 u16 16),Z5162,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1546,Z6761,Z1546,Z1546⟩,⟨Z2663,(R Z7550 u108 108),Z2663,Z2663⟩,Z3668⟩,⟨⟨(R u80 Z815 80),Z5411,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1879 37),(R Z7040 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2952 57),Z7726,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4076⟩,⟨⟨Z1065,Z5723,Z1065,Z1065⟩,⟨Z2225,Z7170,Z2225,Z2225⟩,Z3206,Z4396⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4492,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u24 Z1152 24),Z5814,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2245,(R Z7222 u85 85),Z2245,Z2245⟩,Z3268⟩,⟨⟨Z326,Z5057,Z326,Z326⟩,⟨(R u91 Z1424 91),Z6510,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z7366 u116 116),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3524⟩,⟨⟨(R Z668 u69 69),Z5251,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1597 91),Z6804,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2780 120),(R Z7587 u85 85),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3763⟩,⟨⟨Z908,Z5514,Z908,Z908⟩,⟨(R u37 Z1973 37),Z7084,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7794,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4184⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4560,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5978 u85 85),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2341,Z7262,Z2341,Z2341⟩,(R u120 Z3310 120)⟩,⟨⟨Z482,Z5082,Z482,Z482⟩,⟨Z1501,Z6662,Z1501,Z1501⟩,⟨Z2554,Z7391,Z2554,Z2554⟩,Z3593⟩,⟨⟨(R u80 (R u70 Z712 70) 80),Z5341,(R u80 (R u70 Z712 70) 80),(R u80 (R u70 Z712 70) 80)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6837,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u120 Z2840 120),(R Z7621 u85 85),(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3824⟩,⟨⟨Z934,Z5557,Z934,Z934⟩,⟨(R Z2086 u33 33),(R Z7121 u108 108),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z3118 57),(R Z7833 u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z6166,Z1355,Z1355⟩,⟨(R Z2379 u102 102),Z7286,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3415⟩,⟨⟨(R u27 Z518 27),Z5125,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1528,Z6742,Z1528,Z1528⟩,⟨(R Z2642 u116 116),Z7517,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3637⟩,⟨⟨(R u80 Z758 80),Z5379,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u34 Z1822 34),Z6871,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u121 Z2940 121),(R (R Z7714 u108 108) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3874⟩,⟨⟨(R u24 Z1001 24),Z5684,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2170,(R Z7156 u108 108),Z2170,Z2170⟩,Z3181,Z4340⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4732,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1390 91),Z6366,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2421,(R Z7321 u85 85),Z2421,Z2421⟩,Z3458⟩,⟨⟨(R Z591 u16 16),Z5171,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1559 27),(R Z6766 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2700,Z7555,Z2700,Z2700⟩,Z3722⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5421,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u37 (R Z1888 u33 33) 37),Z7047,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R u121 Z2973 121),Z7730,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4092⟩,⟨⟨(R u24 Z1096 24),Z5759,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2229,Z7182,Z2229,Z2229⟩,Z3210,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5840,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R Z7226 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3276⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5066,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1428 91),Z6578,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u80 Z2465 80),(R Z7378 u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3563⟩,⟨⟨Z678,Z5283,Z678,Z678⟩,⟨(R Z1629 u16 16),(R Z6812 u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u120 Z2792 120),(R (R Z7601 u85 85) u116 116),(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3792⟩,⟨⟨Z918,Z5525,Z918,Z918⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z7091 u116 116),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z3073,(R Z7820 u108 108),Z3073,Z3073⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4584,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6018,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2350,(R (R Z7274 u108 108) u116 116),Z2350,Z2350⟩,Z3323⟩,⟨⟨Z488,Z5093,Z488,Z488⟩,⟨Z1507,(R Z6694 u116 116),Z1507,Z1507⟩,⟨(R (R Z2588 u98 98) u116 116),Z7395,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3601⟩,⟨⟨(R u70 Z717 70),Z5352,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1765,(R Z6852 u116 116),Z1765,Z1765⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z7626 u85 85),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,Z3841⟩,⟨⟨(R u27 Z945 27),Z5575,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2109 121),Z7125,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3138 121),(R Z7837 u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4664,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1377 27),Z6210,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,Z7290,Z2388,Z2388⟩,Z3432⟩,⟨⟨(R u91 Z546 91),Z5135,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1536,Z6748,Z1536,Z1536⟩,⟨Z2649,(R Z7532 u108 108),Z2649,Z2649⟩,Z3644⟩,⟨⟨Z768,Z5397,Z768,Z768⟩,⟨(R u34 Z1833 34),Z6876,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u121 Z2944 121),Z7718,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3880⟩,⟨⟨Z1013,Z5691,Z1013,Z1013⟩,⟨Z2195,Z7161,Z2195,Z2195⟩,Z3194,Z4360⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4988,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1396 27),(R Z6388 u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,(R Z7329 u85 85),Z2430,Z2430⟩,Z3465⟩,⟨⟨(R u80 Z608 80),Z5176,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1566 27),Z6774,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2729 101),Z7559,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3745⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5431,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u101 Z1898 101),Z7051,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2977 121),(R (R Z7778 u108 108) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4116⟩,⟨⟨Z1102,Z5774,Z1102,Z1102⟩,⟨Z2233,Z7186,Z2233,Z2233⟩,Z3234,Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,Z5793,Z1113,Z1113⟩,⟨Z2238,(R Z7211 u116 116),Z2238,Z2238⟩,Z3259⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z5021,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1401 27),(R Z6414 u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R Z7349 u116 116),Z2435,Z2435⟩,Z3496⟩,⟨⟨Z640,Z5190,Z640,Z640⟩,⟨(R u91 Z1584 91),(R Z6793 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2758,Z7565,Z2758,Z2758⟩,Z3752⟩,⟨⟨Z887,Z5451,Z887,Z887⟩,⟨(R u37 (R u34 Z1911 34) 37),Z7059,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R u121 Z2982 121),Z7784,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4532,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1200 u85 85),Z5851,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2313 101),Z7245,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u65 Z443 65),Z5074,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1470,(R Z6629 u108 108),Z1470,Z1470⟩,⟨(R u80 Z2477 80),Z7383,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3570⟩,⟨⟨(R u80 (R u70 Z699 70) 80),Z5321,(R u80 (R u70 Z699 70) 80),(R u80 (R u70 Z699 70) 80)⟩,⟨(R u80 Z1651 80),(R Z6817 u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2824,(R (R (R Z7614 u85 85) u108 108) u116 116),Z2824,Z2824⟩,Z3814⟩,⟨⟨Z926,Z5536,Z926,Z926⟩,⟨(R u101 Z1998 101),(R (R Z7100 u85 85) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z3100 u116 116),(R Z7825 u108 108),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4612,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,Z6126,Z1321,Z1321⟩,⟨Z2355,(R Z7279 u116 116),Z2355,Z2355⟩,Z3341⟩,⟨⟨Z504,Z5108,Z504,Z504⟩,⟨Z1513,Z6710,Z1513,Z1513⟩,⟨Z2594,(R Z7496 u85 85),Z2594,Z2594⟩,Z3615⟩,⟨⟨(R Z749 u16 16),Z5362,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1812,(R Z6864 u108 108),Z1812,Z1812⟩,⟨(R u121 Z2931 121),Z7700,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3861⟩,⟨⟨(R u91 Z971 91),Z5673,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u34 Z2132 34),Z7140,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z3150 121),(R Z7844 u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4688,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z1382 91),Z6250,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,(R Z7313 u108 108),Z2401,Z2401⟩,Z3441⟩,⟨⟨(R u91 Z557 91),Z5154,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1542,Z6758,Z1542,Z1542⟩,⟨Z2657,(R Z7547 u108 108),Z2657,Z2657⟩,Z3663⟩,⟨⟨(R u80 Z809 80),Z5405,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1873 37),Z6882,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u57 Z2949 57),(R Z7723 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4052⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5711,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z2221 u108 108),(R Z7167 u116 116),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3203,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4480,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5805,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2242,(R Z7218 u85 85),Z2242,Z2242⟩,Z3264⟩,⟨⟨(R u8 Z308 8),Z5029,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1421 91),(R Z6442 u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2447,(R Z7363 u108 108),Z2447,Z2447⟩,Z3519⟩,⟨⟨Z647,Z5199,Z647,Z647⟩,⟨(R u91 Z1591 91),Z6801,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2777 u56 56),(R Z7583 u85 85),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3758⟩,⟨⟨Z901,Z5475,Z901,Z901⟩,⟨(R u37 Z1970 37),Z7065,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7790,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4552,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5862,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2325,Z7259,Z2325,Z2325⟩,(R u120 Z3305 120)⟩,⟨⟨Z475,Z5078,Z475,Z475⟩,⟨(R Z1498 u85 85),(R (R Z6638 u108 108) u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2529 121),Z7387,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3578⟩,⟨⟨(R u80 (R u70 Z708 70) 80),Z5337,(R u80 (R u70 Z708 70) 80),(R u80 (R u70 Z708 70) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6834,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2836 120),(R Z7618 u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3821⟩,⟨⟨Z930,Z5548,Z930,Z930⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z7105 u85 85),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z3105,(R (R Z7829 u108 108) u116 116),Z3105,Z3105⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4628,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1331,(R Z6154 u116 116),Z1331,Z1331⟩,⟨Z2374,(R Z7283 u116 116),Z2374,Z2374⟩,Z3395⟩,⟨⟨Z509,Z5115,Z509,Z509⟩,⟨Z1524,(R Z6735 u85 85),Z1524,Z1524⟩,⟨Z2618,Z7513,Z2618,Z2618⟩,Z3632⟩,⟨⟨(R u80 Z754 80),Z5373,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1818,(R Z6868 u108 108),Z1818,Z1818⟩,⟨(R u121 Z2935 121),Z7704,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3866⟩,⟨⟨(R u91 Z980 91),Z5678,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7153 u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3173,Z4312⟩⟩,⟨⟨⟨Z187,Z4708,Z187,Z187⟩,⟨(R u91 Z1387 91),Z6290,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,Z7317,Z2414,Z2414⟩,Z3447⟩,⟨⟨(R Z587 u16 16),Z5163,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1549,Z6762,Z1549,Z1549⟩,⟨Z2667,(R Z7551 u108 108),Z2667,Z2667⟩,Z3670⟩,⟨⟨(R u80 Z816 80),Z5415,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 Z1880 37),Z7042,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2953 57),(R Z7727 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4080⟩,⟨⟨Z1066,Z5753,Z1066,Z1066⟩,⟨Z2226,Z7171,Z2226,Z2226⟩,Z3207,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1158 24),Z5816,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2276,(R (R Z7223 u85 85) u116 116),Z2276,Z2276⟩,Z3270⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5061,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1425 91),(R Z6518 u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2461 u16 16) u40 40),Z7367,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3525⟩,⟨⟨(R Z669 u69 69),Z5255,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1598 91),Z6805,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2781 120),(R (R Z7598 u85 85) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3783⟩,⟨⟨Z909,Z5515,Z909,Z909⟩,⟨(R u37 Z1974 37),(R Z7088 u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7796,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4188⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4568,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z6002 u108 108),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2342,Z7263,Z2342,Z2342⟩,Z3313⟩,⟨⟨Z483,Z5083,Z483,Z483⟩,⟨Z1502,Z6670,Z1502,Z1502⟩,⟨(R u34 Z2557 34),(R Z7392 u116 116),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3595⟩,⟨⟨(R u80 Z713 80),Z5346,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z6838,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u120 Z2841 120),(R Z7622 u85 85),(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3825⟩,⟨⟨Z935,Z5570,Z935,Z935⟩,⟨(R u121 Z2093 121),Z7122,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3132 121),Z7834,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4648,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z6178,Z1356,Z1356⟩,⟨(R Z2380 u102 102),(R Z7287 u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3417⟩,⟨⟨(R u27 Z522 27),Z5127,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1529,(R Z6744 u116 116),Z1529,Z1529⟩,⟨(R Z2644 u116 116),(R Z7518 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3639⟩,⟨⟨(R u80 Z759 80),Z5383,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1826,Z6872,Z1826,Z1826⟩,⟨(R u121 Z2941 121),(R Z7715 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3875⟩,⟨⟨(R u24 Z1002 24),Z5687,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2175,(R Z7157 u108 108),Z2175,Z2175⟩,Z3187,Z4344⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4908,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1391 91),(R Z6374 u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2424,(R Z7326 u85 85),Z2424,Z2424⟩,Z3460⟩,⟨⟨(R u80 Z592 80),Z5172,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1560 27),Z6768,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),Z7556,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3729⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5422,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u101 Z1894 101),Z7048,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2974 121),Z7731,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4096⟩,⟨⟨(R u24 Z1097 24),Z5761,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2230,Z7183,Z2230,Z2230⟩,Z3211,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4516,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5841,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),Z7239,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3277⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5070,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u91 Z1429 91),(R Z6586 u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z7379 u108 108) u116 116),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3564⟩,⟨⟨Z681,Z5296,Z681,Z681⟩,⟨(R u80 Z1635 80),(R Z6813 u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u120 Z2794 120),(R Z7602 u85 85),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3799⟩,⟨⟨Z920,Z5526,Z920,Z920⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7092,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z3074,(R Z7821 u108 108),Z3074,Z3074⟩,Z4204⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4588,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6022,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2351,(R Z7275 u108 108),Z2351,Z2351⟩,Z3325⟩,⟨⟨Z497,Z5095,Z497,Z497⟩,⟨Z1508,(R Z6698 u116 116),Z1508,Z1508⟩,⟨(R Z2589 u116 116),Z7396,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3602⟩,⟨⟨Z724,Z5354,Z724,Z724⟩,⟨Z1773,Z6853,Z1773,Z1773⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z7629 u85 85) u116 116),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3854⟩,⟨⟨(R u27 Z954 27),Z5578,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2112,Z7126,Z2112,Z2112⟩,⟨(R u121 Z3142 121),(R Z7839 u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1378 91),(R Z6218 u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,Z7291,Z2389,Z2389⟩,Z3433⟩,⟨⟨(R u91 Z548 91),Z5136,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1537,Z6750,Z1537,Z1537⟩,⟨Z2650,Z7533,Z2650,Z2650⟩,Z3645⟩,⟨⟨Z776,Z5400,Z776,Z776⟩,⟨(R u34 Z1834 34),Z6877,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u121 Z2945 121),(R Z7719 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3881⟩,⟨⟨Z1018,Z5692,Z1018,Z1018⟩,⟨Z2207,Z7162,Z2207,Z2207⟩,Z3196,Z4364⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5012,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1397 27),Z6390,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2431,(R Z7330 u85 85),Z2431,Z2431⟩,Z3488⟩,⟨⟨(R Z615 u108 108),Z5177,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1570 27),(R Z6775 u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2732 101),Z7560,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3746⟩,⟨⟨(R u1 Z836 1),Z5432,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1899 101),Z7052,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2978 121),(R Z7779 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4120⟩,⟨⟨Z1104,Z5776,Z1104,Z1104⟩,⟨Z2234,Z7187,Z2234,Z2234⟩,Z3236,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4468,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1138 70),Z5796,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2239,Z7212,Z2239,Z2239⟩,Z3260⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z5022,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u27 Z1402 27),(R (R Z6422 u85 85) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2436,Z7350,Z2436,Z2436⟩,Z3512⟩,⟨⟨Z642,Z5191,Z642,Z642⟩,⟨(R u91 Z1585 91),Z6795,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2774 u56 56),(R Z7579 u85 85),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3754⟩,⟨⟨Z894,Z5452,Z894,Z894⟩,⟨(R u37 Z1913 37),(R Z7061 u108 108),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7785,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4144⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4536,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 Z1202 24),Z5854,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2316 101),Z7246,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u120 Z3299 120)⟩,⟨⟨Z455,Z5075,Z455,Z455⟩,⟨(R Z1494 u85 85),(R Z6630 u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z7384 u116 116),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3572⟩,⟨⟨(R u80 Z700 80),Z5333,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1654 u88 88),Z6830,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2829 u56 56),(R (R Z7615 u85 85) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3816⟩,⟨⟨Z927,Z5537,Z927,Z927⟩,⟨(R u101 Z1999 101),(R Z7101 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z3101 u108 108),(R Z7826 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1324,Z6134,Z1324,Z1324⟩,⟨Z2367,Z7280,Z2367,Z2367⟩,Z3352⟩,⟨⟨Z506,Z5109,Z506,Z506⟩,⟨Z1516,Z6731,Z1516,Z1516⟩,⟨Z2597,(R (R Z7497 u85 85) u116 116),Z2597,Z2597⟩,Z3616⟩,⟨⟨(R u80 Z751 80),Z5366,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1813,(R (R Z6865 u108 108) u116 116),Z1813,Z1813⟩,⟨(R u121 Z2932 121),(R Z7701 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3862⟩,⟨⟨(R u91 Z973 91),Z5674,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u34 Z2135 34),(R Z7141 u116 116),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z3155,(R Z7845 u116 116),Z3155,Z3155⟩,Z4296⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4692,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u91 Z1383 91),Z6258,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2403,Z7314,Z2403,Z2403⟩,Z3443⟩,⟨⟨Z565,Z5158,Z565,Z565⟩,⟨Z1544,Z6759,Z1544,Z1544⟩,⟨Z2661,(R (R Z7548 u108 108) u116 116),Z2661,Z2661⟩,Z3665⟩,⟨⟨(R u80 Z810 80),Z5407,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u37 Z1875 37),Z6883,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u57 Z2950 57),Z7724,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4060⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5712,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2222,(R Z7168 u116 116),Z2222,Z2222⟩,Z3204,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4484,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1148,Z5806,Z1148,Z1148⟩,⟨Z2243,(R (R Z7220 u85 85) u108 108),Z2243,Z2243⟩,Z3265⟩,⟨⟨(R u8 Z309 8),Z5033,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1422 91),(R Z6446 u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2458 u16 16),Z7364,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3521⟩,⟨⟨(R Z665 u69 69),Z5206,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1592 91),(R Z6802 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2778,(R (R Z7584 u85 85) u116 116),Z2778,Z2778⟩,Z3760⟩,⟨⟨Z904,Z5479,Z904,Z904⟩,⟨(R u37 Z1971 37),Z7066,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7791 u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4172⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4553,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5958,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2329,Z7260,Z2329,Z2329⟩,(R u120 Z3307 120)⟩,⟨⟨Z480,Z5079,Z480,Z480⟩,⟨(R Z1499 u85 85),(R Z6646 u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2541,(R Z7388 u116 116),Z2541,Z2541⟩,Z3579⟩,⟨⟨(R u80 Z710 80),Z5338,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u34 Z1726 34),(R Z6835 u116 116),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u120 Z2837 120),(R (R Z7619 u85 85) u116 116),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3822⟩,⟨⟨Z931,Z5552,Z931,Z931⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R Z7106 u85 85),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u57 Z3106 57),(R Z7830 u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,Z6158,Z1353,Z1353⟩,⟨(R Z2376 u102 102),Z7284,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3412⟩,⟨⟨Z511,Z5116,Z511,Z511⟩,⟨Z1526,Z6737,Z1526,Z1526⟩,⟨Z2639,(R Z7515 u108 108),Z2639,Z2639⟩,Z3633⟩,⟨⟨(R u80 Z755 80),Z5376,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u34 Z1820 34),Z6869,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u121 Z2938 121),(R Z7712 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3868⟩,⟨⟨(R u91 Z982 91),Z5679,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2168 u98 98),(R (R Z7154 u108 108) u116 116),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3174,Z4320⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4724,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1388 91),(R Z6350 u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z7318,Z2415,Z2415⟩,Z3449⟩,⟨⟨(R Z588 u16 16),Z5164,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1554 27),Z6763,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2670 u56 56),Z7552,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3697⟩,⟨⟨(R u80 Z819 80),Z5416,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1881 37),Z7044,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2955 57),(R Z7728 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4084⟩,⟨⟨Z1067,Z5755,Z1067,Z1067⟩,⟨Z2227,(R Z7175 u85 85),Z2227,Z2227⟩,Z3208,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4504,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,Z5820,Z1164,Z1164⟩,⟨(R u37 Z2278 37),(R Z7224 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3271⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5064,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1426 91),Z6529,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2463 104),Z7368,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3545⟩,⟨⟨Z671,Z5278,Z671,Z671⟩,⟨Z1606,(R Z6807 u85 85),Z1606,Z1606⟩,⟨(R u120 Z2783 120),(R Z7599 u85 85),(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3784⟩,⟨⟨Z910,Z5516,Z910,Z910⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7089,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z3052,(R Z7818 u108 108),Z3052,Z3052⟩,Z4192⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6014 u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2345,(R Z7272 u108 108),Z2345,Z2345⟩,Z3321⟩,⟨⟨Z484,Z5085,Z484,Z484⟩,⟨Z1504,(R Z6674 u116 116),Z1504,Z1504⟩,⟨(R u34 Z2560 34),(R Z7393 u116 116),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3596⟩,⟨⟨(R u70 Z714 70),Z5349,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6849 u108 108),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2858,(R (R Z7623 u85 85) u116 116),Z2858,Z2858⟩,Z3830⟩,⟨⟨Z936,Z5572,Z936,Z936⟩,⟨(R u121 Z2102 121),Z7123,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3136 121),Z7835,(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,Z6190,Z1358,Z1358⟩,⟨(R Z2381 u102 102),(R Z7288 u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3418⟩,⟨⟨(R u27 Z531 27),Z5129,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1534,Z6745,Z1534,Z1534⟩,⟨(R Z2645 u116 116),Z7520,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3641⟩,⟨⟨(R u80 Z760 80),Z5384,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1827,Z6873,Z1827,Z1827⟩,⟨(R u121 Z2942 121),(R Z7716 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3876⟩,⟨⟨Z1005,Z5688,Z1005,Z1005⟩,⟨Z2193,(R Z7159 u116 116),Z2193,Z2193⟩,Z3192,Z4348⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4943,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1393 91),Z6378,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,(R Z7327 u85 85),Z2427,Z2427⟩,Z3463⟩,⟨⟨(R u80 Z596 80),Z5173,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1564 27),(R Z6772 u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2710 37),(R Z7557 u116 116),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3742⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5426,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u101 Z1895 101),(R Z7049 u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2975 121),(R Z7776 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4100⟩,⟨⟨(R u24 Z1099 24),Z5765,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2231,(R Z7184 u116 116),Z2231,Z2231⟩,Z3219,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4520,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5842,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),Z7242,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3280⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z5071,(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨(R u91 Z1430 91),Z6590,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u80 Z2471 80),(R Z7380 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3566⟩,⟨⟨Z690,Z5310,Z690,Z690⟩,⟨(R u80 Z1642 80),(R (R Z6814 u85 85) u116 116),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2797,(R Z7604 u85 85),Z2797,Z2797⟩,Z3810⟩,⟨⟨Z921,Z5527,Z921,Z921⟩,⟨(R u101 Z1995 101),Z7093,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3075,(R Z7822 u108 108),Z3075,Z3075⟩,Z4208⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4592,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6026,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2352,(R Z7276 u108 108),Z2352,Z2352⟩,Z3326⟩,⟨⟨Z498,Z5099,Z498,Z498⟩,⟨Z1509,Z6702,Z1509,Z1509⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z7490 u85 85),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3604⟩,⟨⟨Z739,Z5356,Z739,Z739⟩,⟨(R Z1786 u33 33),Z6854,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R Z7631 u85 85),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩,Z3858⟩,⟨⟨(R u91 Z964 91),Z5579,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2117,Z7127,Z2117,Z2117⟩,⟨(R u121 Z3143 121),Z7840,(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4280⟩⟩,⟨⟨⟨Z141,Z4672,Z141,Z141⟩,⟨(R u91 Z1379 91),Z6222,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z7292,Z2392,Z2392⟩,Z3434⟩,⟨⟨(R u91 Z550 91),Z5137,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1538,(R Z6751 u85 85),Z1538,Z1538⟩,⟨Z2651,Z7536,Z2651,Z2651⟩,Z3647⟩,⟨⟨(R u80 Z804 80),Z5401,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1838,(R Z6878 u116 116),Z1838,Z1838⟩,⟨Z2946,Z7720,Z2946,Z2946⟩,Z3883⟩,⟨⟨Z1029,Z5705,Z1029,Z1029⟩,⟨(R Z2217 u108 108),(R Z7163 u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3198,Z4368⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z5013,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u27 Z1398 27),Z6394,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,(R Z7331 u85 85),Z2432,Z2432⟩,Z3491⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨(R u27 Z1571 27),Z6776,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2734 101),(R Z7561 u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3747⟩,⟨⟨(R u65 Z859 65),Z5441,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1901 101),Z7054,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2979 121),(R Z7780 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4124⟩,⟨⟨(R u24 Z1106 24),Z5780,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2235,Z7206,Z2235,Z2235⟩,Z3240,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4472,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u70 Z1140 70),Z5799,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2240,Z7213,Z2240,Z2240⟩,Z3262⟩,⟨⟨Z300,Z5023,Z300,Z300⟩,⟨(R u27 Z1403 27),(R (R Z6434 u85 85) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,Z7351,Z2438,Z2438⟩,Z3515⟩,⟨⟨Z643,Z5192,Z643,Z643⟩,⟨(R u91 Z1586 91),(R Z6799 u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2775 u56 56),(R (R Z7581 u85 85) u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3756⟩,⟨⟨Z896,Z5462,Z896,Z896⟩,⟨Z1958,Z7063,Z1958,Z1958⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7787 u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4148⟩⟩,⟨⟨⟨Z35,Z4544,Z35,Z35⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5860,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u101 Z2317 101),Z7247,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u120 Z3301 120)⟩,⟨⟨Z459,Z5076,Z459,Z459⟩,⟨(R Z1495 u85 85),(R Z6634 u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),Z7385,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3574⟩,⟨⟨(R u80 Z701 80),Z5334,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6832 u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2830 u56 56),(R (R Z7616 u85 85) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3817⟩,⟨⟨Z928,Z5545,Z928,Z928⟩,⟨(R u101 Z2000 101),(R Z7102 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7827 u108 108) u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1329,(R Z6142 u108 108),Z1329,Z1329⟩,⟨Z2368,Z7281,Z2368,Z2368⟩,Z3359⟩,⟨⟨Z507,Z5112,Z507,Z507⟩,⟨Z1519,Z6732,Z1519,Z1519⟩,⟨Z2600,(R Z7498 u85 85),Z2600,Z2600⟩,Z3619⟩,⟨⟨(R u80 Z752 80),Z5370,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1814,(R Z6866 u108 108),Z1814,Z1814⟩,⟨(R u121 Z2933 121),Z7702,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3863⟩,⟨⟨(R u91 Z977 91),Z5675,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7144,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z3158,Z7847,Z3158,Z3158⟩,Z4304⟩⟩,⟨⟨⟨Z165,Z4700,Z165,Z165⟩,⟨(R u91 Z1384 91),(R Z6278 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z7315,Z2404,Z2404⟩,Z3445⟩,⟨⟨Z580,Z5160,Z580,Z580⟩,⟨Z1545,(R Z6760 u116 116),Z1545,Z1545⟩,⟨Z2662,(R Z7549 u108 108),Z2662,Z2662⟩,Z3666⟩,⟨⟨(R u80 Z813 80),Z5409,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u37 Z1876 37),Z7039,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u57 Z2951 57),Z7725,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4068⟩,⟨⟨Z1063,Z5719,Z1063,Z1063⟩,⟨Z2224,(R Z7169 u116 116),Z2224,Z2224⟩,Z3205,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1151 24),Z5810,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2244,(R Z7221 u85 85),Z2244,Z2244⟩,Z3267⟩,⟨⟨(R u8 Z310 8),Z5039,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u91 Z1423 91),Z6498,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2459 u16 16) u40 40),Z7365,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3522⟩,⟨⟨(R Z666 u69 69),Z5249,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1596 91),Z6803,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2779 u56 56),(R Z7586 u85 85),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3762⟩,⟨⟨Z906,Z5510,Z906,Z906⟩,⟨(R u37 Z1972 37),(R Z7082 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7793 u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4556,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5974,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2335,(R Z7261 u116 116),Z2335,Z2335⟩,(R u120 Z3308 120)⟩,⟨⟨Z481,Z5081,Z481,Z481⟩,⟨Z1500,Z6656,Z1500,Z1500⟩,⟨(R u34 Z2553 34),Z7389,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3589⟩,⟨⟨(R u80 (R u70 Z711 70) 80),Z5339,(R u80 (R u70 Z711 70) 80),(R u80 (R u70 Z711 70) 80)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z6836,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u120 Z2839 120),(R Z7620 u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3823⟩,⟨⟨Z933,Z5553,Z933,Z933⟩,⟨(R u57 Z2067 57),Z7119,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3112 57),(R Z7831 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4640,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,Z6162,Z1354,Z1354⟩,⟨(R Z2377 u102 102),Z7285,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3413⟩,⟨⟨Z512,Z5121,Z512,Z512⟩,⟨Z1527,(R Z6741 u108 108),Z1527,Z1527⟩,⟨(R Z2641 u116 116),Z7516,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3635⟩,⟨⟨(R u80 Z757 80),Z5377,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u34 Z1821 34),(R Z6870 u116 116),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u121 Z2939 121),(R Z7713 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3873⟩,⟨⟨Z989,Z5680,Z989,Z989⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z7155 u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z3178,Z4328⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4728,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1389 91),Z6358,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z7319,Z2418,Z2418⟩,Z3456⟩,⟨⟨(R Z590 u16 16),Z5165,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1558 27),Z6765,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2673 u56 56),(R Z7553 u116 116),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3716⟩,⟨⟨(R u80 Z822 80),Z5417,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 Z1885 37),(R Z7046 u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2956 57),(R Z7729 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4088⟩,⟨⟨Z1095,Z5758,Z1095,Z1095⟩,⟨Z2228,(R Z7181 u108 108),Z2228,Z2228⟩,Z3209,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z5821,Z1193,Z1193⟩,⟨(R u37 Z2285 37),(R Z7225 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3274⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5065,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1427 91),Z6531,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,(R Z7377 u108 108),Z2464,Z2464⟩,Z3550⟩,⟨⟨Z677,Z5282,Z677,Z677⟩,⟨(R u24 Z1621 24),(R (R Z6811 u85 85) u108 108),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u120 Z2790 120),(R Z7600 u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3789⟩,⟨⟨Z914,Z5523,Z914,Z914⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7090,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z3069,(R (R Z7819 u108 108) u116 116),Z3069,Z3069⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4580,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6016 u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2348,(R Z7273 u108 108),Z2348,Z2348⟩,Z3322⟩,⟨⟨Z485,Z5086,Z485,Z485⟩,⟨Z1506,(R Z6690 u116 116),Z1506,Z1506⟩,⟨Z2563,(R Z7394 u116 116),Z2563,Z2563⟩,Z3598⟩,⟨⟨(R u70 Z715 70),Z5350,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6850,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z7624 u85 85),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3835⟩,⟨⟨(R u27 Z941 27),Z5574,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),(R Z7124 u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3137 121),Z7836,(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1365 27),(R Z6206 u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,(R Z7289 u116 116),Z2382,Z2382⟩,Z3420⟩,⟨⟨(R u91 Z544 91),Z5131,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1535,Z6746,Z1535,Z1535⟩,⟨Z2646,Z7521,Z2646,Z2646⟩,Z3642⟩,⟨⟨Z764,Z5388,Z764,Z764⟩,⟨(R u34 Z1832 34),Z6875,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u121 Z2943 121),(R Z7717 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3879⟩,⟨⟨(R u24 Z1008 24),Z5690,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2194,Z7160,Z2194,Z2194⟩,Z3193,Z4352⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4946,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1395 27),(R Z6386 u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,(R (R Z7328 u85 85) u116 116),Z2429,Z2429⟩,Z3464⟩,⟨⟨(R u80 Z602 80),Z5175,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1565 27),Z6773,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2716 37),Z7558,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3743⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5428,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u101 Z1896 101),Z7050,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2976 121),(R Z7777 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4112⟩,⟨⟨Z1100,Z5771,Z1100,Z1100⟩,⟨Z2232,Z7185,Z2232,Z2232⟩,Z3233,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5845,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2310 101),Z7243,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3283⟩,⟨⟨(R u1 Z411 1),Z5072,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1455,Z6594,Z1455,Z1455⟩,⟨(R u104 Z2475 104),(R Z7381 u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3568⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z5313,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u80 Z1644 80),(R Z6815 u85 85),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2804 u102 102),(R (R Z7612 u85 85) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3811⟩,⟨⟨Z922,Z5529,Z922,Z922⟩,⟨(R u101 Z1996 101),Z7094,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3076,(R (R Z7823 u108 108) u116 116),Z3076,Z3076⟩,Z4212⟩⟩,⟨⟨⟨Z88,Z4596,Z88,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6114,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2353,(R Z7277 u108 108),Z2353,Z2353⟩,Z3337⟩,⟨⟨Z499,Z5102,Z499,Z499⟩,⟨Z1510,Z6704,Z1510,Z1510⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7494 u85 85) u108 108),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3613⟩,⟨⟨(R Z747 u16 16),Z5360,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1787 u33 33),Z6855,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u57 Z2929 57),(R Z7698 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3859⟩,⟨⟨(R u91 Z967 91),Z5654,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z2128 34),(R Z7138 u108 108),(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u121 Z3144 121),Z7841,(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4284⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4676,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u91 Z1380 91),Z6224,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2394,(R Z7307 u85 85),Z2394,Z2394⟩,Z3437⟩,⟨⟨(R u91 Z554 91),Z5146,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1540,Z6753,Z1540,Z1540⟩,⟨Z2655,Z7537,Z2655,Z2655⟩,Z3649⟩,⟨⟨(R u80 Z806 80),Z5402,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u104 Z1851 104),(R Z6879 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2947 57),Z7721,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3885⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5706,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z2219 u108 108),Z7164,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3200,Z4372⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z5014,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1399 27),Z6398,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2433,Z7347,Z2433,Z2433⟩,Z3493⟩,⟨⟨Z621,Z5180,Z621,Z621⟩,⟨(R u27 Z1572 27),Z6777,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2748 u85 85),(R Z7562 u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3749⟩,⟨⟨(R u65 Z866 65),Z5443,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z7055 u85 85),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2980 121),(R Z7781 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4128⟩,⟨⟨(R u24 Z1108 24),Z5789,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2236,(R Z7208 u108 108),Z2236,Z2236⟩,Z3247,Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20544 ok20544)
