import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s30923 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424537) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 1116985075893731368) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 9297969753449839362088) (lf 141300197728417) (lf 141300197728417)) (node (lf 107598678058756990325784612) (lf 15838576682) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 663567) (lf 3260741) (lf 663567) (lf 663567)) (node (lf 8781505959783715618958) (lf 1144013270727770164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695949) (lf 7379535397975390371892) (lf 1695949) (lf 1695949)) (node (lf 16980484325) (lf 6493974567954688507918) (lf 16980484325) (lf 16980484325))) (node (node (lf 828750302635278484) (lf 3375481) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564823) (lf 1144030866671910996) (lf 1564823) (lf 1564823)) (node (lf 14295916741) (lf 13289021510) (lf 14295916741) (lf 14295916741)) (node (lf 7852564565) (lf 792721502327144480) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218043535) (lf 878304192388087836) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 6862972507520915324956) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718556701) (lf 130851414065166) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 9445795929609149972560) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3326245) (lf 1335443) (lf 1335443)) (node (lf 101166882300070) (lf 954857688331354156) (lf 101166882300070) (lf 101166882300070)) (node (lf 1728707) (lf 8486529186987256873000) (lf 1728707) (lf 1728707)) (node (lf 57731273482311) (lf 120958896275516) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 1135014320964337722) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436448837) (lf 9298194943326812946490) (lf 5436448837) (lf 5436448837)) (node (lf 16040911023) (lf 8191075026037589147668) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1144039659006836836) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 16577839214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 8117414159328276348964) (lf 974935) (lf 974935))) (node (node (lf 35736342732825) (lf 1144000076588236828) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 9297996768450533867548) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364418591) (lf 140747421515796) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054))) (node (node (node (lf 581639) (lf 3309873) (lf 581639) (lf 581639)) (node (lf 59927477723173) (lf 900815592314437678) (lf 59927477723173) (lf 59927477723173)) (node (lf 56630687899719) (lf 7379535393577343860780) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 122059079008326) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283283) (lf 3162463) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 1135014321366990912) (lf 1466515) (lf 1466515)) (node (lf 6375989319) (lf 9371981927318366765128) (lf 6375989319) (lf 6375989319)) (node (lf 140753462198448) (lf 7674737328758622568468) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 103914654638235) (lf 878300893584719896) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 9297933715856727310360) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711868617) (lf 936856480001851443) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 8781532981377116962864) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 963857191004717086) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 6346436652957855711262) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 10737762336) (lf 1826977) (lf 1826977)) (lf 2105597))) (node (node (node (lf 1138699) (lf 3473723) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 837768491234181172) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729796874309) (lf 8486529189186280128556) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 14899019870) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838725143) (lf 3244397) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 1135017070347386952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513254010252525640) (lf 16577101844) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023603) (lf 7231970438291049119770) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165851) (lf 1116999920173121560) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860077) (lf 7379454319987958022172) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869851) (lf 135805658841192) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 9445624786226239815748) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6641602578041397330052) (lf 878300894658461736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567457) (lf 7822194198753371848744) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772459235) (lf 108862657576996) (lf 15772459235) (lf 15772459235)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1144006673658003496) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 9150422822457658785832) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 125909316706469) (lf 107763951239216) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 663585) (lf 3211591) (lf 663585) (lf 663585)) (node (lf 35737416622125) (lf 878307492936286266) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679499) (lf 9371846808334429126708) (lf 1679499) (lf 1679499)) (node (lf 16980484269) (lf 8117288046444081840142) (lf 16980484269) (lf 16980484269))) (node (node (lf 85232590831888008332066826) (lf 3473785) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023575) (lf 1117010364661170262) (lf 2023575) (lf 2023575)) (node (lf 14832804037) (lf 13960110160) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 8191246169420499304480) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104918) (lf 900827138327379996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 8486285986010308657180) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492372788973043740) (lf 90169885884436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872510601273245884) (lf 8781713149551467921500) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 90068884478223274941366282) (lf 1026927928967725100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115943860034904130) (lf 9150620980841263448104) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273252903) (lf 130854501072956) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686313) (lf 900827140743299136) (lf 11879686313) (lf 11879686313)) (node (lf 7315497029) (lf 8412670170690432434248) (lf 7315497029) (lf 7315497029)) (node (lf 9372022478413690945710) (lf 6936714443421567451156) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025429) (lf 125353654517827) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526441) (lf 1135033563021803622) (lf 12953526441) (lf 12953526441)) (node (lf 14430134471) (lf 882803943187972116) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 9445624768634053771300) (lf 2023639) (lf 2023639))) (node (node (lf 106113677910169) (lf 774706006654812190) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697948) (lf 8412616103305648078876) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12913288357382309134366) (lf 96767358402586) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 70927023808577))) (node (node (node (lf 10134610055) (lf 3473717) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 1026916381881040942) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023044231) (lf 9150449846254446313516) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 140750776959046) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 954873081494143048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989263) (lf 9150621006130030886998) (lf 6375989263) (lf 6375989263)) (node (lf 958563) (lf 8191345242015231868948) (lf 958563) (lf 958563))) (node (node (lf 121508719730843) (lf 878307490654584856) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 7822320290746845429784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2040021) (lf 1112519962998456388) (lf 2040021) (lf 2040021)) (node (lf 17114833147) (lf 7305793462074738245692) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528894341157) (lf 1116979578335592478) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 7822194193255813709854) (lf 12953575599) (lf 12953575599)) (node (lf 1810593) (lf 108862389141536) (lf 1810593) (lf 1810593)) (lf 17249018049))) (node (node (node (lf 1171595) (lf 3195197) (lf 1171595) (lf 1171595)) (node (lf 91277957943849737030778894) (lf 900818890849321012) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912455614661) (lf 9298276000423524368428) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 15838576744) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3162479) (lf 14429708439) (lf 14429708439)) (node (lf 466967) (lf 1144024269602144328) (lf 466967) (lf 466967)) (node (lf 1712329) (lf 16577200160) (lf 1712329) (lf 1712329)) (node (lf 1859795) (lf 738678302637850656) (lf 1859795) (lf 1859795))) (node (node (lf 86440483642843358226989070) (lf 1144021517937393688) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311925) (lf 9297915703657241051164) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853203) (lf 87970459942926) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 8781641078763290329156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412526040113556504708) (lf 878307491728326696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 9150359772062875484200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8634112179769926238370) (lf 11006705700) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 810742500255236140) (lf 7046832169) (lf 7046832169)) (node (lf 9445602264933327044768) (lf 9298023796645367906344) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134705543946405) (lf 122057602613296) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 954870335869190202) (lf 4362477615) (lf 4362477615)) (node (lf 1695883) (lf 8412616119798322495546) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 882783599270068238) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 1144031962425442390) (lf 3825639465) (lf 3825639465)) (node (lf 16443416725) (lf 16577691740) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 999887085186564128) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 1026906486276390940) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 6862999529118679597084) (lf 106115557138605) (lf 106115557138605)) (node (lf 14832853205) (lf 107762072190996) (lf 14832853205) (lf 14832853205)) (lf 115457138711704186634747966))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1116999921515298860) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 9372080988917983051816) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118569510) (lf 120959433146436) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 963877535526600768) (lf 1466419) (lf 1466419)) (node (lf 14832738501) (lf 9150548940839411433544) (lf 14832738501) (lf 14832738501)) (node (lf 17248936145) (lf 8707601874500905631764) (lf 17248936145) (lf 17248936145))) (node (node (lf 51129505521685) (lf 878288798956634136) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 1144050654123114616) (lf 16711622825) (lf 16711622825)) (node (lf 14430036119) (lf 98417296883748) (lf 14430036119) (lf 14430036119)) (node (lf 113643749955258445950943288) (lf 107759119401002) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813401) (lf 878300893987373086) (lf 10805813401) (lf 10805813401)) (node (lf 1564735) (lf 9371846795140289593372) (lf 1564735) (lf 1564735)) (node (lf 14966972575) (lf 114359544709146) (lf 14966972575) (lf 14966972575)) (lf 17249067261))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 129754989985965) (lf 1116988374428614702) (lf 129754989985965) (lf 129754989985965)) (node (lf 8486466157489704943750) (lf 8412616112101741101100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139051561) (lf 129756331606096) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822230218758660702340) (lf 3457381) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1026930675532202056) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448463) (lf 9298276031209849946212) (lf 14027448463) (lf 14027448463)) (node (lf 111830139851395718072385586) (lf 6936696432321592819738) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121508719730837) (lf 954870333587488792) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 6420178592157042720796) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711852185) (lf 1112519963132674118) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 9445615774628938547260) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905424130211) (lf 1144001176099864606) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325087) (lf 9150485867354883948574) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 10738270240) (lf 1712289) (lf 1712289)) (lf 3227907))) (node (node (node (lf 81605370723245044522893318) (lf 3408193) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 963869285632622644) (lf 131404458762415) (lf 131404458762415)) (node (lf 114362699792580) (lf 9150485876150976970798) (lf 114362699792580) (lf 114362699792580)) (node (lf 13429788191944845590604) (lf 140753327095916) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10330428900450345598996) (lf 3285391) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564857) (lf 1026937276360065108) (lf 1564857) (lf 1564857)) (node (lf 14430134419) (lf 2023466) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 846764694902751264) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282395) (lf 878294296783290396) (lf 105014166282395) (lf 105014166282395)) (node (lf 33538661785629) (lf 7084324429206577840156) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846151899) (lf 103363622961166) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 1071964470836527172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6912548903) (lf 954855489308098600) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 7379481348182792060968) (lf 106115691421873) (lf 106115691421873)) (node (lf 55531981545509) (lf 11811553322) (lf 55531981545509) (lf 55531981545509)) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 828759099802173604) (lf 864785695783780396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 581699) (lf 9150485872852442087464) (lf 581699) (lf 581699)) (node (lf 1099004218327990436) (lf 140749300564016) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161191059) (lf 3293515) (lf 14161191059) (lf 14161191059)) (node (lf 4362477609) (lf 1035930178205564986) (lf 4362477609) (lf 4362477609)) (node (lf 1794187) (lf 8486529196882861523002) (lf 1794187) (lf 1794187)) (node (lf 13503584176538181550126) (lf 7231817312605183361044) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 8043492070650799079562) (lf 3441021) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 1117018061242564708) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 2023528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 1153011673150603300) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214846489) (lf 1116999920441557020) (lf 2214846489) (lf 2214846489)) (node (lf 139101174472877) (lf 7379535384781250838556) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832803997) (lf 122055723565076) (lf 14832803997) (lf 14832803997)) (lf 9445881521099734106334))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 810743599766863918) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 6862999537914772619308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 130855037943876) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 83418980840616371656237060) (lf 3195229) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417811) (lf 1035935129564659776) (lf 417811) (lf 417811)) (node (lf 5436465223) (lf 9298185943824139583560) (lf 5436465223) (lf 5436465223)) (node (lf 17248919729) (lf 7305793440084505690132) (lf 17248919729) (lf 17248919729))) (node (node (lf 85837127663781805736280084) (lf 878296495538143256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064422427) (lf 6198808653873847435288) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430150809) (lf 1062947929356861476) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 1153052355081388074) (lf 17249018101) (lf 17249018101))) (node (node (lf 2885984291) (lf 900806796221415454) (lf 2885984291) (lf 2885984291)) (node (lf 8523358271) (lf 9298185919634883772444) (lf 8523358271) (lf 8523358271)) (node (lf 1827037) (lf 129752707727386) (lf 1827037) (lf 1827037)) (lf 2105599))) (node (node (node (lf 598041) (lf 3522871) (lf 598041) (lf 598041)) (node (lf 61026184060971) (lf 1144009972192886830) (lf 61026184060971) (lf 61026184060971)) (node (lf 4899528773) (lf 9371846803936382615596) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 14764802140) (lf 1925227) (lf 1925227))) (node (node (lf 1677910035) (lf 3457383) (lf 1677910035) (lf 1677910035)) (node (lf 134702859460757) (lf 1035937878545055816) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040845519) (lf 12013649934) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 720660609754202138) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873428) (lf 1026927927625547800) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 33539064504365) (lf 9150296715071022415900) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711753881) (lf 1112519963803762768) (lf 16711753881) (lf 16711753881)) (node (lf 2072701) (lf 7674737355146901635140) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 878296496611885096) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 6641602578033813061672) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 11006197796) (lf 1859683) (lf 1859683)) (lf 3326211))) (node (node (node (lf 927837191354310794) (lf 3547567) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 855780697969049742) (lf 1035935128759353396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 745539) (lf 9150620984139798331438) (lf 745539) (lf 745539)) (node (lf 110016824868412175078228012) (lf 6051198666989325418510) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715631349909) (lf 3391859) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564851) (lf 1117009268907638868) (lf 1564851) (lf 1564851)) (node (lf 51132995510293) (lf 16577429564) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 1062937480237760544) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326799) (lf 878297595318222876) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919687708) (lf 8486276978811053899804) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9224371956933029675162) (lf 120955809267726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 8707854103567829532742) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11342766215) (lf 1026913083346157608) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 9371729708147047514152) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162274341) (lf 13959299114) (lf 59930162274341) (lf 59930162274341)) (lf 3227925))))) (node (node (node (node (node (lf 548883) (lf 3490073) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1116999921246863400) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 7084387486198430908456) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076771388835266596) (lf 15972810794) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436088335) (lf 3293509) (lf 5436088335) (lf 5436088335)) (node (lf 1071961176664227982) (lf 1144013269854871604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679555) (lf 9297996781644673400884) (lf 1679555) (lf 1679555)) (node (lf 15906676941) (lf 7231844330904412749838) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 1026938372113596502) (lf 2023615) (lf 2023615)) (node (lf 14295916693) (lf 13288529990) (lf 14295916693) (lf 14295916693)) (node (lf 7852564533) (lf 8707655924293503942688) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592719) (lf 864776899690758172) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 7379481341585722294300) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718491165) (lf 140747018862606) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345131196) (lf 9445804936808404729936) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 101166882300068) (lf 954870334929666092) (lf 101166882300068) (lf 101166882300068)) (node (lf 1859779) (lf 9150611973642008690728) (lf 1859779) (lf 1859779)) (node (lf 57731273482279) (lf 122058407919676) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 15944596496403) (lf 3293521) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702697) (lf 1144016569262653498) (lf 11879702697) (lf 11879702697)) (node (lf 6241787981) (lf 9298059838636526469184) (lf 6241787981) (lf 6241787981)) (node (lf 17114718383) (lf 720657311219318804) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236565) (lf 3539327) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 1144039662764933220) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419007622332438) (lf 17181335680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 7674728330355460833316) (lf 2040055) (lf 2040055))) (node (node (lf 4362346525) (lf 1144021518205829148) (lf 4362346525) (lf 4362346525)) (node (lf 139100905906333) (lf 9371783744745506291740) (lf 139100905906333) (lf 139100905906333)) (node (lf 12913288357382577635406) (lf 87971265249306) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 2105473))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865974057410596) (lf 900827139535339566) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 98530627489893313900199942) (lf 7822257251347178405932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 13288407110) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339658901) (lf 3211615) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 1144019867797536832) (lf 1482805) (lf 1482805)) (node (lf 7449731143) (lf 9298276015816687157320) (lf 7449731143) (lf 7449731143)) (node (lf 130857723101360) (lf 8117459186528457113620) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 121506840682651) (lf 837753102903230488) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001394393243) (lf 7379508360984463310872) (lf 138001394393243) (lf 138001394393243)) (node (lf 14430052505) (lf 936856486645727300) (lf 14430052505) (lf 14430052505)) (node (lf 8389615723) (lf 891809490222497840) (lf 8389615723) (lf 8389615723))) (node (node (lf 29140078370853) (lf 1026907585788018718) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 6420223629252828135454) (lf 8523341871) (lf 8523341871)) (node (lf 14966988961) (lf 96767761055776) (lf 14966988961) (lf 14966988961)) (lf 17249050817))) (node (node (node (lf 122891) (lf 3506491) (lf 122891) (lf 122891)) (node (lf 91276186993368266130636814) (lf 878304193998700596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416069) (lf 9150611975841031946284) (lf 5436416069) (lf 5436416069)) (node (lf 15906726115) (lf 129757271130206) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3260781) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 1144024264971190283) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712335) (lf 12013748250) (lf 1712335) (lf 1712335)) (node (lf 2056419) (lf 8117450182627737239578) (lf 2056419) (lf 2056419))) (node (node (lf 18144022421519) (lf 1134990678310223896) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860061) (lf 8412471988117571960860) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 140754065293416) (lf 6376087579) (lf 6376087579)) (node (lf 70926889361469) (lf 936856481612562500) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8412526040113757855906) (lf 837761898996252712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862534689) (lf 7895981175048344272936) (lf 70922862534689) (lf 70922862534689)) (node (lf 15369789603) (lf 114360215797796) (lf 15369789603) (lf 15369789603)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1144021519011135528) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933595545776) (lf 9297996775047603634216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134706081079493) (lf 108863462883376) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 663601) (lf 3227975) (lf 663601) (lf 663601)) (node (lf 3288719405) (lf 900822189384204346) (lf 3288719405) (lf 3288719405)) (node (lf 1695939) (lf 9298185932829023305780) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 7231916388498450808846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590957989897477251082) (lf 3506553) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361316282518) (lf 1117010368419266646) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832803989) (lf 13959618640) (lf 14832803989) (lf 14832803989)) (node (lf 16712114389) (lf 891800694129475616) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843104910) (lf 954848892238331932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399599773) (lf 9150368772665060474908) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492372788972978204) (lf 9932455956) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2089087) (lf 9445795936206219739228) (lf 2089087) (lf 2089087)))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 90068884532266470469812234) (lf 1035922481624170540) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926090784102505085681668) (lf 9298194933431208296488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365639) (lf 140750105870396) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46731190542357) (lf 3539285) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 954868683447631936) (lf 12953460909) (lf 12953460909)) (node (lf 7315628109) (lf 9150539933640156676168) (lf 7315628109) (lf 7315628109)) (node (lf 17248936173) (lf 7231862348601457147924) (lf 17248936173) (lf 17248936173))) (node (node (lf 51129237069845) (lf 702645114081869848) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526425) (lf 1144040758518464614) (lf 12953526425) (lf 12953526425)) (node (lf 14430134423) (lf 1112496870032703508) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 9445804912619148918820) (lf 2039929) (lf 2039929))) (node (node (lf 10805829785) (lf 878296495940796446) (lf 10805829785) (lf 10805829785)) (node (lf 9298023808194401632412) (lf 8486403079600620503068) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 14967070879) (lf 103364428267546) (lf 14967070879) (lf 14967070879)) (lf 70926889590849))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 1026927929101942830) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466157489772093634) (lf 9298023798844391161900) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273269289) (lf 120960238452816) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 954873085252239432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449731087) (lf 9150621013826612281444) (lf 7449731087) (lf 7449731087)) (node (lf 958547) (lf 990873288862040084) (lf 958547) (lf 958547))) (node (node (lf 103914654638229) (lf 900803497686532120) (lf 103914654638229) (lf 103914654638229)) (node (lf 1126003273486450842) (lf 9371846792941266337816) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1745049) (lf 936857586157355078) (lf 1745049) (lf 1745049)) (node (lf 16980599019) (lf 8117450201319434911804) (lf 16980599019) (lf 16980599019))) (node (node (lf 88253503491431971867082756) (lf 1116999920575774750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 9150368773764572102686) (lf 12953575583) (lf 12953575583)) (node (lf 14832771233) (lf 114359947362336) (lf 14832771233) (lf 14832771233)) (lf 2105537))) (node (node (node (lf 1269899) (lf 3326269) (lf 1269899) (lf 1269899)) (node (lf 97318524477583) (lf 900827139937992756) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512069) (lf 9372062976718496792620) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764565946594) (lf 15972810856) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7895918115861830975622) (lf 3211631) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516119) (lf 963886877818667092) (lf 516119) (lf 516119)) (node (lf 5839167571) (lf 12013830180) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 6493992592248802672672) (lf 1859763) (lf 1859763))) (node (node (lf 86441664369572614550798358) (lf 711654512359882780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221912093) (lf 9371702679952213475356) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846135515) (lf 90169483231246) (lf 16846135515) (lf 16846135515)) (node (lf 114852565098911132447113276) (lf 9445723865418042146884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855876) (lf 900812293779554344) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288176160) (lf 9297933724652820332584) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 129753378816036) (lf 1876069) (lf 1876069)) (lf 3227913)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 89464347826477860678582308) (lf 878300894926897196) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602263833815416992) (lf 7822320299542938452008) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008066820260036) (lf 11812012080) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416605737) (lf 963872584167505978) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794243) (lf 8486403096093294919738) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182222) (lf 7674737325460087685134) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 1144031966183538774) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 14899634270) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 792723697592254500) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 1026927927893983260) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138589) (lf 7084360458003596869660) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766813) (lf 108861583835156) (lf 139103053766813) (lf 139103053766813)) (lf 115457138711704186634616894))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350187) (lf 1135014320024813612) (lf 33538393350187) (lf 33538393350187)) (node (lf 125907840344261) (lf 7084333445201925619756) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 122058944790596) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 1026926277485690944) (lf 434227) (lf 434227)) (node (lf 15906480325) (lf 9371909869724328706120) (lf 15906480325) (lf 15906480325)) (node (lf 17248936113) (lf 990873288056324116) (lf 17248936113) (lf 17248936113))) (node (node (lf 51131384602653) (lf 756688309610414104) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622809) (lf 1144050657881211000) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 806241101328810020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 1153030364848504874) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12953329821) (lf 837756401438113822) (lf 12953329821) (lf 12953329821)) (node (lf 4362592315) (lf 9298113862040845713436) (lf 4362592315) (lf 4362592315)) (node (lf 17114587295) (lf 120956614574106) (lf 17114587295) (lf 17114587295)) (lf 141304359002305))) (node (node (node (lf 891803995751956615) (lf 3424567) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 129754989961380) (lf 1116999921649516590) (lf 129754989961380) (lf 129754989961380)) (node (lf 1646665) (lf 8486403088396713525292) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 130855843250256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957683957892) (lf 3539301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 1026930679290298440) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966972615) (lf 9372063007504822370404) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 7231844337501482516506) (lf 2023669) (lf 2023669))) (node (node (lf 846764701413228692) (lf 963853892469833752) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738222026797) (lf 6862900449926877265948) (lf 35738222026797) (lf 35738222026797)) (node (lf 2040009) (lf 999913478498795600) (lf 2040009) (lf 2040009)) (node (lf 16846250171) (lf 8117459208518689669180) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229436579) (lf 1144021518340046878) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 9371846796239801221150) (lf 17114325179) (lf 17114325179)) (node (lf 2105505) (lf 129753110380576) (lf 2105505) (lf 2105505)) (lf 3260675))) (node (node (node (lf 783713206178758790) (lf 3440961) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221903) (lf 1026919680415924276) (lf 131403519221903) (lf 131403519221903)) (node (lf 630851) (lf 9371846805035894243374) (lf 630851) (lf 630851)) (node (lf 13429788191944845590572) (lf 140753461313646) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515687) (lf 1035944471856726100) (lf 1515687) (lf 1515687)) (node (lf 8043744303020015894674) (lf 12013928496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 990879885126090784) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326811) (lf 774704907143184412) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810925) (lf 7379472334386467536924) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070875) (lf 107761669537806) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 8191291226307494019142) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6912598055) (lf 954870334661230632) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 8412499016312405999656) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971973) (lf 12616957994) (lf 59930430971973) (lf 59930430971973)) (lf 3391763)))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 828759099802173604) (lf 878307491996762156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 680003) (lf 9298059825442386935848) (lf 680003) (lf 680003)) (node (lf 9003074083391570215076) (lf 107764756545596) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161207443) (lf 3342667) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681343016) (lf 1116994971498381370) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1925259) (lf 9150611983537613340730) (lf 1925259) (lf 1925259)) (node (lf 16040943847) (lf 8117261028144852451348) (lf 16040943847) (lf 16040943847))) (node (node (lf 8043618172539944263818) (lf 3539325) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 1117018065000661092) (lf 8120705081) (lf 8120705081)) (node (lf 1761367) (lf 15839158380) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 7231916400593078714404) (lf 991351) (lf 991351))) (node (node (lf 35736342749209) (lf 1134992877333479452) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472861) (lf 7822257242551085383708) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980353181) (lf 9932963860) (lf 16980353181) (lf 16980353181)) (lf 9445881521099734106302))) (node (node (node (lf 107763146588293) (lf 3408175) (lf 107763146588293) (lf 107763146588293)) (node (lf 59927477723179) (lf 837765197531136046) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670170696942895236) (lf 7084360466799689891884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 140750642741316) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 99516071190675) (lf 3244381) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 1116998270033264704) (lf 1482931) (lf 1482931)) (node (lf 6376005711) (lf 9371972920119112007752) (lf 6376005711) (lf 6376005711)) (node (lf 15906513073) (lf 8117450179329202356244) (lf 15906513073) (lf 15906513073))) (node (node (lf 10478164998020239958042) (lf 783709907374686232) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 67623924883483) (lf 7379400274593406222360) (lf 67623924883483) (lf 67623924883483)) (node (lf 1761481) (lf 114361222430762) (lf 1761481) (lf 1761481)) (node (lf 16712114361) (lf 7305793455477668479024) (lf 16712114361) (lf 16712114361))) (node (node (lf 11208532131) (lf 900827138461597726) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 9150620974244193681436) (lf 4228341807) (lf 4228341807)) (node (lf 14967087265) (lf 130852219371546) (lf 14967087265) (lf 14967087265)) (lf 17249067201))) (node (node (node (lf 598057) (lf 3359035) (lf 598057) (lf 598057)) (node (lf 25841409253391) (lf 1144009971319988270) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874311) (lf 7896161321232462676012) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 129757136912476) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3309929) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 1117002668079775816) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966972559) (lf 16577052686) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 1071941381091835930) (lf 2007219) (lf 2007219))) (node (node (lf 990895282853224596) (lf 1035911486507892760) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 33539064504349) (lf 6346436651858344083484) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117010369560772760) (lf 1153035865829670992) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889607277) (lf 8117459212916736180292) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 125905424130181) (lf 783718703467708456) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588751483038) (lf 6862963506918730334248) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 96768029491236) (lf 6913040483) (lf 6913040483)) (lf 3416479))) (node (node (node (lf 7600842271574514024582) (lf 3178821) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176731410598) (lf 1116991672963498036) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876611) (lf 9371981913024715604014) (lf 876611) (lf 876611)) (node (lf 13429788191944442740780) (lf 8117234003248553295886) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10805780629) (lf 3506547) (lf 10805780629) (lf 10805780629)) (node (lf 1466535) (lf 1135023663659057236) (lf 1466535) (lf 1466535)) (node (lf 12544308438262509879364) (lf 13154803780) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566565) (lf 1071944679626719264) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421577519247) (lf 810733704162213916) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 9150359765465805717532) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1810525) (lf 122055320911886) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 1062958370959196230) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503532199) (lf 1026927928699289640) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 6862999535715749363752) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328208785445) (lf 14764703786) (lf 64328208785445) (lf 64328208785445)) (lf 3277077))))) (node (node (node (node (node (lf 548899) (lf 3522841) (lf 548899) (lf 548899)) (node (lf 15503515783) (lf 1134999474403246120) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 7379535391378320605224) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497681093) (lf 17180917802) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 5436219407) (lf 3342661) (lf 5436219407) (lf 5436219407)) (node (lf 1450033) (lf 1144021519816441908) (lf 1450033) (lf 1450033)) (node (lf 1794253) (lf 8412580087702768582708) (lf 1794253) (lf 1794253)) (node (lf 15906676909) (lf 7305631307199385174030) (lf 15906676909) (lf 15906676909))) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 1026938375871692886) (lf 1368215) (lf 1368215)) (node (lf 121510330785989) (lf 16577511494) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852433461) (lf 8781442900588476366880) (lf 7852433461) (lf 7852433461))) (node (node (lf 7010483411371519295630) (lf 878307490923020316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472891) (lf 7822203199355556839452) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788973043788) (lf 84672327663636) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 9445872513900345000124) (lf 8707863122861712195676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 32438747504683) (lf 963864887586111532) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613893) (lf 9298185926231953539112) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 12617318460) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 29139004465171) (lf 3375445) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 1144021520219095098) (lf 12953460911) (lf 12953460911)) (node (lf 7315529805) (lf 9371846814931498893376) (lf 7315529805) (lf 7315529805)) (node (lf 131407411994799) (lf 8781370836397368541204) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537319477275) (lf 3277185) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 1117019164512288870) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248573974) (lf 17180917879) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089207) (lf 8117450188125295378468) (lf 2089207) (lf 2089207))) (node (node (lf 4362346521) (lf 756691608145297438) (lf 4362346521) (lf 4362346521)) (node (lf 7084401006900703232156) (lf 9298023790048298139676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12913148743045081579550) (lf 90170288537626) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 70927023841401))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 954858787842981934) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217785703672605851654) (lf 9150422824656682041388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 129755660517446) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516071190661) (lf 3277151) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661720085) (lf 1144019866924638272) (lf 33538661720085) (lf 33538661720085)) (node (lf 5302181903) (lf 9372062992111659581512) (lf 5302181903) (lf 5302181903)) (node (lf 140753461969072) (lf 891794097059708948) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 103914386186389) (lf 878304192119652376) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 7379562404179991855128) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711868569) (lf 1112511166905303108) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 9445624775231123537968) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528357437477) (lf 1026927928028200990) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9150341752166807830558) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 103364830920736) (lf 1810641) (lf 1810641)) (lf 17249050817))) (node (node (node (lf 221195) (lf 3522875) (lf 221195) (lf 221195)) (node (lf 91277957943850287122169894) (lf 864790093830291508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7047028805) (lf 9298185928430976794668) (lf 7047028805) (lf 7047028805)) (node (lf 16846266603) (lf 130856782774366) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 1144024265844047944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 16577151002) (lf 14027432137) (lf 14027432137)) (node (lf 2056403) (lf 882790196339834906) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 1135014318682636312) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 8486258964412544385052) (lf 35738221977645) (lf 35738221977645)) (node (lf 6107586587) (lf 81373390077966) (lf 6107586587) (lf 6107586587)) (node (lf 68726792364093) (lf 8191345268403510935620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412490009117514285188) (lf 878304193193394216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96716463925156082222497824) (lf 8412490009113151242280) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772475619) (lf 120957285662756) (lf 15772475619) (lf 15772475619)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 783720902490964012) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545760) (lf 9371783751342576058408) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079461) (lf 114361021104176) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5436219425) (lf 3293511) (lf 5436219425) (lf 5436219425)) (node (lf 35737416622121) (lf 900827140340645946) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794255) (lf 7379562422871689527354) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 7231970431693979353102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590957988797898440714) (lf 3539321) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515577) (lf 1135024763170685014) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 16577593424) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 990879885931806752) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843072142) (lf 954870333855924252) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021037) (lf 9297942725255005323292) (lf 139100906021037) (lf 139100906021037)) (node (lf 105181121517887267174711324) (lf 96766955749396) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70927023726687))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 90068884532267569981440010) (lf 1035935128222482476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681079912863791333380) (lf 9371981909726180720680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 108864805060676) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801155093) (lf 3359063) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460905) (lf 954870336271843392) (lf 12953460905) (lf 12953460905)) (node (lf 14027432133) (lf 9298113886230101524552) (lf 14027432133) (lf 14027432133)) (node (lf 16040960209) (lf 8191093040436098662420) (lf 16040960209) (lf 16040960209))) (node (node (lf 51131384569883) (lf 878287699444989976) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 1144040762276560998) (lf 16711688377) (lf 16711688377)) (node (lf 14967038151) (lf 882803943590625306) (lf 14967038151) (lf 14967038151)) (node (lf 70926621024313) (lf 999895880608120874) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12953329823) (lf 783713205909569566) (lf 12953329823) (lf 12953329823)) (node (lf 9298010295745849426076) (lf 9150485866255372320796) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17114587351) (lf 107762474844186) (lf 17114587351) (lf 17114587351)) (lf 1729453183866994808))) (node (node (node (lf 13355835527) (lf 3522869) (lf 13355835527) (lf 13355835527)) (node (lf 103365905588388) (lf 1035923581135798318) (lf 103365905588388) (lf 103365905588388)) (node (lf 7896134315035445444742) (lf 9371810775139363586092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 122059750096976) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568007182266614972436) (lf 963880280748900424) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027448519) (lf 9298194966416557129828) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 1062930883168501780) (lf 811091) (lf 811091))) (node (node (lf 121506840682645) (lf 900827138058944536) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004372998078618) (lf 9298185917435860516888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711852233) (lf 1112503470458011718) (lf 16711852233) (lf 16711852233)) (node (lf 16980599003) (lf 882808888037507132) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274378863047984037892) (lf 1134993976845107230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 8412616104405159706654) (lf 17114341567) (lf 17114341567)) (node (lf 17248788641) (lf 120957017227296) (lf 17248788641) (lf 17248788641)) (lf 3162371))) (node (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 954862086377865268) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399367) (lf 9372080991117006307372) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 17180917864) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3244399) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 963886881576763476) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698586323) (lf 16577232932) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 738678306798600224) (lf 1728691) (lf 1728691))) (node (node (lf 86441664369572614550765582) (lf 878288799225069596) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 6641602571436743295004) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853147) (lf 9529802766) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768189) (lf 999906876395864132) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1368103) (lf 900812289283219496) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268019740704) (lf 9371720700947792756776) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731139264581) (lf 130852890460196) (lf 57731139264581) (lf 57731139264581)) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 837764098019508268) (lf 97318121824421) (lf 97318121824421)) (node (lf 1597507) (lf 8412616109902717845544) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 129754184122416) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 1026922978950807610) (lf 3288703017) (lf 3288703017)) (node (lf 1925315) (lf 9150485882748046737466) (lf 1925315) (lf 1925315)) (node (lf 13503516619794991923246) (lf 8191246159524894654478) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639541) (lf 1035953267949748324) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 16577708126) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 882795691481841700) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214846493) (lf 1035913685531148316) (lf 2214846493) (lf 2214846493)) (node (lf 139101174472885) (lf 9297969746852769595420) (lf 139101174472885) (lf 139101174472885)) (node (lf 14832804045) (lf 114359142055956) (lf 14832804045) (lf 14832804045)) (lf 115457101795695841518534718))) (node (node (node (lf 11074183301) (lf 3440941) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 1144008872681259052) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 9150368781461153497132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 13154189380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980732527781374738436) (lf 3539287) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 1026927930309902400) (lf 483379) (lf 483379)) (node (lf 15906611405) (lf 8486529204579442917448) (lf 15906611405) (lf 15906611405)) (node (lf 16040730801) (lf 7231970434992514236436) (lf 16040730801) (lf 16040730801))) (node (node (lf 51131384569877) (lf 878294296514854936) (lf 51131384569877) (lf 51131384569877)) (node (lf 9150449853405299277976) (lf 1144052853146370172) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1761493) (lf 882803944261713956) (lf 1761493) (lf 1761493)) (node (lf 13872496543863466164280) (lf 1062970465587003434) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12953329817) (lf 864777999202385950) (lf 12953329817) (lf 12953329817)) (node (lf 4362592303) (lf 8486529180390187106332) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 122056126218266) (lf 140202699579551) (lf 140202699579551)) (lf 17249067257))) (node (node (node (lf 335879) (lf 3473719) (lf 335879) (lf 335879)) (node (lf 1433647) (lf 1135002772938129454) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 9150485875051465343020) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004680) (lf 140751448047696) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 1035937872303685643) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040714439) (lf 9372081021903331885156) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 7305631313796454940698) (lf 2056437) (lf 2056437))) (node (node (lf 990879889489084564) (lf 963877532842246168) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026781) (lf 7379409283991684235292) (lf 35738222026781) (lf 35738222026781)) (node (lf 1646745) (lf 114361222627408) (lf 1646745) (lf 1646745)) (node (lf 16846119099) (lf 990895279094595644) (lf 16846119099) (lf 16846119099))) (node (node (lf 99517413531813) (lf 774711497837576203) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 9298185920734395400222) (lf 12819226783) (lf 12819226783)) (node (lf 17248690337) (lf 130852622024736) (lf 17248690337) (lf 17248690337)) (lf 3293443))) (node (node (node (lf 927828394254614662) (lf 3473729) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131403384938639) (lf 1026927929504596020) (lf 131403384938639) (lf 131403384938639)) (node (lf 745549) (lf 9150548926545760272430) (lf 745549) (lf 745549)) (node (lf 13429720636300764741676) (lf 5682263785514463297550) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893333) (lf 3482023) (lf 10268893333) (lf 10268893333)) (node (lf 1515671) (lf 1035944475614822484) (lf 1515671) (lf 1515671)) (node (lf 1744981) (lf 16577331248) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 999887084515049504) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357582479) (lf 878296495806578716) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 7822194192156302082076) (lf 68723570810909) (lf 68723570810909)) (node (lf 14698569883) (lf 108861181181966) (lf 14698569883) (lf 14698569883)) (node (lf 141304224653501) (lf 8707800060372300988486) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11342766243) (lf 963862688562855976) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744829) (lf 9150368779262130241576) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930430971941) (lf 13153894442) (lf 59930430971941) (lf 59930430971941)) (lf 3490067)))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 1335435) (lf 1335435)) (node (lf 96768366002340) (lf 900814492802809900) (lf 96768366002340) (lf 96768366002340)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 1099008066820014244) (lf 108864268189756) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1116999922454822970) (lf 106114751783085) (lf 106114751783085)) (node (lf 8634058124478226382986) (lf 9298185936127558189114) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17114718439) (lf 6051252713483388846100) (lf 17114718439) (lf 17114718439))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 1135032459752079460) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 16577822828) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040503) (lf 7674638258362913259556) (lf 1040503) (lf 1040503))) (node (node (lf 4362346527) (lf 1134992876326379548) (lf 4362346527) (lf 4362346527)) (node (lf 103915996946589) (lf 8412553052910864777244) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298154428528259072156) (lf 129752305074196) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445881521099733975230))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 864786795295408174) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 9297969755648862617644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 114362497499206) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (node (lf 1532083) (lf 1116999922857476160) (lf 1532083) (lf 1532083)) (node (lf 7449747535) (lf 9150620998433449492552) (lf 7449747535) (lf 7449747535)) (node (lf 17248690353) (lf 882786897804951572) (lf 17248690353) (lf 17248690353))) (node (node (lf 10478164998020038606868) (lf 878297595049787416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558541550665770) (lf 8412417942723020161048) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2040023) (lf 1112510066856788028) (lf 2040023) (lf 2040023)) (node (lf 1153058410315284664) (lf 7674728336952530599984) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15235063971) (lf 954849991749959710) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 9298275991627431346204) (lf 4228341791) (lf 4228341791)) (node (lf 1827025) (lf 140747824168986) (lf 1827025) (lf 1827025)) (lf 17249067201))) (node (node (node (lf 4899282969) (lf 3391803) (lf 4899282969) (lf 4899282969)) (node (lf 34637770743823) (lf 1144021519413788718) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436416071) (lf 9150539918246993887276) (lf 5436416071) (lf 5436416071)) (node (lf 7315742763) (lf 130856648556636) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838675991) (lf 3178861) (lf 5838675991) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 1117002671837872200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040714383) (lf 9932529684) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 8191147086930162090010) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 1035935126880305176) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 6420223628153316507676) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 1153057309057876060) (lf 1794139) (lf 1794139)) (node (lf 68727731888189) (lf 891820485338775620) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 125906229502117) (lf 878297596123529256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 7084324435803647606824) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 103365099356196) (lf 7181475939) (lf 7181475939)) (lf 3449251))) (node (node (node (lf 270351) (lf 3195205) (lf 270351) (lf 270351)) (node (lf 1071953480082833550) (lf 1116999922052169780) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 876635) (lf 9298276001523035996206) (lf 876635) (lf 876635)) (node (lf 15906726117) (lf 666610817155891214) (lf 15906726117) (lf 15906726117))) (node (node (lf 12416393365) (lf 3539315) (lf 12416393365) (lf 12416393365)) (node (lf 1466519) (lf 1135023667417153620) (lf 1466519) (lf 1466519)) (node (lf 12544308438262509879316) (lf 16577495108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 7231916398394055458848) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 878300893853155356) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 9297933718055750565916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718605909) (lf 9530310670) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 1153030364848783430) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745419427) (lf 1035920282600914984) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 7084360464600666636328) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304280644) (lf 14898937898) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375385))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1135014319756378152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 8412553059507934543912) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497681061) (lf 103365904662576) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 401441) (lf 3162439) (lf 401441) (lf 401441)) (node (lf 26941189365801) (lf 864793392365174842) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925325) (lf 9298023803242437673012) (lf 1925325) (lf 1925325)) (node (lf 16980484301) (lf 7674566188674247294990) (lf 16980484301) (lf 16980484301))) (node (node (lf 85231410240267290920763402) (lf 3449251) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023591) (lf 1035945571368353878) (lf 2023591) (lf 2023591)) (node (lf 121510330785941) (lf 13959299123) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980582645) (lf 8191237162221244547104) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191075032088930599054) (lf 900805696709787676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665325) (lf 7895990175650529263644) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839352759550854397980) (lf 87970862596116) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 9445872513899808129212) (lf 1153042459476688988) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1026915282369413164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55531042054213) (lf 9371972902526925963304) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 129754989428796) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46731190509587) (lf 3391829) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751766697) (lf 900825487919087680) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241755205) (lf 9298185939426093072448) (lf 6241755205) (lf 6241755205)) (node (lf 140203773452463) (lf 6493992585651732906004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521691) (lf 109964249595915) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 1135033559263707238) (lf 16711622837) (lf 16711622837)) (node (lf 14967038163) (lf 17181892736) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 882795693897973796) (lf 2023655) (lf 2023655))) (node (node (lf 10805829789) (lf 878294296917508126) (lf 10805829789) (lf 10805829789)) (node (lf 9298023808194401697964) (lf 7896107269240841109532) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12913288357382577569822) (lf 10335109146) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 70927023841345))) (node (node (node (lf 4764852231) (lf 3424565) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 954870335063883822) (lf 130304007577765) (lf 130304007577765)) (node (lf 127007083520135) (lf 9297996777246626889772) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500755017) (lf 130855172161606) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136316053) (lf 3293535) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987297813) (lf 1144021520621748288) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449862223) (lf 9372081006510169096264) (lf 7449862223) (lf 7449862223)) (node (lf 140753327751344) (lf 8781541973183208931348) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 121506572230805) (lf 864774700667502616) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004373065261234) (lf 9371810764144247308312) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1745097) (lf 135802840219716) (lf 1745097) (lf 1745097)) (node (lf 8523833403) (lf 936845486496284720) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894308389) (lf 1035914785042776094) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 7379472335485979164702) (lf 12953575611) (lf 12953575611)) (node (lf 2105565) (lf 107762877497376) (lf 2105565) (lf 2105565)) (lf 2105593))) (node (node (node (lf 352267) (lf 3178813) (lf 352267) (lf 352267)) (node (lf 91277957943850287122137102) (lf 878307492533633076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7047094345) (lf 9150620983040286703660) (lf 7047094345) (lf 7047094345)) (node (lf 16040943843) (lf 140752387571806) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 1144024264971190339) (lf 516153) (lf 516153)) (node (lf 1712333) (lf 12013797408) (lf 1712333) (lf 1712333)) (node (lf 2056371) (lf 8191291202118238208026) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915343) (lf 1143997877564981272) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 9150341751067296202780) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255135771) (lf 84671925010446) (lf 8255135771) (lf 8255135771)) (node (lf 114852675792889672658419772) (lf 8707854102468317904964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526037914533249156) (lf 864783496760524840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 8486276985408123666472) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007331) (lf 122056797306916) (lf 15504007331) (lf 15504007331)) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 878297596391964716) (lf 7046766629) (lf 7046766629)) (node (lf 9445602264933595480224) (lf 7379562412976084877352) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497435301) (lf 120958090969136) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 954865384912748602) (lf 3288719401) (lf 3288719401)) (node (lf 1925327) (lf 9298023806540972556346) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 7305793436785970806798) (lf 1957999) (lf 1957999))) (node (node (lf 87421711769747) (lf 3187075) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 1135024766928781398) (lf 4362543157) (lf 4362543157)) (node (lf 14295802005) (lf 14765416540) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 8781641058972081029152) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 963856091493089308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021021) (lf 9371729701549977747484) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492372788570325020) (lf 103364025614356) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 70927023726655))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1116987274916986924) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 9298275998224501112872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108203214755541699262988326) (lf 114362363281476) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190509573) (lf 3408215) (lf 46731190509573) (lf 46731190509573)) (node (lf 864788446912544936) (lf 963875882702389312) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906513101) (lf 9371900862525073948744) (lf 15906513101) (lf 15906513101)) (node (lf 16040960177) (lf 738671709728833556) (lf 16040960177) (lf 16040960177))) (node (node (lf 33537319477269) (lf 711652313336627224) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416524441) (lf 1135043458626453624) (lf 12416524441) (lf 12416524441)) (node (lf 14967038103) (lf 792721498770374688) (lf 14967038103) (lf 14967038103)) (node (lf 13872528070710259515496) (lf 891820483057057834) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 106113677893785) (lf 810734803673841694) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 9298059818845317169180) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14967038111) (lf 108861986488346) (lf 14967038111) (lf 14967038111)) (lf 17249067261))) (node (node (node (lf 13355901063) (lf 3359031) (lf 13355901063) (lf 13355901063)) (node (lf 129754184655012) (lf 1035935128356700206) (lf 129754184655012) (lf 129754184655012)) (node (lf 8486430125394151096454) (lf 7896107278036934131756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 13959495760) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230220957885309074) (lf 3391845) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 963880284506996808) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730831) (lf 9371981942711529554020) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 720660605593452570) (lf 811059) (lf 811059))) (node (node (lf 121508719763613) (lf 954846693215076376) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 6198817663272125448220) (lf 1548349) (lf 1548349)) (node (lf 14295834777) (lf 1062958375723958342) (lf 14295834777) (lf 14295834777)) (node (lf 16980598971) (lf 8781532987974186729532) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414891845003001860) (lf 1135014319085289502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 8486403080700132130846) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 122056528871456) (lf 2105553) (lf 2105553)) (lf 3195139))) (node (node (node (lf 3154370575) (lf 3375425) (lf 3154370575) (lf 3154370575)) (node (lf 105015240155279) (lf 954870335466537012) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399365) (lf 9150422825756193669166) (lf 14027399365) (lf 14027399365)) (node (lf 68726792429613) (lf 130857722298476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2214797333) (lf 3260783) (lf 2214797333) (lf 2214797333)) (node (lf 1515699) (lf 1026937272601968724) (lf 1515699) (lf 1515699)) (node (lf 14295916691) (lf 1466410) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 792721498568998944) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357615247) (lf 756690508633669660) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311901) (lf 6862963500321660567580) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967070931) (lf 96766553096206) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180253) (lf 1062957271447568452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3154452519) (lf 900827139132686376) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228420168508112928) (lf 6862972514117985091624) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 59930162520133) (lf 140748495257636) (lf 59930162520133) (lf 59930162520133)) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 878304193461829676) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 8486403086197690269736) (lf 565315) (lf 565315)) (node (lf 1062975421309026468) (lf 130853695766576) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 1026927929907249210) (lf 4362477613) (lf 4362477613)) (node (lf 1925339) (lf 9371846811632964010042) (lf 1925339) (lf 1925339)) (node (lf 13503584176538449985582) (lf 5903651739295679725588) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6862900449933387776138) (lf 3416479) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543145) (lf 1035953271707844708) (lf 4362543145) (lf 4362543145)) (node (lf 134705007206549) (lf 1466472) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547829) (lf 936838887815594020) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749213) (lf 1116978478823964700) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 7084387479601361141788) (lf 106115557073053) (lf 106115557073053)) (node (lf 16980353237) (lf 120956211920916) (lf 16980353237) (lf 16980353237)) (lf 140203773386943))) (node (node (node (lf 13221666949) (lf 3457325) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 1144021519279570988) (lf 33538124898341) (lf 33538124898341)) (node (lf 7822338331541218279556) (lf 9371729710346070769708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 129755526299716) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417827) (lf 1035933476740448320) (lf 417827) (lf 417827)) (node (lf 1062970472298815684) (lf 9150611991234194735176) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17248919761) (lf 846758100785922068) (lf 17248919761) (lf 17248919761))) (node (node (lf 10478020867438799962132) (lf 774702708119928856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1531963) (lf 1144052856904466556) (lf 1531963) (lf 1531963)) (node (lf 16711868629) (lf 936847139790258212) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259417144) (lf 130849266532394) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 864779649745649816) (lf 878307491057238046) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592287) (lf 9150611967044938924060) (lf 4362592287) (lf 4362592287)) (node (lf 9371950412022486253726) (lf 10335617050) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358969537))) (node (node (node (lf 335897) (lf 3506487) (lf 335897) (lf 335897)) (node (lf 26941189349391) (lf 1135014320159031342) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259987013) (lf 9298059827641410191404) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 122060555403356) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 1035937874786959432) (lf 134702859460773) (lf 134702859460773)) (node (lf 13893165199) (lf 1466487) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 7674566195271317061658) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853224602) (lf 1026904287253135384) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311931) (lf 8412426952121298173980) (lf 68723839311931) (lf 68723839311931)) (node (lf 2039961) (lf 1062963873282097232) (lf 2039961) (lf 2039961)) (node (lf 9372081034554964132026) (lf 8781641074365243818044) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125905692598437) (lf 774711504212951080) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 6420241649148895789096) (lf 17114325167) (lf 17114325167)) (node (lf 1153043565163184288) (lf 140748226822176) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3318163))) (node (node (node (lf 927837190347636870) (lf 3522881) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458745999) (lf 1035926879670681652) (lf 131404458745999) (lf 131404458745999)) (node (lf 876621) (lf 9150611976940543574062) (lf 876621) (lf 876621)) (node (lf 13429788191944845393964) (lf 5903624714399380570126) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10805780631) (lf 3359091) (lf 10805780631) (lf 10805780631)) (node (lf 2023609) (lf 1117009265149542484) (lf 2023609) (lf 2023609)) (node (lf 51132995625029) (lf 12617932860) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 87967909888032) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014166282383) (lf 783712106397941788) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570745373) (lf 8412490002516081475612) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846119067) (lf 114358739402766) (lf 16846119067) (lf 16846119067)) (node (lf 141304224522429) (lf 9445669823322025230406) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745435815) (lf 963877533915988008) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 9297942731852075089960) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 13288128554) (lf 57731139018789) (lf 57731139018789)) (lf 3195157)))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 1597579) (lf 1597579)) (node (lf 101166412513444) (lf 900827139401121836) (lf 101166412513444) (lf 101166412513444)) (node (lf 1630403) (lf 9150539916047970631720) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 114361826410556) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1135009370007896122) (lf 11879702701) (lf 11879702701)) (node (lf 1679437) (lf 9150620990736868098106) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7231844334202947633172) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539877081226) (lf 3383707) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 1135032463510175844) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856248672326) (lf 15973376110) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974951) (lf 7231970443788607258660) (lf 974951) (lf 974951))) (node (node (lf 2214830105) (lf 1135014318951071772) (lf 2214830105) (lf 2214830105)) (node (lf 139100905971885) (lf 9150422815860589019164) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826911) (lf 130851816718356) (lf 1826911) (lf 1826911)) (lf 9445881518900173848766))) (node (node (node (lf 122887) (lf 3457327) (lf 122887) (lf 122887)) (node (lf 59926672416805) (lf 878307492130979886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 7084387488397454164012) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 120959567364166) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 3293533) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 1135012668542779456) (lf 1466531) (lf 1466531)) (node (lf 5436465167) (lf 9298194951023394340936) (lf 5436465167) (lf 5436465167)) (node (lf 140753462198480) (lf 8707745989688981749780) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 88521223397525) (lf 810731505138958360) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665754) (lf 9297861658262689251352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761433) (lf 1112497972765573188) (lf 1761433) (lf 1761433)) (node (lf 2056315) (lf 882802290967740464) (lf 2056315) (lf 2056315))) (node (node (lf 1017911383462019235) (lf 954870333990141982) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341883) (lf 9372080982320913285148) (lf 8523341883) (lf 8523341883)) (node (lf 2105567) (lf 90170691190816) (lf 2105567) (lf 2105567)) (lf 17249050873))) (node (node (node (lf 9740205152083657146372) (lf 3440955) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 61027123585067) (lf 837768496066019380) (lf 61027123585067) (lf 61027123585067)) (node (lf 7047028807) (lf 9371900847131911159852) (lf 7047028807) (lf 7047028807)) (node (lf 7449960491) (lf 140752253354076) (lf 7449960491) (lf 7449960491))) (node (node (lf 5838659603) (lf 3195245) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424759972) (lf 1135017066589290568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 12013699092) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8781442897289941483546) (lf 2023651) (lf 2023651))) (node (node (lf 18144022454287) (lf 1116976279800709144) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064438813) (lf 6862945485923151052828) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376104027) (lf 129754385449064) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492573) (lf 8781541999571487998020) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229436549) (lf 810740301231980584) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 7379472340983537303592) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023779) (lf 107763145932836) (lf 15504023779) (lf 15504023779)) (lf 3482023))) (node (node (node (lf 401423) (lf 3227973) (lf 401423) (lf 401423)) (node (lf 1071961176731410574) (lf 1135014320561684532) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 99740291233317385855844362) (lf 7084387492795500675124) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16980484331) (lf 8781343811501069385742) (lf 16980484331) (lf 16980484331))) (node (node (lf 12416458905) (lf 3252619) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 1144030862913814612) (lf 1564839) (lf 1564839)) (node (lf 12544308434414017740820) (lf 13288128563) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 7305703374689027883040) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076303) (lf 837755301926486044) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 9371720694350722990108) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718556749) (lf 129751902421006) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104127525053) (lf 1062963868517335120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503515811) (lf 1035935127954047016) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 7379508369780556333096) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678076773038304280612) (lf 852010) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p30923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4002805d051079a41d4035907b200a055c83d90052016151c02b9018a0fb01ac03485b3030d41ee0cf8dc1044a015c4f1500580ae25ba297c7250036004c3cd879d0a5e41742d99004a0eb01ac838c2bd0ea20d32828c01300160f343928489003e006c0d985c10ba206b43ce879f1fe21b5437186e70ea2417435783ff08060c2c075853b0a6a10dc066861320924142818cffd079a09fc0348963126e417c49d9031036606b4837892b125e0ffc1bb806f1ae140c649b806b206224fc190840d06fe0e4c4a1892b044a41ae6e08dfb024e369a818c933126e01a400e800b0586070c1b9904103c2194c4a584e91fd53ff600d800b045e41ac1c88397019640c4499893f1256411483790010162253c2a38ffca06341ac13f800b00360e441cb80cb07020d3c1e6806b20be0aac838906f082240c483a8a5f135e25ec83cc19320ef04146d15075863e1c6c15986f920e625dc4bf896b03de0eec06d82ed109e1f94421890105961cd405686531316151c4c3507381524002838c00b0036032c4ef896f01524004837c5d11fe141ae1e682ab20d60c84205506d81ba036c4e0506b8556094400e800b05561a140f3824ca0d328144eb839920cf1a243c44ffb81ba036c5868ffb139941964399063920e2412830c3652081417e03482a5209d417600e80130d3a1a8c103505b8152070c6c446c98e6a1b243165059838a377282bc06f04cd4156401890aa02f405c50442e585760b92829c933127e250c1ac90410d02193c4ab5051845e007400581e100ae278c4ef89f113f20d6405681c91d51413e351827ca01b01ac15e900ca09b209c47a8908a097015c4eb504985760c8417050478d120942822c2ab126d410e1128ecea0830c7438d82b30df2070c81fc735059240f681989029d3b070c74e418b8556103a0c3c1870602062a81dcdcd204f04ac6d1500180d64002812c70f0d02184c37187809ff70f647fd4ea78e261e12500c7e310ed09fe753827f15b6280402b855512bd40068008d8484ff3a9c13f5023920e2002806c3c706893fee035806901d23fea793c3210e320aec00e800b072a0b7c170850b0f121a0434481e49d4f3a9c7938a009e5f23d446c4f279d5e155c2a990269d631c8c384903505e61cf2757c7230e1a0c9c39e4ea7a046146c3918a010922122400f801d0036004c00582c3201a1cf436b87090e1610f40f385570aa603442268f2f204a071c793894b015a3abc75586450be6084456b8eb11d4e1abc31b4f278ca2109c7935039a06e03c2806c553201923de3f288f70da140de81987fea06b177c31d461d85da18741f2500d866640345005033922e2112818c2f505e201ac03481850b82063a817c7510f3940b63f2884f05d920964838824a057247c46a502980ba2b92813ca6900ba24fa811c53d20453cbe797894ea04b255c801c05d15a114be00e80130f361e74351869d0a5e400a811ca010aae154c566805d12a53cbe02e8ac894033cbc500502184061a8431e501f81e20f9480ec801120e21ca80dc7070e793cbe2ab85531e5d406602c89eaa02f015c4b3501580b62b92809c39b02ad4046373830aa01f016c56f500d80ae3ff2805c06b0036002c1c980d102a909b639283d70f3a1e7c373826d0615402602b8962a00f015c4a3500581d60c2a801c207061540066c381271b2d3b1e2208ec69fff110431848038fc2200a7fdc5b5031d3d7e15e87250ea21bba797cffb13d53a3e0348ab715662abc5558441084e3d7c74782611e5d284650881c5038629ca508ca27038e28427fec05b12953c3e15d82de9de70aec1714e8980d23a2477982611e1d3fee02c89329ff3376c6f88ff7847238527fac3bb044a3fce3a2833d856a0cf27f8c0691f9b3f347f7c08100fe38327f6c8d5123e1ff27f5cd6b0102378a7f4c91f11593f9e3a4879a84ff016c500427d84fa0bfc13f4fe58376081a7f1c8810ff723c43fd4fe18ada04627efc2bd068e1b7418542dd85760b723c4c7890daa1e1a7eec2bd0e9e0d2a7edc31b062a2ff27ecc6e30c293f5e15e83449fab35a40448d768c3b3e8c43746178e4e07fc2f386388827185c36b861c881f104c178840e9fa70bc417f821e9fa31c5430947bd8f7a0f343ce4405865e08821fcc40507f20c2a7e7c52d0899236e44186570faf1f5c46d4fcd9aee022c6b74fcb91c221fe47f887e9f930ca41108fc785fe102a292c7210a49099e1338fc585da20f47e1c90710a5113e20f844e9f8335bc0438d68907f23d441f422383f618f210ec21d05e6088a7dfc06900ed3ef6323865313f93eee10185df0c713ee64f5864915ad08a603382289053243c4144fb7882e12a42f9802d08593ed6190840c9f6723c445e4fb18e1e1bba418c7d710613ebe330849c903f232440f482b922220aa3f7c7ef10553eb62b9849c9f570cac2084fa9922e23e2443c90f110d3e9e40d89110fd13e9617688431f47247c4274f9d804a003c7ce4fa18c4a314a7cbc3d90e923e5a7cfc90f100d1fbe48887ee9f3b12b421c481d91fe20727cdc4d100ed0bae17482eb07d13e6627585209f2f1c942d987b10f39076e1e98751069107460e881db004d1a9e39286a71f2b080c31f4f9383f618e27c8c30f056607241b282c899931c7c3908cc898df0ecc1da8c6e9f1f013c2284f8d8bb618b2397c71b0e5d) (ReplayFast.packedGroup 6 0x6b4764816713a124ce03581b30726054a0ccc27f01d614bc3cb801b001624cc5048b350f562b0c49f8321107a03340d98393201a103c2068aa305560a941e58a3514b227441b0822503323bc249fc06b0036002c06580d1150216640d9854702ae2b941a783970ca6410451a493384fe03ac297879711b31e9402b8a048f2f258c3d289668a5f09fc00d800b11b224ec29787971472032a3cbc93b125601ac0348943127e1e5c49985b90b2e061c4a7892f016224de0ca86cc9267250c3cb893f127624ac49990010162253c2a3894b0ca6254c1a78399208224da4a9d00d081e1e2482990448f2f172483783ff208a403482987888a5f236449d875912a6250c29785c90ba21e5c02b8ff112de0ffc054906906e2363a297c8d912a6250c49d806b00d2401429785b9030e1e5c05489e300ae26923cbc05713bd14be46c893b200a254c4a1879720e614ba3cbc8d912a6250c49d84f50a8e1e5c02e8a6920e6261a4a9c8d91276006c0058953019524ee2cd81b31275254e46c801b0016254c0d98a3892a7236400d800b12a628e679380cc9423048c0988db293c7064c36649538b3624ea4a1c2bb072a0c8438982e0927701ac80947df8ca61cd23cbc8d900d6006c00589f10b2e1f7c79381570f2d0b8e03580ab05c605644c142e3815602b417148d9a00e03ac13f87a9202d20f62a390288c4301ac00d800b019a03441d0815684d301ac0aa87a912ce26840d0862081d709fc13480ea8fbf24cc00d800b07360e543cbc96f13be032c8394621a0764002297ca6d203225ea171c98307422992134c7490e4a007400d800b04d206442e485c10ba21ef43ce879907620f4c1ec83d70d1e1a74297879705c61884389870f134a26d44e389b3137a26bc06889c303ce19241a880ad20c2071c4d48ea9074606da3cbc71b1266251c49d894f12b60c740f7828d0dee192439a8901120a1f943ee88d510e63e341f28957069e1e1e34087888c4317242e8852f0d1e064438d801b00160c7c06d82e30e261c3c068862113b627c44fe89f913be02b40f985db0c8203c47f6862c8c430074389800b0e1e079c378831f0fbe18843c381b707460abc7f8462185661c3c38986f100d61a243bd8a1102b21e5c0548d888a5f1c44171c7810d5e3fc2134c74904d214bc37886f50dee1be417187810d0227e44ab8aef0a8e400a171d07d0e921c94035801b001616e42cd85970f3a03345778aab129e26f44c58a6d05e20be41e983d703360b8c5478a4503ba04148218a208a5f09a483e87490e4a01ac00d800b0a5e16e42cd85970f3a1e6406683b107a60f5c34e8621107a251c49789431256256c08281970c923b6241ec83d136a271c4de896b0c9206840558ea2907b20f40cd8193130520f606d86cd11b20ad441e879701562aaa46cc97f01562a3a41ec0db00d60ad43cb8355020a02ac0548ed11d9e2914536839f044a28823cbc31d0e3625dc4ca81ef0c921b3a366c06b00d239dc75081671d2d188600d800b019a01ac49989e713c626944b789f1033604140558e968a5f1d24392872b0a5e1b243cc85bd04d21882364c3010e921c9424880130f2e1a742eb84e90d5a113c3c086d90e2214cc2ad462187ae1b1435f8689055d14be134907d0e921c9438d90750f361e74347869d0d46167c2d68621063e41b429786cd05660ad43ef8a87147626cc389828d03361e043578d2e8a5f279c4f189db134a27f415a83b3033607cc17688530fba2054037816c84d341f43a487590e4a1c6c1e687bd20be41d43cd859f0b7216b4347869d0c420c7c83686c90a5e41a44f189db134a27f411282b5077607cc17688530fba20f403782688a5f1c943de85ad20be0f3483a859f0f361a74310906d063e1a3c36682b1056614bc19087de8d9b1c6c3668a4d15322c1c0f783bb05da213c42b87e50fc2240445987351f32194c57985471f711b3638d864903e21cd448087e5109e22b446a82ed0c5a1b342908a93077a27023efc71b147229dc52f81ef0776192415a86cf85da1cd442786cb923e2402364c6f10dea1be43c28781072a1a0453946218e3624cc497893b12b6250c4a9831d03de0eec32482b501c20bb442788570fca1f8448088b30e6a1b2c29040eb8e4a09fc38d9009079a3ff483a857b0b9216e483e87bd0f3e1b94373873f0d1e417c34e905d0d921bcc0758933125e24ec4ad8943063a07bc1dd8649056a1cd448087e5109e2354176863101ae038421f853312a503ae38d8621134a26b44e389b301d607bc1dd8649056a1f943ef88d501ae41b4318843f0a65188638d80db0c42278c51d8a9901d607bc1e086490fca1f7c46a86cf0c59188606d831f0e360ad41de87df13b627f40f982ed109e214442b87e50fb61f8448088f911661cd47de89eb0a8e14ec4f889f509d61b4431085228fbf0c7c38d80eb0fca213c17681f103de2932075c31f0e36006c00988a512021cd432986491f72151c29d8af301d62c1c27584fd061602b41908a768d931c6c50289631ff640c454f89cd164e0c7415a83bd0c920bb442788550fca1f7c48088d90d91407680e80f0a06301a40f681f103de2c9c52a869d07ae0a0a804c27f20121eac803d00713cd209e47a8826a0134024502500b80d20a7c8274ffd9ffa40c4825900b2062417c02b89daa017402c81850198156)) (q (ReplayFast.packedGroup 6 0x26bc5368a6914e2038432984eb0e6a240448187e50fb622b44538b2685d31244009801f089a1c6c159879705d20d3c1658843108a1f943ed884f12061cd4329864f1f722b344dc8ad10e4e40d4070902103da0bb41e08a4085d30acc38d806b02ae15ec17482cd108a212c3ed87e1120622a439a84fd0ca613ac56642e98e3607040e181c70fc613ac27e88a70fb6240c39a8653143a0ba456847e3944a0ba4581479785661c6c56486530e6a240c3ed884505960b341a781c10386071c5108aef05d31a14129426d836214fc2aa854b0e3601ac2dc815702aa0d3c05080c301ea14bc13689f1159229b432982b30df21cd481e82ca84db14bc38d86f70f2e1f8c17486530e6a24043f288ad04da0b7c53847e38f2e1bdc297871b108621143f287db115a240c13687350ca62b323cbc6f70a5e27d44ef826d056622d416586cd8fc62132297c31d062a277a174c9eb14d20c7416fc2b3059509b6275859f0e3601ac0348f990a3e0ba4070826d137216cc0c28ae507962c1a136c6f70e3601ac034826d030a0f2c69786530e6a240c3ed88a715bd09b602d89a482cb03ac29f85550a9609fc38d826d12de262c4c3898f063a1bdc329873512021f9445681650b3e17047cc8a4d01c225aa0b2c6cd0a5e03ac2a5826d131614fc4c784eb04fe1bdc4b7831d0e3615544c386530e6a240c3ed88a709fe24043f288ad02ca03ec53b89e313361e5c22087a5132a2684393869d079a1e7a0b2c53f131e152c4c5816505bd1b3613f826d12de0c74075854b13161bdc38d8555130e194c39a89010fca22b429f898f01fe0cac53b879682cb035c07b80e31f3225ac0b286cc85bf15544c3853f0922004c00f844d08b2118c08085d11d8109b629780eb0a7e155413f82df0b9217042e881ab036a03fc07b80fb04da1f7e3ef87ab107a279a3efd00f140909b67f8826d0fbe016c58647df966a279a136c4910026007c226879904da1a7435782af0f1209146c487df13d627d44fe8fbd08823b123efc06900b6083c4dc8a4100de39f216fc52f01d614fc2aa854b04fe006c005895305be24dc069871315322afc3ef85c5141228423ccc7250e921e62504c713032a229450487a90b42279c55386531e21282680a8a0894232abc3d48b11114b1c943a487990d5a1e023efc5d70af606543ef89f500b62b323efc00b0912007c21b871b01c21f7c39287490f3a1e641d883d307ae1a3c51c88a513d62a2c5538a11148128e638d89f115562a3c5228a11863a0a6415a81ef20ad2296070871b00d601a437b84eb09fa22943f288ad0a46284451c8ed308aa3b5a3efc0e10e3639dc37b84eb09fa229445387e50fb622b44818f990b422824572831d0fbd2afe0ae8713003e1244009844d093216f42dc85b70e921e141c481950016122400f843700d6258c83b8a8a953303ac13f854b0aaa14fc54c8d2f157e16cc73b8afb155e1ea45884e7795fe1ea45554d2f934a279c2d98b358f52282257dc59f157e16cc57d8b0d95ca2c1e3d48aa695f70c7427586f70e36194c39a890112061f943ed88ad114e2bce28f8adf88b213fa55fc05b13712a6638d806b00d2061c4d289bd137227044da831d0dee194c3d4873513a2240439287490fca1e743cc88d507ae1a3c34e89ad138e07bc7ff49378e3601ac03489369527245c48142df8a5e03ac29f85550a9609fc38d806b00d20b7c49bd0010af616e40c38a93063a24dc4de89b90dee194c39a8903122e270427588a709f90596035806902ca058473a4a9380d601a480085b9030e24dc4d242df92a6006c00580eb0a96034c15d832b0e260e5416f840f0912007c2aa8437003a0aac0f286810f061b8c30949538a5e03ac2aa854b04fe1264244801b0016167480080f501fa034c15d895315322bec3d587a515562a4c57f4a9984fe03ac2a5900101ea03f415d8953063a14fc2aa871b0dee2a6455f87ab0b022a9c5798aae957f1bdc18e871b15be2c3455f865309d61ea439a8b071202240c83e87e50fb6273445688a701c22c9e27f84590a452a6613f80eb0a96400407a80fd0576254c29f855515322c1c3d2900e960f1bdc18e871b166a2b94588858115e7194c275873509fa240c54fc917114d2a6613f80eb0a9603d407e82bb12a61554549c725079a0c2c20883cd054a41f43928069003a004c103869d0f3e16f402d8fd5137201bc520495393e228143d587a50b02279c50483cd20be1c9483e830b13b6269482e81951d1114be297895312dd14be075855512a614ba53bc4eb0e36278c22089950e4e29344b580e11f32167c2d089a10e921a743cc4a4d80d601a40c380e30b6606144d083cb0f52260a51cc0e102ce3e62508ce8708aa3a0a4f1c06b00d2148c28f80e10b3e061c4b549639b92371c22a8dca92a723640cc85c512a601ac0348da300fa359a4a9c069024635a40408dca91b301a42e485d111b2252e725893f810235e246cc06b00d204ac6b380811b6120f602d8aa68f2f266c3d589828a5f016c4c3419980d640ec0358a1081d709fc075852f0f2e066446c879714122cd43d58ac3107a2bfc49f80ad01562a0449989a0927f28240358069003a002c49f81b302aa054c49985b9072e2a040c381e1146a27440e186cd1cf20594756493f95fe2cd424c848900d601a42ce89a10b02400474d8e7b0b82) (ReplayFast.packedGroup 6 0x2682317c195034626d2316c06b07123f720fdc0eb04fe2694229855b03221244009801f089a002c2448437093601ac034801b1f2e038c0c38185149a16f41e583d502ca39dc06981a30e2628f40fd8abf0d523a3a28fc0eb04fe2694229855b033206442488013003e113403580691276055c0aa834f07420e8c1c780a101ea147c3178f97030a39dc1d883d50dee1e5c58884eb0c591e5e3d48a1914ca2a1c51e82df0e8e0894423833d0fba217a316c6f700d60554050815707422c9c3168a808a3f064422984910026007c226851f033a038403581550142055c1d0871b1556299437b84eb0f2e1f6c45789031f321684593451f833a2aba0ccc4530922004c00f844d04fe03ac4d2855b0016122421b806b033224ec0d8815702aa0d3c1d080a10fc218bc28f8aaf15d629c43d486f705be40f4593462f88a61244009801f089a18bc4e047e180d601a40c385bd12c518be03581550142055c1d089b5137a26bc3d486f709d62c9c316ca930f2d147e22984910026007c226800b091210dc24c815d01c218b428f85b70f1622945938a111206208c3ed8a6d108a1be416f462d80d601a431684591daa059c742462d80d601a474181671da5147e78384591e110666075827f134a114c2ad832f0932124400d800b03320ab40da8411081e0f341e583c9078e0e541cc85b701a605944c789a112d625dc4bf89730b4227aa0ccc4530922004c00f844d04fe03ac4d2855b0e36002c244843703322abc55586f703f6284455b87350882242c3f088b309d601ac0348a690a3e26d42cf81ab030d07ee39381fb206a2a8c559419988a61244009801f089a09fc07589a50ab61c6c03580690f522c9c48089030fca1f6c45688d5114e26543168aff162226844e886f709d606ac0c381990b3e2bca316c4530922004c00f844d00361264279871b0016122421b80690e92277c7cb88a5135a25ac4e08a110c5a271c3c0844103e61c3c31785db1385265645684530922004c00f844d0e3628344c5898f134229a4452844113292c9e38d800b0912007c2298437164e1d244528a110e6a1bc437a86f70f021a045774a11a04a2842593c71b0016122400f8453086e2bfc37b87350c9a40945904a0d8016122400f8453086e283457f902516422a8e3268a2b884e38d2506c8d508a61244009801f089a006c24c84f300d2002c3a489df0a5e229431687810f121c4c06983a502ca0aa4837462d8e921c9438d800b0912007c22984370936007400d86810d1217a4508862d0f323f9c2e082f902ca1bbc38980d28c5b1a3c35786ad15460a5c5158a27141a176c0f9862c95473d1c7a184551e7d2296392869d044509fe13f85d1114a3fc2508c6470c9a2c52452c54701d61c442cb827f0b82152c4d282ad1cfa1f8e3a487e30f3109fe29a84910026007c2a3844d0b2e152c38880eb134a2c9c2eb88a504fe0ab415182a90d6a1aec3c086dd0e9e088c0358069030e34bc59a8ac313a2259c5728a3515462964595819b044a191c77b427f8016175c452806b00d2061c4d2801b1a5e3a1c7ee8157081e3a245088e7902ca09fc06581ed06460882743c5d7114a3a1c49d8e79166b1ea459a4e878016006c744816501960b5410e427f8f52251c4da8a87033e168413f4b278a6a1244009801f0a8e11342cb854b0e2203ac24d85bd157e2c9c74387490f0a3fc43928689001600743578fe71fa607a41d082d502ca3a264958059130d3a1e07585470b7a152c4d28ff1055a39f659a8d2f0f5239e64b3805915c934be4af805915b52cd64a38059154d2c9e00f84910936004c22687810dba1b8c3a48b26943328643d48a2e964f1b1c35f82a30d522c360fd863a957f1a043c086c70d7e1b743a482a3157e1aa2583c87107c92bee00d800b01f6033256fc1051b0928761e48a1c957f07ec81a4a998b6e175a547c40d06020402545cfdd154529a607084eb0a4529162138ee4947301ac2dc85c10c42059451c44fb8e4a16b43ce83010a650b2e1878af700d62c242ad84eb0596211442587db0fc221c445483e509f613fc0c88131014228e60aa899685970c3c0358f91059628bc058899703620e8c0ab4a258152288681c82de943b07dc1508278909f213c2084a098e46406a502c225051637c213fc2b5077a041438d831f01b609fa4fec907102927d637786810bd127c638786810f0127ae1128ef493cf1c6c18a903e93c7006c00580fb0195277e1eb86a303ee0a0a4d2c7230662406a4cdc2ff05e208824a9c329079a0ab42054937855a3f22499c40b109f0bfc10c484d8e460cc439e483d8e461cf2411c71b0dee3e6439a86cb8d9622b23f1c6af0f011e1e3c381e48fbf0bb47d1882285d31c4c779427f82d60bb47e1881484db04a409a8db282cb066480040eb81d609fc248806b00d2007c00985550a7e11340b281b104da061c17481550b8a166c3f189330fbd1f8e3f189df00b629a23f1cff10fbe01a40358153069e0cac1cb82a502020c1418487e3134a276c0378fd48fc71f8c329864f1f7240d456847e3a082016c50e452f87a641d2174c06b036201a413681870a7e15542a580a101860ba437b86f914d90ba6297871b05d227c44f589f513be269427580e10f2e1f6c45789030a46117c39a4797856601ac42288a7059613f41a7857b02ad0ba6297871b05d2))) (q (q (ReplayFast.packedGroup 6 0x251e27a858c9173244445c493b80d6025c7f0492f812e15cc08c492b8e521c942db491d85f61bac31c48db805a17dc10788db08592036478880c920b03ec472c50f0199237e07d850f012e00dc06648d990fa22fa46ac2c1057e009a456c8c911ca19da420c8c91081229e01b84b10a2a10da452c17502ee0c2a44dc1f11f1921f646488e490ef00e421d485b8e4a0f4c817479d8e4a1e72423c38d0e9e1e0a422c3310441200615d80c3064a0b823f5c06b068b0af41a247e589321224285859c8fc7226c23f47e18786227a1a2c3d106891f761e6840a8e5b1cb47f847db80d228723cbc8ff0fd51cb63ed87971c321cb4035800b003601a46d48d6f1be206cc2e185cb036a06b47088e0f02ce1d8c3af896b1c0e38540958d8d01960dfc1c889b313520894356827d13591f6e0348d6f00d636a439685c3035a38440b389cc8f2f1cb42ea8ff08e5b1cb46e1473d9222237a396c19100d201f47e0470183863c4a364c3cd0f76104219fc2b5020a0cfa317c2b5067d1886035806905ea0bc40c245fd923e247228fc30108210f160d9840e8787244443e42e3910e2372134c8c1121e22720ccc19901d6386414b82990522275c80589da83f721dc43c891a833301a44ef82e30a5e0664392906f1fe241f42de826903f60f0c198873d04421b5417f879c83f71eac0fd426980d2295413489cc878701a4528826913910b8e03489df003e004c248819120fa0b8c2aa853f0aae1134452819d139a27044d689b9138e272414884410f563d12171c19d034a24ba165c907108d09fe05682de84b7247c42d41fb86361c6c3798733120a241c43983e9069e0d5c1b4836d14be28540ea824c83330ecc1da8a3a82cb03ac13f819902ca07ec2e885c10b922694244801f003a002c12d843715b63fc455390250f520aa457287250e921f8c3ce87130d91096e075827f02ca07ec2e085c90322269424c8069003e006c2aa853b09e6188414282a305521c042fe83c5034e2bec1658abb128e2abc5558ac3147a0b8c38d831f01ba0f0c0788d6519ba362c3fe825b20590b2e16583190c5e2bdc4cb8b090a3e2942317c3191cee1ea44d08a591622147e055836b076a037480f43c5832206dc1e282cb20da1cb43d4862f0a3d1cb603489c916122944598806f0b4235ea28fc31900d639dc3d4851f01e220043ee887307ca0d3c1a98a8a8a3f01ac05080ad02b20e8454043c59576251c4da8aaf15562b0c51e871b20da0f142d0851e8e030aa400e800b0e4a1d243cc869d0fc61e743f0870f0d9307a47e9462f876e2742310d06f02c917f650c8a348597257c3d4896683f717441568ff082cb066413f80eb02ca17142de84e905962a9c49d82ad03f6261a165c06b00d2061c4dc89a515b61ea40ce8ae513be1e6452086b504d301bc1488e8082cb066413f80eb134a0b2c0b2862104d217f42aa819d154d18860358069030e175c2cd862e8bfb01ac2dc82690c4205740aa862e85971264248893b06520ab420885fd079a0f2c2eb81fb0b6e14ec4c3416581d6066413f89a50922122400f801300160b2c2cf85b904d2059421b8aa715b62b247e790250f520c6c5688ae50b5a22945668ad701c21904411416582ba16e42cf8499092201ac03485550a76188451c85b702aa059438d89df1316260c495898f12ee0edc06d851f80de3e640b689fd116109a62dc806b0a3e1554310815504d1147e5538adb13721ea47cb8ae484d316e43108a3902ca260c4b58f9704d10b2e034819904fe01ac0c385d70b36147c4dc85550036002c066896b137a24bc0558d86833309fc075848900d601a400f800b08a610dc0cc85c90b8a16e42cd81870bfa18bc6e381990b3601ac2e480690b72061c07585c50bfa18bc13f82ca8c5f18bc4c1819d12d517f6156840f0efe1b1a165c06b00d2061c0058489003e114c21b851f137a109c16589c28a3f01ac0348dcf1b46059c6b442cb88a61244009870f0d02184c2ef844f12c5066613f800b0912007c229843701d62694812819915ee2c64213851f157617f416589970346371a165caf70e0201ac0ab8155069e0e841d1838f0c4229ec5178a9b0a7e0acc1d98297059517f60058489003e114c21b85fd036201644af45fd932e2bec46c8d908a3f269449d82ad132e41bc0fdc01b0016103c0b2839501a50666075827f0016122400f8453086e409400d8199063e1cb418d831503f6147c49d82ad081e0e54069816512f5147e0058489003e114c21b8aab14562aca0fdc00b0912007c22984370936124403580130ba207ec4a38aab14ca14fc0d881ab0e2618b42268983136a2afc5438ab3020a29120fdc1b503f5066602c81990a7e1ca413f800b0912007c229843701d6269424d84910026253c37b81fb128e1ea44b387490b5a1e743cc83010d3a1b24227895b142217442998b270db2240c3c08abf0fb619b44ab88cf084e176c2fe41fb8036002c49d82ad019a24ac83781648333114c13f80eb134a1264248801b0016156c19781990322147c0fd87e50b6e1e5c1568411081e0f241e383950732034c0b2898f134225ac4bb897f12e61684112828b1e591f9622984910026007c226801b093213cc00587250f161d244528b2712021f843f280d3115a05944c58a77131d1f8624d801f003a0aec38989f50f011e5e31789830f52) (ReplayFast.packedGroup 6 0x159c27e88a911253c1e123800e9def13ac29084fd153e22ba77ac3d30ea20d1a778c0371dcb12cc287843681eb03f407a830a9db300d47874ed780a20c2a293c52709e53b5632d8674961319840358b089da707dc13d4ed18a16003248fc4dd123d3b3e33286630ddd2b6e32f81b915b53b3632f88569a5f215c4614a11883a12cc24e49c7898634ba472c03501991de601b88e481ab12cc30789c0819f2844170400d81aa0034067476f8ef21dbc4f589c70ddd3b260b78ae4920b00dc4824ea9894e3aa2276c439086e1274302860b09da15c43774ec189ae3efa05ac4f901693ab62fb842c9d5313e42154ea38072183c21e4e9b87a61d443d04e978bbe18e2747c8a500ea01e4024826f06153a2603a804906153a1e287843c9d0b203423f4e838ac61f8c40881089d03199433185010a1a1bba73ec55f0b0d34be2fb84571a5d39e6443887a9cef17dc232842c9a5f10b4312887b110e111266ec7110f09332644387e696232c445984c0189de027a3ecc7d911092cd643e87d49663024409581089657024408447ef80e21fbc1144b2789561d7c33d4b11900e10ba586c1b904512c2626c8fac95ff1c5430a4afb8a5a112a57bc65d03721f643f14af384522bae41987e295cb04fc4b54adb84c208a256bc48d0eaa01e41378346959b157c3f14ac98376009a561c5610215248e4328922921f04fc4874abf8c121844377442f89f210ba520c03514812aee4648694955f3e7c2b08aaf02112ade7cf8561021a2abe001885295571584553c09102192a8e312844494d311144f3c695119222324b5c0970231249625880370a2a10f248fc2731f7d03ce07980f90615245e139891589ba01e2488c4d7009a01ea487c0970199241e26b804d00e9236e23288da91ff1be44f348fd8f4620f247dc72114d1226e38f889a91f308c47fb48f589a63f3a478cfbd1f71089e03382268457019c11548cd8e3e3e32318c71f0c6110ae20b842a845b019c116442f882e10ba214c417085110b620b842c8a431c8429048798e423e62399c71b0e651cde38d87368e631c6c39847358e361cd2291c7210a451e4e38e87928f2b1c743ca47918e3a1e42083c065020d0436032810c82170194085444588321112084c06502110b2615982c8859b0acc166407180c601c2221c419088521b615e896a90cb21e4432480590f220123fac9070fe91f6643687d890d721b4435483390da20ca410c86d10412046436881090af244442b47cf92221f3a40dc9111035024e46680929167233445948a9919a22a2409c8cd1025234647a88d0906f23d441b48e9922e23e23e9c9170fa5233e48b89149183245c467485d922e217241cc91f1071226647889248fa323fc3e8488b91fe222a429c90f10a51f3648787cc912f243c4744895921e2302368c8fd0da1224e47d86d088ff225c23f4891912a11fa42bc89308fd215644c847e90a7224423f42ed90ae0bb2428c85505d91fd642982ec8fe7214417640938fea024a3e9c7f30125001e3e980068f9f1f3c00347d98fb2001a3eac7d5000d1f463e880068f9b1f340034a9380d601a40c34a8b882e11942f9802d141b12a45064a878e4e2c32540c7251fcd21de20e887694f71c9c8104a778e4e40d24a9c7bb12a51ef639287bc94e30c747ed4a6d8e4e3eea111c7270445046e035811a822f01ac08b411d80d6047208fc06b023d29962328fb688a3107c228444b883e112a039c06900e501ee034807a94bf107c7c7434d857a0d321a5c2bd06951e8639287a08f371c943cd411980d60462279c42109e510de20e84368f3f1c943cf409f8582027a170c2bb05c118ee393863a94b31c9c7ca463f8e4e18fa31bc7270c6d29563938f928c731c9c31c463d8e4e18f2226c41f089917a621185e8886b107421a443d883a10f221dc41d087510e620e8438837f0afc0df407580d201d251ec0691f3514ce3948532923b107451e407789ba01da370c6e11239229e20e88a694a31efc4d241658f460592075c7a301d5293638d8cc88d2f1a5c2d38a4591de231647888c494830c2c07c82d3019528f601c84b10a26184421e49eb8ad627aa51dc41f08d6229a51cc26b1fc923ce135830a919323244794a3589621074284843c94571e3434b4a1984e61afa50ac2550d29284601a81e48cab189432a4a0d885a1fb67e5867484eb21b43f641eb8eca162a0f1c2ed0da23ea4428400f83d6003c0f1407780d2012c13a807693fb0c8419580ca93eb05ec18549eb8ad21bba4edc32b064203424cac9951b952166176887910b12026488880893af008406849d1883a12b421b49cd9b8a27266d581271c41271e210849c9383107401c8438937b3d2c3af8f50925f01ac49741db857a076a45ec8bd11e222024dcc7650ced26d676684f91edd0d2615e83d1069126ce4d98125026636ca4d9cdcd025a368a1a3c2bd068d26be16180d0935300244d448f991f21b424d6c01703c926a600b81e0902f233440b49a18b7239324cac1251b61263e19c8df89317161c4c1c8b9113d1fde48887f68ff323fc3fc4807900e243c43d48b1920e22c24bfc49d0ccf19a433386ee80f301a403c497b83ce0b4c185497781de00a404880b292e7008c24e45938b2612724b5c74f068d259e21186ee92bf0ce41bd4869922221a24adcc0b06a230024a7c2d301a1)) (q (ReplayFast.packedGroup 6 0x1d043c9511380ae27e2888c3cf0699443e1458297052a292455987db13f141968328ed6a21b01ac1c68fdc9fff00bc7ff50218de64082885c305050544263a38792a20f01ac1d0859b02ad0116191871703b23bca021c043008a1fd280ec3cb08190fb680e83eca20b0c9c1705103864e1c3478751018372072a87fc1d50552093287ecfd706960bc436a8f0ea1f70dfc80650f9879e3f5a3dbc32d0f6e1f7287bc397081d1df63be86eea1bf013401342278ac20ce486f8001044d43d624a86a8a0ff107c83f437b87be0dea879c65f13cd43c626b804d120e11340ae851b0b4943be19282dc8d3301344518699119211f43494afb89a62bea83bc4a320ed2ade03283390cbe2ada4c1c9830b1543b624a8026a1d709cc7605001a0021382874c26f01ed439e263878d0abe1a5a4d6c0091359439600b8617089d438e261844493cf130c4f384449993177c31b480f9992017a23dc51b0d26187c225437b8ec60dea23cc479000611ec86f8339101e4386418822aa1bf0ce4096810ca1bb0b540f050db828a24ba85cc65f2171436630686070ddd1a5e03a8fbf02ba095434b469989ae228c44e88c9112a169c2d1815d0a3601ec22882550c3e1a6286bc40107fe1b1286ac3150599434e25e84a121a33aa4867c7e109c1433615a83bd10b1432e319844e92e701ac2bb834312e5432632e8a8a938312b44e050c780ca197411d833908fe21544068831021a000483050c58ac2049c08441eb8266157c25581ea844f3e7c414810b044e401e0ae9006a0db00b4231906ca18712d424b867f0b3911160208444a18305bc48350bf895a11a421b50bd813a13ca85dc179120d23d620f846b11e93f267e4822a996b0c4c65a4ed7862a1cca027c04f1dad3b6600680970e1a0c9c76c80cca1731e3434950b7921a1cd24ebc03513ae07a285ac213209a1cd2859c64d0e6913f627584fc83c7176c0f150b1809a135c22650af8b42038477b50ad865610324b9c97302392a3e1958a8ea07b40f416650ab806a034401081e6a15312c421a50a78efe1df430950a58b2e1c443c050a38b6642861ec879ea13f1c6c18f80db0fe9427601c843ca1270dac1b8835f18fd30e661c835b16da0d445b8435b98720d541ad8c3a987f12a42508e5098732dbc61c8367187d1dde15e82bb0eed311e8498c4b187a0d446235093a12630fc1ae8c3aa1270d5c1b48c388cf7038c0c74673818e424a133c1f304cd11de33984770cf5426e0a68515006e034a84cc6a1089d34d6016802b1a69422e233908a8eef053c20087770751425e25485f308c210b2042ce2f010a35ca46dc41711b5425639387250d51424e38c8ef2a12337a42fc8e68a11f393c2508e34a11b1b34368508b88ca117c7ac508984b6244a843c035019542162f985f51a69025601a800d019a0aec04a50838cb612f4429508182ba146c2d4507f809a23d283ec3c31d5141ee2b0858aa0ef157c25d88569f73019c7dc5075808e1112796c17f1e5a006403a4aab8f1a169a2c6c32f043d02de55580b706ba1632598c561166141ce21588bd0b0d41be268816f00e941b6250842aa0d30b4406550618cba08aa221c0410885417675781e0a0af1a8446ac2030c711d362b9811a83fb009c46a81fd06151d2e3a5874d09393b9601b846b1dc9414e32088cca0a3002400b81e884ef09dc0bb8078a09f1074258849c8f631d243d88780a0971be439a50458e8e18ba821c6fd0b021da281fc1b307261032760c04d1d8140ee3a08790a0731bf418c836904fd40d63d783d70d462a021f4c7a707720fa2818c69d0f3d40be1db83e8a0271bdc3d490130e6540a63898800996f036c65ac0ad01e10d260888348983332d460c8c170c82305265accb70c9e192465a4cb7997a191465b42698976138413485a2a0431eac18d873320ca0fa280fc7490f39406e2af858a9fef00e47fb4ffb88323fea80cc6570fae223280bc82710913e667cc896aa02b0f444365013a0ca0f9a07bc0ff01ee0c2a807c47f20173ecc2c2500989b605e403a4f2d89b63cb2803c25500f1401633286630a261414377500383721f3a800c85311393ffe048856115ed3ff611c84a50cba17d433a8ff1104320844734ffb9546196c7de49af90361f3c0e7808f135d3c1e3078f069fef183c51a4ff1837207327f6c91f00963f827f3c56110ad3a0e0488e829fcb05e448b4fe1922e09cc4528403042e0aba506c41714193f6e2b9818c9e7f3cfc24e492f82fe24ba04ac09506152aee55d88549f9f3a140864fc98776099a766c4c31d990606479818100e93f0e2b8856f0c093f0632e88529f7b222c4484fbb8a6211327dcc65d10ad3e462878f909f6f129c27c8ea9117a39f27d6c75f0b1d3ea6182827a941b17cc5064fa38a5a18e42284f1181223c427cdc75107a61e6a7ccc3d102393aa60188ea88fdf09843f745758aee15d43024f2d82fe15cc03a8079093a00541378f2d023d1816302860b0ddd3e567d9847e9f2714247c8c46b086d3e3e263885291e701d44798fbe9f1b13cc3774f6f864a0b827a8c5071d9d3d2e0c08183061523ce1ea88f29e8b051c04b811c9e7f0474796c753068d3c9e0e980269e270bc40c44f1182c2158c084494f81fa253a784c04900960c2a551c4c3154527d60be89f48acf025c4b5859d023a05f443645658aca) (ReplayFast.packedGroup 6 0x9ea47ed06310bd1fae40e882c8f7f02ec01347bb8842259a3dac1231e21188601586208f5f1074282859112fd1e4602688f48edb10642af84c110a51da62d9879c8e5b117c7fd462d8bd610d2310c20f1ff914de01b8e868a5f12cc75143ed89623e4a1f4c55f1f1d0f9e22f8aa2871f06a48564387877e1d1c19e89230f210d2e03283390cbe3f3a19dc097022d0b1e20f805115910a2630c84b30c2909763cf885b079a0eaa0fdc74103f60fa20ccc7450ed1059638182de81d701ac030c9b31399010e38c80c71edd007637a864f063a1cc200dc37303920b22005c06b00c22c74005834f1fba2a5400d8a2706a6010c559401b80c22c7400d801d0f862aca00ec061163a002c1a7806b1fba2a541a88a7306aa2644814895721fe444a005c061163a006c00e801b00c22c7407587750eda010c559806b00162a54886862d071e0d344c883d11386065c2e9911c8017010c55983b90036018458e80eb0eea1e8c035806902ca1d1c437825b0bfa411488487910b3e1a3c0cc8a49001609744e183d52216063a12ec061163a006c08281611322174c883911c80170664524829f001506663a3801b0f46010c55983b901d60594437825b067a21cc831800b00c22c741128a270f7e0aa41cf8b1914e629c437c87328017006c0218ab30f4601a40058a9507660594437825b0bfa06645908747067a1e44347827d1492098412c8d6e81d7010c559801b0ba603aa0ccc061163a1ebc00d40eb80d6018458e8fdd152a006c2e39128803b1ebc590400b80c22c7400d806b003a002c886862d1fba1d3c1a68a2703d21dd41e78ff905122922030c01b00c203ac3dd8ab281d701842978a9506ae006c3d187b50332059458c88730de6418c399406180862acc0758a4904ba0d3c1ab806084bb03ac5248b2100862acc1dc874100361e8c03485d30b7e066454989c302ca21bc2fe87910f261a3c2d0827d16060a1429a853d15de404c58c4165803616fc2e98a93138606643d1819d205d03ae59080431566006c07581650ba616fc54989c3033209740ce83e884bb006c3d1887320c61f1c58c86f30e65066618d83191632155c4ab416586da289c1a7836921fe29ca075c0eb0de61bf458c854915dd03ae4fc804315660a3418b80eb16321f1c00d40eb9642010c55983b900361e8c0358733121a174c2e38a0107ce0d3c1b781571321010e3e5801b8936002c0098491003601a402180eb02ca2c740cc8b210f4e1e945598b19143a0ca475785570aa6152429e8a4914e620f44ab8ad115de0344581844d0dae02b45438b150d521a44763419984ba010c0b28b1d01d6126424480690a5e2a540cc8a1d06520f3452482c70e5a10448878a2707220e5c53989e31cea264458c88fd0e162bbc2ce858101623acc12b8e7a858f010c07582ad033314bc12e804302ca2c740758ab30f562c640cc8eaf05520e9a12ec04302ca2c74075806904ba2a541638b2106762acc3d58b1913be06647578a490552447a19dc2c71642010c4a980ea858f010c0b28b1d01d61e9c49b8ab284bb059458e852f201a2c843d38ab280c343e454a404380d2360c021807f1c31010e030825d144e010c1228e2a80c309745138043048a0a14035906503aa27e40308a95221a43ec7eb834b0fd62c7455982f107621b544e1836f062e0b844c880a10186255c06d819b07d90186702833900c1010e702825d144e01ac021834f058e2acc8908a7306762a5419c8dbc867701ac87e42c784ba0aac513404384ba289c02182ab1565010e02183b30772417a021c25d144e010c53982c713220e7471542c780c2010c5398e0504ba289c163887310e2408c4678e2b073e0e1c58e8a95067604144e1904315de1c64310902116320c9c2a885371de6255c58180a10632448a310c1910342188489842c7850a068c1f5406180d636f2021c06b1b7a0a1418783e710e2233c439906305960acc702825d144e24a403080691c56360c6928def0492010c73882c713220e2c1d18a95163a0cec37f876905be12ac048802f16690b1e09082c705be3b5c05880a916322bbc2a88956858f0b0c005801b0df21c141638b1915de3684899c5510195448e06e80f0a0cb00740058a7303ce44841538ab28fb7096c421425d9c0a08bc24d848900d6097434687db224644cc5248225152a18b47ee874f069a29cc1a7838505e20ec45598a09061e2c641f386f920c944ce3ed91231c320a8c4fc8def041e39b2891c2311bdd1f6e117849b09120974346801d001607a40f2862d152a089452487db05462acc14b8e1884bb448c6f78e71003a002c11781e903ca01ac0348235047638647158d831b7a0b547578da11632097458e83a1132204ac0918e5f0b92375a12ec23b05460ab45248ab300fa09748105123847239c2890c35122414476513911d224544c63398956a25f207c3ea512d83de084a895c6ff05bd44a6035815713220d544e641fb83f61d9a82fca950a5e2c8273aca73132201ac005801b00d21e94590905f0d9206b452481b51386255c065806f020a02a473a51278df20b22892c3210e263c3a891c01d001607a46df512186d22a548868b1ca23f29cc513822506b237ca88ecdc1223708e46e94d71810235c259ac65d03722cd433a51198df23b5a87cc06b21f1445e3a2862ea22b0f5c3cf47938f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x91c885519f858a0ce45c84a15919228528cec4a51c5d466e2f0866b0daa1852465c8111195466655788b68caf116c32b4f7f9efe377a8cbca13038e28a27bfc2391be9289e0dc8a269ef708e47f841078476041a7bacf7b1efe115c7ba4f7b88aa11847bd51958cba380a8c9c2391bf146466728ce30615463e6788cef061546366fc82371c3d462e677823719ed462636f81be92af372c6ca8e4d12ae392a8c3c4a1094e392a8c2c4bd097639928c1c65f15e5460671281251ba131866308be50c92318a8b3c16f22cd45fe3bf84b50a8e259a3bec8c90d251dce3b9877ca0231b74808517d86d22df28bdc14b05aa0e92890c2d5006a44827edcfdb023945e61ce80d0a2ef085c10a830aa24310b421585eb09ea4482100c1fd04020c2a141c2f3050514ae29584f285070bc4141410d821a000411551758ec6406a24bc4970b390de61618378a2e70e2406951718efe12d4346516f8efe40ba8abc2c122ad45b615d82bf03c145ae1fd89f4a2d30fec157497b841e3fc200bc035221a005c024897aa02b24ec7a290152191455615d91549b4300d416a8da1132200840de8fd101a5418626d8078820f0ce48308001020d0df63b083e106f93dde23184591eed3df62328f7ca2cf05040db4a0d8cb6283259dcb6100ae2cea520c13f14813cde32e8f369d67091475948e5827e025c47250b5863a42d27bec4591ef92c1e8198b0687b71324429417182e20f6a8b2c6e50f01458e27486bea2c3196c3384a41812e29026d0c2451b41417e122905ea2bf03b402f515d809a11328adc75f0b1542e616a90b8a193051c86445658ac21592436c3c7070a21b281fc1430ada40fa4a7c035129d40862609020a2b3108c0de8026a2af0aec068514b897a452a8aac32106152c462b08b109247013426b844f1d82080c491515385a200328a8c4c72041453e7c78df8a27b44f47068e511c9e2c546fc514d8a220b6c068514b8cb61a528a4c8d908ed161e75488bd0b0d451e0ae89068b0f158427c812b0b0d4516169800ca287197c800513d88c644f28a0c85711d544f60458e1521661724707913d0976450289ec4a1082e45042af913ca28317047084fc180ce3f0289fca651c2544f6540889f1f7237c232bc6250cad44ee0a582d5001944e63b2812d0b152dbe19c8b6e950312ec27047b38f662a0289bc1f704353f2e1e4840a8cf312a42168fcb0cf13f8e7548fe3016944d63e5840ea16744748595129879a1e7a281c5032251089e0968226a26305842b185a6a25302642935127837a17a27c7c0671f1d32de0328cb6a24b01342968450a247079c01080d2885317ac214512181a600840f4511f811633d288ec08b0112370a44dc8e911ae226a889c61f0f161aa2887c0650ac634bc2d24cb78ac232da7d4c3011f513a0e0328e829ddb17e42f98eeca21b0aec15f81e685bb0754191839d05b9431640490c4a2170aec15f86db0dd6184c0f35109866e08b2883c145023943fe071830a87a303941e850fd8cba08e458650fb93ea24ea87cc65b0fd9431e2b0812d218d430e2b090c2a1bb0f3c13d504589ae411205ac127005a03bc04880b49e23136c0bf8f11023d2cae0918b2aa1ab19747f888210cf121ae43588e681730b0c05c50c98ada16722d2c1610ac61692861c125218d1fce42e87f29cfb04c473e50b9812e05148434e7d89f239f2859cdcb010e3832810c06520413a8e2b98ea29247241c4918ec0a127095476043d187a204540c4508388c6393c22b8e3c9e8b15b47a24f2783be3c9a83ac2bb057e07a2834c21705a6003a832c15b1d46055a82fc2d5029641461ff83ae9d1f00d4747800f20a207a410a821720520afc73d4e8f85760b4c747830511e7012c479504b84de01e20bac04d120e05d447950458e4e1ca40268450a07f05bc08d502f896a430c346502984de05dc03948079d52201c59850238986110a810c56310a5404e007905105463efa7c7c55f0cbe3e3a7fec04114013ace10b8eb29dcf15842af8ee69fbb158c0b0810a9f9f0aec15e83ac9f470b0415e811c9f2701d40bd88f29f23136c0bf80749e23005403a4ed7890a125c34647d980821f62472c0fb11c93b3626d817900f13b1e008802503c13ace167800e9d47025c08f448f8902123c3464e898e2e3c3a743c6d50dc6186273dc8a51d1139de39480e9061539d61d38111075d37be0a580f3036d28ae2638a2a9b430b5400741fb8f4e07ea55bc12d156d2c460188b10955f0194557425d8f320972692c4c721710d6e849835a996f12948414b35862632da590c0671d992c7625e84e0938f00cc4e3447989a63e8a00dc6fb00350016002847896331bd48594b15846a4322581c321207d2bbe0158e7681270ae404947d385721f4a217c031085d23fe15988fe871f0f2c1c74ad1862a449a3c9c3b90f252b26262907495670efc8844a958df24352549c315209529ce1df904484ef137413b45278ade149a538c0371f21226e322889a8fdb12a43f6842c94ab0e548924673864a19ca524c7091099289e32f822a819f033c0074a0188ae2a8a4fcc3c90501278e3bf896693bf157c2d249cd81fa41a24e1c7170c2526ce2ef8a54932300d486e493b828e24ea4bfc4b908ba11124b3c56d029216724abc1311f6d24de0a0834102e2045a494c1730ae6050408c492387aa) (ReplayFast.packedGroup 6 0x5cc4ab816f1a26462c48b8907023e12ec50a8d1f1a02123432f841915e601e251acd0f09460be417782fd05f6463c033892f057a0aec6718561025628d41ff8249074e1abc3ac8d1f097a197c2c588b710a62abc20c815d174b241c6804a359a1e338c09580a1057a0aec67b8159233d289e15e82bb07fe09241d243ad84920eb20b9c573057a0b040b94a1585f60be417782fd057a157c2b18d0f207e4642434c069057e0b0420f90de8287050c43449d7857a0aec1ff8245074926be4498cea934308c48c7417382e6047a4abc2bd058205bc0a08116875b0af415d877f029e0eb249dcf2f109124be0448ce69127091c15f82bb0c1e07a2447c5731e21222e5d2835d172d21a62b68fa2816b299472c4033a34a377a001c089000238f405a80030065169602684d7208a085410b8868893f17ac27a843a800700dc02684d7083e196c347806914e228ec47a846b093e392c726915d098e146c0018db1012e4394013400382c2443c2d28003218a230a3f1c0970686441a019c0b51c5e105c29b804d09ae19b43478e4f14ca17cc441887b10fa45840198e4b0eca387c8a78e4d0a5a114430f861711b6378c01a87e290d33d2c03a47e3848a0b544c889b303d102d604480011c7a02d402687e311ea392c05a8e4d0cb611ac8a3804d09ae113c30f915d0a36131c4ef88c7142a3b023f1c66d0065195e2f28638816b022405a40b9826238c205ac0011c7a02d4717802d1bc6393c2329193141902d602685371b2a38bc727802908ca29942f98a0d110621ec440822f10fa1fec8b080b90cae392c05a89568caf387c3ac8f9f0b723934684804d09ae41143da8db102923b047c982a5059e0eba05ac0b5125d15f616783fb066914de254919c817308ec6fc40018afa000405c8dcb1ba211741f3888b1142224c6e883e71116228444687d71b96117425987e30a6e36fc2f5820f0cad15f6000857d08ba37446e383e709421fde44588a116391df665b887a8afb00046e5456587864482111c2231992185c0f2400181120002285c09702ad115612087651bc9110e11b8b0c86971df444640019bf20d2c00080b908861154259803700ce010420c8de3005606e47278537041e0f9c40785eb111203b428789ae896f12342ce44439c5e0de630784b30a6d0d2e00080b906960de40338e2f1ca2110c72584ab1c9e1cb42af85611c9a436c6d8444385aa054445385150aaa00321bcce511bc621ac727434b8066387c7288e4b04761d941a5888907ce393a1a5c4ab0cbe1cf433b40338d1e171c35f4001811237e40448001084a02e401991af1bc500ce32f8067146a461c1228e4b005a116426184191c9e0f9c44483c310ae44842b081451b61000605c850b00020224019410b846e128432f8067005a1592019c0331bc500060448e1f0172142c32f8067098610648c38e4b026612dc3fb8e4d09b60de46d883390ac2215423f834b10622034000810b200e08b21bcc4db1c3e04cc0168459083205fc2b98ea3066e3bd42db851b0886222443483c310ae10b421585eb09ea15f42df853f1caa275c1f083788fef10642af8b2111123ff472744b79c3e392c0999187084a130c20c8069048e394425b87652342393426d90c31e5a36c2285c0890a15159619c8a27105a20c443f885520da1594216450b8a1646b46f1450b9c3e02e4285849f235636c44ca8339134210947ee880b11163ff4847450b9c3e02e428589950a16387c32f8067098610646d883391342158c7428fdc8a1734246868035012e24ec0a3817b0a164054069848105a623cc87d475d894641dc2fdc89f150115962fd85f10ac9024e0dc8067012511568d78f2281731d7422a8dcb1b2a03bc02080291c9e117c1f38889111e1fdc1e1827500be08246838e4b02623aa471780b91ca2408c6fc40b98a5e02e478350238cbe019c22f86250082130c2558ffb13ce15842af82551b6239340bf90609a0f115451ace4f07ce223446486251bf2171c72a8d25134124be7c88db08a4f00e451a40b989ea02e222ac92f0112115425084c31ba23ff444588a109c1060626d8180813b0274293492f81121d746e3845d1ba20f9c44588a10fc6224e6e984a516391f8e29785090fa637323aec75d1bc602246df475d8eba11740448dd10c4a21ac1f38dd3111a222c46488a10d72375c3e98dcd1b8234942dc8dce8fa7128c58e475d8eba372a1f3c04107cd1d760158d9501de203c727437d825e0b14120876106f914864648d2489ef02246e340df9b8e0224717409381220ce43e8882d144d00ce70f8e4b230e372c05084c3083237e48c680670cbe24bc43d80330ac20ce43f18833144d00ce22c8033085613dc21685f10bf606e432f80671a16341c26184191b62024c4168891144e15742af8e4d066e3c42049c0670266010420c888b0fa2408c06f87d3012622bc44985210eba4682497cdf90cbe019c8c68e1f1c96130c20c88291f1e214c55b8a271c9a15746d8833702fe419449751af9c5e46b622c8e4f0bee189410790191ff946ae2859014a353025c883472d8082130c3964e7994ca39e47fe51a78ebe4582871c2391bfd21ae312845f041e17d480c90e2901f117c020820f101e2a8a1bec37d10d611da8d2c2411c352bce12a8af29fff12ac0338ffea3470c7410951a19f1e22dc80d510ba2da)) (q (ReplayFast.packedGroup 6 0xaac63081bb0dba302c713902f139220ea36ecb7b0c822de20fac3251e1e1b5c87780c30176031452a91031d12033c17f86dd03ea07fc1558b9d194231146304ca19d460ddc5bb4c45855632840ddcc450c82193c0dd4c4598d22dec1b18c44994303ec85686b91c4e302e2fa8ddc973b03ec35c90ac86ef2e741b0837716be193c5cf4b9d973a0d7c5b4864f17792e76650864518152dde1e8837706be32724b5cfdb022d0f465dc8b9d06c22dda0ffc1ff07a11b76156802500321b7415282068dbb107c17f86370d6603ec85645bf86c23a8a067c325078e033c7d68f0e87a308140fc40cf878e40341928faf215a3f644b583472022033c00c85bf07a110266e880891c9d0b1e3b28f1083772d945f383771855033e7ef900d064a0f1c1a390111f5e10247ec896b1fae045436a82e1018a0b1c15d86dd22ee42b40dd820705561acc66480ce8e5f468c826872e9fbf0c941e38faf054a10227eecce91a3a000c6904fd99f5a20024b5c325078e0d1c7eb86d512d60b8267ccce91a2204cc67c4faf81f63eba7e2c07f1c2125ae4b5848d092612144734fbd809609ac0394faf864a0f1c1708fad8daa0d1a7d3ce0900fe35ca3dfc0851c110f461e381bb035206341e8804b004e00d408041bb83763f7a0fcc0c50f7d07d60fc81f4907703ec6e2426587760a2c1128265067a217441d41cd839a1f527d1c1b9225e3fc27ccc4ab1f593e4e351827a9e7f1d7c80d4f2d809a133484c8ec09e23386c70f8e251e22387425c84a51e4700b486790969e23116c2308f4883eb07d40134f0782a245ba276c4d311ea11ac27680510cae2bea76ac417094e3e3a768cfc504c5335e03484dd1f5d328e2cd839b0f111fbe32f87ee8dd31b547ec45798dd21b8c2bc497b805625ea61ec0e30b6606222f3c05b194506fe0ff85e7037d30ee32889e7838e37a2473cfd7068e025c2bb8cd69197197c4f3410d821a239a26cc73d08ed0fbe33084d914210dc659888cb13bd0dae1b583ef06ee0dc464343ef86d6312c1ba8c3a86d70dac1b7836718790fae15d832306150b9e1f782e707d531fe1b9836118fd320e1a9836d06ca320a751ce271bba08e46f9420b841608446f448938072224a51cc4ab234d085610a8a389d0b10648104e7d894a3b526abc0352299350e25385869a0f128c54040e7a08a039a590c41916412c462538b1088ff0cb423f4cdf812e3e62166c705059905ce1df8172885f129c21747af80aa355a34bc4c70d2d16562ca87ae99af01ac79f4af780ce2bda34cc4c70d3132de2618ffa9917197c7de83e68a430f9c31285211119203e015880e990b14fc2db4c53806e03ec287890e9873137403b82771cf53006236907e93cf189412c89e6972f017c7d3897a913700dc44d4af38d4229b2575c75f0eca38aa452c2bb06462292174c2e907552b0e1d7874f0699298635183d70f3528d615083291f95073640f81cc944f38b40238d72942b28546538365191528561b683731909259e4b3909093af259c4d7ce370bea377a4b3c5f30bee37aa4abc2a3226d226e237850f13a11a962538e7c84071a9410186568fc715dc3f145e98bd2259a2f0c5e10c2913b620e8009002613b23a6d0650e99223e802904e90d300240288e97087120467c8817f111e012c86e80788ddb07fc2f3863a8bd3054404b91731e8913c606d90cd216d11fe3e4883c859b0c4c05682cc875b1c7c2ed889a86b730e41ad83ad17220d4c5c943ad86ca0d645cb42c1806a0b540f442b19c42363c0958daa81cb198c2f440bf81ca043c05f8c0084573efc1ea807482eb374472c81311b3505ce3a3833c81cf135c0ba409f89e2039c04f410d902220cc086414f925e350a0a6c4f510ed042e02a866d125e1b9c36d82bd05760ffc4eb8245029e1e041d34093809a135c2274055810233640a1814d00aa013426b844f123e1b8202ac14d05f20bbc17e82fb1a36050c8c7805519f6118c37582bd1a0201040498ceb048e345c31d86af1a3e197c3128c53192608944f340938216015467d802d0286020466c8d1b012624ba0a6c05509be05342384093812605ca0a6c05519f6346c0408cd902860be417782fd05f6463c03384a1082e24bc02690bb1d82247c68982551a3e461450a865f10aa232451586b91a45042e497810b0b82344a085c92f0102336450a84bb19be255c6718d1b02860eb467b82f905de0bf417d918f00aa33ec016846319ae128420b82b1057603ec0a68d0f025a41cc11584f502ba455c48b80351a3e042c675414d829a03ec768422b92ae338c19c8067082e04b48398ac309ea203423f80fb0cbe455c68f8009123d015602a80811a36337c49786e705f60be417786ed05fa0aec160909b006e343c66c8143094621a41d689af1a02463c67b918b0372106425c806712ae338c2b08339144e15e451a8aeb045528d603486590cbe284426e8d1e944f019c7668fe504aa460c68f4957857a0b040b7813f022d0eb60a58a2680ab346c0a1808100a9050e0458cf280ab336402a89af007233aa02ac92f00520be417782fd05f6463c15e82bb038205cc0a183ad19c633dc16283390126015410f8bfa81270eb467b82c5057a0aec17c82ef05fa0bec8c7814319c60ce4530918b01261abc68f417385f20bbc17e82fb231e06e4033892f057a0b0468784a3146a) (ReplayFast.packedGroup 6 0xfcc8aa8cf5011601fc6868cdb0d5a09ec03c405380660e441928101018e02ec16a82d91e0e014c339896b00660e541c88ed7057614fc27983f5231245521fac7cb1dae123c18183cb1d9e0fd4257868c87eb32142eb4053889219cc019832502022e741ca8391176e2eb40fc837f1dae031c16c80bb12d6123c15d849706060f2c1e483f500a612bc3468ecf0a7e13ca224c67300660c9408082d5173a08641ca8391176e2eb40fc837f018e0b6405d896b05762d8c5cd8ed7091e0c0c1e583f508920f2402944499dae1ab4257868d0cae3b3c0df854309e5014e36289150cc2014c3548757089218cc7c64b9b864a2e6a5cec3250202031c062843d006619cc1f886bb055a45545b187271a3206fc2389045153119ce019832517760ffc33982d5020119ce192803317760ffc33980c5020119ce01983910ce60c941ca848f17762d8c35d83ff173a2edc5d6843d020207fc20481bf08e2150c028845091e70c1c4794bf3824e37420fec04b03f92f96709820f1bb52eee19282ff17352ede244849b0d1907f617f830703f92eb624184950d1907f603481fd1f7d10f6259843c973b0bfc19282ad173706d43e58410867f0ef419f419986c60662005c9930016009a4c3c9871312009a5bbc48b21e92d662aa84369393370c0458dca935b075410d48018dee1bf45de469f8d3e2004326864f183630141b08bde900320043288c9519860d8462a480197d230241b08c2e8d3f1a7c400865318c633441b08c9a900332e4648836118a11a7e6128c0706c22f92021c28700850dde1bb89c889c72d640378b8a896f18ec0df4033806606d489a4481890212da1c7ce07025a36a2170c1a907960622158c1a90921057e4bc81ef12e103ae20f841d08e100ce2aa8032819f02ec080404383de42d2019c2b1064a00cc17080bb018a033c15582a51e1e200415680eb00860aec34f8b77071e42b419d830305fe0f340af807309c626b25bbc2a50d661ae435e8b7595323b045b08089153239440018e5296c337540008dc895333f5436ec08100fa372a041c0831bf1057e5ce8dd11afa36dc0af8dfe8d3f0c94019869e892f34648aa43d1810235b2158c0eb1c4901865b4805b175d00ce0758e250da61c4c38b80330dda031415580c3008610ec05d80eb019e0c9415d82b116ee455403082db867604740d48b6109210186389871700661bb407580cf0186010c062843b05560ac407d806085632a641e88e3484cb09941584033864a1b7438b804321521c4c15682ab01d6033c06182db1e8a40bc0da8b9d175a2d6c01983d11d45121e243849687a30f442138b74806700cc71b4b5b80b62d6a5bacb7517360d845d94995932a387a5dac9671c692eb654c8ea316e52eae5d887a517592e768c08db696f72dec4de8e2696f71d8c3b08f6696f312742118a2e96a7420c7ae845d1ec5057e19c815f16a503ae0758b638f923aba5b0c48d11e52a665d78b9906c22dca248c3cb03090dde1bb86470ca62d92223c52f13a2111c21b437796c219245d5426d9926192460240eb81d609b438b832505c202ec0ef80cf054a0ddc1568043057606d43e590ad071e0c0c17f83cd09221554271c53f090a2a642ef86071536138c35f84d509ba014a54ccb630c2512164e88437114e12042428a9896c719f434086af0c7228bc2468a9b80f2112c0294a2f89e61d5c37744918f9606d485683cd05fe0c0c192871705c202ec07581df019e0aec2aa853f092245647938493092a1eec3ab8997883a23c6340861289231244478844d14ed09b607582ab055a26b437680c503ca1554136496b8e4a0f348aa435f844a0d7a376c3250dbb06d40804377854a0ab41bb80cf064a1bb415586dd0e2e0b844b58a9b153a2e7c6048555192a192c5b18c9e92d7033c1bb86ed05561b744cb8555145d06164b5818496ef0f2c1fb833b00c128be5188b7b055a2fa451783250e2e0b840678c550c96319c5b1c7270bbe07fc74b91550d5e0f2c1fb86130676229c0304997855a265c1128bf500b6155463849c9975a2d9c3258bba932f1bb4156855506be2eb402d8b668dbb326c63b8c63044a1b72376c325035e030c08046dd976e0d7e1af8df28d3f03ec1704377855a15541bb44478d7e120424386a887f338dc70d823b1be9020e6e080831ad90dde0da85eb01d60c9415589ad020203140f2826d837e1bb430b869f0a7e1132132c26d1b0a04b46cb41f59ae2387a0dfc83b183106ee31a847081d7010c52a81bb091243bc06184990b3a0c94744800b22060ab406181bf01f603aa0dfc9970c9e25ba0ddc3251e1e1b5c36990ef018602ec0628a5522063a240678043057607d48aa83f907960f341e48117037608bc36e82650c7618e420f81bf03f2111c21d86af1d46275c5bb426586ee099464c8bb519963334667835f0f4a38aa132c9c90c92301c5b18bf3184a309c3a2835f03e61a4413249c99936334c6118bb718ee33443a2835f0d2207c4132437786ee38ac4e486450c822d9c6048bc5020a36aa4e4c9c90c9e30ac3d28c2c93934164614483b9076190c328864d185120ee41d86470c96308a41dcc210ca6332a36ec325043d06ee192821f21de030c05d83cb022e0c9478786d714aa440c7448043037618ec31c841f018a0aac35781bf03f2111c21d89d718c62f943298c508377))) (q (q (ReplayFast.packedGroup 6 0x8c41f88da8827b06d41928101067a2ee40198395185e05a41a781b50a96307c1bf8c09019e16040ff8bf51fea218c40987cb07260c9415d80a1017604f40818105178a0f2c15882e1082219cc7a585b91a210cf62a580530e2e00cc19e85df0dda031416a8289070f2d6430c433d8aaa0cf4019839306fe0c9415d86ed018a02ec0fe803300a607fc37682d502d20ec4019839506fe0e4c0298bb9036a152c3e582d5070e033c0b485d715f6111c778891516f1111e046906b18e2089464a43b19136104c35d829517c90e1e29f80a10af612044538f450b7217142258e87011a0b845ce8cab198a2f446618cb10dfa42ba19ec3250f9606d418184110e4a1b7c39381ff019e152c5dc80530e2e15541098d2719d234843928195067a016c662433d8e4e1e3468a833d00b632f219ec7270e521a4463a8c71179616c4220844b1a09084e35786130c2a00e422341ff864a1f2c0da8198819f1f2c0da8325033205a40198393019e2d740ff8555170507fe019839507262e341bf8b810e8a2ee45c586f3036a1f2c1a7832517922404481825b119e07fc142841107620f3419e8b8f046a1e943b341ff836a152c0198393170a2ee45c58395171a1bcc5e48903119e2a7c484882712023fa4329831d0e360dfc5c08745056a1f2c0298717069e0c940ff82130382040429f80a1170e13ac47b84ff0bb2109422c861b11f619b45a887670e6e1e945c741ff872a0e4c5c681ed03e225ac5c48b8f0e4e1e948aa83f11c31033e0b481b5177200cc1c9837f072a0d3c192828b03fe2ef45cf8b67077608947fa81ef10c220fc131806d09c6033c15841ff82d200cc1ca837f07262ee42a5880103fe15541a787f30e66016c4808baf1732096c7fa41ff900200cc1ca8393036a05a4192837f00a60d3c5b4897116be25bc5b582250f4a0e1c347869116ca3a5c0ff8100900300cc1ca839302d20c941bf87cb05160d3c4b5853f0e6e07b42aa880116d22d7c5a783bb044a3fd40378861107e098a400c71b063a016c1458b9916aa2e9c15a83bb044a01bc0708ed08fe71fcc5d08bb3175e2efc112880116c62f223f9cbab0de61e945d18bc911fa3fd20b4c03307260e440b48b5b0aaa2dca0ccc3c9054a10420b4c03307220e540b48beb0aaa016c62b4169977200cc1c8816917d22ee401983910aaa016c62a416980660e441bf816917b6016c2aa8c4082d31fcc37e85810f9600cc1c8837f069e0c943a2819902d22fb43d28a2f2086244c12d85fd156505a60da834f0a7e1cdc3648be317820a940708105077a0cfc5eb8863032a01bc40b816883331d1415a871b0dfa16040198391069e0c745e383bd067e217c4329063123606643d28bc917c225ac29f81ed0fea03842aa8c4e97c300cc1c8855518b12f2618e86530e692f1e2a5803307220e541a78bc717922f825e3c7cb00660e44192873700b615545e34be18aaa016c62c4bc98e8a1e945fc90428fe71f2c0da854b177200cc1c8837f072a0d3c5f08c5d18860c743a287f318be1e946038bc914e6049c6eb4bc997e6217a3f9c54b00660dfc1c88c43056a2ee462e871b0f960d3c192896b0a7e1cdc0f68c5b17920ef419f80e10fe5301e2a5803306fe0e446218bb918ba1bcc1ca819917f324645f9d0630e6528be5ed8a2f17811cde1e681b50b661e7417087e302011cce18e85550e661cdc37b86f30ca632b2559ca731566040c2cf82e097ab18641448436979b379470782311bf52ee6029871708fd2ede03c8a988fcb1f946f24b9d879a1e7205ccdc7017236425abcb9d1b66365c0918dcc935f36b4718812b1b21014e2a580528913402413e43f5a23e3432046d08b16a5014e1fa84890dda03142aa843b00a624544d78e09011a38ba4d7c91522790fd65ab84890dda0314019839307ea155421d82d500a60e546e389af1b96118c5d48ca90b0232e25abc0fb0dd926be6e98eed1b8d122601980530aaa1bb416a80c5087626bc37680c500660e4c1fa85550176014c1bf8395064a0aec0da85bd0b9e2edc5ab83cb05c210440fe84891a312d5e19d8b571b7236f43af8bd5032a2ee25abc12717722d5c0b08e630ebe399a5dbcdd319d2375c0fe875f05c2368c5ea8bb9020a32721fac5550dda031401980bb07ea0e4c1bf832505762edc07d8dcd17e634445e681fd867646a415889f5091a124c0fe4bcd887638c46d98bcd0b7a0b825e6c5bd1cae05845e684651cb12fce7258bbb811237325dbc5550dda031421d803305aa0fd402985f99cb638c42fc8de4973b2e748138d86973b04c40938d84973704ac6d445439ff208fc2a14b798f961b1a5b1c90104b605ca517c745067e42240cc49af92ce26bc5da491580660ffc192810101760fc41c9837f05762a64427915519d20224686484f860e0b6c3398fbc8fcb396c11c8dfa8ce70ac40c484db11e518ce0438dcc8a8708d46ec449b893643b224cc4990926009a24bd11b1b7d123e606822517f112263918727055a06fa224c489093216721fac0530b8e17141fa86c6881327ac51743f580660e541c981b50a961204192855502020dfc2ab85c50b720aec05d82d50a7e171c3f281a907e20b6424383f5060e10240df81ff2062120c2498b7887eb455439381bf1a3106a6156884e818f36dc5f98e5880a719cc01983950722123c02983ff0352) (ReplayFast.packedGroup 6 0x1b6c136878104da042c35d8113045e33ac15882ad021611dc089822f057a0aec2cd83a484db042c35d8113045e0af415d8ceb05620ab41d3826c85631bac36d82bf0576078400780390c25042e0ff810b19d6044c3d781fd847233ba085c1ff0f5e345c68481fd0d66042c089826d85f60be417782fd231e08ec67b41fd8d7e347c3d78113045e1bac36d82bb1a1209b43098cfb1cf207f468084d7202509b64978407097a129432d8113045e0bec17c82ef05fa0af415d82b10bd6463c033823b19ee1ddc1d383a51a1e1d6409081410ce2464446e8aaf0ac202040ae872d174a33620ffc66d00aa3422089c1ff0812111c136805505b60b843d78e1f04921b846aa84851126044c84584711f421122089c26d05c21ebc204833d090a07fc16d80551c3e092403486eb05f60be417e82bd0576107c02684d7120e404c340867d0d060e9c7e7849d08f2435c0898188890b0b84136805508121ebc35c8d5b05de1b6c41e82f90dce07fc3cd8d550dc20b6c70f8249088e0bec10f8d37041e2f9c5f68be90d221ea45eb82a517b90b86136848685b710241368485093611240ff82fb0dd618fc16d840904da015422387af1126091c6aa908b08e23e8216dc34f081209b422381ff0dd60bec177849b0c7e112426786bb08ee357c10f8d39041e189416d8be718560aac17044cf881209b402a833d088e0bec17787af1a6e000435c8d55043e356c69d820f0a4218946a98be7053e3b3224dc34f04da0cf403484090dce1b6c15e82bb083e135c76082a5053e311c1ad84770f5e1ae433f86870b261e1223bc6e70db61aec35e8782889309b402a84091a961aec6a7426d9a2e102419e8449053e3b04680840908920a7c19e849b147a00f417786db0d7a20f415481ff0dc2111c32d866d0dd611dc30a81bf10762a8c444873d08de4214136867488ef111c31284c30812112414f833d093628f400486bd0552196c88582b10bd6348c1f3845f1112223439e88c90fae11dc34987a50ca9126e684866d03fe1afc2e9892e8893111c224865b19f62a2c68b44499a2e07fc19e8449093610242238d0107ce21ac4448ceb0e7a0ac42f58e7c89371b8424c44498892342224cc46b0125112619e81ff0dc2111c33686eb0db611242f586150c2600e41c3916d0412345c68083e70c4a117c80c44818c8a279a224c409067a0bec17784d10576404c10f86db0d7a20f40ff86e11a2e13a40df433d83fa342420486bb0d7a11242408039090e0ac42f582ef0db620f417c86e703fe1e6c370844708120bec17e8cd91a2e348c19e916d05460ab48c78261186630dc3d48c34867b111c2658d2305f21b9c0ff879b08121b6c17d82ef05fa0a7c15482450f06463c67b82610ec20cf463e864917ed121e20484858d76346a240c4090d76346c68b84470cb62a2c67d444988121aec2248d1b1a6a0bec20482ef043e07fc37086db0d7a20f435d86eb0c2a111c2248d171076283467d444985f61024177821f0d761b6c37586150d7a20f40ff86e108de06fc68b42b180720ac41549074888f07fc68f4409888e102467944478ba2050a204c08719cd0ec62368092870f11a4049433d8cb61a5463d8c7911d61e9426c42e1857a0aec5fe835d18050b6e15e82bb12b60af415d835706d22fea158c039221909b62548cfa8427191c58d41ff83fe1acc358814283ff07fc1428143010e174467341ff99e607fc35a8d0883ff1bac37382fb05f2137c49780550cda1b1c0fe8fe509ba247c48b82730f3a01340b7863b0d52196402a84a51a2e344c6808ce308ce12ec2708e85113907f60408cd88287050c68440e98b6a0f64074879d0dca14ca0efc3c101b640b20e9c6331c1d05a647e8734827b382411a8df4819f077c0e9871705763c9c24d849900a503160cc86c90d821b1c26786a8817719f42f040538eae1eea019c1b5064a014c3e5803303b206a2019c03307260dfc19282bb0dda031405d82db0aaa07f41928033072a0e4c2a587cb0dda031410982d506fe014c34182b1027a033c0b48717086e0b8430c81b508220f2c17f86c90cfa06642ef81ff09021aa42e286c483ff031c329864904da2f3c08281fe85c31bb410981b505b60c94019839301760dfc15d83f10d7645544278a9885b700cc2a586ed018a0b5402982130d061c5c36f8386842706d41928101018a00cc1c98325036a0b5405d82db019e05a41bf82bb042607f42044213864a15540da87cb06060c1c109841085b70c940da87cb0332152c019839306fe0e5424082db0dd90ac63e581b50a9600cc1c9837f072a0c940cc86ed0562120416dcf450b7217141708bb6856300cc19e83f1036a0c9429f85550dda03141c9854b0f960b5405d80cf02d2014c1bf82bb04260c1c42782db0ce60ac41d884098fca41ac24b81271b4a08e46dc43b18d5e3bc4743879a85630b5424284130d762a62109c03307e214fc0628393064a06d42a587cb03320b5405d80530e2e0dfc4b591550e4e1b7c1098619090a3bc44e88fdd05610cf60da83250a7e155437680c500660e4c2a587cb03320b5405d80cf02d20dfc15d84110d920c0c17f83cb03fa0ec420883cb05fe2f340ff8127067a0a2c6e143b18176014c38b803307260dfc1ca82bb090e120422484090846177c2f18a9b03f10cf65f78105178507fe6d28da72322)) (q (ReplayFast.packedGroup 6 0x1a3420e84230c321c2438b841f0d5e18dc35d8471106925065188a2d0c9227623f9ca270cbe098431287f2906b287c4f78add14d62b6432481c31bd1209612484950906042c2ee868d083e108c35786370d760d3c142866d083a009400881c1122641744938471143e27bc56e8ad9048607c43248835104a468a493c41d083e0232492c9e90f56280a48dcb250f562ae248ac4411eb9244e0ff841d083e292415688fd88e2023447ccaa915ba1eac57048a7810235ca445cddf046e37d22dbc05d12c907fe20e8e3b1116107420f8e711cda07fc70c86bb08e216da0ffc1ff11f116de20f8f7d1116229c0ff842311fa1abc31b8ad90c4a16dc7c148fd8b6e3e02445c1ff1bae23f400c8913083a38ec336841f1115244e03e891f1b05205e249881691fb07fc70c88f9810e375a453c41f1c91224e38981e6911b006424585068b6f02246eb43618a7616da1a9c36106a60d5c519436194360d84560441586a60d4450941ff883a38ec45384a1111a224c70c85d1083a105400c848b083e39b472484b908e2249c0408d8300ea402448f816f1cce381473981ff1b79233e0408d82914f174472a48938ba2022c72a488d8ba2107420f8f7708ba3d82445ce491cda39cc73c8e70816f04a42538031016d21c6387861290cb261454483631581218611c90d48fb73fcc3ed87368a3f0bd428f484f9b6236540958e4a908f222c1a88369174109066f482411c4920fe5b6917d16e120ee258850908d610d240bc02302320e2c08f4801949241723bbc07f1c2516c676a8dfe826701fc70b412f8eee16c4099812f1b2d15c62b890d88fff116476243ef87de12cc21c463381a218cc88147f3898629a2170c32f05c11f965cd8e0e8faf02b439b47af86520ab436441978ce6065c5834785872a1f0c19082a51f951dde2d88d87026a373239ccd8d0262383a36dcdc1046a370a345ca570f56294a32ac7ab0f5230c22d8cdc50caa3882175c0e307b216cc0c4885b1e8a175a16fc0a906ce0b7c4259033100621c417580f08aff1bdc39a42a187920a8420843498dfe070c16490170eed0cf618980a90dfe0dd451042a78abe34bc2d3429d81ba32d2007c70919761c34644870b195e1c1c66386d50e721cec2ab8b4b067a3294007834f06e60d741ba8c59192e2ec41e38349081a0a9c5e98191183a0a740e382bc867b1c34644855716961c2c65780ad0e720acc3848cbb0e0e331c19e90391086212c3668fe9115215fa007c00f18e61c3464482b30e1232ec66386fd169602b418982df1086212c3668fe911521a2c2bfc53d16961bf45718ae719661c8427580dd10f2148c27e85b10982157c2d3857f1a5d1a2e7f4870d19120c4c15986d70dd6330429e8cb30e4223ec0ef843f03da18ea19ec29d03360cf42a48cae867b3abc64483130e0a0af465a87ff206609fc81c836506a2331c62c8c970e0e26944238c1d0d16071c65d429d81b603845a585451965003e7578c890e460f2419683d514121b6c36b870b0e1232bc0078c1d054207dc208830b043603dc0c880d703820af45a5400f997632bc66383c9191208240e387851bd2003c14e8fcb08220e5c19e85c9176216040588eca8f0b191482b8cc08ef7166c3e09066854f0ca4153840a8eef0a1c896447f8e1211fa09cd1170272204c43147678e420bb4459852482d704140b547439e1201ea39bc31322551cce05880ab12811bb66c88dc7024636b2375c71f03e6077a373c6f914491b9606d90cc8d2b2a4c82a80f08d270c841c8840a8cab04c40998d8e8a87150c70088f91bd518d632a863485c307dc1704687924a026455f46838ad61d2c2ce42058c7a29ec1028a3c86971e34263862506960f9a33fc7290e4e112a33ac2f505e20632339c0b105bd195632a8c4b0f4a312232ac7a90f4e31a231acc6d189a1eac6354633a2f203322f4c037096214542f443ef9f860fba316c65d047219d230ac5dd04962eb22f1c24b0581178622c8aa88bbf154c55445dd8ee21dec3dd45d98abe1d7c2c240b78122158427c8ea910f622047cf87fb1f6602da0b5c3bd0c5e05ac40b88628b6b12b421a45b18df61d0c2ee86d087b7157c1ed4595882e128c80045938946144e2af90008a0f0a7c7df44ff89561d7c8a48f3e89c713d431644d98e8a0cfa24bc4971b81026604c803502a20b5428380d2899f0ca40cc449b845609ea247c46f01a9121e115818880a3014431a844e890b128c4c584e088f3157c2558b270ebe402c47144778cba08ec4dc44498a2616521edc06307b5111e15983b71f4a0b6a204c7c50b2e3372203c31b0dee066c59a903704fd0f56196883c867b0b5401a912285fb1bdc27588e885c30f5487f42db8dfe0da416442bf89d602b427f42bd859a40dc65a42b18e1a4412136c4bf097a36020ffc563191507f640485631655044e0d680748217345c0fe81ff0562044c085822f05f60bbc1368d3085630ac40858113045e0bec177823504da34ca158c10b022608bc17d82ef1a7209b611082b083ff09b40ff8cee84db042c67941ff83fa07fc3568d1f04b233ac35b8d2305de1b6c41e82f90dce1e6c0858113045e0bec13d82bd0576088400782110d02123c5fa87a517ed07f6085811305f60be417782fd134233ca085c11302161aec13681fd1a3509b608586bb1a36042c35e86bb0dce) (ReplayFast.packedGroup 6 0x1b40b649a596661e9c59749a183fe1eac3d390a31665255e0ff8ac1157a1e948518ac6918301bc74547bf9f7e3f3222dc9610f5625221b2c8c112062a4a0ddc08d155102163ab90d90c29003e1b28423083e021400781bb0d121a044ab845b0f7e193c326899395b22a1c4f74957884610740128011083e2c9458d8a310c6e2a1c3508a0303ca294c0e282871e351efe0dd86810d12042c0428365092a120c21180250022007c245841f08b6193c3df87250e921dbc2ee8ea703d2255c4c5c69d0c6d255e20e898b14591efe3408689021607fc3df87a90e56264c4ff878509d22ddc362478586520094008878503d2255a4c9c423083e1c9c31d85dd107b0bcc7e347bf8846107c5968a8714151cae211841f15722a1c4f4445b8d02042c0ff8423083e2c5c39386370c761a742ee82f305fe2c8c20587a9156906ee007808503fe108c20e841f03761cac31b869d0d5a116c4d086510ca62c6a22dc41f08460d94042800f03761cac31b86ad0d42107434287bf14a628c41438f3b1e7a116c0758adc8f7f107c2118085001e06ec39586370d5a1a740ff841d0ca62682395c41d083e2c943298ad90c0713a423841bb801e02141b281ff083a006424581bb164a246c59489ff0f4a0ca459686c9035a01d42e887be8377108c20f81bb0c6d0a36211841f162e2a1c4fd41bb8846107c543869d1406281c3d28a0a801f0d9424a84830846107401280110046107c75786030c6e2a1c31d90570d3a3ac435681e705e60bfc504883d0d1a1c2c007828d0822102c2e4839701a61cac0dd89e113e6177c4b841bb883e107432881bb12bb11c4570472b8022008c069841d15e229d44c985df816236420ddc423083e18ec31b841d0ca206ec20e8a6b159626240e385811e490a364f48ab50ca2177a007ceaf002200940f381ff083a1cac0078b1f14ae0a3478d81c714fd003e0ff87a71646154c328800e8e57281c3d38a0a8c073abc0428a79083a0044011841f0aae15242a9895d01a22bd456c80ad08be3ae21b9c7250e921eea042c08513ce180c5d689a50e56244c510821306ca107420f84710d5a0a5c1b94913957a190455a472b810a180c4f38bad141a009400881e90c3e0e543db89b88c0728344f380850c3e0d940ff86890496180c395864104262c7c27487ab0d8a1edc55a460393ce28340ea824b0d1210743018913165e29f41b48e1a9227180c51389e7141a07541258689010a107420f8913163e29d41b48f491c3e154c22d8ad29227180c1b28a270d8a1a24042841d0032122c3218913144928be53582db861e0b6a512c1ff0aa628943d38ae88c07187c4f38a0d04960d9451386c50f6e07540e08085157a2ad432185db0c051ede51a895316ed180e1b2866d092a122c42686f10e16180c46986cd145e1edc51a86a8945f299c5548aad059a15644a44a278d5a26e2512cb1f0c862b82510ca310c8228a2445c49509161ebc19481990d51084e445821315a5222e321888a941b0d9410e89e7810a107420f89e70c8a192c56984710c8a192c2748ad293cf27ec321864113de154c50140858c3e0d940ff841d0032122c3428681010a25ac4a089e7140e280c3d28647141627bc27489130d89279e20e841f052a133c1b986ad08e120d60568eaa899f19243258adc810b26e43568a490d021a141b2841d0032122c41a841d0d46382420e80190916279c5188085052e01d455e81ad099d279e0ff841d083e191c4d0c4710fe5262e70d8e09047a377a489c6a3106b3efc3df47f395ba2b843d28ae889231a2c51f4373883a107c7a086251e750d9635d88350d02244c4c588350d021a1420f84230d5e18dc24881ff083a25ac3f9892513423d341a989e706ca286c3d58a3286cb108c210837315422b041b287a914fe283459b4373884610841b9836d0f4a299c5448ac7141b1c5c7af49e793ce28c24d0c941134219244f34925924a281a4f3cb2f06da2af24dcc41d083e38b43128e388fe71aec00c848b054a3efc49589270fe5268620e841f1e9218947a7498b906a1a0434286bb083e108c3578637083a0064245898b149e26e44d08fbf104926e60ff8a49055a246a4d0c41d083e27fc4b58b250ca625ba4b5c423083a0094008896a931707fc211841d004a004415182a5123625ae82e87090c3120d620f84230d5e18dc0ff892b106a2c5c4b582ab05521a244ff891b0ca2154c56c496b883e108c3578637125620d458b86bb083a2eb44b589a5164a19344b7c47115b125ae5168b17083a009400889ff03ca07146ef492b883a38d241ac6bb0d5e125424188350d1a0aa4446896b0fe6192c4fd48358d761244344892b106925ae20e841f0c8619144adc47113dd24ae20e80250022107c0f28471011a2694569888b8c822b7241ac41d106a28a44458e1a906b107420f86430c8219142388add14a227ba400c02500222002412cf711e620984748449183fe10744128d4709221abc6a44491883a107c69f87250e460c2439384930916008c3128b25165a1aec3d287a90f1a2ca455c8d4507fe0e141cd892b00021242412c41d0032122c35d86af104a20d41518fbf12b61fcc71a491b92362ca23f9c41d083e38b46fa8e390fe635ca4adc41f083a256c20e841f16a520d620e841f0d76023441a495b9c5a116c717483584921254241810b0bba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ad41f0836706aa3a7c5428a630b76216a384c12109261074011863b1f2e04640ed87090f62298c0588a908f630d545134709936202c44df468b88461084300863b0e4a05ca31dcb0101622a12300c423083a10846958b268b6f04f41288abd0b2e2be40078423083a108415d8389153a0d542db860112c202ac69587731d69180638982bb084610742108f6f19fa1dca1c4c7130e9e0e243c145b7883a2a741aa8e1b050310741cf82d505010d9609080110046034c1b2440795f2003c3c4813d02421074012801100461e044f88713163629f406980b106ca0e340f48a31074307247554365883a04842498023023a26ba1a8c0b11d750bae211841d13850afe211841d0e110a0623f8a3082e7042c3b9413d827a003c2e485c50d8e2a6c35f414f956a070421180250022107c53381e715a22a1c4248ab911a219042ed8600827b053c128800f083a0094008813d02e62b043c483a107460afc12881731582003c3c483a315f6286a09ec13d02e707fc007841d0c7504f60a7800f083a00940088173027a1e241d083a305020afe81281e88503003c3c483a307420d3c0ff841d0032122c23f8a3114261ea451b8f970f6240d44d5807b0e22283c5118407127206c44dc413d82e6053c12881ff0926008c59787a9166e0a0409e8365057e16dc122835102ae056c77a8965023e428c35a82ea8b6f281c20e82991c110afe0d882be86cb07045978423083e07540eb8a8714fe2c7c48d86f90c82176c1b28600827b07fc59787a9166e003c20e8251146616dc33b868b100204f420e841f0d6a23f2400c1ff04a2108c20f8a871236003c20e80190916428c03d882522c6191c47c467787ae1a8c319c2a31da516de0078423083a009400881e5138607822a6d0a3139d0a06007841d050211fc519428183fe2cbc3d48b370032122c2a682a90b6e0f5c35181f7214601d414045b783fe15341548b2f0f522cdc20e801909161a2c2db81a71f7e273c14888c08b6f0aa420e839d05223a2c03e8efc8a9b07fc59787a9166e003c1a8896503620e742a6868b1372273c1ec80e30b6606322a6c29f0a8b1a8c360439d8032122c03a8fbf0d46428a1a8c057140d0afe5518a0682e7053c0b98351057e15141ce91028a8b0afc53f854d109a003c33b8b1f083a0044011870b15fa15144b288010c6602b475f85f51d791516211841d083e15642a28a8715c22c3c59486431229153653f800f0cee2c7c50381c70aae20042a685b69003259420e801100462bf431988348cef108c20e8676857f003c211841d057e1c263848612857f070458f8eaf14fe1c0c2a48afd0aae2594166884b115214f415f8b0e86a30094008835110023abc0f446778e12186a1a8c1731466003c57d4173829e003c20e802500221e2438387810e9e0e841d1835103d205cc33b847f145119de1d083a3004a0044383835103d2107433b847f142519de1d083a3004a0044383835103d20d3c20e830f0e0622b457d8a1714a227645068f251e2a0b24255865d108619dc12d88e314e63ecc83d4afb883a11fa456c41d1c6d0d46211841d0c2505ce383800f0f021d240a78789074628dc012841d002238dc528905d1efd053e1a88999029e3abc4be414f86a226640a78251130a003c24a8483083a0044210848b00460b0c1878afb125a032c595899f0f121c1c1a785190f021ec44c689730e9e268c38280ad04fe0e944c08ebf1d763a64421822f0956158412d858b02e622fc32e88ac96570b0c1a88999029e09444c2800f03fe108c20e84210eb21e9c5bd89a3075238dc7af875f0e163aec056898c95f70d442ab899886a309444c281ff0032122c3d587a9133e268c81a8f9700f625e41a8896c937306740378d6886a310740378d72829f09444c281ff0926108c20e84210032122c0118b2b029e26643d489a30e4a40d47cb8749021601ec4bc811912da1dcc3dd81db0e2626044be835115f5053e128898516561c1c3918423083a004421080230b2e155c066898d125a17242e2814f0ee61eec158874f12fa26e44c04b2b83fe124c241899f0b3a1eac2a489988d2b02b434a4b279a521dca57dc06f1d19224e01280110e1e224a571c1c911fd2ace1ca8fb49547015c4b24a9b8032247c54c4a79828a051c206901d078e4192504cfbf153104f609e8e3685af036c15e4251801e094416b83ff0ba21b1a4ebc32b0d910b5e128841d001e0b5c704841d010e371a16bc41d1c6a38dc012801105560ab416b81e51efe275c514498b8b66216a4a0c41d10e21bb64d785c90dd921c600880230196152c069463b9c6e1d7c718447f9efe38da128c00f03fe107401280111c6e29e412882ab07f2276431d8eaf065a11fc504905d141a28cc3b08f1e8c77107412882ab001e0fe471a8a791462250431d8a37107b108c20f898a8c77003c53c8251055610741fc89d903fe108c3d28a331c6a193c4388a2884a3107471a800f15363f2c1968a790846107c41e863b083a09441fc89409537107400c848b1f7e3e9a53cc423083e2a1c3db82ad0d8129a65038ae1163e30ec53f42d78846107401280110826184c16b81e0801f003c49541138032122c0894a598e22146251ac423083e1a8452c4a27820a3b82512c41d1c1128368cb81c3038a29d22dbc5b715c1279e1e9907093730d440568eb482db) (ReplayFast.packedGroup 6 0x445413e859f02d909461ee8291092104f60ff88c107ba1eac20f83d9034e26844c585b301d240c43518a9d1616246c526849118de0ad41ab81f3027a258418c80dd0fea217c88b8103031b0e740c3413d83fe23042d983d901c60e740c64139827204840088023027a0944757913284a304f4050836f03fe1eac1ee84230842230441e891b0e3e14442a585351ebe25845858a9d0632068406e82b5076603c43fe825b205a13640f989cb09221a8c4d041d587b206ac61e417387b21da209ec12103fe1eac1ee849309060044011859d01a6033475788c115f220f42c0891b083e155429f88f91616110471f4139824207fc3d58493090604e40ea825103fe1eac09e81730a6a29f42a58b0b12c2068406e833c84a3167457c85811b2d075609c8eaf0a92003c20f855303aa11943ff41d586de29ac5658557061e44ac29e894d10962b3c0d08803053904e609c8eaf03fe1eac1ee800f027a05cc57c84f90156116c0ea87171636109c2aa88f883ab0c94460812107ba108c2108f5f1ede3bcc1d581d5048a249414c8e0e82e7107421081658e32146209ec12103fe0f742498483083a107c2ce85c90b8a152c2a3896111f206844b1413983fe04e42a48557026d04e63d583dd14fa02a4058845b0a962be209bc73314de02a44a8400f83fe1074007813d024204e41a8828106aa05cc1c48e37026e2cdc3af8ebb0a9218ea09bc00f027207fc0b98251057e04f4090835507120a043d38a7f163e0c3c1b3836512ca068405481651096204c3848103026d0d962ab813884a304f4090813902e60d541c4828104a2003c0ff841d1582299c71b875f1d7602a405889490aa22ab20b9c36502721c8c211842102e604e43838355027a04840078493083a008c3c1874f023a364470d81291b590d9609c870706aa04f4090800f092a120c20e848b0f121e044b989ae86ab0a0441a435182723abc09c813d0242004401183512266034a1a8c25106ca0d545338ac1027204f4090800f03fe108c20e842107122dec1d48f5f0e162ab42c0835086cb04e4383884886ab04f409080110502008c09c83550aa2034c24184930b3a2344384435586aa04f409081390502004401180cb0712003c20e83651c6d0e2624984830a9216721b2c13d06de107441289bc86ab04f409082810022008c0658251083a259453f81a101520d9c75a8e9f0752216c49485bb0e110a067578138829f2594570805d140d04e609e812104a2003c0ff8493083a008c0a7811d0502101c1cf8a9d056a0ecc1aa8365165e38dc41e875f12361c7c37680a1073a068c09c810513960f6485185b30cf6063c351845b01ae124418c81f3052218721b2c407027a053c1cf8a9d06aa0a0401181210926047420e83891f2e272c0828d2d06e60e343898364873f101c14085b7073e1a2c15d871306e516de20381ff0f560a04011813d0242124c0a7811d04a2003c41e891b1256190458f82eb1281101e1408023027a0484249814f023a094400781ff0846107420f8abd15121c6c15a84071582219471b883d0de61d6c3af891b122a26dc4ab83d901d216cc34786a315621e7424886d503e6184c55a89130bb623347ae8f6d11ae1474474440784a22af4140810b06e61c3c3898ab51002193c320872a873f0e7c41a4281804604f40908493029e047420e8407050220d44d7428184a20a042038a67157a07fc56387a5158204f409080110046165c06985de880f07fc1288281157a2b1c3d28ac1073e22b2140c1ff004604f40908493029e0474007841d0032230414087a9154a042c20385b70f62274c2dc85c50b921b1c35f891f030d16de211841d08421dcc85387271a8e2c8c3208b2c880f101c41a868a880f008c09e81210926053c08e841d073e26ba140c1ff1182008c09e81210926053c08e800f083a2a741aa810b07120e341b28281135d0d96090841d08420d941d0c71110e214621c6c13d0242108c20e80110842008c2db85970ee629f40698af9016234aa1c4c13d0242003c20e801100461e242db859714fa034c57c80b11d69053e09e8121001e07fc20e8011004626940a788c10e9e0e2485280d30d162be453e80b106ce101c3008eb4829f07fc12889a5027a0484007841d0022008c55e8ac70f4a2b043a78389214a299c0698aad0df2177c058878913e20d3c1c6814f156a0e8450d49a5827a048446889e6922b2a24090849309061074082833f1dc6218c2ce88130276064c47ec54b129123462498023023a262c08c48c1934a1eac3d48b36915b008c09e81210926003c1c4811d0ddb1074376439f801e0e2409e825103fe10744608789073e0b54456847f0f52286a460c0230242124c08e841d002223045448597019a23441cf82d508fe286a468c41d11a223f46e381251b5923f620e81ab136e04146d648d1883a386a460c2bb0e260dcc20e87a9154a0d5470d88ad85761c4c1b9841d073e0b5423f8a36900320d440048498e4a1d2408587ba906b04f40908870900304f4128800f083a10843458a67062a1be42ef8789069e2a4c48190330ce6296455645df84a204f420e85970bbe2ab2345c1ff083a10843d4868b0e22165c28c468b827a003c20e868b0f12200431d8825817204f4090849300461c2408e892910b5200620e8d908e1310744d7468b827a07fc20e868b0e12)) (q (ReplayFast.packedGroup 6 0x37a485a8a951d8e0a14061408580162b043c5810b092a124c2108329055a086c0e082d7018a10442078303078e021216bc191035a06d44e782d712c90bfe24a848b05e60bfc1aa82ad03ee104435485d10d890d5617980250032081c1528199067b044c166c5d11f990afe211841d083e2a1c503805b0c062b8214ec05b0fe5030e0058ac1016202b44cf8965036243da00dc553027a006c0618ae08037042c15e878b0036152414e8557027a29d42a985490022008c068854915e225640568ad3001e107c29e8b0500ba0a3422084651d89006e2a9801b059a042c15e878b0a920a742ab854914de0afc0e081c9038e288c4f982ab04390afe2a4853d15da004401180d1027a108c012841f057e27cc1568a8715ea190c2208de91d8a07a409b898d036643da166c5491595006e3a082bd0e3a006a14ec723092a124c00880230aae1c343dd8757078e0dfc58180cd0561006e007842709ea1bec09e810b0e4607fc20e80110046155c757853d129a29ac0688acf056602b427582cd003622ac36884fd0be217bc3b189b51bd2185475b401b8626003c21386cd100a006c3eb829d143e0d3c0c8818a859b0acc2fb85ed211a0b3215ec00b0337003c2a48aad027a154c55a84271551002e00781ff00161e2c3d388c10aa6152409e8ae115fa109c58f400b87ba07fc0058b3703362cbc15e8b1f067a190441e891a867b002c59b81ff03360f74597831b057a2c7c37a8355067a40ac480873486ab002c59b81ff03360f74597831b057a2c7c1aa88f90a762c3c27486f50e36428c7cd89cf15420edc15a80e10d9e07fc211841f03da0c5c31f8925123607cc36282a309210d56597800f03fe19342138afd16322404486902b1fd20cf485189cf1f362a841aa8535161d0d5638d80e1219a0d460ff8423083e07b431f891b03e6110424885250b3e445219ec68f0d461a74248891b03e6233215ec1ff07ba066c0058b37165e0c6c0f182bd124a016c47c431783e207bc48d8a3509210af60ff8423083e2a1c48d82bd03e619dc24842bd965e07fc47c8423083e2a1c48d8647062e0cf415e8afc867b191c37b8735120240ac7f4853f161e110431888fb0d1e153218bcb2f03fe23e4211841f150e246c323871b12ca0af457e857f121a156c20f85ad01d2216c4e786e515410af6211841d08421c547e88f5f0c321a1455081c103b20d4c47f8a7e83c7107420f8602833704f40058b1f001e154c57084270a922bf209cca7f163e00940088a0703ce1202061ceaf163e003c012801108a6109c57e870b109a079c534400b801604e4061800f0a9204f42a98a3502da14f41eb86a314c2428c3cf86d50e7e1d442cf8557109a066c14983b7057a27cc57a895115da078c54842bd884e27ec58b8959160a2a5c0f1c31703e2037422082b50ecd066e4f78acb15a625345678a8d15b20c5c0f886fd01ba1c8427582b50766078a005c1390186003c0058549057a066c2a9813d02d9066e007853d1316428c0b9873f0aae154c09e868f033627bc5658ad3159e2a3434e86fd09d60ad41d68ad883370cf4213819b13f50cf64f982bf80ba254215ec00f1492154c0b681730daa21320b6cae91646109c580413d857e04f2005c13901860f740078423083e154c005822f06da04f45d6854902da3abc5438557067a19bc71383a706a2109c15e8f7486a3290c4dd8ad914d6253438f81f3061e072406d8446867b2bc452589c5162e29d44ac83b50e3e07cc159830f2072036c7d2419b80ba25620b6c139001608bc061813d175a0db42a983dd001e107c2ab8eaf0a9205b43378e27074e066c2139083057b2c042de885a83370db457489ef148629ac41e83170692191456c416d95e227144ac89fb14ea066c06d81c3057904f6524896a801704e4061800f004a004400c80230aa604f44ba8989057e002c2138549131904f609c80c30aa604f40b642bf8d0a0afa0b6c27d0aae05b2149c9c5084e26fa13ec019091601ec52189b9137505b600c848b00f609f44dc816c827b04e4061855303620a4c09e893900b2287a149c553148609f602c893c827b04e40618553036204f44dd816d80b224c209ec1390186154c0d8813d12d20164574413d8aa606c4007853d027a05b415a835704fa255402c8ace84fb06442a9841f04fa25342e8908284fb03843908291076a0c641f2887310de1fd437581ef00b20676211841f132505b65468059128904f61c58ef4818707fc3d5801909162664460813d1396030c54e875114c201ec1ee849111820f4c3a88ef5069a05044dc40c3827a07fc46083dd0f560d5c0b6845b036206741f18317061e249453e80c3008a0b7458d8bad146219dc3378491044a3be20cec1ff06a20ad44e5833d033a28c414f80190916094603a827c833b07fc46091150b5a2c2c07083dd083e108c353891b04a20edc33b892503e20a4c3fa8873033a0f9219ec1b113960f7400c848b06790d460d889cb11820f7400c848b0d460cf6248807b137105b615a83dd03fe1eac4608251027a272c1db831901b605b43fa832585021a74351891b03e61242140c1ed03fe108c20f863f123607cc0f88491124a0f5c319425183fe108c20f871f0e42246c585869d0c7e16b417f879e82db07fc3d5813d1396036c0cd831906ae0edc460881510e60f9414282510d46) (ReplayFast.packedGroup 6 0x38477b80ab129101ee0ff807b03c623e203dc00b00f62ab455e81ff00362b1c00784230022114c2138ab5107a1c5c5ea891b038207740ec8647143624940218317147e42d41eb86a3050a1e7c2de86c480f7107421080c90b320592037c00b00f601bc04181b11292154c02c8aa8810701ec005806f0a922ab40078493090626142ce85810aae261455680110046107c4a480cd01563b0c2a985e080f701bc00d8493090615240d9859d00f60ffc19e407b8366008c00881b5019a124c0d6811904ca0ac44d1897d131a24b40ed80ad13020d746c7406f803603c4037807b07fe124c01181ad036606d408c892d12d20aac1528083127224f41af894480f703c403781ad07fe0fdc249802305560a9415681b302323f5c02b89e513b227741af897080df03c40ff807b0e36006c0058423083a0064563814f12920c7c09c8a89056a01bc4ab81a707b216cc0b9868f0d461a74357891f11a2063c36a84911236184c06b83bb03e62ad44288f2f20a501be005807b03fe053c4a4813915120ad418f801b158e03c4142871b136e036c1de806f05020ef415a909f10be015c4f482a90546286c1a98ff5092101be34786a30d3a124448d806f04cd04e600d800b02722b1a0a7c07b0016006c5638191035606c446889e7027503c600d800b067a2b1c07881398b82216a078c1ff00f6002c19e801b158e1c6c0c8841f15120ad43a280f112ae069c07481ab0d461a744328ab11292124448d80dd063e0eec0f987f505da217c48c880302d618ba078c00b067a2a2415a81ff00f61c6c0c889b7077a04ec0d88949063e036c09c835d06a6299c07887fd205a07b418b89e9064626b2078c0f101420b7402b89248273036c18f83bd0e8a07fc38d813910be2464317814f0ffa05ae078816b00b223e20b5c6f3001e114c2748d430ed619b436340f1863e03c20a7c0db077a0ad400d800b158e07fc81682810d461a7424886eb123504ee00589b715121d144c28865067e041442f8863102604ec2c08aad11fa04e61de82b50036002c56381ff064a427a042c10500de359a03dc01b00162af459983cd00f60c840428693081628c41bf8a9d018700645028a530d46122488a408580162af4042800b157a0ffc00d8b3313320aac1528a3114a63bd41af8a9c80f7002c55e8a7d00f60ffc042899906ea29f4012801105560ab45188a0303c2070c6ee4085835e25841568057140501ee0058abd00362ccc03d8a7c81070f34838407b835a06cc0da8113139626644b08375062602a4895884304b6136454e8fcd0b86216a00dc00b03fe006c04287a5157a020c09c807b036a044c4b080591f9a13a456e407b83fe1e9409c80c300f504e61568a0300ae258402d855515b9030e1e38a7d004a0044011840f08220e041c18329065628c44cc8a0303c22584065905a80f707fc3d28a7d0e821c7424984230032122c011841f153a0efc061840f02720e5c4cc811d029e280c1948a87111606642088b2514a60f2c34889cb00f6041476d8edf04ae39fa0a7c51f06ba1bfc159831102d6294c0f7814f08220f2c4e5833f020a217c6d182cb0fea064c33980e112c22be429c8b0a829f0acc178832b12c202a4895884303be053c816416b86220d7415983c9146a0664592832b03e22584054912b1086096c816833f029f03744e58b0b0b5e062209cc1ff0f4a2a74061851f14fa0d741df86ff05661d0438e8421083e28c40a78a53079228d40cc8b2505e60c34194832b027209ec501896110861a3c0f885fd0f2a40b42cf80dd0a662c2a0a7c1ff0f4a28c454e80c314fa0d741df86ff0e82124c2118023083e3fd4112885f10ba0b2c490813908220f2c4e5811f029e2a1c4458b250d223bec3ca81611db5053e5188a7d004a004450181e1050e1c0209cc30d06520b240e18a02818729f4012801105560a941568a3103c2294c50181c3044a3762041c01b001607fc04287a5157a1e2c08580250022030c0678a9d01060e4c58183c500a60aac156871714622eb40f285be81070c840618199019e07fc3d28a9d14a6124c0118999023a04e41c88a31044a00642458fbf0106171483541399332103c155835f1461033e19083c706fe1032061c1ff0f4a124c0118191035a06d40d989cb023225844cc80db01862a741e3837f1fad030e3a08363067e04140b588630b42204c585813b0b0214d457c40858036002c24984830022008c5608b2f010a030c57e80cf0aaa259418f8139032206b40d989cf023216744cf80cd01b602ac13280f1069e0dfc3fe8aa104b61d1c19f413980162b0404283210332033c274801909162822067c0c315fa002c5608085064207fc00d878b0216003c211841d003e006401187f3084e2c7c38b8053160604e40da8033081a0c2430c837f019d04e60088023019a01140a740c38f1607fc00d85470fe6152c02c896480a712542498303078e014a042c01b165e07fc3c58423083e04e45438b29010a2bf42a387f30c8e002c56082ad065229fc37c83150566030c0f682208273021457e801b03fe1e2c2a3829d140d030e38e854b0a6a1cd44b28b0f12020374220902b205a1e3c3184085857e29fc0058ac10f16030c17f808481870afc5948a7f00362cbc20e8a07027219240f880c30382070c20986851465030e53f83150df21cd44819033140e))) (q (q (ReplayFast.packedGroup 6 0xa14211841d083e1acc35c8cc90c26104c59486f10382035e324872e80df010c00e841d004a004435c829f05d60784209404380162b04152800b1582006c59b83cd0e4a0074503831d0e360a14211841d004a006452b806f03de3e6c3cd8aa10daa0ad41dd8619055620f40e08ec7040e2ca48aa864901ae1f7c8d1401d803a295c0d5800b15820aac5038b1f0c9e1bd451981c5008506ae503841d083e016c57086bd08e10076503801d03e228d4594401d963e281c32781ab0f4600744848827050a468c0e2829f146506ae00582a5158106a61eb8f92834f1ee41ce41958dee13f20c9c4ab0bb1063e3828672831b12ac23b418988be232a0b9c4ab1e7d05ae1b68c7e82d30e8c3bd41658f8a328a09dc04b0429014626a805082730f343d940538eb2014a08fc067191503c67cf822681d3129c83940178096005a001c1910005033e255915a80df014c03740c9810235fa03dca0700b62b82037c41d083e1ad4046895c80a7014c2aa805309d201ec037801b004a004401180c901e225a409c840f01d228dc08f83c7019e0e0c2088a851346032c19480a90326282c0f08e9c823f006c037807b019203c44b4805309d204e4074840f069e0574007849300462a9408f83bd20f2268c1c98a8502ca0f2409d913c82cb28dc4b48a5d044a1f6c2a380ad160103a6207815d21ee0e0440b89a320f22a92064c05309d201bc074816500a613a403d806f0036003c4b489d302720f2c207841102d219d42d78b1301ba2de400d807b00de10441908a85081e0d3c0648b33063e04ec4d1819f0dcd05a689e817f22fe175a0b2c05309d201ec037801b001e004401180f113a60f2c09c851f0822062489e813b0642268c06585b916ad04ee00d807b00de10441948a0b05e60324599849509060094008841f16062a1487b8a3703c2070c3468a771bd2192459641398032122c1528a0881e3014c274806f01d30e7454c40c5848a3892029c0c900f601bc00d800f03fe1254211841f021603a419482ad0f5e2a1c150841116661fcc5968a5d07960f1c029871b0de6191c0f989d3154a03140b68719150a0c542788164818b0ab419481a90c1a0312074c0c900f601bc09d80e9107a05a450189ef13fe04e432386f30e360f3420e84210d92147c20780f1061a0cac190834f13ba24d44f081f305661cd4480890303be40cc4d3873704fe16cc0b980a1015227cc0c486d512e2052428c4169907a016c56e8ad90de6133c1ce8a99107a2b640f8841d02d20a1435d90b50382104a0b4c6c90656053a078c6c905e61a8c1ce89f881d304ec064807b00de006c0ff8b330fe6282c379831d0ca603a454280f114ba0a940cc840f06560d3c4b487352082240c51b9033072e1cdc05489a281e3006c09d81ff01921fcc50580e9150a2ccc329831d0de601ec03781ef01e20cac0b48411081a0aac1a78349146d05a618e871b07960f1c4e98aa50a7e2c4c5e480e1219a2432074c01b021601ec03784950926033c38b87570f760c2401980e88277032400d800f03fe04ec0b687f300bb282c02e81658a9625a209dc07b00de04ec195814f13de016449a414f80ae016c4a6413b8d9204e61ce8a990d6a16f489440c980f601bc00d800f0a9204f42a9816d073a032454c4103941a27ec4f081c913b103c650580e980ba25a2064c3d50daa16f43de408383de07c4527407b857a002c03d8a670dfe0acc00d8ac703fe108420f8abd062a020c42d8a8906ba032455880e90a6614fc4db853506022524556879f206209fc351891b10861bac24840c983fe002c037801b158e01ec53386ff157a0c54041885b15120d7406488f90e8a03c409c895703aa1a8c34e81030922246c1dd864702d218ba09cc0f100162af40ff806f00362b1c03d8a670dfe0c54041885b15120d7406488f9136e152c556883d1236110432388fb0d961cd2078c1ff001601bc00d8ac700f6299c37f8abd062a020c42d8a8906ba032447c80db80b22522064c4e90a76175c558857b0aaa151c4a48aad015a09fc27e88a91095020e00581ff157a01ec53383150dfe0acc00d8ac70b3e16b42d98ab1136e03840648a890e8a0d74041894901b623e409c887901e104e60058abd062a22bc819827f01e3151c55640db80162af4159831501922a24070871b03fe036c45a88b3219a242c18b8a930c8e1caa06dc00b157a038438d801b158e003c292844108ae2ae4278869d06a10326070800b157a1c6c0ff801b158e108c21087511ebe3e6c530868f0d3a124448d83c103e621441768f2f1166414c43c8ab50e2a2ab2041c00b00362b1c0ff8abd0b5a2ac42d989b701c2167c03d8a67062a1c6c159854b155a21e441188af116a0bf4866883d0c46246a03dc01b00162b1c392842308420aec7578abd0de601ec4c280830f763d7c39f8a8910ca032455880db0b3e16cc4db813b067e03840c9885f129222c42a588791559036e005801b158e01bc7578abd0de601ec46880db031a26da06dc4210846006c0058ac701063d7c7578abd0de601ec4c2815d032a04ea064c4210846006c0058ac701063d7c7578abd0de601ec4c2841f01d214fc4db813b03262522041c00b00de3abc55e86f303fe01ec4c2801b158e003c24984830daa1c6438b8173155a167455a89b70b02109c47c84e90a76175c558859f0aaa) (ReplayFast.packedGroup 6 0x2952041c01f0046124c00582ab054a21b408e801b084610844c68a911446291c1af822507fe33c43b9906a803f002c249801100460e6c0d980b10086042c2cd81650106007c0ab8b03215a0344204874f20ca1aec2eb817f153102c60d9800b073601be3e1840e803f0e6c24a84930906108c00f848b06060f1c1e5876f20c9010e3e1800a80670dcc580401b89ea002c249801100461f1400d839b0366166c041815713b629e200dc4f500160044011801b128601bc06683010065006e008801b09ea002c01180d30086035c07180b10185038e3e2818b0b92419a06bc00b0f8a06d45474043802213d401180d300161f1400d82090926108c0128421069e0e141cc811d03c202c40618557036a010c5ab810b19da1dca021c01b001602c4061832b004a082400881e10032122c011897d130225d44cc819905660c4414a871b15a23efc4bc815f1086010c1dd8225205a20e44b6826302c63ba2061c01109ea008c06980c300ae24b2061c209004a00440f081371b1102c6104802500220784211841d02061c3c340861a8107002c1cd81b30b36056a037c9430f8a00440118b03156606d406640539bda08dc701401b80a6006c3d1800b0846107c54382ad14a201bc59280830272038c59986c10d1228c43c28a530d220a2c70b4083801629441568423083e2a1c085832909ea004424580230f6e222c1ca839b070a0e641f98a7d1332034c54e8a310162030c5bb8ce103ee39ec50e406f8016014c211841f150e042c00d87a300de0dcc041888b16ee044c50e40838016006c029806f055a0ca43d184f5004a0044071808301ae0e541cc830703d20862071c6810d81035e00d805300de1e8c27a80d701070ab419487a3004a0044011840b01c60c0404181e9006641241e280cc8107411c005406f80160ab43d1802500221b4c387871300de020c06b80e3208e07a2071c2ad0f460ca449940d7855a042c00585dd0d81020e1568423083e2a1c085832909161edc4458b7707e607dc06b406f80161c4c38786d314a20ab4211841f150e042c01280110272254c81a868f069e0e6c1cc85dd03d2150c5168a13141e25d45148a21062a07cc0c7893b1199014e00d87a300de003c005841d09d227bc21385c5204a27ea021c3cb01c6061200ec00f027a154c4fd842713dd006e00587c303fd002e041801d0016010c02981c90036281c147854514ad020e0e4801b083a107c04181c500de11c40468299051e2aa452187c9146a133c56c41c58106072410880830036107c21186b10c6e27fc3e384e91406191c4f740838036108c20f81c5038e27fc04186b10c6d020e51a8082838f007400d81c90016071450387a30842107c3e387cb0f72280c4f48a0b0de60a4418d874107721cc44ee89010bfa1e4c81d859f0d1e3ea429989f70b9e44f4045871f083a107c7ac8d410c56147447b41c583920a643e585cf0377107420f84710375002e0e4801b083a107c00586b700de11c404682990f962aa2005c66d00360074029800b0086281c1e68295051e28cc52b86930d0a28d453f8b1f16520c440e387030c8a176c2ff88d30d9a0b241a78057038a0cac4b241c9803607240ea86b700a6281c02d84e915c1075620e841f124e0754029895c83ab072400e8927083a107c3558471083e384c705841f084618dc56c86251c2d07260e4801b003a002c02183cd0e4a014c503810b004a0064360883d00ae1a8c103896501ee275a0e4c5cf003a44f400e8a24838b1f7402141c389be3f320d7c1b51f55069637c81a483530f1c1a340d79cf609e2041c48b00323efc041401b83c6035c570841f083a0234211841f150e173c2e885bd0036002c4459129166d035e02985cf01ad067617a819c834b0c5481e9118833b0c1411040d7883e1074238801d01ae0bdc0d440d78216035c0d78209003a00642458927033a2aa40e1868f0d221b0c521866d03ee06941708250834b25340d48845034a0c641918add14d61bcc1b481fa8387035c0d7801d124e2aa41dc80530f4640ec4909033043a06a40e08323145d06be00e8329035106ae109828d15b2193459241a98032122c11081f70f7d035e041801d0032122c7df81f701d606a420e841f011a2ba2041c01d1f9901ee24d8fbe803b0074156800b0d721af43d182a9091600641518fbf050a107420f807b038211c40468a99143e2aa4570819106da0b9c4398875059620dc16d8a6b05d62b4c337824280f70074156800b0d721af4154841d0826107420f8471011a287c569896708fd002e00580531581010e029801b166d007600e805300861af4037c41d083e02344ad4043803a014c35c841d00de0704209801d00a6107c35e808d08e22b4c021841d083e11c4209808d176a2b4a037c06f003a014c20e841f0d721af403d82eb1d8e091444685c701060b1c4a540839afe0204728407b80f6107c211801d00a61acc31b806f0f460a14012801103ca0a7c04181ab162e2c6c37980d68357107c211801d00a61acc31b806f004a00440f2829f010601ec35e8285083a1bec021808d08e242d456e407b803a1f1c029406f803a014c211841d083e37a402186b30d721af431b8413162e192c2388ad2808719143288423083a107c35986bd0c6e25ba00ec01d165e281c03d855915450076503801d008601bc52b81ef0f46)) (q (ReplayFast.packedGroup 6 0x2f41fe8439087a153c8b340c389661abc0ea827709ba03ac12680c31fae06a470f821d035638340d681b117b506a635781dd03aa09dc25984dd01d6030c7eb86af049a087404581a91bb637c46d4823706722f6a061c13f0186007a082c3df053503ae35781d5028603ac6f18e1f035601041268143043a137433080691422106470681a71b2a37e468689d5058a04145ec81db1b6103ae07581dd8116381a075c1bb049a087426e866100d228442ae84190082022c0148cf51bb62f946f882c501d608dc6d48bd903b715d417287131dad07563578fcc83a3117c72741c99b6238bc7258457230e161a0e3c4a30ec6260c27041c5811200ca0ddc08b1b1906d61fe80ff22cd06ce25a856d0195041601781b9067208dc0758091020906c64c78db0803f05bc00f40cd82962732060c57900b902f6035857500b9005e8bb8016812b06f401a8069002e45640f380cd017a030404a41af806a03442858094835b08cc11e8f168357082c7a3820f1e3906a61058be4834f1ab46f182311bf105a607d8168833703ec85c40d381a61d0a0ccc773075d065e1228da0832b12d44f1418b8a2e3d42005c51500161a1a0c3c24b22e1061606a85470a5d05b66b68fe51bf905a6287913a80430b540a59087001a008427a84290bc505962b0913882c7174c739411b82820d0c08d415f8942128c7184157a0fa22220a7c663224d04f60938561019d04e62508aee826f181421a4125894a128c72d411d82961de2089c66700b904163ea847d21c1040e017900281d704a4048806503720ce43e8880b154d02568a2809480472dec7b5401d80ce007401140e389ea064a06ec12512bd036e0328fe681af1184756400b80161a0a069c00b0401033600581f88197002c66b40c38016239a058c00b16110216005874a8107002c0e8405d80161272013c00b004d010e11b8ada800b001486340338066010c6df8dc10c423742021c04309be272454c8b61123e002400a827309ba01e403b806919d200cc6e484b908ba10644978dc100ba3734258891d00de142484e860913d6413c333853b09e501be25884dd00d2112421b405d8cba019c67484a5125e164c6e78f4b02fe085c6d190c71b8a09148b440438066372425c845d1b8e12947918dd08067137c4e48a991ba61abc5b040258ad2141485e4023837208e432e8fc921f9007e09f833a803b0adc15c87cc803712d480a877f2191006619d8ae50aee06a2008c4cd095a11a422688690895003e23690b08017020c085804303fe006c0058011001e154c2a3855515f21ea45808f97206a069c1b989bf148e1c3c38989b915e229bc2e081b710b61e640b48a910d3a288c20a801f15c5003e0088019001e004420e841f003a0234565401d8216002c388854b06e6007402c8083008602c40ff401d8106010c06681fe801f0044041804303fe003c3d4801915ba2be42a5805912c1006600585490aae29440a789f2801f0044085800b001e15243838032801f01bc2e285d10b7a007401180830086003c005841d0842006424582a30d761ad47df87890f3205b452e87110a3242944dc87e3030e274a011c423083e2a1c1048043001610840ce899b035614cc80f8b1315d22cb42208f43010e3c2a00ec06f0022042c005801d06e61c44389889313e62bc45378c3b15950076021800f02da017457440118022174403784e909ea020c021800f001600740b68f97206a069c13e8427052626e4525401d8086003c274808303fe002c3d480230aae0072008c4f50106010c00781ff01d602142ab806f002205b43d4802395ba109c58d401181d6002c04285570106042c01280110032008c7cb903506e61bc4389892715ba26ec521827d14d60c6c1db82910362261c056c367032d02160758083008607fc042853d019602b406180cd92c21ea44b440ad89ea020c021800f03fe02b40b684270f522b72065c0430016108420f874909f5030e041810b008607fc005870f06e60164058cadd0f522ba2037c00b0e1e01ba056c41d083e0234569408581d613d4021800b0ab60076528814f0039020e021800f0036002c0cd8abd0106021437887110e1e1c4c5568ab514ce109c18a8aa909d214ec2aa87351562252448180dd015a2a7c4118695032a167c0c8857b0bad0216042801b09d206ea042c01b00de2ad4021800f1552109c556854b01b5020e00d80430336002c211841d01061c3c4784083957a244c55a864f0e5501be0058423132d010e3e0800a803f2be457a864115e1006e021801b0032122c11580830599006e00d808300de002a00dc04307960f1c00c848b04560be41818083003e006c0058423083a10841ca83990ee60e8404240438106007c00584930846108401180d3070a0e6408e80c30086104417b82ef019a02c43b98b5712e9030e00580d3070a0e54041801f0036100406140858046124c08e898d137e2a445118085020a291c6d48a1d052a27ca061c0230926047400881af035a030c065898d137e2a4409b8ade81a7020c00f801b0016124c01187c5081e102c0d681130642033408c80c31f9a26342e58264819b004401189fc81871c4420e80110842008c0d7859701961462058c399072a0bdc19485dd1d8e150a041c00b0f86042c00f800b083a0094008842105560ab404185970e22146443883950f0e) (ReplayFast.packedGroup 6 0x1dc875827b04fa04746f386211bf9047603284671a0e227c45c880902ca2cc413f811d1be509fe2338d07113a128c32e86210eda378208eccf11b1603cc08e427d9b4a18846d3427b821609e448b816f123e00f4004801521d637a4066ce431b6e37fc68c84190972001461c8fff1c4a03346cd427989be001c7348467122e05bc0ae891f002a09dc03b90eb09be001c7228db91a3a12e407b82790d6639c213cc1b101e2227c7138809023a2cc46ce421981020862121c4d30cfe004a10cc08d04f2035c6be84df000e35fc23384a30b82090c6bd855f1a0e227c13d8d750832086213dc4df000e35fc233846b04f63fac3108d6c84f735ec683889f0e7a22e426f80071afe128c01c8d6d0cba1acc467875f0326127c33840b78ebe02da13cc4df1531096e26b804d0a6214b4065400584760012128cfed04e64252046c08d114e02246e382170946157c12d8e2d08ba09443e942678fee0f9a12dc0891b8e37d432f825b0ba638ea046ce39114e02246e3808d1be9085e2e08e32811b019c25184df000e43ac7f28e371c5a38cc046865d083212e428941ab848e135c02680e71d1e3b04201821701f20b4c53683350356024a131d0c122223b0212dd0bb009a135c8738e3284b31d5402e42578ae61d32106c20d0bea00bc58687eb1ef5094644f8b211be909362b08db484971b1c00386c4848712fc25d8d7a847b0fac1d442338cb61652113c3fd07e60c2a04fc44d21ca027a0dac2d9036908967e0887a84373f046f842199f7235b210ac4191f710306218865701822352109c14b1209082e2558e4a83a30e940e8414d8bd60532103c46b1d8220ec53680928403238443f8a6483ff022c70b41fb9d8207120fcc5490aa610d2029c0531c5107ce0448dd48273135c026878d0976227409c8699112a095430f89112102114209fc067098e197c12c9141145504e626b804d098e1e34451889d0d32232444a861f1456114423e8138803304fc00c81b681af02046c040c388c2030c06b415fa30e057c71741a983523f5c035805c8207019c08140058956001200cc13f003106860d081f283e312840f8411f8986047a0b2c4ab02c9035e25080d683df0bec0f741a789ae069a0a7c607029d004e00984ec83e70c4c16f41f188ca3c8a08fc419023d07be18288f283db132c3f7405580aa3dcc2648e9283d315540db41e781d238f20e4c2f7060e0882095ce3f1b2604ac6d740078d5e072400381e381d638f20efceaf07aa05aa0eec69d089d076e2b7857080a3135402881d58cfe013a08cc16f0231013e0278fbb061507461ad8e1e836706cc70f41c98d5e07247e6409f813e009a0e4c04d09aa3efc35081a68377211c5c88b9506ae2e4a0dac511001906ce72581351b2905ae0d98c4702d6321c1ac8c8e83670f746418c46835b119475441ab8a8211420d4c755068d069e02680930a7611420d2c20b1e01061e09a803082873b0435084988273146c2d1412d8296454a082c13522e9004e47a846b0012004c1f740f18ac204b40e340eb8116382a074c0811ae9032e2438074816f1acc6c14055897612fc74a4007800e1abc8594007887e1984003805503aa137413b80770d5e050c1fa8e7b016e12d40d986ab1fee032c04684710ad615a41a690d9030e387c7068e4f1b623954108898f07be30141948c8c816f075426e80070d5e050c03b827707ea39ec17a805503a23834727821101d202dc12583fd059e03ac0d48d9481d738bc01680411c963aa40e4888522ce09d48af40b780aa001c0748e2f087e11c472781d50d5e38341088df91c96074426e814300ee09dc1fa8e7b05ea070470f8233016e02841698a411b623f5c4c7812d01e230146408867108a0dec0d28c94816f387c1088e4b09ba365475480b7110636c4420816f00f209542e981051ca901562e4800703aa1abc26e866d00aa01dc13b83f51cf60bd425c843f01d202340af80eb034e092c1fe82cf027206ec0d4c14b22f6290456141a78d5e1374336805500ee09dc73d82f5097207740d38a410d56022c7078e19071e36a42b081c6834f1abc075815f097206ec09cc08b21a2383a075c08b1c1103a60c2800681871f84540403189f200c407440a98abe04d42424007832210fc33681d509ba09dc03b86af000e030c1a7821d011a11c40a183f51cf60c341fe80a90356303c706829705222f7c5f886850d121a8c60a8c1b183a1bec0fd40a981161abc06181d509ba09dc03b8007043a050c1fa8e7b015206ec0da8e0901d6376a054c3fd029603cc05441098a920cd2075c02f083236a46f88e1300ca02440dc87d90271030e00386af087e11c4046821d049a030c70f81ab17be06b470640c3811609340ee821d1bb62f946f8823717bd001e35781d500ee09dc26e80c3000e052c10e814307ea39ec07983fd01530b4419a85490019001e0ea80c309ba19840348a110aba12cc357807704ee106410e8143035206ac6868e7b01d60ff47068d951b6237e46f181d1034e01940488041005206e43ea87cd000e3e8c40f87e7101a17ac0e5805f058602a40768109066a057403a80090aa610e20d4c6af037606a404584b90832117402080291b52376c6f88065012206e43e6889d0b92383c0d8c4a309c106a635780c30286075403b827709ba198488f80eb82de01d400484b31cf6)))) (q (q (q (ReplayFast.packedGroup 6 0x21ec05a4125a176374208ecdcd2176430472b91511b6503ae0098463082e137c0408fd501ae24fc32d85c11af61d740338d6c813f01942b08232801712c400540138026027c26f85c92165004e04f80131c1d013e32f804e813f027c00980eb024a43ac08e41478a2a12c42b681470bd2159a092cbbb020f137c0038e5b024a43ac48b8fe51c7e05bc72b8419097211746d98dfb00ca158c32e9000820b3e7c4148106813f004c04f8104828714d485841059c62172427b409f8026050c04f8104823b17240e24105838a172426f8e3f1cba396400081050b82395c6fd85210d72397a082c45d024a099a04fc1430026081c04f8e5b1776047423581050125047685d8bba813f135c026806909be39740018dcd21823b046fd81591bca00e4235811d013d05663108e58826f137c09b4143802603aa09bc5c9153103ae26f8a990b9224fa064ce9b04ba1dd41d5408d89b62042009c013011a032426f80eb0832117485984df000e38546f880670cba17043ae8e108193023400981ff09be078c22e84a304ce384a046c08d00263822046c013011a050c064412d8af61f946c640c9a23a032426f866d0d85047601b846b0a1e024c536843a8193430470a804d2012135c026904500d215ec085846b012642c429480bd142215e446a8fbe817b12cc3328e81026d023600981c2803f05bc7648ad7003d013e1308a2a80331e041a183a48027023400c8013017a12f434784df0216013c23587910126187c064811d025a19b40018b751b9e09542af90f1148a452a096c11d08d642c4049868f01123b046e98535030904ae3a98258823b11ac858851b0126187c3c8868f0af64304760890704aa0574082812b229623ac4778809118a04746cc8b311b6904ae483815d218212f40d441059d82430426b806911aa080c08240c988d6024c34784df006e143c772843b019229b45ba40c981ce03fc096404f897a1a3c0448ec104aa11ac3c880930c3e013c6e28dc11b9e197c2af90f11186231c41588c90886452c6df80d51ba5013e23590b10a36024c26b8ec104d601341159045009e1e44483815d0af6430420180c91fae09940ac812b0ba614d40c28789035206ec3b288a500c106a67318db906e236720c2c4b314da10d2095ce231b1e0dc46d541058af2284203bc4b30c1601da07cc3470ea606a2064c46b006e143c579843a8027137c54c80130cda020406485d31b05032634784df0f461afa009c0bd0216004c1e840c1896611ac121401388d61a3c033865f019212cc06a808119b635ac6be8013041e119c6bd875d13da1ae47e98d830f3e1e3457340bd89be02f40608003006603e408285c101e6117420c865b00ce1d747308e2307ce0b8c0c6410589be000c0198e431c3a119c08285c11c810416683889f0e7a06346fb40f9817a137c08580c1000600cc32d80f9083212f425185c1020a03dc0958e611b6a0f9c06d88888257117420c84a30eba099c0328db6820b170422e84190946019c3ae8e611a2a047c074824c81f3137c08580bd0182000c0198e4308ce34142e080e91c82341c44f88b91bee36bc032857b04fe05a409581730ba6392207bccf101d30ffc0b791671f7a03dc8148015126d030606084df0002170407480f388ba128c1338dfe81d3117420c80e908ba128c13340e98cbe019c3ae8e6081c3117425182671cd1030672281c51c86119c2e080c11c3a37dc7208d07113e22e444e855f097a128c55b8daf0d7239240e381050242237c6c940c18b8237dc12483ff1c863904683889d112a228c464855f1a0633fc25e84a30cbe3e3c20d86b91c9234943c68a2b0c4e09a42d3825504be0384291815d055e22d47de8859061a061410f40bd894603a422e808104ce35f203bcecf017900660468219003207cc046821904e607ec00cc10b00ee00640a790bb01ce399425d890702ba3b0413590c12176135c02680690af6380c6dd80f3000a367c71480f905a2052c006853521620304228414f80e6053c723416580ce1d720a7c45d0832380c08cc0670cba1d7200cc01921763994483815d218239bc6dd80f31dca367a079c4bb06e2146c054c46b21610066723845d0972006401c8d211cde12cc297860f048e0de427a82231b3e1704740850d0a02053c732868d0dde02a43b88e2880330064039c5c11cc9006600c84bb1c8e11747378dbb1c0601cc71480f1042901ce6f681b9005612ec020845d0832128c039815d01e6227c27040f380ca20243e78b31011e084c6cf407387fe37b40dc802b1a42010422e841909463ef4039826f1bde367c04881030bf501ce12483ff00ca0abc2c68d07036e227c0a587cf0122367a00cce471cde11740b78fbd1a42157c25d81651c5201cc13780191b3e04d40e38162803303cc00c40739a420594714816f0abe12ec03c8073091a005408c8121038e085635c8e7282cb05bc7de83ff0492459c2c690e9055d047625d89de80ef042c87589171fca05bc13c811d018a119c03b8e411a2a37f46da84b91fda00141228e2280ef245c0b790eb094612ec2af8d07113e227445c873d00ee091412881651be6085470e42519b4e06346d54077922e05bc03b90eb09ba3f841288d0519ca196474240c5922e05bc8758e431b6e37fc68c84b9000a03147f6411d821609e448b816f02ba247c00a8fe504ee) (ReplayFast.packedGroup 6 0x5348074099800e04a47f7823f01e21acc2af81ff041a314c07584ab008e131420c8063020e1d7c08c865d1f723f04053900f0fd2222445b845302e62b2406280ab015e02640fd40a78ebe157c2558047098a1064031865d1f82403c45b84f502e6029c0578af701b621dc2f581fa847f083411ac5c901e508ce32687ac844b033c23e818a80ab01b426280548447197408c4207840e04a210dc417094e2b3210ad13f1c29083603e8215024907ee1ed81fa83ff06c410681ff02d9083635a80d703ff08340ff86b5013d083609481ff841a16f40ff421988b2390a10ac07f0d6a370a106c1ff0417170436e420794ca03120ffc2071f8a1ad40ff420783fe081c10586b500fe157c26484a9082e384c532821b10f5082e03f86b51c1d070e03e81c283ff03c410384c90952105c0628a6510f603cc2af81fe840f1714101c07d0b9204920ffcfc1023107ee46e818a83c319740f041f58db24592012c91d004a1bba0f9c5f5041e08e45cb41f18d62375a0f7ccc3197e192460d41e78ebe375a0c5c75f0ce101ae035856d00b9006e2b6806b00ba062c00d41e3846a08320f0c23b0ec219e20e8c5f5038f08e44bd41c58af6004c09441c380fe370a0decabf138106ee46c818c836f17d4015820f10c106ce1b5883e815b0c3c056417985e607ba058c179016106c63568006803b20a400e40958dbe02520d5c65b232901be01c806e815b0edc05641a9800a04fa0ccc0850f01046e2bb811a832f08fc23c418791b228e20c2c4a7138d06062c784750b1105e6257800682ef01f40438d6e82db01fc70440138026082a0b2c01303a1058e00981b282b3004c77341538026213a0a7c013132904fe0098e1e8273004c72941378026342a094c0131ca104960098dca823b004c6d84119802637e2083c0131ca903de0098d5881e7004c72540f180263932075c0131b2903a60098e3c81c3004c6a640db8026378a06bc0131c5d03360098e0c818b004c72740c38026343205bc0131aed02d603f8e0a813f01fc70a40998c8a017a045d0451a0902260a28196810305440cb400b82a2002a019c8210c59008616089b31321007e2af813e8027022c00940179f8222da009c0170026137c89e80070d8a005c00f80890b9a370a00fc01709be42cc00b801309be1704707913d002e3844009846309be001c70b87d3113a3b546f84017803e005c0098021011200cc2dc84df000e118c25086b90b92373c6ea8dd702722a02010c017002600840448080806717240194081810217246e940818b92373c6e884bb03e100f61128e028043022400f8017002600b4231810b004217040198ce91ba601342d290eb1d82241c0c08f9103e6196c01e8099053e020204ccec109b63acc57991248103361c6d18dc11b8a0d140a9823b02522dba01ecdc119d20a7c169803503c241a40de85eb0fda08ec6e2815101320fec0cc4021803e004c2e0802d08c600cc6e990eb1dda375424b90f8803f04dc00bc01309be007c003802d08c61284085802104e61374044891f21d601e4019815d02ee05bc0bc8107007a34747228e631b7212e42af88071b3a005c216887b110e2254742897f0b4e19648894017809217ac00b8966807b1374139807902f205bc8758463007a299443f88a11a0e39046fe8db50972019c32e85610b2900f626e827300f205bc48f803d0012005487580cd018a37a2010c4df1532137c00f80070026118c20b8081127e35fc0108d7b023235b2010c4df000e02046bf893f0942167c05b8d7d14ca17cc441887d0ce219740b6401f8026118c085809f0042022406b80b503e6397469085c1230a39942af8e6b018636ec0748e29003e036a061c02d08c612846a18d9f01c209240a581b10186227c2b28dec81c338a4078816281b7061c6cf40b58112118c2508417097a038405a8033009a135c7608dc104aa019c32f875d1b9e44947c8861f1b46158455d40b588c6128420b85c101b6430407980670cbe03ac05a887b1d5203dc00f80fb07fe459a05ac88707ce02d207bc2671b3503ae3ae8e4081b7128407580f301b636d46d78db70abe047a06dc65f097a118c250841701b6227c58e40f381e637da075c4bd08c6128420b87d3113e22741e180b51d522bbc075865f01b60562075d0451bb206ac6c540e188c6128420b8dcd1cb203846fd80eb1b6643041338e3e81d7197c72b9151113a2a02070d0bb1d9a38fc12a862521e637ea06bc4630942105c7378e5b1ba612f40708e45217643047318db91c02157c0329142816b16c47304021813e004c01684630942137c0408fd501ae24fc1368d7f016a1ae446790d30fa6359444f803501f60f0c215802109ea07d448780f11acd02d649f80d709be020423184a11fd635f4577887f11421f4a04fc013016a03ac0448033013e053c72e409f8066004c23184170216196c08e85c1013e04943ae8d0700ce227c1e18ea902b203dc00f8d8a824b170468a8db501d237f4711801f031a3664470887f1d51027e25e8463013d04760098e3f1cf23962075c4df0102035c0f38e791af902d60098463082e03ac04480b51cba07cc8ca8e032176019c3ae8e64816b118c20b865b016a047409281592182373c0b28dc082b336d40b28da6824b12f404f411d882e013485d8f91024a368c3be8a64816b196c2508417023a)) (q (ReplayFast.packedGroup 6 0x2b435880fb0ebe06dc06440ad80fe226c0a08103015a027c2af80d511c63ecc2e885cf014a03ec09880ce81ab044c2fa807f147203062e780fa80fb01fc23484cd00fa030435b809f01f6157c0d881130022131c3c6851b0a52168c461880900fe226c0a0807d01aa174429a80a50b6a1ed403b812282a708dc88040e1a08a03820a6c10d000e04a2086c0552165007632e818d0ac2043200cc0190039050600c8d64826700646bc41238032359a08dc0191ae9044e00c8d80820700646be40fb8032360a071c0191add035600c8cda819300646b640b7803235ca05ac0191afd029600c8d68813f00646bd409b803235aa03fc019016d01f600c8cd880e71844219811280e3049408e812301d501461e78078807f04bc1bb4019807e171400c807d0ba23732027ca450b51010e10c8e34807f006410180f2807b026c295402f830e3e6200cc01900fa00f401780731ba900be027807d007a01c40218051007e12ac01780630ebe035402784ab008601f401e805100e2018c3af803f005e170435e8e6680e337442e08e6080c708040a94051842e371a01ec07d008600bc01e85d11b8d00f62af84c9009e12ac00c841700a239ac01e8a6480a3105c2af84c9007e013c255802f00c6196c429885710f623ac5328051014a01c2028c04f082e12ac26480630abe196c429887b14ca09846ff403f80a2013c021816d095600fc00c8fc50992157c099841700c6196c03f889110fe0852027c043007e38dc04f802f007e129c20b80191cde01f435e8dd31ce21704731855f009e3802021c02f007e010c03e85d11ba5010e0178019008601f42e88dd4808700bc2de8042815b14b400840438cb6132c017846f095a01f4021855f015a13342e785d11bae1e340648895112e11ec2d140ad815a02d405680430abe12ac031872d0eed02b6021807d0159035635e8dd6819322dc46e8a3909c6064a056c55f0cb612ac017846f095a018c064876d0e5a02b445b85eb0d7a10d40718e6c819300bc2e88dc8815b157c32d84ab005e018c3b6872d11ba28e4038c6bd1cd9010e03e80431b9d01b625585611f2a04f2028c5c1038500fe01f80438ba200ba01fc1c30d7600be0a6820b01e200bc0b384cb00da2a6401f8051008601c2028c14d041603c4017816709961fc446280fb0ba6041a017c6dd023a00bc02880da814b196c515408f90f6081a027c4cb00c6197c8a0804e80a33fbc0288119018a082c078814d014a035c76a887b011e066c0d680ea811f053410580f1018a014408c80a501ae105c2bd815f027e023c3b180a2814b035435c846b020e1484074408f829a014408c865f041603c42af806307d222dc04780d7014a13d427c88e501d50296031814d0996046432f820b01e2157c80740a38d72041a047c57b18a614bc0b1894680a3174c00c86be8087098408c402f823a04640e0820b01e2157c0a684cb0032018c03682610cbe06e4021813f028200bc028822f046208e404780cd02520ffc06486b9020e1e3402788eb11de20ac42b88c5045a296c54180fb066e0a0c0ae833b05d1023e16181b9029a197c130820b01e2157c265801900c608bc1188239019a04a41ff9051019205943ac8775066e041c116878d105e20c47d988c510aa161480d80fb158a1c1405640518cbe09840788229105623ac2e98a2b020d00be021813f028206e40a6865f04c2082c07880190af6018c0368473038a057c62980eb005e00fc02880a3045207b4416815d0fa2046c04780a5126e3f343d082490d722dfc3c6810681470b0c01f802f0372197c130801900c608bc1188159019a02941ff87d102ca20b488440518af6057c01f8c5301d600bc0e28473008604fc0dc820b01e20534028858302ae08c406680c50d72083c083878d009e23ac47688ef1036040c3cb8899039e028c119805e82af314c075802f0372197c1308229105a20740ab4051807e0504130801900a20566078822f046203341ff80c9018a1ae410781070f1a2e3c1518b6a80a3314c075802f028206e432f826100da08a40f6882d02ba20740e58fcd07fe092402d81e916e5010e0dc814d0cbe070410580f10996018c0288043105a20cc40e821b01ae314c075802f058a055e0e5820f0189054e2f99160829b006409c414b8e5a031207dc55f1555034e27c842f117a060204ec501013902be01c81bd0a022742053c65b06950266500845702ad000e0928129000604e202ac139000203a2028c23701b5011e03480d2803308342e8800702523fbc10685c103fe011c04c8019041a03cc08e80f109920144057850f08d600dc21d80fb14e213540a58169042606d400a90cb051101460788019023a059c04c80f301d6054c5988f9f116e05cc3598106808f083402881ff00aa026400c80f30026047407481590832011c05380af827e001408c40a782d2084c06d808f023200ac57b40518132006402a805081331724106405181e612ac075811d01e203a40a981670832088c7414019841a170400381291fde1acc10681ff0216026407480c5020e03c42e480f30ebe11ac00981190cba06dc06d80a7003204840a08173037604fa00cc5c918a6001c00c878902c6267200cc46b09aa17241ff801900a224dc1a0827102e200540ee4019848a0ffc75982cf0c22006482840a78ebe157c264806303f6) (ReplayFast.packedGroup 6 0x3074055870503423a943c68ea0815f2d245a18b451696063c0d183b9160d016e59d805900b62ce203fc01f005e00fc193873b0aae15242a980e30af61af435a82f70ba2013c35d84d102f22bac3c4808b012e226c76c81af01a2002403a811104a6077c03f408b82b604bc5d78059167d00fe00f802f05ee17442bd86bd009e134402486bb01c605e427484e701f2226c057803f05460aa415683eb147a01e4004843913a21ba48528e75068e2bac0ad812f015a3a8c5be403f803e03e444d808b09d213440bc857b0d6a18f401785d101fa0fec0ad803e81fb007c2bd86bd011613440bc80e30b7a1ad431e84e9037e1aec01784e701f202bc37489f10f3e013c255811b1cce157c07e411b8ebe07bc099805b028230ba07ec0fd02363c6408f8f2a823700cc4358f3881fb3ca40198f32815f007c44d82f70ba215ec08584d10092038c8bb8039015e2744097854b0af903e600f808b09d213440bc80e30af61af435a863d005e0bdc027810b009204343af80f922ee06fc81281ef08ca117c71640f9809e15ec2de86bd01161ad4086875f01f204c408d8e2c8117007c27384e90af61af435a802f0ba2013c35d84d10116226c0ba80af1bd2026c2f584390b6a002427a8fbf04aa03f40c088bf106243f46ff40fd8ebe39b204dc0fd1cda1d7c04d40fd8cb63cda04dc01f0956026c33884f511c616d47d9858b0aba466c06040af803e0bdc35e804f0216134402480e322ee00e405789c113a215dc2f584f50a96030432c809b0afa2baa04dc4ab03022364338408b803e13a42bd85bd01c61af435a879f005e0bdc027810b09a2012435d8e6d0ebe022c2f580fd176a45dc7598789013503f617b82ad0556044c5da408b803e013c2bd86bd1cda1d7c01782f709a2012435d80e301fa0ab415581130826022a07ec01f009e15ec35e8e6d0ebe13a42de80e30d6a1e7c01782f70216134402486bb01fa40942099177013704cc0a08c2f00b6026a0a0c7a90caa016c66341338bce304207ec04f0d7a39b43af85bd01c61ad43cf80fd194e33543d48cd081fb007c034804f0af61af473684e709d200bc2e885bd09a2012435d81f50f1206642998eb30e2237a42ad80fd02ea398487184fe81170fec1958789169a015c612402f803e038c2bd86bd0d6a1aec268804902f24044085830b0da61e0439186df0e4e1ca42e8804f095613a42738133113600bc08082a30ab6349c33584f50ebe03042ae8585117e21f468c84b703de17ac22f8a391aa100be00f86bb009e15ec35e85d109a201240bc810b01c60c2c80886d30f021ad427481331136139c51e800913a210e427a85eb011635846b18175005d022e00f804f0d7a134402481790216038c1858d270ebe007c35d84d1009205e408580e306161b7c27384e9147a0024027857b0d7a404436987810d6a04cc21c89d115fe13d4391872702820ab40f7845f0115050600f85eb09a201e4071857b0d7a1ad435d804902f24044085830b0da61e042e8804f0282091415781d91ce905062bd8cf9005e3482099c6df0da6184c68c810d0ebe040c67e4131895615ec20b8a6500c603e4723887b1c06157c2608fc0824738b4719811b814e38e2089c01f09a205e41529155135228f2029c3f900c6014a086ce3b1c9239e4739410388ca17cc65c404f809e03ee35d8e68809f1aec07d801f0b7a17142e78f851e6a3e2c35a8f890a421e342638f790762003c483861f0a3605740278d2481f7007c26886bb0d7a1ad42de8e711c0239bc731801f0cbe157c3c685210d2e01347224049803e01240bd80748193007c2578577019103e672080411cc2395c7208e331cca06146f340e3803e1344137817d00f10356307821c806b00d40d240cf9b8608446e8408d811a007a034c069003d00ce2fa803303a10046760801108d20e1c29a8af30b6901b6032806c819319940604085810a3ec2060c06909a20172028c0f902fa014201ac20f04223baa010c01f0b82030407080c9024a1704859907f09b6013429684510c2e17043c880df094e1b8430f8453019e091c2d2890702fe04747f180eb0a0600d401081e5068a076c86c86810cfa16cc3ab40cf91b6036a064c01f0182170408640c1803e300435d80c1010e382a060c01f180217046e440b79ea63d5c4358f20816b12ac39640ad86520fac0b540a58cba078a04fc1832095007619c801c80ff38947138e291c3a39e470d407d89ae4114447401f815a04cc06480d5013e157c00f80a5016d007e060811b0082033c08980ad0266007c05a84ab00fa01fc4e081031992189422f8ad5196d03562de807e8193030408d80cf0226007c05a807f08de02dc73c81028183033c03e807f014a02dc01c90bf0a6a0042052c07f0206033c08980ad0266007c05a84ab00c61d7c060409b89d2330a00fc01f0362044a00fc07f00fa123c05b80ad02661adc07d86bb01c6032400f85bd013d007e2538417003d01f603f807d0ba2029203ec17700fe035405a807d0135035635d807e81371ad4089407d80fa046c04d886b0205033e06786b500fd033e06a80e3010e029203ec0d5014a05dc04d807d016e02b4099810300fe033c35d80b4801b051400640cf894e2bbc441881f0bee033a06ac5d100fd033e0e380c880fb01f4056c5c500fd01f604d8103026601fc03e80b50956))) (q (q (ReplayFast.packedGroup 6 0x19a4037853b0049014e006805302490176258850f2029014e00680eb001a00a407780c5025203a406d81190082117c0f94043803e00ec0068042807701a400f8023096215b400680310216135c51d806b0cb200ec03e852f01d600a400f813f018a036c08c820f058a054c40c88292126110a01dc01f21d6008c2b680528047009c006810b006200ec00380230bae01a400f84b309b605fc2b9809d04ae01747cd8361017900ee00f800d004e175c26d817f143201e2018c01f00c200c4139800d000e137402c810b01860314074812502520464020845f0cba019c06f802d040e2a2c442822f04ea00ec07580ef00be08240bc807922d60aba01dc01f001a00c4003812900ce14dc062805901be17cc08c865d004e041c103888310fa062c07981490ada00cc06d810b04e61374061803b19be45dc0444067803e00340628031000e04a403080e908be010408c8059024a019c06d802b006607cc00980ef028e03aa033c01f001a030c1228031021609cc26e803b00ce012c03c817d13ea45dc8b4407f81e6004c3b64067803e247c0184061803e43ac018c01f00fe05fc0ae8061001a016401180270216041c09c800301e21e34263811900ce197c01880df082e022c02b8194811703cc0af82a680ff007c483806080ef241c00f406180b2003402ac055003d016600f8027001a17040b790c101e2041c06280e9122e0464290813880af007c2a3814280a7007c03484d707da20ec827803923350146760801e809f014c00f40238046007a022d0eb003d010e336814c8077007c17a830102f61d0a013c5d3003e1ae435980268063007c25984d708d602a4294853500ee10d2017c01f004f0034001402381c2000407b400d8d7a007c2e285bd005e013c35a800d0022008c72e8e5f1c7e029c72b40238b8a3962006c5c50b7a1ad4017804f0086007c03480450b8a038c35a802302161aec2688179009a41141d8800f120e3b0487281d50c723a5c29a853f07f61b5c3718eb3001a1e0401d8031004e048414f811507550116017804f08de11b42de85c50d6a010e72f8e590086397473c8e3e8087010c7ad402389d2008a021cf65014e3da2011c01f0046174407184d10092013c01785c50d761e24021810b02f21ad472f84131d2e011471087610116025c6ab86130dbe007c08584d102f20c2c8bb82d3129e04241558112808b155c68880f522ee056c097806106ee0112011c01f0ba2038c2688049009e00bc2e286bb0f12042c0bc86b51cbe008c2ab853f001e0814688830b01ea0cbc0ad812f037e0184022c7611ea9008e01785c51cb2007c07186bb09a20124085804f005e17143c480430ba2008c35a817900a2011400f80950c7206fc2a48eaf2155014600f804f005e171407184d1009216f435d87890086397c08585d10046025c35a879f02f217e402b80510e46152429e8eaf06160344007832d001202dc7df8a150ec20a7c6324057803e087c191833106520a8c1548ec10c6a285405b4051803e06fc028820500a70a94760405189ce007c35d84d1037e0814760829f00a218d434f8ea2808b34448bb40238f12056c097808b00b6008c02285f90be634648bb40459752016459e4043803e171426884ad0ba2226c35a812f02b6010c21c85b50012152c7df82a300b5010e00f8011040a17442e2889b02b604bc08585eb00a6022c02d82a9055a011402191771aba1d8469e404382b6010c05b84550365014e44d85d102020ccc2a5832f13a20ddc01c80439bd23b2c7aa8f8706fa3c3201fc05318ad00be00f802f001e14fc29a84d1009205e408580e3208a0c2c8758ec1076215ec35e804f0d76004431c8a6d0dae1b8c3c08043007e025c006894f15d6094c1208bb518c900fe00f80430af61af435d802f076243ac26881790c721b5c37187811d8229b423690e50022003c29f8907208a01342e8804f007e05d40184043803e15ec35e86bb005e0ec487584d102f218e436b86e30f023b04536846d21ca0044007853f0a6a012408580e3208a0c2c483804d0ba2013c021846500ae00fc05c803080af119404b894f08fe0034575825300a701645a04043803e15ec35e86bb005e0ec487584d102f218e436b86e30f020044007853f0a6a012408580e3208a0c2c236804f0086025c4a78053001b0b44006405389562bac129805318ad010e00f857b0d7a1aec01783b121d613440bc86390dae1b8c3c08ec114da11b48728011001e14fc29a8907208a01342e8804f007e00c405c85f302061604654403f8af62bac0454031803e01a4268804902f2042c071830b07f63acc01d8027021e045411e805a805f007c03485d10af61af42de804f0d76038c268802f061a1ad43cf803f0aa615242ab832d0e760cc4193807f001a015c0908043006202ac086875f024612ac2f9806301a6367a018c09b1cc2157c71a80311b35010e35d857b0b7a1af42e8802f061a038c35a879f007e154c2a48557065a1cec198832700fe003402b8121009e02bc021809b8a92154c25681f913a217ac01c809a815f007c034803f0a9200bc193807f0e760cb42a984d10af61af435d846508be38b4055c4ad13a20664004801f09a201d47df829f1ce9015e034801f069e134402d817500ae119405c84ad13a206640048507075d015e14280af00ae067c6098c0f17fe) (ReplayFast.packedGroup 6 0x5bc00f40218002384200ec0011be1006e0008e16803300046c640138002382a007c001019900360008dc280170004709400789a2007a002c5d108de000400f8003000a002401c8037147a36fc6e18dd1001608746c3825515e6024c6e4845f182e18946ea81b11ba602946e040058002007c26884ad0216000c4e88715000e013402580050392035410e81d7080a003c6e48dd11ba6004c037800d1b99004e0008012801b00046e18dc10db6062401f8dd50ebe07c2002c01f000e0134001804b14ee274438a84ad09a2003400240138b9e1b02002c01f000e0134001804b14ee274438a84ad09a2001405d80c10b2237246e88dcd08be305c3128dd503621ac40078dd31bae1d7c60d4007803e000c4e8871509ea12b42688a3d00ea2bcc0038013017603042d585910002007c0028093000617ac6e48dbf1b8637446e78dcd08be305c31285cf1baa375c0d881971ba5004e00f84d1095a27440038003147a2bcc38a800d8c1e003c674800c801f01a43e085970331003600f80030c1e024c0858dc91ba2002c6e9845f1836305c3128dd500de1ac40f38dcc800f007c000806909a201d411580030e2a042c25681c9000e08740eb81d9033a08840418609065213bc05f86ef010a0ebc09580ad1b89002e00080ce800f007c02581f71479000e00f8069000212b423785b50a12134428680030d62001c0cc8439001227042e88543049e08740fc854b007e28f435081bf1cda39a43af81d2800f06c40014005800200d2001c0010b9e1b0400f800108de16d402b854b0a9213442568439001228f428485010a1a3e744e0889b0ba2042c10e8a7b037e03940ba805b02aa0324377830700f5000600086b500021aec00280031cc616f40004005800600040068007001639142e8800480171aec00040078006000400386bb1cdd001e001800101f6000435e8001000e000c35d8e70800f000c00085210d763802001c0010ba2000a002c01f04b6003a001c0030b8a0002001c0010b7a000435a86bd001a002c0d58013000600140038dbd1ce6397c03285630169001e2608419001a029c6dd8dd500da3972001c01f0d6a042c2688179001a01344838ec10456032c0038e772162297c27280028027007c00086b50d7a00346da8e671cca395c03284ab0ac21d7c39680631c820044719400b9cc237447358e6d1b6e3964063865b098e0584255919902e500166d78dc91c7e391c0b081270956196c2638aaf116e05cc7244003803e23542f2857901810006062801f0002001409c800301b604a443580e91d82095408c90fd0fd60742002c01f0006036c015800d023a01940008129018604dc142810b0d1e03142fa820f008a03a420c804108be00142e08c3901e20c3408c84c1037208e40e881f3039a206406c8887003218a42224005803e09cc26e807902ba007c0928005018a0114074845f00820004094800301b61acc083802b001a047448f8119002a00cc00d81f3002603b407780eb02a21de2002c0c50006036c00081290a6e00cc08c4003803e000c00290eb01d10016000800302520464005813f0d66041c006811d000a04940a7801b003a058407985b901e1001609f85c101e213040024003803e002c09f800d000204740948139000604642e080f1098e001600282348017007c0068001023a030c0858245001600840758025004603a44838ec101ce057475985eb15e6024c35f85cd01e62c4423580d6804b3fb400f4023800204a4005800d023a1704078856300ca04e401180130295008e000800b0b9a1afa010c01f0016170407883ff048a417c8bd874f04c60082005c01f0002000c01190eb0015008e00f80010252000c08c865d0d66041c26e8125048a003408e80f30026049c09e88bf117621f43fc818b0bd6404c16182d512ee03aa005c069003e000400180e909ba030c085802301be1424005852700de2474075860913d6413c039869b007a04ec012801f04e6091448f82af13520fc48aa4025803e000409280ef0052000c062845f008209cc26e800d023a030c085820922ee017c03c809f0fd205740fe80f08047000409481190cba03141228425187e081c2f9888310fa19c43ac802305aa054404082ad075d008e00f80010006003408e8207110a09d444087fb005a031422f8041024a0914075807101de0244059805f058608244d4891e803b08ec00e4021823203a4006811d0ac613040108065000204a432e802301b6172403f8001025220640e880c4804717240b481a901e5008608c80d7000204a429b84191f82023a00dc14f027e0f843b0823b01ba0414433400785ea3c4a000c01b01d2046400085c101e2001c09c86b9020e1484062401b803e003408e80010b8203c42b180070272135c02681190cbe1ae4083878d0d2d0006051800700aa0494006811d0272000407884c70f1a44c446388c90232349430f81a7003d000600f80070272000406280210b7203ca006c00d00b20094003805500ee007c0068059004a001c02a84d7027200c409f8027020e04941f0802301ae031423280c3021605fc07890a1009e1e3465285d70aaa006c5a380ef01d50096006802301ae00b40628465004e041c018813f025217cc0f08118803712d400d402380b200c4006810b004600ec021805d00a6149c304802f0186007c25884dd00d6)) (q (ReplayFast.packedGroup 4 0x5c01884a7001e049c0d8803d00be17cc441888110fa3ecc11286b100a5005e2e2800e802b3f0400e4007800e0062004c03d00aa003401888811f6607ac01085bd001d001e003800f0b8a00c2003c011000e11640094007801e16f4003802100223aa44408fb310f6129c20b86a50abe00a402084c10072026401781b100563f0401d40078022003c2de80070012350c02140098022001c7db80a100b9001e0078007021601640118049002a002401f8025002e048409a8117006601541e78227008e03fc0264017801e16f40108fb7002300d4001800e800b174c01b4003803e004400181b1007a1ac4029889b002616f401084c1083200142e2803100b6157c2558173002e0072001c005003e226c00c80ef0022004c00580030036203c01385cf0c1e0112008c46900ae004200fc08700090006000808c8023004400f40618762007a02fc0010429011e023801e80bb0004096405b80021ce202cd06f003d015e796801e80ab0004703405380023862027d0db003d01368b3801e80970004491801e808b0004360404380023b7201fc04b003d00f60008e1480770004781403980023c0201bc001049500d60008e088067000467a40318002383a017c0011e0900b60008da880570004777402980023bfa013c0011bb5009603c801e8047) (q (ReplayFast.packedGroup 3 0x400280090006175471d4005800a000600080070249002e00785d10015003e3d1803680170004003c0870006001c6e3400983221744003c0091baa001c6e48dd100163702004c1b11ba637440048dc0801b021c000400b83120002004cb150001001e236805700950006000800f00a2001c3508060800f0004007846d0095000600381b1002e00c40088013000200842af84c1094e105c01e805f002a21ea003c01b002e00c400080210abe004425380130012002a000c011002e00c425380130016001c00d8001005a1584004c11f0039001e2e08017000e0044006802d0162013c004805e801b002c2e0800d0022) (ReplayFast.packedGroup 0 0xd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30923 : (runProg 6 (evenMask 217) (s30923,get4 s30923 0) p30923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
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
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h108 h112 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30923 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3434,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),Z4302,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1648,Z5350,Z1648,Z1648⟩,⟨Z2565,(R (R (R Z6968 u6 6) u70 70) u85 85),Z2565,Z2565⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3637,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1199,Z4466,Z1199,Z1199⟩,⟨(R u101 Z1889 101),Z5588,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2790 120),Z7070,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3858,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1388 91),Z4620,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2145 108),(R (R Z6066 u6 6) u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2954 57),(R Z7430 u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z768,Z4144,Z768,Z768⟩,⟨Z1528,Z5103,Z1528,Z1528⟩,⟨Z2348,(R (R Z6899 u6 6) u70 70),Z2348,Z2348⟩,⟨Z3205,Z7816,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1040 u68 68) u116 116),Z4334,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5403,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2597,(R (R Z6986 u6 6) u70 70),Z2597,Z2597⟩⟩,⟨⟨Z459,Z3691,Z459,Z459⟩,⟨Z1232,Z4508,Z1232,Z1232⟩,⟨(R u37 Z1906 37),Z5700,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u120 Z2839 120),Z7197,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z671,Z3882,Z671,Z671⟩,⟨(R u91 Z1421 91),Z4690,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2193 u44 44),(R (R Z6096 u6 6) u70 70),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7516,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z789,Z4186,Z789,Z789⟩,⟨Z1545,Z5136,Z1545,Z1545⟩,⟨Z2401,(R (R Z6916 u6 6) u70 70),Z2401,Z2401⟩,Z3263⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,Z4382,Z1113,Z1113⟩,⟨Z1773,Z5444,Z1773,Z1773⟩,⟨Z2649,(R (R Z7004 u6 6) u70 70),Z2649,Z2649⟩⟩,⟨⟨Z495,Z3750,Z495,Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4548,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1969 37),Z5782,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R Z2907 u116 116) 120),Z7257,(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨Z700,Z4072,Z700,Z700⟩,⟨Z1476,Z4964,Z1476,Z1476⟩,⟨(R u108 Z2257 108),Z6537,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),Z7650,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z883,Z4222,Z883,Z883⟩,⟨(R u27 Z1570 27),Z5193,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 (R u108 Z2468 108) 112),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u112 (R u108 Z2468 108) 112),(R u112 (R u108 Z2468 108) 112)⟩,(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨⟨Z194,Z3594,Z194,Z194⟩,⟨Z1164,Z4423,Z1164,Z1164⟩,⟨Z1830,Z5494,Z1830,Z1830⟩,⟨(R u101 Z2729 101),(R (R (R Z7027 u6 6) u70 70) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3813,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1356,Z4584,Z1356,Z1356⟩,⟨(R (R Z2032 u48 48) u56 56),(R (R Z6036 u6 6) u70 70),(R (R Z2032 u48 48) u56 56),(R (R Z2032 u48 48) u56 56)⟩,⟨(R u121 Z2938 121),Z7343,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z728,Z4112,Z728,Z728⟩,⟨Z1509,Z5078,Z1509,Z1509⟩,⟨(R u37 Z2285 37),(R Z6696 u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,Z7740,Z3173,Z3173⟩⟩,⟨⟨Z930,Z4264,Z930,Z930⟩,⟨Z1622,Z5318,Z1622,Z1622⟩,⟨(R u121 Z2519 121),(R (R Z6950 u6 6) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z4310,Z989,Z989⟩,⟨Z1653,Z5360,Z1653,Z1653⟩,⟨Z2577,(R (R Z6972 u6 6) u70 70),Z2577,Z2577⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3644,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1203,Z4472,Z1203,Z1203⟩,⟨(R u101 Z1893 101),Z5616,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2794 120),Z7076,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z640,Z3862,Z640,Z640⟩,⟨(R u91 Z1392 91),Z4638,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2154 108),(R (R Z6070 u6 6) u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),Z7456,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z773,Z4152,Z773,Z773⟩,⟨Z1533,Z5110,Z1533,Z1533⟩,⟨(R Z2352 u48 48),(R (R Z6903 u6 6) u70 70),(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨Z3210,Z7840,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3517,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1065,Z4348,Z1065,Z1065⟩,⟨Z1733,Z5409,Z1733,Z1733⟩,⟨Z2604,(R (R Z6990 u6 6) u70 70),Z2604,Z2604⟩⟩,⟨⟨Z471,Z3713,Z471,Z471⟩,⟨(R u120 Z1240 120),Z4516,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u37 Z1911 37),Z5755,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2858,Z7204,Z2858,Z2858⟩⟩,⟨⟨Z677,Z3951,Z677,Z677⟩,⟨(R u91 Z1425 91),Z4704,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2198 108),Z6194,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7538,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z809,Z4194,Z809,Z809⟩,⟨Z1549,Z5151,Z1549,Z1549⟩,⟨(R Z2407 u48 48),(R (R Z6920 u6 6) u70 70),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,Z4398,Z1136,Z1136⟩,⟨Z1811,Z5461,Z1811,Z1811⟩,⟨Z2656,(R (R Z7008 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,⟨Z1329,Z4554,Z1329,Z1329⟩,⟨(R u37 Z1973 37),Z5829,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2916 57),Z7278,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z707,Z4080,Z707,Z707⟩,⟨Z1496,Z5012,Z1496,Z1496⟩,⟨(R u112 (R u108 Z2261 108) 112),Z6564,(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨(R u121 Z3132 121),Z7688,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z901,Z4242,Z901,Z901⟩,⟨(R u91 Z1584 91),Z5213,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u112 (R u108 Z2474 108) 112),(R (R Z6937 u6 6) u70 70),(R u112 (R u108 Z2474 108) 112),(R u112 (R u108 Z2474 108) 112)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3599,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1174,Z4430,Z1174,Z1174⟩,⟨Z1845,Z5506,Z1845,Z1845⟩,⟨(R u101 Z2740 101),(R (R (R Z7031 u6 6) u70 70) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3818,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),Z4588,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u120 (R u112 Z2054 112) 120),(R (R Z6044 u6 6) u70 70),(R u120 (R u112 Z2054 112) 120),(R u120 (R u112 Z2054 112) 120)⟩,⟨(R u121 Z2942 121),(R Z7398 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z745,Z4120,Z745,Z745⟩,⟨Z1513,Z5086,Z1513,Z1513⟩,⟨(R u101 Z2307 101),(R (R Z6886 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,Z7757,Z3181,Z3181⟩⟩,⟨⟨Z934,Z4272,Z934,Z934⟩,⟨Z1629,Z5324,Z1629,Z1629⟩,⟨Z2537,(R (R (R Z6955 u6 6) u70 70) u116 116),Z2537,Z2537⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z1008 4),Z4318,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1657,Z5371,Z1657,Z1657⟩,⟨Z2587,(R (R Z6977 u6 6) u70 70),Z2587,Z2587⟩⟩,⟨⟨(R u1 Z411 1),Z3661,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1209 8),Z4480,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1897 101),Z5666,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R Z7133 u116 116),Z2824,Z2824⟩⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,⟨(R u27 Z1396 27),Z4646,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2159 108),(R (R Z6080 u6 6) u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2978 121),(R Z7479 u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z777,Z4166,Z777,Z777⟩,⟨Z1537,Z5115,Z1537,Z1537⟩,⟨(R u112 Z2356 112),(R (R Z6907 u6 6) u70 70),(R u112 Z2356 112),(R u112 Z2356 112)⟩,Z3233⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,Z4360,Z1096,Z1096⟩,⟨Z1749,Z5417,Z1749,Z1749⟩,⟨Z2619,(R (R Z6995 u6 6) u70 70),Z2619,Z2619⟩⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨Z1254,Z4524,Z1254,Z1254⟩,⟨(R u101 Z1936 101),Z5765,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2893 120),Z7212,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z684,Z4056,Z684,Z684⟩,⟨(R u91 Z1429 91),Z4726,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2205 108),(R Z6350 u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3074,(R (R Z7593 u85 85) u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u112 Z816 112),Z4204,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1553,Z5156,Z1553,Z1553⟩,⟨(R u112 Z2417 112),(R (R Z6924 u6 6) u70 70),(R u112 Z2417 112),(R u112 Z2417 112)⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4410,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨Z2663,(R (R Z7013 u6 6) u70 70),Z2663,Z2663⟩⟩,⟨⟨Z509,Z3780,Z509,Z509⟩,⟨Z1345,Z4566,Z1345,Z1345⟩,⟨(R u101 Z1988 101),Z5860,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2929 57),Z7296,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z716,Z4088,Z716,Z716⟩,⟨Z1501,Z5059,Z1501,Z1501⟩,⟨(R u108 Z2265 108),Z6596,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),Z7696,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z913,Z4250,Z913,Z913⟩,⟨(R u91 Z1591 91),Z5274,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 (R u108 Z2479 108) 112),(R (R (R Z6942 u6 6) u70 70) u116 116),(R u112 (R u108 Z2479 108) 112),(R u112 (R u108 Z2479 108) 112)⟩,Z3321⟩⟩,⟨⟨⟨Z326,Z3615,Z326,Z326⟩,⟨Z1183,Z4438,Z1183,Z1183⟩,⟨(R (R Z1867 u68 68) u116 116),Z5548,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R Z2774 u56 56),(R (R Z7035 u6 6) u70 70),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3823,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),Z4600,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2106 121),(R (R (R Z6052 u6 6) u70 70) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,(R Z7412 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z753,Z4128,Z753,Z753⟩,⟨Z1517,Z5091,Z1517,Z1517⟩,⟨(R u101 Z2316 101),(R (R Z6890 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,(R Z7764 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u27 Z945 27),Z4278,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,Z5330,Z1634,Z1634⟩,⟨Z2551,(R (R (R Z6959 u6 6) u70 70) u85 85),Z2551,Z2551⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u68 68),Z4326,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5379,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2591 u116 116),(R (R Z6981 u6 6) u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3668,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1218 8),Z4494,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1902 101),Z5693,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2831 u56 56),Z7178,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z666,Z3876,Z666,Z666⟩,⟨(R u27 Z1400 27),Z4682,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2168,(R (R (R Z6088 u6 6) u70 70) u116 116),Z2168,Z2168⟩,⟨(R u121 Z2982 121),(R Z7500 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4180,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1541,Z5128,Z1541,Z1541⟩,⟨(R u112 Z2368 112),(R (R Z6912 u6 6) u70 70),(R u112 Z2368 112),(R u112 Z2368 112)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z4370,Z1102,Z1102⟩,⟨Z1761,Z5431,Z1761,Z1761⟩,⟨(R Z2642 u116 116),(R (R Z6999 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z485,Z3743,Z485,Z485⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4536,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1959 37),Z5777,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2900 120),Z7248,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z694,Z4064,Z694,Z694⟩,⟨Z1455,Z4905,Z1455,Z1455⟩,⟨(R u108 Z2253 108),Z6390,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),(R Z7632 u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u1 Z836 1),Z4214,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1560 27),Z5181,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u112 (R u108 Z2462 108) 112),(R (R Z6929 u6 6) u70 70),(R u112 (R u108 Z2462 108) 112),(R u112 (R u108 Z2462 108) 112)⟩,(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3579,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1152,Z4418,Z1152,Z1152⟩,⟨(R u4 Z1822 4),Z5472,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,(R (R (R Z7023 u6 6) u70 70) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z515 27),Z3789,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1352,Z4572,Z1352,Z1352⟩,⟨(R u101 Z1998 101),(R (R Z6030 u6 6) u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),(R Z7303 u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4100,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1505,Z5070,Z1505,Z1505⟩,⟨(R u108 Z2269 108),Z6624,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3158,Z7733,Z3158,Z3158⟩⟩,⟨⟨Z924,Z4256,Z924,Z924⟩,⟨(R u91 Z1598 91),Z5314,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2488,(R (R (R Z6946 u6 6) u70 70) u85 85),Z2488,Z2488⟩,Z3327⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3620,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1195 u85 85),Z4452,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1882 37),Z5578,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2778,Z7039,Z2778,Z2778⟩⟩,⟨⟨Z603,Z3835,Z603,Z603⟩,⟨(R u91 Z1383 91),Z4612,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2135,(R (R Z6060 u6 6) u70 70),Z2135,Z2135⟩,⟨(R u57 Z2950 57),(R Z7420 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z759,Z4136,Z759,Z759⟩,⟨Z1523,Z5097,Z1523,Z1523⟩,⟨Z2325,(R (R Z6895 u6 6) u70 70),Z2325,Z2325⟩,⟨Z3201,Z7784,Z3201,Z3201⟩⟩,⟨⟨(R u91 Z970 91),Z4290,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1641,Z5339,Z1641,Z1641⟩,⟨Z2560,(R (R (R Z6963 u6 6) u70 70) u85 85),Z2560,Z2560⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3437,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z4304,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5352,Z1649,Z1649⟩,⟨Z2566,(R (R (R Z6969 u6 6) u70 70) u85 85),Z2566,Z2566⟩⟩,⟨⟨(R u8 Z362 8),Z3639,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1200 u85 85),Z4467,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1890 101),Z5596,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2791 120),Z7072,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨(R u91 Z1389 91),Z4626,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2147 108),(R (R Z6067 u6 6) u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2955 57),Z7431,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z770,Z4146,Z770,Z770⟩,⟨Z1529,Z5105,Z1529,Z1529⟩,⟨Z2349,(R (R Z6900 u6 6) u70 70),Z2349,Z2349⟩,⟨Z3206,Z7817,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1041 u68 68) u116 116),Z4336,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5405,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2598,(R (R Z6987 u6 6) u70 70),Z2598,Z2598⟩⟩,⟨⟨Z460,Z3694,Z460,Z460⟩,⟨(R u120 Z1234 120),Z4510,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1907 37),Z5715,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u120 Z2841 120),(R Z7198 u116 116),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z672,Z3886,Z672,Z672⟩,⟨(R u91 Z1422 91),Z4692,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2194 u44 44),(R (R Z6098 u6 6) u70 70),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7523,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4188,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1546,Z5137,Z1546,Z1546⟩,⟨(R Z2403 u48 48),(R (R Z6917 u6 6) u70 70),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1121 u6 6),Z4384,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1787,Z5445,Z1787,Z1787⟩,⟨Z2650,(R (R (R Z7005 u6 6) u70 70) u116 116),Z2650,Z2650⟩⟩,⟨⟨Z497,Z3752,Z497,Z497⟩,⟨Z1307,Z4550,Z1307,Z1307⟩,⟨(R u37 Z1970 37),Z5786,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R Z2908 u116 116) 120),Z7259,(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨Z701,Z4074,Z701,Z701⟩,⟨Z1483,Z4981,Z1483,Z1483⟩,⟨(R u108 Z2258 108),Z6538,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3110 57),(R Z7656 u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z894,Z4230,Z894,Z894⟩,⟨(R u27 Z1571 27),Z5194,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 Z2470 112),(R (R Z6934 u6 6) u70 70),(R u112 Z2470 112),(R u112 Z2470 112)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3595,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1169,Z4424,Z1169,Z1169⟩,⟨(R u4 Z1831 4),Z5496,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u101 Z2732 101),(R (R Z7028 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3814,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,Z4585,Z1357,Z1357⟩,⟨(R u120 (R u112 Z2045 112) 120),(R (R Z6038 u6 6) u70 70),(R u120 (R u112 Z2045 112) 120),(R u120 (R u112 Z2045 112) 120)⟩,⟨(R u121 Z2939 121),Z7356,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z729,Z4114,Z729,Z729⟩,⟨Z1510,Z5082,Z1510,Z1510⟩,⟨(R u37 Z2291 37),(R Z6700 u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3174,(R Z7744 u116 116),Z3174,Z3174⟩⟩,⟨⟨Z931,Z4266,Z931,Z931⟩,⟨Z1625,Z5319,Z1625,Z1625⟩,⟨(R u121 Z2523 121),(R (R Z6951 u6 6) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z1001 4),Z4312,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1654,Z5361,Z1654,Z1654⟩,⟨Z2584,(R (R Z6973 u6 6) u70 70),Z2584,Z2584⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3645,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u8 Z1204 8),Z4474,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1894 101),Z5641,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,Z7108,Z2797,Z2797⟩⟩,⟨⟨Z642,Z3863,Z642,Z642⟩,⟨(R u91 Z1393 91),Z4640,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2156 108),(R (R Z6071 u6 6) u70 70),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2975 121),(R Z7457 u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z774,Z4154,Z774,Z774⟩,⟨Z1534,Z5112,Z1534,Z1534⟩,⟨(R Z2353 u48 48),(R (R (R Z6904 u6 6) u70 70) u85 85),(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨Z3211,Z7841,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3519,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1067,Z4350,Z1067,Z1067⟩,⟨Z1734,Z5410,Z1734,Z1734⟩,⟨Z2606,(R (R Z6991 u6 6) u70 70),Z2606,Z2606⟩⟩,⟨⟨Z472,Z3715,Z472,Z472⟩,⟨(R u120 Z1242 120),Z4518,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z1913 37),Z5758,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2887 120),Z7205,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z678,Z4050,Z678,Z678⟩,⟨(R u91 Z1426 91),Z4706,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2200 108),Z6196,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3052,Z7566,Z3052,Z3052⟩⟩,⟨⟨(R u112 Z810 112),Z4196,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1550,Z5152,Z1550,Z1550⟩,⟨(R u112 Z2412 112),(R (R Z6921 u6 6) u70 70),(R u112 Z2412 112),(R u112 Z2412 112)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z4400,Z1139,Z1139⟩,⟨Z1812,Z5462,Z1812,Z1812⟩,⟨Z2657,(R (R Z7010 u6 6) u70 70),Z2657,Z2657⟩⟩,⟨⟨Z506,Z3757,Z506,Z506⟩,⟨Z1330,Z4556,Z1330,Z1330⟩,⟨(R u37 Z1974 37),Z5854,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2917 57),(R Z7279 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z709,Z4082,Z709,Z709⟩,⟨(R Z1498 u85 85),Z5020,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u112 (R u108 Z2262 108) 112),Z6570,(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,⟨(R u121 Z3136 121),Z7691,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z904,Z4244,Z904,Z904⟩,⟨(R u91 Z1585 91),Z5232,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u112 Z2476 112),(R (R Z6938 u6 6) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,(R u120 (R u112 Z3310 112) 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3604,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1180,Z4432,Z1180,Z1180⟩,⟨(R u108 Z1846 108),Z5507,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2748 u85 85),(R (R (R Z7032 u6 6) u70 70) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z560,Z3820,Z560,Z560⟩,⟨(R u27 Z1372 27),Z4590,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u57 Z2067 57),(R (R Z6046 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z7399,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z747,Z4122,Z747,Z747⟩,⟨Z1514,Z5087,Z1514,Z1514⟩,⟨(R u101 Z2310 101),(R (R Z6887 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3183,Z7758,Z3183,Z3183⟩⟩,⟨⟨Z935,Z4274,Z935,Z935⟩,⟨Z1630,Z5325,Z1630,Z1630⟩,⟨Z2541,(R (R Z6956 u6 6) u70 70),Z2541,Z2541⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1011,Z4320,Z1011,Z1011⟩,⟨Z1658,Z5373,Z1658,Z1658⟩,⟨(R Z2588 u116 116),(R (R (R Z6978 u6 6) u70 70) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z429,Z3663,Z429,Z429⟩,⟨Z1212,Z4482,Z1212,Z1212⟩,⟨(R u101 Z1898 101),Z5667,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2827 u56 56),Z7137,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z648,Z3873,Z648,Z648⟩,⟨(R u27 Z1397 27),Z4648,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2160,(R (R Z6082 u6 6) u70 70),Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R Z7489 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,Z4168,Z778,Z778⟩,⟨Z1538,Z5116,Z1538,Z1538⟩,⟨Z2365,(R (R Z6908 u6 6) u70 70),Z2365,Z2365⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1097,Z4364,Z1097,Z1097⟩,⟨Z1750,Z5420,Z1750,Z1750⟩,⟨Z2632,(R (R Z6996 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨Z480,Z3722,Z480,Z480⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4530,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1937 101),Z5767,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2894 120),(R Z7221 u85 85),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z687,Z4058,Z687,Z687⟩,⟨(R u91 Z1430 91),Z4728,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2222,Z6354,Z2222,Z2222⟩,⟨(R Z3075 u44 44),(R Z7604 u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u112 Z819 112),Z4206,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u27 Z1554 27),Z5163,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u112 Z2418 112),(R (R Z6926 u6 6) u70 70),(R u112 Z2418 112),(R u112 Z2418 112)⟩,Z3294⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3575,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4412,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1818,Z5468,Z1818,Z1818⟩,⟨Z2667,(R (R Z7014 u6 6) u70 70),Z2667,Z2667⟩⟩,⟨⟨Z510,Z3783,Z510,Z510⟩,⟨Z1347,Z4568,Z1347,Z1347⟩,⟨(R u101 Z1995 101),Z5861,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),Z7297,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z718 u70 70),Z4090,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1502,Z5061,Z1502,Z1502⟩,⟨(R u112 (R u108 Z2266 108) 112),Z6610,(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨(R u121 Z3149 121),Z7699,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z918,Z4252,Z918,Z918⟩,⟨(R u91 Z1592 91),Z5276,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R u108 Z2480 108) 112),(R (R Z6943 u6 6) u70 70),(R u112 (R u108 Z2480 108) 112),(R u112 (R u108 Z2480 108) 112)⟩,Z3323⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3616,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1184,Z4446,Z1184,Z1184⟩,⟨(R u37 Z1874 37),Z5550,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R Z2775 u56 56),(R (R Z7036 u6 6) u70 70),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,⟨(R u91 Z1380 91),Z4602,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2112,(R (R Z6054 u6 6) u70 70),Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R Z7417 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z754,Z4130,Z754,Z754⟩,⟨Z1518,Z5092,Z1518,Z1518⟩,⟨(R u101 Z2317 101),(R (R Z6891 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,Z7771,Z3194,Z3194⟩⟩,⟨⟨(R u27 Z954 27),Z4280,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z5334,Z1635,Z1635⟩,⟨Z2553,(R (R (R Z6960 u6 6) u70 70) u85 85),Z2553,Z2553⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u116 116),Z4328,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5380,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2592,(R (R Z6982 u6 6) u70 70),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z447 65),Z3670,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1223 u56 56),Z4502,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1903 101),Z5695,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2833 120),Z7182,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z668,Z3879,Z668,Z668⟩,⟨(R u27 Z1401 27),Z4684,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2170,(R (R Z6090 u6 6) u70 70),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7502,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z783,Z4182,Z783,Z783⟩,⟨Z1542,Z5129,Z1542,Z1542⟩,⟨(R u112 Z2371 112),(R (R (R Z6913 u6 6) u70 70) u116 116),(R u112 Z2371 112),(R u112 Z2371 112)⟩,Z3259⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3538,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1104,Z4374,Z1104,Z1104⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R Z2644 u116 116),(R (R Z7000 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z488,Z3745,Z488,Z488⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4542,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1960 37),Z5778,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2901 120),Z7251,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z695 u6 6),Z4066,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1467,Z4911,Z1467,Z1467⟩,⟨(R u112 (R u108 Z2254 108) 112),(R Z6418 u85 85),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨(R u108 Z3094 108),Z7643,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4216,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5184,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u112 Z2465 112),(R (R Z6930 u6 6) u70 70),(R u112 Z2465 112),(R u112 Z2465 112)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3589,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1160,Z4419,Z1160,Z1160⟩,⟨Z1824,Z5473,Z1824,Z1824⟩,⟨(R u37 Z2703 37),(R (R Z7024 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3799,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1353,Z4578,Z1353,Z1353⟩,⟨(R u101 Z1999 101),(R (R Z6032 u6 6) u70 70),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),(R Z7330 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z723 u70 70),Z4102,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1506,Z5073,Z1506,Z1506⟩,⟨(R u108 Z2273 108),Z6626,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3160,Z7735,Z3160,Z3160⟩⟩,⟨⟨Z925,Z4258,Z925,Z925⟩,⟨Z1603,Z5315,Z1603,Z1603⟩,⟨(R u57 Z2490 57),(R (R Z6947 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3331⟩⟩,⟨⟨⟨Z352,Z3632,Z352,Z352⟩,⟨(R Z1196 u85 85),Z4458,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1883 37),Z5580,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2779 u56 56),Z7047,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u108 Z604 108),Z3840,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1384 91),Z4614,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2138 u44 44),(R (R Z6062 u6 6) u70 70),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2951 57),(R Z7421 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z761,Z4138,Z761,Z761⟩,⟨Z1524,Z5099,Z1524,Z1524⟩,⟨Z2329,(R (R Z6896 u6 6) u70 70),Z2329,Z2329⟩,⟨Z3202,(R Z7791 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u91 Z971 91),Z4292,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,Z5340,Z1643,Z1643⟩,⟨Z2561,(R (R (R Z6965 u6 6) u70 70) u85 85),Z2561,Z2561⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3439,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z982 91),Z4306,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,Z5353,Z1650,Z1650⟩,⟨Z2573,(R (R (R Z6970 u6 6) u70 70) u85 85),Z2573,Z2573⟩⟩,⟨⟨(R u8 Z363 8),Z3641,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1201,Z4468,Z1201,Z1201⟩,⟨(R u101 Z1891 101),Z5602,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2792 120),Z7073,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,⟨(R u91 Z1390 91),Z4628,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2148,(R (R Z6068 u6 6) u70 70),Z2148,Z2148⟩,⟨(R u57 Z2956 57),Z7432,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,⟨Z1530,Z5106,Z1530,Z1530⟩,⟨(R Z2350 u48 48),(R (R Z6901 u6 6) u70 70),(R Z2350 u48 48),(R Z2350 u48 48)⟩,⟨Z3207,Z7834,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z4338,Z1044,Z1044⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨Z2600,(R (R (R Z6988 u6 6) u70 70) u116 116),Z2600,Z2600⟩⟩,⟨⟨Z465,Z3707,Z465,Z465⟩,⟨(R u120 Z1236 120),Z4512,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1908 37),Z5716,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2845,Z7200,Z2845,Z2845⟩⟩,⟨⟨Z674,Z3890,Z674,Z674⟩,⟨(R u91 Z1423 91),Z4700,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2195 u44 44),(R (R Z6099 u6 6) u70 70),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7525,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4190,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1547,Z5146,Z1547,Z1547⟩,⟨(R Z2404 u48 48),(R (R Z6918 u6 6) u70 70),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,Z4386,Z1132,Z1132⟩,⟨Z1788,Z5451,Z1788,Z1788⟩,⟨Z2651,(R (R Z7006 u6 6) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z499,Z3754,Z499,Z499⟩,⟨Z1324,Z4551,Z1324,Z1324⟩,⟨(R u37 Z1971 37),Z5787,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z7261 u116 116),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨Z703,Z4076,Z703,Z703⟩,⟨(R Z1494 u85 85),Z5002,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2259 108),Z6552,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3112 57),Z7659,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z896,Z4232,Z896,Z896⟩,⟨(R u27 Z1572 27),Z5205,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u112 (R u108 Z2472 108) 112),(R (R Z6935 u6 6) u70 70),(R u112 (R u108 Z2472 108) 112),(R u112 (R u108 Z2472 108) 112)⟩,(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3596,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1170,Z4426,Z1170,Z1170⟩,⟨(R u4 Z1834 4),Z5497,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u101 Z2734 101),(R (R Z7029 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1358,Z4586,Z1358,Z1358⟩,⟨(R u120 Z2049 120),(R (R Z6040 u6 6) u70 70),(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2940 121),(R Z7358 u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z733,Z4116,Z733,Z733⟩,⟨Z1511,Z5083,Z1511,Z1511⟩,⟨(R u37 Z2294 37),(R (R Z6884 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3178,Z7754,Z3178,Z3178⟩⟩,⟨⟨Z932,Z4268,Z932,Z932⟩,⟨Z1627,Z5321,Z1627,Z1627⟩,⟨(R u121 Z2525 121),(R (R Z6953 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4314,Z1002,Z1002⟩,⟨Z1655,Z5362,Z1655,Z1655⟩,⟨Z2585,(R (R Z6974 u6 6) u70 70),Z2585,Z2585⟩⟩,⟨⟨(R u8 Z373 8),Z3649,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1206,Z4476,Z1206,Z1206⟩,⟨(R u101 Z1895 101),Z5653,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,Z7118,Z2804,Z2804⟩⟩,⟨⟨Z643,Z3864,Z643,Z643⟩,⟨Z1394,Z4642,Z1394,Z1394⟩,⟨(R u108 Z2157 108),(R (R Z6072 u6 6) u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),(R Z7475 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,⟨Z1535,Z5113,Z1535,Z1535⟩,⟨Z2354,(R (R Z6905 u6 6) u70 70),Z2354,Z2354⟩,Z3219⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3521,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1068,Z4352,Z1068,Z1068⟩,⟨Z1735,Z5411,Z1735,Z1735⟩,⟨Z2616,(R (R Z6992 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨Z475,Z3716,Z475,Z475⟩,⟨(R u120 Z1245 120),Z4520,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 Z1932 101),Z5759,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u120 Z2888 120),Z7210,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z681,Z4052,Z681,Z681⟩,⟨(R u91 Z1427 91),Z4708,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2201 108),Z6254,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3070,(R Z7573 u85 85),Z3070,Z3070⟩⟩,⟨⟨(R u112 Z813 112),Z4198,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1551,Z5154,Z1551,Z1551⟩,⟨(R u112 Z2414 112),(R (R Z6922 u6 6) u70 70),(R u112 Z2414 112),(R u112 Z2414 112)⟩,(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4402,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1813,Z5463,Z1813,Z1813⟩,⟨Z2661,(R (R Z7011 u6 6) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z507,Z3763,Z507,Z507⟩,⟨Z1331,Z4558,Z1331,Z1331⟩,⟨(R u101 Z1985 101),Z5855,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2926 57),(R Z7287 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z710,Z4084,Z710,Z710⟩,⟨(R Z1499 u85 85),Z5045,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2263 108),Z6572,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3137 121),(R Z7693 u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z906,Z4246,Z906,Z906⟩,⟨(R u91 Z1586 91),Z5271,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u112 Z2477 112),(R (R Z6940 u6 6) u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3317⟩⟩,⟨⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z1181,Z4434,Z1181,Z1181⟩,⟨(R u108 Z1849 108),Z5508,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2753,(R (R (R Z7033 u6 6) u70 70) u116 116),Z2753,Z2753⟩⟩,⟨⟨Z565,Z3821,Z565,Z565⟩,⟨(R u27 Z1377 27),Z4592,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2096 121),(R (R Z6048 u6 6) u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),(R Z7407 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z749,Z4124,Z749,Z749⟩,⟨Z1515,Z5089,Z1515,Z1515⟩,⟨(R u101 Z2311 101),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3188,(R Z7759 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z936,Z4275,Z936,Z936⟩,⟨Z1631,Z5326,Z1631,Z1631⟩,⟨Z2544,(R (R Z6957 u6 6) u70 70),Z2544,Z2544⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z4322,Z1016,Z1016⟩,⟨Z1659,Z5376,Z1659,Z1659⟩,⟨(R Z2589 u116 116),(R (R Z6979 u6 6) u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3665,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1213 8),Z4490,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1899 101),Z5669,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2829 u56 56),Z7140,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,⟨(R u27 Z1398 27),Z4674,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2161,(R (R Z6084 u6 6) u70 70),Z2161,Z2161⟩,⟨(R u121 Z2980 121),(R Z7491 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4170,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1539,Z5125,Z1539,Z1539⟩,⟨(R u112 Z2366 112),(R (R Z6909 u6 6) u70 70),(R u112 Z2366 112),(R u112 Z2366 112)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3530,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,Z4366,Z1099,Z1099⟩,⟨Z1759,Z5428,Z1759,Z1759⟩,⟨Z2639,(R (R (R Z6997 u6 6) u70 70) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4532,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1939 101),Z5774,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2895 120),Z7238,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z690,Z4060,Z690,Z690⟩,⟨Z1446,Z4730,Z1446,Z1446⟩,⟨(R u112 (R u108 Z2250 108) 112),Z6362,(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨(R Z3076 u44 44),(R Z7620 u85 85),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u112 Z822 112),Z4210,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u27 Z1558 27),Z5178,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,(R (R Z6927 u6 6) u70 70),Z2427,Z2427⟩,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3577,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1148,Z4414,Z1148,Z1148⟩,⟨Z1819,Z5470,Z1819,Z1819⟩,⟨(R Z2668 u56 56),(R (R Z7015 u6 6) u70 70),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z511,Z3784,Z511,Z511⟩,⟨Z1350,Z4569,Z1350,Z1350⟩,⟨(R u101 Z1996 101),Z5862,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),Z7298,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z719 u70 70),Z4092,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1503,Z5063,Z1503,Z1503⟩,⟨(R u112 (R u108 Z2267 108) 112),(R Z6614 u116 116),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,⟨(R u121 Z3150 121),(R Z7719 u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z920,Z4253,Z920,Z920⟩,⟨(R u91 Z1596 91),Z5301,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u112 Z2481 112),(R (R Z6944 u6 6) u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3325⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3617,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1193,Z4448,Z1193,Z1193⟩,⟨(R u37 Z1875 37),Z5563,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2776 u56 56),Z7037,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u108 Z595 108),Z3830,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1381 91),Z4604,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2117,(R (R Z6056 u6 6) u70 70),Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R Z7418 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z755,Z4132,Z755,Z755⟩,⟨Z1519,Z5093,Z1519,Z1519⟩,⟨(R u101 Z2320 101),(R (R Z6892 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3199,Z7773,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z964 91),Z4282,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1636,Z5337,Z1636,Z1636⟩,⟨Z2554,(R (R (R Z6961 u6 6) u70 70) u85 85),Z2554,Z2554⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1038 u68 68) u116 116),Z4330,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5381,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2593 u116 116),(R (R Z6983 u6 6) u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3689,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1229,Z4504,Z1229,Z1229⟩,⟨(R u101 Z1904 101),Z5696,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2837 120),Z7188,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z669,Z3880,Z669,Z669⟩,⟨(R u27 Z1403 27),Z4686,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2181,(R (R Z6092 u6 6) u70 70),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7504,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4183,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1543,Z5132,Z1543,Z1543⟩,⟨Z2380,(R (R Z6914 u6 6) u70 70),Z2380,Z2380⟩,Z3260⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,⟨Z1106,Z4378,Z1106,Z1106⟩,⟨Z1763,Z5441,Z1763,Z1763⟩,⟨(R Z2645 u116 116),(R (R Z7001 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z491,Z3746,Z491,Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4544,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1961 37),Z5780,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2905 120),(R Z7253 u116 116),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z696 u6 6),Z4068,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1469,Z4915,Z1469,Z1469⟩,⟨(R u112 (R u108 Z2255 108) 112),Z6512,(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨(R Z3100 u116 116),Z7644,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u65 Z866 65),Z4218,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5190,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u112 (R u108 Z2466 108) 112),(R (R Z6931 u6 6) u70 70),(R u112 (R u108 Z2466 108) 112),(R u112 (R u108 Z2466 108) 112)⟩,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3591,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1162,Z4420,Z1162,Z1162⟩,⟨(R u4 Z1825 4),Z5478,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u37 Z2710 37),(R (R Z7025 u6 6) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3810,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1354,Z4580,Z1354,Z1354⟩,⟨(R u101 Z2000 101),(R (R Z6033 u6 6) u70 70),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),Z7338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,⟨Z1507,Z5074,Z1507,Z1507⟩,⟨Z2276,Z6672,Z2276,Z2276⟩,⟨Z3168,(R Z7737 u116 116),Z3168,Z3168⟩⟩,⟨⟨Z927,Z4260,Z927,Z927⟩,⟨Z1606,Z5316,Z1606,Z1606⟩,⟨(R u57 Z2493 57),(R (R Z6948 u6 6) u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3333⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3633,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R Z1197 u85 85),Z4460,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1885 37),Z5584,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2780 120),(R Z7049 u116 116),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3841,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1385 91),Z4616,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2140 u44 44),(R (R Z6064 u6 6) u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2952 57),Z7424,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4140,Z764,Z764⟩,⟨Z1526,Z5100,Z1526,Z1526⟩,⟨Z2335,(R (R (R Z6897 u6 6) u70 70) u116 116),Z2335,Z2335⟩,⟨Z3203,(R Z7793 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u91 Z973 91),Z4294,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,Z5341,Z1644,Z1644⟩,⟨Z2562,(R (R (R Z6966 u6 6) u70 70) u85 85),Z2562,Z2562⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z4308,Z985,Z985⟩,⟨Z1652,Z5357,Z1652,Z1652⟩,⟨Z2574,(R (R Z6971 u6 6) u70 70),Z2574,Z2574⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3642,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1202,Z4470,Z1202,Z1202⟩,⟨(R u101 Z1892 101),Z5606,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2793 120),Z7074,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z639,Z3861,Z639,Z639⟩,⟨(R u91 Z1391 91),Z4630,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2150,(R (R Z6069 u6 6) u70 70),Z2150,Z2150⟩,⟨(R u121 Z2973 121),Z7448,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z772,Z4150,Z772,Z772⟩,⟨Z1531,Z5107,Z1531,Z1531⟩,⟨(R Z2351 u48 48),(R (R Z6902 u6 6) u70 70),(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨Z3208,(R Z7839 u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,Z4346,Z1063,Z1063⟩,⟨Z1726,Z5407,Z1726,Z1726⟩,⟨Z2601,(R (R Z6989 u6 6) u70 70),Z2601,Z2601⟩⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨Z1238,Z4514,Z1238,Z1238⟩,⟨(R u37 Z1910 37),Z5741,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2850,Z7203,Z2850,Z2850⟩⟩,⟨⟨Z675,Z3934,Z675,Z675⟩,⟨(R u91 Z1424 91),Z4702,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2197 108),(R (R Z6100 u6 6) u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7527 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u112 Z807 112),Z4192,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1548,Z5149,Z1548,Z1548⟩,⟨(R Z2406 u48 48),(R (R (R Z6919 u6 6) u70 70) u85 85),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,Z4388,Z1134,Z1134⟩,⟨Z1801,Z5452,Z1801,Z1801⟩,⟨Z2655,(R (R Z7007 u6 6) u70 70),Z2655,Z2655⟩⟩,⟨⟨Z501,Z3755,Z501,Z501⟩,⟨Z1327,Z4552,Z1327,Z1327⟩,⟨(R u37 Z1972 37),Z5788,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R Z2911 u116 116) 120),Z7263,(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨Z704,Z4078,Z704,Z704⟩,⟨(R Z1495 u85 85),Z5011,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R Z6556 u116 116),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨(R u57 Z3118 57),(R Z7663 u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z898,Z4234,Z898,Z898⟩,⟨(R u91 Z1580 91),Z5212,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 (R u108 Z2473 108) 112),(R (R Z6936 u6 6) u70 70),(R u112 (R u108 Z2473 108) 112),(R u112 (R u108 Z2473 108) 112)⟩,(R u120 (R u112 Z3307 112) 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3598,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1173,Z4428,Z1173,Z1173⟩,⟨(R u4 Z1837 4),Z5500,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u101 Z2738 101),(R (R Z7030 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),Z4587,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u120 (R u112 Z2051 112) 120),(R (R Z6042 u6 6) u70 70),(R u120 (R u112 Z2051 112) 120),(R u120 (R u112 Z2051 112) 120)⟩,⟨(R u121 Z2941 121),Z7372,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z739,Z4118,Z739,Z739⟩,⟨Z1512,Z5085,Z1512,Z1512⟩,⟨(R u37 Z2296 37),(R (R Z6885 u6 6) u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3180,Z7756,Z3180,Z3180⟩⟩,⟨⟨Z933,Z4270,Z933,Z933⟩,⟨Z1628,Z5322,Z1628,Z1628⟩,⟨(R u121 Z2529 121),(R (R Z6954 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z1005 4),Z4316,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1656,Z5363,Z1656,Z1656⟩,⟨Z2586,(R (R Z6976 u6 6) u70 70),Z2586,Z2586⟩⟩,⟨⟨Z406,Z3651,Z406,Z406⟩,⟨(R u8 Z1207 8),Z4478,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1896 101),Z5661,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,Z7128,Z2806,Z2806⟩⟩,⟨⟨Z645,Z3866,Z645,Z645⟩,⟨(R u27 Z1395 27),Z4644,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2158 108),(R (R Z6078 u6 6) u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2977 121),Z7477,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,⟨Z1536,Z5114,Z1536,Z1536⟩,⟨(R Z2355 u48 48),(R (R Z6906 u6 6) u70 70),(R Z2355 u48 48),(R Z2355 u48 48)⟩,Z3220⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z4358,Z1095,Z1095⟩,⟨Z1737,Z5415,Z1737,Z1737⟩,⟨Z2618,(R (R Z6993 u6 6) u70 70),Z2618,Z2618⟩⟩,⟨⟨Z477,Z3718,Z477,Z477⟩,⟨(R Z1248 u72 72),Z4522,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1934 101),Z5760,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2889 120),(R Z7211 u116 116),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z683,Z4054,Z683,Z683⟩,⟨(R u91 Z1428 91),Z4724,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2203 108),Z6301,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3073 u44 44),(R Z7588 u85 85),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z815,Z4202,Z815,Z815⟩,⟨Z1552,Z5155,Z1552,Z1552⟩,⟨(R u112 Z2415 112),(R (R Z6923 u6 6) u70 70),(R u112 Z2415 112),(R u112 Z2415 112)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4404,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1814,Z5465,Z1814,Z1814⟩,⟨Z2662,(R (R (R Z7012 u6 6) u70 70) u116 116),Z2662,Z2662⟩⟩,⟨⟨Z508,Z3776,Z508,Z508⟩,⟨Z1344,Z4560,Z1344,Z1344⟩,⟨(R u101 Z1987 101),Z5856,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2927 57),(R Z7294 u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z713,Z4086,Z713,Z713⟩,⟨Z1500,Z5057,Z1500,Z1500⟩,⟨(R u108 Z2264 108),Z6590,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3138 121),Z7695,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z907,Z4248,Z907,Z907⟩,⟨(R u91 Z1590 91),Z5272,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 (R u108 Z2478 108) 112),(R (R Z6941 u6 6) u70 70),(R u112 (R u108 Z2478 108) 112),(R u112 (R u108 Z2478 108) 112)⟩,Z3319⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3614,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1182,Z4436,Z1182,Z1182⟩,⟨(R u108 Z1855 108),Z5529,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2771,(R (R Z7034 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u4 Z576 4),Z3822,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1378 91),Z4598,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2100 121),(R (R (R Z6050 u6 6) u70 70) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R Z7411 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z752,Z4126,Z752,Z752⟩,⟨Z1516,Z5090,Z1516,Z1516⟩,⟨(R u101 Z2313 101),(R (R Z6889 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3192,(R Z7763 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u27 Z941 27),Z4276,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1632,Z5328,Z1632,Z1632⟩,⟨Z2547,(R (R Z6958 u6 6) u70 70),Z2547,Z2547⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1026,Z4324,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5377,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2590 u116 116),(R (R Z6980 u6 6) u70 70),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3666,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1215 8),Z4492,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1901 101),Z5671,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2830 u56 56),Z7173,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z665,Z3875,Z665,Z665⟩,⟨(R u27 Z1399 27),Z4676,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2162,(R (R (R Z6086 u6 6) u70 70) u116 116),Z2162,Z2162⟩,⟨(R u121 Z2981 121),(R Z7493 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z780,Z4178,Z780,Z780⟩,⟨Z1540,Z5127,Z1540,Z1540⟩,⟨(R u112 Z2367 112),(R (R Z6911 u6 6) u70 70),(R u112 Z2367 112),(R u112 Z2367 112)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,Z4368,Z1100,Z1100⟩,⟨Z1760,Z5430,Z1760,Z1760⟩,⟨(R Z2641 u116 116),(R (R Z6998 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z484,Z3742,Z484,Z484⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4534,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z1957 u70 70),Z5776,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u120 Z2899 120),(R Z7244 u116 116),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z692 u6 6),Z4062,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1447,Z4732,Z1447,Z1447⟩,⟨(R u108 Z2252 108),Z6370,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3077 u44 44),(R (R Z7628 u85 85) u116 116),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z824 u72 72),Z4212,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1559 27),Z5180,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2434,(R (R (R Z6928 u6 6) u70 70) u116 116),Z2434,Z2434⟩,Z3297⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3578,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1151,Z4416,Z1151,Z1151⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R Z2670 u56 56),(R (R Z7022 u6 6) u70 70),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z512,Z3786,Z512,Z512⟩,⟨Z1351,Z4570,Z1351,Z1351⟩,⟨(R u101 Z1997 101),(R (R Z5879 u6 6) u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),Z7299,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4098,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1504,Z5067,Z1504,Z1504⟩,⟨(R u112 (R u108 Z2268 108) 112),Z6618,(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,⟨Z3155,Z7721,Z3155,Z3155⟩⟩,⟨⟨Z922,Z4254,Z922,Z922⟩,⟨(R u91 Z1597 91),Z5313,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2485 112),(R (R Z6945 u6 6) u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3326⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3619,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1194,Z4450,Z1194,Z1194⟩,⟨(R u37 Z1876 37),Z5574,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2777 u56 56),Z7038,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3833,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1382 91),Z4610,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2122,(R (R Z6058 u6 6) u70 70),Z2122,Z2122⟩,⟨(R u57 Z2949 57),(R (R Z7419 u85 85) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z758,Z4134,Z758,Z758⟩,⟨Z1520,Z5096,Z1520,Z1520⟩,⟨(R u101 Z2322 101),(R (R Z6893 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3200,Z7775,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z967 91),Z4284,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,Z5338,Z1640,Z1640⟩,⟨Z2557,(R (R (R Z6962 u6 6) u70 70) u85 85),Z2557,Z2557⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4332,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5387,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,(R (R Z6984 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨Z455,Z3690,Z455,Z455⟩,⟨(R u120 Z1231 120),Z4506,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1905,Z5699,Z1905,Z1905⟩,⟨(R u120 Z2838 120),Z7192,(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z670,Z3881,Z670,Z670⟩,⟨(R u27 Z1404 27),Z4688,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2191 u44 44),(R (R Z6094 u6 6) u70 70),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7512,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4184,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1544,Z5135,Z1544,Z1544⟩,⟨Z2382,(R (R Z6915 u6 6) u70 70),Z2382,Z2382⟩,Z3262⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3540,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,Z4380,Z1108,Z1108⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨Z2646,(R (R Z7003 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z492,Z3747,Z492,Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4546,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1962 37),Z5781,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 (R Z2906 u116 116) 120),Z7254,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z698,Z4070,Z698,Z698⟩,⟨Z1470,Z4919,Z1470,Z1470⟩,⟨(R u112 (R u108 Z2256 108) 112),Z6536,(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,⟨Z3105,(R Z7648 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z878 u85 85),Z4220,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1566 27),Z5192,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 (R u108 Z2467 108) 112),(R (R Z6932 u6 6) u70 70),(R u112 (R u108 Z2467 108) 112),(R u112 (R u108 Z2467 108) 112)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3593,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1163,Z4422,Z1163,Z1163⟩,⟨(R u4 Z1828 4),Z5480,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u37 Z2716 37),(R (R Z7026 u6 6) u70 70),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3811,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1355,Z4582,Z1355,Z1355⟩,⟨Z2011,(R (R Z6034 u6 6) u70 70),Z2011,Z2011⟩,⟨(R u121 Z2936 121),Z7341,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z726,Z4110,Z726,Z726⟩,⟨Z1508,Z5076,Z1508,Z1508⟩,⟨(R u37 Z2278 37),(R Z6690 u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3172,Z7739,Z3172,Z3172⟩⟩,⟨⟨Z929,Z4262,Z929,Z929⟩,⟨Z1621,Z5317,Z1621,Z1621⟩,⟨(R u121 Z2516 121),(R (R Z6949 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3335⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z3635,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R Z1198 u85 85),Z4464,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1888 37),Z5587,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2781 120),Z7066,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3854,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1387 91),Z4618,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2141 u44 44),(R (R Z6065 u6 6) u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2953 57),Z7425,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,Z4142,Z765,Z765⟩,⟨Z1527,Z5101,Z1527,Z1527⟩,⟨Z2346,(R (R Z6898 u6 6) u70 70),Z2346,Z2346⟩,⟨Z3204,(R Z7812 u116 116),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z977 91),Z4296,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z5342,Z1646,Z1646⟩,⟨Z2563,(R (R (R (R Z6967 u6 6) u70 70) u85 85) u116 116),Z2563,Z2563⟩,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30923 ok30923)
