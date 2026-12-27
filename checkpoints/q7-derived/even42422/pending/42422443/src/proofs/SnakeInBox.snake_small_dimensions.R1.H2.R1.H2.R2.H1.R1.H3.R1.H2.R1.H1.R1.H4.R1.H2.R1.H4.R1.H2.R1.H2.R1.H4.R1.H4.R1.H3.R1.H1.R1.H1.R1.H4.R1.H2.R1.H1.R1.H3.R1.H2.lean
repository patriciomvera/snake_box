import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s19387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8191075019440519381000) (lf 57349) (lf 57349)) (lf 828759099802173576) (lf 14967038103) (lf 8658083965)) (node (node (lf 1171471) (lf 8191237151226128269324) (lf 1171471) (lf 1171471)) (lf 1564851) (lf 105785658228184424664121374) (lf 3195229)) (node (node (lf 120409073885339) (lf 129754989428796) (lf 120409073885339) (lf 120409073885339)) (lf 864795044787683484) (lf 1925347) (lf 1008922874427998292)) (node (node (lf 35736342749209) (lf 7231916400593078714404) (lf 35736342749209) (lf 35736342749209)) (lf 5436399685) (lf 16443416757) (lf 16577036300))) (node (node (node (lf 1597603) (lf 882780299124572168) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 136354475983060) (lf 141304224555201)) (node (node (lf 88520417992841) (lf 96766553096206) (lf 88520417992841) (lf 88520417992841)) (lf 16711688377) (lf 70925010329693) (lf 3375485)) (node (node (lf 51129505521677) (lf 6936696432321592819738) (lf 51129505521677) (lf 51129505521677)) (lf 17114325167) (lf 140203773255855) (lf 810733698323677212)) (node (node (lf 123708011454621) (lf 8117459201921619902512) (lf 123708011454621) (lf 123708011454621)) (lf 1925325) (lf 16980599003) (lf 98416626106394))) (node (node (node (lf 10134560903) (lf 87970325725196) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 14967070875) (lf 3326223)) (node (node (lf 945853788618670227) (lf 999877188910710798) (lf 945853788618670227) (lf 945853788618670227)) (lf 9224227824150620029082) (lf 1153045214564941984) (lf 1008892088102420508)) (node (node (lf 8117414157133615939724) (lf 1062934181703188506) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557105825) (lf 892977) (lf 864777994169057310)) (node (node (lf 1351717) (lf 8191345268403510935620) (lf 1351717) (lf 1351717)) (lf 6375989319) (lf 141304224768189) (lf 108863664291910))) (node (node (node (lf 756688309476966532) (lf 7231844329804901122060) (lf 756688309476966532) (lf 756688309476966532)) (lf 1532083) (lf 121510733455517) (lf 3309873)) (node (node (lf 10805780631) (lf 120957017227296) (lf 10805780631) (lf 10805780631)) (lf 68723839311917) (lf 1099008066820014244) (lf 98965710602284)) (node (node (lf 122606352326799) (lf 8117450185926272122912) (lf 122606352326799) (lf 122606352326799)) (lf 1728707) (lf 2056403) (lf 1135012667535654956)) (node (node (lf 11745435815) (lf 1153051255569743952) (lf 11745435815) (lf 11745435815)) (lf 14430134419) (lf 9445872513899808129212) (lf 7305550239107557474312)))) (node (node (node (node (lf 286727) (lf 6936714436824497684488) (lf 286727) (lf 286727)) (lf 15704998062) (lf 118211661586583) (lf 8658083905)) (node (node (lf 9961593105864873598986) (lf 8707754992490189996044) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564823) (lf 140202833862815) (lf 3211615)) (node (node (lf 981871590655615122) (lf 129755526299716) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429913244) (lf 139104127639781) (lf 1135030261064368224)) (node (node (lf 10625756967207516225564) (lf 8117450188125295378468) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 5436399625) (lf 2040055) (lf 1112518859728715788))) (node (node (node (lf 4630618117) (lf 891787498379329544) (lf 4630618117) (lf 4630618117)) (lf 11879702671) (lf 136354475983000) (lf 1157564759124213952)) (node (node (lf 97316510998665) (lf 720654011073822734) (lf 97316510998665) (lf 97316510998665)) (lf 9150449853405299277976) (lf 70925010329633) (lf 3539327)) (node (node (lf 103914654638235) (lf 8191093043734633545754) (lf 103914654638235) (lf 103914654638235)) (lf 70922862567473) (lf 1144045712696787118) (lf 6862999529118679597084)) (node (node (lf 123708011454609) (lf 8191345257408394657840) (lf 123708011454609) (lf 123708011454609)) (lf 1794243) (lf 17114816699) (lf 135800424103968))) (node (node (node (lf 11208351879) (lf 9395896332) (lf 11208351879) (lf 11208351879)) (lf 1369129474381430828) (lf 1810525) (lf 3277083)) (node (node (lf 10671562903) (lf 9445795893325266255886) (lf 10671562903) (lf 10671562903)) (lf 35738222026781) (lf 8634112179769926238370) (lf 1134992877669023772)) (node (node (lf 18144022454287) (lf 7231862355198526914592) (lf 18144022454287) (lf 18144022454287)) (lf 141300197695665) (lf 663601) (lf 136352328122432)) (node (node (lf 1315079681447600132) (lf 1062958370958999622) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 7449731087) (lf 141304224719069) (lf 135804450734160))) (node (node (node (lf 122891) (lf 8707583855704349605900) (lf 122891) (lf 122891)) (lf 103916265447589) (lf 9298167940976811344028) (lf 3522875)) (node (node (lf 12416458905) (lf 11006509092) (lf 12416458905) (lf 12416458905)) (lf 68723570810909) (lf 1108016365720846502) (lf 15436218412)) (node (node (lf 105014032031887) (lf 999887084515360800) (lf 105014032031887) (lf 105014032031887)) (lf 125908377247941) (lf 9224480056518695862450) (lf 9298023806540972556346)) (node (node (lf 15503581351) (lf 9445795936206219739228) (lf 15503581351) (lf 15503581351)) (lf 14832804051) (lf 70927023726687) (lf 90169080578056)))) (node (node (node (node (lf 1106053) (lf 7231916385199915925512) (lf 1106053) (lf 1106053)) (lf 26941055082509) (lf 14430150809) (lf 8657838145)) (node (node (lf 783713206245908614) (lf 1071933684510752780) (lf 783713206245908614) (lf 783713206245908614)) (lf 9076653869361316282518) (lf 9371954918371161194702) (lf 3178861)) (node (node (lf 1286173) (lf 122059079008326) (lf 1286173) (lf 1286173)) (lf 12953575611) (lf 130307833233612) (lf 7084252369413516525592)) (node (node (lf 106113677910169) (lf 999889283538616356) (lf 106113677910169) (lf 106113677910169)) (lf 663561) (lf 17249018101) (lf 16577151002))) (node (node (node (lf 13221568645) (lf 990866690986868744) (lf 13221568645) (lf 13221568645)) (lf 105015240155279) (lf 6241869851) (lf 3195149)) (node (node (lf 792713258540826760) (lf 8707601871202370748430) (lf 792713258540826760) (lf 792713258540826760)) (lf 11585104750433446281242) (lf 70925010214945) (lf 16644882627)) (node (node (lf 121508719730843) (lf 8117414153830718210074) (lf 121508719730843) (lf 121508719730843)) (lf 106115691421857) (lf 8657952877) (lf 9298023790048298139676)) (node (node (lf 8265006124671624741008) (lf 8707746011679214305340) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14832738501) (lf 70926889492573) (lf 98418102501424))) (node (node (node (lf 7305658333200028598407) (lf 6936669403027247153164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 864788446912512144) (lf 68725987057693) (lf 3178785)) (node (node (lf 14429642899) (lf 10335420442) (lf 14429642899) (lf 14429642899)) (lf 68723570860085) (lf 134706081079493) (lf 136350046224414)) (node (node (lf 86441664369572614550798358) (lf 8707601881097975398432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9445602264933595545776) (lf 2056437) (lf 138555109474428)) (node (node (lf 125906229469349) (lf 8781713137456840015942) (lf 125906229469349) (lf 125906229469349)) (lf 16040845519) (lf 141304224522429) (lf 130853897093200))) (node (node (node (lf 1206988890263601156) (lf 7231916387398939181068) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1098981675520925874) (lf 1826911) (lf 3227973)) (node (node (lf 32437673631771) (lf 11811815472) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 7449976939) (lf 864790094165835828)) (node (node (lf 8191210140627843104918) (lf 8191345248612301635616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1026937276495052932) (lf 16980582645) (lf 1144050657679884352)) (node (lf 97318121824393) (lf 16443416773) (lf 141304358887615) (lf 129751499767816)))) (node (node (node (node (lf 1335431) (lf 8191147077034557440008) (lf 1335431) (lf 1335431)) (lf 33538124849165) (lf 16711950549) (lf 141304358969537)) (node (node (lf 927837191354310790) (lf 8781713105571002810380) (lf 927837191354310790) (lf 927837191354310790)) (lf 12416622745) (lf 9371954918370892693662) (lf 3252619)) (node (node (lf 33537051025421) (lf 15838576720) (lf 33537051025421) (lf 33537051025421)) (lf 12819325103) (lf 1957999) (lf 8264852999531353325596)) (node (node (lf 106113677893785) (lf 8117450194722365145136) (lf 106113677893785) (lf 106113677893785)) (lf 12175328519692063621130) (lf 8389615675) (lf 16577691740))) (node (node (node (lf 1105927) (lf 1152996279988125704) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 16846135515) (lf 3326221)) (node (node (lf 1204243) (lf 882783597659455502) (lf 1204243) (lf 1204243)) (lf 16845873339) (lf 17248821469) (lf 85771571003420)) (node (node (lf 121508719730829) (lf 9445615755937240875034) (lf 121508719730829) (lf 121508719730829)) (lf 141300197744801) (lf 909393) (lf 136354743943196)) (node (node (lf 1351843) (lf 990899676335702084) (lf 1351843) (lf 1351843)) (lf 14832738445) (lf 114852675792889672658288700) (lf 135802840023108))) (node (node (node (lf 92919001391241) (lf 8191048000041778364428) (lf 92919001391241) (lf 92919001391241)) (lf 105564995911824) (lf 12839492374438441861148) (lf 3178789)) (node (node (lf 7895918115861830975622) (lf 103364830920736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738221977645) (lf 1099008066820260036) (lf 117659019640918)) (node (node (lf 122606352326811) (lf 8191147090228696973344) (lf 122606352326811) (lf 122606352326811)) (lf 9445602263833815416992) (lf 2023651) (lf 864790088797028396)) (node (node (lf 1026919682362613922) (lf 1062970465587003472) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14430150867) (lf 139104127525053) (lf 9445363544462503018504))) (node (node (node (lf 918820095555379332) (lf 7231970430594467725324) (lf 918820095555379332) (lf 918820095555379332)) (lf 1564857) (lf 69825364418591) (lf 3293515)) (node (node (lf 85232590957989897477251082) (lf 140749300564016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 139100906021021) (lf 1941739) (lf 1135009370343440442)) (node (node (lf 1318945) (lf 9445732852826087604256) (lf 1318945) (lf 1318945)) (lf 963883583311200390) (lf 16980549845) (lf 1112477078017802248)) (node (lf 101716705222793) (lf 12618104422856248672278) (lf 9445881521099734106302) (lf 7305604282303086018568))))) (node (node (node (node (node (lf 155653) (lf 8707583853505326350344) (lf 155653) (lf 155653)) (lf 828759099802157192) (lf 14430036119) (lf 70927023841377)) (node (node (lf 9961448981879698046982) (lf 8707745985290935238668) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1466535) (lf 105785658223678075989245982) (lf 3277149)) (node (node (lf 102815008776339) (lf 140750105870396) (lf 102815008776339) (lf 102815008776339)) (lf 1135012671898730676) (lf 2056427) (lf 136353670103124)) (node (node (lf 53328528793625) (lf 7305703376888051138596) (lf 53328528793625) (lf 53328528793625)) (lf 581701) (lf 9298276040562678857908) (lf 1112477078286237708))) (node (node (node (lf 873787397950718084) (lf 8117450172732132589576) (lf 873787397950718084) (lf 873787397950718084)) (lf 61026184060943) (lf 123159665344664) (lf 1157564759124410592)) (node (node (lf 97316511015049) (lf 9530114062) (lf 97316511015049) (lf 97316511015049)) (lf 12416524441) (lf 53332690051105) (lf 3416479)) (node (node (lf 51131384602653) (lf 720660608143589402) (lf 51131384602653) (lf 51131384602653)) (lf 17114325151) (lf 1144045712696983758) (lf 837755296490553372)) (node (node (lf 106113677861009) (lf 990888681219424304) (lf 106113677861009) (lf 106113677861009)) (lf 1695939) (lf 16980598971) (lf 135800021450778))) (node (node (node (lf 11208302727) (lf 96766418878476) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 14698569883) (lf 3408153)) (node (node (lf 2080579607) (lf 1152999578523009038) (lf 2080579607) (lf 2080579607)) (lf 1548349) (lf 15504023779) (lf 125354795728924)) (node (node (lf 990895282651873420) (lf 1071941381092147226) (lf 990895282651873420) (lf 990895282651873420)) (lf 141300197728433) (lf 7315529777) (lf 136350045405214)) (node (node (lf 10773132750418740527108) (lf 9445732872617296904260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5302181903) (lf 139105067180253) (lf 135802974240838))) (node (node (node (lf 756688309946753158) (lf 720652911562194956) (lf 756688309946753158) (lf 756688309946753158)) (lf 1466531) (lf 139103053766813) (lf 3391797)) (node (node (lf 10268893321) (lf 129753110380576) (lf 10268893321) (lf 10268893321)) (lf 68723839311901) (lf 131407143526599) (lf 102264245534764)) (node (node (lf 122608365609119) (lf 8191237162221244547104) (lf 122608365609119) (lf 122608365609119)) (lf 1859779) (lf 2056371) (lf 7084387492795500675124)) (node (node (lf 15503532199) (lf 1153052355081388112) (lf 15503532199) (lf 15503532199)) (lf 14698569875) (lf 9335178535360133824700) (lf 639585919246123016)))) (node (node (node (node (lf 548871) (lf 7231862342004387381256) (lf 548871) (lf 548871)) (lf 15704998050) (lf 9076798001593970114710) (lf 8658067553)) (node (node (lf 81605370723245044522893318) (lf 990868890010124300) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 2023615) (lf 140202699612375) (lf 3277151)) (node (node (lf 981886983952629915) (lf 130855037943876) (lf 981886983952629915) (lf 981886983952629915)) (lf 1135012671898681500) (lf 139104127590605) (lf 16644866192)) (node (node (lf 88521357631633) (lf 8191237164420267802660) (lf 88521357631633) (lf 88521357631633)) (lf 581641) (lf 2089207) (lf 1112496869630050318))) (node (node (node (lf 4630814725) (lf 8117459179931387346952) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 136354475966616) (lf 1157564758855778496)) (node (node (lf 97317584773261) (lf 8707583856803861233678) (lf 97317584773261) (lf 97317584773261)) (lf 1531963) (lf 70925010313297) (lf 85771571191836)) (node (node (lf 121506840682651) (lf 792718202181648410) (lf 121506840682651) (lf 121506840682651)) (lf 70922862567457) (lf 1144045712428351662) (lf 7084360458003596869660)) (node (node (lf 7084274890716363292816) (lf 8707863098672456384560) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1925315) (lf 16846119099) (lf 1112519960582537248))) (node (node (node (lf 13355835527) (lf 120955675049996) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 53332555817045) (lf 3326235)) (node (node (lf 10268893319) (lf 87971265249306) (lf 10268893319) (lf 10268893319)) (lf 68723839311931) (lf 130307497681093) (lf 1144000076923781148)) (node (node (lf 52229017165851) (lf 738678305187987488) (lf 52229017165851) (lf 52229017165851)) (lf 141300197695649) (lf 8657707057) (lf 136353670299732)) (node (node (lf 99517145063587) (lf 1071965570347958342) (lf 99517145063587) (lf 99517145063587)) (lf 14966972615) (lf 141304224719037) (lf 122057803939920))) (node (node (node (lf 221195) (lf 6493992581253686394892) (lf 221195) (lf 221195)) (lf 134702859460773) (lf 9298167940976811278492) (lf 3309885)) (node (node (lf 12416393353) (lf 103365904662576) (lf 12416393353) (lf 12416393353)) (lf 68723570745373) (lf 1108012517094375590) (lf 16644177964)) (node (node (lf 122606218076303) (lf 1062937480238071840) (lf 122606218076303) (lf 122606218076303)) (lf 1026937276964839618) (lf 2007157) (lf 1117009268303364154)) (node (node (lf 8486285992611741450374) (lf 8781713150650979549278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295916741) (lf 115457138711704186634747966) (lf 96766150443016)))) (node (node (node (node (lf 1204357) (lf 7305703361494888349704) (lf 1204357) (lf 1204357)) (lf 33538393350157) (lf 16711950551) (lf 141304359002361)) (node (node (lf 927828394321764486) (lf 1152998479011381260) (lf 927828394321764486) (lf 927828394321764486)) (lf 3825639449) (lf 8265145767599913156766) (lf 3195245)) (node (node (lf 18143888236557) (lf 129755660517446) (lf 18143888236557) (lf 18143888236557)) (lf 12953575599) (lf 138554371817676) (lf 8264843990133075312664)) (node (node (lf 106113677910161) (lf 1153011673150914596) (lf 106113677910161) (lf 106113677910161)) (lf 745551) (lf 16712114361) (lf 16577200160))) (node (node (node (lf 11074117765) (lf 999873890375827464) (lf 11074117765) (lf 11074117765)) (lf 131404458762415) (lf 6376087579) (lf 3244301)) (node (node (lf 792721505079378060) (lf 7231916388498450808846) (lf 792721505079378060) (lf 792721505079378060)) (lf 12819341499) (lf 15101321437) (lf 864774701003046936)) (node (node (lf 103914654638221) (lf 882790194729222170) (lf 103914654638221) (lf 103914654638221)) (lf 141300197744829) (lf 7449976913) (lf 8265105201110486532124)) (node (node (lf 8265006124671490523280) (lf 8707854098070271393852) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 15906480325) (lf 70926889492541) (lf 135801497845808))) (node (node (node (lf 1122313) (lf 7231817308207136849932) (lf 1122313) (lf 1122313)) (lf 105564995961000) (lf 68725718556701) (lf 3211553)) (node (node (lf 10671546503) (lf 120956614574106) (lf 10671546503) (lf 10671546503)) (lf 33539064438813) (lf 134706081079461) (lf 11275468844)) (node (node (lf 88521357615255) (lf 7231916398394055458848) (lf 88521357615255) (lf 88521357615255)) (lf 9445602264933595545760) (lf 2007267) (lf 139654621102206)) (node (node (lf 125905424130181) (lf 9445795924111591833670) (lf 125905424130181) (lf 125905424130181)) (lf 14966972559) (lf 139104664527069) (lf 135805658841168))) (node (node (node (lf 1206988891270258698) (lf 7305703363693911605260) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1098979476296319140) (lf 69825498701911) (lf 3162443)) (node (node (lf 32437673615379) (lf 122057602613296) (lf 32437673615379) (lf 32437673615379)) (lf 139101174472891) (lf 16040960235) (lf 1135006071808557108)) (node (node (lf 8191210140627843104910) (lf 8707854082677108604960) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8412670172895966150788) (lf 16712114405) (lf 1135043460572610656)) (node (lf 101716705222821) (lf 134705007206597) (lf 140204578824415) (lf 130851011411976)))) (node (node (node (node (lf 1597575) (lf 7231970428395444469768) (lf 1597575) (lf 1597575)) (lf 59927477723173) (lf 15101239449) (lf 141304358772929)) (node (node (lf 79724190736521) (lf 9445795892225754628108) (lf 79724190736521) (lf 79724190736521)) (lf 16711622837) (lf 9371950412022486253726) (lf 3449251)) (node (node (lf 51129237069837) (lf 15972810832) (lf 51129237069837) (lf 51129237069837)) (lf 12819325087) (lf 8523735087) (lf 9371657643955939688476)) (node (node (lf 123705863938201) (lf 8191237171017337569328) (lf 123705863938201) (lf 123705863938201)) (lf 1695949) (lf 8523833403) (lf 15839158380))) (node (node (node (lf 1006706695) (lf 7231763265011608305676) (lf 1006706695) (lf 1006706695)) (lf 16040452239) (lf 14832853147) (lf 3162383)) (node (node (lf 10403111059) (lf 8191237152325639897102) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 15101304993) (lf 810733704497758236)) (node (node (lf 846764701413228684) (lf 891797393983979546) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557171377) (lf 909361) (lf 1144050655263965212)) (node (node (lf 15235063971) (lf 999906875724660804) (lf 15235063971) (lf 15235063971)) (lf 15906480269) (lf 114852565098911132447113276) (lf 1062957276212330564))) (node (node (node (lf 6198790635083801870468) (lf 6051252709085342334988) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 434227) (lf 12839492374438441811996) (lf 3195173)) (node (node (lf 1253401) (lf 107762877497376) (lf 1253401) (lf 1253401)) (lf 35738221977629) (lf 1099008066820260004) (lf 123156577779808)) (node (node (lf 88521357582479) (lf 8117414157129253093408) (lf 88521357582479) (lf 88521357582479)) (lf 565315) (lf 2023635) (lf 1135006070465789996)) (node (node (lf 1026913085091496068) (lf 1153042459476590672) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 14698586323) (lf 9445872513900345131228) (lf 78074452492296))) (node (node (node (lf 112159850864772) (lf 8117414146134136815628) (lf 112159850864772) (lf 112159850864772)) (lf 1515687) (lf 105785658228184424664186958) (lf 3342667)) (node (node (lf 102815008792731) (lf 12617121852) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 16040943843) (lf 954868683783176256)) (node (node (lf 18144022470681) (lf 8781713116566119088160) (lf 18144022470681) (lf 18144022470681)) (lf 1035941177349128326) (lf 16980549813) (lf 1112497968739041288)) (node (lf 828759099802173604) (lf 14967038163) (lf 9445881521099733975230) (lf 693629114774667272))))) (node (node (node (node (node (lf 286725) (lf 8781370829800298774536) (lf 286725) (lf 286725)) (lf 12483674274) (lf 122609976631495) (lf 70927023841345)) (node (node (lf 9961593097067773902854) (lf 9445615748240659480588) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1466519) (lf 123710025195679) (lf 3342685)) (node (node (lf 120409073901723) (lf 13153992772) (lf 120409073901723) (lf 120409073901723)) (lf 9298023808194401697948) (lf 1941613) (lf 1135023663994601556)) (node (node (lf 53330676293663) (lf 792723699739787300) (lf 53330676293663) (lf 53330676293663)) (lf 4765294601) (lf 1040503) (lf 98415686582284))) (node (node (node (lf 872488965) (lf 8191237149027105013768) (lf 872488965) (lf 872488965)) (lf 11879702695) (lf 1117015867253227672) (lf 1157564759124410560)) (node (node (lf 97317584773263) (lf 7231817309306648477710) (lf 97317584773263) (lf 97317584773263)) (lf 16711622825) (lf 70925010329681) (lf 3539325)) (node (node (lf 51131384569869) (lf 8117288053041151606810) (lf 51131384569869) (lf 51131384569869)) (lf 1581121) (lf 1144045712696983726) (lf 864776894657429532)) (node (node (lf 123705863905425) (lf 999895880608383024) (lf 123705863905425) (lf 123705863905425)) (lf 1794255) (lf 17114816747) (lf 1112479278651703328))) (node (node (node (lf 13355786375) (lf 103363488743436) (lf 13355786375) (lf 13355786375)) (lf 4362477615) (lf 16846119067) (lf 3162395)) (node (node (lf 5838725143) (lf 8707863079980758712334) (lf 5838725143) (lf 5838725143)) (lf 35738222026805) (lf 15772459235) (lf 126454307356700)) (node (node (lf 990895282853224588) (lf 1153006175592775706) (lf 990895282853224588) (lf 990895282853224588)) (lf 141300197728417) (lf 1056849) (lf 1117009266424315934)) (node (node (lf 1315079681447600162) (lf 990900775847329862) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 7449862223) (lf 139105067180221) (lf 1112519963132674118))) (node (node (node (lf 756688309946753156) (lf 8117288045344570212364) (lf 756688309946753156) (lf 756688309946753156)) (lf 1466515) (lf 9298167940976811344076) (lf 3359035)) (node (node (lf 101715631349897) (lf 96768029491236) (lf 101715631349897) (lf 101715631349897)) (lf 33538661785629) (lf 131407143297191) (lf 105562780467244)) (node (node (lf 87421577519247) (lf 891800692518862880) (lf 87421577519247) (lf 87421577519247)) (lf 1613893) (lf 1859795) (lf 9297996781644673400884)) (node (node (lf 15503515811) (lf 9445732885811436437596) (lf 15503515811) (lf 15503515811)) (lf 8043744303020015894674) (lf 9445872510601273245884) (lf 84671522357256)))) (node (node (node (node (lf 286739) (lf 738665111048454152) (lf 286739) (lf 286739)) (lf 128655344124066) (lf 15101255893) (lf 8658067521)) (node (node (lf 96216999387271) (lf 999876089399083020) (lf 96216999387271) (lf 96216999387271)) (lf 1368215) (lf 140202699612319) (lf 3318163)) (node (node (lf 981886983818403986) (lf 140750642741316) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341791) (lf 1135037413930598604) (lf 138555109277820)) (node (node (lf 106113677910173) (lf 891802891542118436) (lf 106113677910173) (lf 106113677910173)) (lf 663621) (lf 2023655) (lf 98415820800014))) (node (node (node (lf 9463472261) (lf 8191246156226359771144) (lf 9463472261) (lf 9463472261)) (lf 97318524477583) (lf 1794139) (lf 1157563659344150720)) (node (node (lf 97317584773257) (lf 7231862345302922264590) (lf 97317584773257) (lf 97317584773257)) (lf 11585104751533025091634) (lf 53332555735073) (lf 711654507528044572)) (node (node (lf 103914386186381) (lf 8117360110635189665818) (lf 103914386186381) (lf 103914386186381)) (lf 70922862469153) (lf 9372022478413690945710) (lf 7084387479601361141788)) (node (node (lf 8265006124671624773784) (lf 7305793462074738245692) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1925339) (lf 9372081034554964132026) (lf 135800692539428))) (node (node (node (lf 13355901063) (lf 140746884644876) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 68725987057749) (lf 3408159)) (node (node (lf 14429659287) (lf 96767358402586) (lf 14429659287) (lf 14429659287)) (lf 33539064504365) (lf 130307497681061) (lf 92369581113374)) (node (node (lf 52229017165839) (lf 8117306070738196004896) (lf 52229017165839) (lf 52229017165839)) (lf 141300197630113) (lf 1007699) (lf 16644866216)) (node (node (lf 125905424130211) (lf 1153030364848586822) (lf 125905424130211) (lf 125905424130211)) (lf 16040714439) (lf 141304224653533) (lf 135804584968272))) (node (node (node (lf 1155085) (lf 7231862344203410636812) (lf 1155085) (lf 1155085)) (lf 846777897163571364) (lf 9298154428528259072156) (lf 3350935)) (node (node (lf 828750302635278472) (lf 107763951239216) (lf 828750302635278472) (lf 828750302635278472)) (lf 95509714830349899919622172) (lf 1108016365720617126) (lf 138548129792044)) (node (node (lf 7010483411371519295630) (lf 1071944679627030560) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 954875284410613892) (lf 8389566549) (lf 1117015865775882304)) (node (node (lf 97318121824421) (lf 9445795937305731367006) (lf 97318121824421) (lf 97318121824421)) (lf 14832804037) (lf 141304358985967) (lf 108860778528776)))) (node (node (node (node (lf 1335429) (lf 792708306576998408) (lf 1335429) (lf 1335429)) (lf 59927477755949) (lf 15101255833) (lf 141304359002337)) (node (node (lf 927837190414786694) (lf 8707854071681992327180) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953526453) (lf 9371954918371161194654) (lf 3309933)) (node (node (lf 33537319477275) (lf 14764703824) (lf 33537319477275) (lf 33537319477275)) (lf 12953575583) (lf 1135037413930598604) (lf 8265006119719660945432)) (node (node (lf 123705863954577) (lf 7305793455477668479024) (lf 123705863954577) (lf 123705863954577)) (lf 876623) (lf 17249018041) (lf 1466448))) (node (node (node (lf 13221601413) (lf 1062924286098538504) (lf 13221601413) (lf 13221601413)) (lf 131403519221903) (lf 14967087323) (lf 3260685)) (node (node (lf 792721505079378056) (lf 792711605111881742) (lf 792721505079378056) (lf 792721505079378056)) (lf 138001528627387) (lf 17248821471) (lf 711654512695427100)) (node (node (lf 121506840682637) (lf 8117450182627737239578) (lf 121506840682637) (lf 121506840682637)) (lf 106115691323553) (lf 7449976881) (lf 9371909845535072895004)) (node (node (lf 1335331) (lf 891820483728162884) (lf 1335331) (lf 1335331)) (lf 13758931085) (lf 70926889361469) (lf 1112497972765573188))) (node (node (node (lf 84122371432583) (lf 693631313797922828) (lf 84122371432583) (lf 84122371432583)) (lf 97318457376912) (lf 12839366271999406669852) (lf 3277089)) (node (node (lf 14429708439) (lf 122056126218266) (lf 14429708439) (lf 14429708439)) (lf 68723570860077) (lf 130307497435301) (lf 95668787085358)) (node (node (lf 88521357615247) (lf 792721500716531744) (lf 88521357615247) (lf 88521357615247)) (lf 9445602264933595480224) (lf 2007251) (lf 864786790262095916)) (node (node (lf 125906229436549) (lf 9445804931310846591046) (lf 125906229436549) (lf 125906229436549)) (lf 16040714383) (lf 139104664527037) (lf 76974940848136))) (node (node (node (lf 9887652997285959254020) (lf 792710505600253964) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1098981675319574692) (lf 53332690001951) (lf 3195211)) (node (node (lf 85231410240267290920763402) (lf 129754184122416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103916399665309) (lf 15906726115) (lf 864793392700719162)) (node (node (lf 8191210140627843072142) (lf 9445723845626832846880) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1630279) (lf 16712114357) (lf 1144050659827368032)) (node (lf 97318121808009) (lf 1098999269653364932) (lf 140204578824383) (lf 6051225685288554807304)))) (node (node (node (node (lf 1335443) (lf 8191201120230085984264) (lf 1335443) (lf 1335443)) (lf 59926403915789) (lf 16711852185) (lf 141304224751841)) (node (node (lf 88520417992845) (lf 9445804899425009385484) (lf 88520417992845) (lf 88520417992845)) (lf 12953526441) (lf 1843297) (lf 3187075)) (node (node (lf 51131384569883) (lf 17180917840) (lf 51131384569883) (lf 51131384569883)) (lf 17114325179) (lf 69826438324271) (lf 1008898685977493532)) (node (node (lf 106113677893777) (lf 8781532981377116962864) (lf 106113677893777) (lf 106113677893777)) (lf 1679555) (lf 17114833147) (lf 16577822828))) (node (node (node (lf 4764852231) (lf 8707502790911056789516) (lf 4764852231) (lf 4764852231)) (lf 131403384938639) (lf 14967070931) (lf 3211535)) (node (node (lf 14161207443) (lf 8707754993589701623822) (lf 14161207443) (lf 14161207443)) (lf 16845889723) (lf 141302345474209) (lf 864776900026302492)) (node (node (lf 990879889489084556) (lf 990876586591518746) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557171361) (lf 1056877) (lf 136350717427742)) (node (node (lf 1368227) (lf 1062957271447371844) (lf 1368227) (lf 1368227)) (lf 6376005711) (lf 141304224768237) (lf 1071964475467087940))) (node (node (node (lf 684626317392527492) (lf 6493974566855176880140) (lf 684626317392527492) (lf 684626317392527492)) (lf 483379) (lf 123709890977949) (lf 3227941)) (node (node (lf 1261038684137005078) (lf 108862389141536) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 68723839311925) (lf 1062975421309026468) (lf 15302197392)) (node (node (lf 122606352326807) (lf 8707709967489032486944) (lf 122606352326807) (lf 122606352326807)) (lf 1614019) (lf 2023603) (lf 864793387331960876)) (node (node (lf 1026919682161262724) (lf 1153043558988234832) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14295916691) (lf 9445872513900345131196) (lf 6051171642093026263048))) (node (node (node (lf 112160656195725) (lf 882782498147827724) (lf 112160656195725) (lf 112160656195725)) (lf 1515671) (lf 105784551419033653416149022) (lf 3424599)) (node (node (lf 102814874558611) (lf 120958896275516) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472885) (lf 16846282987) (lf 136352327925824)) (node (node (lf 35736342749213) (lf 9445804910420125663264) (lf 35736342749213) (lf 35736342749213)) (lf 1035945575395639430) (lf 16443547861) (lf 98415418146824)) (node (lf 792726454291169416) (lf 14430134471) (lf 9408965512754617893054) (lf 8191047997842755108872))))) (node (node (node (node (node (lf 155655) (lf 6493992579054663139336) (lf 155655) (lf 155655)) (lf 15704899746) (lf 122609976631447) (lf 8658083937)) (node (node (lf 9961593105863866925062) (lf 891789697402585100) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1564839) (lf 140202833862871) (lf 3162463)) (node (node (lf 837756402579759250) (lf 120959433146436) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135012671898730652) (lf 1639378441399517228) (lf 136354475409504)) (node (node (lf 10625756950164884652056) (lf 882795692287361060) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 663623) (lf 974935) (lf 135799081926668))) (node (node (node (lf 2483134469) (lf 9445615746041636225032) (lf 2483134469) (lf 2483134469)) (lf 12819243183) (lf 136353804877976) (lf 9482770506747171569856)) (node (node (lf 88520417976457) (lf 693632413309550606) (lf 88520417976457) (lf 88520417976457)) (lf 16711622809) (lf 53332689952801) (lf 3383707)) (node (node (lf 88521223397517) (lf 738675006653104154) (lf 88521223397517) (lf 88521223397517)) (lf 35738221944865) (lf 1076488969238724782) (lf 126454306537500)) (node (node (lf 123708011454617) (lf 1062946276331094064) (lf 123708011454617) (lf 123708011454617)) (lf 1925327) (lf 17114816731) (lf 98417028759584))) (node (node (node (lf 10134610055) (lf 107761535320076) (lf 10134610055) (lf 10134610055)) (lf 4362477613) (lf 9224371956933029675162) (lf 3195163)) (node (node (lf 10268893331) (lf 8781713106670514438158) (lf 10268893331) (lf 10268893331)) (lf 35738222026797) (lf 15504007331) (lf 136349912006684)) (node (node (lf 1302559) (lf 6936714450018637217824) (lf 1302559) (lf 1302559)) (lf 106115288670369) (lf 1056817) (lf 136351925469242)) (node (node (lf 1315075282931302404) (lf 999907975236288582) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 6375989263) (lf 141304224719085) (lf 120958292295760))) (node (node (node (lf 106507) (lf 8191075021639542636556) (lf 106507) (lf 106507)) (lf 11363716797751741530148) (lf 8265136760400524181660) (lf 3391803)) (node (node (lf 10805780617) (lf 107763145932836) (lf 10805780617) (lf 10805780617)) (lf 68723570810925) (lf 1108016365720846534) (lf 15302000684)) (node (node (lf 122606218076311) (lf 990879885126402080) (lf 122606218076311) (lf 122606218076311)) (lf 1459212463387459588) (lf 1859763) (lf 9298023803242437673012)) (node (node (lf 11745419399) (lf 8781713149551467921500) (lf 11745419399) (lf 11745419399)) (lf 1744981) (lf 2089087) (lf 87970057289736)))) (node (node (node (node (lf 548883) (lf 8191093033839028895752) (lf 548883) (lf 548883)) (lf 33538393350181) (lf 16711868629) (lf 70926889394241)) (node (node (lf 96217938927759) (lf 1062926485121794060) (lf 96217938927759) (lf 96217938927759)) (lf 2023575) (lf 140202699579551) (lf 3342687)) (node (node (lf 981886983952621714) (lf 13288210502) (lf 981886983952621714) (lf 981886983952621714)) (lf 8523341883) (lf 138554371817700) (lf 139654620905598)) (node (node (lf 88521357598865) (lf 990882084149657636) (lf 88521357598865) (lf 88521357598865)) (lf 565257) (lf 2023639) (lf 1112518859862933518))) (node (node (node (lf 11074084997) (lf 9445624753240890982408) (lf 11074084997) (lf 11074084997)) (lf 131403519221927) (lf 6376104027) (lf 3178765)) (node (node (lf 720655664502898824) (lf 738668409583337486) (lf 720655664502898824) (lf 720655664502898824)) (lf 94905178124558541550665754) (lf 70925010313249) (lf 136352529350684)) (node (node (lf 121506572230797) (lf 7231970438291049119770) (lf 121506572230797) (lf 121506572230797)) (lf 106115691421873) (lf 909421) (lf 8265006121918684200988)) (node (node (lf 8265006124671624773776) (lf 8117450201319434911804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1053962173398220994) (lf 2072701) (lf 1112497971423395888))) (node (node (node (lf 13356032135) (lf 5903651734897633214476) (lf 13356032135) (lf 13356032135)) (lf 106114751733905) (lf 53332555767837) (lf 3440927)) (node (node (lf 10671546515) (lf 103364428267546) (lf 10671546515) (lf 10671546515)) (lf 33539064504349) (lf 125909316706469) (lf 864777999537930270)) (node (node (lf 52228882915343) (lf 8191093047033168429088) (lf 52228882915343) (lf 52228882915343)) (lf 7121298999747529801888) (lf 2023669) (lf 16644882600)) (node (node (lf 125906229436579) (lf 8707854103567829532742) (lf 125906229436579) (lf 125906229436579)) (lf 13893165199) (lf 141304224653501) (lf 135805524607056))) (node (node (node (lf 1206980094170578948) (lf 738667310071709708) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 9002857885867424759972) (lf 9298167940976408625308) (lf 3547567)) (node (node (lf 1269787) (lf 108863462883376) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 1925227) (lf 837768496401563700)) (node (node (lf 8191075032088930599054) (lf 1153009474127659040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1026932878448541828) (lf 7852433461) (lf 1135043458425126976)) (node (lf 92919941079177) (lf 16443482325) (lf 141304358887647) (lf 9127460872)))) (node (node (node (node (lf 1204359) (lf 8117360100739585015816) (lf 1204359) (lf 1204359)) (lf 59926672416781) (lf 16711868569) (lf 141304359002305)) (node (node (lf 927837191354318991) (lf 8707863078881247084556) (lf 927837191354318991) (lf 927837191354318991)) (lf 12416622761) (lf 9371954918371161129118) (lf 3285391)) (node (node (lf 51129505521691) (lf 14898937936) (lf 51129505521691) (lf 51129505521691)) (lf 17114341567) (lf 138554371768524) (lf 7895918118056491204636)) (node (node (lf 88521223381137) (lf 882802289357127728) (lf 88521223381137) (lf 88521223381137)) (lf 876635) (lf 1153058410315284664) (lf 2023504))) (node (node (node (lf 13221798021) (lf 1071931485487497224) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 14832853203) (lf 3293453)) (node (node (lf 792721505079361672) (lf 7231970431693979353102) (lf 792721505079361672) (lf 792721505079361672)) (lf 12685107355) (lf 15101321377) (lf 92369446895644)) (node (node (lf 121508719763613) (lf 8191237158922709663770) (lf 121508719763613) (lf 121508719763613)) (lf 141300197744817) (lf 1056879) (lf 9371954881531346681884)) (node (node (lf 11208532131) (lf 9445624786226239815748) (lf 11208532131) (lf 11208532131)) (lf 15906611405) (lf 68726792364093) (lf 107764152664132))) (node (node (node (lf 92918464454791) (lf 8117261023746805940236) (lf 92918464454791) (lf 92918464454791)) (lf 105564995960976) (lf 105181121531399715726983196) (lf 3326241)) (node (node (lf 14429642887) (lf 96767761055776) (lf 14429642887) (lf 14429642887)) (lf 68723570860061) (lf 134705543946405) (lf 105564391735360)) (node (node (lf 105014166282395) (lf 8117360113933724549152) (lf 105014166282395) (lf 105014166282395)) (lf 9445602264933327044768) (lf 2056439) (lf 837768490630152236)) (node (node (lf 810740302977712260) (lf 999920069864292432) (lf 810740302977712260) (lf 810740302977712260)) (lf 1071978770998018190) (lf 139104664395965) (lf 630578719991365640))) (node (node (node (lf 85771571798148) (lf 8191147079233580695564) (lf 85771571798148) (lf 85771571798148)) (lf 1515699) (lf 69825498701855) (lf 3260747)) (node (node (lf 85232590831888008332066826) (lf 130853695766576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 139100906021045) (lf 16846266603) (lf 136351925272634)) (node (node (lf 8191210140077751713934) (lf 8707863089876363362336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1035945575865442498) (lf 16980549861) (lf 1144052860461236348)) (node (lf 101716168319113) (lf 1761367) (lf 140203773386943) (lf 7231817306008113594376)))) (node (node (node (node (lf 1597587) (lf 7305793433487435923464) (lf 1597587) (lf 1597587)) (lf 59927477723149) (lf 16711950489) (lf 141304224751809)) (node (node (lf 97316511015053) (lf 87970459942926) (lf 97316511015053) (lf 97316511015053)) (lf 12953526425) (lf 53332690051153) (lf 3219847)) (node (node (lf 33537319477261) (lf 140752253354076) (lf 33537319477261) (lf 33537319477261)) (lf 12819226783) (lf 140203773452463) (lf 136350717411356)) (node (node (lf 123705863938193) (lf 891809488611885104) (lf 123705863938193) (lf 123705863938193)) (lf 1794253) (lf 16980599019) (lf 16577839214))) (node (node (node (lf 9597689991) (lf 84671790792716) (lf 9597689991) (lf 9597689991)) (lf 131404458745999) (lf 16846151899) (lf 3260687)) (node (node (lf 14161240211) (lf 990869989521752078) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 17248821409) (lf 954848892573876252)) (node (node (lf 990895282853224602) (lf 999883785980477466) (lf 990895282853224602) (lf 990895282853224602)) (lf 141300197728441) (lf 893009) (lf 783713199668428830)) (node (node (lf 1859747) (lf 1153029265336959044) (lf 1859747) (lf 1859747)) (lf 5436465167) (lf 141304224768221) (lf 1112519962998456388))) (node (node (node (lf 756683911430455428) (lf 6936696424625011425292) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482931) (lf 139103053766869) (lf 3309861)) (node (node (lf 88520954929289) (lf 10738073632) (lf 88520954929289) (lf 88520954929289)) (lf 35738221912093) (lf 1099004218327990436) (lf 138549740568700)) (node (node (lf 105014166282383) (lf 882793493264105504) (lf 105014166282383) (lf 105014166282383)) (lf 1630403) (lf 2056419) (lf 1135009369000722476)) (node (node (lf 1026919682362613892) (lf 1071986461069115472) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14698602707) (lf 9445872513900345000124) (lf 7231763262812585050120))) (node (node (node (lf 112160656171140) (lf 8117450174931155845132) (lf 112160656171140) (lf 112160656171140)) (lf 2023609) (lf 105785658228184424664186910) (lf 3178845)) (node (node (lf 120407060603027) (lf 122058407919676) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 1958123) (lf 1135012668878323776)) (node (node (lf 53328528793629) (lf 6936768495413189017636) (lf 53328528793629) (lf 53328528793629)) (lf 8486466157489704943750) (lf 16443547829) (lf 135798813491208)) (node (lf 828755251310133384) (lf 14967038151) (lf 2105473) (lf 7231844327605877866504))))))
set_option maxRecDepth 524288 in
private def p19387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a36003806e8d0f07c40fc82908cdf00ec317863b010d17ae022835f1515161e01f8a1a819b163c066458587aa2baa1fcc06b14bd0d9e1e58a2685630d6c1b342678b0e0fe212ec5850bd5096e12e82b081eb01ac07a40f980d603e207bc06b01ed022603480888117096c133408380d2020a042c069011501be034808480cf019c037407380ce01ca03ac06700e919b61ea8acc8cd319bc334464b8cda192a320c66d0c8119d634f86748cb71a7c32d46678d46199a335c68d0cd519ce34e86728cef1a7434343998cee0e6233ac675073119e633c83988ce719cc1cc4a01878601a45004a1d86ba29a24f8c58d14390dfe1af837e86ef0d7c1bb49ef86be27ba2fec58b0bf917e62c585f887cb0d841f2436d86ba0db2060c265018109c612f827089d7163427544e78b1a139a2b3c58d13e113a62c684e889db1634276437d86be0df21bcc35f06f113261b184c886d70d741b5437386ba0dca1b8c35d06e10dbe1ae836e8817163c20543f386ba0fca2aec55d0acd27ce1ae89f28d2f02941148155012e0e9c519468b8d2e1a2a581c1d70afe05ca1f9c03707620fcc26b8372954f12ec5534b01879a0eba498c43912612a2e0178a8a82a707e40f8815702a60a42553c3b1154d29561e58a5495ff08a40dc820514660e9c28182c1012d2bf61ea82350a4d2a161ea8a8495f700c457cc3b106ba0fb41b64347868e2bd257bc5a304152bd60208af480cb029c0324af580860a42032c3b9026a00b403c406380c6004403245dd8aee1772579c35d07620fb401b836c95af13fc115820683bf16dc22c41d983be00540ec416582ca0a42498c4370ad1248e491811f15ad248e4318119124524864fb8acc8c8f1a7c32345e38a02178a428c92110be214408b887a924324840898121126124864ad811b124118c634f863095e30d841d74aef86ba00dc1b749f784c227da576c5a70bf52bae2f8823f0a510b06130831b0581213e427811f022a048c42b4925847627d2427c925024a0474427492590ca04644924ae9895e1162573c26105812b96281856895c7039c0d84ae18372082a56fc849024a245256cc01115b12b761ec856895b700640ed4ad98032075a56bc11510a92b5609f80788d370c8c2fd467d8d3619f2569c5030a0215a2568c2a705212b3e01f809b01292b3611d8aa2953f17bc54f4acb897211aa32bc66d0cad13f627e84fb0ad12b261938188958f0d74018836e958b05645494ac38882042a2f1c1bf0419154e2a9855f0bc52b062f78528957f00cc03f4abd86c615a255dc1b904092ae614f834e956f128422c4ab5853a0d42559ca7503612ac600c8a94955f004c0864aad875a0832555c033155306e40eb46398cda18e2553c3ed08cd195634b8654954b13fc10446818d3e1a02551c4ff0a512a8627f83ae953f12d424b4a9d81322a6e01f80b6953313fc5194a97807e02840494a9589fe0832549c44102112a460128070951f0e7c1cd8a8d8b1e162c2484a8b8372008a2b3c2830ace13a2544c13703652a1e0528a85846a0252541c2b70215192634b8648950306e41064a7f87fe124253ec03100c117062e085cb0ad129ee022837a94f316542144a778372076a53ac33906960a42539c39d14e30994131802294df08ec04a46618d1a1982536c3bb00fd28561db8a1494d7056c0af82908d2b1a3434a4499876a01fa24ac499074a1252521c58b063a290a2fdc58b0bf529a6018837094cf0a941004a6584be0a64138485d90ba046c4ab4a6384fa09e40bb467b8cf60e62349c69f0d250abe12e80f1055d298612e82ae82db09f413c816c8b2f1624152859694bf10cc0a780f694bb06741aa4a5b8c8a18ba353c28d02d91996353866494b316242cb4a5781ce017252ac3ff0925294e1f48568948316241528a4094a30c842934a4f84be0bf414a857b04e129162c68a44949b15dc2ef427584be09d20b9c25f052a09c20b7c16f051205ca525c6310d3e194a467c8cf023623f2524c57b0bbd291e26184d88cc716242ba829b0b2d190e3318642948b130c27546638d46198a521c5a90bf529062b88596947f04844654a3d8b3a15a251dc57f04e528e608d811311c128de130858b0b5215a2137c25f04dd09ce12f8272855b09741564a3589f228ce0dc8206946306dc0f545e588760422136c25f04d917862f285510bc128be2bb85e30abe136a270c5790bc513762c681e5098e13a21acc4dd0aa613821aac35904f20d52516c03500f128ae2be84d894530a8c100434986920cdc1484a2787fe0de2512c3bb0d3300cc03d46718d3219c2511c29d04020a1c1a849f3806a27ca1bdc35f06f5288601a83b500f5287e14e82a30361080e1518265018e27e20fec1fd04f6080a50ec1e9098613a250dc093012a017c02e80d5063e0a8c4fc4a198456149a50bc6350d071a5c3414a1589f20eba509c4f3075d28460df85688cbf1a3432f4a0f887a15a2506c223010d282e22083ae8cbb009c32e8070941316dc283407180ce01c2043c069010d281e01581c6940b08a404a4a0383ea017a500c03d010d27fe317863b8d3a18ea4fec0df0521191634e864493f7191c34f863c8cbb071c31986990cb927e62c681e3052127de18e85a9058127d61ea809883a707340e9802293e70ed41b749f183c613a2066c40b019a10aa4f7c04d06fd) (ReplayFast.packedGroup 6 0x25fe10f821d12fd316e49885c907de11a2041c03b0105315618f831b1529298e1f78930867310d421d8c5b075a0ce423485d10b920b0462a828b063e317219ccc5b087610d41f7833902ee0a2c18f831b18b90ce662d83ef067206cc22f84350876298c1d48285051e034c0678931037e008c63b8c75005e2b5c0584c7594c609cc63a4c79877e022263ac3ad18e931de1d6839f157e09cc63ac20b06160b02639c38d0706243a19cc3ef18b610e421d8435075a0d1419c8c3518ab05dc142828f18a927be27189ee936b31c44da8821070620a24dac38f071626d2638c38d070e0e4440f4c65875a0e7c2864c5b98b60e7c6148c6498df19943504c6d875a0e94635c58d0b16148a634c3ad073e01fc00a820a98cf01341bd4c65835a0d34630cc6111ea318e2a4891898c314fc2a088f098bf2e5c4fdc9fb07f1317654a85e304c624c262dc1ad08be187c2154c5995ea018262bc0130022036262aca0d12612cae01d8b2b0c5d0d9e025836698a71a3407b4c51942e1152237c40f06f111a6234839f08dd2f5e0168bd68bd317a42404c4f802601e2626c44102b2124a2c3c0310b0d2d964fe8b64989713e41054a9787aa2a5a5b2c0ad16c931261d0839f188f0adc0868c45803a082a621c02900cd310602e805f01921a1a61fc2b702192f5e1dd8bd6959f0f545674c3d80c2145e20b83788a1f143c1d085168b3f167c2d083ae9877004400c81dc987308fc0af8096986f166c5304c3586222b9a619c56d08a616e2618c17102ee062c617c04b079e0252616c04506f2105402e4c2b85fe2992614c4f30a25309e2ce85fa984b00441bd4ab7885e2ada611c43507a20eba610c027043a01c260fc00100cd2bfe34b8afe982312e46084c1d89de16bc2894c1b875a144260cc025182f048403340e981d203841484b2f87a22cba60ac159035d304e0a4806e982317342324c0f886219d2606c3c7029a0222605c63b17f1302600b8060980f11040ba4c0589e614a25c0c4ff17012dfe5bf847c9807168c5734c01877601ea5ffc09f045201ec04a83a10032081a5fec4c30ad12f7e21f8bde97f710fc21e8be48cf31a5433c4bf9807a0f0c0374bf788060de25fac47d07ee0de22c3c3cf008a0dec2c3837897e701145f8c35f06cd2fbe042822104112fb61ff84e906fd2fae2d4831d0bf1061e0a684a3030d2fa6222844317c92f9e27d8b4497cb132c268856897c72d0c5d98be18c821a125efc503075d2f760a48a6897b704bc03f4bd9806a0ed45ebc0a900f52f56259846497a7084403386370cbe281a502c03f14092f2e018835d07662b1c1b684cb170a2f2c5a24bd181d6038c1484bcf886a28521e2c3c50ce508f611e823f05212f3625984669687128c5a14bcb888a0eba502c0a314092f260e78022978f09e40b84bc582962f0e21980f6978312e42324bbf88060a42023c04700920a425d5c3b3175505960b48164977b2e3c1d74bbb8862052459480f696eb0d7c5ba41879766061c5dcc6550c7d2ede017805d00c207d40594bb5809e0a425d9c3c7029a01ba5d8c3fb07c92ebe01e83c30292044c4ffc06f13fe019a5d6c4f314152eae26a8b4a975313fc5054ba7840e082c0f083190481126601a8498974b081c00a807e97470eec55f4ba187762e7e055807c973b08440384b9b837e13225ccc225040d2e5e1e3814f01112e560508b93807e29be1ea8a6e972312f42354a8787aa2a1a5c7c4f709ea15a25c6c3b70a212e2e2c0826e9713075c0ed84d304e12e1e2e68512970b13dc27a8b44970724c42b484f7075d2e0611d820c96ff19d43444b7d86ba0ecc1d74b7b888a0afc0864b79878e289a577c3b315dd2dde00e81da96eb13cc5804aef89aa2bba5b9c4f9040d2dc6004865c96df03a40d94b6d876e134c2668b6c95e3110c2b445d3847628d22e1c5d30b8624c4578856896db24c423584670b86294a5b5c3bb005a029c03d4b698c6201d25b3c03116612d96343805a96c7171c2b44b618b9a14325afc3b309aa2b1a5aec0ad00622d6e0738b3096b308cc2944b57897e18b25aac03709aa0dca5a9c095031602622fec31d0b5217f25a8c4c309d12d3e30985de969b0e6c1d38510969713cc2884a0d837e082a324c3c914190e6632483989693039c02d4b47852e09c25a2c3eb07e215a25a1c42f08a927f607289fc96832b9c2a8855f0b462cfe26f8514967b18e40334b3b8806036259cc031008a2cc41b7836d00be132c2b3841106f92cde18c8ae69423040422184451422082a59ac3b309a214542bc8372966715e42ef4b31808a0172597c5ef09210b062d582c0965b0a4406780d300452cae31d806e9653192431f806e964f15f41fa4b25802e0172505c3d114152c8e2be84da964301140114b1f88220de258ec3ff06ed2c6e0738062963300cc03b4b178156288258acaf500b528b61da8a2c96270d340d74a0d80762832588c34d015a06c2587c22705212c36217867a961710c407c46a98cd21aa21cbc39708b1135e00a8206899f133c26b8568961315cc26184da81bf037c3434b058c8a10c458280f6960f0f9c22a4b05801e19ca575c02f03ea016a571c0ad15c50d1e19a8346959b00940334a8b844a0a42534c03b00dd297e1e68378944f00ec0434a1b874e081a351c3cf009629ba34fc3cf0096026234ec14f07f2)) (q (ReplayFast.packedGroup 6 0x2eee2bb84de81bf02b406f4a6b814229aa5a0c117177528461d68a10960b01ac58248cd944a2d02167c8cd02dd0b2616782c8987b011461e4bed87962fb225ec11718fd032e25e80ca95ff029457f4c378156317a4f7c3cd13dd0c3e1878c3698730f5461c4bb1887a2ec266ec4f915c11d7e01a875e8e430ed43904c75853231d2615c57b1855336e1d3851284b302b41a0825899b310ec2c14cd787960d7c5e74cd586260902663c5d9198d334e27c851299a310bc23e451d8a3a1202667c2b7188a041a2f4c4a10bd133361158a1a94a329442914b2b805e2caa2b3c4c30acd327e1db8c9e9997104453e4cc988722f925eac43517a9331e21d813108d9037e663805d01be017a663c043008227f43438062998b0acc1138204998713e4660c2b30411280e0178a02997f2f440304a57807e028452b4cbd8a9223ea65dc3cb075d32e601d8bb2957b10bc22c436186c22af265bc43b02562a9a65ac3c716012d561d98b54996700c41b642c1820a0b02658c03507da1d7a642c14d078e128c2178c848d530ffc211452b878e01ba1e2c42f07890ab601f80a315090976187859b055a1aa412e45258a560e9c2924caf81562892656c4df0766136a1b4c36909b20edc1fa485184562a622dcc5990b71213e4278850995716045324ca98af609ba595c1f503b52b365958acc8ba317442354ca7852e15fc0e882729947328c07b4ca5853609c2651c39300dd32862e78512993f17642894c9d8ae6165a642cc8508f9326e25b81b0959f048403940f584762b3a044c1490226022431e86310c8e019c00180f4936300bc13481f703ad220e4d8821311052e760138b9c987f10ec61f4c978b92325a541c43b02622a0a64cc40309ca0a421acc3c706b1325e2df8568992b0a641364c9389fe14b258ec3cb163932460568b1a991f0aec1024c8d8756008a1b3c35f06cd2b6e0088ada9917006426e837a991300bc53b4c878986139a642c68f0c8201ba641c205003a043263fc431029203e263bc10f003a0812535c03f03f207c4535809095130d045444c63800e03da62fc13300ed31760918ac8953f0f4454f4c51942e01ca60dc1f5015a0962608c4f915692ffe26984cd0ad12fd61cf8c1a976b0f5402584e306f52e6e512819f1745286e15b8208813f027c1148b9b00f6004400a8a1b01292e6e114839b0742135c5ff4b4194420eec27c807b002a081c105822716812e5e1dd807c96d310c408b80f696a700b43af4b3d8246128c21781de960310bc33b863b09462ecc0a6803917e92ad60dc8a69856e082a52dc459167a1a12515c441080a02fc1f249a794b6019a4bfc5cf0a1d2486628807291eb0edc60848ed8a7e14bc48d40dd85260372466c01d017631540ba4843809a2ed23afc3b506d91d7614682008eaf016415180ec8e870fcc3174725849e2ad2391c11907e51c8601a83728b070d7c58044618226310a1a9c04b079e0de214fc29f06a5117e16386f086b3053c5344339843201d2169c3b9027201fa01bc4cf006e0dca167c2df05ca0b4c3b1419383260b2439082c50e490b260c982c9059e1d620c9c7230eae0b6c3ae40e181c21d843ad82c50ebd0386070875d05a21d62070c2cb05ba1d5a065c5830ba2172422f80cb08c60ce421c843b086a0eb40c980e106b231ec147828b02ee06bc07380b088bf10ec1d683a50456210c63b435992fe081a070c5c90ba210e421d83ad186a31b463f40cb8b0617242e8845f119a118421b8439087610d41d683a501962b9c4fb8289051608e4296893109c6102c21040cb8b0617244668461067231dc11b80cb0b1a147c070862a8197160c2e48463073e2afc2e680cb119a0eb4636893106b22e6a2c1c4610b060d143164583873e30a42c140e181c229d22c1c461087610e43a18c83154a08dc19c862d11da032c46680e701c228a453a855914561d32065c3ed0b0623b2063c0cb018e008a2c1c8cd0b9217342c18437087210ec1d6839f074a23d41b9892118da133a47ac5c9087210ec1d683a5002a23d42c6897f108631724bfc23915ce082a490c4db037e130c47ac52313ee082a476c461067211a40cc862c919b098413183ad04152286014807088c316242c88339054e10ec1d683a501c2107423089310b061a742f1884393ee14a234ec23704720a422c1c1370ba211a2230c5910b1231ec1d6826104150ce619c854118be318c19ccb530b220ce21f9c6450c760f1c34e433987e62d4c1d6843b08720ce409b846308c2160c3a1862d06962b8413643f398be2d4c1d2843b08720ce409b81351242118c08884350ae6320c3a18aa50442210c1f988fb116a269449589a7043e2da21f9c43b074a0ce409b81351242118c5a985731906317c5cb83f28e8727dc61a862687e710ec21a88a111e6233442185730e860fcc1c688ec8e87053c47a897f0e85320e1a6862c98bf0e7c19c846318512e5e0c6862c96a70ce42308c8116a52da65cb8c5f0c7a000c5b44c818b1e16242124b5396a60eb463fcc7b041531f6068802298f7098c0df893098ef31dc62e4b53887610e419c813708c627dc61a8628924308ec5a9801912422a5219cc193067131de1d683a50b1a162c2964193847610dc21d83ad074a081c104801904c606fc04a89f503260b042e8830b08d216044988a370b12189a63ac58104e5) (ReplayFast.packedGroup 6 0x45c574415b8b66323a081c43b0262320a051c15b03ea09440ad802f007e028c11481b90205056e0ad8169055a1e7a0b4c1690ac600c452b45638a72056c2b1809f0f0d158e0ad85631aea1f322b1c16902b61ea423880a3007e0a2c147858d140a08a41cd809102e2158c67e82b701f61eb447d811f0e4d158e2ac854f09b62b1a0b4c15b139614e43dc415b939600fc156816902b61b143de45338c721a3a0adc53302b614cc051803f006208a408181bf0ac514ce0b489cb055a242a0b4c169007e14cc362c35d006229c2299c9cb0f6e272c130853319fa1eea2c3c11909ad158e502839b04520dbc1b68d711645135e013833882d305a401f80a3140a08a41d38a6b09ae2d220adc0a30b0e00c41ae803f0ac60ab4114809114d6056c0aa805b13fa06f401181eb018215942734169813e14e442488df1af608a4051803f012a0e6c048858700620ab457d836f188235b46438169027a1b126bbc0311aed35ee29c89cb120935e61d3839b170d35de5e8805c8f3b1e743cd82909aeb0f4c5024d7384522dca5ddc363073a0eac2898bbb0a2135ae29c85371125234e256849f10cd22762a2889c919f233c08c812511a525f62a2897c9a3728ec18147ad9ad61eb24e5c22907060e3405182ad185e346c4e587c30a5e27246b8c03f0146024467e8b73063600546204cf9895a33e26b7c4af13ad35b60908914991f0cac1764c07980e0432581c1f5005e06e4581898c87d30fa41f24b698442095a4d9c227191d1a360a4868d16d125764ae811f024a25ca4aec95d024226ca6b5c21911f535a605f810c890f121c1bf4a37946e1492641c2b71905359e08d83f29acb0114030859708552bde57b8b369a1300a40928d09156f16d455b46a9896e1aa26b1c3ad08d935860a48b689abf17641db85149abb0c5c2944a3f947e23ea6acc22f1ab1356e12f826303ad286627f8a189ab308cc1484c3f826230fa69dc25f1a7535461158a94900b14e44024b2f896a2cba69ec5ef154708ac5514aff84521a7a1fac34304a5055e1b28157014a2bfc6178d3d007e158c048815b1a36039c64886870b1e153c2ad8589084e10a425d83f49a7b055c0528aff185e344e1c68d129a370e3468d4c1b871e20e2338c53f0ce12c46130826304192bfe114815684a3029457f834104520942575c3c70ce5055e0ab838d0ce12a2600c801500b9280e022837c931b07d4644491f8976039c0568a888ce314f448e46338b1614922f1c4bb1a79164612f826106010fe6092891e82af14141b28d5102ae087410f838d11f6039c57588e88563011450141579aa23564056834d0052306c1c68383097e039c6a9806303662c440f881f9022201d431b862f0c66197c322867105620f9c21584230b22178c4c68d1b038e3394006816302ae271c1fc893a8bc7039c01482b107ce108c056806303f207c402283fd00ba00543ca8ce5044e0c6c2f14d59871a228a6abc0ad1aab07d458d4d538b12162c3154aeb815a07d41a68251005e2bac00c8adb03ae26c412f857f097e13645888559063e2bd26a8c53f1a9f0e3c3f74d4d81d210aa64cc3cd0c5a18a42ca85f110860de464c837a819303240d94d4b90862fc2064c0c9035d352616e86e09a8f2bc4087469b86be160c2948c2308721a6a529c3ef14a535160908ae98b622ba2572c43b026211aa2f1c20d0bc62b9255ec4a31579350e0f08a669a8312fc314416582ca1a7a69fc00d1789269e08989a71789272e1c189ca978b044c5e24c578802315a69ec13708d134ee14a829098bf00cc62f4d3987a6058404c4d37956a0adc09483ad02152ace25f8ab29a6b163c2c584949a6732ac138857b08d125be2c4842886530ca44b74d3189ca0dfa67bc3d5047619b467b80989a5f0fec5974d2d806629da649c3d50b16163411d8c92817702ec0114d2b80062da2694c5ef096a18aa693c03f124934960fb81ef0521348e2f38624820702541d183a707a6008c1068091019e040a690c01d03ad347e11f869e98730f3c61c4d1d871a0e0c3e14d1b87061f025d2c3b902722e925edc3b917b531a619684a9031131260dc8c4888cf12cc1dc84350272119a624c2b704092abe15b812d189231a4557807e96ff10bc2518b7e9a3312e45314d17856e0c1a68ac315069d040e18d810302e1344e1c1838f105133661dc8cd894c711ac53184689a23047c0c44d0f895e34361958188947f047c46f4a39947228fc4694bc983aa2f225bbc01316ed342e12f826303b9342650b807499db0e7c1d68512987316342c7804b06fd2386470812511b1158e052823102be0242069c0a5046a33b461c84f307aa14a406982570ac60d342fd4d0789f214424bcc49f095625e2682c58d06fd2e0e1db8b82968704845a14d03876e14341d6846499b70e6c66d41f383e633a2680c431085e24fa67fc433029603e267ec4f90452082267dc4f90452286a67cc4a7096227922a5c54b120533de0a385e7090133d60dc8b3697a700a45e94cf38afe2992578c44515e12cde1058b37040d333e27c8cce99e313e428a4cef87fa15a2676c3d302c2025a675c3d3013133a613481d884df15fc1374ce78aa2157c26f40d3846a0f542798afd150a14a412a8257012e034c191829d13f133962c780d50521338e2e78c2699c3095412b8cdf853a07fa63fc34904a5))) (q (q (ReplayFast.packedGroup 6 0x1ad423b86ca819b153c18a881d006e0444066810b192a0eb454040cd819a113c0d383550c42044440e803719560e5c083820307560e8403f8011002a1d82101c037103a0822083c111109e1c6c10440cd889e080c2a78315103a11cc01b829904e215d464a80ed005e155465581070eae10841d380cd0d3e02cc14c82710afe34b464a43a782221eb4561849700fe0e9a083cc95053203b4017811100ee04440838732840704442a78315103a00dc0d18203020f041c085801d1559080e08887ad192a0e9c01986fe821304441018108892f0e6c1cf84968a9f0a642a7481d85320c4c2a7cd3b0a9e09c23b0c2990046325401780ec8e6f064418a817083cf0c4c0f38d3a872f0a641cb4735809e0f34698420585320812399c1110f5a0e9e46783a710891c6e1d08d628e2f248c47d470994060de41e684dc8dd316242c58622889f0a6422784798aea09c2227c037192a113c1268aba88e7162c18b8d3a889f29942bf870a840b066407641cb839608121fcc29901d90e9e467883f023a212a1cbc2710aaa0302116c3f9109908566038106806f00dc64a420388a61144380403785320c4401b834f03722caa0f6c21f0b6e0e5a0edc1db03da1ccc23c873683db11dc23a873483b71c6438b84730e350126024822d0121072608486c1089a1afa084c6c90e0a113c384403783460664188829904e2154458c854f1a7630d42bf85750aaa06440dc8cab04be07b40848017003e2ddc10181db03c228cc51a83a109fe00dc37483a70322069c43b881d0ec2344c0e48883042a085c43c487788e221da084c19103320a6413883110a9e34ec2a88c350aea15540d38cab02120e941d68441146607a40f388779b22108240ec81d10ee084c10f89aa90ef21dc10a88969b230dec20541ed83da08945bb8a33075a0422595c29904e203b42bf8b2a9b1f1d3c522874c9b1b32b41b64d8b881a188a6c4c16b0d3d2c061e38b009b0f13e466e81b90a22144c26984cd15ee168c1b0856908860eba6c2c01515ad026e016809b00f5360e52185249b0308ac5524c5783c20902509c3d5142526760738c9103f207c44ce816302ba33944b78686933b324407380ad1a6a06c41a3833500ba315c34341c9932e14e44ce41c589f20822002c1c9000a07126bfc5ab166d15962b2855f088d0a4e340869305252ef61ae8bfb177935f60ae81631a4935ee27983d116f9302e27f8c0a9aeb0ecc6594d7187ee35461e381211601118608983f30c5e11823b0c44114a91d6e27e8c0a8eb3007408742e380c6017c0218bd0847f08fc4fa42df8dae046c3a142db85b60b7c17582e50ecd0b7e16d876105d21d6216dc2df05c60b6c3ad476384be0a5c14842d585ce0b543b14765874a0e9c2d642c7858e0b8416c87649a7b01140188b6700be10442b38a029a73012c6178d39016d2eee018804500c123f609088fc96df12fc5b74b91876e2e424bcc35d177515be2568978837713340dd408b8ade022a666c3bb09d50fa622183e8983f13fc66647a78f361e9a2d2c5a5075d292e5258c4296032c04642862f183d34ce220816b153d19ce1e380690c7619cc0058bb296df0d2c5b74b0582360f240a48b050c5e305c00080031681131e11d816b098d2c7e1c688fa943b2b1c50e839b163d33fe0168a6c89eb052438c41bb8376138c27a481d99fe2072681c1010415006e1ea801a99ff0e4447d4ceb8a462944576432d865a240a466c3eb06d9025e5d081271199006e53784ff0476006400d83af012e0b0454a4cc980620172592c01316492f8e009801700bd1dbe00c801500bd180630486010edd1dde30687768d0b2d0c0908be30d0a000431c8c16972317345c84acb8b9a2b2a5e6c43507da2f3226dc031158e0db42be84da8987130c5a24c4189ee0e9c0228cb318820f641bc4cbb828a2b0a647c44106be32ea280c4f909b7140426d4af997e2004457c4c8782d6125a641c3d11a791cb603d8015166d1cae21e843f075a0f442f78c290a22148c2e38bfc89d7173c61444c7807e33aa0f2c1e5098e13aa394c14917f10e5e03986370c6a1a543418293872e141a045c29301150b2666d85288327064c164872d0e520b1c395472d85b20b343964c4b98961db430487749897181c308877089eb13d42644c4197ca2b1a605c35d0762308a04ac095063e024a0edc02f03b60a5c6928af501752e5e1db85cd18511b5e08d80668dab0464109807481a30f8406880c08ba312e42e8452b807614aa122c6d7048a1b525c0c79b0f6d2d2602583cf06f52c8e14182770402098a560c3d11581098e131825f0066075a590c133172d2a6e27983b718451c560518c6084c3098c1308b808e230f544fa8a9b012d1bfe03d818387422b820bfc2830502098c1308205041613fc120417b82fe060c0bd872e82ff1c540bf871085a31bc437a82d10dfd1e6e502879a8f3b0d7401a8a70850b0a0c1408277050a1e72574c02d0f9929ae13182611aa1295e605862e940b098c1308c4a8f3714fc3cd49cb876e2dd247ac23507aa13cc29347cd84c609941af8b208f7b00fc36247bb871a20923dcc113125d0fa61fe83e8873310cc1cc8cfe87d302fc1f447ad853234ca3cfc0bf17611c9e1f684b90b9a23d468185b3886e33222b1c5cd0a1d09461c58250855b13e45be42518a72028c3f741698862) (ReplayFast.packedGroup 6 0x13d62c7858d06ed139e2d98c6488f309f413c817488ef142428583ae88eb2fec6bd431583720c54696447388e6144a1b0c5bd0b8e0d82239c5c50baa0d82010c4f907aa08ec5b982090032008404c82c1075111ae1438279040111a63408675183a1162142c42f0509114e25b899c88a3120411085e70a51113e6bc8a14889b152429f88eb17ae2402210c23b1a71107e57b8512875313e41dd83ae874f0ad4180439793f60d621b9c207041206fc15c8b4486a3140c15c8ae0869f0fcc33f43338af609c218acb4703b9025604a8170861f09e4120430d809e13941bd409b8776026a17dc4f3193d0b8e10e8a9085af17142b4428580d22baa130c2a114b1037618f8b2c8117022c32180dc84b710fc248424d8aea329206bc0d718f9007e063801e842b0be4601420589e20f2433d41e78f0a2ba43e041cb885e127c52d41c982fe03120d3c4b514fd064608981490d6905fe535879b0fa22814297828482a31e6c3ca410d821e04f2085c79b0f81041e3378a9081e31d243a886050c1e1dd2066c4a319a103163cd87b0812309840bf4077826628b202ac6f3058a1be201bc4d11779007e14c801f006e068c0764037803e0a6407681c9006e0a6402a8c5f1475015601b819100aa01dc0a881c9053228ec048841105f60bbc06682fd05de0bec1a086eb020e031469b8856818b041c16180c51a6e24b2062c2170e1a1bdc381859904b615b463785ba812307246538037032205e403b815105f60bbc16186c70dee1b34078830d0db203143834055840a007e0738151006e0bec177809103ce015400f839d0752174408682670d5d015602a8037034e07240ea81cf03a2079c03b81510afe0bec17e8023021615642ad80c103960da457287810f321e4c090871e8397163c210410b8392069c02a81cf03aa008c01b809105de0bec0e4815100ee079c0d3805503aa073c0e8857f04be042c262820a8217072c05f805f068602cc2b484450216023c55d40ef92b20e9c4ab4055806e069c0e481d503a2079c048833302a20bec177825f002e015401f821501de1c7a0f3c1c9053228ec01b82fb005a01fc1d082ef15c102461268037034e0bbc1878299012200dc17d81a716320b5c0e481d503ce0bbc12f80ef17c60852077c2e301de1e02187c3131575093614c8037034e0bbc12642d7853200dc0d382ef049a0c3a101c1d5039e15fc12f8bc9191a0b5c101430f806e079c17d86b68123028c04883568593140410442038b5a0d820d3c2991476072203bc1c9194e01da077c79102261e4a03bc30f053200dc17781c91476080c14c803705f6069c0778415039228ec0ea80ed00ee0b2413382ef021a2f8c126c24d15750c3e01b82ef05f60a640e48a3b08360bf438d8ae080ef01dc05482d300fe0d5c18a84c0849b0c4c126835681df03bc0f382c982a200dc17d871e81df079c20d815101de1d2a0f3cca7039103be01b815105de0bf4161861b0bfe12d43a381e701de03c439b873c83cf1d4c187859b0cd21a94619875083b7363426f4183862e17ea0a8c1c9006e0bec1778299147607540a8818300fd054601b81c9053228ec653841d083e105c0a880ed03ce01541a782fb05fa11a42c482ef01660d441a984cd19b633b433183330c3234ec24882c9011e042c13381db11e6152448b42c99462139c27982c8869f0d0c33142af86e6211a133ca39072e212a0f3c1d5194e1624177805f03ce2aea0a8c34f006d0316062847502a2193c326867d0cce099c2a682ae87f3045c27a4315873e0e6c18a831709350e5e4208117107d01de016807686e7241c09088da86a302dc38a80b2839307241a881a30eae1d32048c315062602421a8c70b039300dc14c81c901da0d3e1a28662839315d414c8273005e072402c8a7683930a642ba82730b1200dc12f81c90cc60ccc69242d78752008a102c205034e0fe2102c03705f60bf42348c7505f60bf41778203030611aa101c3ad15c1072e06880c107ba10820e4c02f15b6017a084cd6d11bd041e08481c8819b1b1c37b80f10da101e61d98372806f00dc03c80cd03c2072c64a40cd949e0a6423c80cd0532113c03c8287069e068c01b86f6819b080c14c844f00f20a1c06683510bfe0814229856d05ae166408386a10cca0abc227829900f20a1c1a7819103461b42157c30d055d081614c844f00f20a1c1a781a30dbd080e14c844f00f20a1c1a781a319561c1414c844f00f20a1c1a781a71956068c38080cd0532113c03c828706a217fc1a78191006e32ac22887450ed60c3407882d70b32298433486a504e215ac083c2d70b71033614c84790532113c03c8287069e06640d186c680f30a6423c820300f2041c0668cf30e71024601f8090820f066409d407980f20ee4083819914ca08142bf8c95005e0e5a083c079077211da03cc07918560a646548ba30bc2187c2278107089a033438f444d853201641004107853232a46158b1880f303342a7831508e6113c31083550332068c65586bf06aa06640d181a70532325413880330aea01e424b86c10d92113408386030e75041e08389e48c43080c12f854f051629d409f8037192a060c23bcabf1929080e2a78315089e00dc655820307420eb4085810f033230ac532801306aa15fc64a8bc1028a0e5e1cb8d2c874f128c24f8954872f1d5c03d41078d82)) (q (ReplayFast.packedGroup 6 0x1d343bc4979815a25d60738cc892df2a1c4acc01915ad0af615e82c8925b179c60249238b7a1892486c67719ed241e0928ab691fb13cc56048f7897e0512479cb4506d501fe6c2807e808706e451a8cdd01fa0aec011804304810a6e019812d174628940dc8a9919ba08dc07e802300ae363c555829b1711238e0558127163123861f583e491bb15244cd48d78a7223da469c3b914da005427c8c9f0e35233e1e8876f09fe1caa39dcc01002a13e439d872c89b30aac6c04315806606e459b85510abe136418a447588ea2d2a441c2ab038921ee0998a6c85f30be46784877814e289242fc3bb10bb06e438d441f877613e4357841e90af049c562484f8a9222ca389c3d10e25205e2a48816909b0884388484589fe2ad2420c441165d20fe1ea876e900b0ec44024131887604c4368481d89e62d82402c4350edd0cb619688f9065623aa149c21b0b6e048c1494803856e31da3acc4ff0e730f443ac87388fa308d431947c187a231b454647bf802630223d8c3d10b3e1ce23d5c3e717610cb6193832c8ef308ec103473d977211ca39cc3d118d6283c1d7406b80d6303a385cbf5169a0ea212ac25511b91be61e887588713307c46543818e162b0212ac2550a7e238a12ac25507021be41c480310766156c563857d07d6132c1158b73038a079451b47098b8a30a21c4c70900621e6c1d9855b158e15f41f584cb09f2144c29c87ab0ad216f44be42558df21cf4428873d07121ce437c853f10061de4057822b16e6095c12a81bd19bd1de61c4853f10061be439e877907021e6c02347ad8572082a3ccc59f088d0d7659a875081770d7405d447786ba11da06ec35d01b9007e1ae801e81af0d7406b43a986ba0ea2063c35d018d1e4e1ae8a128f230d745d6478186ba2f223bbc35d17051dd61ae8bce8edf0d74550476b86ba2ea23b0c35d14e1167e1ae859e8ebb0d74611475986ba2f7a3abc35d14151d4e1ae8a1483a70d740e943af86ba0eba011c35d00451d461ae84eb09e60f54509823b19862a945b982b9037e07942b4852d087a0d8a160c35d09e600fc1ea8a13047624941608a950e9b079429343818702236a3a5c56f12e91d26132810e8e8f0d7454d47458a92254a39dcaf70aa2157c59f47398e761ce429f802d1802238a39ec38910091cee37c80a90e730e243f3473795f6254a399c02d027e29b2353c31f0d4e0902395cd7f04151c7e5948b0a800b0b7400243e387c62ffa38dc4f9083d18ce2c686328e2b234c43247138bde1682384c5390e111c2e1d68a9e8e1314fc4bd438987122372382cb9711f11be62a488d6808f0d741d98b4b185208d41ea88f5142611d42cf8a4517ca0a3413d82870886011a0efc12503bd16062de8b62889f160414b827283c7078c522418186ba113a0bec14f078e046c4ff417b82f606140c0817d0e251a962be8adc85d300f41e18b4100062eba172c2e905ca1bb2137c29703a209ba350ca9d016516963a789f10e990d8e1ae8aed0b4a17ea023c171008d0d8642e88ca83d7010c0f5435f808a297a1aec6a50df20d7c1b1835d17021a841b046a58d4a1be2381c5f10a511be61af835d121214fc37c4701824219f237fc54913291be61ae835f12091bde1258d428dd7078429345438a8607221afc35f18e504b60968a6c841b0c6c10645718b3a15c45a745438a861e5236fc27d0eb91b6618c8cdc8c3f044c30f46d189f2311a366c0450e110b5617082d48d6318243bb4501879a1402186c3cd0619024653580908d5f0054600469b879a1a6a33acd5319310e6603583988c070e846204489873e1caa239c1231a1d0da62be83688757053c46540c386263572045c0c301150e8e2448a4286c719d41b1835d0a7a15144de439d99ba168c52443638cea0d8c1ae85470a8a265a177c2ef19b90d8e12181c9073a19d41b18979075611cc1d18d8687570d74301436386be11cc12181c907460eac63586a50d5e0d8c2d046af873a341a352c3ab073a144a1b1c3ab073a0d8c1d185c30b3a2932239c4730d4316242c686b088e7090c0e484728cfb05344ff467586be19d41ae89b7071a273233ac35d121a0e0448e46698cd22472337c9cd0cd3152447c447387560e74239461f801a0024322863b0c3d00de1d980368ccf1a1c63f44db8742136a332c3b107da0daa327c43b1395193627c82b70eb2082a321c1591585188615f8cdc80df0f0401e814d00de2ee4564461f8292328a132c265017e2ffa2ffc5490a8a23e22d9c1450e3e15b62d9856d023e048c42545a183d2291429145098c3e00bc26a879b0bfe31c4284850b0b0631b42d045ff8c3e0e4430f802f0a721fca2d0c5090a1617fc2c185a117fd187e01784d51a9e241230cc01100260ff41f283a506f110fe21f8bfe8c1f2814498460587ca2ffa301c5370f7d17fe00883cd06f20f7c5ba45d188ea0ecc1b745bb850e17c427441a383462ae22dcc1b9136116ce47088408b3709e413d827704fe09f45b2406383ee00bc031876f0532075a2b6c59b11fa15b443d459b91c2217a05dc04101750f4e22083d3190d166665e88ea842b03ec18d82148aff12fc331419983322ae204cc84306fd011e02380988aeb05b468a41e98a4607a4294456d824621122b5c027043201c22adc3b306d915662c7896e8a9f0d445ff454d87da178a280c4e314f5) (q (ReplayFast.packedGroup 6 0x127c217847b0a92179c55189528ecb294c3b2477d89ea1e6c43088670e2a0ecc6598bcb081a15b40a2816f07561c623b2c04514be0ff420183cd09ea1e6c0188bcb0182008a37fc3b314622b1a12cc2590ab516a60a688388ab7011c48745218776156a12cc1770b5209640238549071a26542908633999a17fa290c7af005a29b43cd84f314162bec53f8b3517ca04fc15f8bcb059214842ff85bd0ec909662d48177008e09542a4898310e609641c685ff133a265212cc7af0f3623ac1c6899515f6268425682588b531e6c1158d810c662dcc0f281bf143214941e88cdb169a16a452185c709be29fc5f2469b8766156e5058a7f0e122f9212cc0310ba2156c1f38910825b00b4096417796d61bfc1e688ef02ee0964065877c84b3090c0e4869a82ef1bfc0228a5f07fa100c1e684f50a0223bc0bb82590f2a16043bec77d11e1264e108865d0f6f06d45344259848607240568a7104b105de37f804514be0ff4201850117e623bc0bb88fb15321edc3ca8581109229444c78993130a26441098d0894a32fcc10c877d11f2268c68489a48f6f1edc4cb858114a12a660228a5f07fa100c1e6850117e6090c0e4858112f929c653886868d37011452f83fd0a02100c2c083cd09ea12ec1db84f3192207e43438d59066a1a6c57140cb81961d4a54bc7350521220e110888291df23bc3cd86ff008a140452f8a4588060ff42ff8581879a13d418684bf14ea160433a48ef8dfe0f342798c6b015a1e6c02288ee92fb36045218aa291df2d6c00a8c9114be07e42018d5916e51ec62a489828dff011c487804712fa05dc1c686fe82ef2bec0bb427784322a5a0d6ca450a4905de477804517e21ec447783b31966011452f8ac709960f3427a830d09e610445dd81fb04fa09dc13c8297053a103451886a502ee06b40a185c509e6160c2d5830291df011c48780470f6215244774a97842223aa488c1250432248421789108f6305fc056803116ba1ec253fc03107d6156a3d8c3b309e608ac56b8b351852095c0f281bf0f62185c2924a7184660cd412b44898bb2153220fcb21083d09be27983d109120eba03cc1f904de2e2c03c4a5d95ea02f40114727876e10ec3c9441f8776107c093807c808f1c9c12181c906ea27ec023492d89523432460c3c3007a29c23b0c02711d1098e0198a2504c62c8c02b876090bf00cc1698bdb10bd22a6279823b174a0082032c02d05a623ec27983b70eba019404d88a9115e229c0b788c1172e052c107892c946f00b416988fb00ca20e45cb820f124e252c4c9811518d120e6016883914d924b619483550e8120e60168c01172e29741948740875705341d5477f823223423bec54712391c9e393804707060e1c57d89048e4f0e1c4788383008e0e1c1c588210efa1dfc3938547107122863cb87950ad11d3656788a112bd1b464af8bb3137519f626389ba88af04a436840f5914603d4424408f87aa051c047892d0901011e1c3804712290246012817c80df1b5c60b88ca808f011c1c38090808f01bc3a6837512fa011c22b867d070e237c17488d08cfb1ef4023845717560ecc01e83c3070e1e44474810911be245c013867c88af01bc3de81c9008e0e1c51b8a7f08ae2c5c424445787660e1c22b8849006a12645a58c29027e132c2e2838b0ab61dfc5a24457876600f41c38791109200d45368c29022216bc54b838b0ab620cc1f3842f09462ecc5f08456952f0e1c46f4a81983e24ca53fc38717ae2122538c1490e3d29ae1d98b4a808f01bc3de81c9070e0dd451b8047114528de037874d870e23c2037c387122a0e1c037809187161fba037c7bd0e9a00d4536811118020ecc0488387014e28dc47d813f0f22237c0378916946f282c2658b53140a0ecc2798797168a23f62e2851290f721ec05a8c0090bb23f448b474d812228dc42e84f30e9a08445ce862f0c7628041108a61840e294e0da865c90bb2bbc3dec387070624123a6c38711d10f06093885c812302441c3838b0f7a1d343f1409186ea26d42828091070e0e0c45c89b914a6261c5ce862f0cee151c4df866d172a349c2f385ef028e26ec4af83c1085e128c2404a53870e0e0c52947bd870e0dd40188a0b0ab60fac45183b309e60f543c987bd18d616842d38bfb17d2111a3a6c3d509e60dd43a642c180620ecc1604a538ba622e2528c547137d2926673855480df128c03745558aca111c2aa84de9477290c66e4a398c2a309a3a8c54711250246048875094632fa41d74091812228c2194c8fb065a0ca44aa4091946e0dd40484a37870e2122023c8f501a616340234a31870e24623a8c387114502461dd879309e60f5411d80910042324c3bc8751143600640f285550aa2111c492848d0a5928b61438a4514a120662a488188fcb046c3f2484d89ee294a3f5c5490fd51dae1d8876a8b5b0ad42d6424982f231741938147109a092250ac3b7198d096e5a285f304b520761db881c90d712dc626435d8a9221aa160cc9306ba0b02509c4f914351f662a287d8941f2f941b5435d876613cc1ae4a0b87662b1a41dcafb107527ee1db84f30456341c5b98c29172e15dc0f281bf0f6127960aa8a96936f31ec56b49ab8972316a403c549100d1ec61158d810f62360a4cec3b309d525f6056822b15ae360412b81e5066a0d3450c852507a216a42fd474d8476) (ReplayFast.packedGroup 6 0x14004854901462392004c00501360022015c3ef09e6161425c81710125002601580050012019401f8a5f08062fcc0bc80a309e617fc2c280f4812700fc0518711047e08f45e88593085501be04a809280cb0e340158bf30a92019400280a3172a1cdc4ab406580ca002400285490892009c0518b930142232c037874506c203bc2188635076632cc3418b0680cb0e3403240f582e2349a032c02b17e60014004802b00ca212c57d884680cb1524224803f01460f542798871076632cc5be835307b6111c2cf85a70bfe11bc6c5402b871a011c015800480130e3400284c70012001401f80a307aa13cc032822b0e4e15244cd899910e20ef4253842f0242009c033890d0c5d0196023802b8a921e6c05182c11329002600289e507aa13cc12a822b13ca028c1c68744800b05dc12c80050012193c157802b17ae00b416989cb0e8e23ec216816f00ca249c4578991130a04540a483c7024628da032c259000a0024327802b17ae03d403288b481eb05dc12c80050012193c157802b0e8e03d40b7802d05a623ec5eb81491072083c47840f58e8e05bc01682d311f62f5c453892b127e083c2d4402b855e096400480050056193c424811311a100ae0048747000a228c00482fb02ee096400482af0c9e05bc01580b302761ad403cc149029a2352015c259001200a61e68b9712f9002600480051229002612c8bf30052096427980090776160c03c8365079a01145248a5f07be111c2cf8c6480530abc0028009025a23ec1dd879104b22f5c03683cd122e03d40a684a3196a194462e88f0801301e4157800504b205dc01488bf131e222c0848bf3001205344eb400993ae0f1c01587c70f920f3402289ff0012297c1868bd30806070c4d1402984b22fcc03c82af000a09641e6824f10de22bc4c880290af9093e00288a300f200ac157800504b20f341278c170c5e32d448b424f800a212203cc00504b205dc03c8ae9057a241203cc2af000a096423e807910fa22e44c389b9079a0fe203cc259008a01e4362838880f309641d98cb3008a297c0bb81410822001447d8259079a13d40228a5f07662b1c2658cb3006205dc5b38bbb016601e4127817f1852064c2d186a488fb001412c83cd09e608ac23e89868a431edc0e3447d800a13cc12c83cd045626e4157887d11720fe60138c1707f22fcc4dd422b808a0ecc362822b16f90abe0bb800511bd048e32986510c8e18ec62940cd8776048a002c38d04b203345eb8177000a0abc57d884e855f2f5c3cd82bd109d001606680050a922f5c2a28704800b05dc12c80cd0f360af41dd8005025a2fcc091c4f30b0629245fa400582ee096406682af0f360af427983bb0b0610b45eb804517e6297c1fb88dd029a0d3c344868f0d02196c32b8549094e2604475899902462af40c482e100090d3e1df814d094e11f215ec4f30776160c1e6822b057a1cca157c2af17ae18ca15ec3cd09ea1482157c73309e60eec2c18bd70f360f343a2822b958e13d45f440cd871a09641e680cd0eea033417d82af04560964066864f02ee227c15e88ad114a22ec45b834f004e269c10c8637001a197c0e342af845620ec066422b871a03343a380cd05f609641e680cd04560abc0bb864f057a29ec2718659069e239a32cc3cd09ea193c1db879b0c5e18d432a85450cb2044c1f989c30b9a04ec68c46598c9e1e6c49789371272053425385cd097234441928674869f009c2b587b900cd0abe066874704b2033411582af05f60332157c64f055e2bec429811510f10abe3278afb10a6220443c814907e619444968b97110908ae066817715f6236a066c38d04b22fcc066879b04b20f3402282bd0f1615244598a5f061a100c0e140cd871a03320e1c22b12fa2a8c2f88666819b0d3c3cd825902ee070c1c48bf3019a270443f8989055e009c0a683bf13fe001c2a489a71332307c49a40cd877e0f340228a5f07ee100c06681211602262c0138c170c5e152431d864513361a3460f8936819b011452f83f7079a13d418683bf0f3613cc440814d019a1a3c2a286410a92221463c887104421c0c333457d982e0fe665a862e838709645f9834f077e070c42582bd135e27044c48219023e05340138b7113fd0af612c804514be100c1e684f50a021e6c0bb83b319662b1c5a2857d08222d9c5dd80b304960af434341c3869e1e6c12c83cd008a05dc25681c314be13d41fb865902422c044c583b319662f2c206814502de0fe449446598d3621b20e1c34f04b20f340e18121004e019c3178cb511fe08642a4865d0eca06d456b899a83870d3c256879b04b20f34022817714be0fdc34d88791102048c0a68cb5190a194432c867f001200040c48abd05c20b740e1469b89ea0ecc6598bcb081a15b40a2816f07f21c640a68858869f09645f9834e88ab0f3401884f50ba10d3e1c6879b08aa0e240bb8949069e25821c4c69b04b10d3e0bb825908aa1e6c1a780270d36258c15780670c5e15241f9838912a51a6e1e684f50d350d3e3cd83cd09e6218443387150f061bfc133834e88ab05dc3cd8259079a13cc3be87a5129a216c4a78947093e04941a7838d12910d3e21783b319661bfc1f388cb069e11523bec38d02ee09643be895b12c2219410c87648efb05dc46c817704b20efc1e6804514be0fdc3be82190ad618bc33b876512c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c404d82591345026e058802704b203143d988b5125600ec0be809a822b02541d984f3079a001404781fd00de034c058811b140a08443d981148237001405886d2822b28c436e40d3800a01bc04781fd012a0ecc069804b09e6084413b84eb134623e4537823b1436249405b8d39125606540c589a50236128438e40ef879a1a7c602815f06c5034e279823b14c1026e07789a4812b08ac0378904811f01bc42483cd045601bc002808f104202541d98243039208645a58c2911f6132c26885cf0491025604a87e30766009c1e684f318d6090c0e48071013611d4419409b8c5e20c404d8d670ff5026e12181c903f502561d9824303920f34279804b046a026c4fa8c0506460452047c06f0456009c1e6808f043223ec04a81c301a60ecc275897c827700ec0be40d3917226e44dd803b02fa2a0204ac3cd11ea08d406984e509c61a7c602817706460014671850f185232b42a885fb183e0fd40b8827d03fd023e037822b079a13cc63582430392023c0778904811f08ac037808f004e01c409d8243039202520fdc3b3079a13cc6358a3116fa14341b7836b002215e41bd84e315e104ee317863b048607241e688b9137600ec1e386d1010e08840fd897c811f0f342798c6b04860724037804b11ea08d454384e30d3e30140a383230bce0d4c1fb848f01aa05c409d89b90e9a14cc047413b82762df2047c9b912be023c4dd42498eb225f2115c38f000a01bc3f741fb89e60f3429384e3180a0c3463584bf0be20d340c480e90cea184c214408f885e128c23f406f808e01bc115808f03f61ec2115c06f04560abc1ae422b811e01bc0028391100e00141e6879b05f608ac07a880a845700143cd814b0fba193c3fa82fb10120464621862f07e61d1c40741db829a047c496406f800a011c1c8806f012608ac037c391000a01bc0478b970fb101be0478391000a0abc0fe82bd00de02c41c681db0bb20b043cd83cd09ea0edc27982490a190b06408825984221b4a0edc3cd09ea009c327879b04ee01c4317875304b210e421b81ca80df0f3427a808f0f360edc2798bb50b861e4c21c82bd08e20abc327800503b614341a9804b09ea1e6c35285e3080602dc03741db879a13d4047879b076e13cc5da85c300960abc00281da857b0014157808f07221d1c40c42af8052023a12cc7df0fee1c8c40d424f903a092626884cb047f24c44e5422b811e07ee3cd89fa83b7006c49280b7032a062c53141cb97ca1992014c7470051052e1e684f318d60edc47a84e30b86144a047c005011e0e443f4408f8f360014004808f07220e344118817012b0f3404a409b879a08d43c9869f091a3012047c00507221fac1c8809b004e00241e6879b000a13cc635808f029611c41c6857d03b60ecc2888c29146216bc3f281ca83b70f343cd87ff143225f456b84e30032062452f414b8296070e4ac8bf082970e341e6879b012a2092047c391011e00143ed408f81360024002814b0722023c5da83530d4602dc3cd8a44811f10bc24f83bd0096009c543808f0d1218c460b87e683130ff420185808297026c00480050722052c2108818829730e402583cd09e608d45438c050d3e051c1918189100212b40a54189846a1a7c1e68c0502ef123c1a9414b804e1e6c4008c17024218bc31a86450caa0e340c4882507662df41b1842d1942296c47f85af059614345858a310ff9045608a836282770ecc518844511e5023e0258235150a023c34f412d816e130436d412387660dcc5b9801506d9026e1c8809a822b328407a4095812a03d61d984f318d62a8c6c08d07146227da077cbf100221742050c3bf0c7619dc2288c78813700143ea409587660f342798c6b0e122d2c5f284cb09a20fac30c81da812715244094009800a0022032c545105d00ae01d87008013011c1c887ec800b001404d800911d2045407a80a1000a02543a3806513961c9c61c8009007e08445ce86370cbe00ac3e58547140e27740da8a5f176a26ac11d8d2718aa100c618402b822a024c07a80a1000a02540328009173a18bc32286370cbe08444e584370e8e1c9c0bc8c39007e0f542a38a07001a297c1868bb5178a1e844a28777080600aa050c115012a001457d87470e4e024c00480a3126626ec4cb89870226052c013821100ea18dc317865f0c8a2f0c00681c6812b045404980050012025405080ef02f2099c47481230a8e08ec42e891c8247310c317864511a234fc5e940a1822a024c07a8009000a23a448a80a30142131c48b40a1973a18d432a86370cc2084427984a31326028208ac0091091028612488fa812b0024474809501ea08440138093014205e4032800904ce01d431a8683022a2fcc2a38122822b045448a4123800a019461c8009007e0f5427987cb137627741d98ac716fa0d4c6ba84cb0d4a11bc206859f0b4e188a08acb4307ce35d448240f580120014077c0a311e1028604a809300ca002400283d509e608ac4dc898709e60f54115867d09e60f5411580a3132e0844013812100ea18dc33086350caa197c25182490a4223ea04ac09302f200140328c39001200fc05183d509e61e14445887d076632cc56386ff16fa0d4c22a841108de0fac2068be5061a29f442a888d0b3e16ac2d381fb089e0a7408b84a3027a0c1431383290e5d024e0048005172a237a032c55b0013) (ReplayFast.packedGroup 6 0x9c4126801b022a05f4065818b0ada06cc0d58b6f045a0e8c0e040cb81c21adc31684bf0ad9022e00d8115000a05441e684f318d6016c062808b0b310326235829d013503162858d8681170b6c0cb86bd05b21aea02dc08b008a00140af80c500b60ccc287405b805e07dc14c805a818b048c045c0c909e60f3400d800502a211ac04d82970a1e03140ca8a2302be072c0a281430196287c51a8c3b03ba022c0e0c6fd0c121c3a045c01b019211ac28784f3079a00140a8809b02be072c0a280c50286032c14b8cdd057e2ccc0bc82a31446070447c81fb0df61b3c359808b0de107ee12386e683bb0f3451c851f090d072e00d80c502be1b0c2ff819d95be23ea0cbc6e51a921bb20cac30d14cd062e35e86c905c21ae20beccdd0009038647d854b11d5032628780c5000a0e740ec40c5819203140af80e703150326062801b079a13cc0648a29054611ac141809a81930014064819d0a1d032600280c50192143c61581d88193001406280c90b8e29940ec40c982be03140c583cd09e631ac0a884bf0c5a03240be84170e6903160af80050a1e03840178045018a016a070c50f079a13cc0af801b000a06540cb81fb03ba050c25f81ca804f038401341fb8c2e0d2c0f4820083bb06540af84bf0365065e0ca850f000a065c25f819d0286057c00281cb819606c20cbc1950a1e057c00281970366067652781d8832f12fc0cac15f031715b40a286c280430c34010417d8c5218b42f88ad082bf057c2878005022a00bc062c1f7066603120bbc0d10045057e08a814b99120012091c005005e031208dc3cd0142347a08ac0050036174c05840f58ee61834305876c80eb01d460d89be81e3163c68240ef92462d8c31240e181c20b3422f40e18dde0b6437a40cd814231ac15d8d46819703ec66e4093879a147c04983d906fd0156168805505960b7437740c58372077204dc6df01360802050c323063e14a204dc9f90dd5024e2bc8a3c811f210c1868bbf14bd019603280e105aa1d9c166876880eb0e441c6882680df18043588770806f08cc01b4065864a0b1c0704037980a0c5c129402199ca210c52f401b90a20012004ccf90e95001602380050012243a002c02109e6327c002801b004200dc2798cd907762dd4037801b1152008201bc24303920192010c00500121fbc00d80210012001401b808f10f600d403a408f80360084025808f0f3a0282047c08f0096006c0108ccd0012001401b81fd07762dd427987790476249400a81bf038a29b4066821505f20bc4246848509be15cc078891c811f006c55780218036024c01a8021011e001401b81fd07762dd41e684f3018a2814395841f14da2cd45358019037e06740cb827509ea1d7c52f846f08061a9415485ab0d3a0b22049c01b006e2814010808f000a0eec5ba84f30e5603bc00a86af14da062c0cf80cd0df20452047ca050042006c1dd8b75006e024c0938443088a0f342798a6d002213d41bd84e30ad2023c3854093800a006c1dd84f3016a1abc681807c806f006c12181c9001200dc049809b00eb0e3c48240378036090c0e483bb079a30a42cf8b4b16ea01d401b80f50aa900de00d824303920eec5a58c290aee0f342798c6b16ea2bc427185270a4615c41bd80111802092c3a740098012006c3cd8065006d01be21c83bb0e561cb400a80b5026a29b2032c3bb16ea0f343a384f3185231ac5cb85c309c633aa01bc06f00361e6c0328005006e26d204dc01b006f0eec27983d1075e10f45a58c6b006d01be00d806500de0eec27983d1075e10f437c879b185231ac2ea856909c6148c245837680cb006c0378ccd000a011c1c8809b00c9028661c84f30476048a04dc01b00de33342ff8093879a33344be406f804201bc3cd801b000a011c1c8882b00ea011c002801b012620b43f083bb185216bc5a5849f085e1dec3cd84f3071a207c58b849904aa04440a684590a8a19fc417867707e602842de834f0ff20e945f283f7017e238203ac3bb09e60f441d786f918d6026a037c02100360eec03a86f90f2201bc1e6800509e60ffc467872d0032005405a837f14da12dc065818b092901d600d807502360eec5ba879b0aca0f3427a875f168a167c61440758f36006c03a811b800a01bc1c8854902330e3440841159a6a026a077c0b5027e01f2069c1630bee125204dc26f0135032e28f89f70389031605a8ad4813714445268cec812b288424c812701690086010801a811f15dc2894075879a13cc63583bb14621c2a037c01b0f3601bc1e684f318d60eec5ba8ced0b3e14442bb85df04de01d42aa879b079a03d203ac3bb19da14442bb879b142101be1dd807e8037006c03788e88037011c037801b121d00a65788b74804f1b8437182c50dc9006e037801b011e08ac43e806f0f0e1e140148875049e1d4200dc08f05f6009c047864f04560f34037800511f6086400d809503fa02c43a389cb087210dc06280d3023201d435b86370c5e118c22e865f0136151c077881d0dd2032c5f281c70f1a187c3d340ef91860fcc4ee409b8f66026a069c64f0f421e8c0e540c5926622e44cb89bb02321d0c36a40958052023a00dc08f076e006c0028095016e0f340658747076e08ec077409b818a072a04ac2430392052a047c06f1092001404781fd00de025406980b1022a026c12c88148137)) (q (ReplayFast.packedGroup 6 0x143c2ea81bb0b8a15a420284910e6a25fc0588ce904d228a461d8425012628d2058c663032a076204dc005005203044bf801b077605440048a8f073e06ec1e6850f0baa171404d8569080a1cd424980d302c205740588291067a19a438386110df9031e05b8ab5018b099c09e86c6818300a4002800902a2030454785f317fe10141e68a350a3e0dda060ca8f073e0f3424884050a9d023e1798cdc806f0f34186801389ea016a004c08f00260014014800909d60f342798151018214542e282fd030600dc0ec40c1800a00a4047815100260f3427980c70a120bf40624037853a00da047c01300520f342798243065e0cec0e48c6b011d004e00484f30a220014014800909d62bbc03a800509a600a400d8013001213ac2608b9b02a22bbc0dd83cd09e6031c2e2850918d62dd42b48ceb07be0f6c2e980b10982297c00c80c101ba0c040e886630382147c12280fb0722046206ec2f71486075c52081c0802700242798511000a00a4004801309d6135403a4013801213cc288801b000a00a400484eb079a13cc0638b7519d6174c00940c9895212844b34013800a142443d80130cc63274554401381620704613851f08d609140098706818f002461440c185fe066c0eb8a41084d022e258856f094a25c2004c005005200242e78a3b079a13cc0048c6b0052142c2e285d5000a06ec0f4808b02a215a41fe80a70dbe11ac3b18c3b06f1029e56d83788137198c2cb81d8811713cc00483cd0a5231ac014850b000a090c0f982330392023a037c3f7160100de23586df040227e40f0852c802700dc25084ab13490026002802900260bbc0044037935212944d14009800a00a4287801303aa073c0e8826904be0f342798c6b07660eec1cf80370012022c521806f060e04f404780a10bea1d22045c5ed0be22ffc4218023017a0f8454b406f89e600a4002839f07760ecc287801304d207440e781d5006e002412f83cd18d606ec5218663060e04a4037819f011e0c8412288f90a8a03ea037c3cd18d601bc08d83210162091447c80f5011603ea037c8430bf6008c2b080d106d2030406384248013097c1e68c6b03d214a406e806f001218a4312841300b60de418c8017021a0c1a004c4c10cc6312c48e8009025901be03786290afe1892037c66300dd00de00280290a1e004c0e8826904be0f342798c6b006e023a009c00500520f3427983b30776006c0a88013019211ac04d830b06060a940378a4316ae050a037c62500dd004e00283bb00360544014850f09a60f342798c6b0376004c07f815f01860384053833f011d029e05b835714860c240538479185e147c5a440e189e60f340af80c30776006c07f80050052054428784d318d607a4070833f00b5038605b84c104c20384032870682bf0eec07f8005005213cc1858143956a04f207fc0050052054427980ff06620cf41a28a3b079a31ac0f4814281c303843834143879a016a07fc005079a03fc6a08a351552147c61240ff861a00a400283030a1e134c1e684f318d60ecc1cf8a430a52050c07f8a5900df01bc03a4143964e0f6456c8a5e81ff0c2c00981510a1e03fc0cd82a908260d4430240ff86060c640a8850f01d2108c1fe854e81f720541c7899681c3181c38740a7827a0bc46a3408b872212943dd405b90862fdc148402980b600145128029014e2e8c1dd8b75027e03fc2f54029800a13cc02d83bb16ea2e8c014812701162b82014c00501c2134c02d83bb174628940dd80fb04c602d461c802881f7001407084d300b62e8c1dd81bb079a13cc12181c918d600a6014813e81c3016c1dd8b4a80cb002448e405b879a0014032802f00b6050c07d80e08287011428b8b3081f700140178b5a81c3016c2b681450d8d016e070800500ca00bc02d801b079a13cc06181a30f9a03ea091c3cd008a03c401787cd00460f8c5ba40ef808a10ac52f83d9164d0386032805b01c2001402284d304e209f40e784f30f0203bc1e6804501e20014310826481df03042b08b36817f02fc13285ed01dd03860328005005e038402c8aa8822b00bc55440e181c20f34032804501e20014017805b09a613540dd84f314be018420183fd164e28140c48d2517fe32746b285f5033e14a418c8193120601bc285859e81f70f3402280f1005e018452f81cd01ae3492070c0050036174c05940cd89a606ec279873881970f3402280f10f9a00a2045c5ab19e90196002805b09a6006c0dd83cd09e631ac0458065018606640a88145028605cc064818d0026351c51a82bf155208dc5ff8011019629d4130814503420f34061819907fa10a2065c40901b103160648aa880cb016c0328cf30116050c0a28115018a056464d40c5800a016c032811509a609c413d827d19e609341e684f318d605440458143028a13540be80fb1566032a032c0c500b604541e68005037613cc635815109a6022c0a18af108ee051426a806501f603f40668a35057e08dc5ff80e1080a21aa070c0e907fa06c41f284bf0832032e52181c100e9031600281bb00b6134c1e684f318d6006c0a8808b02862bc423b80e111ee19d2045c3cd09e631ac002805b02a20314002805b09a6022c0b9801b022a166406582e50de60bac37040cb8d761ae417386c88027004c690408b800a05441e684f318d6016c062805b011633cc00281d109a6) (q (ReplayFast.packedGroup 6 0x6d4047409b885e04842518920812700c4659837107362c2453d408f842e1972046c3b31671022e53f8be51415018e1e48bdc80c3076c08f8a4a80bf15ac50b890680b700142a28537123501660948d6880af1b6462b404d896a34ba023cc3902c900fe08b88c08053013459d4027876e2b2a00fc5030f59006e5888372801301a41024005800a2eac00280470012024c085801f0b9e006c04580290295006e04980470012042c00f801b0b7a0014031808b011e042c02f803e8037001402380090216007c04985cf0036009c0538029805e13cc0dc8a3515ee2d3411c80bb18d63492013c00500363224053401b8036011c004810b003e024c2e785cd000a142c0138a251746016c0f180290136023402c887700ae01840e9408d9746289427983d5013a149c030808d03a5018626680bf027d01665d18059144900a6004805b03c600140138a250126006c023810b003e173c2c486130052149447d844d0ded016e27980090126011c085801f000a14242e785cd00b60f542d0857100c1016e00280470012042c00f80930b9a006c0138ba30b9e016c43b829b027d026e3d785490f85016e5d18a250a1601661e080b4804f00142e98009011e078c00281d10126011c085801f09aa006c2de85cf00be016c014808b007e17c431585250632009c0c9819f016500a62de8bff03c607440e684f30e26142430e86130a4a0784533803f0632009c02c805703a600a41ee8422811f011c004810b003e024c00285cf0a12018402380090216007c04980050b9e14241268aa880c3363c13d81b71711017e68e87b4807f01845ff401f801213cc01f83d10136334c2878005014e017c01f800909a6023c130858b0bee17cc5ff806100360454030802f039e0a5400f8af506ae2c543c081a907ba0f84212405f807e0f4400484f300be026e2f785a10a1d017e28780050ba6001426984cd014e00fc1e8800909e631ac2d08a2d0be62ffc04d806100bd026e27983bb0e71017e04d803f07a200242798a2d18d6001405380b70166017a05bc09b000a00fc1e884f318d6002451680a7005e30a412983b7045e2f445db8c59003226c42d9824d03ad026e002803f07a213cc63580090b4217cc5ff8a2d014e026c0fb81ef1a4a35f457a89fd080e02f406c409b8012029c002803f07a213cc63585a10be62ffc04d8a2d022a017c33180b704f6363a05bc02f15ea31643c081a5031e0f8424940b184aa2592031c287062e0c4c0d6403f8126002400284f30a1e30a466d8c6b145a029c031803f011e17b45ff806109a605cc08a403f800a024c2878c2909e6336c6358009145a023c2f68bff014e018401f8063000a024c2878c2909e6336c6358009145a023c2f68bff014e018408a824d16ad018e00280930a1e30a42798cdb18d60024516808f0bda2ffc05380b100c300bc0fb81cd14ba349201fc005014e00bc00d809309e6336c635850f001230a404785ed17fe28b41dd8ced00be02cc01f8061016e18b420d841501d6018a05bc0b3000a2ffc153841d082e018e1f280e304ca08f40b886a080bf00bc02f806315e902c600280a7005e024c2798cdb18d6143c0048c29011e17b45ff8a2d1552073c1348af5004602f414882371469029e004808b0009024e00d8009008e19bc2a385ff133d00a61f08028811f13cc1cd85a081172bbc4da405b963e26b2014c0d708150026014800909e62e32014c00509a600240dd802905160a0411f40298052001426980090c9e06ec02d860f1396002202dc55715ce3372014c2fb00130014014805b00120f34022802f1a1603c40dd8a5f0a1e17542e28cee80b7023c002800900b600a427583cd09e6024c04581f503ee030c1ab408b89e60f3404980c3014d0196032808b019235bc4b440a7800a00240178d5b01430f3402280f1061a32fa049c02900b600240538005039a024c0508004814f0014014805b03760024269802f019600140178d5b079a0114078830d14be01841fe80d117a22ffc2e285f5056a080c18140938b8a048a047c02900b6024c00284f3011e144a049c00500520f34004804501e200bc0498c2d01ce297c0cf806108060ff42c881d11a4a0e9c5ff40a183a207341818b750b56048a049c02900b60014275800909a60f340498a5916be039c0774093805e07dc61e81f704d20cf407282a880b700140048029012600bc0228a730a160e7c1e680f109e60c3402d8a5f07fa2ffc2fa85ac812700a400285b900130014014801b02a2024c00481bb079a028405384f318d6143c2ea82d6814f0f3420287350402029a050c093000a00a41348c3b04fe054400481bb079a143c2ea85c50ad210141bc4093801202c4049801b00120f34279839f0776028406180b7096e0d5c30d81a6816f13cc002802900360cf415080c681430e7c00480b707fe05441e684f318d600246a580a10bee126a05bc3cd001202dc2f7839f034d02de1dd801b018200a4285800504d20c2c1e684f318d6054404980090a9e02dc09e8a2b083219a437e860d0e19030604984b70011024e27980930a22024c00480b182a20334002409b887a10fa049c3bb0036026c05b8005005203044bf80b102a20024547839f03760f34279850f0baa17142b484050e6a124c05080930522059c062409380120e7c1e68a8f000a00a400d81510182) (ReplayFast.packedGroup 6 0x154084423380aa1c5a117c055147d08b602a89de845701543d1421980aa1f3a10bc05511f5085602a878484230154448420d80aa223a102c05512d9080e02a87d68403015443141ff80aa224a0fec0550fa507ee02a87a883ef015441a41f380aa27220f7c05513c1078e02a896a83c3015448c41df80aa222a0eec05513b1076e02a89da83b3015444641d580aa27720e9c05512d1074602a8820839f01544de41cd80aa24120e5c055122d070602a891a8377015448a41b780aa1fba0d6c055109106ae02a891c835301543cb41a780aa237a0d2c05511e1068e02a8836834301544f1419f80aa25520cdc05511a1066602a8940832f01544a1419580aa249a0c9c0551279063e02a8944831b01543fd418b80aa24ea0c4c055138d060e02a890e82fb0154414417780aa221a0bac0551389059e02a87c282bb01544e6414380aa20c2091c0551029046e02a8986823301544c840ef80aa2032075c0551295039602a88e881bf015443740d380aa228a049c0a3018901561c6853900aa0014049404399ba28d402181b900af0bd402b81d681830edc0ae40bd877613e45368c8f027d01561c68054814f00b461b40558a7e0154484409b869216ec315409380aa242a037c12b02a6179202fc1f5005e26346798aa880ab0154085806e80ab01bc002853f00aa240406980a3017a0e1c45e804514be1e3c072405580de2144069806f000a02f4051853f014e01544558387117a011452f83f701de12b4090878f02fe00c445884d7043218bc31a86770d062fcc05088c5077a10bc02f809b157a11ec46483e70b5e179c19b80930c4902f608d80bd01a6037c02280c100de297c072c17f0062048c05040bd81a6037c03783cd000a011452f83f700aa029c07784490a7e24044ae80bd1602034c06f8045018201bc52f853f02fe00140188545079a2a8c5f980a10be227b205ec3cd01a60efc224800512a22fcc26b89770c5e02f4217867701ca11ea06fc14300dd015607784490a7e034c0bf806f000a00c405680eb008a0f3406082b116ce037c2cd8335024609b4480811900aa0c7455140eb81a602b46aa80d300de001429f838702fe151407589d281df046c037800501a603bc57d84db0a7e034c0378005008a030452f83cd02fe00c42a289e9014217c45ac40ef870e034c037853f000a2bec4e740a188060282053c0d302fe028c03780050062029c5ec853f112a1e2441e8069077e03bc02283cd17e60d7c4bc889707ee100c434842f069e05343478c850c82002c63c854516fe088444d84ef0a5217c4050c687014105965448ad682470acc6c0411b90a201ba08cca2f02cd03be0698bd9024601ba053cafb01a501be0698afb014e01bc29c80d3070e1f143cd83b30a8a334c4ea85bd011503ae25f80ad0062039c4ba85591512136c06f8347044e0834571404f8682013a053c53900de0e1c075408d989216e4545401b803e0ae400d81bd19aa0c0a037c79b01a600c408d80ef01a60ecc56384d1099635d4046817500de1e6c02280c1006202cc08c80a70ad217fc2de8cda823701bc63041198ebe27cc0228a7b06f2159c665406f81a61e6c0bb806f0a7e0462037c16501a605d429f879b023614e4037817712f501be06980a302ee048402288c713d61a141f38cb3073601bc1bc417787662b1c26884cb011a35d402280c10c0600c405381730ad2280c2088a7d049607142d18cd28237034c0bb853f0a7222641d9879b008a0304045811b0b7a334a0bac0d3008a25e406240fb83ea0114060803103722aa4679835102ea03ec2674177815227cc69e875e82eb01140608b99040e089c6bb8bd1049629f20b9c4dd17322d420b3c045143905965f980d2809b10f40264161881e0df2077c35307fa0ecc02583cf01de0dba05bc0b71711034660880d081b302ac06c415f86ca2e8409380d9995e03620aec5cd0ac612e42898ced0dd21194262884c823f0edc08f414b824e3052077c0ef0191050e002853f070e244a096c3b1107d048e00283870a7e222208fc5cd19a5033e5418c3f044e033a060c58f0181046e29c889c823314e44f340cf819e05d208ac3450b820c1a086c3b309ee2e14507410b800a3182082c6310c8e34ac60b40d3872214e4082853f0fe100460698010820b00143f940cb82520d0415b804f060215ec2ed8503019503be27a83b309a203ba080c105055903fe0a286c881f70e84466404f8252345a008c3cb17e20ffc25b8b1d09ea00440278b5109d20dbc2af839f14aa12440b185f91a9603a453c40f58b2a07fa03bc0ab00ed03be5c78a3081d714fc4e840e58bce2a8a069c3d109ea034a070c5f10bda184c5a28d4c813b087c04e40d3861a0f3425b83ff163a034c27180e904b61aa206ec75f13e60ed458e86f9098501fe6c0807f02021dba06cc3bb0e75035e217867281a3281427c8a13056e082c00e81bd037e090466a828b04f20c7c3268d47073e175468d8514819b06e466e802f057e02ec1328d2514ed010e5d1802f008604fa065cc4516f503261bc8c8b02ed031e1d6804d09f9031663080c7018a001446b40c798c21524062c8f1000a14ec48d40c394ae01ca060c58d06f902fe54182cf187d00ae1e3802a817b127c25389728057009401540b784f60902053c04507ba0f643668022813b049462881de811f)))) (q (q (ReplayFast.packedGroup 6 0xa4123406f84860724037405d845a09440f9403d879e33f40808afe804330e41e78cfd1ae62bfc18d817104fa035426e8098800700140f08021000601742a18011007a0136062817f08a50086039804d010608ec010808f039606dc09d81ba811f000c07380c5015a0592010c0210335020e039804d0042000c03f819b039606dc04881ba80ff355c062407380ba302c02e8afb009a008403f8217043e020c039862e81072a440db407f80ba0014001854d026e175c5538c61035226da039c19b0e46072a026c10b00ba000c58b81ac8043042c00281e100ba000c33884bf069a354c12181c9196e001401083cd061a19d460f8aa30aa60382010c0030ce212fc1a68d53004200f60db80318716060a010c243039202b458d815315c5000e00281e10a8206940d3807f00da00f40028243039202040188003042e08cc0268449028201cc04180af011e08640cc81f303222fc40b6802100323152047c06d0892050411980af042e00142db80be81072fcc0c1407380fe00f40188003042e01b4119804d000a0ba40cc821f159e030c0a380fe809b017400280dd00ba087c039862f0c761914026808f01d605240508acd01060e4c11080f9055602cc5588bf081670f4440281748143050c57c817c811f017431d804d0e520e2c0c6404d97e62bec0ba87290325000e018807f007a0014059800303320ba40474003807a01fc01880b3027a028400181490386062a001c0b3048607240cd81050c7a000c25a804d0bde0d0c3e086290b96170406380f1158210044f78221010605f2001c00303860572050c12105d202840c6814701de306209ec03d17e604f40c140038862048425785b11a8a296c33f80030c8a358209ec07f007a00c405982e9033503fe17480ef8c5e18ec5008221070214f40c740b380ba001405980dd8332077457d8af903ee097c0f940b381ba01740598269014203bc0e1817481df2be40c140eb83262be40c540dd80ba090c0e483d1028e05241158193076212cc21a83ed17aa124c2eb83fb0eb502ce088811303260ec45e640a18786030c56680ee806300f400280a10062023e0e181f2806301fc047803d183e085c2db8031024211240368081028a02bc00280be814301fc0368081007a00c40578c1f042e023c0908449088200141e180a103ee2b340a38a9f0bc207bc2da80fe814301fc0368081007a00c40578c1f042e023c09084490882001410f85b70186051c54f85e101fd00c602e803d183e085c03f808f024211240368005048607245f980a103e6059c10f8031159e0e8431b8635016619ac32a815d02b6092423940a180ba00f460f821700fe023c090806d000a090c0e480dd043200c41d080b303de16d405040dd82421124036821f0b6e2b3c0618637028e19ac65d82ab05da06140f6408f807a06ec3b5805c80ff069c047807f035a017412181c9007a06a40cd80dd0306136401f40bf83d21b2203fc03d035a01741da83d100fd02ce12e8840806300c43ab836d0df22f9a050c449028a085c2f086c904ca0cac0a3873119762a4c1888725053e1efa047c243039206ec002803d07a201741d884b3086a0fb45ea8a8d035a099c23387210df213ec2ee8577009a15a201ec03d034d01e600281e3183e211415b819f01d6023c54a403d82d200f4050807903960f1c0cd81b702262b32050c1cb02d200f4050802b036d02860a683c702d2020401e81bb036e02fc566403d834e017457d803102d200f40e5806d010205bc09e810900f21ad405986ad000a01740dd868507ce0db41cd80a10c5e026c567403d84d205a40e5800504da0784251842f013a060c01e821684db0174018868507ce0db41cd8d7106bd00f61e3803d0e02211411d426980ba2bec0dd416984d209b40d681a7000a14640f081cb02d206ea136c1b704da06b208bc117033509b60858bd900b909a602e8cb10359099639e8bf8814319dc31d828509de028212ec40101e109161aa832d0e8107a664185e083cf0d6c586405d800a07341c7805c82d310bc1e384a31972053431e863f0d02191c3458b3d0902085c557819b02d2097425e40f18bde0f4429481e91ab20d242ca8d2880bb01740e640a1878e0534251842f08a2303202ec05d18e5026e0f0821d04c901760db81cd03c2031402e835f08060ff41fb850117e60f3402280f10486055c0e481cb034e35440dd8671061a12e41a48c970ce901760db805d018901e603c824480bb07841af8403079a29ec1868501008a03c41ba81e7035a00b405480a1185a017420b809b0ce1099e1dc875c84cb21440724263843e02da077c21d01dd024601d809084c31e641d740bf817e08ba077c85101dd097e0128bae8207060c5d7819a816f307c10b405799ba28d40dc8057016d033e067810281f7263412181c903ea03ec5dd425b842e08bc19c4249828e0aac65d41d18c8a318c124406b80d618f460940b789f2337451a81b9174e0c6405b412383a22c5c0914247940a091a12cc1bd17310166221805884ab0ecc518424f83c214d40d2424d94360eb440142498c761914042888301f1091e27c8b7317322c3a122c3ab03a5090629781e082f30b0c0bc81490e7e15d43aa423f871e06da0cec28d09d2319a02ac055033908f602a877e847701543b0423980aa340211bc0551141079e02a81e68213) (ReplayFast.packedGroup 6 0xc611f81cc803b0074057401f8a5e02ba005c35b0cf200e2004c00900160f2400f8009886213c41e4806b0012001c3258d608037006c0e5402b967a035c33f4023834a14ec057401f801e2d0200ec52f003707840148003077602bc01184f90062014c0198c8f003a096400d81bf09da132426589b4803b014c0408095039a0e140c1401b80520eec015801b006613e46478cd30e1615dc220808f09be007c00e85bd046d007601d82170792112452682bf0416082400e8221021e021c0a3863f0caa11cc0d54033805600a400d8449027e0eec53680150e3500c601480af036e2f5c017c53b0349006e0148aaf09f2000c040802f006206dc0d4819b17e6060c01f82ab04121ef45eb8a0516a6006c04540318056069a017c02b034e00ec0148aaf09f228141e483bb0352045c650819b035610c40a48b41095e074438f80b90cfe0aac10581bf0e16334c47e85af0aee116c3d58568804700a40018081004628945d1803309f228cc66e805705ea092c5554023805200ac001844901022e8c09f8a25006613e45198cdd037200bc02b80bd044a092c07e8b89004609f4028402f99fe00b45eb804280570044014c0010359009e15580f317dd004601581a5096e000c013819b015600ac0e484b70022085c099834100fa06bc0d981a90742058c12c80e8802310c400184b7004e02ac05783c900220d941ad811d005200bc0f080090c82192c018814715c608fa01cc21b0a0d00c607b800716d20212017c2c301b100a6057834d0a6e06aa013c0ab02b2049c0148643004e2fac24b402b84860312008c1cd0056000c0e08001005e0854008838b02ed00be29d8b17034900ae02680030002080c0d1853b024500a6055834d0295009e0938c4f10ad000600081b7004e00ac0dd80290716335c0c1402b805202bc1e48519000202040db802b033600bc0d28223020e084c0688216805f0004013802b033611040db8025089200a4036802f0c7a18c460c8067034e115c02a402f800206dc01480af079214640138a27044213e412c8b73003206fc5f68030805700040db8025005202bc1e480270dae18bc31d8a2704422dcc00c8bf1006100a60148001036e02fc00081b7004e2be401840298052093c0574029837600040db81e10002009c01482430392055c0e68011006100a605784f1079201b40d3810918322c14566862f0c72066c0a3863b144e0884126814500e5000600181c10002018403681bb047600a408481a70122019c0e586370c5e2fcc34a863b0306040c5fc8a01028e08841268217028a2a4c00e8b7301420782014c1a9018a02b4073802b03f200a40e68cc91512010412382408053031401581f903e2039c05681a90006090c0e48383009e060c5448029048e0a2406a801314062d445a64029818a0e0c0c180ad01ce2a24592804f005607e40d4802880573244062400180fe01840dd81a702420314000806f00c20f2412181c900a601b40d4819b030601140178217028a2c0c015863d17f200e40bd81e1093a07b2015c6310d26310c050802b039900be0dc89b3005e02ec12181c9011901160dc89b30486072402f8bd1044a3122000c06100da02040228bf3176e072c08481a701b60244000818680df01840dd807f0352031412181c900da02040d382e90306011407d80890131018612083b701662fcc0e58afb039a0314030819b08c2069c05680e7123e2a2438d40618352031403080ad01ce3244592806e80c309040598bf3034e072c57d81cd018a0204067811f042e01840d540b395f631cc0e6402b95de0782013c1b70396009c1ac863d0c6202cc0158b9d034900ae01580e4816700ac07281cb036e009c1ac863d0c62053c05980af05c6090c0e483c9159a161c0888113042e02fc1f683b103c21764244846d03f6139a05fc38f0399009e013819a816706dc01380b3039500ae0e58027036e00ac059c02503360b7c0dd402b95e6072c01381b7015e0f24034819b035205440e68359029e10cc1ad84610c820024566867b034e0784088823d09de12ec10b8b6d1abd009e0e5802b004e06dc01280af079202040d38cb9029a18f431880b3049e2b34067822e816702cc0e683ed16aa285412d80e48167310c098822e804f10ec0578cb702560734027802700b3016c0d5404f83c2055c127402b837606dc015804f042e069c0db8125004a019c31a8683120e06ac0db80af024a0094033862f0c7619240d28b79044214641a684bf0a5e07845b98a35038a06f412985fd01ea18aa027c04f015e146404080d1049d013e0db802b00b2051c02781a70252333c065404f848607240d381a90252013a02cc1b7015e01641e481091599016605781b7079214ac31f868b016606ac5668111048607240d4804f809e0adc2e58059022a2b4c50640b3885e17a2057c0030381024660b862f0cee18ec1e48090814313c410f8a088113011401781f5131a16e40dc8bb703ae33140718bd104d6091c1128a4703d500e651a8cdd0372088411382ab010e2804044803902fa059c0c5802f019a008a04cc05f176d0246251842f029a035c28e8c0c811f0e2c0584083844e3302039c2170b6e0f24224806d0102014c51380af0d92146c35585e10d96002430a859d0d82138422586be803f0fac3cf401b89f20fc42e2801f003606f418782728053)) (q (ReplayFast.packedGroup 5 0x73400780290b9216fc12181c9002a0fa43328bfd1691005600a801f0002003c21d801b025a0732014c00f087600441f683b117810056007843b0301004600d81cc801f00040098029004e34cc015800f00120e2c0bb81750162005409081ed016d003e000802d002600ac01480271a6608d4008824303920d4c186869f07ee100c0238349028e165401781df0402003c0ec80df000210bc1ea8c1f1546085c2f382930d1211fa017c1bb0002098c11a802f0232197427f81b5040d00be00082630012009403886350d0618bc33b86370d2a08d41ea842f005e01e455182170bce28241ca8482805f10bc09084a3157a11fc2d78d22805b2144013402b804e00140f040298002090c0e480a502aa0d3425f80491aa606c4074823104ad009e00e8007800e000200fc8ed003d0046000801104a21f440fe4023802209440fe401f80ba000200ec8ed03c1006e1c78008803330e426589f1033a13a42ae869f050e09540b840158312128c0584013813e0002008cc3902cd002600481b6801f080425181d88013024c0004007814608fc0e68005038200bc00285051ae6000c00c8015079e00f4064400383c2060c002825103810006069801f0002002410680070002077c0018211023e35aa004c00903c2001c0dd800f002202041dd807d19fe02d424c88d308762e4402d80748023004409c8217025e04d400783bb0006020427c81c1034a066c111820f064e05240bc86a7170e0912008c135034d003e12181c901820162005c28f04fe03b4640400981ca0784014885f0376001e01480090046001c0558b2102be002a004c00903c1002e01180070156002c5908096801700240038023162e073a004c0090046001c055800b042e04cc5cf83a10736029c0578243039214c40db81ab070a020c12c8b6f0026060a005c0070022002400780af09e20f2403485b703960394217800a8013001c0118009042e01dc0e64009801e002405784f10046001c05580690b6e288408d821b0022072c1e286910a0d003e011800701562c5c62f88e30d320e8428283148013008c0038b1706b60732003c00708e2007405781a70336002400d4007803a02bc1e480690472069c0e5819b022e128c00381b700c60e5c004863d001e07841dd8468800f00740d381170336072c01180af079201a40168bd701522f640f081cd09e20d6c0f383990c82192c6b0800700f60e84013401d803a00c45578217034e02bc01981e109e200ac0e540338046000c04081a9006a13e459a849914420ed412181c914220ea41eb88cd0ebe27cc5f28173057e0714105824b0b4a00640b040318046007c0188bd703c1) (q (ReplayFast.packedGroup 4 0x78c2388001000a005a003c00108e2000c1a984030002001c57f81710a5e0c8c33682048007001c001800d032e2144000800d000e000c0cb8005033200240078195184218dc32f821d046a090c0e4838b0032062c0da869f18aa002a006c00d000a000c0e0400d801e044c004802500ce00740088013134e003431b865f0136039400cc009001e00940e340138026072a008c8510039000e28c8003002209040008b49000e0d4c1fe8367079e006c12181c90766043400c866504c2143200bc0070041000e000852f000500560478008802713fc56b800115fa0d9c0f2400b8002012c5f8800b006d003e00981ac801709f45e3400780220004051800702aa029402482290d2e3382003c001000e0ec421d883f001600f4007400b8002001c21d83b1107e005400f8001000e10ec1d8883f00b60052003c0070002008c009800b0052127403283d302d632ec5f58925002e051454940298002004c0118217001600240f0852f0052076c0d081ff013a0e2c11a842f02ba36240ea40298a7a0782011cc1f0046003e00f800e804733ec000401f8a7a14dc11640158002002c00a81a0801f002c00781a08037008c000401584a20572007c52f03dd002e000800f0972002c052815502562c4a005c001001e12e4051801b039a0fb400580010036) (ReplayFast.packedGroup 1 0xc50002000c4b780268007000c00a8001000600141b381d2800b000c12181c9000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19387 : (runProg 6 (evenMask 217) (s19387,get4 s19387 0) p19387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h52 h56 h74 h85 h86 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6788,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u116 116),(R u108 Z2203 108),(R u56 Z3266 56)⟩,⟨⟨Z300,Z6996,Z300,Z300⟩,(R u91 Z1383 91),Z2406,Z3743⟩,⟨⟨Z654,(R (R Z7245 u10 10) u74 74),Z654,Z654⟩,(R Z1547 u86 86),(R u101 (R u85 Z2745 85) 101),(R Z4869 u8 8)⟩,⟨⟨Z783,Z7502,Z783,Z783⟩,(R u36 Z1819 36),(R u121 Z2982 121),(R (R Z6036 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6840 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1148,(R u108 (R Z2270 u100 100) 108),Z3306⟩,⟨⟨Z384,(R (R Z7041 u10 10) u74 74),Z384,Z384⟩,(R u91 Z1427 91),Z2438,Z3873⟩,⟨⟨Z686,Z7296,Z686,Z686⟩,(R u91 Z1597 91),Z2852,(R Z5089 u86 86)⟩,⟨⟨Z819,Z7654,Z819,Z819⟩,(R u101 Z1892 101),(R u121 Z3137 121),(R Z6262 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6902 u10 10) u74 74),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1199,(R u101 Z2317 101),Z3390⟩,⟨⟨(R Z455 u74 74),(R Z7147 u104 104),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1496,(R Z2485 u104 104),(R Z4761 u8 8)⟩,⟨⟨Z721,(R Z7374 u104 104),Z721,Z721⟩,Z1646,(R u56 (R u52 Z2872 52) 56),(R Z5211 u86 86)⟩,⟨⟨Z883,Z7754,Z883,Z883⟩,(R u37 Z1969 37),Z3188,(R Z6570 u104 104)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z6936,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 (R u91 Z1293 91) 121),Z2362,Z3550⟩,⟨⟨(R u108 Z598 108),(R (R Z7196 u10 10) u74 74),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1515,(R Z2593 u116 116),(R (R Z4800 u8 8) u86 86)⟩,⟨⟨Z759,Z7447,Z759,Z759⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121),(R Z5462 u86 86)⟩,⟨⟨(R u91 Z967 91),(R Z7816 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2106 121),Z3208,Z6739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6795,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R u85 (R Z1092 u69 69) 85) u86 86),Z2211,(R u56 Z3273 56)⟩,⟨⟨(R Z324 u8 8),Z7006,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1388 91),Z2418,Z3752⟩,⟨⟨(R Z666 u69 69),(R (R Z7254 u10 10) u74 74),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1551 u86 86),Z2784,(R Z4887 u8 8)⟩,⟨⟨(R Z801 u8 8),Z7525,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u36 Z1825 36),(R u121 (R u91 Z3029 91) 121),Z6092⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6848 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1177 85),(R u108 (R Z2274 u100 100) 108),(R Z3314 u120 120)⟩,⟨⟨Z391,(R Z7074 u104 104),Z391,Z391⟩,Z1446,Z2445,Z3886⟩,⟨⟨Z700,Z7315,Z700,Z700⟩,Z1621,(R Z2856 u120 120),Z5115⟩,⟨⟨Z823,Z7673,Z823,Z823⟩,(R u101 Z1898 101),(R u121 Z3144 121),(R Z6320 u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1222 u8 8) u20 20),Z2329,Z3446⟩,⟨⟨(R u91 Z544 91),Z7171,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1503,Z2537,(R Z4766 u8 8)⟩,⟨⟨Z726,Z7401,Z726,Z726⟩,Z1650,(R u56 (R u52 Z2878 52) 56),(R (R Z5370 u20 20) u60 60)⟩,⟨⟨(R (R Z909 u20 20) u50 50),(R Z7773 u104 104),(R (R Z909 u20 20) u50 50),(R (R Z909 u20 20) u50 50)⟩,(R u37 Z1974 37),Z3196,(R Z6608 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6943,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1344,Z2378,Z3596⟩,⟨⟨(R u108 Z610 108),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1519,(R Z2642 u116 116),(R (R (R Z4808 u8 8) u51 51) u86 86)⟩,⟨⟨Z764,(R Z7463 u104 104),Z764,Z764⟩,Z1755,(R u121 Z2945 121),Z5661⟩,⟨⟨(R u91 Z980 91),Z7841,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2144 108),Z3219,(R (R Z6750 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6819,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1107,(R u108 Z2253 108),(R u56 Z3284 56)⟩,⟨⟨(R Z347 u69 69),(R Z7014 u104 104),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1393 91),Z2429,Z3810⟩,⟨⟨Z671,(R (R Z7260 u10 10) u74 74),Z671,Z671⟩,(R u91 Z1580 91),(R (R Z2802 u86 86) u120 120),Z4910⟩,⟨⟨Z809,(R Z7541 u104 104),Z809,Z809⟩,(R u52 (R u36 Z1837 36) 52),(R u108 Z3090 108),(R (R Z6172 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6857 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u37 Z2285 37),Z3373⟩,⟨⟨(R Z402 u104 104),Z7092,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1472 u21 21),Z2455,(R (R Z4700 u51 51) u60 60)⟩,⟨⟨Z707,Z7347,Z707,Z707⟩,Z1635,(R u56 Z2861 56),Z5146⟩,⟨⟨Z828,Z7694,Z828,Z828⟩,(R u101 Z1936 101),Z3172,(R Z6462 u104 104)⟩⟩,⟨⟨⟨Z139,Z6921,Z139,Z139⟩,(R Z1248 u86 86),Z2345,Z3469⟩,⟨⟨(R u91 Z554 91),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1507,Z2584,(R (R Z4781 u8 8) u60 60)⟩,⟨⟨Z747,Z7408,Z747,Z747⟩,Z1654,(R u121 Z2931 121),(R (R Z5415 u20 20) u60 60)⟩,⟨⟨Z924,Z7794,Z924,Z924⟩,(R u101 Z1998 101),Z3200,(R Z6622 u104 104)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6972,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R Z1356 u74 74),Z2382,Z3635⟩,⟨⟨Z621,(R (R (R Z7230 u10 10) u74 74) u104 104),Z621,Z621⟩,Z1529,(R u37 Z2703 37),(R Z4827 u8 8)⟩,⟨⟨Z773,Z7474,Z773,Z773⟩,(R Z1762 u100 100),(R u121 Z2973 121),(R Z5751 u60 60)⟩,⟨Z1021,(R u108 Z2157 108),Z3246,(R (R Z6761 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6824,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1112,(R u108 Z2261 108),Z3297⟩,⟨⟨(R Z352 u69 69),Z7034,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1423 91),Z2433,Z3854⟩,⟨⟨Z679,(R (R (R Z7269 u10 10) u74 74) u104 104),Z679,Z679⟩,(R u91 Z1590 91),Z2806,Z5066⟩,⟨⟨Z815,Z7646,Z815,Z815⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z3112 57),(R (R Z6212 u10 10) u74 74)⟩⟩,⟨⟨⟨Z88,(R Z6862 u104 104),Z88,Z88⟩,(R u85 Z1189 85),(R u101 Z2310 101),Z3380⟩,⟨⟨Z406,(R Z7129 u104 104),Z406,Z406⟩,(R u85 Z1482 85),(R u108 Z2473 108),(R (R Z4753 u8 8) u86 86)⟩,⟨⟨Z717,Z7361,Z717,Z717⟩,Z1642,(R u56 (R u52 Z2865 52) 56),(R (R Z5180 u50 50) u60 60)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7742 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1940 101),Z3181,(R Z6540 u104 104)⟩⟩,⟨⟨⟨Z184,Z6927,Z184,Z184⟩,(R (R Z1253 u86 86) u120 120),(R Z2353 u38 38),Z3488⟩,⟨⟨Z560,(R (R Z7191 u10 10) u74 74),Z560,Z560⟩,Z1511,(R Z2588 u116 116),(R (R Z4791 u8 8) u20 20)⟩,⟨⟨Z754,Z7429,Z754,Z754⟩,Z1658,(R u121 Z2936 121),(R Z5432 u86 86)⟩,⟨⟨(R Z931 u86 86),(R Z7805 u104 104),(R Z931 u86 86),(R Z931 u86 86)⟩,(R u121 Z2093 121),Z3204,Z6730⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6982,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z1379 91),Z2401,Z3668⟩,⟨⟨Z642,(R (R Z7237 u10 10) u74 74),Z642,Z642⟩,Z1536,(R u101 (R u85 Z2736 85) 101),(R Z4847 u8 8)⟩,⟨⟨Z777,Z7482,Z777,Z777⟩,(R Z1813 u100 100),(R u121 Z2978 121),Z5972⟩,⟨Z1032,(R Z2193 u44 44),Z3259,Z6770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6790,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u116 116),(R u108 Z2205 108),Z3267⟩,⟨⟨(R Z321 u8 8),Z6998,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u91 Z1384 91),Z2408,Z3746⟩,⟨⟨Z656,(R (R Z7247 u10 10) u74 74),Z656,Z656⟩,(R Z1548 u86 86),(R u101 (R u85 Z2746 85) 101),(R (R Z4873 u8 8) u60 60)⟩,⟨⟨Z784,Z7503,Z784,Z784⟩,(R u52 (R u36 Z1821 36) 52),Z2998,Z6044⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6842,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1158,(R u108 (R Z2271 u100 100) 108),(R Z3311 u120 120)⟩,⟨⟨Z385,(R (R (R Z7045 u10 10) u74 74) u104 104),Z385,Z385⟩,(R u91 Z1428 91),Z2439,Z3875⟩,⟨⟨Z687,(R Z7299 u104 104),Z687,Z687⟩,(R u91 Z1598 91),(R Z2853 u120 120),(R Z5090 u86 86)⟩,⟨⟨Z820,(R Z7661 u104 104),Z820,Z820⟩,(R u101 Z1894 101),(R u121 Z3138 121),(R Z6264 u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6905 u10 10) u74 74),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R u101 Z2320 101),Z3433⟩,⟨⟨(R u27 Z518 27),(R Z7151 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1500,(R u121 Z2516 121),(R (R Z4762 u8 8) u50 50)⟩,⟨⟨(R Z722 u74 74),(R Z7375 u104 104),(R Z722 u74 74),(R Z722 u74 74)⟩,Z1647,(R u56 Z2875 56),(R (R Z5219 u60 60) u86 86)⟩,⟨⟨(R Z904 u20 20),Z7762,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u37 Z1971 37),Z3192,(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z6938 u104 104),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u121 (R u91 Z1295 91) 121),Z2365,Z3564⟩,⟨⟨(R u108 Z600 108),(R (R Z7199 u10 10) u74 74),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1516,Z2632,(R (R Z4801 u8 8) u86 86)⟩,⟨⟨Z760,Z7448,Z760,Z760⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121),Z5587⟩,⟨⟨(R u91 Z971 91),(R Z7817 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2109 121),Z3209,(R Z6740 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6796,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R u85 (R Z1093 u69 69) 85) u86 86),Z2222,(R u56 Z3278 56)⟩,⟨⟨Z326,(R Z7010 u104 104),Z326,Z326⟩,(R u91 Z1389 91),Z2420,Z3754⟩,⟨⟨(R Z668 u69 69),(R (R Z7255 u10 10) u74 74),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1552 u86 86),Z2796,(R (R (R Z4891 u8 8) u50 50) u60 60)⟩,⟨⟨Z805,Z7526,Z805,Z805⟩,(R u52 (R u36 Z1828 36) 52),(R u121 (R u91 Z3038 91) 121),Z6132⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6850,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1178 85),(R u108 (R Z2275 u100 100) 108),(R Z3315 u120 120)⟩,⟨⟨Z393,Z7079,Z393,Z393⟩,Z1447,Z2449,(R Z3979 u8 8)⟩,⟨⟨Z701,(R Z7335 u104 104),Z701,Z701⟩,Z1622,(R Z2857 u120 120),Z5116⟩,⟨⟨Z824,Z7679,Z824,Z824⟩,(R u101 Z1899 101),(R u121 Z3150 121),Z6344⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6911 u10 10) u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1233,Z2330,Z3449⟩,⟨⟨(R u91 Z546 91),(R (R Z7173 u10 10) u74 74),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1504,Z2573,(R Z4767 u8 8)⟩,⟨⟨Z728,(R Z7403 u104 104),Z728,Z728⟩,Z1651,(R u56 Z2879 56),(R (R Z5387 u20 20) u60 60)⟩,⟨⟨Z911,(R Z7774 u104 104),Z911,Z911⟩,(R u101 Z1995 101),Z3197,(R Z6610 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6947,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1351,Z2379,Z3603⟩,⟨⟨(R u108 Z611 108),(R (R Z7227 u10 10) u74 74),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1520,(R Z2644 u116 116),(R (R (R Z4810 u8 8) u60 60) u86 86)⟩,⟨⟨Z765,(R Z7465 u104 104),Z765,Z765⟩,(R Z1759 u100 100),Z2946,(R Z5677 u60 60)⟩,⟨⟨Z985,Z7846,Z985,Z985⟩,(R u108 Z2145 108),Z3233,(R (R Z6752 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1109,(R u108 Z2255 108),Z3291⟩,⟨⟨(R Z348 u69 69),(R Z7015 u104 104),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u27 Z1397 27),Z2430,Z3811⟩,⟨⟨Z673,(R (R Z7262 u10 10) u74 74),Z673,Z673⟩,(R u91 Z1584 91),(R (R Z2803 u86 86) u120 120),Z4914⟩,⟨⟨Z811,(R Z7545 u104 104),Z811,Z811⟩,(R u37 Z1879 37),(R u108 Z3094 108),(R (R Z6176 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6858 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1183,(R u37 Z2291 37),Z3375⟩,⟨⟨(R Z403 u104 104),Z7108,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u85 Z1475 85),(R u108 Z2462 108),(R Z4740 u8 8)⟩,⟨⟨Z711,(R Z7354 u104 104),Z711,Z711⟩,Z1636,(R u56 Z2862 56),Z5165⟩,⟨⟨Z829,Z7720,Z829,Z829⟩,(R u101 Z1937 101),Z3173,(R Z6464 u104 104)⟩⟩,⟨⟨⟨Z141,Z6922,Z141,Z141⟩,(R (R Z1249 u86 86) u120 120),Z2348,Z3470⟩,⟨⟨(R u91 Z555 91),(R (R Z7182 u10 10) u74 74),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1508,Z2585,(R (R (R Z4784 u8 8) u20 20) u86 86)⟩,⟨⟨Z751,Z7424,Z751,Z751⟩,Z1655,(R u121 Z2932 121),(R (R Z5416 u20 20) u60 60)⟩,⟨⟨Z925,Z7795,Z925,Z925⟩,(R u101 Z1999 101),Z3201,(R Z6624 u104 104)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6973,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R Z1357 u74 74),Z2388,Z3661⟩,⟨⟨Z630,(R (R Z7233 u10 10) u74 74),Z630,Z630⟩,Z1530,(R u101 Z2729 101),(R Z4836 u8 8)⟩,⟨⟨Z774,Z7476,Z774,Z774⟩,Z1763,(R u121 Z2974 121),(R Z5850 u60 60)⟩,⟨Z1026,Z2160,Z3251,(R (R Z6762 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6829,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1113,(R u108 Z2262 108),Z3300⟩,⟨⟨Z380,Z7035,Z380,Z380⟩,(R u91 Z1424 91),Z2434,Z3861⟩,⟨⟨Z680,(R (R (R Z7270 u10 10) u74 74) u104 104),Z680,Z680⟩,(R u91 Z1591 91),(R u56 Z2815 56),Z5072⟩,⟨⟨Z816,Z7647,Z816,Z816⟩,(R u101 Z1889 101),(R u57 Z3118 57),(R (R Z6222 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6891,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1190 85),(R u101 Z2311 101),Z3382⟩,⟨⟨(R u65 Z443 65),Z7132,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),(R u108 Z2474 108),(R Z4755 u8 8)⟩,⟨⟨(R Z718 u74 74),(R Z7362 u104 104),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1643,(R u56 (R u52 Z2866 52) 56),(R Z5191 u60 60)⟩,⟨⟨(R u65 Z866 65),(R Z7743 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1941 101),Z3183,Z6558⟩⟩,⟨⟨⟨Z188,Z6932,Z188,Z188⟩,(R u57 (R u27 Z1258 27) 57),(R Z2355 u38 38),Z3489⟩,⟨⟨Z565,(R (R Z7192 u10 10) u74 74),Z565,Z565⟩,Z1512,(R Z2589 u116 116),(R (R Z4792 u8 8) u20 20)⟩,⟨⟨Z755,Z7438,Z755,Z755⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2937 121),(R Z5441 u86 86)⟩,⟨⟨(R Z932 u86 86),(R Z7807 u104 104),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u121 Z2096 121),Z3205,(R (R Z6731 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z6986,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u91 Z1380 91),Z2403,Z3670⟩,⟨⟨Z647,(R (R (R Z7240 u10 10) u74 74) u104 104),Z647,Z647⟩,Z1538,(R u101 Z2738 101),(R Z4850 u8 8)⟩,⟨⟨Z778,Z7486,Z778,Z778⟩,(R Z1814 u100 100),(R u121 Z2979 121),Z5996⟩,⟨(R Z1037 u116 116),(R u108 Z2197 108),Z3260,(R Z6771 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6791,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u85 (R Z1089 u69 69) 85) u86 86),Z2207,Z3268⟩,⟨⟨(R Z322 u8 8),Z7000,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1385 91),Z2412,Z3749⟩,⟨⟨Z660,(R (R (R Z7249 u10 10) u74 74) u104 104),Z660,Z660⟩,Z1549,Z2753,(R Z4874 u8 8)⟩,⟨⟨Z787,(R Z7504 u104 104),Z787,Z787⟩,(R u36 Z1822 36),(R u57 (R u27 Z3012 27) 57),(R Z6070 u104 104)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6843,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1175 85),(R u108 Z2272 108),(R Z3312 u120 120)⟩,⟨⟨Z387,Z7058,Z387,Z387⟩,(R u91 Z1429 91),Z2443,Z3879⟩,⟨⟨Z691,Z7301,Z691,Z691⟩,Z1606,(R Z2854 u120 120),(R Z5091 u86 86)⟩,⟨⟨Z821,(R Z7662 u104 104),Z821,Z821⟩,(R u101 Z1895 101),(R u121 Z3142 121),Z6296⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6906 u10 10) u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1210 56),(R u101 Z2322 101),Z3441⟩,⟨⟨(R u27 Z531 27),Z7164,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1501,(R u121 Z2519 121),(R (R Z4763 u8 8) u51 51)⟩,⟨⟨(R Z723 u74 74),(R Z7376 u104 104),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1648,(R u56 (R u52 Z2876 52) 56),(R Z5282 u60 60)⟩,⟨⟨(R (R Z905 u20 20) u50 50),(R Z7770 u104 104),(R (R Z905 u20 20) u50 50),(R (R Z905 u20 20) u50 50)⟩,(R u37 Z1972 37),Z3193,Z6596⟩⟩,⟨⟨⟨(R Z193 u100 100),Z6940,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u121 (R u91 Z1296 91) 121),Z2376,Z3589⟩,⟨⟨Z608,(R (R Z7203 u10 10) u74 74),Z608,Z608⟩,Z1517,Z2639,(R (R Z4802 u8 8) u86 86)⟩,⟨⟨Z761,(R Z7453 u104 104),Z761,Z761⟩,Z1712,(R u121 Z2942 121),Z5596⟩,⟨⟨(R u91 Z977 91),Z7836,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2112,Z3210,(R (R Z6748 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6798 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R Z1094 u69 69) 85),(R u108 Z2250 108),(R u56 Z3279 56)⟩,⟨⟨Z332,(R Z7011 u104 104),Z332,Z332⟩,(R u91 Z1390 91),Z2424,Z3756⟩,⟨⟨(R Z669 u69 69),(R (R Z7256 u10 10) u74 74),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u27 Z1565 27),(R Z2800 u120 120),(R (R Z4901 u8 8) u60 60)⟩,⟨⟨Z806,(R Z7531 u104 104),Z806,Z806⟩,(R u52 (R u36 Z1830 36) 52),(R u121 (R u91 Z3040 91) 121),(R Z6138 u104 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6851,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,Z2276,(R Z3316 u120 120)⟩,⟨⟨Z396,Z7085,Z396,Z396⟩,(R Z1469 u21 21),Z2450,Z4123⟩,⟨⟨Z705,Z7337,Z705,Z705⟩,Z1626,Z2858,Z5127⟩,⟨⟨Z826,Z7688,Z826,Z826⟩,(R u101 Z1901 101),Z3155,(R Z6372 u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6916 u10 10) u74 74),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2341,Z3462⟩,⟨⟨(R u91 Z548 91),(R (R Z7176 u10 10) u74 74),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1505,Z2574,(R (R Z4768 u8 8) u20 20)⟩,⟨⟨Z733,Z7405,Z733,Z733⟩,Z1652,(R u57 Z2924 57),(R (R (R Z5405 u20 20) u50 50) u60 60)⟩,⟨⟨Z913,(R Z7775 u104 104),Z913,Z913⟩,(R u101 Z1996 101),Z3198,(R Z6612 u104 104)⟩⟩,⟨⟨⟨Z247,Z6949,Z247,Z247⟩,(R Z1354 u74 74),Z2380,Z3613⟩,⟨⟨(R Z612 u74 74),(R (R Z7228 u10 10) u74 74),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1524,(R Z2645 u116 116),(R (R Z4811 u8 8) u86 86)⟩,⟨⟨Z771,(R Z7466 u104 104),Z771,Z771⟩,(R Z1760 u100 100),(R u57 Z2952 57),(R Z5735 u60 60)⟩,⟨⟨Z1016,Z7847,Z1016,Z1016⟩,(R u108 Z2154 108),Z3239,(R (R Z6755 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6821 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1110,(R u108 Z2256 108),Z3293⟩,⟨⟨(R Z349 u69 69),Z7024,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1421 91),Z2431,Z3816⟩,⟨⟨Z674,(R (R (R Z7266 u10 10) u74 74) u104 104),Z674,Z674⟩,(R u91 Z1585 91),(R Z2804 u86 86),Z5005⟩,⟨⟨Z812,Z7643,Z812,Z812⟩,(R u37 Z1880 37),(R u108 Z3097 108),(R (R (R Z6202 u10 10) u74 74) u104 104)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6860 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1184,(R u101 Z2304 101),Z3376⟩,⟨⟨(R Z404 u104 104),(R Z7110 u104 104),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1477,(R u108 Z2467 108),(R Z4751 u8 8)⟩,⟨⟨Z712,Z7356,Z712,Z712⟩,Z1640,(R u56 Z2863 56),Z5171⟩,⟨⟨Z830,(R Z7733 u104 104),Z830,Z830⟩,(R u101 Z1938 101),Z3174,Z6536⟩⟩,⟨⟨⟨Z172,(R Z6924 u104 104),Z172,Z172⟩,(R (R Z1250 u86 86) u120 120),(R Z2351 u38 38),Z3472⟩,⟨⟨(R u91 Z557 91),(R (R Z7183 u10 10) u74 74),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1509,Z2586,(R (R Z4785 u8 8) u20 20)⟩,⟨⟨Z752,(R Z7426 u104 104),Z752,Z752⟩,Z1656,(R u121 Z2933 121),(R Z5420 u86 86)⟩,⟨⟨Z929,Z7796,Z929,Z929⟩,(R u101 Z2000 101),Z3202,(R (R Z6714 u10 10) u74 74)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6974 u104 104),(R Z272 u38 38),(R Z272 u38 38)⟩,(R Z1358 u74 74),Z2389,Z3663⟩,⟨⟨Z639,(R (R Z7235 u10 10) u74 74),Z639,Z639⟩,Z1532,(R u101 Z2732 101),(R Z4838 u8 8)⟩,⟨⟨Z775,Z7478,Z775,Z775⟩,Z1765,(R u121 Z2976 121),(R Z5851 u60 60)⟩,⟨Z1027,(R Z2168 u74 74),Z3252,Z6765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6834,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1114,(R u108 Z2265 108),Z3302⟩,⟨⟨Z381,Z7036,Z381,Z381⟩,(R u91 Z1425 91),Z2435,Z3866⟩,⟨⟨Z681,(R (R (R Z7271 u10 10) u74 74) u104 104),Z681,Z681⟩,(R u91 Z1592 91),Z2821,(R Z5081 u20 20)⟩,⟨⟨Z817,Z7650,Z817,Z817⟩,(R u101 Z1890 101),(R u121 Z3132 121),(R (R Z6224 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6898,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1193,(R u101 Z2313 101),Z3384⟩,⟨⟨(R u65 Z447 65),Z7142,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1488 85),Z2477,(R Z4757 u8 8)⟩,⟨⟨(R Z719 u74 74),(R Z7371 u104 104),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1644,(R u56 (R u52 Z2870 52) 56),(R (R Z5205 u20 20) u60 60)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7745 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1960 37),Z3186,Z6562⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6934,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 (R u27 Z1267 27) 57),Z2359,Z3491⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z7193 u10 10) u74 74),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,Z1513,(R Z2590 u116 116),(R (R (R Z4793 u8 8) u20 20) u50 50)⟩,⟨⟨Z757,Z7441,Z757,Z757⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),(R Z5443 u86 86)⟩,⟨⟨(R Z934 u86 86),(R Z7811 u104 104),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u121 Z2100 121),Z3206,Z6734⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),(R Z6993 u104 104),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,(R u91 Z1381 91),Z2404,Z3719⟩,⟨⟨Z650,(R (R Z7242 u10 10) u74 74),Z650,Z650⟩,Z1539,(R u101 Z2740 101),(R (R Z4856 u8 8) u60 60)⟩,⟨⟨Z780,Z7488,Z780,Z780⟩,(R Z1815 u100 100),(R u121 Z2980 121),(R Z5998 u104 104)⟩,⟨(R Z1038 u116 116),(R u108 Z2198 108),Z3263,Z6774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6794,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u85 (R Z1091 u69 69) 85) u86 86),Z2209,(R u56 Z3272 56)⟩,⟨⟨(R Z323 u8 8),(R Z7001 u104 104),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1387 91),Z2414,Z3750⟩,⟨⟨(R Z665 u69 69),(R (R Z7251 u10 10) u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1550 u86 86),(R (R Z2778 u38 38) u50 50),(R (R Z4886 u8 8) u60 60)⟩,⟨⟨(R Z799 u8 8),(R Z7523 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u52 (R u36 Z1824 36) 52),(R u57 (R u27 Z3015 27) 57),(R Z6072 u104 104)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6847,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1176 85),(R u108 (R Z2273 u100 100) 108),Z3313⟩,⟨⟨Z390,(R Z7060 u104 104),Z390,Z390⟩,(R u91 Z1430 91),Z2444,Z3881⟩,⟨⟨Z699,(R Z7312 u104 104),Z699,Z699⟩,Z1620,(R Z2855 u120 120),(R (R Z5097 u51 51) u86 86)⟩,⟨⟨Z822,(R Z7664 u104 104),Z822,Z822⟩,(R u101 Z1896 101),(R u121 Z3143 121),(R Z6318 u104 104)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6907 u10 10) u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1216 56),Z2325,Z3443⟩,⟨⟨(R u91 Z541 91),Z7170,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1502,(R u121 Z2529 121),(R (R Z4765 u8 8) u60 60)⟩,⟨⟨Z724,Z7400,Z724,Z724⟩,Z1649,(R u56 (R u52 Z2877 52) 56),(R (R Z5360 u20 20) u60 60)⟩,⟨⟨(R (R Z906 u20 20) u50 50),(R Z7771 u104 104),(R (R Z906 u20 20) u50 50),(R (R Z906 u20 20) u50 50)⟩,(R u37 Z1973 37),Z3195,(R Z6606 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6941,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R Z1331 u10 10),Z2377,Z3591⟩,⟨⟨(R u108 Z609 108),(R (R Z7205 u10 10) u74 74),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1518,(R Z2641 u116 116),(R (R (R Z4807 u8 8) u50 50) u86 86)⟩,⟨⟨Z763,(R Z7462 u104 104),Z763,Z763⟩,(R (R Z1737 u38 38) u50 50),(R u121 Z2943 121),Z5606⟩,⟨⟨(R u91 Z979 91),Z7840,(R u91 Z979 91),(R u91 Z979 91)⟩,Z2117,Z3211,(R (R Z6749 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6801,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1106,(R u108 Z2252 108),Z3280⟩,⟨⟨Z334,(R Z7013 u104 104),Z334,Z334⟩,(R u91 Z1392 91),Z2427,Z3757⟩,⟨⟨(R Z670 u69 69),(R (R (R Z7257 u10 10) u74 74) u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u27 Z1566 27),(R (R Z2801 u86 86) u120 120),(R (R Z4902 u8 8) u60 60)⟩,⟨⟨Z808,(R Z7540 u104 104),Z808,Z808⟩,(R u52 (R u36 Z1834 36) 52),(R u121 (R u91 Z3041 91) 121),Z6160⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6855,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1181,(R u37 Z2278 37),Z3372⟩,⟨⟨(R Z401 u104 104),(R Z7087 u104 104),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1470,Z2451,(R Z4180 u60 60)⟩,⟨⟨Z706,Z7343,Z706,Z706⟩,Z1634,(R u56 (R u52 Z2860 52) 56),Z5141⟩,⟨⟨Z827,Z7691,Z827,Z827⟩,(R u101 (R Z1904 u69 69) 101),Z3158,Z6460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6917,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1244,Z2342,Z3463⟩,⟨⟨(R u91 Z550 91),(R (R Z7177 u10 10) u74 74),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1506,Z2577,(R Z4773 u8 8)⟩,⟨⟨Z739,Z7406,Z739,Z739⟩,Z1653,(R u121 Z2930 121),(R (R (R Z5409 u20 20) u51 51) u60 60)⟩,⟨⟨Z918,Z7784,Z918,Z918⟩,(R u101 Z1997 101),Z3199,(R Z6620 u104 104)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z6951 u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1355,Z2381,Z3620⟩,⟨⟨Z618,(R (R Z7229 u10 10) u74 74),Z618,Z618⟩,Z1527,Z2700,(R Z4826 u8 8)⟩,⟨⟨Z772,(R Z7467 u104 104),Z772,Z772⟩,(R Z1761 u100 100),(R u57 Z2956 57),(R Z5750 u60 60)⟩,⟨Z1018,(R u108 Z2155 108),Z3245,(R (R (R Z6756 u10 10) u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1111,(R u108 Z2259 108),Z3294⟩,⟨⟨(R Z350 u69 69),Z7028,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u91 Z1422 91),Z2432,Z3823⟩,⟨⟨Z675,(R (R (R Z7267 u10 10) u74 74) u104 104),Z675,Z675⟩,(R u91 Z1586 91),(R (R Z2805 u86 86) u120 120),Z5065⟩,⟨⟨Z814,(R Z7644 u104 104),Z814,Z814⟩,(R u37 Z1885 37),(R Z3100 u116 116),(R (R (R Z6204 u10 10) u74 74) u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6861 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1187 85),(R u101 Z2307 101),Z3378⟩,⟨⟨(R Z405 u104 104),Z7118,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u85 Z1481 85),(R u108 Z2468 108),(R (R Z4752 u8 8) u20 20)⟩,⟨⟨Z713,Z7357,Z713,Z713⟩,Z1641,(R u56 (R u52 Z2864 52) 56),Z5177⟩,⟨⟨(R u65 Z859 65),Z7740,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1939 101),Z3178,(R Z6538 u104 104)⟩⟩,⟨⟨⟨Z173,Z6926,Z173,Z173⟩,(R (R Z1251 u86 86) u120 120),Z2352,Z3475⟩,⟨⟨(R u91 Z558 91),(R (R Z7190 u10 10) u74 74),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1510,Z2587,(R (R Z4788 u8 8) u20 20)⟩,⟨⟨Z753,Z7428,Z753,Z753⟩,Z1657,(R u121 Z2935 121),(R Z5431 u86 86)⟩,⟨⟨(R Z930 u86 86),(R Z7803 u104 104),(R Z930 u86 86),(R Z930 u86 86)⟩,(R Z2009 u104 104),Z3203,(R Z6723 u104 104)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z6977,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R u91 Z1378 91),Z2392,Z3666⟩,⟨⟨Z640,(R (R Z7236 u10 10) u74 74),Z640,Z640⟩,Z1533,(R u101 Z2734 101),(R (R Z4846 u8 8) u60 60)⟩,⟨⟨Z776,Z7480,Z776,Z776⟩,(R Z1812 u100 100),(R u121 Z2977 121),(R Z5872 u60 60)⟩,⟨Z1029,Z2170,Z3257,Z6769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6839,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1115,(R u108 Z2268 108),Z3303⟩,⟨⟨Z382,(R (R Z7038 u10 10) u74 74),Z382,Z382⟩,(R u91 Z1426 91),Z2437,Z3868⟩,⟨⟨Z685,(R (R Z7282 u10 10) u74 74),Z685,Z685⟩,(R u91 Z1596 91),Z2850,(R (R Z5085 u20 20) u60 60)⟩,⟨⟨Z818,(R Z7652 u104 104),Z818,Z818⟩,(R u101 Z1891 101),(R u121 Z3136 121),(R (R Z6228 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6901 u10 10) u74 74),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1194,(R u101 Z2316 101),Z3386⟩,⟨⟨(R u65 Z450 65),(R Z7146 u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),(R u108 Z2480 108),(R Z4759 u8 8)⟩,⟨⟨(R Z720 u74 74),(R Z7372 u104 104),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1645,(R u56 (R u52 Z2871 52) 56),(R Z5208 u86 86)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z7747 u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z1962 37),Z3187,Z6564⟩⟩,⟨⟨⟨(R Z190 u100 100),Z6935,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 (R u91 Z1284 91) 121),Z2361,Z3495⟩,⟨⟨Z596,(R (R (R Z7194 u10 10) u74 74) u104 104),Z596,Z596⟩,Z1514,(R Z2591 u116 116),(R (R Z4797 u8 8) u20 20)⟩,⟨⟨Z758,(R Z7445 u104 104),Z758,Z758⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),(R Z5452 u86 86)⟩,⟨⟨(R Z935 u86 86),(R Z7815 u104 104),(R Z935 u86 86),(R Z935 u86 86)⟩,(R u121 Z2102 121),Z3207,Z6738⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z6995,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u91 Z1382 91),Z2405,Z3742⟩,⟨⟨Z651,(R (R Z7243 u10 10) u74 74),Z651,Z651⟩,Z1545,(R u101 (R u85 Z2742 85) 101),(R Z4857 u8 8)⟩,⟨⟨Z781,Z7501,Z781,Z781⟩,Z1817,(R u121 Z2981 121),(R Z6000 u104 104)⟩,⟨(R Z1039 u116 116),(R u108 Z2201 108),Z3264,Z6783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19387 ok19387)
