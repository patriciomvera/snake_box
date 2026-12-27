import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s41326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 122057602613296) (lf 57349)) (node (lf 88521290514584) (lf 1135014318682636312) (lf 88521290514584) (lf 88521290514584)) (node (lf 4362592315) (lf 1080981568514342936) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701911) (lf 9298023806540972556346) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 3154370575) (lf 3416479) (lf 720657308803399700) (lf 3154370575)) (node (lf 33538393350181) (lf 16107266088) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115941660810297348) (lf 8412553052910864777244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1144050660901109880) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429642899) (lf 3178813) (lf 1062958370958917674) (lf 14429642899)) (node (lf 1466515) (lf 954870335869190202) (lf 1466515) (lf 1466515)) (node (lf 6376005711) (lf 837764092583575592) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 806241101060374560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121508719763613) (lf 3195245) (lf 121508719763613) (lf 121508719763613)) (node (lf 67624059232299) (lf 1026938375871692886) (lf 67624059232299) (lf 67624059232299)) (node (lf 14967038151) (lf 8412580083304722071596) (lf 14967038151) (lf 14967038151)) (node (lf 16980582645) (lf 87970862596116) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1138823) (lf 115457138711704186634747966) (lf 15838576708) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 107212853477404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 711654509474201628) (lf 12819226783) (lf 12819226783)) (node (lf 1144036915261587614) (lf 1135012667535917120) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1543675923) (lf 3277077) (lf 6936696432321592819738) (lf 1543675923)) (node (lf 61026184060943) (lf 1026915282369413164) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 8412670146501176623132) (lf 1646665) (lf 1646665)) (node (lf 1621361843396968520) (lf 12013830180) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 10805780631) (lf 3342661) (lf 891816085010546748) (lf 10805780631)) (node (lf 134702859460757) (lf 954870336271843392) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040845519) (lf 1035923578652311592) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 98418102403120) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 52231030431759) (lf 3506547) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738222026797) (lf 16107724896) (lf 35738222026797) (lf 35738222026797)) (node (lf 136353804877976) (lf 1144008871808598060) (lf 136353804877976) (lf 136353804877976)) (node (lf 2089207) (lf 96767358402586) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1351813) (lf 70927023808609) (lf 130856648556636) (lf 1351813)) (node (lf 1026919682631049348) (lf 878307491057238046) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115691421857) (lf 1134992876326158364) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 9150620998433449492552) (lf 6913040483) (lf 6913040483))) (node (node (lf 46732801187861) (lf 3195173) (lf 7305757417884556427296) (lf 46732801187861)) (node (lf 1071953480082833550) (lf 1026927929101942830) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 745539) (lf 9298185919634883772444) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 13959299123) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590957989897477251082) (lf 3293521) (lf 8781641085360360095824) (lf 85232590957989897477251082)) (node (lf 2023609) (lf 1144019866924638272) (lf 2023609) (lf 2023609)) (node (lf 6107619411) (lf 16106913832) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731837104) (lf 140749501890628) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 122608365592719) (lf 3359103) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 1144039662764933220) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846135515) (lf 8412616113201252728878) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 114359947362336) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 141304224751857) (lf 738668408778031118) (lf 13356032135)) (node (lf 32438747504683) (lf 102263909990440) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933595545776) (lf 7379481341585722294300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 64328208785445) (lf 139654083887200) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 792723698934480932) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 1026919680415924276) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794187) (lf 9371720695450234617886) (lf 1794187) (lf 1794187)) (node (lf 132507057823949) (lf 17181892736) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 33537051025429) (lf 3211615) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543145) (lf 116561319559252) (lf 4362543145) (lf 4362543145)) (node (lf 14832804051) (lf 1080959579623637036) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 81373390077966) (lf 2056419) (lf 2056419))) (node (node (lf 53330676293663) (lf 810731505138958360) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 1135043454868357240) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121531399715726983244) (lf 9297996781644673400884) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926889492541) (lf 140748495257636) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 155655) (lf 139104664527037) (lf 12617023548) (lf 155655)) (node (lf 105563922071704) (lf 107212853018652) (lf 105563922071704) (lf 105563922071704)) (node (lf 4228341807) (lf 8486529178191163850776) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938719) (lf 9150611983537613340730) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 783713206178758790) (lf 3383707) (lf 738671707312914452) (lf 783713206178758790)) (node (lf 103915728511141) (lf 138547794247720) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768226848834) (lf 7822284264148849655836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720617126) (lf 9530433550) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 936845484885573680) (lf 7895918115861830975622)) (node (lf 64325524299813) (lf 107214866743354) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449731143) (lf 131952938418216) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 806241101328810020) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 990895282853224602) (lf 3342701) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 94905178124558541550665770) (lf 1117010364661170262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430150857) (lf 9298023798844391161900) (lf 14430150857) (lf 14430150857)) (node (lf 16980549861) (lf 103364025614356) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204363) (lf 141304358887615) (lf 120959567364166) (lf 1204363)) (node (lf 99517413499043) (lf 131951865454620) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567481) (lf 9371657643955939688476) (lf 70922862567481) (lf 70922862567481)) (node (lf 53332690051105) (lf 1080990367291850816) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10134659219) (lf 3424537) (lf 7305703371390492999706) (lf 10134659219)) (node (lf 61026049810447) (lf 1116987274916986924) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416069) (lf 963856088607408156) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 12013928496) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805780629) (lf 3293511) (lf 8707755018878469062716) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 107215269396544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 864790088797028392) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 1112503468981616688) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014166282395) (lf 3408249) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 138551552344160) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376104027) (lf 9298185928430976794668) (lf 6376104027) (lf 6376104027)) (node (lf 8658034745) (lf 114359544709146) (lf 8658034745) (lf 8658034745)))) (node (node (node (lf 2617368583) (lf 70926889590849) (lf 140752387571806) (lf 2617368583)) (node (lf 6912598055) (lf 86870747512862) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 6862963500321660567580) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 1035944469373648980) (lf 15369789603) (lf 15369789603))) (node (node (lf 83418980840614172431630340) (lf 3375401) (lf 8191246169420499304480) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 1135014320159031342) (lf 1450033) (lf 1450033)) (node (lf 1695949) (lf 9298194926834138529820) (lf 1695949) (lf 1695949)) (node (lf 68726792429613) (lf 14765416540) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 120407194837147) (lf 3490133) (lf 9445804936808404729936) (lf 120407194837147)) (node (lf 1564839) (lf 1026930679290298440) (lf 1564839) (lf 1564839)) (node (lf 14295916691) (lf 131956696973352) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597390000) (lf 1153030368271532102) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 8191210140627843104910) (lf 3506559) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899919622172) (lf 1117019164512288870) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14967070875) (lf 131953073061934) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 130852622024736) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 109961364422788) (lf 1157564759124410608) (lf 936826793187688462) (lf 109961364422788)) (node (lf 90067113590792198824411146) (lf 109960491499560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9445602263833815416992) (lf 8486285986010308657180) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008066820260004) (lf 1080990369707769956) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7822230220957885309060) (lf 3424565) (lf 936838887815807012) (lf 7822230220957885309060)) (node (lf 105564995961004) (lf 131953476067380) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436448837) (lf 864777996316704798) (lf 5436448837) (lf 5436448837)) (node (lf 132507057627309) (lf 891811142040076302) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 51129505521685) (lf 3375457) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639529) (lf 1035944475614822484) (lf 8120639529) (lf 8120639529)) (node (lf 14832803989) (lf 7084360466799689891884) (lf 14832803989) (lf 14832803989)) (node (lf 1859763) (lf 9529802766) (lf 1859763) (lf 1859763))) (node (node (lf 4362346525) (lf 954846693215076376) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472861) (lf 1144052853146370172) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121531399715324264476) (lf 9298023803242437673012) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 114852675792889672658419772) (lf 13288128554) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 548883) (lf 9445872513900345131196) (lf 122058407919676) (lf 548883)) (node (lf 11208532131) (lf 878300893853155356) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 1117024659184746520) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424664121374) (lf 9371981919621785370682) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 7600842271574514024582) (lf 3260687) (lf 7305703368091958116372) (lf 7600842271574514024582)) (node (lf 103365905588388) (lf 810742500255236140) (lf 103365905588388) (lf 103365905588388)) (node (lf 127008023060679) (lf 7822320292945868685340) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040425) (lf 9933086740) (lf 6913040425) (lf 6913040425))) (node (node (lf 1261025489527685140) (lf 3473729) (lf 7674737344151785357360) (lf 1261025489527685140)) (node (lf 93091568025198314593337364) (lf 1116994971498381370) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449731087) (lf 810743593928343592) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735783) (lf 98418102239274) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18144022454287) (lf 3260783) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001528610971) (lf 1144031962425442390) (lf 138001528610971) (lf 138001528610971)) (node (lf 14430052505) (lf 9298113870836938735660) (lf 14430052505) (lf 14430052505)) (node (lf 16443547829) (lf 120956211920916) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 9445881521099734106302) (lf 140750776959046) (lf 1597587)) (node (lf 125906229502117) (lf 1134992877333479452) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862469153) (lf 900805692213231644) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010313297) (lf 1026930672914923592) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 14161240211) (lf 3195163) (lf 891800691847544864) (lf 14161240211)) (node (lf 131403519221927) (lf 1144021519279570988) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712329) (lf 1035913683048071196) (lf 1712329) (lf 1712329)) (node (lf 7449960547) (lf 557107) (lf 7449960547) (lf 7449960547))) (node (node (lf 12416458905) (lf 3244363) (lf 1062963868517138500) (lf 12416458905)) (node (lf 466967) (lf 1035935129564659776) (lf 466967) (lf 466967)) (node (lf 132505178579145) (lf 105559559241768) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 1071955129416925232) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 105014166282383) (lf 3506553) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860061) (lf 131956696973323) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087635) (lf 9371981911925203976236) (lf 6376087635) (lf 6376087635)) (node (lf 17249018041) (lf 130852219371546) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1171591) (lf 14167680482238152835136) (lf 6493920524759159963662) (lf 1171591)) (node (lf 15503581351) (lf 1116979578335592478) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 7895981168451274506268) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 9298276022413756923988) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 3195179) (lf 8707800039481580060704) (lf 99516339626131)) (node (lf 35737416622121) (lf 878304193998700596) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679499) (lf 9298275991627431346204) (lf 1679499) (lf 1679499)) (node (lf 13429788191944845393964) (lf 15838576691) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 8043492070650799079562) (lf 3539287) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023591) (lf 1117002668079775816) (lf 2023591) (lf 2023591)) (node (lf 1744981) (lf 131956831207464) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 1071971072536854608) (lf 2023669) (lf 2023669))) (node (node (lf 2214846493) (lf 3309953) (lf 2214846493) (lf 2214846493)) (node (lf 106115557187741) (lf 1144040762276560998) (lf 106115557187741) (lf 106115557187741)) (node (lf 1810525) (lf 1080990366083891246) (lf 1810525) (lf 1810525)) (node (lf 9372081034554964132026) (lf 103365099356196) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13423018116) (lf 1157563659344281792) (lf 1062927584633323534) (lf 13423018116)) (node (lf 90068884532267569981440010) (lf 117657073008680) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 811075) (lf 6862999529118679597084) (lf 811075) (lf 811075)) (node (lf 134156258156708) (lf 1144046262049292388) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 2080563219) (lf 3359031) (lf 8781641061171104284708) (lf 2080563219)) (node (lf 131954281685164) (lf 1135006071473012788) (lf 131954281685164) (lf 131954281685164)) (node (lf 7315497029) (lf 954849988864278558) (lf 7315497029) (lf 7315497029)) (node (lf 139104127393965) (lf 1112479277846396948) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88521223397525) (lf 3539297) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 1117009268907638868) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470535) (lf 9297969755648862617644) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131109) (lf 108861181181966) (lf 8121131109) (lf 8121131109))) (node (node (lf 6509830169) (lf 107212585041944) (lf 6509830169) (lf 6509830169)) (node (lf 139100905906333) (lf 702645111196188696) (lf 139100905906333) (lf 139100905906333)) (node (lf 995415378645057692) (lf 1135006070466150452) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304224768221) (lf 15838576682) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1138821) (lf 9445872510601273245884) (lf 13288128580) (lf 1138821)) (node (lf 29140078370853) (lf 900827138327379996) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 6346391615862070296604) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530088654) (lf 8412616123096857378880) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5436219425) (lf 3457297) (lf 936830091722784788) (lf 5436219425)) (node (lf 1062952877965025444) (lf 900827139401121836) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7896134315035445444742) (lf 9150485866255372320796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121000009) (lf 10737836064) (lf 8121000009) (lf 8121000009))) (node (node (lf 1261038684137005076) (lf 3195205) (lf 8191291214212866113584) (lf 1261038684137005076)) (node (lf 101716973625493) (lf 1144021520219095098) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448463) (lf 954858784151683112) (lf 14027448463) (lf 14027448463)) (node (lf 140203773485231) (lf 135804584968234) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52229017165839) (lf 3482023) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126003273486450842) (lf 126453166162016) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711852185) (lf 1035922479141093420) (lf 16711852185) (lf 16711852185)) (node (lf 1040503) (lf 140747421515796) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2483200005) (lf 2105473) (lf 130855843250256) (lf 2483200005)) (node (lf 1026919682631049378) (lf 107212987236382) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 96718788228421268288176160) (lf 1026906483658653724) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 12986944728738600452128) (lf 1144024264971386952) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 29139004465171) (lf 3326235) (lf 8117360113933724549152) (lf 29139004465171)) (node (lf 131403384938639) (lf 954870335063883822) (lf 131403384938639) (lf 131403384938639)) (node (lf 647235) (lf 1144000075715575836) (lf 647235) (lf 647235)) (node (lf 8255266859) (lf 13288128563) (lf 8255266859) (lf 8255266859))) (node (node (lf 1269787) (lf 3178833) (lf 8781587036667273412678) (lf 1269787)) (node (lf 1515699) (lf 1116999922857476160) (lf 1515699) (lf 1515699)) (node (lf 131955422773452) (lf 1117002666804314152) (lf 131955422773452) (lf 131955422773452)) (node (lf 141303419347121) (lf 114361222430788) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 105014032031887) (lf 3391869) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 1117018065000661092) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255135771) (lf 9150422825756193669166) (lf 8255135771) (lf 8255135771)) (node (lf 8389615707) (lf 96767761055776) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10134610055) (lf 141304359002305) (lf 6936696425724523053070) (lf 10134610055)) (node (lf 3288670247) (lf 107213926793256) (lf 3288670247) (lf 3288670247)) (node (lf 141300197695665) (lf 1080958479038251036) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 131956831207520) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190661) (lf 3326251) (lf 9445732852826087604256) (lf 99516071190661)) (node (lf 3288703017) (lf 963869285632622644) (lf 3288703017) (lf 3288703017)) (node (lf 1695883) (lf 6641602572536254922782) (lf 1695883) (lf 1695883)) (node (lf 139104127639781) (lf 15973376110) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1286173) (lf 3244381) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 1144024269602144328) (lf 4362543157) (lf 4362543157)) (node (lf 51132995510293) (lf 7379481350381815316524) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 1112519964743286878) (lf 2007219) (lf 2007219))) (node (node (lf 35736342749209) (lf 83572212170776) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 138554572824700) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725987057749) (lf 1144046258425413678) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019261) (lf 120957285662756) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 352267) (lf 3260675) (lf 6936669407425293664276) (lf 352267)) (node (lf 59926672416811) (lf 125353654517800) (lf 59926672416811) (lf 59926672416811)) (node (lf 55531042054213) (lf 7084387479601361141788) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912794663) (lf 1117024664419237990) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268893331) (lf 3522871) (lf 108856349327402) (lf 10268893331)) (node (lf 417811) (lf 1144021519816441908) (lf 417811) (lf 417811)) (node (lf 15906611405) (lf 1134993975838244894) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 1062947928283119636) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 121506572230805) (lf 3228009) (lf 121506572230805) (lf 121506572230805)) (node (lf 1116998273120764056) (lf 1144030866671910996) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 12618104422856248573974) (lf 1080966176693501996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566549) (lf 129751902421006) (lf 8389566549) (lf 8389566549))) (node (node (lf 106113677910173) (lf 131951597019160) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401632412) (lf 1080959578281459736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1135028616360984732) (lf 1117024661063794740) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 139105067049149) (lf 11811717168) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 90117) (lf 141304224653501) (lf 129754184122416) (lf 90117)) (node (lf 864779649745649816) (lf 1143997877564981272) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 1026904284635856920) (lf 4362592303) (lf 4362592303)) (node (lf 53332690001951) (lf 1026922976333529146) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 5301985295) (lf 3449251) (lf 8117288049742616723476) (lf 5301985295)) (node (lf 59926672416805) (lf 16107724840) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 9150422815860589019164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1108016365720846534) (lf 1144052859924365436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10671546503) (lf 3244349) (lf 1153042459476590634) (lf 10671546503)) (node (lf 1482805) (lf 963872584167505978) (lf 1482805) (lf 1482805)) (node (lf 7449747535) (lf 864785690750451752) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 936847139521822752) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 121508719730837) (lf 3244397) (lf 121508719730837) (lf 121508719730837)) (node (lf 67624059232283) (lf 1035945571368353878) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038103) (lf 8486367059599694495788) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 90169885884436) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204359) (lf 115457138711704186634616894) (lf 15972810820) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1026906486276390940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 8412426952121298173980) (lf 17114325167) (lf 17114325167)) (node (lf 9371950412022486253726) (lf 1144019866924875840) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1812111379) (lf 3227927) (lf 7305631313796454940698) (lf 1812111379)) (node (lf 61026049810471) (lf 1026927928967725100) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453701) (lf 8486457122796149047324) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621351947657871400) (lf 16577232932) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1253527) (lf 3162439) (lf 990895278289092668) (lf 1253527)) (node (lf 134702322458773) (lf 963875882702389312) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966972559) (lf 1116988373152940072) (lf 14966972559) (lf 14966972559)) (node (lf 8855513644349823500462) (lf 135801497747504) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86441664369572614550798358) (lf 3539315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026781) (lf 136348770959456) (lf 35738222026781) (lf 35738222026781)) (node (lf 136353804779672) (lf 8486529189186280128556) (lf 136353804779672) (lf 136353804779672)) (node (lf 2023655) (lf 103364428267546) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074183301) (lf 70927023808577) (lf 140752253354076) (lf 11074183301)) (node (lf 1368103) (lf 954849991749959710) (lf 1368103) (lf 1368103)) (node (lf 141300197744829) (lf 1144000075715117084) (lf 141300197744829) (lf 141300197744829)) (node (lf 106993846205060452603936802) (lf 1117024662405972040) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 83417800140907063963435012) (lf 3227941) (lf 8191201133424225517600) (lf 83417800140907063963435012)) (node (lf 1071961176731410574) (lf 131954482987054) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 876611) (lf 9371972895929856196636) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 13960110160) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957988797898440714) (lf 3342673) (lf 9445723872015111913552) (lf 85232590957988797898440714)) (node (lf 1564851) (lf 1144021520621748288) (lf 1564851) (lf 1564851)) (node (lf 5839151123) (lf 138546787385384) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919390896) (lf 936857586157355078) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7010483411371519295630) (lf 3383707) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 131956831510630) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853147) (lf 8486403089496225153070) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 120957017227296) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13490135175) (lf 141304224751809) (lf 8117306060842591354894) (lf 13490135175)) (node (lf 58827026571307) (lf 107214866432040) (lf 58827026571307) (lf 58827026571307)) (node (lf 9445602264933595545760) (lf 7822203199355556839452) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307497681061) (lf 1135043453861691488) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7822230220957885309074) (lf 3211569) (lf 8707655926492527198244) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 1026927929504596020) (lf 132503030849709) (lf 132503030849709)) (node (lf 1925259) (lf 783713203023888414) (lf 1925259) (lf 1925259)) (node (lf 132507057823917) (lf 98415820488718) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 51129237069845) (lf 3277151) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543129) (lf 1026937272601968724) (lf 4362543129) (lf 4362543129)) (node (lf 14295916693) (lf 9150368781461153497132) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 84671925010446) (lf 2056403) (lf 2056403))) (node (node (lf 2214830105) (lf 878300893584719896) (lf 2214830105) (lf 2214830105)) (node (lf 139101174472885) (lf 1135043458626453624) (lf 139101174472885) (lf 139101174472885)) (node (lf 105180088500219139439820828) (lf 7822284277342989189172) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926889361469) (lf 11811553322) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 286727) (lf 139104664395965) (lf 108864268189756) (lf 286727)) (node (lf 1335331) (lf 774704907143184412) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 1080989265095852056) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 9371972912422530613306) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 927828394254614662) (lf 3162383) (lf 8117306064141126238228) (lf 927828394254614662)) (node (lf 130304007577765) (lf 138551552344104) (lf 130304007577765) (lf 130304007577765)) (node (lf 98530627489893313900199942) (lf 864776896805077020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 16577052686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253401) (lf 3375425) (lf 999895880608284720) (lf 1253401)) (node (lf 64324987297813) (lf 1026922978950807610) (lf 64324987297813) (lf 64324987297813)) (node (lf 5302181903) (lf 1116987273641295912) (lf 5302181903) (lf 5302181903)) (node (lf 132507192090855) (lf 98417297096740) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 990895282651873428) (lf 3162479) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 94905178124558541550665754) (lf 1117010368419266646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711868629) (lf 9371810775139363586092) (lf 16711868629) (lf 16711868629)) (node (lf 16980549845) (lf 9932668948) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335435) (lf 140204578824415) (lf 122059079008326) (lf 1335435)) (node (lf 125905692565667) (lf 131954482839580) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738221944865) (lf 774704900767809564) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010329681) (lf 1117024661869101120) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 10403094675) (lf 3490073) (lf 738678302637850656) (lf 10403094675)) (node (lf 91276186993368266130636814) (lf 1116999921515298860) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027399367) (lf 9298122869240100470812) (lf 14027399367) (lf 14027399367)) (node (lf 7315742819) (lf 16577331248) (lf 7315742819) (lf 7315742819))) (node (node (lf 12416393365) (lf 3342663) (lf 936857579513495620) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 1026926277485690944) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223439) (lf 1026922976333217832) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363565) (lf 990890336124108848) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122606352326811) (lf 3424633) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 139647305891936) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869907) (lf 9371972904725949218860) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515448) (lf 120956614574106) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4764852231) (lf 70926889394241) (lf 130857722298476) (lf 4764852231)) (node (lf 11745419427) (lf 107212987695134) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 7084324429206577840156) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772475619) (lf 9298185950421209350228) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980840616371454885892) (lf 3424553) (lf 8707755003485306273824) (lf 83418980840616371454885892)) (node (lf 26941189365801) (lf 1144009971319988270) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679555) (lf 1117024659453181980) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845590604) (lf 16577691740) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 102815008776339) (lf 3359063) (lf 9445732885811436437596) (lf 102815008776339)) (node (lf 1564823) (lf 1035937872303685643) (lf 1564823) (lf 1564823)) (node (lf 14430134419) (lf 1117018059967332392) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 990906279244038224) (lf 958515) (lf 958515))) (node (node (lf 8191210140627843072142) (lf 3539327) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899516968988) (lf 1135033559263707238) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14698569883) (lf 8486529190285791756334) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 140748226822176) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13422870660) (lf 1157564759124410560) (lf 7674638246268285353998) (lf 13422870660)) (node (lf 90068884478223274941366282) (lf 109964249595944) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 565315) (lf 9150368772665060474908) (lf 565315) (lf 565315)) (node (lf 129757741858980) (lf 9150621013826612281444) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1237015) (lf 3473717) (lf 990882084149559332) (lf 1237015)) (node (lf 131953275027628) (lf 131954483036212) (lf 131953275027628) (lf 131953275027628)) (node (lf 6241787981) (lf 1080969474288910366) (lf 6241787981) (lf 6241787981)) (node (lf 139104127590605) (lf 1062947927880466446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 51131384602653) (lf 3440993) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639513) (lf 131955623551060) (lf 8120639513) (lf 8120639513)) (node (lf 16443416725) (lf 810742497369554988) (lf 16443416725) (lf 16443416725)) (node (lf 9224480056518695862450) (lf 96766553096206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830173) (lf 954870333587488792) (lf 6509830173) (lf 6509830173)) (node (lf 103915996946589) (lf 1144052856904466556) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053766813) (lf 8412616116499787612212) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 13959299114) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 548899) (lf 9445872513900345000124) (lf 129754989428796) (lf 548899)) (node (lf 15235063971) (lf 878304192388087836) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 1135039057694261272) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424395685918) (lf 1117024661466447930) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 3288604687) (lf 3293455) (lf 8117360107336654782484) (lf 3288604687)) (node (lf 129754184655012) (lf 878300894926897196) (lf 129754184655012) (lf 129754184655012)) (node (lf 127007083520135) (lf 8412616103305648078876) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121016393) (lf 16577101844) (lf 8121016393) (lf 8121016393))) (node (node (lf 10330428900450345598996) (lf 3522881) (lf 8117459201921619902512) (lf 10330428900450345598996)) (node (lf 93091568007182266614972436) (lf 1116999922454822970) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027448519) (lf 837765192095219752) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058031) (lf 108863664209962) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52229017165851) (lf 3285391) (lf 52229017165851) (lf 52229017165851)) (node (lf 855787295844221082) (lf 1144031966183538774) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711868569) (lf 963864884700430380) (lf 16711868569) (lf 16711868569)) (node (lf 16443416757) (lf 122055723565076) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597603) (lf 9445881521099733975230) (lf 120960238452816) (lf 1597603)) (node (lf 125905692565637) (lf 1135014318951071772) (lf 125905692565637) (lf 125905692565637)) (node (lf 96716463925156082222497824) (lf 954848888546983964) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332555735073) (lf 1035937872303882312) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7748434236364146507923) (lf 3244315) (lf 999887084515049504) (lf 7748434236364146507923)) (node (lf 105015240155279) (lf 810743599766863918) (lf 105015240155279) (lf 105015240155279)) (node (lf 647245) (lf 131951865102364) (lf 647245) (lf 647245)) (node (lf 8255299691) (lf 1466436) (lf 8255299691) (lf 8255299691))) (node (node (lf 1319065) (lf 3260747) (lf 1071971067906097220) (lf 1319065)) (node (lf 417815) (lf 131954281373760) (lf 417815) (lf 417815)) (node (lf 1080978823360118984) (lf 1026930672914726952) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419363505) (lf 1112511166368432188) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122606352326799) (lf 3539321) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977645) (lf 131956697292900) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255168603) (lf 1117024660526923820) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284664) (lf 140747824168986) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1237127) (lf 14167680481138641207360) (lf 5903651735997144842254) (lf 1237127)) (node (lf 15503515783) (lf 1116999920575774750) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 774704904257503260) (lf 141300197728433) (lf 141300197728433)) (node (lf 6778806341) (lf 131956696973408) (lf 6778806341) (lf 6778806341))) (node (node (lf 117110136283283) (lf 3244331) (lf 9445669802431304302624) (lf 117110136283283)) (node (lf 3288719401) (lf 864790093830291508) (lf 3288719401) (lf 3288719401)) (node (lf 1695939) (lf 9372062967922403770396) (lf 1695939) (lf 1695939)) (node (lf 110016824868412175078228012) (lf 15839158380) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8043618172539944263818) (lf 3440987) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023575) (lf 1135017066589290568) (lf 2023575) (lf 2023575)) (node (lf 51132995625029) (lf 1117019159478976552) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 1112519963803762768) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749213) (lf 125353654517827) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472891) (lf 136355549110392) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555817045) (lf 9150620984139798331438) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 11006410788) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138699) (lf 3162371) (lf 8117504219226196017166) (lf 1138699)) (node (lf 1417261) (lf 117660831105064) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 7084360458003596869660) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9298276031209849946212) (lf 1892455) (lf 1892455))) (node (node (lf 5838659603) (lf 3408183) (lf 9445795905419894161444) (lf 5838659603)) (node (lf 434227) (lf 1135014320561684532) (lf 434227) (lf 434227)) (node (lf 7315628109) (lf 1026907583170740254) (lf 7315628109) (lf 7315628109)) (node (lf 9298240007368016167116) (lf 806241100255068180) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 103914654638235) (lf 3309923) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 1135023663659057236) (lf 12953526425) (lf 12953526425)) (node (lf 52232641372183) (lf 7084387488397454164012) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 114358739402766) (lf 8121131093) (lf 8121131093))) (node (node (lf 53330676293657) (lf 1026904287253135384) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 783709901133512728) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1135028616763703452) (lf 1080989266974900276) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768189) (lf 15972810794) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 13959299140) (lf 1204357)) (node (lf 55528357437477) (lf 954870333855924252) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 6420178592157042720796) (lf 12819325103) (lf 12819325103)) (node (lf 1004422578034032798) (lf 1026926274868412480) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 149536802865166) (lf 3391763) (lf 990873288056537108) (lf 149536802865166)) (node (lf 1433647) (lf 954870334929666092) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 9298059818845317169180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8120999977) (lf 12013797408) (lf 8120999977) (lf 8120999977))) (node (node (lf 10268893333) (lf 3227973) (lf 8781587024572645507120) (lf 10268893333)) (node (lf 134702591025301) (lf 900825487919087680) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966972615) (lf 963865983540641832) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 129754385449002) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17044242358287) (lf 3359091) (lf 17044242358287) (lf 17044242358287)) (node (lf 1126004372998078618) (lf 126456924258400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711753881) (lf 131952938844204) (lf 16711753881) (lf 16711753881)) (node (lf 974951) (lf 87971265249306) (lf 974951) (lf 974951)))) (node (node (node (lf 4630683653) (lf 70927023841401) (lf 140751448047696) (lf 4630683653)) (node (lf 1026915284114751620) (lf 783713205909569566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 96718788228421268019740704) (lf 1035913683047612444) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 12987084341976450695200) (lf 8486529204579442917448) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 29139004497941) (lf 3391773) (lf 8191147090228696973344) (lf 29139004497941)) (node (lf 131404458745999) (lf 963865987097739310) (lf 131404458745999) (lf 131404458745999)) (node (lf 745551) (lf 8486529180390187106332) (lf 745551) (lf 745551)) (node (lf 109412288176133265261609002) (lf 13289021510) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 32437673631771) (lf 3211601) (lf 9445669823322025230406) (lf 32437673631771)) (node (lf 1564857) (lf 1135012668542779456) (lf 1564857) (lf 1564857)) (node (lf 131955422773448) (lf 116554675683368) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507057660081) (lf 135804584968260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 122606218076303) (lf 3416479) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 1135032459752079460) (lf 68723839311917) (lf 68723839311917)) (node (lf 104576584825608357357961242) (lf 864786792409727022) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 103364830920736) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 141304358969585) (lf 8117288046444081840142) (lf 11208351879)) (node (lf 3288670245) (lf 95666840125480) (lf 3288670245) (lf 3288670245)) (node (lf 141300197695649) (lf 9150359765465805717532) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852564549) (lf 1135033558256894048) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136316053) (lf 3359023) (lf 90164517224484) (lf 117110136316053)) (node (lf 4362477613) (lf 963877534721294388) (lf 4362477613) (lf 4362477613)) (node (lf 1794243) (lf 7895981169550786134046) (lf 1794243) (lf 1794243)) (node (lf 130307900350637) (lf 16577839214) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 18143888236565) (lf 3277149) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639465) (lf 963886877818667092) (lf 3825639465) (lf 3825639465)) (node (lf 64327135043605) (lf 783720899605282860) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056439) (lf 1071986465699643500) (lf 2056439) (lf 2056439))) (node (node (lf 53328528793625) (lf 107212584583192) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 139654083993726) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555767837) (lf 9298276001523035996206) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 122056797306916) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1171595) (lf 3293443) (lf 8117261028144852451348) (lf 1171595)) (node (lf 33538124898341) (lf 125357412614184) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943860034904130) (lf 7379535384781250838556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 61029808365639) (lf 1135039062928752742) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10671562903) (lf 3359035) (lf 114354578554922) (lf 10671562903)) (node (lf 1482931) (lf 878307492936286266) (lf 1482931) (lf 1482931)) (node (lf 129757137731789) (lf 1144001175227203614) (lf 129757137731789) (lf 129757137731789)) (node (lf 9298226494919463764140) (lf 1112518860265586708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121508719730843) (lf 3309929) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 117657073090646) (lf 1531963) (lf 1531963)) (node (lf 14967038163) (lf 9297996777246626889772) (lf 14967038163) (lf 14967038163)) (node (lf 8389566517) (lf 130851414065166) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910169) (lf 131954482806808) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 7084360455804573614104) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826911) (lf 1135039059573309492) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 108863462883376) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 155653) (lf 141304224522429) (lf 130853695766576) (lf 155653)) (node (lf 105563922088092) (lf 878288799225069596) (lf 105563922088092) (lf 105563922088092)) (node (lf 4362592287) (lf 131951596666904) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 131953878368314) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 8707583860102396117012) (lf 81605370723245044522893318)) (node (lf 59927477755949) (lf 136348770959400) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630279) (lf 9297996768450533867548) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 9529876494) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14429708439) (lf 3277117) (lf 1153051255569743914) (lf 14429708439)) (node (lf 33538930286629) (lf 963877535123947578) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465167) (lf 94564442800168) (lf 5436465167) (lf 5436465167)) (node (lf 13503516619794991923246) (lf 1112510064977739808) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 846764701413228692) (lf 3260781) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576050203) (lf 131955757768790) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430036119) (lf 1080969475228434476) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 9932455956) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335431) (lf 141304358985967) (lf 17180917828) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1026927927893983260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 9150296715071022415900) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051153) (lf 1080989267780206656) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 5570256915) (lf 3375385) (lf 8191075029336124031002) (lf 5570256915)) (node (lf 34637770743823) (lf 1035935128222482476) (lf 34637770743823) (lf 34637770743823)) (node (lf 4899528773) (lf 9150539909450900865052) (lf 4899528773) (lf 4899528773)) (node (lf 1621361843262521384) (lf 1466410) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 10805780629) (lf 3211591) (lf 1071960072789721148) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 963877535526600768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040714383) (lf 1135002771930857512) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762365821102) (lf 891811144321777712) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521357615255) (lf 3252619) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 136352529055840) (lf 68723839311931) (lf 68723839311931)) (node (lf 136353670561944) (lf 1080989266438029356) (lf 136353670561944) (lf 136353670561944)) (node (lf 2023639) (lf 10335322138) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1105927) (lf 70927023611969) (lf 129757271130206) (lf 1105927)) (node (lf 3154452519) (lf 954870333990141982) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 6420241642551826022428) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1135039060915486792) (lf 15504023779) (lf 15504023779))) (node (node (lf 83418980732527781374738436) (lf 3309861) (lf 999887084515262496) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 1116988374428614702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 876635) (lf 1080990364875931676) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 13959618640) (lf 16846282987) (lf 16846282987))) (node (node (lf 87421711769747) (lf 3277139) (lf 8781650092559614853200) (lf 87421711769747)) (node (lf 1466535) (lf 109960491696200) (lf 1466535) (lf 1466535)) (node (lf 102157552558725185994768402) (lf 139646433230888) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9445818464107209818288) (lf 1112511167039520838) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8191075032088930599054) (lf 3408255) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570745373) (lf 131956831969382) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070931) (lf 9150485876150976970798) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 122056528871456) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13490135173) (lf 141304224686273) (lf 8707601871202370748430) (lf 13490135173)) (node (lf 58827026554915) (lf 105562444922920) (lf 58827026554915) (lf 58827026554915)) (node (lf 9445602264933595480224) (lf 783712103512260636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134706081079461) (lf 1144050653250650208) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7822230218758660702340) (lf 3375413) (lf 846766894463025188) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 1035926879670681652) (lf 132504104607919) (lf 132504104607919)) (node (lf 8634058124478226382986) (lf 1080966175753977886) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104396091597) (lf 806241099852414990) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 51131384569883) (lf 3293535) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120705081) (lf 1026937276360065108) (lf 8120705081) (lf 8120705081)) (node (lf 121510330785941) (lf 9297942734051098345516) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056371) (lf 87970459942926) (lf 2056371) (lf 2056371))) (node (node (lf 35736342732825) (lf 864774700667502616) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 1144050654123114616) (lf 106115557073053) (lf 106115557073053)) (node (lf 105181121531399715726917660) (lf 864790090944610356) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727329366077) (lf 12616957994) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 548871) (lf 139104127525053) (lf 114361826410556) (lf 548871)) (node (lf 2885984291) (lf 878296495806578716) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 1080990364607496216) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664186958) (lf 1080990366889197626) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 927837190347636870) (lf 3211535) (lf 8191093040436098662420) (lf 927837190347636870)) (node (lf 130304812916909) (lf 139647305891880) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217785703672605851654) (lf 8412580074508629049372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016421) (lf 9932529684) (lf 8121016421) (lf 8121016421))) (node (node (lf 18143619768341) (lf 3408193) (lf 1062946276330995760) (lf 18143619768341)) (node (lf 93089501971846011145191444) (lf 131953878720570) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449862223) (lf 1135001672419213352) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 135800692441124) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 990895282853224596) (lf 3211631) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 105016045559963) (lf 1135024763170685014) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430150809) (lf 8412616112101741101100) (lf 14430150809) (lf 14430150809)) (node (lf 16980549813) (lf 108861583835156) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 140203773386943) (lf 129755660517446) (lf 1597579)) (node (lf 125906229436579) (lf 1116978478823964700) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567473) (lf 783712100156768284) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332689952801) (lf 1135039060378615872) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14161191059) (lf 3522841) (lf 738678304382681120) (lf 14161191059)) (node (lf 91277957943850287122169894) (lf 1135014320024813612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399367) (lf 9371909845535072895004) (lf 14027399367) (lf 14027399367)) (node (lf 8255283307) (lf 12617932860) (lf 8255283307) (lf 8255283307))) (node (node (lf 1253525) (lf 3162443) (lf 990906273405468740) (lf 1253525)) (node (lf 9002857884217955877012) (lf 1026927930309902400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 131953878057000) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107217) (lf 999897535378866224) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88521357582479) (lf 3449251) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 139651063988320) (lf 33539064438813) (lf 33539064438813)) (node (lf 8255152219) (lf 1080990365949673516) (lf 8255152219) (lf 8255152219)) (node (lf 17249018101) (lf 122056126218266) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4764917767) (lf 70926620958785) (lf 140753327095916) (lf 4764917767)) (node (lf 15503515811) (lf 1026907585788018718) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 7379472334386467536924) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 1080990368634028116) (lf 15504007331) (lf 15504007331))) (node (node (lf 83418980840616371656237060) (lf 3457321) (lf 8117504229121800667168) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 1144021519413788718) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794253) (lf 1135039057962696732) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 14899634270) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 2023615) (lf 1035937878545055816) (lf 2023615) (lf 2023615)) (node (lf 14698569875) (lf 1135032458745249832) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 1062963873282097232) (lf 1007699) (lf 1007699))) (node (node (lf 8191210140077751713934) (lf 3211649) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187765) (lf 1135033563021803622) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846119067) (lf 9150611976940543574062) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 11006197796) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 109961364422788) (lf 1157564759124345024) (lf 8117360104038119899150) (lf 109961364422788)) (node (lf 90068884532267570048622602) (lf 116557561364520) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 581699) (lf 9297942725255005323292) (lf 581699) (lf 581699)) (node (lf 134155788370084) (lf 1117024664285020260) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 2080579607) (lf 3506485) (lf 999889283538518052) (lf 2080579607)) (node (lf 1080969475564880044) (lf 1116991672963498036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7315529805) (lf 9298023791147809767454) (lf 7315529805) (lf 7315529805)) (node (lf 139104127590573) (lf 1071955127135223822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51131384569877) (lf 3490145) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526453) (lf 131955624009812) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653364884) (lf 8412526040109193527340) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 103363622961166) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293661) (lf 963853892469833752) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971885) (lf 6346382606463792283672) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053717661) (lf 1026919677798645812) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852565098911132447113276) (lf 14764703786) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513899808129212) (lf 130854501072956) (lf 77978150488493595035746308)) (node (lf 1017911383462019235) (lf 878307490923020316) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575599) (lf 1144046256949018648) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612319) (lf 1135039059975962682) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 5436088335) (lf 3326223) (lf 8191147083631627206676) (lf 5436088335)) (node (lf 129754989985965) (lf 878304193461829676) (lf 129754989985965) (lf 129754989985965)) (node (lf 127008023044231) (lf 8486403079600620503068) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121016361) (lf 12013748250) (lf 8121016361) (lf 8121016361))) (node (node (lf 1261038683667218452) (lf 3547567) (lf 8191246178216592326704) (lf 1261038683667218452)) (node (lf 103916265447589) (lf 1135014320964337722) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966989007) (lf 864786790262095912) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735759) (lf 114361222430762) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18144022421519) (lf 3309935) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126004373065261234) (lf 125353654517856) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711852233) (lf 9371909854331165917228) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040562678857908) (lf 129752305074196) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 7158066364012550996100) (lf 9445881518900173848766) (lf 122059750096976) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1144021518205829148) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241712) (lf 963856087935942684) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010313249) (lf 131954817892424) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 1220629) (lf 3277083) (lf 792721499911225376) (lf 1220629)) (node (lf 131404458762415) (lf 878307492130979886) (lf 131404458762415) (lf 131404458762415)) (node (lf 745549) (lf 1116978477548699676) (lf 745549) (lf 745549)) (node (lf 7449960491) (lf 974916) (lf 7449960491) (lf 7449960491))) (node (node (lf 12416458905) (lf 3293515) (lf 1062970465587003460) (lf 12416458905)) (node (lf 516119) (lf 131954483134528) (lf 516119) (lf 516119)) (node (lf 114912791199944) (lf 1035937872303685672) (lf 114912791199944) (lf 114912791199944)) (node (lf 132507191877809) (lf 108863664209988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122608365609119) (lf 3187075) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 131956697751652) (lf 35738221977629) (lf 35738221977629)) (node (lf 6376087579) (lf 1144046258291195948) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 90170691190816) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1368199) (lf 141304359002361) (lf 6493947546356924235790) (lf 1368199)) (node (lf 1035923583015338118) (lf 1135014319085289502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197728417) (lf 8412490002516081475612) (lf 141300197728417) (lf 141300197728417)) (node (lf 55531981545509) (lf 1117018059967332448) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 99516339658901) (lf 3260715) (lf 8191345248612301635616) (lf 99516339658901)) (node (lf 4362477615) (lf 878307492533633076) (lf 4362477615) (lf 4362477615)) (node (lf 1794255) (lf 9372080982320913285148) (lf 1794255) (lf 1794255)) (node (lf 13429788191944442740780) (lf 15838666860) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 8043618171440365453450) (lf 3178845) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361316282518) (lf 1135017070347386952) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 46734814781461) (lf 136355548954664) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 1153035865829670992) (lf 2007267) (lf 2007267))) (node (node (lf 53328528793629) (lf 878287699444989976) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 136355549569144) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057755) (lf 9371981913024715604014) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889607277) (lf 108862657576996) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 122891) (lf 3195139) (lf 8191345238716696985614) (lf 122891)) (node (lf 26941055131685) (lf 9328918568) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 810733701276532764) (lf 1728707) (lf 1728707)) (node (lf 6913024071) (lf 9372063007504822370404) (lf 6913024071) (lf 6913024071))) (node (node (lf 5838725143) (lf 3424567) (lf 936845484885409834) (lf 5838725143)) (node (lf 483379) (lf 1144013270727770164) (lf 483379) (lf 483379)) (node (lf 14832771277) (lf 131951999320094) (lf 14832771277) (lf 14832771277)) (node (lf 9298240007368016167084) (lf 846758101792555028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 121506840682651) (lf 3178857) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 1135023667417153620) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248672278) (lf 8412553061706957799468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131061) (lf 120955809267726) (lf 8121131061) (lf 8121131061))) (node (node (lf 6510092321) (lf 1026927927625547800) (lf 6510092321) (lf 6510092321)) (node (lf 9298023808194401697964) (lf 6641602569237720039448) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135028616763637916) (lf 9371972909123995729972) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067180253) (lf 17180917802) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1335429) (lf 70927023726687) (lf 14764703812) (lf 1335429)) (node (lf 55528894308389) (lf 963877533110681628) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 6862900449926877265948) (lf 12819325087) (lf 12819325087)) (node (lf 1144036915530088606) (lf 131954281021504) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1225023082331373582) (lf 3522835) (lf 8191345242015231868948) (lf 1225023082331373582)) (node (lf 26941189349391) (lf 963877534184423468) (lf 26941189349391) (lf 26941189349391)) (node (lf 8486466154191170060422) (lf 9371846795140289593372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778593321) (lf 10738393120) (lf 6778593321) (lf 6778593321))) (node (node (lf 10268893333) (lf 3260741) (lf 8191345257408394657840) (lf 10268893333)) (node (lf 103915996881045) (lf 900827140743299136) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040714439) (lf 95663954444328) (lf 16040714439) (lf 16040714439)) (node (lf 140203773255855) (lf 130853897093162) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 34636696870927) (lf 3391859) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 16106913803) (lf 1548349) (lf 1548349)) (node (lf 136353804878024) (lf 1116987273641721900) (lf 136353804878024) (lf 136353804878024)) (node (lf 974935) (lf 90170288537626) (lf 974935) (lf 974935)))) (node (node (node (lf 4630814725) (lf 70927023841377) (lf 122060555403356) (lf 4630814725)) (node (lf 1026919682161262724) (lf 878300893987373086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96718788228420168508112928) (lf 131951864643612) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 12987084341976450596896) (lf 1080989268317077576) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 46731190542357) (lf 3440927) (lf 8707655924293503942688) (lf 46731190542357)) (node (lf 855780697969049742) (lf 107214061436974) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 876623) (lf 1080989265364287516) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 13288529990) (lf 16040960235) (lf 16040960235))) (node (node (lf 85231410240267290920763402) (lf 3244369) (lf 8781650087062056714310) (lf 85231410240267290920763402)) (node (lf 1515687) (lf 1135014321366990912) (lf 1515687) (lf 1515687)) (node (lf 131955422757064) (lf 1135023662652096552) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419117745) (lf 135805524607044) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 122608365592731) (lf 3441021) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311901) (lf 1135032463510175844) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967087323) (lf 8486367060699206123566) (lf 14967087323) (lf 14967087323)) (node (lf 8523833403) (lf 10737975328) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 141304358969537) (lf 8191075022739054264334) (lf 13355835527)) (node (lf 3825541157) (lf 98965375057960) (lf 3825541157) (lf 3825541157)) (node (lf 141300197630113) (lf 9297933718055750565916) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778560549) (lf 136355548954720) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3408175) (lf 990882084149346340) (lf 117110136348821)) (node (lf 4362477609) (lf 98965375418420) (lf 4362477609) (lf 4362477609)) (node (lf 1925315) (lf 774706003769131038) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 17181335680) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 33537319477275) (lf 3342685) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 963886881576763476) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262509879316) (lf 8412499018511429255212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023635) (lf 1112519965682810988) (lf 2023635) (lf 2023635))) (node (node (lf 4362346527) (lf 774702708119928856) (lf 4362346527) (lf 4362346527)) (node (lf 139100906021021) (lf 139654083887171) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057693) (lf 7084387492795500675124) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 129753378816036) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1269899) (lf 3318163) (lf 6051252713483388846100) (lf 1269899)) (node (lf 59926403964965) (lf 126453166161960) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926090784102505085681668) (lf 7822257242551085383708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 1144046262183510118) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893319) (lf 3391803) (lf 936857579513495594) (lf 10268893319)) (node (lf 1532083) (lf 900827140340645946) (lf 1532083) (lf 1532083)) (node (lf 1695823) (lf 1135039058096914462) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 1112511164086730778) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103914654638229) (lf 3441003) (lf 103914654638229) (lf 103914654638229)) (node (lf 34638710399019) (lf 117660831187030) (lf 34638710399019) (lf 34638710399019)) (node (lf 14430134471) (lf 7379562415175108132908) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 140747018862606) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677893785) (lf 1116976279800709144) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 7822284261949826400280) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690034775) (lf 1144046258828066868) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719069) (lf 114361021104176) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 286725) (lf 139104664527069) (lf 140749300564016) (lf 286725)) (node (lf 105563922088088) (lf 85771235426332) (lf 105563922088088) (lf 105563922088088)) (node (lf 8523358271) (lf 1143997876692320280) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451415) (lf 1080989267377553466) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 113811198828687) (lf 3547567) (lf 6493992585651732906004) (lf 113811198828687)) (node (lf 59927477723173) (lf 136352529055784) (lf 59927477723173) (lf 59927477723173)) (node (lf 56630687899719) (lf 9371783744745506291740) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 12013649934) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14429642887) (lf 3326269) (lf 891809487940780080) (lf 14429642887)) (node (lf 33538661720085) (lf 102263910301754) (lf 33538661720085) (lf 33538661720085)) (node (lf 6375989319) (lf 1026915279751708712) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 1112511164489383968) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 990879889489084564) (lf 3309933) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 67623924883483) (lf 131955758227542) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798001593970114710) (lf 9150449846254446313516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 96766955749396) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597575) (lf 141304358887647) (lf 114362497499206) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 1035913685531148316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 9297870667660967264284) (lf 1581121) (lf 1581121)) (node (lf 70925010329693) (lf 9298185939426093072448) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 82814444134824463330082835) (lf 3408153) (lf 891797393312661530) (lf 82814444134824463330082835)) (node (lf 61027123585067) (lf 131954482970668) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436416071) (lf 9298113862040845713436) (lf 5436416071) (lf 5436416071)) (node (lf 1925227) (lf 2023466) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349909) (lf 3227975) (lf 1153024867290349628) (lf 101715631349909)) (node (lf 9002857885867424759972) (lf 105562445185088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8781650092566125265038) (lf 1144009971319816232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 936847140595564592) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521357615247) (lf 3375481) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 138547794247776) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 9150611975841031946284) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 108861986488346) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1543626759) (lf 70926889590881) (lf 130856782774366) (lf 1543626759)) (node (lf 6912548903) (lf 963857191004717086) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 6641602571436743295004) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772459235) (lf 1026937269984690260) (lf 15772459235) (lf 15772459235))) (node (node (lf 83418980840616371656237074) (lf 3326245) (lf 1062937480237973536) (lf 83418980840616371656237074)) (node (lf 1071961176664227982) (lf 1116999921649516590) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 99740291233317385855844362) (lf 9150620974244193681436) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1941613) (lf 16577593424) (lf 1941613) (lf 1941613))) (node (node (lf 102815008792731) (lf 3391829) (lf 9445732879214366670928) (lf 102815008792731)) (node (lf 1466519) (lf 109964249792584) (lf 1466519) (lf 1466519)) (node (lf 14430150867) (lf 1035953265466703912) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731607728) (lf 1062958375723958342) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 8191210140627843104918) (lf 3441023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95507501207548606221221916) (lf 1117019160754192486) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846151899) (lf 1026916379263762478) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 129753110380576) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10201645188) (lf 141303956250817) (lf 792711602964348942) (lf 10201645188)) (node (lf 58827831861283) (lf 107215269134376) (lf 58827831861283) (lf 58827831861283)) (node (lf 9445602264933327044768) (lf 8412499009715336232988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134156258156770) (lf 1144052852273938528) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 891802890871013412) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 1035935128759353396) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679437) (lf 9297996769550045495326) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 98415820701710) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 33537319477269) (lf 3318163) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825541145) (lf 1035944471856726100) (lf 3825541145) (lf 3825541145)) (node (lf 16443482325) (lf 6862999537914772619308) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 90169483231246) (lf 1859795) (lf 1859795))) (node (node (lf 53328528777241) (lf 878307490654584856) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 1144050657881211000) (lf 139101174472877) (lf 139101174472877)) (node (lf 105181121517887267174711324) (lf 1080969475765305396) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 68726792364093) (lf 557098) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 286739) (lf 9445872513900345131228) (lf 120958896275516) (lf 286739)) (node (lf 6644129827) (lf 878297595318222876) (lf 6644129827) (lf 6644129827)) (node (lf 8523341871) (lf 9371981900930087698456) (lf 8523341871) (lf 8523341871)) (node (lf 105784551419033653416149022) (lf 9298194943326812946490) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 927837191354310794) (lf 3244303) (lf 846758097832984596) (lf 927837191354310794)) (node (lf 130304812884133) (lf 139651063988264) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217821735768159698950) (lf 1080969474154692636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040457) (lf 12013699092) (lf 6913040457) (lf 6913040457))) (node (node (lf 10330428900450345598996) (lf 3440961) (lf 1071953475719954480) (lf 10330428900450345598996)) (node (lf 93091568025198314593337380) (lf 131954483085370) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989263) (lf 1144008871808172072) (lf 6375989263) (lf 6375989263)) (node (lf 132507192090799) (lf 936847139790258212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302559) (lf 3244399) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 1135024766928781398) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711868617) (lf 954857685445673004) (lf 16711868617) (lf 16711868617)) (node (lf 16443547861) (lf 114359142055956) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 9445881521099734106334) (lf 130855172161606) (lf 1335443)) (node (lf 99517413499013) (lf 1116999920441557020) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567457) (lf 837755296490520604) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010329633) (lf 1144046259633373248) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 10403111059) (lf 3162395) (lf 846764694902751264) (lf 10403111059)) (node (lf 97318524477583) (lf 1144008872681259052) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646791) (lf 1026906483659112476) (lf 1646791) (lf 1646791)) (node (lf 7315742763) (lf 16577429564) (lf 7315742763) (lf 7315742763))) (node (node (lf 12416393365) (lf 3195211) (lf 999913472794427460) (lf 12416393365)) (node (lf 516153) (lf 1035933476740448320) (lf 516153) (lf 516153)) (node (lf 12396644407632502292552) (lf 1135009369000722472) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507192107185) (lf 1062947930162167856) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122606352326807) (lf 3473785) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 1035953271707844708) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869851) (lf 9150620983040286703660) (lf 6241869851) (lf 6241869851)) (node (lf 16712114361) (lf 129752707727386) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4765048839) (lf 14167680482238421270592) (lf 140753461313646) (lf 4765048839)) (node (lf 11745419399) (lf 131954482855966) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728441) (lf 7822194192156302082076) (lf 141300197728441) (lf 141300197728441)) (node (lf 8634112179769926238370) (lf 9298194957620464107604) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 99516071190675) (lf 3162411) (lf 8191291205416773091360) (lf 99516071190675)) (node (lf 3288719405) (lf 837768496066019380) (lf 3288719405) (lf 3288719405)) (node (lf 1925325) (lf 1144046257217454108) (lf 1925325) (lf 1925325)) (node (lf 13429720636300764741676) (lf 16577708126) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6862900449933387776138) (lf 3490135) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1368215) (lf 131954818244680) (lf 1368215) (lf 1368215)) (node (lf 8043744303020015894674) (lf 1144039658134208552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 1112518864292118608) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 3277185) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 1144040758518464614) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224371956933029675162) (lf 9371972905825460846638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 96768029491236) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13423018118) (lf 1157564758855909568) (lf 8191147080333092323342) (lf 13423018118)) (node (lf 90068884532266470469812234) (lf 116561319460904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 680003) (lf 9371729701549977747484) (lf 680003) (lf 680003)) (node (lf 1099008066820260004) (lf 1135039062794535012) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5838675991) (lf 3522869) (lf 8117459195324550135844) (lf 5838675991)) (node (lf 131954281685166) (lf 1116999922052169780) (lf 131954281685166) (lf 131954281685166)) (node (lf 6241755205) (lf 900806793335734302) (lf 6241755205) (lf 6241755205)) (node (lf 130307497500845) (lf 806234503185203220) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020239958036) (lf 3514795) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12416622745) (lf 1117009265149542484) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 8486313016404165951532) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 9530015758) (lf 8389599349) (lf 8389599349))) (node (node (lf 4362346521) (lf 83572212629528) (lf 4362346521) (lf 4362346521)) (node (lf 139100905971869) (lf 7084252369413516525592) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135028616763703500) (lf 131953475715124) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224768237) (lf 14898937898) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 140750105870396) (lf 1106053)) (node (lf 1351717) (lf 900805696709787676) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 711654505716105244) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 1144046259230720058) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5436219407) (lf 3408145) (lf 846758098370002964) (lf 5436219407)) (node (lf 129754989961380) (lf 878307491996762156) (lf 129754989961380) (lf 129754989961380)) (node (lf 8486466157489772093634) (lf 1080973872201269276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912811049) (lf 16577151002) (lf 6912811049) (lf 6912811049))) (node (node (lf 1261038684137005078) (lf 3178821) (lf 8117504237917893689392) (lf 1261038684137005078)) (node (lf 103916265447573) (lf 1144016569262653498) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040730831) (lf 900815587817930792) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735727) (lf 135803645329450) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 34636831121423) (lf 3342703) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 125357412614240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14295834777) (lf 1026915279752134700) (lf 14295834777) (lf 14295834777)) (node (lf 991351) (lf 130851816718356) (lf 991351) (lf 991351)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 129756331606096) (lf 1089541)) (node (lf 810742502000967812) (lf 86870747054110) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 96718788228421268288241696) (lf 85768349745180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010214945) (lf 1135017065582428232) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 29138736029715) (lf 3293467) (lf 7674638256163890004000) (lf 29138736029715)) (node (lf 131403519221903) (lf 954858787842981934) (lf 131403519221903) (lf 131403519221903)) (node (lf 876621) (lf 1134992876326617116) (lf 876621) (lf 876621)) (node (lf 7181459499) (lf 2023492) (lf 7181459499) (lf 7181459499))) (node (node (lf 1515673) (lf 3342667) (lf 8191291226307494019142) (lf 1515673)) (node (lf 93696104730989123072213014) (lf 1116998270033264704) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1080978823360118984) (lf 131954817695784) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347153) (lf 135802974158916) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 87421577519247) (lf 3219847) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311925) (lf 1117018061242564708) (lf 68723839311925) (lf 68723839311925)) (node (lf 6107586587) (lf 1080966176827719726) (lf 6107586587) (lf 6107586587)) (node (lf 8523849851) (lf 10737762336) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1630343) (lf 141304359002353) (lf 9445426598155821203470) (lf 1630343)) (node (lf 2751782949) (lf 1144021518340046878) (lf 2751782949) (lf 2751782949)) (node (lf 106115288670369) (lf 8486276978811053899804) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693637) (lf 1135032458745249888) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525703317) (lf 3309867) (lf 9445723845626832846880) (lf 117108525703317)) (node (lf 35737416605737) (lf 954870335466537012) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925327) (lf 783713199668396062) (lf 1925327) (lf 1925327)) (node (lf 139104396091627) (lf 16577822828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 8043618172539877081226) (lf 3195229) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 1144024265844047944) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 138554572242984) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 1112518865231642718) (lf 2007251) (lf 2007251))) (node (node (lf 2214846489) (lf 711652313336627224) (lf 2214846489) (lf 2214846489)) (node (lf 139100906021045) (lf 138554572365948) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605909) (lf 1135039059170656302) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889607261) (lf 114360215797796) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 221195) (lf 3227907) (lf 9445723835731228196878) (lf 221195)) (node (lf 33538393350187) (lf 13087014952) (lf 33538393350187) (lf 33538393350187)) (node (lf 1859779) (lf 1080962877084827676) (lf 1859779) (lf 1859779)) (node (lf 7449927751) (lf 9372081021903331885156) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517438318590189256710) (lf 3506487) (lf 891816085010481194) (lf 84023517438318590189256710)) (node (lf 417827) (lf 1144013269854871604) (lf 417827) (lf 417827)) (node (lf 15906513101) (lf 1116979577060327454) (lf 15906513101) (lf 15906513101)) (node (lf 8855504637150434525356) (lf 98416223354900) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 103914386186389) (lf 3211625) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622809) (lf 1144030862913814612) (lf 16711622809) (lf 16711622809)) (node (lf 12618104419007622332438) (lf 8486340038001930223660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 122055320911886) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357631641) (lf 1035911486507892760) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697948) (lf 1080958478769815576) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298154428528259072156) (lf 1080990366486544436) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180221) (lf 103365904662576) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634747998) (lf 14898937924) (lf 1597573)) (node (lf 55528894341157) (lf 85771235885084) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 7895918118056491204636) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530023070) (lf 1116998268757999680) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1204243) (lf 3227925) (lf 8707854076080038838292) (lf 1204243)) (node (lf 61026184060971) (lf 107213927219244) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486466157489704943750) (lf 954848889352650780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8120770601) (lf 16577200160) (lf 8120770601) (lf 8120770601))) (node (node (lf 10805780631) (lf 3293509) (lf 8781641067768174051376) (lf 10805780631)) (node (lf 134702859460773) (lf 954868683447631936) (lf 134702859460773) (lf 134702859460773)) (node (lf 13893165199) (lf 1026916379263352872) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017742) (lf 140749501890602) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 52228882915343) (lf 3424627) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026805) (lf 16107266144) (lf 35738222026805) (lf 35738222026805)) (node (lf 117661972889752) (lf 1135001672419639340) (lf 117661972889752) (lf 117661972889752)) (node (lf 2040055) (lf 10335109146) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1220741) (lf 70927023841345) (lf 129757136912476) (lf 1220741)) (node (lf 8412526040113556504708) (lf 864777999202385950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 1116978477548240924) (lf 106115691421873) (lf 106115691421873)) (node (lf 12987084341976316379168) (lf 9150611991234194735176) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 46732801155093) (lf 3178789) (lf 8781442900588476366880) (lf 46732801155093)) (node (lf 1071961176731410598) (lf 1026916381881040942) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 647179) (lf 9150611967044938924060) (lf 647179) (lf 647179)) (node (lf 15906726115) (lf 16577511494) (lf 15906726115) (lf 15906726115))) (node (node (lf 85232590831888008332066826) (lf 3260753) (lf 8191345275000580702288) (lf 85232590831888008332066826)) (node (lf 1515671) (lf 1144019867797536832) (lf 1515671) (lf 1515671)) (node (lf 5839167571) (lf 125351037239336) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837136) (lf 135805658841156) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 122606218043535) (lf 3539325) (lf 122606218043535) (lf 122606218043535)) (node (lf 33538661785629) (lf 1144039659006836836) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853203) (lf 1080969475362652206) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 108862389141536) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355901063) (lf 141304358904001) (lf 8707583856803861233678) (lf 13355901063)) (node (lf 10920724719606218145828) (lf 107214463729704) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7121298999747529801888) (lf 9371720694350722990108) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 59930162274341) (lf 138554572243040) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6641530511650192507012) (lf 3440943) (lf 1153011673150603300) (lf 6641530511650192507012)) (node (lf 11215908654132681343016) (lf 107214464090164) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1925339) (lf 8412490003615593103390) (lf 1925339) (lf 1925339)) (node (lf 139104396091621) (lf 17180917879) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51129505521691) (lf 3162463) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 116557561462868) (lf 8120639541) (lf 8120639541)) (node (lf 12544308434414017740820) (lf 8486285994806401679404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023603) (lf 1153051258992459884) (lf 2023603) (lf 2023603))) (node (node (lf 6509830175) (lf 878296495538143256) (lf 6509830175) (lf 6509830175)) (node (lf 106115557138605) (lf 139654084452478) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725718556701) (lf 8412553066105004310580) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 130852890460196) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1171471) (lf 3326211) (lf 6493974571253223391252) (lf 1171471)) (node (lf 59927477723179) (lf 126456924258344) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 837755299040804892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 1135043461646352504) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10671546515) (lf 3440955) (lf 999907975236206634) (lf 10671546515)) (node (lf 1466531) (lf 954865384912748602) (lf 1466531) (lf 1466531)) (node (lf 5436465223) (lf 783720896249823272) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 98417028448288) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682645) (lf 3178861) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064422427) (lf 1026938372113596502) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430134423) (lf 864785692898099244) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 84672327663636) (lf 7852433461) (lf 7852433461))) (node (node (lf 864779649745649816) (lf 1134990678310223896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1564735) (lf 8412616101106624823320) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1080969476167958586) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719037) (lf 120958090969136) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p41326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7c59389e50a7e1dfc05f80ef022a229445388891102252c4a3915b0c4e1572455ca610b2a0ddc3d78375067e0cf419d83390af20d6c18182f306661e7c03e802b003229c411e84af0d0e1d841cd88ab163e2794595877f017e03bc10e81150626297652188a6915700a400c830301ca0d6c2b784e109b201f403d8a5d01de29f45348619039a2a144228b770efe02fc4554a8589c215bc26c861916be2e545d58a49017e0874305908c94fb2e7c1ad82f303e6045c5b58bb3114e1dfc05f821d1102239c1894a7180560064322866d0cce08dc37686e317ae477c5994a6d8c8a1a1a534c7110d11296e4868a439376239a4f6c7cb1065277619f833b00fa01ec0e781d90386290a4ecc247048a2d9c55b91f916d5190644488f1066d0cce3cf89d90f66190419a833306e20ddc1ba8357067615e453485950b1e2d6c56c8b2313da2dec3bf80bf14b6212c42281f3073e2e345c28b9106221efc473883111021c5c48689dc94d31e7c4ec87b314c30ddc8ea48cb935a232a523cb7310962c7a4ffcaf110962b4a4ecc019004227642c7859300d927a6501883d13fd27860158021106220cc38b87110b06478a4ecc7830f021d4c3cf857916fe2e345bd884b107a2c8c5c28b9108321a444188711170519063cf857906760d5c1ba837713b219042c58b2313da296c5bd8401073e212c42281f3170a2e345c881170f7e22a441888830e2e243c4eec9dd157519062bc89d906ee0dd41ab833b06721e7c03e864113d22c7c5af884b108a07cc5b58b7316ee045c3df88a9073620c44418aff0e2e243c200839f156e2776168843293b30dc41bb837506ae0cec19c879f00fa27845698add109621140f98ae915e22bd408b87bf114a0e6c4188889159e1c5c38888f105ea10045598ae5048a19c63cd83368c8300641bb837500421dfc320879b14c202fc33882f306ae0cfc19d807d00f62c8c52d839f0622239c44088a70226073c0ec81c3148d19061ba833d067615e403d89d913ba2c8c52d8641048a2aec1638713170928de33686670dc608da4ecc9d906ee28da455c2f3108a07cc58b8113073e22ac188888511d929861bb837506761e7c4f289f714bb27bc8e7884513f2280c3df87111061276612389d90c82277452dc33b067201f4581839b0f961f145c8883f171928de01080190ce22e0a4eec3770042006433849d986ee0dd40108019164619c62c7806c8c831dfc17983770f5e0dd41ab8401073e0cdc478888911ca0c4418780bf042e086410e89dd13e6473c37686708af301f4542879f150229d43208a6523a221143c08a8d0f661efc19c833b06ae0ddc1b8883310620e6c4ec8a5d0bf61c5c3888a6103e60bcc52d8a7d08021e6c124857914e2162c30b8a6d146e02fc0768113066e45b445245798f3603bc19b88f7110a253c8ad857914da121c2ca8a688c8329d4540879f00fa00ac01083750f661d4c3ac876d0f061e043c2878714f22a245368a5d107a0bcc5468419106620c41cd85fb0e2e1c445308a7d04aa1eec3cd864106aa03ac2c18a710a7e45d48ad51f984a21c4c34451f7915226b448751f58f021eca8f9c4190f7e47c68cd8832a3df1d941aa51ed805200842c181af021147ae3df876aa337138426c807d00f600b401580210032186c8cd81fb038547a63c8832aa3cf04cc03651e58386186a8f1c25506a947867c0815f1f21477e4258b9ea3bb221445551db8c2e07328eccba309c2136459b919d10961e845f087bf105e20c4212861aa3af0bf43d087cb0ed54756010801900d92a46548821b04322b82548caa1043a2a428e9c2fb064d0cae17d832aa3a32a24532884b14e9473e4f789ff109627928e6c0210032472e096806ca3933f3c8e3cfe3238b09f480151c384c247063dd838985ea0e228dfc0210032019a8dec9c312950b0e3df883085830b041a482c2a37704a40bf8208a373084412a48a1932622828dbc5c302a1206617e83950eb60d52192c2fb0649205640c8753102946d617e87c5073134a61b2835f1a5146ce17e8392a3631e2c40b51af880610ec19b916d121519ae3d1824d0c9a1a12234c66b0eaa19c2232c4690676119273fce2b1cfe20fc74051ad815605428d5c78f0ccd46a66bf88431b41469e22c844706a946962c0849892f7247c351887d90fa25ea8d1c9832343269448d519f8692118224dc473093546765f28ba3108a2cda8cdc0fb01f2186c2708034a33301ec046519780f209aa8cac9b5119d464e27886570d9d46461b68462a31f264c4ad518d88d6197c23f518b88d613c432f803d08fd235e43e88d6a3131af42725187824a037a8c2c73b0a71460e01e846b08fe08948c0c91f118b259c462517f8b8a1daa468c9b711a145868b088d0a2fb146429b517b8b9213928bcc6b5053e09aa8bbc03d04b6197411151758e9e25348b9c9bb1339248e4da8922a2e3009400e806aa2df1abc367516d938623c28b5c4f70e5a45a628b8536911726d44455167823e0d528b2c9b5115d458e4589161936e2232461c9a5118514f628c808c8a7714ec264853ca2bf0cc419a8436a2bb17643bc87ea92db25bc4b6515b8a7e15d28acc5210e4d455e20f839aa2ab107c3e58396a2a714940485151880a078421d4e799cf21a446aa514f86b20bcc10f83b3061d36e620084031b7145361ac839f0869) (ReplayFast.packedGroup 6 0xd2c0e44acf866628b43388aed159e3e0256cc6970d3a2f4c5e38bb7146f191451b4acf89b200b401080c101762dbc4fe858d0b2e12645a88ab79f7e12947de4885866601f458d8885030e28b45598ba3156e2b167e18abb82c63e6a55bc07d0c6a2b62559c07d1575221644291cc94fb1e848f94885816a221458d8579066619c4576835b05e601f401480190b2e16244fe80df17120624077839d14fa0fa45f0877b06222a1658b88e694fb16245424885963615e4199867114fa2f4c576835b16de1dfc55980b505e601f4014801901ce06241ce831111ca222446d888517c20fa459b83f115520b5c1ee8b11080203942c891d90dfe467455b8bc7048e1c5c562826105592ace03e8187145a03045678ab2956f01f4014801901ca039c2c8818907d24764388919c910b2bb45b7877f05e601f40148019156e061c0c480b501ca0e742c8831117462e2447685d90a7e22144a4855c94fb0ccc3388b1b00fa29f45f08ab7239a061a55bcb6f15da00a400c8a2d01ce03042ef8ab2946f00ac00c8a3694fb15e41998b51156e1e2453e4b1b826646fa57ac7890dbe199c3b0880e956f1a745db4a8597462cdc8ce91d910962f4c3888be1178e1efc3c5880f0dbe1a445db4a47948e239c44088a7023129862128a60948f0e741ad82f3061a0c4410c877b15522f841f382088ce30ccc03e8ab7145a2bd4338818b07de0f845f08b3710962e8a338caf506662adc516867105f61384268802b00322a140c085ef0f1a0ca4196836d233a2f4c3df8a4710212c5e44088a702292c1e8618b03a14a0dfc8594af586662adc57a8a2c95ff1e344094af581aa46fa489c88712252bc609680e0956f056433884e109a217c455b4ae59f1e2b767c080951ec12b660ad8faa956701f45594ab7866619c45b7802100322adc569c13300cd2ade55b8acf8bb62e8a55dd1e11efd2ade7e181eb17452ace8f0907a952312840354a8589c2134403e8187030a0fbc2f74a7d8d2e2f4c5e386df1407191433348a9935a22a24fcc413072519c63c982fb066615e45d189f917121e942c4854716a219c459b919d10962f843df876b0d2e1a745e38645176d19c62bc833313f22e242c689fd06ce1e945e98ba30f260bec1b689ff17c220f45f2841913c21f2c5888a6114a203b40ed8117114a22244788671106a1c4438b8bc7158a1e6c50146718f962c445308a5108160bd43b087a50b02160c415868306aa2f1c121867094c301f403d810523b527fe1b6879305f600ac00c8a6093f30ccc5e98ba305f6138426c807d0ade27e41a6875b0f420e6c30c8be5233a2c4441e860117c23c6477e83e306fe3cca4fcc33317461e4c17d8579005600644fc836d13fe2f9441e8be114c30f8c19383290ad22054523c6df0dce08ea4ffc9ff237d280e17a836706da0bec1228409066e23c447988891102229447e8a0308c60ca40e780b50225280e204839d07c60f7c5f091c3155127fe20c856f0b2e466c5a888350e221a5c5e349f98ade2e8c17d8b37233a4764425871117c22f1c4fc89fd0b2e1a5c5a849f98e2e2b142018711178e091c3df83610f3a2e8c03e80ef03e6045c452888911e2455c19b82f516210cce0108019066627662ca88ab8b3201b2199c9e911560ccc2b7879f0af2138426c807d00f62b744fc87830f660cec19f837515a627fc4228ae915ea1b7c3df880f102220cc4ec91e493f327a456e856f005a00a4270854f0f3e138c0158ae113f21ecc19c833b06ea2b4c4ff884515d22bd43df876b10621c4432749f98f3e1d4c3c089ff15e220f45748af5083220c4388869115c927de3cf878314da0cf43d949e98f3e1e1c1b887b2915700ac18180190f3e22ac3d98783047a1e143c0876d0ea615e41998a4714c227a45b98b63107a2dac5bb841910621c443488b6693d315e4199879f11561ecc3b687830f021e140158303003208f45308a4709a213842f787590ea60d6c2b78029004227a45dd883d17662efc20c883110661c4438b919b04aa03944f98355140647b454882e708cd27a626884e10bde15bc3cf869d13d2166c5a9883d16ae10648f849e9843a0d6c18180290032039450189e9083220c44fc86910e2227da501c2f30f3a03bc05f83132116239431388891405298626884e10bde00641ad830305e61e740148b5f172a2e9c29f821d0d3a2d142cd80e513de02fc189908b211223943eb86531335291e1ad82f314c2291c5af8b95174e08741db830f11ce2204453869d168a166c8e780ef017e0452523ca6106b6212c5238bbb043a29f48e7859b0d3a2d4a53ec2f301de02fc0f9831314e329740894a699376229a530c4d109c217bc00c830300522c7c5938b2b167608742ec90eb08f22c6c2cd80e5239e02fc845499b9112266c3a74a039296456a4eed1bd1149276627084d113b922ae199856f005a00a42708a610b2a153c1bb87af06ea0cfc19d83390af20d6c3cf84e309b2134403e807b00560084455849f14d227648e789ef108a27e450187bf0ed620cc327861b0dbe070c407881113bb06042f849d986760ce41ad82f30f3a01f40778a7116be27644ee8a47108a045c5bb88a50f7e22241cd88f115fe100419b4a7181de0bcc3ce807d0a7e1dfc05f8115114a229c44488811296239c4a3915b062215741ce839f0c4e46cc5834a698f3a)) (q (ReplayFast.packedGroup 6 0x2f9603d908f214a140427e809920f243248608be512fe01444da808d119e42c2894c15d1f4d255e4db8956a1ef12fc25e829b21ee3fa2880c985231e1792858c4bf097a0a6c85890f786fe09b2865c5bd0c3d42ce2de8bdaa14b428c894827921ed428e14282772201423e2828f71211b13f483d507d80fa02ac8db507b80f601440455079897a12cc86590c1050a1b42311c7a50f42188a799c4cd09923c663d287a10c313bf61a287690d0925ee4bd847e9deb06041044be98ace1ebc2d04be5836606ec85148b5932622d25f0c7330e492f6e413861e97af1fcc3ff876a979f0a241744bcb8892116c1aa4bc7899613445d5c30105fe00d25d3c8710e2e21aa4c3c1ad03620d52310c967130d187631084d50c391c5626b84df0c351c3638a870d09c927b63d0841f13d920ce3d0883297470bec06a836f06510e4e03e82fd07250c5e18b812b01bd2d9e5b38bd2973f19748c14b99867e0cec0e64937926e131a593c91912750e4e20e839296372c6c5934b9180422b4a5c6c2bd04a21c7a59fc5510bdd2c9e4f78fb8962f26dc4c04a4980fa01ec58b4a3f94b60c424f7ca7d167d279603e807b082e04140e149d793ae2c9c52489ee93af28fc4eb89e4947f07cc51f4b898ad206125c2c41910be119a5b9c01900422dbe1b9806687170bd41c54b6b80fa01ec5adc33f0676070a5a2c90b1383270c4e04b3f80f63dac04a8ffc967716d40cf813e96670d2c2334b2f911a24664db8918963f03bc8d74b1788420af41a781c29623257c4da893891d326b44744aed817e0c4247dc9c311f5275e0f089d6949307640f98a48958b01f41eb91b4956724342194a8d8052006409480e094e302ec538831095131e7c8fa4a7d89b2134453ac4b10a692996099820294c315843b549ff8266119a4f0c7631025252e2118722910b1e244424883825a0392440cb9f10822f6a3d9c79f0f650c9e06d85f083ab2dac4a5411d83aa0c9c4268841163604748df888113c2220c54686950d362f3c5df86450f121b7c333488386e6106444183e908c527865408bdb16e6164453e488386e6138426887a114fa10643df858d14c220c423389e10be21cbc407488191062ccc53287bf163d0c9e08e81d50056006453a8a89173e0c9c34a869b17322e5432287890dbe19a411b83e7167d0c9e0ea91bf023a2c6c53a8a8915662e7c1b984e109a200ac00c82fb0f1a2ddc4ff83e301aa119419385f111022dbc11d4ab394fa164434f8b449513075453a811d11061efc5448b9e955f100c2194a898f421a5434d8b99162e2e52518c78d0655220e5448b2e910309cc5578b3a8af305840b68faa823b46fc09991bf1106075408e8579025a0cca2bcca1f108e28c2199cac51565047644181d50af22c4420c91bf06e62bb4440807d00f607f40c4818707c204740e1833313c31e8427084d90ea61d6441989e10c35220e0ea8579162210648df837309c213442fa85ef0ace07f4441846291df107c5ad4887910e23ba188c2f306212e0e3d087bf105d2dee7df8fbd09463f02562c07d158a01f40ad81691f552dde17d83e306da1e341944b738d3e2d3a536c7a314d92dbe36f881496d7270c4d34b6797ae21245994b5fa3ee044a466c99911992d6e03e8b5785fa1f2c1cd4b539f6e3fb40af8f9e96a30db42304b3f85ce0a54015801905ce1b8c11e829096772c445d58a89173e0f9c59bc6e710292cbe59f884d17552c8e48789ab935a26aa58fc7a10d2a1a6c5978b2b162f1c443228685069220c2588cb11175620ec5d34b11908e21045f44aed973e211c5eb4ad98f12204a557c84117b60b9c5574a3f83b628fa554d1dd13610cb617d832c951321044218b2694a31c5c1604a3780fa27e617e89f893fb1efc40849af919a26644d748f185f60db419448e78dce0a52444c6e30479221636f88109107138426885f50af222041f08332910329d44238a888ce3290c4d445798af22e9c4248b268af3211c4268b3a86671a5434d8333108e2e545cf8a3717310cce5eb8bbb146e2f2a0eac07d005600642bc83330ce22bb4179835b110a17440ea888911022e8c47385690bda06145f0839d0ef6212c59b83e507a22aa411b8b1104321eec18788e9110626f43f686c70d9211a45db48e7974627f457684e109a201f4015802900322dbc07285ef017e06141f483f1166e2aa411b81f3043241f2440c88511020ccc338857909c213442f785670b2e2b645a848818af20ccc3388aed110a0754444835b05e601f403d85ed17462dbc3bf88f1073a0fa41ee83f1166e46745888aa90802086416b830f11ce2204486843303c22944567c0fb148f10940e148f1866601f40ea85790ce22bb44428889025a0612444c35b05e601f40e78181174646fc0fb81fd14a22cdc425840505ba2f842f691b516de2c443bf839f0866243444088e7061e085c10c88888c7322b431c888712e1222610e8aa9176e1bb414b41d5910a15e4199867115da0d6c27084d1145a2b3c0ea81cf0be217d42b38b1713fa02ec5238aed01760d6c179807d236a2c441d48ef5211e41e456c838516a216245c480ef022622944538889110223c4473833704ae0c3258bc8850ce22b3c09981d4959f00a400c81e78ad2039a0eac333145a01f403d8acf1746079c0ea81ed13fa294459b81c981f6105c0e141c5838a) (q (ReplayFast.packedGroup 6 0x236e4e188da8c87259c321495392ce27422a2c9930a8925164c989ce81ef269407b4877934a21da49ac9a512f1249e4d28926914726d44514873936a21ca499c9b5131524c64da895e8e9f268c3a7492f93421d3a496c99f0e9d1aee4be86ba8c8725cc32145bb92a616ea2a2c9450a89131e49984c691ef24c426348f5925e131a479c935098d228e49684c6866f23dc19b489d91ea0cda44dc8f3066d03de45180f6814f227405348799136029a00ac879002921d643a801490ff21fc00a487b90f6005243bc877002921ce4398014a40301f403d81c4a36f13c490042c38f420b0a8a9c07d236d34a61b48d2882a701f40a9414f80fa053a0aac07d02a9055e03e8156893f11cc24f449788e6125a044c07b0111453e03d9152812301ec048482f8f4220ba1cdc2fd07350e6617e8398906f1e8441b48318f4220c20a8c07d02a1153e23a854e906b1e8441a40b3860202ca194c2fb06511a1e3d186868d171e8c34546838f461a0a77ec77d229d1a163d186848d131e8c344449d88e6127224cc4730931193e23b864e842b0bfc10a408b80f6022a29ec07b0a79161e3d28586811b1494046475f8ebe3bf2917c51920f5047641c811ca45b04c4104522b8e0e48a630892279322258e4c98962a44b015c092803f244712bc034412786aa049c18c80dea443147427251458b82451290fc1252201487626484d50be1486e15791b8a43301ec0d391b7040a008c057844508ae022490bc2af06a926564b38994a42b2074383521382660822901c1252405484622b920aa41f010c11d520b80a6482a906c445056a0bba905c05506a9480e90180e0a4131aa438352078cee1a82902c5210b7a186a901c02300cd480623f8071a3461b3a037c06f002e01c28ffc4f50a7145ce3f385e484830cdc3a7917311e508e6120801d0471023603d805b057202328fec789102d47ee1b6837301bd47e60db8354a28b16fc3b54be597ca141c2849144897312e47e051f591ae22da47cc337122a23e28b6c86d22da21ba458c9b7116112fe03d85c9037612fa8f9cfbb1f46057c807512788ea1392891d1230fbe449a8f8c2791fc9455617e9154a3db2ca45a188411671256e4ad8993123912fe25f8150a3cb40f40b28faca3c71f2441951cf8fce1b42467d1cf119d4526072818aa2030144868c03f00cd267641482bb0e4912f625e815d02d63eaa25ecfc302ca3e6a25dc4bd097612cc3f3899ca11b18d42f2439785fa0e5a675c2771fe12e265c485ee872b15a42f7426b85fa0e52041c0830a1613fc1358f72983304cc103426b84d6020c28384ff211a06cc81a49cd840a08041b98460933b4404368426b810613fc135900c930326743a7491b81f610840e148e38aa2220a457c0250475213e0128236897f008c045426b8106141c27f90350106142c27f8f73010613fc81b808309fe09ac7e084bd09660a14427818f037640cc3f384be909f020c13582c909fe14247e0903909fa023c14a82bb050a238c21588af031217245ed884e91c705ac81948af98963064629845f03b60dcc5f644b982ba3ea2135c0830972142c27f91e31ee613fc2de826b206e213e27f84bd09660a14427818f037640ec3f084bf8da225fc4da88af097d213e142842b0592119428484ff09fa12f4259808f0c3e206c47187e10da226044db89cd109e246c0ef871719d5238e23288e3229109ae164846521a2434c142842d0e9209aa25cc08309fe12e481b51e38a0e13fc81a44bf897e12ec7d4815d028247861bf8fea9237142427f90388973020c28584ff1ee6141c27f9035050a142427f84fd097e12f425d84b909663f0481c901b2166063c0dd8fa902ba129432b919312fe260c4da89a5115e246c09f800508fd477e2f1913792ae24ea864c981136e24ea041d00b0106432489b51db90da21a41ba845e913f269444f51d9935625aa864d0c909fa475627a8a74a3a322bc8e7c9b5122d47362c4861aa38701448cc513d8b7a17d2361c6c50d861daa89cc1b317b5023e03d808ea26f40b43f39028a193432489c90270a0a44dc7b85139a04e1404815513789fa06cc83d50c9a04e02647df50a3847a0c641aa4be594d244e4286913694d3140c280913c928f29a44a348e38e2e09ae14a8d848107402c5f284fd204e29d45f290c9214609ac8138f71205a143c81584b3097a1b444c089b711c614448178ebf1d76020c27e84cd238640c421682df0962096c7ea8041233601ac029805506aa06d48ce51c38e6246be258853aa35b00c4272519d905a187a8cdc041026201c28bac8270e4945b63c08816a2af1f141ca512989ca43de23b876aa19309ac7df80931ee14306258806aa1630dcc22f50a58c4e1792135d00b00f62f9425e84b3214609ac84681a7204e40b47d386d112fe26d446790f700a214f2847c31901c924168ca897e84d7428c03d84fd214a25fc4da88cf00a2022c8cc842104d6423c815850d120a3e9c0db8fbf02ce3aec75f902f1f1a0ae401f90c100cd24160ae90b084d713f402891990536428c8528985132624144bf89b5119e0b2425f84bd1f7e10ac1e582951fd20c0c135820b041a3f540208236a18304ac1aa50a5897a12cc368902ca11f01ec84781bb22523efa847c1591f7e44a40b385c9235a3e3283cc99312092f962828f71211e14045f281b32055) (ReplayFast.packedGroup 6 0x26264518938918f231c4c45337a29a1aa499b536b8b7a186243cc87911354da640085eea6cf083411153658a5e4d8e493893ca6c3148c30d535f8b5e23d293cc0a324f1463601e88cf23194d7601e865d22ee460423f51b788d646da9adc5c903954636278918ca5df4bbc2725359931a1c1299ac79126694d5e0548354a6ab46744795353a4fa050a954d2a90c1d0e5e3e28396a69b0a0c9a65351841a4c7a9a7c12d22014c7e01e931ea69b1aa499f9310a64f01dc357893711722364993534ba302088a9a4c27926054abe28492aea4e349c423f5347a42e06fe0df808aa68b008c0725343923211fa993d327027d4d0635782790d9e4cfe31088f2a67b148c045533b807a197c24153398d5e228a99bc92711ed4cd611891d2a6671abc47a53318d7a1cac997c8270e3d4cb63578279232d4cae25789a2a64713bc991847ca653015c23984af13014c9e0079196a64b13bc2ac92912647256c97953218fbe18d42f4531fa53646048bb51b78cae46da98ec8cf08fd4c6e3079319926225523e5c0a325d5107e3e5841f10614c5e20e8154a52300ec948531585524982989d18f098d224e4ca8892802b22d400a53118cbe4b52987d16525d54c361aa812b22014c2e09b812306a94c2639c86f8a60f16f427c85f10bea159c2b091298fea4b0489453058b5e4bac314916524994c0e3579192a603143445152178116485c8cc52ff8a9e1daa97ec2b905760d5297dc13706514be602890b2a5ef16f42f852178842485a97ac04113454bce3149272a5e305e40558154a5df05543e6826aa5db08b401a52eb8326423e2da813e825f04bc84752e98d6a465a973c525011547e60dc91f8a5cb252449752e3883e1f2c13552e18256482a96fc02504794b76361917aa44311cc91051cb807e472a4dac17913694b6e0308354a5b302ac578c03f0ad22bc296bc57b0a9d4b5635486cea5a71af48bdc07d22f50e161c283870481488635e9220a5a3227c45952cf804a4ae2966c0df0f260382965c1b30a4641ea964c525011a261c83d52c78ad2038a534c52514d14b16284867709114b0e36f86ed05e14b0636092bf8d7e1daa95ec0df01c21e4c8e952bb8f220cb295cc2370476199419452b78e72200437c52b58e72204a91fc6b5041a48fa959c02500cd4ac68a2876b0d821392957c6b511e94ab634c8c3ea557194423f52a991ea2582953c50924dd4a962be854ea5471664104520f805e08ea074d20f0651038e074801b01c5172e2e5876aa24f201c3fa9145224e1daa950c1a724814a7e20d896ea4ff1af4145927ea52313bc948529d8a3e466235dc9090d754a6e2529292a29b14248a652998e0a26344c788d1124e25f4005848ca52f07dc033529590021bca949c65d08fd4a462ac847ca4eb0a2c93a528f8bd616f42e0883710d94a36438886f0f7e20da945c41f0f9620da944c967114d4a1e3228684a50b132426b86f6a507022c02c8354a5031af493fc72f0ded49f645a84c6a4f701040288ad2a4f316d449b88b9027d49de2d78142a4eb010439782eb241a0bc4158916713a149ce2d485e2a2cf04c48b3526f8cba129493752719246245a937c47f0cee245c491848ca4b7496c933524980764922936c87f124149ae4138618a4d3188443d52678146058c09f410386aa03fe07f810300694996051813ea4c706a40aa896f0be949860429161232d497e3c7856ca4bb13cc3ef86d4a4b747448e24069804601a292cc20d232d495e48b85af114545ee290917a9343137c4d052558b02125a929c8d100ea1abc14e88f50026465a928c13300dd493e2d49247a48e465a926c9550bc5492e9058066a4931b3c8d191c4a48f236449b49c79212271a922c4df0e3d490e22e8206a48305c45f2523f8552465a91ec8f32477265433b8704a47316a449b5237842200d291ac5af028148ce22b8208a463117439982eea42305c44da51cd8b9226828e2c55909054696413886c824f010c093519d932a1c128bcd1650b5e04fc00888a2a2b716bc8abc0a30285453633b848ca273123438290d1932a24a2859c04100cd2f96055815097b711149084b3b824a4342534c2b7233127469088066939f147424c49c38a4a41ea4ddc525011d26e60998200936f147c02e8090936b02ac07049ad8a3e017404549a58a4647324bdc46b12f5268e028806a933b14944ce49a18a422f6a4cfc52522712666290919c932701dc59d498b84ea47124c0c51b234909a603c826884df01e4137447d88d611f2138c07904e109b603c826c92fb01e48bc448188d61202241c46b090511ee235847a88ff11ac23f45758f3a15d24bcc79d22b51eae3cb87aa8aef1e742bb48238f32208a40fc799103d20863cc8820891f11b4247413d80ee04f20a1c0770285050603b8140891311b4244448d88da123209fc077027d0c36179830c861f0bcc187431385e60c4a042c0750109122e236848a92e710048a6496f85fa455a496c92d17c912fe29184be925b13fc53449158a4242ca053c915014d22b648a88ac921326b4496489d935a227243fc90910fd241e484890691b3242446c48c79212231a45cc90911712256484889491eb26dc47a4875936e21d2460c9b71181253e4b7894e929325bc4a44899933222624b3c9bb130121e64dd887892bf26ec4dc48fd937623f245dc9bb1175)))) (q (q (ReplayFast.packedGroup 6 0x2272900c41708c52d7e5af843a93af073c90089d6a9630dc419454af86e21e1c8e954ada3660e6419d875323a552ae3c980dd11e152a61e68a36a94f1ce440186f8a94b106c8d9549f80fa0614a4f818aa947203437c54a1841a460aa4fc0d509c213441b78181065234e43c985eea93b468447b549b903615bc30c5163833e264c8b193faa8db16bc1bf946d23ea4e7aa4cc3e508c9525e0208315046d5256106897c9017202c3b554938b0a1a041aa54918ed61b0c23b938e879310b41e4539f8d6a4e7aa47c51f00ba26b424c818f0ade183aa46c36f0649431e04c90c6a91701bc09b9216a8c301744a09461132a131438152558a3649529ecc4eb27b15226025914ca90f048c90b5485a26e1792a41c4dd006926264c4852ea90304b403748af802e22baa3fc0250cd6126aa3ec705132f23644cb547b8a2612b4a3cc057093551de3228682a8eb042c103547380a214f21e4c7e30791130e2288ef48983130400884c328da0dfca38c8b728df235c137546d86fe05940a140af815e06940a8546b863a08daa34c17d08aa0ff2a33c211046d5196054811b01c9510635a9440a8c71994331876aa457022c8cc818f053648aaa30c51f128224e44ca89310c2218340c7856f0122127c14d86730e11517e22a84510e8d517628184e928b74a445939384a8b30d9c12f51ad80fa17341c791aca8af01dc357827f06fe131c47988b511ae050c00793b4a8ab16bc0af813ea2e705ac31485a909e645caa29d0c90d9d4f7e2b793dea8a313e426f86d70bed2576289895ca89f20340c2544d8cae5122a25c47d12b61782a24c91f0c421b2aa23c8030de951162de936989f24da269ac35d1a69046607a8978822304641988110a5b70d7c3d5405f80be4b6aa21c5130a2a161aa20c81d0e05378e258812d0b493226017801d01c92ff629f855c97f71064a1e4bef99122fbc05e80bb1bc52fbe5f78bfb01822ff2a1fc05d0a3e1262a1ec37308c546b68d68154a5bf005c96f543b8a2a14d2a1cc671062550de017823ca68b00fc9a28066a86b15bc9e8c50b27a132265f78c73017e3222838c18301c541963b987aaa0c3109441a4d679ace418432b90649acf197432c9070877f084426d84e10082015401a43b987720efc1d68ddc9897359c1d48c47073e312a1d4cd6707460ea46b4543385164e4a6b9c4f109d240da0f3c2fb0602079a6b3cc491ace0ed46b9542985fa0beca14543184fe3f8a6c4cfd1041a3f926bdc18107f135c6a188d891ae20e7c6bd5431a86235cc1d58d68a8630e941db8d66a68301e49a0540b81b6502a36ac0fd01f200d2366c6cd096e1b52a17ce8b012e3b1aa16c181285720142f954298302115440283f6a84f096c6a45425a8323aa2a11c03b283d508645a893e844f096c1838226a83f13c432b84a908fd507604b8f66a8371cac9c954199d86025c7435417a036025c7b75415918622caa09c47f28234604113540f8f4a1e7c2d0540d820200d2a05c79306554fbe9f78ff6a8133d8404b8f8ea80f400c7bc8097206d50168a287fd0ace17caa01c95f138950062b39144a7ff221c3a753fd8c0225e29fdc04b0a1602126aac03b276d34de6aa8d36a7f30a0c1428fd0a7ef137c266872b0de54fd634a8cc4a7e7137c26a93f18f461e8438f53ef850e3f3a9f6c04301bd4fae32b86591e154fa61d58df2a6af010c07180e105f64d5a6aad3e91aaa1a7473653e98d3e1a646a44e43a41601b269bcd371c7a1a6c72153e78036005c08445338a2e1cc429953e58d52140c4514be1904e2f829f1c18f0ade184a9f0c1bb245d4f7e0c7861aa7bb246494853db8b5e17929ecc5a90a0223d2999c079266517e6025848c8be717cc26685f8a70305549c08150a7af146429a53d5903a18429e9c17522a54f46025848aa79f17240d5861aa79b143435a9214a797456c06583ab0bcd4f263f385e6a4cf16bc93353c7896245aa9e2c95b0bcd25762568534920f241c4ae53c388aa08229e0c8b912b94efe0da8206a77b12c403753bb88fa256c2f149d1824a00fc22289d0a773069c9175263a4c605429dbc4e908f94ed6357826ea76716d493253b18a4a4662909c45d24254ebe29291c2a75b01445344a85950a0c4a37ec9e9046d1bd637a84cf0df94eae38982510d094ea608b863d274f22b44b853a58b92054a125c0351756092c1aa41db81da076c08b47c18f821f0c27253a3881e20829d0c2bb0362023a9cfc29f04d90e2e3de838aa73b1de42ef87eaa53b017494e539b8f6e2082576c77906c60edc576539990ae108c38b82c2a72f1dcc0898aa90f55390641f8e3f880e10da71dc3ef174534e63c68ba29a6b02fc0894d339c7634e469a868d1a6538ee71f869b0d2a38ea71fce410d2238fa588c5010a5e2c44306539590920d943d58b23086d4e4e35e86f8a7231efc41950a58b5242929c7c5bd0a42139299bc46d266d4e36312852ea2b3209c8ac538b8d4e1be29c4c81d1cc14e1e2128836a70b18c429752738c4a49ca9c1c8a312fe1b4238ac7150c3210944185317a62e2f929c0c41d12dd48660ba9218a6ff05d42e185f0a6fb137c2f8537b8ac24de62b392c0a6ef027c072526b8a4249aa9bad18f0bc14dce0b881ab17c94afe37e86f70f824afa9b8c28b05e14dbe22e820890eb083443a536d88ba0bc24a1c8951285) (q (ReplayFast.packedGroup 6 0x18145ca42a38f7a011c41c81ed1656101c08781d9121623ec1c4890f135601cc5dd826117662a8443083ed176e2b8469487750f55043e0398bbb008e043c0e4c393177d043e5d9807d00e62eec8da8b0b0f7a07240f68b2b0802011c41c807b11ce2a84151810f059a242c55f89c105821bfc41042a39fee07260f68b2b00fa01cc5dd91b516161004023883900f60b240e4890f1216232c47d89c1172a0f545df87bd29660e2441085fb0c0a18045268b7f020a07342108abf04c20a8c5d98aa110c21b9c14b8bb714f2085c1b2825e87ab01cc5dd80470727215c5d943878ad20ca20f6c04700e62eec0f0c8651765043e5ca80731776011c41c82cd157e2ecc0878861086e0d945db41d988022e540398bbb008e20e40ec81e1086e0d945db8861176507860398bbb03da043c5118abf07e20b3455041d980e62eec0238839080225cc21c8ae1172a0fbc0f68a22839301f40398bbb236a2c2c023883908020e1c21a4049881a0122039c073008e0724595885f1765072603988ef16161eec0238839074a10045ca81d913e60d8c0f98437272a243c48681c9176d07665ca807311de2c2c20083a500fa01ec0ec8bb7272a073c0f08acf14990766039804710b62eca0e4c8a912be45745b1858b16fe045e0778116821f073c0f981e113e6246c5264073821e2cac0e48abf03b20e741d2807283b3043c59581d9070f0d8453c41d9870e2e540e48abf021e2cac5df81d91c820b240e781e114910e1e023810f0fa621ac5ca8bbf1656101c485839313822d8ca64858b0c022dfa0ecc047021e1f4c4358b95177e2cac20387b7107207645b18393086a45441c34393977e043c59584070f6e011c41c890b121a27044af94c922ba18141c3c39d074a29341c98b0a83b32e545df8b2b080e011c41c84e109b2162c2cc8b7f0c32275c300843b168a208a0e4c10f16562efc3cc80471072138426c8a7905a209141b081c90e961dbc3bc8bb716c6162c2cc8b7f0c3227cc4eb8b1e8393043c5958a7906c20b445df8407008e20e400c802103b2288c0e481cf08762e5448589c12992181494b8a4c83930764511810f16560b441b08bbf080e1f4c023883900fa01ec0e4839d086a242c4e094c90bf607145ca8605149907660878b2b05a20d845df84070f6e011c41c83bd086a24344af87eb0bba2e520e4c4e109a201f45c48188821f07240878abe83932efc3db87d3008e20e403e807b082a29e40e4886705ca2edc16082bd0ede0da437f834f0f56269c4e08821103e10442fd94be8393105402384e309a21bcc0ec82e108ba07220ecc4e309b201ec5c682c0821f2efc5d9840f0f6e011c41c807d00f6219c5ca8bb70ede29e41b487ab134e270441185fb0c0a18045268b7f082e03b608281cc808f04740234073a94a2c2a023c07b1efa011c803809714fa40ea023d4cd1542011c1449017299a2a840238289059201f4a698a7900e62c2ca6094a923660e641c98bbb16560cec1ff8753149a0ef41b08329144602d406a89f301da07645af40739fea0dfc0394047a99a2a84023839d052e043c595905315c20e1c58583a517761b9c5d9438780fa52b2087d4cd1542011c7fa807d070e2c2c1bf8fb2808f53345508047165629e480b828d08a2043a1c3c3cf146d011e0238401080e535a023d4cd1542011c570838714460fac80b438780e6011c5708ff5299a2a844e9890f121a22a44af901707da0f545dd8b0b070e04ec526939d16c61e4c5b59395176e0dc42cc858b065627cc5bf80b506c6537a5b5c1cf03ca2daca6e49d3859207a421c407380fa3eca023c07d1f660b241ac8435121a257c48789ab11d20bcc7fa94cd1542274c039807b202e3df476f8fe1051a011c82692db14460f641f88b0b17760e1c3bd87eb062213cc051803924d14b6e0ac94e306224b6c06080bb176e2d8c2cc89f2a9c70c0c00c80290eea1dfc1858bb716c63e64a70c59901bd537e0778112a9a700ac00c823ca99b53347fa54c38eea530aa66d4d309a2138c13986f7299a537c803873b0032008403d8f7d207602545698fcaa9bf09d47f054d3a9a63f84a66c2732999534e13e904c949329245265053873e414a8dfcaa129a646faa6ed40b13e5536e462887aa9b31dec18854d7961623bc5df54d58eea0c3aa68c36d298b1e348e951bf8056006411f8fb4a0a70edc58594c11775279606a8184821f01f403d8293052e0b841ef83cf087e0f9455f8ae11616288c1228409021e293404081d10276414a087c35b05e601f403d89e503862dfc07580fb0f3a19044f988a503c602ec08741c980fa00ac00c807b047646fca6294d103922932a68c07d00f653447da8f6703223e72a68caa129a6077c5ca54c59542531400c802b047647248df8b2b05d2534448d8a4d03ba534e7db827d1f8d246e03e807b1235534600c802b04762cac7da81f5172949a6357820d24d21b3aa67c77525b55336015801904754e6e5a2939aa94b01f4a5254cb884620d2a64c83f298f1edc4114a5b8866296c18754c585b229e2a61cb2325b5530603e83db236952fe0e68a4ca97b46548b2826d04d213140078142a3ef47dc08854bb92be26a2513c695144d52e63fa9462a72b1dbc9ca54b7900a17d2a5ac34f058d52ce3de8822910322045e954338e5e50ca024c7bd0c0a208a023c0470092) (ReplayFast.packedGroup 6 0x1abc13c9567000e01c2ab2d5572aba54acab68fb91f9e462c8d0893d09d25592ab6d52b2aba0264ab646718ce2533aab6c4e91f6a462c32f891f2ab63edaab5c6a900e155a62d7816528ad559e9a4890526595596ab193292001558e280862d0a5d558620d82beaa6b1ad4a9a497d84f225f49a4554b8082552aaafc31d20e15576020932aaa2f147ca8b555b8c4245baaacc7e10da145be13c916ea4cb056c932514f8b5e453aaabcfc70132400aaaac0991d35554e46386d2a7071aa49c15551a5c6187aaa7c31d07e9453e0af85e283830aec0e0914ea9db148c02894ecaa730a0c3579538a69b11ac9a6554da6823faa8b9c95522e5493648d85a90c5205a42ac924caa934c1449c5539aa9254e2aa5c319046d55264829258aa8f09dc0ae837f273e47d4a7c55458c421b4a307c1930b6a183aaa1c0772a8316d493e87caaa7b05a4a9e553f815605dc9f6553d8ab24bcaa9dc5c302a54aa62d48629255153f603b94fca9a71724a6955398cbe0a0c3674b2b935a2cac94e497d920a25f2a9bc0991f6954d614f8704aa6705ec2f955318a3e54b20a2c1c7028a00d2a97c41708bd54b625484a5204d54aea9584a922ef3fac81b8ffd04fa08343579193118e45daa95c4a1095254a64d1952780823f5aa00c5f5280217ca978c5c325e1549603d805100822eaaa91c4d5099217d2976c23525d9483e00d920eaa430634a698188837f01640df551f8376453c0118156aa3b11441fe551b899a137c37c551980b6485aa8bc7a30f4a017424f5515834e054aa28c4f90dea514437d5513895e4942a88c2b303620222a87d29123a2499aa86c28d101a1bd286cc6250c624362a85c20d104154263d1849eaa0f0a349a552e9841a4ba2958c4f92561541627c86f309be17ba9b9c4c926e5540e281852eaa0319ac11d54ff8a0253f62da88a2a60316a435a9300a9f74be409b93478a4601449a354f98b6a064c0a051038c6618dc88154f786020bf40aa54f58a063e5a8a5c62d0c6e452aa79c08b036e485aa78c637202d53be29194ed8376022aa75c175034e454c011808aa9d3060440684f90b8617d2a73c0ab02ee010c18e80e68b9717342e554e5899a538e26f86faa9bf06a421a8126a9bb007c0198236a9af148c04854d5862a08e2a69c0ab02ad534626484d70df553363c891d2a9931d4c3b0866ca98301744d694b5093d4a0e4c39282a97f0adc17554b58f4a04141aa54b387ea051c1fe54ad89f220340c0913ca95724cc49c52158a1a4852a54c62b176552962548bb2a94750f41784e7d8cee207473e546d8f1219b2a20c44b05e1440608d9100a7cb0c7411c4821807a2082113c039044d2a161ae8a84a4df00f4937525b8076496a929c27924a549262799248a2f301dc8bc43d597060f529cbc27728d90ee6286944087530ee41d4530589da4f921b5c36b272d4abe03c92aea54f140c9c2529b807a4a9a260c15f2609004e00984c0862f00fc18b4d298e7a47fa321c03d253515162788d2888e311c432140a785f2029a237c46f0a89471601d91c48e97105c3a55465807e5192a4fc35f29a9519e02094668bf3142c2fc546b881a52ca99dc4f126750e2e206838aa74314949d052d78b8a4b5a8e6c1ab2399456e0b1915a80e313c4038847ea8b30f84a55540b87c653429cac36f281538ee3c68e3aa6e7135c37c53538d6a09ba9a5c4f929454c9622882f081d303a411c531197b6082296dc4a522994b6602b84ad16894a5e593847ea4d305e496c45378a2612b429b52378b8605d42fa5211882a0b125dbc80d176d47ce2eb86caa3cf16a430751bf895a232a8c2c62727a945a60b881a90e32104c10150f78f22199a4c0c4731301430e01f81252421252e4a5871ea143010411d507d922e11fa829c4af23953b7e021946a9c8305e483e4d3989ea4f5a694c28326212efe27c880d176e071c5ddc5bd0bdd2ede2e1817b0bed2ece274850325362e56593852e971b05a49924b8982e60e340d4814e96ff01ac02a916700dd2dae0d585c902e605425b1c4f512b92d7e48b935d1246002c24548cb89ee232a5a2c04100d52cae21082be963f01448f34b0b92322632570c67712f52b3e01f9202958b144c24c4abf8946462a550c4d5011529f68bb8a799186234a526c50d26a9292627b91849447033c01a49f389ca275e23a90f68f97056c3e549d38e6a45a248dc46d0b52141c45148ef8b924dca465c73b0a6d20869a5847e903f16a498047f3894e45323a5c1fb28791c9e1ed929e8e431c9c26b87208e3b01dc1bf86b526a51c66055814e886b11cc030923687ab20d44f6841907f10e4e38c871d09c90a8e850819f218507b63dd87ea83c3058c81f41d980fa072625e91f2821f180c08c40db8f26036c97d407381aa527a023c07d00e62eec087839d236a2c2c0238aa1074207b4595404780e62eec02381c903c22caa0e4c07d00e62eec087839d236a2c2c1ea8bbf081a011c41c83a3073e288c5708d3913e629e41b18b9503e62ecc47386e705c60b2414b8abf0876085c122890f11965162087c0731776011c0e4804700e62eec08788030fe607b4595807d03b22c2ca608ac507ba0e6c511841d149a074c10291be83b307b45958407008e043c41c807d00f607643de890b138252cc41085fb0dfe0a8c55f8393149a1084a5a81cc8727))) (q (ReplayFast.packedGroup 6 0x2a42c3538d825215a49c6412f808604ba283c50729f9576e106935cabb311dc1098034abaf0bec07245b38d6616cc45155d584a21a229f3c5c302ad160e2c193e6aba71e2433755d1862a0de2ae4c5032b91573e2ff8702ab9b04b4aaf55cb826e52d2ad0c1810be5562e1b68354a5cf1974410525ba34256028bbc5af24b5293603b85b514992cae02e851f09364a741288b2a963f12840b7c041163d04360b792e70942043458f804122ee3f5aaabc50d29f926662de8998aa4f0dfc9cf534d80a20222973c16f021a35cc81b8ffd2b424b9c81c86a92b16549a973d34d002e4b9a9a6c1b3034e40d47d480770b6a555c81c850d269a549aaabc0172aad56860b78ffd206e568408643238ad60c8c07255a180a24b2c0998b1f206a12bc813955720721aa4ad0958b1fad4f06ae193c124cd57263548704a93b1aa4a4e55c78c4a5716948895b2b8716bc2ac81630bc5570618c80e2ab7f0a6c8c650c9a19214ba88fd1130cee447aaded4fd122d56ee2da9340ab730a143f386ccab630a7c35a820d248d56762a893b6ab270a7c35a9354aa17197413a950a82df12a40b754eb91ea263299cc079267105be0b79003021a53ac7ff92cb200216a428084e908d64cb449d93331fc555fe33b86a2a9d70434274816f20064b2c800850129d64014354813300a255fc8598fceaaff400c01e865f2afd53ae965900100a23aa4755846b0a4a4b24a7581e11fc63e847e780790d5e16d4a4ed49d23154e360bf80e0a65b14049c64e2590b20b0a6c6c91908f532f65ca92909817036c1948bb18f1a17ca0f0c0410262019a0b7c16f03c2487c08641e1ab622ec40f093f90532043423486571b4a302c3a14bb1ab62078408692cb08d2195c60587432b2632f422a8441176132f671282dd1a91302e028852520f646640c781a70536559c7c28fed2a1e3e7a5afd0c90d9922ee20a84608a571e943a8875d0f3e15b42d0416f83c256c40b7829927f2078408692cb00a213a423486571b2e36346d2852b095e1d0c292919905361c5c9968dab1f9a3fbc7f4860116be462a0b7d5b1021a174409981e1039e0e740c0820908aa11a43a486572b3a302c65e80b5022205bc45d88a6ab6f3b3c7668986ab3b043409981810412113422a8201036256c40f092cb08d21d2432b8e3d1ca612bc295959d0c563b845d88edd25912ec641a850109d2394c5d88e710c5617fc7f0934d209d564e7ed9593208d56d648c941eab3b4b2c7678f9320563b3401d92c92b3a411a9c4c1332165078608695b11fba4e249659045207e189428084e903c23e54912902d172a190a0f0d2cb208a40fc2d4862509d21564948891d231e178c0ac81e11f5e56ce0d389b8a71356c40869389053256caa62c5f3298a038aad9cfdd20260a04234825b0cba341a9c4c133259641147698ed70302080410481b108aa113482692c90c56412c3a28835271156c693d810cab5f105415f51a389e211fc8d186d2ab5b00bc9f655ab8d52142445155a98d52142447a552b883220d22b1c5632a55557e2b4955eaab31abc13f9558ab4f0a6c39054918fe21ff4a4855a58f9a0e62ad1c1930b6a1842acdc5ef0b1621a2accc15d06fe53e2aadc0ab038d54ae05692d6a75f0df413453058426193a980c6af04f21b42972c0792601465e2bd926a9ea709a48cb83810d6e259a7a7c07726093c5e2a88f1697fb14fc9728bfc9e531aa43684f178b7a1f4c2f7497d8ca211ea086d52b021a25f47a793af1ea63ca4aad8f16a75f3ca47a793af0536559c78b497d821a3a7c04c8eaa821b04344be8ffcaae716d4a2b555b853e559a0a2c34f069208440a25529aab6247a8c6d18d2ad904ae095957292fb04344be8fd72b3254ac8c5891f09e2197caad8fea92fb04344be84af042e54a24bed599021a54ac813897d206a141cacd90392b4204b47c7803b2b39566e02895578a4a566c8cc497d821a409c020959900a254ac291919901161084aab82b912fa40e2acec6772b395686283804109e219dcace8001000600ec99b8f8f0b5216d48198fa90ad226d2acfc3eb047925f628486772b3a001c4be8feaab3b195c35484f108fe01c44bd891f05964672acdc29b2ace3faaaccc10d206d4c162d79304ab2f507c48f891723422654491893d2b2b1c0c24486010a5d5526aa4852eab271aa4ac55591923e1884366532d8d5e45bc038897f000e4654996527980ee49e2ac7c5b50e39563632f956aab1700f432f828300e1562617d82ff0479561e2cb85eea22b13fc2809114ab0b19dca9a5583904e21baac0c03d2525555e033930b27630bec17f87590ed2199c11e410da762555a07bc03f023602a407040a181420134086857301ed55fe8e38070aafb148c800557b82ee0552166c2d7059a3472abbc0fb06a955ce18c93ecaacb1f2c7f753b189d20144a9595731f724ec47e7918b123e468446b893d2ac640042919199053655b47f153b1aae655947fd84ff1f7254ac9d8829b2af6401435486770e0a26344c78919124e55daabdc0411d52014415dc2b9057655e69858066a7630144abc93b1200955e627491990a464004ab1893b127224644919577a83e000496d557592464532ab9d52b013255cc14d95671f6d55ce028952b1f6e559c14f93b11f9155c60c185f0aadf00ec23f556d8d5e09f492c55678cae) (q (ReplayFast.packedGroup 6 0xacc27c91532d3605ec4b7826b2992596c17194d09533002c1068ff325363fa2050c46b275a01ec05091c3055e0acc54c8fb51f3a3f7c7c18fd71d463a847e685030d6a13a498595432a463f6a54cc0510116063c8e1829b153212d425b84e91f523f047c78feb24ca47d492c4a99a3860acc1578051011601ec9868a991d4e3a949859523a60e01bc2c4818495334eb48e1829b00a2022c98685bd037e00f415984f900f6548c1468bbf0aa211f42c4891f1532235c27286a724b1548e32e96aaa61b00f40c782b305364eb40e380fb2a465594496930d1f6e3fcc7f5969f9fd25acc7f75565895e01baaa0c5030a02411a986c20d08d64c34ac0891f122e235c8b2925925d213149328f96aa475a7cb56530d80ee3f249868fc4814311ac9d684fd0a4602847da8f9d1fbe3e0c7eb8fdb1f9a01dc35a84e92a810286291851f08d64eb401e96b500ee548c25b84e91d823f047c78feb20723b1481390350cba028c106867703261f2c45b88b3118a235c10791a1014221dc9b3822526a61204027825d061615541c2552380a255941598089082e548c14682e8aa4755940c280510566022420b96af05d21b9ca915565a75a147c29196b5007a135c27e96b705365594146880d2a0e592c39c82e50ca2532423f839b23420fd449e83032d72460c1068feaaacb560432e89172d5645947db95651f095ade9d6851f0a465ad401e84d709fa014404481c7067e5adc14696992c96194423f89172342459449e96b91f823e3c3e59034ad7314bcb5c95630c6e4122b5ccfcb2c323f12b5bc1852a46200490082e90dce0bbab5ac03d1f4e3e6c7d88fad1f525ace3168bb2ad63523403756ab807a11fc46796aaad5f01441598089082e0bbab56cf9f25d23ec2b55c20d25d2460c7cb830720295aa66d18d070d2a369ab53c6f90dea1afc3365411ab021974a0856a58a322922585cb0b242934e62588d389ebb0144a8892f9008258e48b34f5b9eb63d741aa50fda5ce002c106926f21f9579e0d395e6ac3b1ce422e928ea48704cc92149e18eae2782947c209251a062c947859526d117ae2f586faa61b1ad4b0e4af183062bc2880d10126195a8e27c968aa5ef13e497b458980a2148c04581bf2d1a4eb403d84f90b7a5a845df80670b12007c30c84e50d8220c2b50c80d09f2014409185972b0e2efc550569f919e5602b46c28d2d195a76400886cad3713540438156aa0351dca805699851a1ce417656978ad24da2b4ac0fb038d5a4e381860725895a46028808903f60ba2b47c15702a205cc135480b8f46202ab46c7392c755896b129580ad172034a9f480b8ebe4c2a3fcc7f910155a260ab815107a20f64178568787a605528a5c633229544fe31a913ead0b322c65b883f197147be3ad91eead070bf4135875b26155a0614b82e8acff055c0c5567d8aca02b4070567b82fa2034af25679827a050400784c504dd59de0409234a0a7015c82940af82fe02ba9add35b02a959d61f580e4ace730cc6518695194959c6025929a8b0316f42c0542b8ad250aaa3ad291123a22842ac950f0146063ca3a80c4958b015c2568ac4acdf1cec8d7566d915e42cab35d19524b1092e125824f06a959a619e9668ac17063cb05566986760b1ab33c17102a9050e0a1800f04dd59961a882c6acc716f40bf85f0acc305f42288208acbf22b4089565d8fc64292b2dd50d04d625bc36086f2acb3137c2fb565788260bbab2ac29b24b117a63f185e8ac8b4fc4b225653815659460b880deac9f0644a2a5311824a00fc9888066ac9b046c925564b901a13e437d53d58a2216d40cf93d4a8a32034a2856498cee46768ce891ea5c300fc03592e100dd591eb1c82eb05e210548d3943cab4f19ccad3564586aa58bc177964388321c92b20c2af05664c2ab17c2b12c5d575e18095d6ac7f05dc5f2563d887e482ab1dc45305e158e617d82ff046d58de985806eac6b12c4a40563389622d12b18c4b1287558be15a8354a457207491550a38086562401280592145562e17d958aac5b0df444d562b85120baab14c37f276a003c09e42ed88a60bb2b13c6a9236d589646792e8ab9319dcae4412782e2049ab11c2fd07e95886255849aac3f1f84794561d8b6a491ab0dc65f23452f3e2288bceac3318ac2975617903e245a559ca431565389e72b8e73109a389ab0ac50f1145584e4f4823cac231284928560f8aa25682b06c91d1142033224ec0570939582e14d93faa4af495c948560982fe5792b03c4f50be9581635486caac070c74b015203807e480aa62c12902fe15a4a6241278156049ab01d5ad1dbd480e0bf9202a9bf197cac8918a815f170c057817f008601f42e192410156537aafdc4512bf558063cf87a110dd524e09984c290531474438886d0f6220a402f84992926126aaffc20901f60812afec73d0a7557ee14482f08b03160428d861aabf34e1c10155f789a6132c29c4a618ace2982afac05d093142363ef908caa7f170c0bd85f488e30c74a9f420f841e11c21cac4f5072957ce5939502abe30dec9785533900a54caaf7c37f297957b602881e12591547e2e4951eabd7060c2f9542b830650aaaf4c6a9232554ee0ba953aa79315642d493c8abcf05cc101555b8152556aaf2c5690be5578e20983d312dd5786094817f0be6080ca0580e2abbf05d42e19514abbb) (ReplayFast.packedGroup 6 0x40d481d862f24552c2e27494f48b6316c412091c305660abc58584a1119601bc7638ec326152c2e2d88241275a2c2c5249038961709048e182b3275a53f441a85b1055e0a6c050827316160bc4b0b91bf0482470c15982af01424eb4761968329e6543422592872981585e58586892c2d2c2e39d8feb206a40ecac086b51615585e5248e7da06a409c73e903aa9fb16c4a7ac0510482022c8e182af014209cc39c968d05e2486c93791a701f601bc25894f39fd609ec80645b1a75a16c425495412d5516c612091c3055e014404580a104e64eb439c968d05e2486c93791a701f601bc9c584a10b614e2e7f9827b202916c605082730e720bc422c82412d1a486c028926f29e6303c29491c305660abc9d6930b2aca5ad4aa0846b2b02245c2d894fd09f220049c554a391622584308526f9d4a09ec756521b9d4e09ec7574c0f9fde09ec8084241a69e0902570c65d15c116c623594a28483146460785b109d235dc1208fd68b63303c90d82b3055e14642d88ec71d863f5c926d30b25f116c6607926f181e486c15982af0a32147ca968523014209cc2d88d6f25f20104b1c924c8b63303c28c851f2a5a09042d88fcc981f4eb428f921b055e1a2415985190a4613f405094f509d23f0481c8ec71d86409c81a8feb0cee09ec806968d261620d481d881d2d5a075c60754f58a32147ca96852309fa028423593ad29ea40e481a96831fd6560413d86b5122e4034a7e96a32d6953d628c851f2a5a148c27e80a1275a53d48178ff30c8609ec8d09015127a5a34b5c54f58a32147ca96852309fa5adc05082730a3e1464291803d2a5a11ac94293730ca211fc48b94f52947596cb0b94a325ca3e12a7ac5190a3e54b4291880129e9486e28c851f2a5a148c27e80a104e601449d6808905d6063c39c96ad2d3e49bc90d8fd704825a0a937c5190a3e54b429193ad1fbe0904937521b8a32147ca9684fd0a464eb40288089031e028413982eb0e725ab4b5c8939126225044ca82e92d3e105cb4992f9008258e41209501243649369858ea71d7e3a7c7498ecb1d9e01e435a924cad273f547da8fdb1fc219dc316881d2d255ab625a84b709d23f0481c9027206a40ec33b881d0c5e5a869148702ad3f54b427e94f51f8240e481390352076560433b881d0c5e247c48b899512625a4e38184c50c2153d627e96aaa63b00f498e92e881434d3c05084a129ea146446554f58142128402893ad29ea470c15782b32a5a5594405849aa9eb54c4050524fa072128c81751539fae128c7ea40a1ad4a11ac9d680a11aee454c97a92f900820a2cb1c84af0b36165c927852329f6470c7538ebf1d8e3b6c78c829b0cee01e435a84ff0b4e4d52927cd7708d649bcb41924f2686363c2ac8f851f264b9449c9502a68718cc3128fc4a49f3f0c7c8903d007618b4a818d051b3a24ec34d9342a2a702846bb805122a63ed47c18fd71fb235bc31985232b8a022c0dd8f9ca2a7028402893ad249e470c045829b031e454c0dd94f51f2e5a7c82054f59aee11acb49969f1f0a3dfc03c820d0d6a16bc92394f51f1d5a7e948950f123e235cb565693ac4a3fb28a9cd7708d649bcb41850322a5596e01e965aa94700f4b0b8b8d0c4a2ecc7df524f8142148ca519682a2a7493c8a9962521f95a0e7e08f8f206a2e3481954a3a75a0284291926f0a3e35dca518f851f1a3e447c98f8100f21ad448d89392ac5528e9d680a10a4649bc28f803d1aee528cb2dcfc5207a40ac3198bb2a94711ac87e80790d6a528cb0bc03d1f865acc81454a3ac2e4a42986cfc32a863eaa937cfc91f2e41045c69046a49f3e147c88f9300f2083435a924ea2a73fbc81e86b524b2233c94850fd9f6e2e347f64d7789d213bc8194d6f9f6a3e0c7ec8b8d1fb5028602893ad01424bd497c8041051658e42578123026e09048e19217055e0acc3d187511d7e3b6cb509683065219dc7578d771ade36b41cf82e51b05090697a92f90b2e0a2c27c84d5243a561c9b4880d1c7608e436f96af2945028602880a1048212cc25a84e91f1e3fac7eb820d22a6022c0dd90350cba43f28a9c24109d23f5c7f5820d1d863b1c7c784b5096602840288523206a197487e8089055e0acc8a9930b0036019a87ec03b275a40e47e085c3031e5a8c8068307044a2314937891f0c5e43f4240526f917e2314498891f0c22120440e90fd8aa22e7e9b4903a848302842e18051275a09047da8fdf1f063f5c7e686b5007616c48e1808b053606ec7ed862d2a0624ec4a08919132a11f490a855126d23f822d8d3ad1fbe140c35a8fb508d6147c2918fd51fb618b433b95031276250449c92af054f265449196928483028402893ad0482470c045829b03760a9c7db8ff31fd6548c7f742a7841a58947cb96a3173d09069d684fd0a3e148c10785230a3e4eb4986420f953211ac7608f8f1fd640e47629027206a01e435a926f2b02197487e867704ae013448f89172306097410788d70b66228c18592e90b620a9c120530d807a4c347db969f1fe54c3627e803d261a596c7c68f972d663e4ab2dc4fd261a2a64b2d96b78e725aaeb5c969b92762464ac0565b89ae541cb2d8b9f973e4052b2dd5232b9f40445cfc307173d548e316865d007a57cc23f530d80f200f42358fc91f7e3f1435a95810cee2ecc48f8917132a573c4515153810e))))) (q (q (q (ReplayFast.packedGroup 6 0x26b494e95f500de0abc15995ca90174eb41078fc90142412c278918b234224f4ab190470a46470c259d5bf1fe5083e050820f09e213bc6d88d72841f083c405820f1766544ca96420f97664b2c050846b041e51cc9dc829b181e12cc28680770b6a5274286846b1fe2560435a95bc841f2ecc96593ad1812544c4968f5d1fd609f41074f5da316468449e8df5050e09f47f28fef29264cb47f64c0997664b2c05090371da63e5476b90450a06560448b91a122ca24f4b0c932d209a40fc921813324324dbc0c78faf02b24eca5d9cbb31812202e4058e7d894201ba405d47305660abc9d68e7d101651ea73ed22f01f651cc15782b31cfa1aa432f8d39026e0904252827d1f1a49248144e7d81423b4c76b84a5205a3846985956498132ecc917818f28e60a6c28c80a11812303c9f084b31c2246347c2950f1a723fb2708d22f031e3e54a878db19a7240fa604cc090d52462c8c6891f1f0a43f44ca8d29242a3fd2604cf951f8e3fc45c686b52b0240fc48f8d29132a48548264bb3976612840378137024601446048ec71d8654c490b4c0989522ece05093ad1b62148c99491c305360abc1598689176640dc8c68fea9767140c5d986a92316463448f923b1fd12ece10b8469007a3b4c76b8fc7205a4c2c32e8bb30cee07c46044db1814236c481b8feb0cbe00f413e956a9b6302846d88fc72a4641126fac03d2b1936c601e865f0d52462c03891a104fa24f47db95631fdd303e822918d1fdd12ce7d7918d1f3d0286050921f014212cc6d896a5181e13a46fa4db1a75a3f7c76d8db09beb3f5c7638db1a5f20a2c7ae82af2d21303e050805102664be40338c0f0036069c915808a981f12cc05092cb2d4a04cc97c8fdb1f3a16d47eb95131faa54b49d6892d00a254442359251181e3f84b0c8fcd255e24ea259d6a5096513f67cb8fb12a1e4102259c0a1243e0144050951125964eb425991c320f60abc0c781a72a2604cc928892d2a5a1a24607883509fa413c81c90470c5613a4465cb952b0113f649688cb09d235dc81a90271cfa40eca49867705c62074a798db08967085c02880a12a224b2c9d684fd0a3e04cc928952d15a6006c91584b32072411c2749581234224f4b0c904f181f5a34b0e44b38142085c28f805115a6006c00e922b24a204cc27e951125964eb4708833d055e095404484b30d0651dc0c788350eaa0cac46584e91aee3e3c81a903b2926197440e900d15330c1c6fa48cbaa5a2a6488188cb24363e4ca87903d2926303cae74e118142085c28f805115a6006c91592510266544496593ad0d1246742748d771fd6409c81a8fa9292619dc8d9961d201a20d481d837f103a3842915c4d709aa13240289511034e02240ab968f29921f14a6882e30de5467628f80a12a5a13f4965910324560a6c04392431196486c7f7902b0d6a19dc8ce9580a20754b42358feb204e40d47d486b50a0e440a915d3ad01424b2c0289511026649442598089031e2a64465921b1f2656dca878457207a0ba4a4982732b9d486e03b803d08d616d488188a30d6a3fa4a548ff4a207245cac048cb807a3e9c7d694a91f6516c674b8e9506a912ce39c845d2d324a3a120cea71d4a0d520dfc4770996137437c946d0ded02869a7824123860acc15781bf0142128497a8ea31d4258da050c24114920144120808b096606ec0c780a10f4a1e847498e972a1e4dac76540a18482470c15782b3037e028413991bf00a2022c25981bb031e01eca7d930b1f063e74037950f1fb2162488144b3837e09048e182b3055e028413991bf0b6212cc274921a8b6306fc12091c305660abc9d68fdf1db64932259c0510482022c8e182b3037e12cc0db80a104e646fc0c782af053616c4465921b9fae3b1c92648cba75a5504b5c89411272265449888cb26164be4ab2969291973a9c76793cd1dc116c68df91c3055e1ce417885b1234e1e8c7639517119546fe7508bbf808258e2465cebf1d9e19dc3168e588b633a7c74d91a6896711ac9d681c701f64be47c18fdf1fae3ed47ed8fcd1f3a550435a9542837f090425981bf0942232c994952c837f090452485b109d2014412084b3037e470c15980a11aee3b1c76194f30b12522a2d8c241149216c2585cebf1d764d1a350cfe904f6402a2d8c0510482022c25981bb037e063c05085b11f1e3b1c76194f31f52543c90b903308962efa2d8c0510482022c25981bb031e470c9d686a105ca16c47cb8fb12a1e2efc82045b18482470c35082e501420abc25981bf0b620a6c5df932916152efe0288241011612cc0dd81bf042e470c15982af014209cc03d85bd1e3246fc2c4880d177e01bc9ca9623261546fe2de8f1924de440e0c293069617140cac0891f2342265449e852f161619dc38286b522063eda350c241096606fc050827300a24eb417886a11db63b649c5844b242d1a862599329014209048e182af056612cc0df8051011606ec2d8850304e60bc410b829b275a01ec34491bf0cba560448f91a1132a21f449e852f2436061c58586770d423314384884103d63f2a90dc4f9101a2efc2b396a6a37f140c900921b24de06141b693072b02247c8d0887d127a14bc32e8b0b0cee1a8c10c8df696173efc31990288b631ce4139968d05e2486c93791a6896716c427484b7096a12cc0288241275a2c2c5248fc12072) (q (ReplayFast.packedGroup 6 0x4aaa605c4eb27b224ec996471586de302a26bc4d70af61c5290cc4e90c6657cc94851c38b9206ec9b04a4d8e7229328cec739229922f64d588bca29b200427c90fdaa0a4dec37950f984f63eda83ec4eb254d293640086f4931f064c3e585b529450ace13d82b28b1306eca6942b386fe34a2157c7df2c090a9e2d7927d24cd02862c48a4d055e4be409980a11f7a0acc24282a701420abc759907d0a064be4810828b0cee59044c742a781423acc15382b3855e4bd405084af20310a9e242907d09da1aa428182af25ea128405094fb1fce407c33b8079056643e44a082a7127141f615780a100a258cc80d4c0fa582592a157c2af149b028475b48f784fa1abc32c94530a5d162605093ad20450abe9d680a12046028475982ae8a0f069c04584d502ad0ace23685892b5624e2157d34f00a20acca88850728e60abc83e450785660284a89901901423e2c15980a10a0e12d425b901b1fa63f9c275820d203a524c90c90091f4a09ec0b08c0e8a0f19dc23680a1056601449d692cb2a2624b480d8fe7203e129c03c86b5149a0a6c04481a71f4a16d428388f711e624e449389952b29293696580a1203e43f452690251f4a069c92150fd903a5864a5587089adf13b480d4b0b8962268a2c4c4ed2ac50ace0508b0b056614645249020856702847e980a10b120acc94e9018856702842c482af05664c2cab290188b1335bc1398b0b0142121428491c30cee16247de80a12042263e0288089031e466429180a1243612d425b84eb203a43f4812901f0c5a2074b504589961635bc8e184a70cee142423680a100a20a6c15782b326163f9c7c58fbd204201e435a827b0e0a40244c6898f1162249c8a68009233a407c29194ef01163e940c7806f28aa162480e519d91624f643e5901d2d463e928a9d17912a935be0508fd3014201448e1850322a6147c94e8d6f0ce646728a9d1c30a062c2c0508051275a3ef480c90210cee35bc8cc80890992135c291818f203e18b490d84b509d640747f3922922a64092914c73910021bcca3b8e58a437028402891990a46407c80c8677094e11b47de850321f224ec4a08939132a248c9628fe70d6a4abc30387029adf0a6c6b78fe711a21ad49ac52178d6a51f497451c38142406a8cec4af0935454e40e9229077143f626b84c9256d439e253957e961702845858e119cfa3f4a585c0a121ce406c5858fd309da1aa432c92d512fe46547084b0b8142439c80d84ed21fa148c8e1829b1fa6196496a897f232a24ccae48b0aa1fb13b487e92d5220719647e950fd89da18844a0901f1f7a43e6ab184a72031439ea3982af056641f625896369ebb2a4c10e8aa29cfb09f47f34d6f853635ba708c0a1253a59547f34d6fa5d23f9a694c20d26a5303e1bf947122ad302618382249617439c97490f88baf0a34a20420f84fa4d9a0a2c5d708f502869a78c0900a258cc60492f9041e2c2c0a293ad207202840998fc88143083c5858145275a3e5c01d80a12096507c8d0893d09e23b6476d8c092ac653ec8234c09841e2c2c0a293ad1fbd2c2e25092f51d463a845859473055e0acc2528e111fa92c2e25092f51d423a8c8a9929d2c8201ba0a2c14524f60514965820f014211ac7ee8f831fb613c4354803b16163f5c9dc8f9d2aae195c83e4b0ba5963f6c286803b01423f7435484f12a263f5433b9596828b0514028963316152eae4c6898f1232249c23f800122992c2e0a294730536146410780a11fba3a8c7508f8309e21aa401d865708fe247c4ca8b0b268e04dc9de4b0b9fb635bc90a8d291fc112ce13f9628828b083c0508d73181205147eb8ec71d863e3c97a92f90076195c23f891f0c4258143e9964100a2466426484d50a46561cb414145841e051415782b309663a4c747924d1f0512ce0a282b3055e0a6c0508d731812303c107805100762eac25980670a061aa409b8e7d16152eae01d80671756507cb1391a104e624f48df95631d9e4c2a5d5ce9f1d364c2a0a2c0a11ae6302460786a9041e11ac028807b23320224269852317563d747498f811f263e0cab192f525f224e47c292e52aae3e447bf81b90b2e4c2c0a2921c9ebb014403d80a11ae6302460791990a4613542648089041e3d740dc81b70076134c5d586a900d6019c2cb8137220635bc87e8fc51d9e40f41aa934302d215640a28c9ea1fb00ec23590fd283e245c8d092e5127a558c7e1510380d6019c2cb84d5099217bc3e9944d283d3d7601d85030d5211aca0f86572c4e247c8d082730c4224f4b0295032d721f4c9a18f5d0bea061422982e89ebb4c3481e4db1885e388a607c5030d52083c01b80411f6a36c414d8c0f1fb64ca47ea8e7dac92507a6d8cfb500a246642918fdb181f558cada893a981302846b9820f206e3f747698f951dae4be4b20804125f24bd428180a11f8e3b5c769846b00a201ec8cc808909a6148c8228ff1171a165c09b86b5207e4874aa1814523f23eba405c4e92b8d12ce028807b08e6545cab28bab2615083e0508051275a083c8258edb1db2202ca888c0928e60abc25991671cf930269d690392c224eb496590470142412c278846b00a2462c48b84b30112069c7d8807729fe2ece3578ff290174eb41078ed91db60284825880b28e60a6c15782b31fe646349858e7c90174eb41078ed92072202c250924f0a3e) (ReplayFast.packedGroup 6 0x38840ee8cf8920b07d40ef8cec8da71abc10686d3120a09ba6a8c03d2c35231e6eb808119f919363268d490d1a3542326c69b0d2a39a2151c2a320b1106e8d9841b2cad0856126864d042917368d9826b015617341c2443d833e0a7421e420f841e231c8b749f3962e1b3236bc7f50dae201c4f94ddd834e41ea6cacddf0ad205fc07b967d0b0e27a42d04d93882e118268ec4b12aad346e2b38bba917b01bc0358055261510f691a91f504d110e615c91f8870f0dc41c341a381ea068c45e87aa8817102c8e0432f887a0cbc21c4ce190b653ea66ec3c1075e377266bcd1d19ae180c68d4cdb99b6364c66e860b1b41336e6ca8cdb0c0233826cac6030c0a36526f0c3a107760ecc6f04e7fa9e639fc7418e2eaaff404c7e8827d1fc94f0627793c0a9e7206ca7954d79086535aa47c4f9291d49be1d5926ea853145ca1442af89e60aba917c4a5245d4b5627692d49e5313b4794432380860c8aabdc4ef2b8955d62b495e0a65b13ac99650d98c664362957c46d255d45de2779176a92b09d4a4a4c4b86ea312a98bc0ab262d0c4e3bf83129ddb1034776555789ea50eaa30c51523fd26660da8998a38b13bc8e24f039d363c0a7a6c5071e994bbe129806a870b01f497742f585ea0e12923c079248d4cde2869460a543142499b4aa180a2069c55092a0a64f180c80852458ce615bc413926b0a424912929c29d0a1e067c9299327111a0034042522d88b648b2aaac6a90a1a1c125f0c52117c1553e22e886caa17096c277950aaa7b10c480b553180aa014c8d341458cae1aa4278846b162e246447a81452c09548e01d947480d3006c0344a3194620fe2a88c12502fa07faa86c1ab03155416a4490d129fd4f7e26684c927f64f7c9e854ff8cee1aa42848704a9fb567c11d54fb8e2e108c41854f78036008c03554f5882a108410354f39cfe53cc741c8431d0553ce41d8e2c9d07212474154d79076210471054c182664ef2111c8c5044552ae80c804b1edd52a61418fd2a94752748819020a93b195c32e8fdca44f13bca9e514780c2451a309c613244e1c0aa48c5c302f217c21c7c5cd071d523e40085f4a917161c2d0540ba37605fc6ef940b2bc951f6a9093a4a8ab5324379545383564f4a2bdc5bd24d6209c2bd94912b3551360dd861ea883200ca0d54298e5a14e29ecc05129ad31e61bf94bd12020f1a639c24d0c9a1a1a638c2752b61312e43387b286270d7405f83128753312c1d48c7918e20e846394c7987660e9c63c53b980860c7411f40fd81f603f404553b3a01a025c7fb530da01e3e240b18fa29ab7356c68282cf1a39356e16982d91ab54b1e2c5859509314a7642a871e9e3b4664210808a9ddb1ef41c44ecd89f22004a0d41018a9604040594143917223640a14e9580ba147c24d4ddf82fe04a496345079bbe3a1c03d8e9b05fe0bf417d830100a24b2c76685071d1e049401f80df006a05f40bf84d31d5a3b2483d862503f22b7c584839f1651141e74d8ddf1d0e4b2c76693b30a0201442838e951d66028c78e8ead02c23bb4250852d09463aec4d6948f031e2584458813e9ddb3a6c6ef8e8700a2141c74a8f1d1d5a05847768ec901463acc01d92cb1d9a4ecc28080a11d523b4c274846b068a0d0c19c834704824c341bf871d22ae3b6445b88b3116a149446b91a1127e46649db829b0aa209a41068ea12a4a586426d929c9e3b3bb47648eb30076377c7438e9b25963b342808ed309d250a44068edd1e3a586449d89192b3a568278ec4a91d653bb6759803b1d36377c74392cb1d9a4ecc28080510a0e3a54274862502c61564ae193bb12aa12842518931291e3aea6efced31d663a6c294807f284a4a3c750803d1dda3b246ef8ead08a24ee4a29815902e63a3c25494751d29377e74d8eb31da614a403f94251dda3b249478ea1007a0d0c19c8347068a09042748ddf06fe16c478e8ecd0c4a16a49ac8e8f0ab205b425493baa6b300fca264ddf86860ce41a383451da614a403f942504824a3c750827b1d363acc7768ec909d2377c01f93d9289a056474a92252a5a5604a2089169ddb0d0c19c8347068a090494782fb060249347768e951d5a0dfc6ef8125007e4d626efcea11d1e0c1c75087690eb20bf417d866d0cba377aa29c17d2771513617d8301024a5942a20d1652cee52f29ecc2fb0602461a9e6c03f230d4ee617e82fb08a20a341f94eed851a3bb278ec5c905fa0c0478e53b3868a0d0c19c834705fa16a42da8ec92bbe16c28bac52122e94eb640695a0a71f096ca85538b85fe0bec021823ca6d70aa4788524d82ea49329b0c6bd09f24e3a9acc17f01bd4d4e050810ca68f0b1c1744f1d8356055a776c2fd05f620340c083fa8a0f0bf418085069dc73bb414f82a11dc53bb6776829d1e394c361a2834306720d1c12082771d593a6eaaa8e9aa60f0bf417d8aeb073e2c3a974c667047d4ade376866e9d374adc74380951d354ade0508ea8a557230c11052a7841a302601c8c08a53b4da476e528f85162efa910c4f9244149f62b4803f025a575a937c77b03d949362e194f6871f02ac1c7957aa4930a24aa751478c961a128a1d1430c52451a91dc169203935be2788d6ea45f589caf480012aea25fa894c07b0a4644a2915c7e30bc944a62de8f190b7a13e42b485631776201c89452298b6a49f4a7c521b922e))) (q (ReplayFast.packedGroup 6 0x2f0c1738e09003a036c17d88af055a036406a823b042235246e782e71b8e21041d68c811c0607ac0948fca875b21043de83ad1872319c65083690d2a1dcc3d58cbb134e19ac4e086ff27450eb61738e030e96405c0448719075a357466f813b0102415a701c45d234e21942f98c289b8f365c7018caf1446371a6e7cdcf1c1636ac5118cc29a931e8420c958a944709848e942ad97860b9c72d88af14460ab45a24d2d9082211c73b4a2386de0ca43a882fb0e96469c1088a22855b0dbc194875116ee2f0c1738e5b241e2a0400e814b21420844ac58419088a12bc63996a918ae053c1568715039232ea5e1c01d1cb62a04175823106de1934114822f008e34dc5e18253176a0e241948e5b0eda00747048a8105d608c4114822f008e34dc3268bc30692090c10b82c9026650f441c8d49135f0da412f89af0f552f0e72d836f00c62f0c684c3290eaa12bc3434bc3819e57641c484730d0d2a067048e5b02960dbc170841505ca39cc326879106522e8c0678a81049e562c5e186951c1a36b473a8cc4978730f46968e751a112a065e18a8115064bb25e1c695178a2f0c46e4e099c120b94739864d0f222e8c7364e73882a1e8c128958a9cdb396c70482e5082a0b840a5836f0f220ca40678e6d049e562c6d98ccb1cea384a736cbd317aa4bb20e1ce49038538261b7814b003a39cc7368e090f2242be0968328998f326461f8697198d14c6370853109f538267048dcd1b4e09848f74e6d803a396c1188e6c9ce7007472d814b05f607f471d8ba30ea21e447048dcd1ce642bc736c2e71cd942be02088af0476369cb19821104c20ebc8d3900d215e53c472a51ef997e474e1d68fe49ceb0eb47574e6b8ea204a41944d2f8a3a1c9426f92a50d8534ae06a818c995b32b45ea401d9a56007473580a10962396c1458c87990e195c7de901b19c702547b74c879f8e2ec681b8073812a3de200ece5b00e600740218a2280e7396c328823b0422483c7358d2b00e6052c73a874b287a0d3420c84152c8e2ec406a8c57831a4f9c0c24bb18ca222bc044920f2bb208ec06d82fb029e338c62b8bb1190d338e33585910e5e18746978ce319b63a0c32b90131f5e05747e34e83a042402413f8fe69a5f187460f8ce3a03e195c8224c8798ae487474191450be213e439484f50e7d315e0e48c571a5e405c8078fa31fca3db47dd8c870c6a06441308ce29a5f34bc40a873b23de3fac81d91d31f5147be73c91ef012a3e6c8e98fcaa3df3df47b191d386fe321a73ccfb7012a3da273acd2b0ca2052c06d82fb234e1e8c3a8864d174621942f98c2918ae34bc7574e6b8ca2396c69b82e71aa722bc5a245798af23dfc0b28f909a57396c222865106de34ac173812906521d44ac58d4f842242826a6cc310d363262699cd471a65352e1948757016534ae72d86510c9a11143d1958b04a20bac117825315a501ce06d80210032134427080731a56352c5bb85f715a607626a5c07309c2134406d81290be20762695ca2d0d36281a156cd4b0d2a34ac61c8d1f1a9a353c3dd83ad04921c041564d4b9c1239d46a58cbf1b9a39cc3dd83ad0e02091c1564d479a8e1a3c34e86991aa5351e6a386930d2e352a6a3cd470d3e39aa72dc12d2919315e62d868d18ad383e6638691187d321e63f8c831082321a697cd2f075e0f14617869b190534be69783ad18821a6c6684d2f9c1e1a446974e4f9cea39cc41e8e549c934d6c0a74a37849a28da656c69b1505052e1b78413029656748e9464d8c9a39e47364c218bbe17745b04a3784a60e220a5c41306de0bec135875b2416052a40cc7e700051f362ef85dd1c9117366a081eb187910d62f98e5b1c9e33242ed81eb1f85052eacf8a3706de104c13591ef1842117c65685cd2366052c3a9832901b210d43e6876125c650f440c838904aa134cad587250d0556ae173873328ee03a2acfc36f082609ac8f787530652308422f87cd0ec225bc40c8a3705c2093c17280e90712132c37c8666995b56745d145cd86de104c13591b30ea617341944c299d3e3b2c0b58eae984304a4acf45cd97ca135426d84cd0b99307e60f8c211952182c65c4c218c0a180c6564c1f9842307c3008c28ab3f0dbc20983292b3b1d4c135559b9ffe025c7ba5597a82e3fe2acad021050a4022ac6cc5318ba17646274a2386de0ca43c890a09033084440c48dda5da53321c4c0d914450ab620482cf04c20ab41c488fd11b955262769548a447015c09992228447088c43d5557a5224684a91c93d26594c862799320a9e712945c6537d8dba205298ac6c509c94c463ef90a498f313e49bf49038ad2598a001d009201a240c805846d09fe195c63c8003283e245c49186c726a63db49e8856f2912405403a84ed234224f42978ead1d5e3f943578071114609ccabf85a70bfa01048088ad30a4249ac30c8bdb10560bc4a7d82e880073ab4757900d09da000c01d8f8926223f940bf81710d5e403c7d185af23f323cc4c488a30c42245c36585d908f531e680686c71f764d4c63c51f59f7631e604a8f6c9207129c25491208c93192401a43c7841a0dfc63c83c705a64aac48151c18e6214ea3e3c7c7105d4626357946e8a6f1cdc29b516f88d613bc972516180f614948c4505982c6548a741c4cf26f939a69fd916104d1375e35a931499db0aa4a824905920a) (q (ReplayFast.packedGroup 6 0x1af4b2587290d1601942578c730d0e08ec3aa832a8d1700741f183df0dea3274a68836f05f60f341f080d91a92036c4ff8d53272a1a2a501c01d07c60f7ca68836f05f60f341f080d91a92036c4ff8351087e110c3a386f493ff13dc53a435187c60f7c37a958b06a2119c4f2c73709273a7c75580991d8d0d4639d80a11d3e3a2c04a8ec681b75394a68845103f611048b3812520f6054c2498ecf0f4a307c2d88eab1d2650bc0b196071d95036600e83df1a9e0bec1b7801d07c60f7ca6880db0dea0d441e683e1193a1cec228939528a2279400d80d919020194345c68b19550d461a8951893cb0d241a8836f05f6482c035812d06920dbc06d80a1003a0f7c1f0939528a20f8c37a8c9d0e5e1cec228845329ca534419584af0b221d4c3aa86831062124430c81cb0d171a2c4f287159f8640cc04a8f748d1740746788fbc81b700741ef80db1a9e4e5206dc01d07c60f7c37a836f0692036c39589fe81b700741ef83e30dea0dbc1a480db0e6e27fa06dc01d07be0f84a28834906de0d4417d920b07c61bd464e94d1079a517c3a38a0300d653dc0208d331ce64664acb8c810d161c5406d4a03803a0f8c1ef86f528be0f84a28836f193a01946e3812d095e0cac3aa868314063f0c7ff80992065280e24889e51f7a05a47c549e599f219747c181691f69237626584dd0df51c5667c8cf10cba3ed2345ce090d0b07647ff464580b6022a249d4d1234e538c30f41d981263dd2044ccc119421764657401d86de007404483490266117a0d1c1390715052e8ec863a81b72e8c3458e4b0be61c2c2498c2d1882305c61985d9010230f442f8591215e187483a408986de41740d189e5019e1c5473584171cea352400e80db06de331c04484c909a2132c0a588dd012217cc72591a70e16124c6168c41182e30cc85785d9010241d20a5c36f01b6052c6a48e6b069a1c540d180cf13ca331c04484d10996133426781d90c8a018c345464586de036c0a58d491cd60d3438a81a3019e2794663801d0112134426584cd099e076473a8791266a19142f985310d0919166188c7b18c231341658ff683b30bec2508ba3075a1e4446e8a6d0c8a0762434ca25008e00d2156ca17143200d2044ccc70346279438a8e6b082e0d3473a801d01b60bec2f982ad1746392c345806301121c2c2498c2d1882305c61988470bb202040ef90771796416a249c69b1982319c6118ca10bb20204249470b994a33446358c25187e1764249c2d320d912462488e0f197d12462488c390d1a30ea248c6950d3632ea156c1a313ca331c06d8869019e1c54735834d1a92052c1b78a030922124c031836f0f22533411a80db05f62374aec84db09ba16441564493945a289c50344918f220bec5368645250e11cc24984910e16237427082ac94070dbc3c88329266a007466381a313ca1c541d68a03250e506c6a648698346279406787151cd60d3473a80db10d21e4434248698e2a068c4f28d37192a0dbc6848cc71a9200744348d4c8d0b352417d8c9514da19146978684a15f310c3028c16a0bb1e1c8574dcf9fee47c48094d4d82521192695c7730ef233424f2c1fd13c933ae1b49064998f04b45bb4cb7908e20f46694cab97461a2a1d6c3ad198d3096612808118d52e8e5d1869d25592e8e65f869f1871068e7358417003a052c06d81a3099a054c0ab81fd174603542328791291a06349b48295241d2f0e8098ceb2005068e0d181fd1c76036c5e18d2a984f433c85d809720b92f0e2e185ee834739ac20b814b029e006c01181a300d51a2e6a68c928347052c735841702a60dbc38c83290f221e1c3aa876d01b6170c5bb93a502721c541ff8d49003a16446e78bc308ca20e49fb84af183e1a2c81e81a32ce6176472541a399a232dc6138c411956077c0d14bc3882e11245e18c1f207a41243f18cd119aa32da0d1c3690345392e65a8caf0d3630da6e7c14b1cd6105c00e836f0e320ca43c882951b9d391e14f8d6099f333e42ed85dd1c9533e672385df1cad1c56096871499e307440f58cf10bbe33e2704d0b9219a025c82d4715803a04cc73584171cea052c1b7832901b61e1c3ab81590e2a38240a793a5004602248f785870b3a12c490e91e5281205a40b68fbaa43b566c81951ef895e53da8f2cff702da3e1a8e9cff702ca3e8269dcd3b0bbe350a8d3c4c9099a187a82bd1e5202139de80b90110c564032735c36f003a39aa73ac01d06de1054735c45f1cd6562a736c1fb082e071a6a5c415049e562a067c36f019e352a640c1fb190133564208cd49cb7283c1228a089c1b211c6664e0b81423202704c1590e2a15e2701cf7b012a3f226e7c719029e483ca464dc7842208ea66fc4cb09b617c22bcc5792619327643389e8993339e47f54c97899e596225cc4b9201928de30581188cd7327441d8c98893b127424c851d0cd528a63cf87a110d1125624a9123202512563f187e12269076624a82ac803b052c06d836f05f600743cf878713d2166c1948ba3088e11748d3886710c617cc06781d9145207240aa8e4909aa5462514cc97145630f451b8697198907660ec8a2898f7326c63d83af1899325666593f51879320620b81c29787187460f901095031a5461b43ad875a1a4c34f8c3a875b30c434a8c94803b00743c8836f215d0ab62a787d10ed500760a58e5b1502) (ReplayFast.packedGroup 6 0x8d40a78453086a021c064859700d503263d2859d0962124a043c01d07c60f84032814f08a6316c18e83ad045a08d401a809f0ca2042c18188bd0942165c25885f3010e0324acb4087803a0f841f1836f18b60c74032822d046a0eb401a88bd095e16440a784432b160e741e683df086a114c3c882fb011a51dc63d8153010e036c8e180b30b62153430c885f1929036e2cb85911cda02c40a685f30962036c55d93532582139429885cd0c8a3ffc7dc81691f0d191616c8db30d2a36b22e6c5f3184a17347e140db8be620e406d8c25186e30d481e86011886217c61e40db8be619147ff82d918b22e1406d46459502289c61f415386de00741ce83e3079a0f841ef8065029e114c2218c5b063a0eb445e958b011a165c2f98591046a20e4328810b06060bec99e864509aa054c05985b10ec620dc60f80db207a309416c8c392215289e61296731502176434a8cd0917b019462d83ad046a01aa335c2791c8d10fe7fc82791fcd0eb61b7801d18b60c740328235029e110c21a83e1079a0f8c17d802300c601449058e490f4616c41d64243812a3daa0a7c24306de007462d831d00ca0f7c1f083cd07c6289c45e834d082e106420a843f0cd6008c0a7868b0be6163430e8ba319b6305c7dc8fa102b63e1a60bc2cf05b2335a5d1cf771f8a280e04990008cd708d4328810b060601ac2508597096217cc5018abb0cd6027c06448bd86de289c00e83e118b6090c18e8065046a19441e683e302160c0c17d85b11c92008c04f94f72c6612842cb85f3157603266bb8ae5007611fc48e88a10192156438a45b18d1617cc2cb806b117a01542d8424386de007462d8065046a0f7c1f083cd05f6090c2c68597144e01aca7b8c8100aa352430e8c1f174610fc76788bc9747119c20a9001174630ac1678c2c97470b4c16c8c4494eb11d426585f50ad9287e5108a1f25d91c2e6598e0d199519ae11a822d0f220bec9768ba314ea1f42121c36f003a10d41f08c6106de289c00e8c5b00ca08d410b843507be0f841e683e305f6090c258853b00d61674a7b80550f4a32046a48c6f0e16356c3358cb48e1717cc3858c1b182e0b3c335c66b200d305e2f98c1718ba30ec62f4a2781423134233424387be0f841e683e31932289c6208c63183a105c23382c9048630bc6158c8718b9090e1f083e318da30b41218c82985f09846428c87185d318e6298c7f04c2319260eca27188217cc60e8c1b04c2305c6158c5d1876321a60dcc6d18c6324460d4c1d990a31f460e8c91908e17640ef90d6990f0914641c847135d316e032836f025a47a2513ca2718b52a066588a81196931ee17d958b241609523e8c7d113ad16c62d88e9f02b63a4a501ca03066531be21f88bc98d3325c9a54c619ce631ac64a424387c60f846368243048e35246348c6f0f4620ec630958a988334ac3b78ca68cd719ac620883b188519ae335869f193519ae34f866a98bf2e14803883b18bd31ae20a82e508cd319e0af8e9e98a33f647ff82751fd910d60968434989f10644194c3f99461764664443580ca166c00e836f086a47a261ccc392129036e6278c5318ba31446248c5f0f6e457430080da987300ec8e285592c192aee7de923b1f151a2e55d8fab1f22056c7e14435846a1e7c17d88bd088627a21a8cfa5203a058c7c54065803a0f7c03293950b2e354a06cd03f04f23fb2032c12d00c9022681f901d0cbe3f62032c68b086a022480e865700ca00741f081330d1602247e180d903be07ac61140d9995e07446794065987e00741ef868b0112019406c83511ffe354c61c4c3f82661a2c00e83e107be02247e18435187e31540f58d96987f195c80e4089803a0f841ef83e30112305a1a8c01d07c20f341b78c3f0142006c640408980ca0d4400e80890869318621f90069577318455d8f8098c305a40af8f7e81130f841f180889867058c7d04c31a3920a0c61844358d16036400e83df07c20f8c21a8c33182e40fa619c45107c20f8c81f900305b2309221ac0650d16036400e83e106a23f1c81f90211f2a15640b48ca118663242044c43501123094364869b1cc6176c72841eda97607b206dc40d01b5313620b8415269930fe1ef82fb087e354c1958751117930ce34c8ca486a30dbc3c3812d06a20caa032c59b00c910d60448c250d36392c65285d919a1019600e83e307c210d4044806508a212c405080d9190d10d600e806508a21a2c25880a10e290196099801d07be0f84032868b01b20f8c25884350112407408681d91c1110d621a8c25203a195c3e6c10d280d10d616c82d30d221a6c6b18e731b5d019634580d9003a0f7c1f083e3026601947ff8089186612bc6128c3f047631cc34884910f9a10d261fd0e30cae4382619c01d07c20f7c1f191c7182d022667c8088982f56346198c171b3d30ce2ef85dd1b1d309661f8c250bba17646194c3f9a7a350c2ed8c409877356c8218c3f108e30ea61fcd0b05a6358a61dcd0d05a6359261cd03f05063f62618c2791f99309669d8c36982f176c6c84ba389c6520a53ac4e109b600d2516c0951ecd289e641826118d5286602884150121285e7e98e7d2041280e26884e10bed1a2e00e83e107c617cc2cb939506a300741ef8d5281b7500c41140d9825a0dbc00e80d905f60f8c1e683e107be352406d8351082e534420a808f1406)))) (q (q (ReplayFast.packedGroup 6 0x210c4268cb8946f3c740e34681896e59ac45f449b853a559a030c0610d02126a513c4eb23be14ba50fc677053e485a505c5a909e649743ef862726ea2612503c7e729bd27ce02b89dd895e2d124dfc6af04fe473a4c7c6bd0e5e541a4a4c0752c2915762ee83c301821572476c4230f7e4e44161881326c220420eac773146e07543d548e186ea1eca45ec41923c522268fa900c820710840814887884255da3f5c77b076e0c3a3c8c3710f0e03a4a5747698626297469a475f8b8e18620f9c1f10a5a4ea2089c1f3080e21140898823138222923a6c60b082228dca63894f13911d163c394b08dab1e1c1b8832a820f041ca06469f8daa007208ac0ef022915de077853f017e15dc4ee8114872f0f741cb455d8ef20c444768887129226fc2ae874d0fd51a4e3e38b830df119a613d8d288c8b09dc9cf461781c2039418e81888be714142818f7a8b9b11748d245458de60a2c336453180f21ad42848936886b09fc106865f0d5e13c48c58d512306247c1d59188875b3a6c76142df857e0b7a199c4a32aad0b7e16f8ea11d863a9428386af0d8e09f419942df9d524a3c02093b0857f021c8d74235904e45b20f6c59510e1053e40e898e810f0d141a18339068e07b41208ed3029e021c13c8ea883db08d40f68ea4846b053c75441ed8686053c1a281ed0e5a0afc3af8ed91d6651eca398ebb1d0e142433b804b25b64344a9a414f810e053c39d82df046a3b4a16fc08704e646fa0a7c14f03db1b1c0f6414f829e3a840438f4d046b09f4752414f810e09cc5df4087846a028421a8235029e1da43b2875906860ce42e6873b0e7a1d7c41887b328f6021c5df86691da617cc9f58da31b56369c38088431aba0b946c040878b9a053c11a875f28f60ce43ac873d0f660d0c3b288310e7610d417182e7010e3bac7af8f470cee0b7c1548f1a85bf36f46ea88431ba5021e11a85cd029e1d7ca3d83390eb21cf43d9873b086a1da42a282df0cd24fac04387d30d9a25fc4918d47075a52241548f12810f08d42e682df0e761d643b4866927d610d439e814f0ebe51ec2f982e706721ecc1a187651062389c29880868be73d249178f4085bf08d42e6873d0e760b7a2a2c23505c617340a7875f0e7a1cec2f982df80820b7c32885448be71da43ac866927d60ce43ac87b31a3e373434a8dca8b9b1734761454586721d643d9814f0ebe3a1cb1c84350a223b741a18765029e20c411a8759068a0ce41a382e3051220441208ead05521f842a28ddb0d2a34922e6c4350a0e1aa4363833289c3012c3f94435829e3b6211ac14f046a0d0c21a834509c116c631491e68b3b20743178cfa8a6334b472744e1857e51ca21ac14f09c214c421a82348a8b1aa43828dd51ba6263441d89f2886b1d7ca3d84348a631384772814f1e62144411a875f0a623c442a28f0900820b7c37196388a8b3cc490b947b0b3913861a28343029e0b1411a875906720d1c2d88ee30a8a17347ad87370f6612c427045cd8a8a053c11a85b128f63b8c1a28343058a3aec3ac83390cee34846af8ed30e6e1b8c3d98dcb0d36374a2a2c14f046a16c4a3d8e871dc63b6436387690eb21734af486671e6a0b7c33b85448b9b25fc49994ff1d7516c60a7875e8a8b053c76c82a10a221aa4382898d162e3a842a28eb28b3b3cc433b8f248a633b8c798936b1dc9138627085311ab23714371868d1b8114c634786931ac61b8c6e644e19b86357c6e986e30d32372a21acf311e423cbc9178f24875b3b9c9178ee885fb0fc410442df8082562211ac2fd05be053c11a874285ff0bec18093cc85fb053c17e42df829e0b7c17ec2fd1e4d0b7e0a782df05fb141c363874285bf053c3a1814f1ea20b7c78a814f0ebe1b1c41c834506860bf417d829f057e34446898cff1a421b9c3718d251a3e1ddc1d587bb0d1e1a343f48d171a4626f4433859b0b2a23a468a8bf315da346216fc14f0eca0d141a1833910621d1436385071ea23c9c7aa82bf1e2a0a7c16f8cff1e1e0a3c23082ff20190b7e0a7834506860a7ca4a82bf19fe349c8ca86e711c2349441f82de85ff10b468a42358d8e141c17f82fb04b63c3c0208889046d053e11a8ed3075a1cd428b84351d4a053c750804109c212b402b8bc70a6913867548ebb1d661294ab3829d1d0d053e1d687350e6210d411a83390eb21ecc3b494730e26199c750947b28e60a6c028834306720104a928bc72c6234e425894c12396119c0a78f211e4a3c047968f2b29e63bca0a7c14f1d6510d619c8759075a1cc43d98735046a1da410b866909c20a4c10b93eb086a341c12d8f10886b1abc21a86cf053625fc8ca956c89c313c475944358d9e369c6838d5d13060b4c8d08f210d3e56021d6c2351e9a3b0c1a2834306720d1c12086af06671da43ac8eb30cce12a48db803b007a3a3c9c58ea081b7036ca0c42358d8e1cb40f6c5071d85054e3468b30829f195c0a78baf0d262ee20a7c6572ace2cb478f84311dfd05369a98f3881b74d4c75940c98c2e109408288330ec6161a043ce1b10923952032c73b26e6292200ec133086a019400e83df07c20f341f1814f08a6316c18e83ad0192021c26884e1163652dc1998a0705b2282a064c31d10721e441ce80310996136ca5b8a7502aa1a2c50f8a1b145e28cc5098a091a5633ac2ec81ec810f0eb400e8c5b00ca) (q (ReplayFast.packedGroup 6 0x2aac4238a9e837f3b4c0df8e470dbe1b8c23984770a8a1a0c3118dbd1cca393c7288e671db21a5476e4e519ca22a2a76ecbe307762ce2727c73b004e134c1728e4e9db311cc890867722493b4e0df8e470dbe1b8c23984770a8a1a0c5e68dbd1cca2f2475dc8471735399623b8033003e1bf43c1866c9c8f06fc23984770a8a1a0c6de8e471cca0b9c3738b31179a39ae4258b9a9ccb11cc23b85450d06391c5528baf0066007c53f823b04363f4a723c1bf0a8a13742658e470df62efc7528e650d2e29ea723c1bf0a8a188c3738e6b1c8d3a9600f80270d1e1a343488a6b150e39d62cd80669cd700cc8504e479cd62a8c72390089cd71a3c73541bf837e39d45da8ea18d222a0a73ac54508ee11cc3418bc49c1711cc23b86831e6e3cfc33b8bc4837f151470581bf1cea39f6019801f0df939d62a2847308ee1a0c5484e0b88e611dc3418d210f062a465ea8e0b1789151654884d309ba1cbc9f884cb08ee11cc4f487591cda0cf43d7868713ae39cc38f87bf0a8939ce265847708ea537433692be9cdb13742658a890f661e0c379475986721d643d94a918e5e2a4472acbd51c171a545414a918c460b2416f84d309ba1cbc9f88dbd08ee11cc5e28687195a32ec5da8e0f09ba132c23b802d09a6449c3df8ad88c4736f426e84d31522188c79f872f27e1188e2398f370f421e7c1a987a309b6134c018867717922f4441d8843103a2f345988f3b08a20f4c1f48e0b0c45393e8cc8e551cc930fe7278bcc9523007c0138a91187e1cbc735c0a11cc9399e5558aa50d2a2962732c4731ede40647f3902329561ad415486771a3139562399019094e406a728ca6710922a1a727cbc910922cc2725c84b1749392698590b2987f0b2416f8c3e9c8f3f4c13d8fe69c4f2f645ea88491669383e7078ba09c37136c01881f72cfd383e5ec884717a938363df8bdf10862f52704cadf108a2be26edc635165137561bf96789b9f024c8034dbd9ac636f46e743d989b60f626e9c2a92c49373e6e5903a9b9b1e3411e4bbf804e134c5df4dcb9b8e3df4050900701323f2a6e3c0951f9537163c9832c9b832b541d58afa9b7b009c00f90c09b6b36d4143827b220936d6879827f21bd36be1d08a97074e2b521d0c3a1073e2a4a6d1c0971ec936464ef8a0d01762a4a61fc4dd09960a3461f4d8f812e3df21e3c37f041a0f1c16e82d5044252f445f4d65a8424cb26b1c01f004e2b4a6afc16109de00ec6164d5d8f12199a6adc52300f6171c98a4d59850a09fc87a4d519ae635bc810422f845208bc01a4b33867e2cca38ad0331f861c5404c80a11ffd353670e82d51b91352603e85c32441351e9d3811087b300c40a883d902ad34f602092228bd318c42f44d3b8bde03742fa43018ad213e42b194b9177502c618080b128c534de02592da9a6b13bc2d48627289534be6bb903520663e3c2d486270ab2512a688c5012c3128fe6888a3f02d6059c7c84d2d997629b438f4d2b8b8a518a694ca6125ad349e6d98db51082366a2a7c58f0a9d34968f183490d0e252a324c4770c91348e1b191f70875316e0728c5b295d3486336828b0ccd347e23584e9126d346628491389a2f1efc3c0885510210cd630089c1237a531c19a93fc986730cc7ff4cc9817e332268ac83b0f6e4e720e9cc6103a62aca689c09700ce01447b24d11947e3e040b68fc29a1b1f1440b4d0b8f06199a684cf8702d23ffa683cac910922b1a657d54b005e04aa1b7c04100de45c41b78236947f3eec657900e94331724291944c928f105c50c455f947e0cba08ac53f022a251c2af4cff8ede211c3d54cfb915a044267cc86311c1167e2a8859e94e303bc5384cf38dda47f2678c5032a911da60778768883b051c20e839699d71df4187440385aa100c21d4cd783fa42c2625c783189519c63ba88410ce20c42669c78511c133261ae94d893c7030405e89e28297052c3d54a718eea29c2663c36d07be118265fc7a304a20d525adcb5b2a5d32ee38f82510e4932d6a64938699634ca480c4caf82d205ac7c44ca7904e1ccc935858f10dd3296639868708ee00d2651c0fb1cd9328689a865921d5327640084f90e720a2c8ce86f92a361994960856126d1326e01e86af04fa46da648c07d02ae054427292e307b206fa643c2751fcd321601e93669907024c7de4c31807a30924c5cc311fe2262c7ee4c818102359a63fcdcf050a50c263ec5b524a5269635e84f90a4a4fc44eb914522c106ce0d989a498f7200c18e828f28d131be14786f4981f0a3c6074c6d9cba397c4248e1c8cfb12bc33e947895c3096c57044978f4a1e8c24b4c699cca399c4248e2298cb1cbc9c94c63867e0cec0e54c6181820c4262fc8470bb249ba36cc6d90dd6139262ec80d18d1316eb3a80e0988b42c40334c4386da08f2620c4e9271d30fe3fb86f8987b1abc13e86ce98770a3c9dc4c39894a307a61bc7ef0ff6275a61ac69b16711fde3fb880913ad30be48e918f123e18840b687e70bce131436543298f1a0ca2616c0a30b5e15649488917123a4594450918f279530ae31793d4984b19749b34c1f8d5e09e48db40d581aa523260ec4170395306e25491b6982f16a44a44bf388d613ac8fc4bc789d618942d48988977f0b8c8cc4ba39246138258dc2831fed2bb642e88309503025c82f4a5d94ba334c4228cb494bb) (ReplayFast.packedGroup 6 0x164c1f594ae8b273b6457981151d422ef43be8a8b043a43ac5428dbd09b6134c5d485930c4e18d487690ad03ee186a542c4751402316c2c587850ada2e3c05a80ef1509316e500801f00622dd462d8ed29d4311dc7504ed9822a3aee23b8d0b0066007cb094e119cfa3842750c7830cdd38465498aad022a285a549ce6b022a00cc00f88150f02203c3e283ef07e23a8475d823f1c222a4c50b8aa295270fbc1f88033003e1e0475d823f1db2285c5494ed987de0fc4019801f0f023aec11f839d06b21df48108a17152a296410d90eb21b60c3c27986af11ca1b4447d89850716463c9ed4ebb88ee199a708c781022a203c3df8e6b102a0fc45588033003e3842750c781022a203c019881507e21efc6de801f108a2ac4708d0210dfa3842735c43f022a36f450a8e6b1d4228bc510884b108a28cc51a87810f7e203a750c43f142a3a846de4eb383ba02047b24e6b887e28546de8e6b145e3a864268a209cd710fc50a8e4f022a36f423b84750f3e28844228a2b146a395604387f91a2d393e26d84cb0be937364208bd494eb136c3c28a7499c336f400f803101be039c2cc8e0e989700cc00f87891b992c2e1f191908e83007c01380668a8b1054b21443f822a36f426d80310e82312c6709021161611443a48545087e0f7c1e783e702aa136cb03801f0062382c8c383509c1728cc5178847144110fe08a874116161144810843f0e82312c08a8aab063e382a2a2c45107ca0fa421f85449c17296434d8aa296171d0408a8ce11c163fe43a48fbd003e024c5858f6e9c174084019801f05ce0c7c11d8e1129462a8a670c741022a136c23b84750062382c6708e4f07a60fa40aa8aa714563acc8108fa50ff210fc80e845102be3ef2727cdbd1896383a670cc4b0e8236f41f38e0e98970dd454487411c9e0f9447087850996136c2fb8031079e055400f89e901ce0d44519878319c200cc11e8c4a9c9f23843c189e9022a00cc00f823f142e27a447087830066007c11f837515122ab45518c4b91c21e141ba8a89022a36f426d84cb20421f7c2f78ca08e8304546de8033003e393c810874105ce3a0c52c8e5513d20dd46258a890dfa086c55687e121c93956727874105ce04547418aab1cce39545588e4788ee11cc7234e55822a393c3a082e71d0629646de847710762ab434d8d5d15451d0600f80270e822dbc45d474188ee11cc73986871c9e04543a084dd003e009c269872908322dbc2304e4fa012395475082e1022a36f47278e6b17b1393e26e847709a611cc7278bc50d061c943df8d1710221e247254ea1822a3a0c5534e6b8fc2408272ac47708e639cc3438bc51c9f3a8472a8bb50f0623825aaca8b16aa1a745de4e4b995a2ed218fc4770066007c2348667063e08da571ce4f15c62eb441d8ba895c721044238bea84373d7410c821b15c52a965738beb108a2ea20dfc1bf13b72f8c4268ba88fd72f9c41f8be28587109416147af8a0e3ce2389c847165106fe4248e4a822b06fc08a87af0fd6276c37386df154a11dc019801f08e62f245dc8aab0d061c4c543823b158e086c16590e0954b1ebc4ed86df0dce021c08a81bf09ba132c23b8033003e00b426984731cd61a6c75d87a10f7e449c3fb8aff047e2a94723c7110d052a967238aa49d77021c6de8a8f108621045338b9b08ee11cc3d186870fee39ce19e919e9cd71b7c0438dbd08ee11cc5d787a30d061a1c38887f7067a0d245e0846110862cb24edc7af08e611dc0df81150fd6276c34187110d0e36f47398be317ce20fc7358b389ce711cc23b81bf022a1ebc3f589db0d061a1c3888dbd1cd6535c6348beb10962d0a735c349067a39aa4edcdbd17923aec5e647eb8f5e06fc6de847708e61fac341868727561c444fb833d06922a244ed8bd11cd7358c2334ce1803e00c40738b6515c628940608f8a97a32cf45a1883d1651276e4f4801f006608f46de89db17a22ef456482d121c208745794bd19b7a2b9e425883f1759276e545883f151d1fae4f4879f0f5e021c08a8033003e2b9c3f586e70dbe1e043fb823b154a29fc67c82191dba2cc23f5c1151b7a2f343f58bd1107a2e6a3f5c115179a1ebc0df802709a61fac59888e108321d4c5768ce123321cb4acb47eb9cd636f23d7cdbd1c1604540df847708e62f143438345067a0d2473687eb166a11843fb8e0e822b04543d789db1ca9382e26e84d327e2382a4edce6d06ea2cd23d7c1151b7a276c3cf89e90eb239b43d78e731d422ed43768a6b97b227d64258ba093b704543f5cbd51b7a21345d0468f8f421efc4eb42d7977a212c5cb42bb86b21faa08ac2bb05ae1b9c34786910d2a1a5c5de8bb9169227a42ca8ae316ca0d6c3bd858f0b362e0408a89f48d1f00cc00f8a7b0d1e1a345358a870b2a27a411e8a5f14de2a2c26d84cb003e00c42cd85ef14ee316c4ed85d9017e426a16bc2bb010e06fc019801f11ba08ec76c82d714f61a34543879f13d22a243fb8a5f06ea087c5338edd8766439216bc6910d2a2ee44f48a8915c60dd410c8b2d05ae438276ccaa30d22296215dc673037e36f437186df1cca399c15d8a8b150e211c53b46238e2e466215dc087003e009c26982d91e46188c396959705764662769c0bf2111045605f81149c9f2f8c5f3883d1749391e8048ff905023f4a311c473221e19dc8834545955a))) (q (ReplayFast.packedGroup 6 0xc4e1de8dbd107a2e5c3db8dbd107a1e6408a8777087e166c2ca89f10b1e27a45b08b7d06262b7a21fcdbd107a007c013843f11562d8221fcdbd107a045423c8b46862714fc179865d0ca64ffc18941bf9b7a109c21f881b037d10fe549843f0bbe0ef45ec45df9b7a29ac21f8beb1c8e2f345de8691151512561de8b59178211e45bc443f952636f44258aa514d610fc5cb83bd877a399221fca771c8e1a445cd43bd8dc60b5a15dcadf01822d82124c9e315ae02ec4f541e596da030457541159b7a10fc0f28115037f2a945e841839caa2cd208ac2bb037e1e7c23b84750eb206fc3c082490306056408a84db006220443e2815505a33e2c80481611f490aee0df87810492060c0ac811509ba132c2698815101e46b41a84249857606fc0c18159003e00c40f341e5837e27a40df818302b2007c01881e503cf538407341e5887e079c0f28ad5167a06fc0c18159022a36f423b84751c9e12541fb91d70f0a2c842ef824883cf06fc0c18159022a136c265801f0f021efc347880f05f6021c0f38ef70be216641de41e5837e060c0ac811509b6132c00f8031057607942cc85f701ce0b440c18159003e0aec01881bf03ca166407384cb09b617dc5798b750182426c2ed8ba883cb07940c181590576007c01880df1c9e0454168c2d120410ef657580bb13f50b460c183bd11d6448a0f2c18302b20aec00f803101be10fc2658a0115e6079405d83b5212e42041fb89ed16d644f41a842bb93d206fe6de8a17037e285c0c182d1057636f2168ca1718b6341c16887eb05f61e343474d079526285e21f8dbd1672285c21f8b3918b627f43478789187f384459642d18306056400f803105a230fa62dcdbd087e28f670691ec942f1c4c59e42d1822a0b440c1843f1b7a0bec3c6868f147a0bec3c6868f10862c641d1900905f61e3434783ed063a285c5584c3f81ce15a461f49d78f421efc04389d6987f060c0ac801f0062039c3c5843f022a36f440787bf1c1a28f67698b2893fb021c59a47eb9b7a11dc23a884d10861fac3c5856d1c1a2e843d087bf010e29823f5c183022a1fac40a8f8b0d9223ae55d818302b2136c018835102aa23365b589ec8fd7060c0ac8cde8dab28f40608a448d932de40608af885a31e343e283d710210aee0ac84db0996007c0188e0d174a1e843df8ee5010e275c3c5878d0be2039c5b88aef0bb60926060909a830727f436a8183042e1b2421f81151b7a11dc62d86670ea61e247138d0b15de2f8c3f583590576391ca7d88eb187e341c4668e5104920b4412f4d0b822a36f436a843f18b611dc33387891c4e1b24424884317d632867238e510d2a30fa62dc9fd1942060a549c1bf1b7927f636a86c91cd610fc08a8dbd0efa389c72889fd10921fac7238c3f150a1a445dc4a8588ee43da4fecdbd0daa10fc08a8e6b0d921df4728818317c6316c11887658d362ef236aced90305164eb0982d788ee342a0c1c5931cd60b5c3b294af03061b523b2c2d70d9239ac08a8dbd0eca21243be8a8515251df66de83ef13f91d9616b8e6b022a1df43b249fd8f1a27f4706477d87d6285c555476585ae1df473542d78eca0b5c6de81bf0d910b5e3b286c91b7a0b5c773cba11dcb21345ea42d79b7a1b243b28e6b0b2638343d085ed05ae11dc23a80870ff23b8c4268aef1dca08744fa4ee59c1a132c872842f073e42b4589937f22a93b8e5d2869b14ed3b763468b9a9c1b38345d6884317493836426884517cd27d653b884d150d1d9636481151b7a27d43b28e0d1a2e3a8653b8845151d39565ef8845174138363cf859308ee11d43acc7590ff11d964fa87811cd6164c16b86510d9204546de8e0d0eca3c2c40883f1043538363c0879f08ee11d43fc89d71a2e1f14704821d21ca0e7c5848ae7908a2c624fac2d70ca227d45aa859309b6132c2ca85ee93eb0b5c36485931b7a136c2658e0d13ea2b9c2f786910d3a391c2ca8b4c9c1b1b246de884b14ed0b5e3648593022a36f416b847713b6574c61acb97109a2ee24edc47708ea1e7c7508b97108a2ed472a8bc085af1b246de82d7022a11a2364c11513b611a421f8a67087e2cb47068b3d022a3b74810808713b6164c735847708ea30d41f886c90ff2086c7864c35887e30d44ed843f1c1a2cf45948ee315aa087487281150f0220443e28afb052e36ba771c43f022a36f43c694af10222ce43df8ed390822d0a706c43f1da610fc08a90211b7a1f844ed8e6b14ce383487294af043a2b52706d0211c1a3f4a76ec43f16691b261f783eb167a1b2454b4ed39672384634d8a66994300cc00f823c93b7276c21f8b29166a10fc5968033003e3284b098b38994310fc6de88411686391c0a949db8b26045423b8d5d022a136c2658477235617ba2c9ce6b087e0454019801f0b26276c59e881507de0fc411b843f13b62cf408a881507e2285c54b49db887e04546de89db08d22cb465087df20413836364821d152e0fac56a49db93b636f421f87131671276e08a84771a1636f408a84950066007ca7e45938b2636f408a90210fbe40722c9ce6b022a36f4019801f0b26276c40a83ef07e2384411f878915ea38344074e11822a20541f88dbd142e2aac4268a9e93b7164c4ed8dbc98b7045423b8033003e08ec87b82369527285c5564a8587d61df606a87408b2739ac5498e111db2) (q (ReplayFast.packedGroup 6 0x11dc3c189791a42199c9848e7c92f31d945f188f78f0611dc336476595161d944bc8bd908e61ccca3b88f692f30c4c5f58a8b17b2391c47bc69517991d963b28a8a89af16fc26b48eb85fe274229fc16d0a7d237601e94a4866b20f419a48cd84ee549a455c181296d21a62548c9a90971dfc630483189e626fa2e6c7330b9920a614694a68a6311b429840db81b60b7a3f6c28523e1127602b849c8fd713cc988453789ee14da1c3c793070d1f461dd8cdc8f77021c98344798b7a11e233ec51d0cf903e62899620819f03e406747918f0233e2030c51d00c11e1e20c8e2480cb1f4c032478582c651d23b4d60110511d6603b92288e2713bc92b46d58a1a563a2efc07918e1135e3b184d68bbb13b447b45b3807a50422c5c4ef2775016e02d90a28a7f13cc9e4447989ea55c221fc4a9243102be92680ae87f714342d943b189e6423215dc4f12a71095623695a8844f0a04113410ba51e49d2044c065037e2cf41898beb05920b7c5ec84190f4200cc01382e50e22095400f80272af101966de8033004e022408581b315c6383c3d08419010e1d041b98c6b00ca1c4412a930a80cb042c6de81b315c61e840448e0f0e820dcc5c28087057631ac20c83b108ee107c418875307f6211c53b8b09153e2af41308c9900ca199c34d8b9687f736f40d9810b1c1e0224571874106e62e146358419287a0ec426d84cb00622aac5638b130a7e09841f08e0b0bea05545a943c593162a7a1d8c10b1b7a06cc57184191c1e022426d84cb003e00c41739499198e2e142328e0b0bea0dcc1e780df06eb055434542bb804e134c1b994868437086c53d8a5f043e29620d9c01f004e01ac00f80271ce9042e0df82bb16522cd40f389e7021607c40d942bb837e2ce43898dbc855b067c7cd410b93d206fc6de83131686389c6508b388113042c4f481bf0216022459a81e7039e06ca0f3c3bd165a04542cc8b2108f2166c58e41b395aa2cd41de8b2d022a279c0d98b2108f22c742c78b250cba1da20d9c3bd165a165458e869d14cd0226085831309b611d4269847301120d2c1a18419082e104c21f8441175a2c6452b861f0f0e161c57c8b9307564c9a044c1b302160dd423083c5003e00c41d8808907ca331c0f383e5021629d401883cf09b605541de83c5073a06cc08a8033003e009c1fd86c70576162c50888691426286c3bd87bb0bb211e43f682ad137a166c4748cc913a9162e26584d308e617747d5858b0a6a3e441249033205207ec25186d502762bf22c5c59b04923e4215dca7514420aec6108f9087f753043a443c589b6132c0c085f48113042c0d983bd11ba0f141f0817d29ba262c54f8aa307f62a6c2ec808887f711d43c2856c878b0c4c08581b3077a23741e289e907f50f1601887d129ba262c55888cd0bbd0ec60d9810b07622a9c26e84cb0df239f44c543b18366042c1ba846109b6132c1f28cc70bea338453a8375022a23847368783145607945da8c210cae427a0d9c31307622f7c222810b03662bb43a988e083670ec408584dd0996134c23981b305c21c8c4fb86f3021611cc1d884dd09a606cc170872313ee00cc228801f2c260a5a0d9c1b31cfa042a0d9c4dd09960ec437c845102160c4c26d8031295e0f1497181b303fa07e40ab8cd309b6132c00f80310fd506ce228831309ba132c1d886f9021652bc1e292e309b617d467081b287630b2416f8451088a042c1ba879f0626136c2658033003e009c01883bd05ce0b9446e823b0f221d641d881f9078a391c971825502ae0d54084858b0fd703942f7818a878b2ac457c83c12afd0ec626d84cb003e00c42fa92bd03664b8c5588a35078a55fa0d9c4db006205541d881b28eb3042c1de845100660b9c3c8801f0476237422281fb03fa042c26d84cb003e00c40a882010bea46cc2cc83b101ce06ceabf85791419042e6de84db00621d6442381b30fd61114228810b1c1e27c417382e503f607f454f8abd144205448d98a2316110ec64258a0d07622a52425c3c5075e284a085c10b0e811fae6de8759108e06fc59441b39b7a1d6442381bf165236f43ac884709b6009c269803103661fac5718e0f144207e4525808b02ae29445848abd0102212c82a906704c20dfc54f83e51fed212e1698a768fd736f45718a2107a24b8a0d9cdbd0eb2211c26d803102b206cc3e88ae315be0f0c3f581510bbd1f46209836d079a11820d9cdbd0eb2211c584803102b2136c0aa81b31b7a2b8c1d88dbd0eb2211c01384d30832331c7078adf0fd6022c3e88a5115791fae1af81cf08e607ec06489f114e22df23e8ca4b027602047b141b39b7a1d644238a9f0062056426d81551b7a2b8c70787d11b7a1d6442381b305b229da0d9c4cb02b236f43ac884709b611cc7d0813b0bea2af45258fff0e2e07ec0648c212a560b040d985a28fa30b3c1308fe28f6f383c6de4759803e009c0338ba5037e2ce41898be709b6132c01881fb03fa294c0a88a2f0bea17742ef8b1302763eaa2efc41916ad0c4e6de881b06262b8a29fcaef0066007c17382e5155608dc5638a87043209847e6443f89ba136c1a684130fa10c4e6de831317b220f45d04313903636f426d84cb003e134c0188313087e166c2ca8a010b1e2ea44f48b750bde2e3c30c8af301ca180407780bf06ba25e484e89510c6a597a21fc3bd16aa) (ReplayFast.packedGroup 6 0x165c26d84cb0bde0c4c0448ba5167217640a3c2dd0f29043e00f802700ce01ac2c88123026e04cc2cd8313037e20e4032808910be007439e87e907c2136c269861906d21eac4d389a911f6257c0a3810f15b60cd457c414789b6134c30c8b7d175a1d3452584171946117c09c839d0716345458481471441043e2ae8c5f021e2c1450e841307a2335a087d1bd021e0cd452b8b19146a051c65147e9803e009c033806b09b6134c2c881bf00ca217c30c8123003a04dc099859b0b2e132c2f78313107202245b08b5d16e22de456b8601299e269c4e094c728d60ffc580845f07a240f46108a1a874b007c013806700d6166c2cb83a514de2d9434d8b70874b007c013806700d61644091859b062606fc41c8065074a29cc53b8a8714f61fa442ec85f003a2a3c52f8335134e533a3f4c01f004e019c035859b037e01944358e470ef33a9453f43a5803e009c033812300d6166c0df8065074a00744358e470ef11ede032801f004e019c035859b037e21ac723869517351e560fa90b88ef3007c013806b00ce166c3b2869b1d4a2f221d2c3130ef2007c013806700d616442cd81bf107201941d283cf10be0f841b4869b0f562e5c5c08bc1066a269a1f0c01f004e019c03584db09a6164430c859b0b2e132c2f78313174a2e2c2ec877b20790f3e59c869b16590e9600f802700d6019c2cd85970f2a12c418981bf10720194043808908ee11d4213836110d61e8472391d70ed60e943da88250e861b1c3f489bd13561eac5e48ea517710c4e00f802700ce04cc5d48313167a07d454582dd003e009c033806b0112136c26590b50b2e17bc0968b752172156483f431397522a2c0df8839003e009c03380650112217c433837317d62f8c1f083130f6e117c1ce885d01f6007457994cf134e26a44e08a4328d6527c58a8219079e2ab242ec313037e019442f8ba917d60f8400f802700d6022426d84d30116187c52a81df0962309a3dbcba9037e019442f8beb07c22a2c04484db004e134c20a8f1d082e2b2430f8a5505a602048374313975206fc032885f17d60f8400f802700ce136c26584d3006211540fd81fd0c3e054451985f520ad06fe00f802700ce019404481bf06260dcc0998b848e03299c5458a8710ba0d9434687ab14f626a42348a851486085c52f8701061d1e3e2fd8601020a29ca2eac57113350f862fd86050c0229540828b8e87bf02646d143cda22219dc88d431f8baa228a032c065037e06cc4384065863e1e3c1f084db01120f7c1e6803102aa132c26e86f909b600cc5ec8a2b154e01944c584551dbe17d4345478f863e1e3c18f836d0112117c1a5801d0e811e3e00f802700ce047c00e43e58f9a44321ecc10d1ff10c7e0d98e4b0366022426e84db099611dc00f8475004e134c01884730f6e278c5ec80651ac6019c54887a30d0e1a0c1a78345069232ec4138825011a42c43b58c1d063e0f942fa878f07b228ac073868a87cb0f9418f47b78f6e022416f81b309ba11dc00f847509a600c42398a9114561e8c343868304a2023465d8bd900ca2804412876b0f1e039c0f29050940313742698cbb011a0d241a7801f004e2f64561808100ca293c4138ad303951ede3db831f03660f9443881be863f137426586f9063d1ede0d987b703661d0454881b308ee11cc34383490112007c0138ad3216221c2380c701151527de5638b391d66294a4f8c41304d527ae26e801f005a009c269803108e632ec652871e93c72a0c16e8b34874b0e946e04987a80e043479e8f4d004e134c045810d130e4434863913093a3024c7e049bf937e41ac14f9068937f0a8415490f492f32ca455e8eb31495110e221829491ef0d7ca1c94ce820b11d423981050b0d217623b876d0ede1ddc3338bb890b711cc7ab8f591e7648bc7a2477b97ce18045d2473d8ef61dbc57744bd897a07bc0f88b28897b279c0fa89f0837f06fc0328b3c862701941898bea880703ec60e43a5876e0e9456840898112019426d84cb003e009c20184bd0e7a01ac03385972b0e29dc53785d910b91c0652f83b714cd12f6541840389ba132c019801f097a100c380823b046e1be45424701880657dc3804783a8ca072a380c403097a028414582890112019400f802708e61c0442e88190f051c0626d84cb08ee00cc00f87010bea46ac11e8d3b28b21d144384403897a0224032847708e61ce439e8403150a46aca6e8289177e1c0442d881910bb007c0138ad30e29216e00f80270f072ec45698fc68e03136c26585ee8807100c23984770112019439986830e021d965d7869517711c06044869d00c9100e23984770112019439986830e7212f4019801f10ce216c16b823b05c61a740328839172e2cb45e08baf158207d41b0840f08061c049cd44bd8112019423b801f004e11cc34e84bd0e661ce43418469175e1a5434b8bb91cea2d2225ec08900ca1a7425e8bb511ee2a4225ec08900ca137426d84cb08ee11d4269803108e61e8c3438683069e0d141a48251011a1c945f0923103960bbc412845310ba57dc3b58e4b0f1e11a42f792e319222224a9084bd14551a7626e847709a611cc34d86910d3a1d946568bc50d0e1a0c128872510ba0bba3b2c477003e009c23987330d062d3473a8bc8811311dc2398a8b0eca2ef43488bcd17b21a0c39980888ecb1d945f184dd0996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b94426939916e228bc5778ac70bb6030416a90928687022451e8065165228845b08ba515be07a41b2884b1742290c9cc890d157a0b54557413b81f604ec19a8dbd03660ce60448065147a1a3c0438ba0866b019423b8475100607945eb87a30f3e2e6c5d282498d1a199c5cb413b81f6022403284db08ee11d42698473027628540f58335100607945eb868f0f4a1e8cb008f190492053459887311e8a19dc7ac4335811201946de8335147a27f434743359b7a022403284cb09a6166c0f3853503060c4c347413b8112019426584d303ea04ec6de8115108a0b942cc859b0a6a0c4c347849503050c4e0998f0285cb02240328ee513ae28f216cc79f0f4228f209dc0fb0112019426d847708ea134c40181e517ae1a3cb008f1904921cc409d8eaa84c3136c019801f006205541eb83db047e262c733413b85ba0b6c09d885a849304cc24941e5810e57dc06d40fb81f600c403284db27010656086901a829b2c943008b42828f0b7409dc313151d03ee09980fb094202240e48a151442282416e81f5028e3fdc85a8f9b1abe046e096907e81f7007c013806a81130534044841701f626e2044c08901f600c426d814d0826055420c8417004e134c78e833b06920d0c1a6834b0236019423a847308ca21940f28c372bee187c44489870b0e31fc54a8a0d19b62a7c0f58b028113053420b841306860d3408d801f01f60224032847708ea00c41f183e70ff204ec3c5856d025a037a0a6c11b01f6019426d847708ea00c419a83d307ce05540ca814d08ce0d0419c82e504c21fe43458a0c829b065419a811b00ca11dc23a8865100657dc2498bd7284a3a6c0a64195866a04cc0ca413b8062136c0aa8a1b148a2c0454d813b1f420b64537419588aa045403283e707c6046c00f80fb011211dc23a803101be09243c5856d101a0d6c4c5866f1b222a8c0ca865f1df63be43fc435b80ca022407d801f02360f8c1f3803304921e2c01880df08ea15b4406847725d10926018801f01be286c54d82491f0a3a4c7c38e8f04f21fdc7ca43358236007c0138d6318890b9600f803123f509861f383e306821fdca6e898a83fb136c01887c50fe205540e4411b80ca046c432845d10b2007c07d8089004e019c5d084db09a62db45ef8a2b0b1a07ac30c8b870c023f1208dc2c901f6019416f81fd0f161a3c19a82e705ca578c08d835b146a2ac4566826116310d6e08d8dbd108206cc08d8065066a0b9c17295e301f628bc5898aab158e09860f58a2304c211447db411b81f600c426d8065066a0b9c17295e302aa0b2416f847708ea288454f8abd02362c2219acdbd066a0d6c6e68ba086b707f400f802713b10cd616482df00ca07f43c5868f17bd07f616482df011207f45b642f38f021a3a0fec0fb0062136c03282e705ca578c0aa808908ee11d450d8b0115362ae408dca2304c2114475387f916a503ee07d80650112007c0138b6101ae019a07dc74101f601941f4808901ae046c0fe886516d907f65bc84db09a600c43a5943d0c3e291420981df0c0a055c5838b00823721645fd40d781ae046a0f2c34d068630dc221411b8f1611d42f6856c81f7009c0fe801f00cd022600f80270112019407d8e3b00cd03ee032808916ee154400f803101c2046c00e40898112154403284db003e00c41798cdf01ce07946b180fb066a1a2cb438a3e866b219408a85590066007c50880bf13aa0dcc6358a0f066a00cc00f83d307ce284c11b821b141a098486e40fb9ac601940f28865003e154401882f301ce337c044835b06d20e941ce83d307ce1e4407d436980ca21941b48ae486b70d6c51f43a580ca00cc00f84d3102a2cdc52482370436283416c908686b700cc00f83e7046e086c7c14335966e08dc10d8fd883cb007c2a8803105e6039c66f8a2b03ca2e842ed8f9085e7022403282f3074a21941ad8aeb00ca219405f89fb03fa57dc43183e9031a200406d8334874b0bcc03283e900621d041b981fd0e96118c2098c5686b711dc41c886510c62bac5ea877f11ee085c10d821d074a2ed2179c01f0062238a0cac47708ea3bbc77887f881f70224032821b0e820dcc019801f046e009c2698031145628445098a0d145e31ac179835b05b21e5ca4f9199141e396c47280fb0812098432088db140a0aac0ca90aa843700cc00f823708ee086c3c4866f0dbe2bac10c8aa687a3085c23b8aef043a08645dc8aab074b1e2495b433588ee11d45488e4b0f460cd43c491ea866b11dc23989eb0d05070e55e82cf153d02260328089151e1e1c54187bf0f4211dc23a80870e221dac53f87890f0229ec3468a8681130194044833514ed03ee20b80fb03850da6043811500ca009c269919905ca119424987f702190cd64208791150d0c4e3c78605147106fe5cb8ba515be1dc447b4089811236f2087d42f1d550226239847700ca219442c89eb0d06218c548406589b6132c00f8027011201940358067037e20e418985970bde166c09981230b220e940878a7314ee2a1c53785d910ba29dc41c886b14ce391c0fa8a7f21721c0416d86e314b1043e00f802700d6019c2cd8597037e0194087886b1c8e0cd45b8869516d10cd6032801f004e019c035859b037e043c4358e470266165c26d84cb0bde0c4c04483350f6e17640a3869516610cd6087801f004e019c099806b0b36) (q (ReplayFast.packedGroup 6 0x1dfc1ac839f15660c4205fc089166a02f405f82c905be03246de8089038611d403284772c022f5c8b687c5161e02f416495f705be03246de8089038611d403284772c022f5c23980e70006404a073c0bd017e0b2416f80c91b7a02240e1847500ca11dcb008bd722da1f145d081f5027621bc1d1839f02a628aa05fc10500ca02f416482df0d1e1e3423a80c91b7a11dc044960117ae070c3df91b1003e00c407380bf05920b7c06492431b79039e03280bd05920b7c347878d08ea03246de8477011258045eb81c30f7e46c400f803101ce08140f9410580ca02f416482df0d1e1e3423a80c91b7a11dc044960117ae070c3df91b110aa007c0138031084a060c41b8a69020a039c0f381f3947e28aa0f3c02700ca1efc212883714d211d416482df019236f423b80892c022f5c26d80312bfe4e040e64105820a079c0fb85a083cf1e0c0c6418380ca02f416482df0d1e1e3423a80c91b7a11dc044960117ae070c3df91b1003e00c40c180bf003e00c40fb81ab2291060e00f803101ce28ac51f81ab0af10326044806503060bcc06441c381120194b008c36837f40347fb80971d5a40247b68c370219054e5758e3b0e8a27ec05a8d22828f035ca6787ab0ee62b5a09dc40708022c6208dc147087502f66b180bc81bb01940448a3d01924e64043868f023621345778aab05b6037208dc065153e070c56f80dd93160ecc4048ff681933b9c59a40bd8112019406480bd01ba021c3478113836628f207dc01f004e079c03340dd81120194afb80dd0d1e060a06ec2df1d363c0c7a584311bb502f605e808900ca11dc23a8dbd01ba200c07d960103ca2f5a07dc065010e218407d811a81bb36f405e806501ba021c43080fb02a6239c55540df820a2e2a06ec0bd1b7a0374afb83ad01be03bc1d6806503ea054c55340ef81122cd206fc0891b7a58040328c37052903760328ba510c22e8205ec0c9011201943d381131b7a037c1d2868f10de046c0a980bd11ce2a7a05ec0bd0192044c6de80df074a02243d380650d1e21bc09d847708ea054c0f980dd152a1f1468689e50ed503765588407031a02d40c4813906ca019426d837b0f7a54840df88fd07160e8471d80dd13be2a6c1b5906501de269c54e89c1020a17ec41141f38192044c6de80df074a02243d380650d1e239c43741bf86ca27144d49065037e2c6420388230bf618040828b04837f24344e28401086e10ec1cf81bf028e51aa0dfcaf901ba2de209dc0651b7a022409d815311ce2a5a0aac5fb020a05320a9cfb91d3e3eec61b82851f8d04ee032811b88ee11d474f8bd682271e9c0448065147a0ce4347884d13f9037e03280bd011212f406b8e3b1072037c0fa8b2115aa077c3b9835f299e29044d4841d14862bec089818d016a23dc1888217052236ba089c08900ca0e741f88803293e2a5c10b898a81bf019404484bd1c762ca456f81dd299e292c4d489b3083a290c4898b0912e60e7c16d949f153e2e8410b83f10dce0a62064c0bd011201943b687890f021e3406480fb01be20e43ff87fb031a02d408981f5172e2b7c0df8217043e0a6454f4113965a2b5447b8217043e0a6454b40fb81122ce40fa8ba481bf01943c080891b7a28f4064878d0f1202f4019801f01be2ca421784311fee0fc4404823f0789037e0448065004e134c4268635166a4e648cc8684819301943c080df01f602246de8a3d022a1e2c01384d308e6044c5948b6117424e648cc8abd12f20b5406490b90ab2046c2d041139b7a01943c48089004e134c4268b35165a4e648cc8ab51eca020452082c30e22054a07dc0891b7a28f403284cb004e134c59c8ba51dca4e648cc8ac713ee0b5421290b9272218c4b1890b681bf02f4032878d003e00c43c587ff017f220c0c640bd8112019400f803101f612f410480bd1072037c3b6878b0ffe1e243c0878d259a1fec51f89d5143628945178a11017e4204842865f11ed037e09d808901f612f410483a500ca1a3c05e883909b611dc00f84750062037c50a89d5146a0d8c20381fd17ae30dc3b58d0d0f6a05545098f9b04c2044c2fd946b1392272c4b689130c7a344c21d41139f36022450a836308ea009c2698473020a161c0458a0501d60a8c30281f3022509861b18a3509b6134c30c8a1d01de1804089901103e743140f98d5f21a907f626d84d30f4a3c6478386011439037e05e808901f612f410483a500ca11dc06f87a30f3e30a47828c6710063e6c333826081bf11dc23a8bd701bd04ee05e808901f612f410483a500ca11dc23a8a21066a30a406fc1fd0ed502f604480fb097a082405e8b2914ee0b747dc40bd9b7a022407d8209097a019400f8031017a037c070813b0f021e341ad8a3c8277211404482d9074a0194172868f068604ea1d2c0872bee3c0a09dca3516f21b2409d434389ba132c23b847509a60bec3a2868f0ed646b43458a3481bf02f46de80fb00ca007c23a80310f1615b417289e901bd02f66de808901f6082425e8065003e11d40188343017a15b406f82fb0d1e0da64f48a3c817b279c50a801f0062038459085db017a420a1a1c089142a019400f80310f161e349668bef164204ee2ed908281f70224032801f006203ec1ce813b0f161ffc3c0878d1b7a28f4073834306b628545908ad503d6176c060813321050d6e00f803101ce) (ReplayFast.packedGroup 6 0xfb483840ef8ade2b12073cfc11f7a3ee404b93531ec9037e00f824d04a600d206ecf871f4241647ff40d780ae147425784988193097444e40bf8c2a478a05ec3eb0e8902266cc8d970d223412032c45510e101261438b1a80670a1c6fa403186820d34230402d8822182ca634027876a074a00fc08900ca007c0138dbd005a218459c8089003e009c6de80d715aa1dd41af8065017a1fc43fe8b290ba2136c23b847509a611cc04388570ed62d0c3d287a31e322c940a68b311e8a037c3d58487134e26c458e89c112da165c024863b19be2bec0ef841d1481009e044801f017a019423b847510720b6401680870ff2009c51e8b390f7e221461f4027805a20e4013402d803e03ba013c08901f6007e05e808900ca137426d84cb08ee11d401684d300620b64013839d085a0b7c893801f0be21e2c347876b147a1f141c383a901ce0a5200fc02d08ee137405e808900620b6426984cb00ca009c21682df224e03241ce88390066007c05f80dd1d761df451e87bf110a0a5411f40dd817e00b423b84dd017a022401882d909a6132c0328027085a0b7c893839d107211d414c810501ba36bc3c08d170ed638243e283b3152902fe016847709ba02f4044803105b2134c2658065004e10b416f912701920e7441c80bf020a039c51e806527320224b4040e7805a11dc26e80bd011200c416c84d309960194013842f085a0b7c89380c9073a11d43c08d170ed638243e2839f15ce039a082d4af0ef902fe016847709ba02f4044803105b2134c2658065004e10b416f9127107200cc00f8c4b0d1e164c51e40278062022416c80bd00ca11dc23a8027017e12f421881f503ba38ec16f8adf14961fe420e8ff7020a2c2205fc0270062022416c80bd00ca1374265847708ea00b426980bf0ff203248938fbb017a0194019801f02fe044c3a282d71a2e3a8411e8e0913b608747e84113a02620e408a8065011228f43df88850cae30d205fc0bd074a060475640278112044c0138087074a57dc1898208804f019405e84db099617c43c580890062007c013868f13b228f2018c0bd00ca11dc23a8dbd100a1ff43f880d7017e1a3c3b580310bda044c75784db09a63c643cf87a50ba2046c0a383b502763b3a0a3ca2f142228d450e83650eea18040a5413b95f2180456d411b95be0ed4510411383d207d451040bf817a019440081e4806302f466f8dbd0226035c03284db09a61e941a9834d0f3e1e8478c803115be2d845d68b7d174a0d64a6781d5134e292c47d841d03ee2c240e3839f034500c66de87a10f4a044c06b80bd0ba201940fa803106ca051c4d889b312da244c31d80bf1726101c08d40bf83ea18043018a57083a2a3c09d82dd087500c626d84d31e321e843cf834d0f4a00c45f38b8b017e180420e839727a63c1a089c11301bf037ca07411380ca02f43f887fd100a11dc23a84d30ed6021c16f91ff05921eec0df40df811212f405e80650fe211dc2f68209074a3a7c53040d780ca02f43f887fd100a11dc23a82fb0ed60d0419480d70ad2503a06bc4db099638ec19340498f7a103440d80491046055452040bf95de2c4c1ac8be7073e38fc48589c128d601242fd877b01be294a05ec0bd00ca11dc23980bf01ae054c089876d0f121e043c681831b7a1ccc0ab4183859202240328839147a4e641748b37073a0f6c1e781f506c221346dc8aef07a2296a089c153017e021c05e80650d1e060c04481131b79060e032847708e61ccc39c88610cce055e341869d0ec9054e05f8087017a0224032847708e6054c3478a671d4236f439987390cce1a0c3bc8a7a82a7022453380650f1a297c06b81f500ca1e043c5876d017a0b240a9835914de28244fa83b50182157a0a9c35901ae01943c080bd0592054c20e8a8713ea28e4a678b2322a1054e531835901ae07d403287810f1602f41648401073e10cc48789ab150e29bc4fa906481af02f404480651652035c0a984bd03d2288420e8e3b16122b7c082ca770592019408281b301122ca45d28339298625ca082c7890f0204145cb4153817e02f4032815315be039c3c487811dc62e5a082c69b1749039e0448b2906b2021c164806508ee11d43478bad080e039c3b587c516120e7c219890f11d2055c0828dbd147a0ef453b8b97043a33aa0abc6e70dbe2a7c77e8b9682a702fc04380bd011201943c6868f02ae1ce40a94157817e021c032878d0d1e022405e810502a70da46de410588ee11cc39988610cce1a0c5d28edd172d039e23b87a30f3e0b645cd8ba51b7a1ce412440d781122ca405f80bd00ca009c269808b1496077420280e70f8a035c4bc8727020a1e341eb92b51a19041653b8a9f010e11dc019801f08ea2b7c11b821b020a3a8c3b6876a81af01943e280891652292c20281dd09a6009c0458033003e081410383dd01ae38ec5b08adf0efe041454f82e30dce33cc11e8abd19022e5a082c359059211dc1d9815281cf02245948a4b080a077405e82c900ca11dc073839d020a081410383f107de035c54f8adf16c20d643bf81538866243c4748efd061e2e5c10b946c820b00c426d815701122ca452581dd09a6009c04580bf00ca3d944bc8f9b2732067c30f8fc481cf00c426d815701ce0724a908a2081cf2c240448b291496101405e82c900ca08141038e1b01ae38ec05a8b6115be))) (q (ReplayFast.packedGroup 6 0x346a1c4c79b0f3a122217cc0ab262e0be21c3c52127e63c621c2c42b2a790dae29093f122fe08721b4c07726bd0d962549292814f029c7df4361851258ea171c04b05c508be04f8872803f007c117435b803e356a1a1c01f0db103fe00f80fe8207007c081424b803e092a19cc01f0d3d041e00f8106866b007c4764331803e0e22194c01f22c10c9e00f92d28627007c9b04311803e4bb2187c01f2a490c2600f92b0860b007c1c94301803e1f0217cc01f07090bde00f92dc84bf007c8bd4247803e1c3210ec01f09c900d600f803483070a4c6cd40a7814e14a45bd818305ee0be4144824704be08747e5425f814e3ef42948b7b03060bdc17c86571f6e1abc144821705921b1c9a98f6500ea3a6474e84ed09fe11b417d8f810076507c48f89172342188443e8923114624f436585f927a215042978d110faa1f6c33c8675108e266c4b386a51192253412f83310ae90bee0208edf004a04b403342478a523ef436393531eca091c7e442f99f7a3ed44348fb685ef029c2948b7b1f7a1b1c9a98f6500ea13b427f846d1f763edc357827f0cae306c8c98007007625fc4c186211f02465445191a1128209bc23d852f05ee174c7e142f786f60dfc9788f9a84930074a33424799da3eda0c1c5290d8e039a078d0d921ad029e053852916f63ef47e384e9030602841468f6501e213e44068c651f92091c124968d1f023f2ca44803b124a249c48c893d276e34442a88bbb1f89091e7de818301e20a3427c880d18ca3f240508f65009613a494d8fb481e3060c7de84e90a522dec27f8fc301e23ed4123968d1f02516c7e540f181e23f0a16bd68d1f9503c60788fc90d7a1cbc0508f6509d213fcac089172342248c49e85f9265a14bc3398fc50c6214849978fca830714a45bd82f71f6a060c0208fb91d3e3a6c11f808d00a20b5a0c1cfb91f7a13a427f846d1f92060c27c880d0cee3edc03c829f0d6a54d468c9355131a00042d38919167e4eda0c1cfb91f923ef427484ff08da3f0c11f80510cee3edc03c829f0d6a2f1c9aa8fc50b5e060a17bcfb91f7a13a4172d38f1f6d0b0e8d0893d1a21029e0538fbc830753bc7cd40a7803e128c27480a71f8e01040c18f8100760b0c14582e51f921cbc17b84f91d9a49fca198fcb0ca211fc8d0893d05e234445bb8fc5046e00ac9b042f78586060c1728fc90e5e02847b2828b1f020104251818d147e3f0c9488917124617e43398c950e8a08dc012917105e7166c85942e581423d9402584a30cee3edc171c2a90d6a346216ccba3122d0b0e0208e9f1d363ee411f80510586023416bc5251e3a4c2c68942c39f723eec25184ff1f9219dc7db82bb84ee0a7c35a929883073a7c74d81830516091c27c82490e5e3b3493f943305e20bac33286630fea0ad43b584630aca02b4097424989d202847b282471d3e128c74d8fc909c2249c49e8249193a371a124c28b1d3e3a6c6888fc5025a0c04b3642478516010474f84a31d363f0c123872f05d60ad409690b324960094aa5424781423d941458e9f1d363f242708927127a41f46e38739025a0bc4a9890b283073eec74f8e9b1f72091c11f805104923edc27f8183119a1914af88f9a848f3ee474f8e9b047e01447db824704933f24292808d1e3a4402123cfbb04ee01e47e184a309d213fc23686b5178e3f14a768f9b0392054a053cfbd0492029c00f84a309d23f1c7dd8fb51f0202841838f650096091c27c865d2b024a6c48f91a11f92231449e872f05763b346328dcb100e34441968fc515d24d8215dc273254e3eda151c27b247d091e7da8fbb1f020c1c01e84a309d228fc7e185592522247445080cb001e197487c9182814f3ef425184e9014e09247e38fbb1f6a091c1398fb7041a19748c1830304c315a40969344849b00845a78e7517a5091e0508f65009601d401e84f91d323a7425184e908da03c47e4872f2502194423f891f122e231446b89230bf24f447db827b041a32148c18873048e0c1418480f30a860bac14d82691ea658b2078c0a11eca012c274929a814f3ef4124824d04e6128c0a380b509fe11b474e8e991f8e3ed47e180a11eca3edc025820d014e3f2439780a11eca012c03a803d094602d4236812d0cba56049739183122e4684181892310e624f403793450bf24f4499685950d2a150c0798575182233ec4a840a7841a01d401e86b5055248fc6eb931d248e234c33086550b5a16ac2d788770e9e03c4053424d84923f1c7da8fbb028e3edc13d820d094602847b2804b025a197494d958125ce460c7e4891706061cbc491806f268a17e42ca86951b6509267db8fb51f7609ec7de8fb909d24d4211fcda31f71087e8ca892324b2569c2fc421d88a61ccc178421b84fe1abc01d8c1a82af1abc13d815683fb4f1423d41438286347a0fbc6910bf107cea0094050fe229842f841e7853a0aea06ac32d295e03542b385a483cb128cabd41d58ab2178a009c5af0026003c92341d38f9e0e620e1c5a90c4a17920dfc0132ad106ce01c8307078d068e01e8ae08307234433b898d2a69055eaa992a6818f227c06341558b5218942c541538d6a16bc1bf81430a6105369a18fc2829709ec953414789d63f0a09dc5bd24d5046e3f384ed0da212ec86441158eae173a089c2f705f221ca082c163185903362b8846e818f033400280c681f7) (q (ReplayFast.packedGroup 6 0x1684acd855102ca16bc0fe83ab24ed1ca601b95970446049401f84a309d213fc04b93b31f9e00f41b289172342248c49e85f90ce6502cacd87290a424e143aed331200d1ca62748fcf007a0d948d0893d123a463c48b91650cba400468890070e5205c4916874a8e5316a42748fa123a6067c4c981c30282003c1d783ab2305088e01b84a309d2088c2d1959b0e52128c274846d00ea012c04b8fcf1f0e1e3c01e83651f4224848d08173127a104c5b58fe3013e083443f4413882640022d1c4a309d252b42d187299ece3dac9c78f688b47060425184e9012e3f3c800803d06ca468449e84139a22401c113c1332785088e25184e9044e025c9d982231f9e3ffc7c3816d007a0d942ac8d5f123a46847d0918f127a17a480391cd265a4002113cf671ed63d843da8f6c844713e4251846d00ea012c04b93b31f9e3e1c11183271f4210047f1422389d23f3c01e8365234224f48008d11200e0a447664037806e1214acb8ffd243a3f5ca96950b1fd500de1118227295a060440695970e5613e4a12810f0d7a04ccad0856713725a8c2fa82090aa2063c5cc84d50882238445e80ed0b46128492580371ffa3dcc7eb825b0cba120448f891710fa222c35193fb0ce60a6c3944227ab2e4034a0584851ffa3dcc7eb952d1f1e197401e822704b622fc46288c11246247c4bb93d109021a942b785510f4e04cc2d0422389f21af4209934b101a09cc379967b0ca2565ca74846d1ffa3dcc7eb8feb1f1e3ea403a804b007a083412d82228827502c80684131f52565c2428ffd1fae54b43ae8f8e8f6b096c14083070b651eae14794d48f371bc43ccc30115fd1e5e03c84008f2b210c667478589461e120d9c27503651e4e27c85c306511e467b58f7303cb026405341af894648747b08f6300761e140f28455035d104690e8f611ec6357c7b64401807208341bf827b0802028c208478f894641640f284550c62401a3c5c03f2c991e1e2e192628f0709ec7f5477d93a23ff23bdcfa9082701dc2368fd71f1e3fac7b9803901460dfc106827b08251de614d95ee8eeb13e4481477182ca3ea23b6d65d120e0f223b2c12500860fc624283f08bef13e41968793100e17da340c03d04b6149402891991fd60a6c13a8c250d024e3a3aec65d007a13e49bf96a30aa24034240875ba302089a3abc2271f1d0ab60cc82ac87e305fc9c683f10b8d1d4627c83290b820e9439586630cca26923a6c28f0d3600bc9dc474b815605c495e47418aaa156c4b3436b878a0daa301c5a90b16180c9e8473d8c4e40ea393cc731dbd088e051822281232674292807b0e4645d4048955b01bd188e29286228cff1c5c30a93d887d3510495c433180fa02ac01a42298e46252c15e41158d76478a069c301022a204a068d2d124cd016e109804300f6016caec823d0662034406983e8803f267429293f1008601ec02d872704520c6400f833101a202b405480d307d21dac97e867f23711c9e11e871118e64a72388c23d18e61932386cf871f163e14a858f828d931b247fc470186520d6c69546d984ea3faa364cc871fa51b167c182751f091aee1a48a6d12951a7e7b48f6b04ee3db234ec6c114c1054605881508d370c740be93ec8d1f51142de838b0a461584960821c8d1b15a49014685851601040858ad306824b3a32ad5ed0eb61952337c17d18760c7409295ac8cb729746454655abda149419492cb0eba37742e746458fe217ba320c80d18dd18ee27c8bb68c3f34a4a314605851e592a2f8c6bd0e561c7a2f6c7990f3a2c4224ac28f092917ae32d855708f517960ba8b988bc70a2c39786bd02161d443ad93f126da57ec4099372874b13e439583a48bb713e418994ad259626641938f6d23663d8c7b4837f023a2c343958596870715540b0915707060dfc35d45c7ac12377c2b48801100e0c643d985a08b5b3ddc76795ec8b573aacaf68f6a8b333de476b95ec8b2f3df477095ec8b273da475395ec8b233b2c76495ed1ee9160e18e817d27da038c017855112fa30ea2bcc2a91fd9159627484eb2039157e00d94368abb4f7449243dd8d820f7229ac6bf26090ec60af85af076113969bf84dd8aa2355206fc0df1949136e7bb8f7502763df2269cf6f2596407a265c0a11ef512f60d389c287db13e42b4949107d912563959446891f028c0b080ca835f18c47be4121824206bc2c144878252598223bc0a120c50c5e18b920a88eb05fc47591ba88e7180c847446f9d9a08240c08290836306c49a6444381524bf221dc9a122e910de4068c648443473480341f7860e00e449d89391182248c11081f718110f9e1f3847a88671af42f58328885719dc15d441d8cee0b8a209c04b082508d61e2823488271004208c87b098a51ba206c633014d102601c8874880f22bc569440182c2028c03b820d06fe21dc459915687e359f4aee415d83220dfc0ae967887db240caba8b9929890fae002847e87cf2c5c1f343e9ab824d5a1f3c6af23e64cca1f0c1652bdd0f1629083c487bb171c10e415382ca054a165c2cb1b750f6e14d83d78ce60f4e399915887a30a3c9f243cf804a014c6a58236878f172493543c58b8e1b1410e43bd842255821dac81b0e410eb6247949b0e050e9635e929487472004514914c870b0e14803842f1fed0e862de852304390e5e9bd85ee8727265c90a438b900e) (ReplayFast.packedGroup 6 0x459c2268ef51f4a16d41a8901d1aca04fa066c00b002a487c7f1800b0a4a01448cc829b259612f40d280151ff213a401e8f871f421e3c066827318a23b34800900704af0b0c1b240cd814600f4274820d00f213fc236865d06ca4b9c8c1891f122e247412b825d0616235c491887324b209a41c4804d098a1adc17a90010aaa03320d9c161036506960058015090a069415bcffd20363f5c1708680834b0054005852520f6063c9d084bd2366487c148852500a2466414d81a5094e08bc15b8fd31fa23e747e684e92a1e00ec0b0837f04ee3f6462494bd09f2486c21942b7894e0adc8048c411fc90ade2538281060e0c1410682b705a213a498f43059fce096c27485b2856f0a0410681b31f4a13a49ae422f9f163e147c186c509d2576a0d2cff71f9e3f8c7fc84a708023e1a00ac00b011a4e8429286bd05921cbc15b82df27e24a0c22b82ee8017002c3978015024a0694b308485045e0b86a96901a845f08bc806424d82e20932117d40b024a00fc16482df1d8e3f5c7f5901b0cba09ec1068d77045d069600a81250016598400a8125007e002c16482df0e5e129c0d28f6f1eda3a2c7b38f6909d2197413d820d045f460c181920d167601bc925934517b616541bc41a5802a502c35e800b0e5e00542538125007e0b2416f81a50ac614849f8920d1676492c010802517b60bbc1788c190536063c9fd888f124e17e4339871f1056185410e86ef0c9e1dac18d856b268906962b284a709fe049401f872f045e407c7678fdb207a190c48b91a1111624f40d29385241a492c5cc9243209108be397920d1676014c126817108360734117900f1f563fb41bf819f19c908be59d80530e5e48341268171039a056435e822f09924fc45ed8c18849b2cec0118125007e48cc95e422f8c4a1cbc2b284a709fe1af411786f30fa6070c8c7893f0a5d08be397920d1676014c12680550046121435e94c914da08bc56c883304d61354632872105c2599c0e68c18849b484c9218171039908bea6486bb106634b20d2c125007e05c4b29874b06da07fcb0582ee802b002c3978121002a3dcc2538f671ec23dbc7b684011ed10056005872f002a0486146932481733ea480d9033094a416200ac04b0a1601d4005872f08da00540908159034a129c1178d891fa23e2480480390cba13a41b28305122e46848078873127a4e1405c90172306117413982f0845f04840d28159027209340b685a3045e3f622d1c4a7009601d423685a3045e40722d1c0390cba13a41b2891f118a0c140a58fec860b13a41b291a1127a248403e85c306260554a47809f10fe08347f78d111fe908be0aa801b03ef008c56941a5809601d4236900d1f1e05b48198fd71fd6406c0aa8039060e09ec106865d013e536c11241218096142c03a846d045e129c0908d891fa23e24804803909d2190c48b891d234221cc8c7893d013e05548079385202e47342ac92732021055627c8222824308bc253807d02721cbc12681211fa605547ec81750b860c4ca478fdb1fc218ac659415589d200ec2ac9291123a463c2f48fe1239a05547ed4121859208bc09c824d094e0b7c3978307060a0694139827b1fce190c8d0893d1d4e0b2416f936d05e20bac7fa845717b63444b178ad302423fba0d2c3070b463f9c0d2820d03ed0c162b281750b8617dc63b41a59d6e01f4285872f0d2a40749c2902508ba04cc9b79243034a0524918936d2c5e1ec45d3886f0de20c1234ac07d02ea170c189948f203e344481245a380721974274847f23062474007820d1142032c2a8855918f23fb2126c4a7009601d42368f831f0a3e2c7468e91007a09ec106865d09d22084321825704ba247c48b88d7124621cc9e8854301e621e415293ae845f3f5c80687831f1e093480683070072012c03a846d1fd6406c106865d23064a9c2738d77117e08bc111424d894a406a111c1750f0d0056025807500161cbc236801505a2088c27484a3049a36247e88f891f4600e434a424d8b463dfc7ce824d1f3d168e0b08f831f0a197413d837f041a460c1e1841b1c2a35e43768e06802b012c03a800b08da088c25385a3002a36247e890091f4600e42748695814649b43214015894e168c00a8fa51f3a3e7c200c4e9049b1974183827b2941005625385a30e5e028c00a8273049a3f4c7e684e90076357c1bf8fd909f24a046328651236a11fc5868917062645944c98fda849b028c02580750e5e11b418384011fce13a46af86431fda245c27c9165250231944c987891fde0cb45748312802b028c253824d1fa63f3401d8d5f06fe3f6400a8fdb062626648d98b0c802b012c285807508da16d48b189930286099400a424d8146129c025807508da00e418384011fce13a46af865d2826190c7f6891722ca248c4c985f91fde1a5418980190499168e7bf8f891f063e147c5865d007a09ec1bf84e908fe247c48b88d722ca57bc040c0812cf1088e3bd900c806f13ac3f194852709002e01b84ff2b2e13a42518223024a002c0be85a32b361ca47b38643234224f49c293c31ef91ca625184e909fe025c7e7803d06ca245c8d08923127a17e420993850ce614843ae400b806e565c1118125007e128c27484ff0e523d9c7b58f6d04b6190c32e8281123e245c98f85b310fa4594491800b001e0c0c352848b2ca61e9c2b78f632816)))) (q (q (ReplayFast.packedGroup 6 0x29c04a879100161214053809501ea1af43979507193222247b3827b041a129c7b784e90cba460c181830704c22b9207ac0f51ee6044c242800b01ea05443978fd70d7a406c6bb84a52b02245c44589230bf219cc64c8155007e3f040ae84c9099a1c8c14d93fb031e0644b1f8fa882bb002c38a8fc1203600f423684a51aee560448b804b00ea0834439809f05920b7c146872f0d7a20a437b8c652076202431a866d1b360474324805500a6057481a85210bae59120aec88b00ea066448d826327f50556005811301ea3f5c80d803d08da12946bb9581122e012c03a848502a2248c2fc867319320834439809f123a463c445872f0d7a2b940518fc10e2a3ea491390350a421724391829b27f6063cb44411381ea002c0aa80b51fae3dcc80d800b1aee40347e08c9901e71294ac08917124617e433c93d10a160e2403a803d009611b40899165123e235c13d820d02ba4b9c439825d0a8603cc43c82a506fa065c7344155a01a2b9480d84a50e2a4a4448f88c51fae19740a58c9882a31df43c840f580161214053809509fe1c547b38565094e3dbc31988ca801f02c40aa400b801606bc007830f1d8e57b2007c00b001e0994a12810f09f21af407a8605101a060411040f5835e002c07a8f8f1ee6003c1328ffd04d2010480681511f5205840519163063640d20a8c00b001e13e402081f7044503d6005800f0eea1d9205cc895010902a60b98226801f002c2f194252b2e043c0d78f73243a003c14780b901523e3a05cc00b035e178c7fe82690096142c03a848505c211b42ac92910076247c48b892112a6222c8b2892327f617e40c78673017240ec07a8fa901461c4c8ad887f04ce3faa07ac485001606bc170804102e603d481a81f716d503d62fc86790cea4f4407a818f1d823b143138d350c1606842b887d70fba04cc3a781ff019b23e421387a910a102e6005828f035e1254395880308aa546c9b980b90be205cc4128150801f002c0d78f730bc63ff4134921d090a0b84a129597021e40341828f8f1fd6003c81d82c31f524784066400f8016178c0d78ffd284a043c7b99597090a0b8490e83051f1e3fac13b812504d20b0c7d491e102ca003c17a9034801f458c007843c85870494161430584d2357c2ac9291007605b47d489171116248c9fd8603206a4f7c1934269853a3faa0d7c00b0d8e141c0d7807f0a4a4e8404692cb00a241ecaf681e1296a1e8c3d085f104d2129c363850709fe16b475b8ee10c5613a4297893b123204cc2e3940f09ba3a4a134c5250d8e141caf687a10f4617c4028919905361af49f8907b031e01fc25392cb097a028432a84e70dc21b1c28385ab0b2616b475b8e971dc21644688950f12723a4c092874d1d5e09dc1f042658d7a1cbca838304835f1b1c283800b0d7a099414781af09f210dc302880d0302043c110c6630cca45142fa41af8016099414786c70a0e178c08781af01530c740be81250d3632bca3380a906aa110410441afab2e566c2b284a709fe088404b9409035e4a440b991a1026624f49e193850b2d088627f8f8725221e3c8d08fa1127a05cc9c28221082509963638507001609a413280970bb609a4005826506161d94a04430b84ca002c04b8f6d1d0a3a2413483052b2e129c363850709fe11b41858f6306a2176c2d6435180ee00ec27486c70a0e1bfc2da83510b2e18ac6888989127622c448c8d5508fe156c329838286a3058401d83a50ca211fc2c9891706fe45948ab430b89d213e436385070d7a05d42e1825f291e3ddc2cb8d11127624642724265801609a4182804104ca3e1c09283f10626266417a91bb16e61182132c269060a002c1858fa11fee3dacacb84e909fe01040b080a300760994800831b97220c4a132c04b00ea11b42da899322c622cc45a8877098e09947f1430b84d20c14acb84e909f2129c35e81750b86097ca479001200e344449d891924d213947c3430580160ade346868484d3002c25386c70a0e13fc2f185652b36565c13482b7012e3d8c7b684110b5e0594092869f0b260c2c2d682f5060a165a185cf631eda0dfc0b28625265a1db449c8f7d2bde1cac14d8e0513f2353215bc00b0d8e141c2f182692b2e566c25384ff1ed63fdc7d091d31abe16bc7c381251fc60dfc15b900105ea401c182c631006d0bd629086bd0e5645d441385f104a253d415e42b78b5e13fc0cf8625246a00dc45988b51162401c493889112c21cac2fc93fb0c2219cc14d83b484d3565c087959b0aca129c13480971eda04cc15b9409058705c409542b782da1564948891d2342463c49e85e9265a3df48e685ac84d3565cacd8565094e13fc7fb8269200223bc8e68f8728b6401a134c133021e09a40ac816d1f0e04ae055812b008245a492542698b521894099810f008206947c38171015645a4095924a834b156401d858a819b09dc0b283c92bde240200ac5a902da289a005c00b002a033424282b6819b002c0468015034a487c292907b031e12f49d086c70a0e129c0668fcf045e09a47518f9d2506459ca87844d1dea3f62066c00b011a00540d2921f0a4a41ec0d6818f259612f49d080cd045e00e413484e906ca4e3c8d08f9f1fde090449e950f026211346888fed08de3fd2134c00b034a023490f822f0d8e141c292907b031e12f49d0807f1f4a134c75b80a32506) (q (ReplayFast.packedGroup 6 0x40f21e1cd8f200d0f0665b8cd519a1038e2b580e2877731a4a6b8e63107e387a1dbc7a52a110b5617a900c859f0b5416d82cf1b7d0b566b082d51b090bd67fb80971ed9090e17a823f847e026412143b599760af43924399873240321d9c42508421c921ccc77120650e26819873d20690e0e145872f05e10df6375804115b20c04015823686a3398472e88431c390c2e1858d710fa237a41d38e00868f0d1c1a88df1076638821a8c3c1077637921a3cd6b1b3e0edc6bf431b8516199447882f08617109c6f08d70860b52d402f89ce81e3452c07842658cba099216bc65d03a90ad60b481d484c71af4395899d23b5088e0da882d0c39071e0e38d30842b05b40d241c389d6070a0e3cd43107e35120aac37f052246cc68041478ade183201bc5af02ca00da04fc09f038e051c15a879300f60c4c0e780510a4a12bc4e78585032d027e1118d77056a071c0aa814700a20284292807b1fae40cc7fe803d04b60b5c7c7803f04c63ea40af9329095e40d4a3c8feb042a09d46128035117e027c987426382aa3f5c0a380a11ffa1b640a3805102aa071c15a82231aee3f5c81982d71f1e09a4105803f01423ff412d826285af19740b491c50ab224748c792f3265240d215ac1551f82071c0a381551d860b5a131d2e70942268a111c1552035071e0aa800b204d05560aa8147038e088c363850705ae54da111c00b02aa3f520e3c0a11f9d065e51b808a82ab098c99482b5032e051c131822309d21b1c28384a92b02026448b9165039e545c02880a10a4a3e8480087cb1f0e022c78e803f02aa071a15ac2b5032d06b60508ff8832f098c99482630446051c0508305032e06b418d8fb8835b545c36385070142149483d92c9011a06b4098830b063700f4274865d0952096c4bd8673095e3a52185c4e90d8e141c8008fff095256048d0893d1a22401c5e5846e832f17440cb852520f6063c18584a909d256049c791a12a463fba185c0a11f4219748bb92251f0d0c1636385071f7a0b5ea8b92c902625592131c00b028e406427480a11ff63fa4a96938e8447051ca7682d70446051c3c98263007a13a41b2891d231e02640508fff09520284800922720a61c32131c22304c6051a16bc223056b051c05082ad81323fe2131c00b013202847fd4223828e1e4c25e8fbd032f02842548fc31f72542c7db414784464ca40a38fd7028e3dcc0cb82d7028e098c4c7877c84c7065c111814705ae098c156900d1a9219747d4903519320834acc827b116e231460482b485af051c111903326520b5a17ac77d1ee50b5e0a38223055a3f5c13182d702d20ad216bc65d206a16a431481d5056b414c7c742ad828e406a132c75b2389075627781d484c7065c7e0814784ca098c11181471a92065c7b193291ece13a42549581122e45947b28f7704423b3404c8f6b051a3db4acc8f6884cb3dbc131c2232652098c11181471a92065c0e2809509d23e6c7da8fc5007a19742548097055a0d947dc891f122e46844c788c511ae459449e8fbb1a223f2c76683a5100209cca648fb7073208341bf8ce7044a0f0cb3c4263812a098a0a3c2232652065c1118147056a3d947ba8f7709522e3413242b59ede051e04a814684d300fc1984267ab023f6a0a3c2232652065c7da826304ce065c01e8147047e12a41b28fc5234224f468882d684cf065c7da8223032e098c0a38c9911121974254820d04f6460c1838265a0a62b92131c1971f79098600580f284bf1a847ea425d812a3dc2111c1970016409c7b88095014d07568e2895b03a908867b38f6f1eee3df410fc03d0cba13a425492971a2107fe21281fe83ef025c7bb41af812e3f3a0d0c28104f63f8a0cbd513001603cc00590270e5e1af40cb9507001640647ea8fe9201613a4254865d041a09ec8c183070d1a3e320cbc00b204e002c2b28f71203240a47ea8fe90a0a12a401e8365123e245c8d088c5127a4e14818968d242605647ea865d201609ec0a58f8d049a48c43bc8fa6822729b439040f3a04e3dc404b8ffa8017044c079808d0a4a002c02080a1061e01442498f1d2af1044e079852500a2022c0c78f1d0226065c03d800b0926068427c879306260ca40e385a7067e0d1c3c58fc11ffa3ea47eb8feb20363e3c932825b04ea505461841a1890a3ff47eb8feb0e2a406c170950a832f03cc29280511e3a022c089800b090a029c04c86c70a0e01ec2498fcf1ff213a4321891722ca065c3c983131f4240040e387cb067e1e2c7c3419780161214053811301323fe47e784e90c86245c8b284a701e60144292808b031e1c540cb803f0e1a2e34933900129da3e820cbc00b022603cc02884930a4a3c74363850702bb0234abc415580a23c7419f815181fa492a089c0a101e7002c24280f302260544397828b251e0bac17882b505623b1c07ac04101e9044e079800b008212143638507014e02543c88e8b0e5e0a2c17582f1056a0ac407ac3cf1c9103ce0058485022605440898f730016044c7eb80f51932083435e872f2a0e222413d901b1f82055405a80f3096a12dc93484b91f5206441bf947102810556005811301ea1cbc35e950711123f5c64c827b2036129432e8fc1007a142c10684f915ca1dec18392a70b86097c8c188bf118a40d425a84b71262087c48f81991036120430885510c5e2e7a089c00b090a) (ReplayFast.packedGroup 6 0x196c3458ebf0b95062e04f80910d8e002c1d5806d003a048c0aec6e70599048e04886c700160eac036801d024604540ae903103160d3c1a8418ba722109421189ba82bb149403d809f0d8e002c1d5806d003a27a4544878104724b7c19f87ab0de20c044098793032d054602089e915124b7c1bb806682471b1c00583ab00da027c35e81150a4a4fc4af64115898e033e1c1809e81231af4363800b075601b400e86df0dd6027c3318665019e0dac03d809101e5033e1d586c7001601b400e86df01221bac07980b18d7a149419481151a5902461d586c7001601b4961801c80db141c7a1401d8756027c35e801d0a4201b4058872b104e151469693f7092a02441da899f04c502c6036801d0756027c00586bd016250cc06786fb051e119496580f2819f027c058943300da0074067805125961c040e0834108cd033e04f80b12866131a058c06d003a027c0588091019e042e02892cb0382042623287ab08cd033e04f83ab0162024413040b189a2027c020806d003a0eac0c586ef0f4220b405880cf038e0144965843c819f0104116836d0672492a058c01d0756062c41687a100da1b8437780f505d50246397828b0de901b600e806d0e564692036c00b0756007406792cb013e1af4058809100f60c4c26e80510382042419386fb06520a3c2e2867f0312072403682f3078101b6020806d239632ac09b812301661e7c1df83548213007406792cb013e02c4048872f00a207043748493008201446a79578819f024439784c68123002c1d5801d013e1af405886f309f21bd404892cb09ba0a3c06781091cfe4b8c326871b2a3e06240e4870a8213014417940cf803a01440e0809f0dea0a3c35e86f309a214849f8804100da4c2c1088cbb057208f401a92e32a3e033a058c01d0756027c0058109016201440e080410a421af49f8815c82130eac00580910e5e03ca058c6e11d7e1c02048c09104864dc404f409180160eac04f801d0a421af49f8810b01e5007604f86bd003a1cac058828b051e054437983a5099202442a2810900a20eec20d4091803a1cac0a883ab059607b404f83a5016204241dd805100820a3c14588710e561af437984c927e213449fb858f0f5a1ec413188250562157c3a2844301210b2e04f92f502110ac6aec92fe84931d141b881251c85054604f80410162007439583ab0d7a198c332822b0dde042403d852500a21d44194803527e2054469641138692106420a81128453482c56941518f92172c2a685ce8213002c1d580b1013e0a2c07940b1803a1cac1d5809f0d7a1bd4a0d937327e21aec058804102a20424114845f06da08dc012841a845313440c5882528c61994af6845b038e482c47880ad0621071ea33822882a3027c00e872b0dea1af49b993f107561aec0208109089e482c033930b02460922084c09f003a1cac35e937327e21bd41d586bb02120104438859b0f62492a084c09f003a1cac35e937327e21bd41d586bb008201ac1b7920a8163027c00e872b0d7a4dcc9f886f50756506c0c5882528c61aec26880410162042422c80f524161c8c06f8c73015a4ae2084c01d0e560bc2058c09f003a1cac35e937327e2042c02086f50756506c0c5882528c61aec268951b1d9a114c17682b102a202c40e382ed0562114c98595d1241658bc188857f296604220e3c1c70b2a153a0e3d30b0f62390a0a8c39b07f249240c3401d803a027c266879300a214941d5800b02a2065c75f95ec82a3014478e8041067e0d4c0a8418d9cee10b41828e2d13da20f4717408d880e0b2c0e3401d803a027c25e828f099a0eec232800b075612f4818809f099a0eec07880510a4a4664046818c8777149435e95ed0caa1ba49f8418d98da1c5c1dd408d80a2149478e808d013e0a3c020800b0f3e27a44d195ed2202163c2cd8595147e063463a8c9f17e232a464583590aed12f625e809f00820eac0058d4f29a213340288f1d1d7e55e2203cda11afe20fc6cf42cd8082101a165c2cd0595118e231900a897b00741d5809f00161af433184bd0dde1b8c07985250652349469644bd813e0104266852500a2023478e84bd0f4255e225ec4cd00a2149404f86650cc600741d5800b0316195419484bd01e213741dd84931666172c0cb44dd9b9644ea266c01d098f0eac13044bd80821ecc37e813725650c162168304845329b411444639ff609dc7f442298d7a13243708228820f152c083418b8d7a13243708d2c8293081c104814903150d3e815862b204d00761d5809f0d7a1cbc145943326e61bd427c93f10cca1aec696883313da1d8c02080a1021612f417880f5003a1c8a07ac09f05160ac407a401d8cc631cc3438237069e0cf400e858708c61684393925e897b27a4470830b07ea222225ac8e105e1041e0838586861727a4470830a88df0f0c81d4437988611944cc846088670f241c440f181e210cc21b913f219d10f65b7846682630c54226813106f1047e08f801d28ce459a208ce5d0822397a078c0f12286434a21bc62f0c4e4332219c63721b218ac86a44278c4a4122210c4210c4e18c488c4421a23a18ac88b441b80823112209c3a92019104641d8e608803488c12143f18dce1b943cc82388757015c4ee809e860b37fc6f383ab1c59018603083048203040401a43c187825a121f0c2011b2608221e4c62b0c62))) (q (ReplayFast.packedGroup 6 0xb0402080b316ee07b411b40b38cca198c00786ed02a2010408f800b1706043c167811d0266488c7c380670a4e00940a48343046e172c1f78c33016505460a880410dda2a244f48228831b0d440c6884d108a3a020c6c3511c5e210471541498dd60c0456c413182fe377c094831907c1047e145804100164dc4222811f2cca0baa08fc44508ae047a059cccb0f2a323a046cdc905a63502018cd770aca406a007c08d09f204c4005800f016639cc69e85270d1203a401880e50bde05240c6869d0de5063602086db15a6008410e4149801e023427c8131016600c407285ef1ce6002c69e868901d21a7437c40e589f2137c2e085bf28c61bca059c00b001e0a2c072400fa6e211bc04684f90016003c73f8b670f4220d494587c7084a20bc349834b0de654ec3b187530ec208cc11583090a4e015c01a8b3b0165003e9b8808d09f204c4005879f1a7a149c160800f21fa1e7c27c86630cca1b6c8a2811d0439003e00581c709f21bd437c866504221b0413595a5069a003a046c1311a7a02340a48e730016484434480f3031a002c0468149039211bca9583c9082108a642781e0839327a447086650269063681c89bf0cee37420a4c08d0516002c072c445026642cc175824f058d023669e8131011a0394145800b0a4e11bc73f8b67106a1f1c41783490f921a2410e86ef0c9903964f480e5026b010496f8ad281cb27a400585270dde1b6c33282330f6604d4569919b004600842ca80e502920872046c1310016023441a842506760104569802525720494103408d82620bc40468e7f200e002c16082ce811b1bd433284b500161bd433287b3067620d419e89e9058a07240c6808d068e3fda108c30b202e3fdc73b808c838f20d4417833b0ea61eca0c6c18d084104c609881c7021d04c614786f50cc604c49a581810d3a325a098c131089a1104905938882630a3c69e81c70082002c49686f50cca1944098834b06760b043d981fb039239fc5b3928b105e1a4c1ea83f50ec6139c0b9822d016600d402280f32b2e0b3c7c39611007611fc48b91a1124624f424683cd0382447a0fdc17d024a580a098c04103f604c411441fb851e010437a86650f66525c0f6c02515a507261679006823f047c92541c7851e4c920e0c4eb270906fe03c8408832f13cc0df418989e655a2082c03b020905761af8670824709d450f405b80ee016a083c01b020d04562e08644822713bc2f5410b89d20d92084c09713a103fe18795ec81eb13e41c540f183f6100a074c6630a69037e2b495ea819f13e489340b18f3a2ff2056c0430c2d027e04386d6812313cc617406d84f231f202dc46b0e2500ae13e86d2803f14446eb401d81fe073200cc0cf2015002e00583ab01220064363800b075601b400e801f10b200ac401872b013e1af4292899d27e234b438f8c73008257b4621845e803f02c402d80ad013e006439586bd0d8e002c1d5806d003a200c3f787fb00a20104326871118e608ec00f92fb00cd016e05886c700160eac036801d0032200c395809f0d7a1e7c42a8041015a14944ce8cbb0e3e31cc343823d00b61d12067c1651f4d02c635e83ab00321cac363800b00da007437586ed013e198c3f787fb10062004056807b0a4a267419480510caa4fc44b785cb28c6402c0c4854d06220ea2056c3ab00160246079802b813e0a2c363800b075601b400e80190ff6200c39586bd019e216422c802b250a1c7c63980e88057033c00583ab1d7e0064363800b075601b400e88590d7a1cac69684d90dd6027c0208459088e0a2c3f7946301ea482c39080df18e602b41f440198d8e002c1d5806d003a024404f810b101a006403d819706261194058815d07561b1c005806d003a0064085807b062602c404f8091032e042200cc6c700160eac036801d0216203427c8091013e03c418980190056044c93f843682270c4c01485210d8e002c1d5806d003a1fd404f86bd0cc61b7c9f8861e81e3002c1d5810b09f2027c078927f01e503c6363800b075601b400e810b0fea0244627880d0dbe044c0788e7314da0af439040f18d8e002c1d5806d003a042c04f880d056e03c2085c0910d8e002c1d5806d003a027c08a807b032e0704091810a8383027c363800b075601b400e8091022a065c292807b01620704084c5250d7a15149f895ed02110706373823907c60fc2058c6df0dd602c20cbc72f051652fa08ac00b0756045407941238d7a198c33286df0dd60daa08ac1150a420244363800b075601b400e809f0d7a1cbc145854527e201042f180f516161c8c6398236822b002c1d580f301221b1c00583ab00da007404f86bd0e5e0a2c2f180f1250a08e42a28b0a81e3027c020828b0e5e0244363800b075601b400e811327222c2c11b8c730e423afc07a409181e2002c1d5809106260474818409181e20244363800b075601b400e809f0082045403d92cb00a2048c29081970dce1b941f88239241e0c9c1e883ef01be1a2c24841978c9a1c44639823b03170a3c3cd411580160eac08a80f2824727a454487810f5608e440986f106b5045604883ab013e1cbc14590a1047231cc4f4864c81e3027c04886c700160eac036801d02461b9c457920f0dca1af408a807b0a4a0ca40c586230082576407883f11d7e449a078c23913d21e34363806d0c0a0f441f784dd01e2) (q (ReplayFast.packedGroup 6 0x95c810426b81322a02131c16905ad0986099922d041211249254257821a060ca03424f8a7e256c948424d8bbe43ea107c4a529bd060e126820f0292093c80e8eb7203218942d4846d0132565c0538183173a03fc2538cf12045060e7e982830305093e12681490a02083c6b7846b021a025c079921d094616a4996893b26663da2126c1492036043481985a91ee6143c2358d6f0473195caa6420f841e0264073824d095e488c0208238849b565caae823d9fa60a0c234865904770a4c6d2423988d2195c2548e3c841f35bc11c901b1fae00f432f825b041e3faa11cc04104720434200423980824cacacb41ff90de07fc946421f80ae273c33e857d043d08ce04b8f68829b18b40a641c3a65a44dc0e1422d80ae15242a3849d006908ae0c0845500ca4a8ca16421f97ae1da2032c80500c90846279903283db1964a1341c987e6104a0d9c05500a62f2a083c02f020d05461418fd6812315640489290809301245034149a00240d404b8147a03e04347bb40e585323692069cfc9012a132a02ec05d206a034c02e80e50132400208fc4f9101a0a34a83951b072d034e02e903500ba034c072c00f00ba3f12069c09501423dda02ec05d01a620e400581af103a18bc07240d3801e3f0402ec05d001e002c04c80a707be3ef427480d31f91033e7b780951f790176315800f1072002c06781ad0142017408f900480bb13a400580a7217e017468884a11655047e40e80e59cc2054441a842503ba33d2067c62b1072380c40e80ce81a701742548d1080bb147c02e881d0a0218ac49c8147266e24c414d8673136e4f8c24f40cf9cc254ac5c181c718d9003e067903501ca003c06981752b65034e07280cf001e002c069811f202201447d68fef243e3e4c0d993891fb5034e0698fad2a82407c82390011fde01dc23584e9053e06c48158fef0d6a060440684f90bea169c91e40e5819e40d400780e5019e002c80f903d208e0524a2e8aa11f2505260d384a3135a40aa072c0cf01ca40d208fc00f019e028480040e5819e002c018903d1f5a550480f90470c6201dc2d78fef08d61ad42548988819f20e400580e5103a14340a481c90422047c806842d019e3faa08fc1811d8e3b0c7f5829f023e3f5c147864126963174331869c819f0b2414f80cf299638bc73981ec84270a7c08f42118392052407280312066406c2d4846b1fd6078603c81e083db0b2414f95af1bb1078628686b5053e07820e4c14903923ff20f0d4eb2429051e28f805d0c56143440e894112724cdc4ca89310ce6485424f84c5028d06c62578b2a82930394315881d001e20e40058e61106a532c0d840e5835e0524007800b01ca07b47ef862b059220e480a842d00a2078470e8c4d08c1039600580e503db087c81140e58d8e141c00581ed09f220340c08fdf1db603920f6c00b001e408c7ef904109d205bc09984a11a2224ec48c92910b063e5a0e4c0a1001d039607285f48293003c00580a12009003e0a4800f2069033e6ec952b1b7d003e0a480cf0392207428681ed001e08441094229807a0c1c05187410195084e4df811f20d108460a481c903da003c286881d05423fac08fc6b5023e52520fbc5df1fd5003e41c8fd71d86003a0f6c149019e3ff20e4c149035f002c81c418b8d6a0aa41c982a28293033c0a481f72001052641c86c70a0e003c059814882a33984a958e1c82930524067821f1ff1052641c86c70a0e003c7b380cf10721b1c283800f035d033e41c82c905be003c06780d307da054441c82c905be003c06780d309f240347eb8f8f060e40d40059039103a406c41c81490cba39c495d8dfc82a3002c067883905920b7c007818b02a200f441c8221043e411c085891712461384a89902a82a3407c315901f02a2408a0c5c0cf10720b2416f800f1fb618ac0058fdf02a3207427c88391cc205263e3882f17065152090d66905dd034e27c880d03020a34a8d85f4819f033c80d846b206a002c81c90330b523dcc41c82c905be003c7eb80310242034a08fc9970e0d033e41c82c905be003c00580cf208e407c7ed903d007a047a067c03110720b2416f800f019e05440a48fd882a30484067800b10720b2416f800f0062054431581492a823f44254945d006e3e0c1268f9c819f002c41c82c905be003c0188151103a3f4c80e8f6f0b52048480487e3019e20d42128b832996231a067d00917ba033c7f34151a0463f7c0a4c03d026b12a412b411f8952042c593907c81a740347f580cf8a22083435a82a904f6491a059c0970441003e08f846f0082047c00780b3024a033c3fa880d100e05fcb3e810f0ed6518c10991bb18860f82067c0b3024a003c0a8811f00820524af180d30cde2784067831908c20d2c1f094592446522a067c66f024a0544020965300162e0c16a8881026a349c9be86f1019e414c2934135886604d2069c0b3001e002c069831d15fe2cec3e1802100ae149c1a140d38016003c37680b30082488c29382fb06f9033e069821c8167003c059880d02a2010408f800b1706488c0c682d52bc62ddc739868901d2033c36e8d27026a062c1d38dfd108237e20c5ce131082385a09ace05074e37ba067c00b023a488c293810f019d02ce00780b302690526005800f170605440c641358082002c08e92230a4e0b340c581348167002c08f800f0dda) (ReplayFast.packedGroup 6 0x642b183870a4204cc965903b104e045c22a817d14ca0bfc07181b50d860ed208bc019207613ec477803f026617ec0e78399201a0a5409581171ab22f0a095c38702664b2c09594f5057a0d1419e924a825710ec8ba81f909c608d208bcc5317da351c31e40e38642038a009c6b5053e004c9cb40dd89524e3a00ac6250029035631285a909460692046c6252a050066a89801880cb34f47eb40198032401c03280d500164094a96904f206213a40d18fe124f60f0a00cc0d500ca002c00c808d1ff204cc0c484552032408c80f901d0cee189472c95d51a99023603280d50032200c22a88710f621eb4005886d251604cc0c4808d01ce045c130817301b9045e12c8018811b0064401845510e21ec43d6800b10da4a2c09981890062096413081732a5a02347c690292056202c7d3408d840e063c9c387630ec215b434184fd034619dc7148e4d1cb239ec16d85d91b5a0a3c7ec401980323fe400c800b125a406481184a7201219dc15d8fe680331b1c283800b0266073c274801910020e8cb04865128ee02340738ffb200a3e1c01d847f123e245c8d0887d124624f433b950321ce4b149038e7b181a0d9c08b8aa919fd023600586c70a0e0e8ca3b865109f2200491b960909d211ac496952d011a04ac8158f8d20163e9c05181610daa3fa2095c2b70ca213a433b8e59025600ec7c482bb1f0904ae33b847f12f6247c48b82d3132a248c3848601258902367cb9015208e3ec401d85b502c211fc48b916522ae0dfc7f94019801624b409981cf0032039c7fd90051ffe400433b862503fe396401f868904a6019a00cd52d003202348158f8d201604ac814408d801654b400c808d125a04cc0e782b1056e07fe274846b0c4a16a49968c05173a26242f6893b12721ac4359891912464a44746811102264b1445685710e9d02367cb9015208e04ac8204019aa5a13a4235800b125a04cc0e780b503fe40ac75f9029205e3af475c86250b52023400c8c05173a262451381110d621acc2ab8553251107fea96800b125a04cc0e7809703fe0ac410a82b7a02219dc15d8fee8563403c33b82bb1fd9085605a84e908d618942d4932d180a2e742f6893b12720444605891912460fec45286b1269e3a1408985d5258907fe9a78f7a825718942d4821481ab019481d8133001604ac06a818989f222ac22a81810b8257e4b4e40d5825613e440092372c1228a4005892d0d8e40340c491090f5e44cc89582d1229a19dcacb9477198a035425082bb21f5035684c900d02de43a406a83071bed06267fe900d001624b4a968188825704ac0ff82b108aa406ca9690331f5241647c742b18062406c806821faa5a40cc7d481051f1d07fe09581330016087c22a8173100607fc43687ad0f624a2c130c3f707f20a3c195421fac223ff4806800b125a062681c90270cee0aec7f5412ba06a04ac005934f2b2e06247b9819f1f510626079952d1ffa40e47b99489054224ac0a4c89527f504ae763808da6b202ac0b8803f026604ac9e1922d257901960468065200503de0bc80f681db245c99d40e7894e12a48834065811a062403283d9047d01960a4818901ce0234803826105be3fe40868f6b00ea015c7558455095e087c80286a9056250b403280ed258d0ac67fc846b1ffe12a46054261811a401c07382b104c23ffa158c1890292023480380e71ff63fe41998f8704b304940be93c2845704a40be820881db132426a88aa81cf02347fc810d0486039c086808d1fee401c0a4818904563e847b5825501da3e1a12ac03b02c2028ca0f91d1132508ae0868ff70cae08ac0798d3d1f9e0a1c072422b895205d47b5850109e211ac025813324d226e41048f87031e00eca0f89172342222c491893d010a1fcc9e885f90a5e0a6c80285fd0ce6252439086a710b21c8c2649236831302347fe40e7821a090c086846b011a3fdc0a48ffd0a02039c90e81839f4206247f140e79ffa04347fb84a9021e0b7c0c1921d050e093c0734183821e0b7c90e87e7049e537c073cfcf05863e1a046c08d20420ac412c808d0306052404c959701ce4094115955d20322c7c75b80ff20461aa423684ed0a0256540d38fa500ee16d49c18989126e09543e988b9124a0adcb0480a31f150ade7d290190a5a582416884732589069e0ba85c3034e3774a8a934d09924a7c91b42b184b202340c194a90132039c812822b2206039212cd01b011b02343e6425784b20cda046c08d021a08fc046818304ae04341e182618302089a12bc257011a04340c182610786043469e8f7109460ac47b0803b183e3da2158d26901d909869fc8f670cbe039212bc097011903b60bf96090ad204a48dd88630b42080422480ec81f758242b480fa811b1f340468231821a090a0e5c65f2a524cea07bcbe5262e03dc0e5408d811a40ea0d9d1bb03662cea046c08d030608ac8068657050a34f4072c46901c902360868f730306095c086814901b6043c079822b05c240341428657008204cc1588c051b36394c130823102b205d40bf808d1bde3ea47c7829b016e458a158c133050a195c7628ec1039e13c42e8863f12d625a445482b11f1e00ec8db847f0d5a1aac48f89170c42248c36693d10fca1752158c1cf016a05fc9c696090ad2044454681070b42300442a86011829095e32b846902a208ac07241838306))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac0188019010e501c087809701e60b543f38e891d0a128c1428a071ece0b0c32b8f632b7201dc2d7816512fe260c45181fd0222459449191a10d561ab42a985570c4a507c4b38001000a25342458119027d045e3f68bc2805b271c01640e3903a084a032c74900161d1a00cc03100320194896941700a2544c9c4800b226644ac23692cb225e16a4496824d21d1019600c800b0062019402895132072409c03693891fad019600c8031031201948199329206a16a40058f732072144423581f680db12940d14019801e1d0c80d8019001e1d248e69329006211ac81b80e3204e40cc7d4850b0cae16bcaa64019aa2600c481b80e3204e40cc81a901b08da142c2d48238801f045c03680192652003a08bc06d0032003c08b92cb0236002c1309596823701b400580191072003c965811b295a045c04b82d502623dec2168f6305823da414f837f1b6e27e46df413182ea06aca9d8205139a0e444f8411b80da006400792cb0016045c04b811b0062565c079959b1ef6076c098863120fa502449d812511de255c48c8f630b0616bc16a8165245504c6251945c8237045c04b801900da003c965800b0062565c0798f671ef6076c0d1411780da006400792cb03110446276811b09761314a42852e81cb14142808f76816714147b8406d81660f940598ff900da4d4c05980e51ed6141403a801909da20e42548657022e507c23d803b0aa23e1c86181311f423ffc2d7811117e5045e05980e5008201b400c93531ed6488c7fd811704e612a409985051d5613b475489172342222c491893d27a217e4a448d11038215bc339900520023ffc90282230a42063c92582cd27f62fa414d86670c8e1c8a08bc6570952141441c81471ffe04c47c3803b022d051e3ef8b5f038104c6ae68130822f306c088c6af1fc503960598ff901663f3c03688691fc5036e27684ff09462e5455f40b3816640843e680b3816601b406d80410266025c7b7805100cd036e11e80b3a6a601b400c80db265234f441c80b281b74d4c072806d003254b4088809701e6036c13c8f6881b7195c27f9353021e025c06d8041026613b49178f7b022e24ec0e08d112b36051c0c0899904121134925411789da2c5c48c86cd24ba11ec3e9960f2b35044632b8469012e3d9c141823a81cb0444aca806d09da0064804842d0fc2025cacb84d30a0218ac08b89850c4225144a088530a5e128434c816f01c9045e3f08eb72c3e1b3481180ff220504469a98111050a0b52088c11126a601b400c8839042a025c7b686570fc21b344c181312342508c7b04111803220e440a935300da566c3ef84a90cae391492e84af0c42020c4a081c080db01b47fe40fb89e251248e2406d80da038e0ca8f7280db544c03f940701c601b42fd8133039e02d408b818d0ba2557c07d815117ee366c31c8110831b01b447780191ade3ea480d9033204e16bc23587df0a163fac99c897f2601045e477803f003220e480687e1022e49f448196091bbe1324799878d10221efc3af90cb036a2d440c6858f0491045e00c900d085a02d40998839039e20541cc8c131c5a333408881f923ba33f44638ec51d823ea40cd819d11760d5c12b8d5680db01fca03806d01c73e3c80d9027007630e47f5406d80da006441c9033007e04cc6ca406d80fe501c00c806d0fbe174403f8f8f2b2e00ec1708d2e80db01fca0385d100fe04cc00c8839043e01b40ac839901c6565c1c48117101e195c3b08d5d1ca501b62e880311f5240d40368fea843f1f7c2e88839218615ac10f83891cbd087e40a838f101d045e05a839d0266073c08b8217063a40dc3ef8c131bf604441ae88a714860c3208bc469206e1f7c73786572035032e883911321524244082905908aa3fda00cc11700324b2c1e180192596565c10f81170196002c994826181e6094e7b59005094619dc1718fe2843f00649948019259603cc08b80972b2e076c065800b0be6087ca0482351aaa4a442a894452b3508d67bd891f132a56147b4421fa596025c2f9825905ea07fe7bd867705763da20edc4a3265203ca065c0192596501c0ff821f00324b2c08b8f87200e4ca40798ff925963dac02585050076128ca0f891712461fcc246848b248a4012062c5af0146499c8ad85e7018a032c205835d11fe22a40ed421f80324b2ca0380192652045c0ff92cb012e565ca0480f3007630e47b441ff83fe401c12c821f003207fc80392cb021e3aa40d98ffe843f0064965940700324b2c08b81ff2b2e11ac4778ff7265203cc27f818283ff07fc08b8019259609641e141ff8032045c96583c303fe006408b92cb284a566c08781b2842b195c07241ff80324b2c16a80192596501c08b8285003223bc96593290106025c7b181971ed1069632b910282031264a3f8100822f006408b92cb265206267b99027001640e4170867705c63faa095c1ab02e6081208bcffd00324b2c81d8117058204cc2fd81cf02560e7422a8f7320720a846e48dbf17f218f41b189712752244c8af412b822e006496582c1052a40dc7f5866b2071045e00c92cb0a420e1c08b903b1d86209c8198999076a138c267857a822f00641c3852102664b2c81d8827022e1154ac187ad1d8604ac1da94f522e904ae26f91970d85045e08b801920764b2c8e6900d016a17449948031043e565a08bcf8f0ba2) (q (ReplayFast.packedGroup 6 0x3fa016c2e30cf60aa405186a908da140c0b0827f28ae0dfcaf785b70b7209b44bf88d311aa234496a8f29124e22d44c6877727a204f401692088427097c7ea8f8d20163dc47f481fd00720c1c1548201041a485c4698691255507f60fe8f7084030a8c53c814a83ff14a438a41fda0163f541518fe883f3429c09590fe83ef12842ee41e7889658f2009c277002505fe2d481e0805f2464274846b0cae0f9a00ec17f237615a4094940b00862a340708201136a00bc20b801c83030604146880d2a3a130c9ca93ac83b718dc29741b3912648220bcc5c302f20be20d8c03d2645051e32b8146835f45bc4aa9226834f1aa499f92d483470a1ca6f40378c6200da0cec7391002293437c951b145217bc323869c83373f844348ff4832f3a2c2748f670442560432e845d023e247c8dd8f6d118a3d840a58f68832b1ccc9b6408d811a40aa0c6d4f5058d06262538cec82171ad408541839f0a3e24aac8f98823f1ce408f416f8cd20acc1bd8f6302cb06aca9d4151acd20ba20a1d28b07aa200c1fc41179006045a098c14d2079045e39c954e82170aa490a40ff89c2129c9b240f390623fba063c0c711a5039e13f8f6881bb09fc0cb40cb808a1fca058c2a91fcd02a6096847081071f9c277865f2676020c48f84c52a89020e27793c52675006602881bb0b1209a41de93d8802b1724a3e400f801e00647fc400f81ba0054058810b0266020c27480a900164b2c00c800f00ca039ca2f822704b2579c0ac80cb20023e1c06a8ffe816302c406ec01502a202a2058c0190106003c0328015259644547fb84e908d602a40058133200240147fd80b11ffe20040d396091f423e1c0b085b501461c747f140b1a596400431288dd25f23f3a054c01500320f62024c505010a250c297401580323fe400780650032020c024800b002a042c40084f9246e3e847fb80a91f0e028c0b084a91ed613a41298ffb2652488c800804113263f3c92d88b281533aac05840158092020c007806500323ffc254801508aa02a40059005007e31ec0798fce802b020c00c84a90092002c2f98fff1ed640147fb80ff1f0e15649488015122e4004491932901b903fe007801901063dac7ff8049001617cc7fb80751d564014274846b010e00fc0798fcf05863f8c7d091d30d6a0aa42d7837f26aa050c33b922308c503ce2548f6b09d2560448b892324460376a4480f28093012408580490106003c032801908aa3ffc254825901533e1c82c80a91f410126007808300ca00647fb80491d56400c0588f8700763f8c357827f183502c604381b2815f5ac46f5404980323fdc007808308d6021c7558f6b20063ffc28284a90cae02447c380491f9e0b0c0c140839ffa0066007801901ba020c057955d1d6e40647f380ff163e408c80d84ff00ca1d0c33b813105764022057d4170107020c93d80dc8107059406e8019001e0194041816f1a7a003c03284552a5a08cc04b94070456307c01d8f6081070064007806502ca13a423580dd010602bc2f9874309f2200491b80971ed23dec7b68f6300f21ad425488cd11a6235c8d088f30b4e523c2f7817f0aa235547b040af80ae003c043800b0a3a0edc08b80970b32164c7b693490d5e25fc60d9195000e00ec9da8f6106fe02bc7b1408382ca54b404185f30466025c07982f508563dea041c0192a5a003c0b284e901ba1744043800b0106025ca0380f305ea3a1432b82850b264d2461c956712fe260c003800100760b4c8ca8923234224d49da848b091a1a9423d83810cea1dcc05841659fd6059406e416f801604c20b2cd3d1ee60a7481382e12ace40dc20e81ae82ab22342a88d8c826313e44008087051e52b4a2f88ab1af64a2c2e085bf29ca21ac3cf946281bb0064098805701ba1b247f38fd3282e147c0858ddd1e3a402412d81551f490376098816502de507427480dd046505be7f58fd71ee6083413a81e7206e002c81c8a7d247d05960868151801606c209fca7d292904c600c810b003204c47f3901b1fa6406423684ff0246505c04b9023034e134c0058fa51aa24084a5195ba8263006400780652a5a04c4965810d00162004496813f09d205440b78165281608ba0b7cfd51fbe10ac7e6416589d21ed2098c1650262025c0058f691ef221a47b34165aa5a3fac7b98fd7204e403421a811b035e40da0a8d00b202a01b47e8413fa0363f5c81c902705c2403432e825b0cee1a8c4bb960911821d5a098c4e9012e03cc7b3806d1ef5046e150806d009619dc087c4b71a31042e0078181044e019200cc10b203a544c085810f00fe00c400c800f0236134c81190190c4a16a4253950312764abc7f3411b80a201fc03d80310016149427d902123321c3c10e85a71d6e134c80c8fe701fe140423694a32681042ea89810f021a002c0858051006240a4820806d27123f62085d5132a5a043c965810d001600640288031243e4e24085811b2522468449e932d1fb601b4815411b9f1a01b47c1410ba08e3f7c996803d164e042a087d417243a043c00c9409012e003c2549291234224f49968f770236002c2f99329046a3dc208dc065280e1d0c32b91cd01223d8c16a845520b104663188426821f043c0be8125001e4f0c032410f821e006400580970be60b5401f92231ee2128c01f92231ee2002c0ff410fa43a003c01f92230106) (ReplayFast.packedGroup 6 0x7dc92840c3a2063f4c05080cf003a04cca498f8b20120c1c14380c31ca637b46cb82e7064a30642f2820881873f4c05080cf29264024143801d1f160c1c7b78075203e1404276852d0c5602bc81284af2426490c80c817508da3e945cc85b5064a069c6f987332045000629480010186043405940c38a5200040079329055a029a059c5290093003c1214037801e030a017c18d05d1001e318804880030284000852901ce001c38a9329014e1034059825d094613b4294852f127600bc64c4007800e0b2416f800108a204cc1158c190a5606d401b8041051242cc9258025292d00de0998001000e11441158c1924a2128409580e7031e028499480b3039e17ec0a880370222066c0e0893b123200bc8c58fcc822308cc0ca403788a211ac05084fd047637d4434918b04e6247c48b82e9132a3d3c14d94ff03f1001e05080010a52001c38a93290221001e994818901ce14a400084fb0142001c0599251026612840018819035642cc0118021078a076c4778323102e173401b80dd04fe051c7d940379fea00dc7cf41db82660b2416f852b17b63064a86820883570a5ca4e8469032a20546d48e570c6236d2059c4ff0165001e0e780e705920b7c0008ecb201e05440208fed0d5e09fc569919318362f6c4bf8007183246549da81ab06fe3eaa0c4d3290142039c000852924a204cc250800303b6206405085f30cae062404890b3008a087c10c8ff2843f195c23584ed2c0a25fc4c18621124646844a087f308f6540c7f485d32671086606e8f9711de3ec2092c12529ea492a0edcf75208240a46768fec8313068c32b809103123f7c477865708d613b4b02897f13063d3c8d08f9d157e3e9a0c4cf97006608ea073c0010142033c9948eb701ce06247c5845101423dbc2828075203a13b480c846d1fce1abc60c812b031e0a9c7d2418985920b7c01f822e81cf407480480e7204632c429080a11ede141492884a11fce03744188fa512fe4f3c491943481cf407499480a11ede141403a84ed203252ac92884a1254203fc2d786311f4a409406dc1ab24850006000818881a74fe49f74001a6520002016c27f2605002673c86af0a52039c8c98c1b12fe001c01d919504de2b941bd837f25e23d8a000c0db01a6002401680a7014217ec12e80a11cf21abc25184ff012a174427685290cae000413f91f5044657346e58ae503b600ec94b4001894613fc8c98c1b12fe188400089231282122c0ed821e81a700240169329048202842e880a7145a029c05085fb012a097427f84a3157e245c8d08923127a034c0edc4ed03b5034e6e584db0ade3da424483db23190026016800901a506260168529046200b406140d3818614a411840c39f7a14a411f809907b1002601680d30312002405085f32652030a0f5c28901420cf419d844b268d036e050802d019d030e01680a10592029c671825d09461aa410b84ed0a52195c33b95cd15ca00eca0f897b123e4684310899510fa24f4b0294ff0e06481c2978245107a1dbc4d74009805a034c01681892652028406785290952527427680a7145a097401e80db0c8637d433b929b12f607ac0f88637123a002410c8dcb1142030ca158ae4848302840674189a65200b4069802d0142029c671852900060974050922f012a039a0abc379249500b6994802c80c7589c5d98c1a805b00b44cc85bd0a423c64294800f05920b7c0ab804116fe11d49658ad300462f6c0319493049a3064a2982090006063c0ac818904361f8411e865704821b3401d897f1efe3e148b291951ba9090632b9591283d08f6139827f01ce0ba47f48f85053600ec9fd8b2f283d086e7cc821b1fe906262768f6f204a3e947418fe70fc20dfc35782150da100b6294800f02ae010416482df25962b4c02a8053005a1cfc0c484a9026606341778457088a2f6c1208e8b1d7e33b476d4189a0323dbc81181891fcd00b6294800f292620e4294800f02ae0104569802328a61a349658003005a08f47cb821b1fe508f6294800f25961a340208ad30046514c41c802d0952195c22e8055248606d416382e904e648bcab5803b1f1900b6294800309da406475a8eb11ede408c7c58fa5094e00b47f34157839e17440a8c0a702a2055c7ec8157203a21a47f641578a52003c2348249047a524c1248529001e000c0ab952d10d2537c3e987e10b9a3fd20abc529001e000c12486590b7a148478c847509da40647c584a7060e02bc12690250fc2055c7f3424d88ba329a124c529001e16f42908f1908ea4b2c7c18fd31ece3f5401d952d283e247c48b88d722ca248c9e8856f240a4f3c0c78f9d2926000c0b084b31f99054605392cb09da0544a05823984923f620a8c0a7259614a400784ed02a208e4124d01d20823dd4b389028847343ac878847721de08e48454151814e494405392cb04761964294800f2926000c11e84a104920c1c23482971ada0c941b6815084933e2c6fa8f9681b717cc27680db1ede03fc811423d8a52003c1439493000508ee7e98fdf1ece3f547c1823980760b64a0f4235a6524d0a117c4512a2205f409281b5045e019a119c45105fa1732117c023062d04468fa80a702d61f9c206825d012a129c0738110844f3d9c04a8fb481e703cc80842238e660d8210fc56f09b508564bf8081a2ca465404094bc821f012c2818677021e))) (q (ReplayFast.packedGroup 6 0x59c410940638a5200cc000952d00163f540318fde8067406400085290016408c2538032800f4ca400340538cba0802003c0a7000214a4007807f001604cc92884a100a60a3422894932cc204ac1038031031e5a34174829b000e13f411c80731f1a517481840738a5200c4025929b01063e0a003c529006201fca55901d000e4092029c0010a524944250807f0016014c27480731faa40bcac0891f11ae07f2039c08100a613a400086c70a0e14a40079251094204cc282807f0016024401f80731fbe410476d9581234224f40e0904f0e7211749df812124950246040805309d20004294800f24a21284282800b012241047cb9015006e04143188fb101b6413a048c04b09d2024494d8f8281234944250808389d201fc2948001001652242ae823881030004294850500fe002c1f68081042640ba040c07f00020fb402984e90a524944250800b00e63f7c7cb90150cba560448f88c502963fca039c04b00a613a492884a12536018e33b82e31f99014e000852924a212840059023203200ce33b82e31fcd0006294800100664d4c02982c9001e09aa029c053000214a4019935300e5014e031808101060a2402080330002141c76b8fc7179e11440fd8f95007627cca49902d15a640fc3c28023004200940298faf1712525c12540838002404c0318081008214a4019935309d2141c7688ed51dae3f1c7bc850513e604cc92884a9205a2b4c011805500a62f6c041903f01223e547f8809b07fe4efc822862501fe412c9068733209a1f8c312807508d64cb4605893b128224e435b86b91232254c491811327a217e42b885730cf2259c44d87a90852214a04dc04106aa04bc18c859502ad0246000903f202600cc05a816d01aa076c82240838002141c76b8529008227cc5698bdb205a00cc254813326a63de480984e90d1a08241038f951fe205640ba818f00763ebc051837f027a22cc8d0892708fe11f49e886510aa215bc96f88af017a1682040c063010214a4019935309d200047e38f791fba524c282903f095256048d0893d03824134921921304b2063c0b98f952a1e3eba040c00100c63f1c0008fdd006612a42749581234224f448b8923111614a49a98f790a0a020481f81c1265a413482292432652063c81693fb291217e414d83d7209502060008fdd006612a42749581123e2314a4e901328163e540a58ff080c70004294800f217900de2748cbc80670004810400983ce0bc2001c2870ab205b404140018a5200dc9a9809b0a5200dc9a982df0092018c0018001006e14a49a98081029a039423584ed095207fc29785a912724ce473c400380c6000401b852926a600cc040809115ba57348298003014e025400440918cae12a4276803b08fe46844f9893d2ac6029a040cf77012a3f12031c063010200cc09990b3004649442508041244614a401b93530002039423584ed0cae024405d869b0006039c2a8847b123e4684310893d005a02ba073c529000613b48618acf02b2039c40c81c281cf3fb4ab98faa8123195c09990b300aa009401092510942010491184ed0a5200ec048847f000646845e7828908a2525c49e932d1d96040c60c40bb8cae3e447b085a900ea2fcc05bc6af1f09024632b803b049e11fc48f8621005a3fb2031c081292614a401b93530002007492884a109da195c03188391a2224ec58b89192ade060a031c0330266524c294803726a6000400e80412446000c859805324a21284048821b0076484c921845d02ea063c0e6823d29ea48c403140918066010491185292926000c01b935300020074072846b09da3e64909815902ea3dfc2da94571f09020601981332166014c0129251094201049118529006e4d4c0008f771d9e40ac0408bcf0512525c14d962f2a0a411a040c001006604cc8598ecf17b6020481e80370cae014c02a9251094214a49a980e508d613b480880911f2603cc7f7897f01ba4ce47d685a7248206a40934081800200cc0209223006e195c29493531eee04cc92884a109da524c00e9011041230647c9815902ea063c01d8fad08fe3fbc11e891706fe0202019c529006e4d4c019809b85920122019c0370952000401b852926a6527401980e701ca13b404d918b123e4684310893d187a02be9968fec81373f647b385a900ea2fcc3578fcc806714a401b9353009200dc2949353006614a41138869193100ce0868037293a11a42949353000212a400e9493026614a401980031fa23db47c484af231602bc5ff8917017602dc8b28c93132605d47d14033803a13b404d80330fc234440d1893b1f062464ab7409b803a073c7b38e891d0a088404d8f61007a462c14381a32426225c48e80710fb205640ba88a10d5608a47b14033803a044401e828700e213148c5891722ca068c019819b003a524c909924302b205d40c78b99064a051c7bf8f9702821ccc9f44147860e09546f987331f6104467c18fe104aa484c0ba8f9c821b00dc00080e79fb621a47f740cf8a52030e164800f03c900de29480c3059200da061c2df00023fe480f80c301ce40740508f6f00ea033c4f99251203212842368c0b0d5e3f9a073c0c30082000480f850101423adc2768529019e27cc09994932032000c569846d17b608240ac81751f4a16d4a2b8fe68187000423480c30002407c80e86251fa6028428080cf1fce) (q (ReplayFast.packedGroup 6 0x4c613c80ae825f02e46b9846b266602ba095c27f0fc2468a004c2890011005e175801705e1049e39a946081df03bc7fd412580fe090a091c15f016100062e88001017104862a8811282331724aa894d28227057c0c89153229d03160b180c4804f0d640134007894a001a088c5fb00b9041e2849584805300a4083410fa78e002a086d16b00150416396800a802f005c1e741038a120aea013c405004d027e372809e81ff142409140f7833206447d640f381263fea064c0931ff101362e180f68033197401e86770a121aa42788007003253fc94d897b0e06237c2078245009a0322073c27b01cd03a60c7819101d1031e0b38307018e0a8a074ce410161039e106801e8003000410840e58002072206dc0010731035600084b8819f000480640cb80023b0a061c0011d8102f600090388177000476240b9800240da059c0011f8102c60008fa8815f00047f540a7800240ea04ec0012065026e0009034813300047c740978002450204ac001204d02460008fd6811b000404e40818002406a039c0011ff9018e0008ec6809f0004839404980023dca01bc51b0b7a0872019c5150c3100be000800f1f81006600394ff0a1219dc3548703081e195c278918b2536247c025804f0c4230f415540078cae13c45d54001800e006401780990a520284007800100163f22017c00701420064294800100164012003c019000e14a4000800b1ef5006601b80510a520064164800f005e00cc27485030002002c25480490082018c99484af0a3e0204a1f8e9528fe14bc2b78673128224e44ca89312a6a3edc0468fef0662183c7cf40638a52030c00c4049806612a401b80510a520064164800f005e13a428180010016033c99484af0a3e0204a1f947f0a5e15bc49d8939123224c4ac082671f6a018c307803f06623e7201bc52900320b240484019805e00cc274846b0a0614a4000800b006e02840078fff1f7212a421f86331f0e14bc49d8939123256047e78fe30d6a45bc1b48018806f00bc0198503000e3dd47b584a90092010403993292446414c04080371ec101ce0248033000e12a40178f7509d2140c7b880731eca103421f852f1ec224e40968923019642ca039c0071ee20004024828b008200cc254802f1eea140c5698083008a3df43f99363038101260198007095200040178f7509d2140c7b380732b023ddc8d09329127a3dc4a8181c1253610347be804516765a34921950d242500be0248095005e026402085290142003c99580a68093025404c803309520254294802f0142003c2748048812b00bc050803309d212a404a893b123256047e78041012e4cac7fd4097805e028401984a909d2025449d8939124625044ca80510a0619dc9628fe30d6a4abc38287030536181cabe9198812b0284294800f1f723aac03d800109f21b1c28395032ac618dc800868f200d00be01782c901650246007823e805f00cc2748503000e000436385071ed63a2c254802f1ed2024464e8f7d0c6e14bc4a08939132a248c4f980071d1600043638507193a3df414580410d6a00cc25485290016140c7b895010cee1fcc96283b90e0a1c0c022856f1eee0a6c40d90b305d246e498584170c3902460038f690d6a01e40e784a91d1613a4235850300021b1c2838f670cba560448f891723422314451893d0b4e540c31b8f7d023e5a5c8fa814b1ec100be0038e8b1ed600cc00086c70a0e14a40058f6502663da4048828b216601545ed802e8123001ca498f6d095213a400086c70a0e3d9c0cb9581119e05ba019c091014200cc04c81ad0123001c7b7404985ca3ed2019c529001e3ef200ccfa100324002003c097009201fc29480010016401470180490a52000400590230952001c1458edb00821414041809b15a6413c82080250c6208dc01b8f97063200ca024c095009102367c2843f1fd9012603f85290092001c0008041051627cc0538ad30106009411b808d01220c6401984eb0a0a3afc770863101fd00ce00086c70a0e2f6c01982e88123001c00089f30516020c92884a10a52002c0208ad3011a02442e881330d8e141c05781190a56076c5ed81eb277e492a057c4eb0a0a00dc07f8f8c812302c480c90250c62043a046c001000e01044f98ad324a2128402285050d8e141c048809b1d9615e40469028813713a40038001051614a4005804113e62b4c45786650ca2009411b92510942540407480450a0a1b1c28384f90d1a524c95c88f106360d041748c190dbe451414d818f0bde055404240918002494425080450a0a1b1c28380b11d6e4064046cbdb29123064495818f0171020e39c936c800f02540034081846a04c2019c0010d8e141c01f8124800f0204003803300fe08fa040c00700663ed47de8fc501023f0c039c4e9095201ca040cfc5000213e47de84e9007a14a40058fc90d8e141c25481351b9606747db82731ba5018e7ec8f830952189401b4033aa2614a400080330062002c03190231fbe4104823924f00e75a6c99640638a5200cc01880732a5a018c04090292b022c9c04640818a5200c4b3840638a5200c42828fd51fb2018c7ed40738a5200c42829019203a407c031c62501fd00ce01984e9000214a400786c70a0e002c031803d00e6411c76d8135209e1ce48a6845d248632d4b4e407380c614a4019800f09d201fc28294932816) (ReplayFast.packedGroup 6 0x12c4b198d5325be34cc144874480cf1aa40334061896257f201bc0f5258100a692a8981228e00da011c0230ac213d43d294430052298409e864b01f101360c080ce808f4b6c252855c808709ec048402d8162024404a80af0b5e11b428485de80575304007401d805a5304016800f005a007403088ef001602046b980b90162010c048865f008e033c026809d0fce00ac057404d801602e404880cf050e04a46ef85692c1252bc3e985a50942537a023c02d090e0182021c061005a0074031800b0172010c0578475013a23bc058806305920b7c994822f012a0374067401d805a003c040846b001600b4030809b1ae602e42878047016216d402680cf00fe007406d9457015d013604d8061005a05f400580b91ae611ac9099493014e027432b80670d5e02ba023c06300c200b40b8812911d60822016c047005a05b2023c139010200b60268521005a002c08284f70a7100b60168163009a00b4055806100d211a4092949d008e4ca40568731016a3ee47e18fbf1f963ed43ef8283041d02d6258813b01263fec8038635094a38c2023c0470a4202d403f85bd0ad247fc27a839508f21cc40a383c5048e204409980d3053235d43c0878d1b0235b46cb8dab1b4e0e7c0ae4069809a00b40558061024a03b403440ada35e0492034d329096204b48d7873100d23ee47df80f71f6d01a627880f30a16044c0498069200e3f8c7d080ad0c6a1abc09041139ffe3fb407bc4a5093503b6290856923fe11e439880e1852a010c0968de313d2322437e40ab809a01849349635019602aa015c37f0055033631a8e34805b0134066802d027235cc05c80b3013a02c499486570b5e064404a952d0a16012c097888d124a02142fc829b0ce60f4c05383b112aa25648b291a107d6593a016c04d024e018402680cd00fe02e4994952d005a024464d8c98805b02c4ae680af019e0354016837f04fe0852066c2c905be01340309269027202ae03080ab0ac602e403184fb265204b417b952d015e0c8c64d809080e311ac2779238809b043c038804d019a03840758fc71f8a3f0c0ab8fb681c3055450180e101ee04ec04984f100c204b4258846b1f423f8c314850f00ea1abc95481130ade167a070c1551406018407084f108d604ec0a585a90a1e024c99c91731fed038627880ab025a00fc238817701c2154409580ed20023f6c0e58fee81db052c2d4850f09e211ac049933901da3f3a095c4f11ffe3f640e58fec819b04e4038c04d08d6018403f8d73013602e4059809d0a1e066431485a90486414c04a952d0cae04bc446892512c24fec2fc8611053619cc40d87210e66029c03386af1931019e60b8070809b0334030856908d601fc0268d73013602e4058850f0b6a04b401f806700462bc406780d528ae3262030c10f00c101c64bf814080c3018409580c900e20202095c06102720202038d4c11f7901860308071027205a47c380930255060e7188af51c6d05a609c94c102c6530401d813902d203ac7df8c391f6d05a609c80cd027646bc39881690ab2195c8e2891d231e4c846e7417982d215648e282b5123a16a48c793212091052e0498fe28277024c7ff41398e6a46ba095d4c11f0103aea608fb881af129467740cd8a2e4752038c14b00e2018403a80b9013202546b9809d015e00ec28586af019a026ca96865708fe016c48f891701621884491814127a2029c2b783c6819b025448d8917016f54b49484071817202640308071012254b464d80ae80e300ec04a952d09e2195c23f8917124617e433a86790096142c245856f08d601d405786af114615042d3888b123e254c31080c30176174403f80710e661b3c365802d014e09cc3dc87db019e24bc3a789092926253c05b809b0b7615d4290861b0c3204e40758a46816f181c30485730bfa4fec14d82a5019a0ba2038c04b0a1613c432b847f122e248c245856f08d601d405786af1146169c44580710136148409d861b014e063c09593fb019e0a6cb15407189e2195c23f89171246012c285848b08d601d4451888b0c124fec14d82eb04e601c2030c9f300c202dc81093292982407c7de850f03320324a608fbd2652407c562856f095a2d8cafe901d157640942d893190fd502de05b94c11f8e035c0aac093200502de23584f102aa4ca47c994c11f0206642878ac50ade01d45b18f91016e4aa20aac46901ae2d8c99494c102aa05e40498fc482f305bc141865701263f0c2ac8a0b1f961cc40f6415582aa3ffa0b7cfb501263f3a06bc4ad0e6a14ea030c9f3010211a40a580b9013213c42358061095e494406b856f2652026c2878075015e027405986af018306649544061a652026c25780af24a2143c278846b0d5e018405995430161018632b84af00fe0244059827d0332018406796b1052e0c1c6b64061841a09f42e1803b09e2035c2c2857d0cfa4ca4257851d00ae0edc06587f902f617d42678061187a260c46191a1044a030499d40618a3a33046118c6300c2109460e83b319863234399883f014d05b66418ff882c7400c0afc0931f8d055e35784ef08d6305c4bf934882ab17448008fb91f0e342432b85a90c5207520a8cb63207d05360498fc28297003c0924147ab4a074c10e40dd8a1603720a0c7df0d9504f603e85c3043904d60499004826704cc2328b5b122904ce27a851702f1)))) (q (q (ReplayFast.packedGroup 6 0x59420f95e30c3a16341014043804e063c000809d0b02025423680230166085caba8099295a033c02180df0161009e0178001013a008c059801d017a009ca5680cf0086039c057404380960312017c0230166018c00e80bd0196000404e8801233a047c05796090ca2033c1008098804f026c05380af0002027401180b3003a02f410b818b0099008e0578027016206440118095009611b400e80bd0a22000404e8217041a1ad4154926127f6010c44680cf0052026405181be804f000404e96a300460254025801d017a1444000809d09f2033c057820d0d6a0aa4151827b11aa498483c80e90332026404d81d103ae077418383cb1e2e031a011c023019e02bc00e80bd20a6020402980988047000404e80630196047c05380230162009c00e80bd0a2202ac994809a80470004b51809c802f00bc00b80af003a02f4040806713e6025200bc02f002e0074000903f0046400c5b1902d2042412c28884f50cee34dc49489952c620184822904d103a1c2400e904b05523fc2011c0db002f000401180170e76021a00bc01700460004043cfff000253040a640178002008c765828b002e58ca023c0671fd9008e258853b2cde008c7fc84b1008e007427b8737200e3f8c0338ffb004200d2011d4c1008e008c03ec0931f6e019c7de403789ae00da011c4b10a76011c1508041298212c4b37801d09ee01fc39b807d1dc240c47e585130042015c562947f20920b0405a8585004606640e28a3b020101f627b96312982007407c8035808212c42898057158a125ca3f8585016a02b4011c08709ee01f42e1813d013e00d436080230bdd02d602b91ca815b047408040698ece1d543318c0e80cf19dc25282e2808f59bc023405589560082017c0911fba59bca60816e801b129407b92da8003000400e94c1001a13cc02a806908d6195c05a8061018200bc7df8fcb2652019c7e2402f801a007400094c100aa01a432b80b500c20304354851105920b7c23584f3096201d40648ebf20621f7c033802f01f640ac7d38f8d0a2a02b2064c01d00025304006805500d2195c05a8061018211ac279932920a603247c980671f310326006801d0002530402a80690cae02d403080c10d52144423584f300ea471407d8179063e245a060cfc9205e413c99490530c6a05e47cb40b58002530400e80e500d211ac02a800d09e60004a6084b100ea144435480b501d63efc1508513265251e47e286730b524d5205ac00d0d521444034846b09e6000403a80b526522b142b780930182400205ac05501e501a602a800d0002530400e901920463ef49948ac50a22407c2b786290332024c8f38ff912c2018496c8b17204a440c1574055800253040828fbd01920414242800d000212c400e8061204a02d432891032c6a2d1403480550d1102d60828075001a02d4354846d000253047de850b005e3e9433b804b09e6019c157901f12fe145449189330b920eb2082c0b50a16003403a8104816b003400094c1096200742e890231f92195c25280b500c246bc82780dd8c6a1f7c0c140b58002011e00e94c101c900360069021001a02d48229329205a012c000801d2096011cb1a8f94816b003400e904b0a220004a608fc7033203748018061209a02d44b2899502163fc206ec00d0002036ea60815e815b4b840de80dc810733b47f7402f89e616bc98983b0801b00740068001010602b48008093005d02b600084b1015a0002041c08301b5045e80385371ff503e60498fbe81b703e400680db1ff203e406d8c8281df265408340db801a045c277846b0b52144400080751fc63ee435a819901b603bc954411789de11ac2d4800101263edc0f08fcb02271cdc8d740f9801a020c072c1351f91020e006802a805f53047e2400dacde00062e880310002003404a81130136067c2d4811902410036057800d004f414c04c400d82421ad4089809b0002067c288807524ce22e409340018ba200c400080b30226026c0908629033216a4006905313e6026404882630101003608c8094800300340488121004e02e435480010226026c03a808108d603e432b881f122e47149128098804f044c04d85a902421744040803108d6009c05380af0a2201d435a94eb0215009e007828b0105007e15480ae801b02c405782170226026c2d481210a22007403a807f05521ad41068129019e05cc095800d04e609d413e802700e602e42288143022e029c40e810b131a264446888f512c609c45658af7016a0decb34818f0e3228c2006c6b505521444923800d003d009e181820d02421ad41548113013616a4288801d00ea09cc13a827d00e602e4228951d028603943e9880306f6029c138881d0c4e235446b918f12c623cc2f090a5016a2d043bf8026803f05cc0e7801f031e00bc228820482571744018412982421ad4089809b0a2201d415188d9024f01c404040d181a2123a092c6572c09048600e80bc8233036c0574113818a020400e80bd094a19dc17180ae81f3025428880752a5a03e2062d3290129016e948891d231e228448b9165007615642778d5f2af6016c35a80c4820b129407ccd3701ef051449240ed99da02ba06fc797015d021628881b3010903762e4963f0231036e15481490a61034e27b968a816b16a48c24029901a037a010c981004200a2056c4f7287502ae317814e80d3) (q (ReplayFast.packedGroup 6 0x4d4c00580bc804302c404080970132026c99480952a5a008204bc62903264f0404c40018002359a049c0011d1102360008f60810f00047b2408580023dd2041c0011ed901fe0008f7080fb0004046407580023dea038c0011ef901b60008f6a80cf0004745406180023da202fc0011edd01760008f7880b700047bb405380023d9a027c0011d0901360008e86802b009400a804b8016011e9a980808053472c257806d012900560578025014201cc00a80250142003c06580810166018c05e935309f2011c048802926d2511408a84df0b8616fc04d80b128c6551c30280ce80530054012808126a613e4050800f0196029c014806500ba4bdc5dd9129289d00a605e80a7004a028400780b300520a7c0409353002a019401280a1001e18ec23284f900f601746df8523177603d40dd83352195011e13a820d008d0126053850d01c5005600a820d008609d4023c081027e02f2021c025014201ca00ac025014201cc0118013019e02f400a80250142003c04080b30122539c04c81af01364ca404a80b7004f03bc48f4015817a004c0678023004a0284018800f0166024405881230b5e005404d9329012a4abc013401580820094050800f0166020435a80790a1a06bc038809911720c74096937725d5004e05e802300620054021809b0a1a004c058404384ee008c0189329012a054c0584015873a008c01280a10062003c021809b037600549718a1880870094050800f016609dc040850d0b520a7c35a802500a211ac0d79247041609a404c4037a9da0092017c073026202e2015c0b30162056c04c402980e610c40534027931a041a012c0010091008e00b80968043142402d4017802e007600e8ffe80131cec2589635168a0104145802500120dbc95c401d800202847ba4017813a005c00e801f8a3227fa00bc017207d0076000801d03b2416a00ec0012982013a00bc001013a1aa43638f7528e6036414d8017203a51ec8c9867312fe24ccaaa93292079005e814922f20390006000801f003a020400b80952a5a03b200fc02f0003000400f802100462d8c8154023803e008480f801f0042007400b84a50105008668e8000803b000400e801f208e347405e4001803a00048208001003e40f49949029008e407200fc021003e143c00b801d000201d405e809d0d5249a434680b1016602046b785b508d623d44a4896112fe30ac053942b019e03543ac95e9075e0492010d635003f008c00f8001013a008401381750102005c007801d017a143c9099513014e025440e8006804f02c40cf8017003a02f43548001013a143c0159493019e02046b7816108d649e200fc017003a008c05e86a90042143c059801f016202046b7846b2a85007e01180b30332005c00e80bd004e029c40e8037012a012c00f8084804f008c0408017004602bc2fd810900e6009c0488029019e09fc00e80bd006e48bc04a4037804600be057802713e60242014c001013a170c03180cb003a02f4229817b2a66201414483fd296e0fe418a808109924a2c1c6806710d6025402f92c6804f005c00e80bd055255b413e919512fe57a40404023804600ac011801d01ca008c014802f004e3fe2017c0290126010a014c02316c600047ff802b0299008e00b801d0002008c82086a90a1e53040308fc320860664317881d005240a4a3d8ac50ce615bc30940298046000400b801d2082018482194c11f8620740cc804b0af20212003c6a9000d008e030802109ea143c2fd801d00fe53040149023204a3ef440e8199015618bc7d2802f0046318c8309009240236c2014cb630962530427a850f0bf6005c00e846b09e200ec0148fc9209e40bc0cc862f0cae1294677847f20c2245c71c8ff312464ce430393d0805300ec28780170d5200dc40e80291f7e001e33b80070e0500a601d8037002e1aa4278846b0a1e550c0144037802e13c4818804b25b6195c2529270805306642fd801d00fe20743178029004600bc631920120c238e4711842f094a402a017c62f0bf61674a958b83038e33a4482884919ed00a603f81c501ae3e9a011c62f103a06642fd801d00fe05eca9f8b830b3a32e40f181e9180e03c47114021813200047c88f8b003a3e5c5b18f8d0cee12941718f84802f008400e904b002e00a48018023205a00bc81040238042008c0008150805300840118001207e13d4014895d205900a60108001207e008c00b821709ea58c425894c100c241148108fc708d2528c82684a50c5e38c2010c0232cde008ca60801d004613dc00080290042145402680531d563aa47ff89ef0b7a47fc10e8737006d014e01180290042024c026c01d09ee00047e18fb900aa010e03e8fbe804300a40108fb91f7a008c0008fc3002e2d8c7df802f894a046a010c029004200740499001033200bc2328385200e18bc40e8ce920c2388a017c113004500a600e80e4804300740728023000200847e18fb900fa2d8c7df40218a220074011800101263ffc01480d31ff23e1c7d08021004f3fec0338fe2804313dc24284ab022e008405590008047005c05c802300fe090c00780238002027427c801d017a085c01180b3005e029c013818f2aea0264021809b033e207408880b10b8605d491b96a30bee2e0c36f8081019e197454c4043804e063c0178001013a008c05984f9003a010c0ba923726fe) (ReplayFast.packedGroup 6 0x1a000c0070026001c000801f004313dc01c401b801a00540034001800e008c41c8009000200340038023001200b401488390086008405f87a1004e0afc2589481009e005400d89ed00561c5c0198037030e316201bc047026e01ba019c00d02b20dd2010c00d000e0084b1a8014804300240108da1001a362c0fa804d0066189c01b404d9b160b7468740218042001c0118839001200060008373277900be29d80068043001c2588021108a20fc0378839005e0ddc5448d9e805f210c4228d9c804301bc40d8d030042361c42091a88043001c0118d7d005a00a401d82bf0042094434b8d82801b0024006802e80635a540374001800200c200ecfed2ace0072007c00f00260132010c79f0041013e016806a80574184a65802a807312c401c4007800e00be00280b2801f003c017404d801e262a000c9470001012e8be80008093003c803404788720002022c0fd0001010e78e8000807b003c5958000807751cc0004039a7ae000201bc00f217500d60078ff88067003c85c4031801e119a016c051000100ae04780008053022c00040278a7a0002012c00f2001008e28c800080430ddc443401f801e0a4a00cc00100b206dc0454011a0923f84821902500223e6200ac0010142000400a84bf002600243458001003e11a4a51898b0526315200ac009030e4f84000401380020144b19400f81420002006cd390001002e279855903950026a608007801e02840124001802a0094258800b00ea004c03f8509000e0214004805d00022d14022800d00bd005603c80608027009496c80008017017c01284b10012017432b8023010e001c042800b094a01fc02b932900b616a431482b523960232005c023010e002402e8007010a002c066883901b9002601284f7001250a403a4009804a000402f804d00ce01042588009002601fc33b84a500c201fc03686ff00020a7c08182c10106370c147950080270094026800100ce00240368007010a017c277846b265214dc02d807102fe0182003c001009a019c01284f5002601d402f8007008212c429d80090e6e01b403082c100e20a7c00a84850cee12946e192ef0d11005603f80550069001e0008025002601d402f846b00ba1aa4278801500fe142433b84a5245e001c139881b008212c4a808b4b1c66006449188a3258a169c2ff856f0066016a00cc025002601d402f805d002a01fc252865709e2245c4ba847f08f6481c01d85510f4e378c0464013802a01fc01284f50002017c2588533021a274c02e806d00c230e401d808d0ad25734070400180be0084012801900ea1cd4009807f096204340008469094a38f200cc0210592004c03f8053009e024c013805d094a0062013c0252cde0082011d4c1004900860368053002601fc01e802100ba30e4030402180da014c009807f021e01d407f8060802b2d8c012401380be014c829808d004a4ca4a60805b010e00445b18084802316a43148262801701c48e08024800b001401b809b010200a405e850d0016024401280a100e6001400980cf08d64d4c00880231aee16a42ef80ae8023170c0bd948f009202ba002c00b005200940508015000a008c2b48011017a01cc04880b10132026c3e580af116e235ca4a401180520014011802501024d4c27c801500f6148c01c85bd07ba1afc78c80cb14c100160058029004a028405e8073000a026c994812b0059001605881230ba200c43148193005202f428680770016024405d80c3002a154400992f3098225544ac8005002202948b2893125ca45e48d083fb29f2568c3588eed010223fc24186611211002e012830f0052028400a8013019e018c005802b051e0084011817b0ac2159c40684f9004d008600980cf001602a4010402b808e0092013c06903e64b0403286f880170094050807300c600a405e8041061e00542a8807b0026033c0409353005635dcae685610ace303c03480af01321944184803b0016147c2408027012900ae01281cf01024d4c0588063061e00a400a85510026033c02180232b9a15842b38c0f09f2026401592c10ca2028c01d80390906026c9878916808702c401480bd002a154401281230b5e010c2579329287e026c2b7850d25e6064c314931a808702c42d78025010211ac03b80a100e600a405e80950a1202bc33b95928053012c012401380520094009804701220104012830f012e010c040800b80c6128427c800b004a01ec02880152a5a147c116810126f204f2021c01500c6009418780af26f6002c05e84f90086009401c809b2a8e02c409e851f012a19dc0814013804a0284039802501024d4c0058013015d00e603d83a0805300a401c80978ad2005201cc03902ce026201cc1cf00520e7401c8097030900e6012839d042e028414880250142027c1ce8217002a37140538c4680530094014804b004500a601c802501024d4c00584ef00a202840398029017900e600a8551004a014404e809929da4cf418380390162063c068409d8156027404d80ad0132020404e80250142099403940ad802a154482980812a5a06c2055c16b0139025e01280a124d2025c053c3070131027e1408072812f085c1ce81a1052200542b3832d1ad607c40ef81f517ea33646b481b9216100860128081012e0264010809b035e02ba010d4ed0041025e04b8080804302040108097804a))) (q (ReplayFast.packedGroup 4 0x240068011007a11a4a4e8ab70c52365a008c00109420112006c001002e00dc025800d094200ba006c007008600c40068032800f001c000c0090072008402480270002013402880108003009c00980210002011c00c80230056002c0144043853600ea016c02d0085001e0898006803b4ef4003400d801a0072009c013000d00ee01d8006809312c40034017801a005a022d1c1000d005600a8cbe800300040244005800a0112021c00500850146a1d8006809b13dc003404b8e62001a023c001209900e60008fca8007000c70c4037801a4102019c00d207d00c6006901c805700340009042805300047cc402380023fd200cc0011fc1005615f8006800b008c003400380060014b1a80150226004c0158023005a00a40218003039e07d40f784b108d200c400c80332946300a019c023005a010c01d82bf026e32fc234800303ea003c00f8088802b00340018021002a0046006800120863e648248b8d0942013c02080108043000481240038012001c00680031f863ef42588033009e52047e380411f023ed40058fb680070004001839d065e244444c807c80073eec01080b3001a3f0c00196351f01000e7e38fbd0006004c7da4021804200ce00080b309ee012c39b8fca804312c40594001800e0004010800e8057003400a4027ac6a) (q (ReplayFast.packedGroup 2 0x60008043000e009480f90451fde000c02784a12acd000e00380011fde411480f8025001a010401f8fdb00163e4a000c007001a000401a90210012004c0d28fbd1fa611a412d86291a7d000601d802d0002001c0078049002600bc00e8469293a001409b8003002a219c699400f8026001c00f800f0942) (ReplayFast.packedGroup 0 0x8003007e006a001c049009d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41326 : (runProg 6 (evenMask 217) (s41326,get4 s41326 0) p41326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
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
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h56 h68 h70 h84 h85 h98 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3198,(R (R Z6977 u6 6) u70 70),(R u1 Z3 1)⟩,⟨(R (R Z825 u72 72) u112 112),Z4116,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u27 Z1554 27),(R Z5032 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2388,Z5661,Z2388,Z2388⟩⟩,⟨⟨(R u8 Z308 8),Z3331,(R Z7192 u98 98),(R u8 Z308 8)⟩,⟨Z1106,(R (R Z4298 u56 56) u84 84),Z1106,Z1106⟩,⟨Z1736,Z5132,Z1736,Z1736⟩,⟨Z2639,(R Z5870 u56 56),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z554 91),Z3598,(R Z7602 u85 85),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4480,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1960 37),(R Z5315 u84 84),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,Z6302,Z2824,Z2824⟩⟩,⟨⟨Z713,Z3811,Z713,Z713⟩,⟨Z1456,Z4628,Z1456,Z1456⟩,⟨(R u108 Z2201 108),Z5458,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2973 121),(R (R Z6902 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3233,(R (R (R Z6998 u6 6) u70 70) u98 98),(R u65 Z24 65)⟩,⟨Z904,(R Z4164 u112 112),Z904,Z904⟩,⟨(R u91 Z1596 91),(R Z5066 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2433 u112 112),(R Z5736 u112 112),(R Z2433 u112 112),(R Z2433 u112 112)⟩⟩,⟨⟨(R u1 Z408 1),Z3417,Z7296,(R u1 Z408 1)⟩,⟨Z1158,Z4346,Z1158,Z1158⟩,⟨Z1818,Z5159,Z1818,Z1818⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z6046 u6 6) u70 70),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3641,(R Z7688 u98 98),(R u108 Z598 108)⟩,⟨Z1352,Z4520,Z1352,Z1352⟩,⟨(R u101 Z1998 101),(R Z5335 u84 84),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,(R Z6454 u98 98),Z2854,Z2854⟩⟩,⟨⟨Z744,Z3840,Z744,Z744⟩,⟨Z1502,(R (R Z4660 u56 56) u112 112),Z1502,Z1502⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5493 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6920 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3270,(R (R Z7025 u6 6) u70 70),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z935 u84 84),Z4212,(R Z935 u84 84),(R Z935 u84 84)⟩,⟨Z1635,(R Z5086 u84 84),Z1635,Z1635⟩,⟨(R u57 Z2490 57),Z5780,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z478,Z3489,Z7435,Z478⟩,⟨(R Z1197 u85 85),Z4400,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1882 37),Z5181,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),(R (R Z6069 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z642,Z3694,Z7806,Z642⟩,⟨(R u91 Z1382 91),Z4551,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2076 57),(R (R (R Z5399 u56 56) u84 84) u112 112),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2907 u116 116),(R Z6566 u98 98),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z770,Z3880,Z770,Z770⟩,⟨Z1518,Z4692,Z1518,Z1518⟩,⟨(R u101 Z2310 101),Z5545,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),(R (R Z6938 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3301,(R Z7085 u98 98),(R u65 Z130 65)⟩,⟨Z1044,(R Z4266 u84 84),Z1044,Z1044⟩,⟨Z1654,Z5105,Z1654,Z1654⟩,⟨Z2561,(R (R Z5849 u56 56) u112 112),Z2561,Z2561⟩⟩,⟨⟨Z507,Z3545,(R Z7502 u98 98),Z507⟩,⟨Z1229,Z4446,Z1229,Z1229⟩,⟨(R u101 Z1902 101),Z5221,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2791,(R (R Z6100 u6 6) u70 70),Z2791,Z2791⟩⟩,⟨⟨Z677,Z3752,Z677,Z677⟩,⟨(R u27 Z1399 27),(R Z4596 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2144 108),(R Z5427 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),(R (R Z6884 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,⟨Z1538,Z4722,Z1538,Z1538⟩,⟨Z2350,Z5596,Z2350,Z2350⟩,⟨Z3173,(R (R Z6958 u6 6) u70 70),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3202,(R (R (R Z6982 u6 6) u70 70) u98 98),(R u1 Z9 1)⟩,⟨(R (R Z829 u72 72) u112 112),(R Z4128 u84 84),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u27 Z1564 27),Z5042,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2395,Z5695,Z2395,Z2395⟩⟩,⟨⟨(R Z347 u72 72),Z3341,(R Z7205 u98 98),(R Z347 u72 72)⟩,⟨Z1132,(R Z4306 u84 84),Z1132,Z1132⟩,⟨Z1786,Z5139,Z1786,Z1786⟩,⟨(R Z2645 u116 116),(R (R Z6031 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z560,Z3613,(R Z7644 u98 98),Z560⟩,⟨Z1325,(R Z4488 u112 112),Z1325,Z1325⟩,⟨(R u37 Z1970 37),(R (R Z5323 u56 56) u84 84),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2831 u56 56),Z6354,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z721 u70 70),Z3817,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1469,Z4638,Z1469,Z1469⟩,⟨(R u108 Z2251 108),Z5462,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2977 121),(R (R Z6906 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3246,(R (R Z7003 u6 6) u70 70),(R u65 Z28 65)⟩,⟨Z914,(R Z4174 u56 56),Z914,Z914⟩,⟨Z1619,Z5072,Z1619,Z1619⟩,⟨Z2439,(R Z5743 u56 56),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z434 65),Z3434,Z7334,(R u65 Z434 65)⟩,⟨Z1164,Z4358,Z1164,Z1164⟩,⟨(R u52 Z1830 52),(R Z5165 u112 112),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u37 Z2703 37),(R (R Z6054 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 Z604 108),Z3649,Z7702,(R u108 Z604 108)⟩,⟨Z1356,(R Z4528 u112 112),Z1356,Z1356⟩,⟨Z2011,(R Z5341 u84 84),Z2011,Z2011⟩,⟨Z2858,Z6464,Z2858,Z2858⟩⟩,⟨⟨Z753,Z3859,Z753,Z753⟩,⟨Z1506,(R Z4668 u112 112),Z1506,Z1506⟩,⟨(R u37 Z2278 37),Z5497,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u52 Z3070 52),(R (R Z6924 u6 6) u70 70),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3277,(R (R Z7030 u6 6) u70 70),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),(R Z4226 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,Z5090,Z1642,Z1642⟩,⟨(R u121 Z2523 121),(R Z5797 u112 112),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z483,Z3508,Z7456,Z483⟩,⟨Z1201,Z4416,Z1201,Z1201⟩,⟨(R u101 Z1889 101),Z5185,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2771,(R (R Z6078 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z648,Z3713,Z7817,Z648⟩,⟨(R u91 Z1387 91),Z4568,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2100 121),(R (R Z5404 u56 56) u84 84),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2911 u116 116),Z6598,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z774,Z3885,Z774,Z774⟩,⟨Z1524,Z4700,Z1524,Z1524⟩,⟨(R u101 Z2317 101),(R (R Z5568 u56 56) u112 112),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),(R (R Z6944 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z3311 u112 112),(R Z7099 u85 85),(R (R u68 Z189 68) u72 72)⟩,⟨Z1063,(R Z4274 u84 84),Z1063,Z1063⟩,⟨Z1658,Z5110,Z1658,Z1658⟩,⟨(R Z2589 u116 116),(R Z5853 u56 56),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z511,Z3566,(R Z7523 u98 98),Z511⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4454 u56 56),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u37 Z1906 37),(R Z5261 u112 112),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2795,Z6134,Z2795,Z2795⟩⟩,⟨⟨Z684,Z3758,Z684,Z684⟩,⟨(R u27 Z1403 27),Z4604,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2156 108),Z5432,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2943 121),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4086,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1542,Z4730,Z1542,Z1542⟩,⟨Z2355,Z5606,Z2355,Z2355⟩,⟨Z3180,(R (R (R Z6962 u6 6) u70 70) u85 85),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3206,(R (R Z6987 u6 6) u70 70),(R u1 Z16 1)⟩,⟨(R u65 Z859 65),Z4140,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R Z5051 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2406,Z5701,Z2406,Z2406⟩⟩,⟨⟨Z352,Z3386,Z7229,Z352⟩,⟨(R (R Z1142 u70 70) u85 85),Z4318,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1799,Z5148,Z1799,Z1799⟩,⟨(R u52 Z2651 52),(R (R Z6035 u6 6) u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3617,Z7652,(R (R Z587 u4 4) u44 44)⟩,⟨Z1330,Z4502,Z1330,Z1330⟩,⟨(R u37 Z1974 37),(R Z5327 u84 84),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2837,(R Z6402 u85 85),Z2837,Z2837⟩⟩,⟨⟨Z726,Z3822,Z726,Z726⟩,⟨Z1489,Z4646,Z1489,Z1489⟩,⟨(R u108 Z2258 108),Z5479,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2981 121),(R (R Z6911 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3259,(R (R Z7008 u6 6) u70 70),(R u65 Z32 65)⟩,⟨Z927,Z4182,Z927,Z927⟩,⟨Z1626,(R Z5078 u84 84),Z1626,Z1626⟩,⟨Z2449,(R Z5768 u112 112),Z2449,Z2449⟩⟩,⟨⟨(R u65 Z450 65),Z3443,(R Z7414 u85 85),(R u65 Z450 65)⟩,⟨Z1181,Z4368,Z1181,Z1181⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5173 u112 112),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u37 Z2712 37),(R (R (R Z6061 u6 6) u70 70) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u68 Z608 68),Z3665,(R Z7745 u98 98),(R u68 Z608 68)⟩,⟨(R u27 Z1365 27),Z4536,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2049,(R (R Z5366 u84 84) u112 112),Z2049,Z2049⟩,⟨Z2893,Z6486,Z2893,Z2893⟩⟩,⟨⟨Z758,Z3863,Z758,Z758⟩,⟨Z1510,(R Z4677 u56 56),Z1510,Z1510⟩,⟨(R u37 Z2287 37),Z5502,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u108 Z3097 108),(R (R Z6930 u6 6) u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3289 u56 56),Z7041,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z980 91),Z4242,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z5094,Z1646,Z1646⟩,⟨Z2541,Z5814,Z2541,Z2541⟩⟩,⟨⟨Z491,Z3519,Z7465,Z491⟩,⟨Z1206,Z4424,Z1206,Z1206⟩,⟨(R u101 Z1893 101),Z5190,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2777 u56 56),(R (R Z6089 u6 6) u70 70),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z666,Z3724,Z666,Z666⟩,⟨(R u91 Z1391 91),Z4578,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2117,(R (R Z5408 u56 56) u84 84),Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z6622,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z779 8),Z3891,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1529,Z4708,Z1529,Z1529⟩,⟨Z2329,(R Z5577 u56 56),Z2329,Z2329⟩,⟨Z3155,(R (R Z6948 u6 6) u70 70),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),(R Z3316 u112 112),(R Z7134 u98 98),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨Z1068,(R Z4282 u84 84),Z1068,Z1068⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5115,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5859 u56 56),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3572,Z7555,(R u27 Z524 27)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4462,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u37 Z1911 37),(R Z5278 u112 112),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2799,Z6180,Z2799,Z2799⟩⟩,⟨⟨Z698,Z3764,Z698,Z698⟩,⟨(R u91 Z1424 91),Z4612,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2181,Z5441,Z2181,Z2181⟩,⟨(R u57 Z2948 57),(R (R Z6892 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4096 u112 112),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1546,(R Z4914 u112 112),Z1546,Z1546⟩,⟨(R Z2377 u112 112),(R Z5636 u112 112),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3187,(R (R (R Z6968 u6 6) u70 70) u85 85),Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3210,(R (R (R Z6992 u6 6) u70 70) u98 98),(R u65 Z20 65)⟩,⟨Z894,Z4152,Z894,Z894⟩,⟨(R u91 Z1586 91),Z5058,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2429 u112 112),Z5711,(R Z2429 u112 112),(R Z2429 u112 112)⟩⟩,⟨⟨(R u8 Z373 8),Z3395,(R Z7249 u98 98),(R u8 Z373 8)⟩,⟨(R Z1147 u70 70),Z4332,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1813,Z5154,Z1813,Z1813⟩,⟨(R u52 Z2661 52),(R (R Z6041 u6 6) u70 70),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3633,Z7662,(R (R Z591 u4 4) u44 44)⟩,⟨Z1347,Z4512,Z1347,Z1347⟩,⟨(R u101 Z1988 101),(R Z5331 u84 84),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2847,(R Z6432 u85 85),Z2847,Z2847⟩⟩,⟨⟨Z733,Z3830,Z733,Z733⟩,⟨(R Z1498 u85 85),(R Z4654 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2265 108),(R Z5489 u112 112),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6916 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3264,(R (R Z7014 u6 6) u70 70),(R u1 Z43 1)⟩,⟨(R Z931 u84 84),(R Z4192 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1630,(R Z5082 u84 84),Z1630,Z1630⟩,⟨(R Z2457 u44 44),(R Z5773 u112 112),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z465,Z3449,Z7428,Z465⟩,⟨Z1193,Z4388,Z1193,Z1193⟩,⟨(R u37 Z1878 37),(R Z5177 u112 112),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2720 37),(R (R Z6065 u6 6) u70 70),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z618,Z3689,Z7774,Z618⟩,⟨(R u91 Z1378 91),Z4544,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2061 u72 72) u112 112),(R Z5379 u84 84),(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,⟨Z2900,(R Z6538 u98 98),Z2900,Z2900⟩⟩,⟨⟨Z764,Z3874,Z764,Z764⟩,⟨Z1514,Z4684,Z1514,Z1514⟩,⟨(R u37 Z2296 37),Z5529,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3111 57),(R (R Z6934 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3294,Z7071,(R u65 Z125 65)⟩,⟨(R u52 Z996 52),(R Z4256 u84 84),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1650,(R Z5098 u56 56),Z1650,Z1650⟩,⟨(R u52 Z2554 52),(R (R Z5843 u56 56) u112 112),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z499,Z3525,Z7482,Z499⟩,⟨(R u8 Z1213 8),Z4438,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1897 101),Z5209,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2784,(R (R Z6094 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z671,Z3745,Z671,Z671⟩,⟨(R u27 Z1395 27),Z4588,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2135,Z5421,Z2135,Z2135⟩,⟨(R u121 Z2934 121),Z6684,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z783,(R Z4058 u84 84),Z783,Z783⟩,⟨Z1534,(R Z4716 u56 56),Z1534,Z1534⟩,⟨Z2341,(R Z5583 u56 56),Z2341,Z2341⟩,⟨Z3167,(R (R Z6953 u6 6) u70 70),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3323,Z7177,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1099,(R Z4290 u84 84),Z1099,Z1099⟩,⟨Z1726,Z5127,Z1726,Z1726⟩,⟨(R u52 Z2604 52),(R Z5863 u56 56),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3579,(R (R Z7588 u85 85) u98 98),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4468,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1939 101),(R Z5296 u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,Z6222,Z2803,Z2803⟩⟩,⟨⟨Z704,Z3795,Z704,Z704⟩,⟨(R Z1446 u84 84),Z4620,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z2195 u44 44),(R Z5450 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z6898 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z806,(R Z4106 u56 56),Z806,Z806⟩,⟨Z1550,(R Z4975 u56 56),Z1550,Z1550⟩,⟨(R Z2381 u112 112),(R Z5647 u56 56),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3194,(R (R (R Z6972 u6 6) u70 70) u98 98),Z3194,Z3194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3199,(R (R Z6979 u6 6) u70 70),(R u1 Z4 1)⟩,⟨(R Z826 u112 112),Z4118,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1558 27),(R Z5036 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2389,(R Z5687 u112 112),Z2389,Z2389⟩⟩,⟨⟨(R u8 Z310 8),Z3333,Z7196,(R u8 Z310 8)⟩,⟨Z1108,(R (R Z4300 u56 56) u84 84),Z1108,Z1108⟩,⟨Z1737,Z5135,Z1737,Z1737⟩,⟨(R Z2641 u116 116),(R Z5871 u56 56),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3601,(R Z7622 u85 85),(R u91 Z555 91)⟩,⟨Z1307,Z4482,Z1307,Z1307⟩,⟨(R u37 Z1961 37),(R Z5316 u84 84),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u56 56),Z6318,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z716,Z3813,Z716,Z716⟩,⟨Z1457,Z4630,Z1457,Z1457⟩,⟨(R u108 Z2203 108),Z5459,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),(R (R Z6903 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3234,(R (R (R Z6999 u6 6) u70 70) u98 98),(R u65 Z25 65)⟩,⟨Z906,Z4166,Z906,Z906⟩,⟨(R u91 Z1597 91),Z5067,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,(R Z5737 u112 112),Z2434,Z2434⟩⟩,⟨⟨(R u1 Z411 1),Z3425,Z7298,(R u1 Z411 1)⟩,⟨Z1161,Z4348,Z1161,Z1161⟩,⟨Z1819,Z5160,Z1819,Z1819⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z6048 u6 6) u70 70),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3642,(R Z7691 u98 98),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1353,Z4522,Z1353,Z1353⟩,⟨(R u101 Z1999 101),(R Z5337 u84 84),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2855,(R Z6456 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z747,Z3841,Z747,Z747⟩,⟨Z1503,(R Z4662 u112 112),Z1503,Z1503⟩,⟨(R (R u108 Z2274 108) u112 112),Z5494,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6921 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3271,(R (R Z7026 u6 6) u70 70),(R u65 Z69 65)⟩,⟨Z936,Z4218,Z936,Z936⟩,⟨Z1636,(R Z5087 u84 84),Z1636,Z1636⟩,⟨Z2511,(R Z5783 u56 56),Z2511,Z2511⟩⟩,⟨⟨Z480,Z3491,Z7439,Z480⟩,⟨(R Z1198 u85 85),(R Z4408 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1883 37),Z5182,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),(R (R Z6070 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z643,Z3696,Z7807,Z643⟩,⟨(R u91 Z1383 91),Z4552,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2080 57),(R (R Z5401 u84 84) u112 112),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R Z2908 u116 116),Z6570,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z771,Z3881,Z771,Z771⟩,⟨Z1519,(R Z4694 u56 56),Z1519,Z1519⟩,⟨(R u101 Z2311 101),Z5546,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),(R (R Z6940 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3303,Z7089,(R u68 Z176 68)⟩,⟨Z1046,(R Z4268 u84 84),Z1046,Z1046⟩,⟨Z1655,Z5106,Z1655,Z1655⟩,⟨Z2574,(R Z5850 u112 112),Z2574,Z2574⟩⟩,⟨⟨Z508,Z3546,Z7509,Z508⟩,⟨Z1231,Z4448,Z1231,Z1231⟩,⟨(R u101 Z1903 101),(R Z5228 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2792,(R Z6118 u85 85),Z2792,Z2792⟩⟩,⟨⟨Z678,Z3754,Z678,Z678⟩,⟨(R u27 Z1400 27),Z4598,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2147 108),Z5428,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),(R (R Z6885 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4072,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1539,Z4724,Z1539,Z1539⟩,⟨Z2351,Z5599,Z2351,Z2351⟩,⟨Z3174,(R (R (R Z6959 u6 6) u70 70) u85 85),Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3203,(R (R Z6983 u6 6) u70 70),(R u1 Z10 1)⟩,⟨Z830,Z4130,Z830,Z830⟩,⟨(R u27 Z1565 27),(R Z5043 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2401,Z5697,Z2401,Z2401⟩⟩,⟨⟨(R Z348 u72 72),Z3382,Z7209,(R Z348 u72 72)⟩,⟨Z1134,(R Z4308 u84 84),Z1134,Z1134⟩,⟨Z1787,(R Z5141 u112 112),Z1787,Z1787⟩,⟨Z2646,(R (R Z6032 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z565,Z3614,(R Z7647 u98 98),Z565⟩,⟨Z1327,Z4490,Z1327,Z1327⟩,⟨(R u37 Z1971 37),(R Z5324 u84 84),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2833,(R Z6362 u98 98),Z2833,Z2833⟩⟩,⟨⟨(R Z722 u70 70),Z3818,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1470,Z4640,Z1470,Z1470⟩,⟨(R u108 Z2252 108),Z5463,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z6907 u6 6) u70 70) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3251,(R (R Z7004 u6 6) u70 70),(R u65 Z29 65)⟩,⟨Z916,(R Z4176 u56 56),Z916,Z916⟩,⟨Z1620,(R Z5073 u84 84),Z1620,Z1620⟩,⟨Z2443,(R Z5747 u56 56),Z2443,Z2443⟩⟩,⟨⟨(R u65 Z437 65),Z3437,(R Z7398 u85 85),(R u65 Z437 65)⟩,⟨Z1169,Z4360,Z1169,Z1169⟩,⟨(R u108 Z1849 108),Z5170,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u37 Z2706 37),(R (R Z6056 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u68 Z605 68),Z3651,(R Z7733 u98 98),(R u68 Z605 68)⟩,⟨Z1357,Z4530,Z1357,Z1357⟩,⟨(R u8 Z2020 8),(R Z5357 u84 84),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2887,Z6470,Z2887,Z2887⟩⟩,⟨⟨Z754,Z3860,Z754,Z754⟩,⟨Z1507,(R Z4670 u112 112),Z1507,Z1507⟩,⟨(R u37 Z2281 37),Z5498,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3075 u44 44),(R (R Z6926 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3280,(R (R Z7034 u6 6) u70 70),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),(R Z4228 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z5091,Z1643,Z1643⟩,⟨(R u121 Z2525 121),Z5805,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z484,Z3510,Z7458,Z484⟩,⟨Z1202,Z4419,Z1202,Z1202⟩,⟨(R u101 Z1890 101),(R Z5187 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2774 u56 56),(R (R Z6080 u6 6) u70 70),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z656,Z3716,Z7836,Z656⟩,⟨(R u91 Z1388 91),Z4569,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2106 121),(R Z5405 u84 84),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2918 57),Z6606,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z775,Z3886,Z775,Z775⟩,⟨Z1526,Z4702,Z1526,Z1526⟩,⟨(R u101 Z2320 101),Z5572,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),(R (R Z6945 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),(R Z3313 u112 112),Z7110,(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1065,(R Z4276 u84 84),Z1065,Z1065⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5112,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2590 u98 98) u116 116),Z5854,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨Z512,Z3568,(R Z7525 u98 98),Z512⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4456 u56 56),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u37 Z1907 37),(R Z5264 u56 56),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2796,Z6158,Z2796,Z2796⟩⟩,⟨⟨Z687,Z3760,Z687,Z687⟩,⟨(R u27 Z1404 27),(R Z4606 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2159 108),(R Z5436 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2945 121),(R (R Z6889 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4088,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1543,Z4732,Z1543,Z1543⟩,⟨Z2365,Z5611,Z2365,Z2365⟩,⟨Z3181,(R (R (R Z6963 u6 6) u70 70) u85 85),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3207,(R (R Z6989 u6 6) u70 70),(R u1 Z17 1)⟩,⟨(R u65 Z866 65),Z4144,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),(R Z5052 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2407,(R Z5702 u56 56),Z2407,Z2407⟩⟩,⟨⟨(R u8 Z361 8),Z3388,Z7232,(R u8 Z361 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4320,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1801,Z5151,Z1801,Z1801⟩,⟨(R u52 Z2655 52),(R (R Z6036 u6 6) u70 70),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z588 u44 44),Z3619,Z7654,(R Z588 u44 44)⟩,⟨Z1331,Z4504,Z1331,Z1331⟩,⟨(R u101 Z1985 101),(R Z5328 u84 84),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2839,(R Z6414 u85 85),Z2839,Z2839⟩⟩,⟨⟨Z728,Z3823,Z728,Z728⟩,⟨(R Z1494 u85 85),Z4648,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2259 108),(R Z5481 u112 112),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2982 121),(R (R Z6912 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3260,(R (R Z7010 u6 6) u70 70),(R u65 Z33 65)⟩,⟨Z928,Z4184,Z928,Z928⟩,⟨Z1627,(R Z5079 u84 84),Z1627,Z1627⟩,⟨Z2450,(R Z5769 u112 112),Z2450,Z2450⟩⟩,⟨⟨Z455,Z3445,(R Z7418 u85 85),Z455⟩,⟨Z1182,Z4370,Z1182,Z1182⟩,⟨(R u37 Z1873 37),(R (R Z5174 u56 56) u112 112),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u37 Z2714 37),(R (R (R Z6062 u6 6) u70 70) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3666,(R Z7746 u98 98),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1369 27),(R Z4538 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2058 u112 112),(R Z5376 u84 84),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨Z2894,Z6516,Z2894,Z2894⟩⟩,⟨⟨Z759,Z3864,Z759,Z759⟩,⟨Z1511,(R Z4678 u56 56),Z1511,Z1511⟩,⟨(R u37 Z2290 37),(R Z5503 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3100 u116 116),(R (R Z6931 u6 6) u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3290 u56 56),Z7053,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z982 91),Z4244,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1647,(R Z5095 u112 112),Z1647,Z1647⟩,⟨(R u52 Z2544 52),(R (R Z5839 u56 56) u112 112),(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z495,Z3521,Z7467,Z495⟩,⟨(R u8 Z1207 8),Z4426,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1894 101),Z5191,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2778,(R (R Z6090 u6 6) u70 70),Z2778,Z2778⟩⟩,⟨⟨Z668,Z3737,Z668,Z668⟩,⟨(R u91 Z1392 91),Z4582,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2122,(R Z5409 u84 84),Z2122,Z2122⟩,⟨(R u121 Z2931 121),Z6624,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z780,Z3951,Z780,Z780⟩,⟨Z1530,(R Z4710 u56 56),Z1530,Z1530⟩,⟨Z2330,Z5578,Z2330,Z2330⟩,⟨Z3158,(R (R (R Z6949 u6 6) u70 70) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z194,Z3317,Z7146,Z194⟩,⟨Z1095,(R Z4284 u84 84),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5116,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,Z5860,Z2594,Z2594⟩⟩,⟨⟨(R u27 Z528 27),Z3574,Z7565,(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4464,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1913 37),(R Z5292 u112 112),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2800,Z6186,Z2800,Z2800⟩⟩,⟨⟨Z700,Z3773,Z700,Z700⟩,⟨(R u91 Z1426 91),Z4614,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2188,Z5443,Z2188,Z2188⟩,⟨(R u57 Z2949 57),(R (R Z6893 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z796,Z4098,Z796,Z796⟩,⟨Z1547,(R Z4938 u84 84),Z1547,Z1547⟩,⟨(R Z2378 u112 112),(R Z5639 u56 56),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3188,(R (R (R Z6969 u6 6) u70 70) u85 85),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R (R (R Z6993 u6 6) u70 70) u98 98),(R u65 Z21 65)⟩,⟨Z896,Z4156,Z896,Z896⟩,⟨(R u91 Z1590 91),Z5059,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2430 u112 112),(R Z5732 u112 112),(R Z2430 u112 112),(R Z2430 u112 112)⟩⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z3403,(R Z7251 u98 98),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1148,Z4336,Z1148,Z1148⟩,⟨Z1814,Z5155,Z1814,Z1814⟩,⟨(R u52 Z2662 52),(R (R Z6042 u6 6) u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u68 Z593 68),Z3635,Z7665,(R u68 Z593 68)⟩,⟨Z1349,Z4514,Z1349,Z1349⟩,⟨(R u101 Z1995 101),(R Z5332 u84 84),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2850,(R Z6438 u85 85),Z2850,Z2850⟩⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,⟨(R Z1499 u85 85),(R Z4656 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2269 108),(R (R Z5490 u56 56) u112 112),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6917 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3265,(R (R Z7015 u6 6) u70 70),(R u1 Z44 1)⟩,⟨(R Z932 u84 84),Z4198,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1631,(R Z5083 u84 84),Z1631,Z1631⟩,⟨(R Z2458 u44 44),Z5774,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z471,Z3452,Z7429,Z471⟩,⟨Z1194,Z4390,Z1194,Z1194⟩,⟨(R u37 Z1879 37),Z5178,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2722,(R (R Z6066 u6 6) u70 70),Z2722,Z2722⟩⟩,⟨⟨Z621,Z3690,Z7775,Z621⟩,⟨(R u91 Z1379 91),Z4546,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2062 u72 72) u112 112),(R (R Z5383 u84 84) u112 112),(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,⟨Z2901,(R Z6552 u98 98),Z2901,Z2901⟩⟩,⟨⟨Z765,Z3875,Z765,Z765⟩,⟨Z1515,Z4686,Z1515,Z1515⟩,⟨Z2299,(R Z5535 u112 112),Z2299,Z2299⟩,⟨(R u57 Z3112 57),(R (R Z6935 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3295,Z7076,(R u65 Z126 65)⟩,⟨(R u52 Z1002 52),(R Z4258 u84 84),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1651,Z5099,Z1651,Z1651⟩,⟨(R u52 Z2555 52),(R Z5845 u112 112),(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨Z501,Z3536,(R (R Z7491 u85 85) u98 98),Z501⟩,⟨(R u8 Z1215 8),Z4440,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1898 101),Z5214,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2786,(R (R Z6096 u6 6) u70 70),Z2786,Z2786⟩⟩,⟨⟨Z672,Z3746,Z672,Z672⟩,⟨(R u27 Z1396 27),Z4590,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2137,(R Z5424 u112 112),Z2137,Z2137⟩,⟨(R u121 Z2935 121),Z6702,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z784,(R Z4060 u84 84),Z784,Z784⟩,⟨Z1535,(R Z4718 u56 56),Z1535,Z1535⟩,⟨Z2342,Z5584,Z2342,Z2342⟩,⟨Z3169,(R (R Z6954 u6 6) u70 70),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3325,Z7182,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1100,(R Z4292 u84 84),Z1100,Z1100⟩,⟨Z1733,Z5128,Z1733,Z1733⟩,⟨Z2606,(R Z5864 u56 56),Z2606,Z2606⟩⟩,⟨⟨(R u91 Z544 91),Z3589,(R (R Z7589 u85 85) u98 98),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4472,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1957 u70 70) u98 98),(R Z5297 u112 112),(R (R Z1957 u70 70) u98 98),(R (R Z1957 u70 70) u98 98)⟩,⟨Z2804,Z6224,Z2804,Z2804⟩⟩,⟨⟨Z707,Z3799,Z707,Z707⟩,⟨Z1447,(R Z4622 u112 112),Z1447,Z1447⟩,⟨(R u108 Z2197 108),Z5452,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2953 57),(R (R Z6899 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z809,(R Z4108 u56 56),Z809,Z809⟩,⟨Z1551,Z4980,Z1551,Z1551⟩,⟨Z2382,(R Z5648 u56 56),Z2382,Z2382⟩,⟨Z3195,(R (R Z6973 u6 6) u70 70),Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3200,(R (R Z6980 u6 6) u70 70),(R u1 Z5 1)⟩,⟨(R (R Z827 u72 72) u112 112),Z4124,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u27 Z1559 27),(R (R Z5038 u56 56) u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,(R (R Z5689 u56 56) u112 112),Z2392,Z2392⟩⟩,⟨⟨Z326,Z3337,Z7199,Z326⟩,⟨Z1110,(R Z4302 u84 84),Z1110,Z1110⟩,⟨Z1765,Z5136,Z1765,Z1765⟩,⟨(R Z2642 u116 116),(R (R Z6029 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3602,(R Z7631 u85 85),(R u91 Z557 91)⟩,⟨Z1318,Z4484,Z1318,Z1318⟩,⟨(R u37 Z1962 37),(R (R Z5320 u84 84) u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2829 u56 56),Z6328,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z718 u70 70),Z3814,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1461,(R Z4634 u56 56),Z1461,Z1461⟩,⟨(R u108 Z2205 108),(R Z5460 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3239,(R (R (R Z7000 u6 6) u70 70) u98 98),(R u65 Z26 65)⟩,⟨Z908,Z4168,Z908,Z908⟩,⟨(R u91 Z1598 91),Z5070,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,(R Z5739 u56 56),Z2437,Z2437⟩⟩,⟨⟨(R u1 Z424 1),Z3432,Z7302,(R u1 Z424 1)⟩,⟨Z1162,Z4352,Z1162,Z1162⟩,⟨(R u52 Z1821 52),Z5162,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R (R Z6050 u6 6) u70 70) u85 85),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u68 Z602 68),Z3644,(R Z7695 u98 98),(R u68 Z602 68)⟩,⟨Z1354,Z4524,Z1354,Z1354⟩,⟨(R u101 Z2000 101),(R Z5338 u84 84),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2856,Z6458,Z2856,Z2856⟩⟩,⟨⟨Z751,Z3854,Z751,Z751⟩,⟨Z1504,(R Z4664 u112 112),Z1504,Z1504⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5495 u56 56),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6922 u6 6) u70 70) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3274,(R (R Z7028 u6 6) u70 70),Z88⟩,⟨(R u27 Z941 27),Z4220,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z5088,Z1640,Z1640⟩,⟨(R u121 Z2516 121),(R Z5784 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z481,Z3495,(R Z7448 u98 98),Z481⟩,⟨Z1199,Z4410,Z1199,Z1199⟩,⟨(R u37 Z1885 37),(R Z5183 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R (R Z6071 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z645,Z3703,Z7810,Z645⟩,⟨(R u91 Z1384 91),(R Z4562 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2086,(R (R Z5402 u84 84) u112 112),Z2086,Z2086⟩,⟨Z2909,Z6584,Z2909,Z2909⟩⟩,⟨⟨Z772,Z3882,Z772,Z772⟩,⟨Z1520,(R Z4696 u56 56),Z1520,Z1520⟩,⟨(R u101 Z2313 101),Z5548,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),(R (R Z6941 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3305,Z7092,(R u68 Z182 68)⟩,⟨Z1055,(R Z4270 u84 84),Z1055,Z1055⟩,⟨Z1656,(R Z5108 u112 112),Z1656,Z1656⟩,⟨Z2585,(R Z5851 u112 112),Z2585,Z2585⟩⟩,⟨⟨Z509,Z3563,(R Z7512 u98 98),Z509⟩,⟨Z1236,Z4450,Z1236,Z1236⟩,⟨(R u101 Z1904 101),(R Z5254 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2793,Z6122,Z2793,Z2793⟩⟩,⟨⟨Z681,Z3755,Z681,Z681⟩,⟨(R u27 Z1401 27),Z4600,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2150,Z5429,Z2150,Z2150⟩,⟨(R u121 Z2941 121),(R (R Z6886 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z789,Z4078,Z789,Z789⟩,⟨Z1540,Z4726,Z1540,Z1540⟩,⟨Z2353,(R Z5601 u112 112),Z2353,Z2353⟩,⟨Z3176,(R (R (R Z6960 u6 6) u70 70) u85 85),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3204,(R (R Z6984 u6 6) u70 70),(R u1 Z11 1)⟩,⟨(R u1 Z836 1),Z4132,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1566 27),(R Z5047 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2403,(R Z5698 u56 56),Z2403,Z2403⟩⟩,⟨⟨(R Z349 u72 72),Z3384,Z7210,(R Z349 u72 72)⟩,⟨Z1136,(R Z4310 u84 84),Z1136,Z1136⟩,⟨Z1788,Z5142,Z1788,Z1788⟩,⟨(R u52 Z2649 52),(R (R Z6033 u6 6) u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z566,Z3615,(R Z7649 u98 98),Z566⟩,⟨Z1328,(R Z4498 u56 56),Z1328,Z1328⟩,⟨(R u37 Z1972 37),(R Z5325 u84 84),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2834,(R Z6364 u98 98),Z2834,Z2834⟩⟩,⟨⟨(R Z723 u70 70),Z3820,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1476,Z4642,Z1476,Z1476⟩,⟨(R u108 Z2253 108),Z5467,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2979 121),(R (R Z6908 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3257,(R (R Z7006 u6 6) u70 70),(R u65 Z30 65)⟩,⟨Z918,Z4178,Z918,Z918⟩,⟨Z1621,(R Z5074 u84 84),Z1621,Z1621⟩,⟨Z2444,(R Z5748 u56 56),Z2444,Z2444⟩⟩,⟨⟨(R u65 Z441 65),Z3439,(R Z7401 u98 98),(R u65 Z441 65)⟩,⟨Z1170,Z4364,Z1170,Z1170⟩,⟨(R u68 Z1851 68),Z5171,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u37 Z2708 37),(R (R Z6058 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3661,(R Z7742 u98 98),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1358,Z4532,Z1358,Z1358⟩,⟨(R u8 Z2029 8),(R (R Z5359 u56 56) u84 84),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2888,Z6474,Z2888,Z2888⟩⟩,⟨⟨Z755,Z3861,Z755,Z755⟩,⟨Z1508,(R Z4672 u112 112),Z1508,Z1508⟩,⟨(R u37 Z2284 37),(R Z5499 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u108 Z3090 108),(R (R Z6927 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3283,(R (R Z7035 u6 6) u70 70),(R u1 Z103 1)⟩,⟨(R u91 Z977 91),Z4230,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,Z5092,Z1644,Z1644⟩,⟨(R u121 Z2529 121),(R Z5807 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z485,Z3512,Z7462,Z485⟩,⟨Z1203,Z4420,Z1203,Z1203⟩,⟨(R u101 Z1891 101),(R Z5188 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2775 u56 56),(R (R Z6082 u6 6) u70 70),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z657,Z3718,Z657,Z657⟩,⟨(R u91 Z1389 91),Z4572,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2109 121),(R Z5406 u84 84),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2924 57),Z6618,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z776,Z3888,Z776,Z776⟩,⟨Z1527,Z4704,Z1527,Z1527⟩,⟨(R u101 Z2322 101),Z5574,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R Z3314 u112 112),Z7112,(R (R u68 Z191 68) u84 84)⟩,⟨Z1066,(R Z4278 u84 84),Z1066,Z1066⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5113,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z5857 u56 56),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3569,(R Z7526 u98 98),(R u27 Z518 27)⟩,⟨(R Z1251 u72 72),Z4458,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z1908 37),Z5266,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2797,Z6162,Z2797,Z2797⟩⟩,⟨⟨Z690,Z3762,Z690,Z690⟩,⟨(R u91 Z1421 91),(R Z4608 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2168 u98 98),Z5437,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2946,(R (R Z6890 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z793,Z4090,Z793,Z793⟩,⟨Z1544,Z4906,Z1544,Z1544⟩,⟨Z2374,(R Z5632 u112 112),Z2374,Z2374⟩,⟨Z3183,(R (R (R Z6965 u6 6) u70 70) u85 85),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3208,(R (R Z6990 u6 6) u70 70),(R u1 Z18 1)⟩,⟨(R Z878 u85 85),Z4148,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1584 91),(R Z5053 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2424,(R Z5703 u56 56),Z2424,Z2424⟩⟩,⟨⟨(R u8 Z362 8),Z3390,Z7233,(R u8 Z362 8)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4324,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1811,Z5152,Z1811,Z1811⟩,⟨(R u52 Z2656 52),(R (R Z6038 u6 6) u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3620,Z7655,(R (R Z589 u4 4) u44 44)⟩,⟨Z1344,Z4508,Z1344,Z1344⟩,⟨(R u101 Z1986 101),(R Z5329 u84 84),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2840,(R Z6418 u85 85),Z2840,Z2840⟩⟩,⟨⟨Z729,Z3824,Z729,Z729⟩,⟨(R Z1495 u85 85),(R Z4650 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2263 108),Z5487,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2998,(R (R Z6914 u6 6) u70 70),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3262,(R (R Z7011 u6 6) u70 70),(R u65 Z34 65)⟩,⟨Z929,Z4188,Z929,Z929⟩,⟨Z1628,(R Z5080 u84 84),Z1628,Z1628⟩,⟨Z2451,(R (R Z5770 u56 56) u112 112),Z2451,Z2451⟩⟩,⟨⟨Z459,Z3446,(R Z7424 u98 98),Z459⟩,⟨Z1183,Z4380,Z1183,Z1183⟩,⟨(R u37 Z1875 37),(R Z5175 u112 112),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u37 Z2716 37),(R (R (R Z6063 u6 6) u70 70) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u108 Z610 108),Z3668,(R Z7756 u98 98),(R u108 Z610 108)⟩,⟨(R u27 Z1372 27),(R Z4540 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2059 u72 72) u112 112),(R Z5377 u84 84),(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨Z2895,(R Z6534 u98 98),Z2895,Z2895⟩⟩,⟨⟨Z760,Z3866,Z760,Z760⟩,⟨Z1512,(R Z4680 u56 56),Z1512,Z1512⟩,⟨(R u37 Z2291 37),(R Z5505 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,(R (R Z6932 u6 6) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3291,Z7056,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z985 u84 84),Z4248,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1648,Z5096,Z1648,Z1648⟩,⟨Z2551,(R Z5840 u112 112),Z2551,Z2551⟩⟩,⟨⟨Z497,Z3522,Z7474,Z497⟩,⟨(R u8 Z1209 8),Z4428,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1895 101),Z5192,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2779 u56 56),(R (R Z6091 u6 6) u70 70),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z669,Z3742,Z669,Z669⟩,⟨(R u91 Z1393 91),Z4584,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2126,(R (R Z5412 u56 56) u84 84),Z2126,Z2126⟩,⟨(R u121 Z2932 121),Z6626,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z781,Z4052,Z781,Z781⟩,⟨Z1531,(R Z4712 u56 56),Z1531,Z1531⟩,⟨Z2332,Z5580,Z2332,Z2332⟩,⟨Z3160,(R (R Z6950 u6 6) u70 70),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3319,Z7158,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1096,(R (R Z4286 u84 84) u112 112),Z1096,Z1096⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5120 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2597 52),Z5861,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3575,(R Z7570 u85 85),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4466,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1933 101),(R (R Z5294 u56 56) u112 112),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2801,Z6191,Z2801,Z2801⟩⟩,⟨⟨Z701,Z3793,Z701,Z701⟩,⟨(R u91 Z1427 91),Z4616,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2193 u44 44),Z5448,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z6895 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4100,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1548,Z4953,Z1548,Z1548⟩,⟨(R Z2379 u112 112),Z5642,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3192,(R (R (R Z6970 u6 6) u70 70) u85 85),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3219,(R (R (R Z6995 u6 6) u70 70) u98 98),(R u65 Z22 65)⟩,⟨Z898,Z4160,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5061,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2431 u112 112),(R (R Z5734 u56 56) u112 112),(R Z2431 u112 112),(R Z2431 u112 112)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3410,Z7278,(R u8 (R Z378 u4 4) 8)⟩,⟨Z1151,Z4340,Z1151,Z1151⟩,⟨Z1815,Z5156,Z1815,Z1815⟩,⟨(R u52 Z2663 52),(R (R Z6043 u6 6) u70 70),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u108 Z595 108),Z3637,Z7673,(R u108 Z595 108)⟩,⟨Z1350,Z4516,Z1350,Z1350⟩,⟨(R u101 Z1996 101),(R (R Z5333 u84 84) u112 112),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2852,(R Z6442 u85 85),Z2852,Z2852⟩⟩,⟨⟨Z738,Z3835,Z738,Z738⟩,⟨Z1500,(R (R Z4657 u56 56) u112 112),Z1500,Z1500⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5491 u112 112),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6918 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3267,(R (R Z7022 u6 6) u70 70),(R u1 Z45 1)⟩,⟨(R Z933 u84 84),Z4204,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1632,(R (R Z5084 u56 56) u84 84),Z1632,Z1632⟩,⟨(R Z2460 u44 44),(R Z5775 u56 56),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z472,Z3463,Z7431,Z472⟩,⟨(R Z1195 u85 85),(R Z4396 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1880 37),(R Z5179 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R (R Z6067 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z639,Z3691,Z7789,Z639⟩,⟨(R u91 Z1380 91),Z4548,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2063 u72 72) u112 112),(R Z5388 u84 84),(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,⟨Z2905,(R Z6560 u98 98),Z2905,Z2905⟩⟩,⟨⟨Z766,Z3876,Z766,Z766⟩,⟨Z1516,Z4688,Z1516,Z1516⟩,⟨(R u101 Z2304 101),Z5537,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3118 57),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3297,Z7077,(R u65 Z127 65)⟩,⟨(R u52 Z1004 52),(R Z4262 u84 84),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1652,Z5100,Z1652,Z1652⟩,⟨(R u52 Z2557 52),(R (R Z5847 u56 56) u112 112),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨Z504,Z3538,(R Z7495 u85 85),Z504⟩,⟨(R u8 Z1218 8),(R Z4442 u112 112),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1899 101),(R Z5215 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,(R (R Z6098 u6 6) u70 70),Z2788,Z2788⟩⟩,⟨⟨Z674,Z3749,Z674,Z674⟩,⟨(R u27 Z1397 27),Z4592,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2140 u44 44),Z5425,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2937 121),Z6704,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4062,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1536,(R Z4719 u56 56),Z1536,Z1536⟩,⟨Z2345,Z5587,Z2345,Z2345⟩,⟨Z3170,(R (R Z6956 u6 6) u70 70),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3326,Z7188,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1102,(R Z4294 u84 84),Z1102,Z1102⟩,⟨Z1734,Z5129,Z1734,Z1734⟩,⟨Z2632,(R Z5865 u56 56),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z546 91),Z3591,(R Z7597 u85 85),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4476,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z1958,(R Z5308 u56 56),Z1958,Z1958⟩,⟨Z2805,Z6276,Z2805,Z2805⟩⟩,⟨⟨Z709,Z3805,Z709,Z709⟩,⟨Z1449,(R Z4624 u112 112),Z1449,Z1449⟩,⟨(R u108 Z2198 108),Z5454,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2955 57),(R (R Z6900 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z815,Z4110,Z815,Z815⟩,⟨Z1552,Z5003,Z1552,Z1552⟩,⟨Z2383,(R Z5649 u56 56),Z2383,Z2383⟩,⟨Z3196,(R (R Z6974 u6 6) u70 70),Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3201,(R (R Z6981 u6 6) u70 70),(R u1 Z6 1)⟩,⟨(R (R Z828 u72 72) u112 112),(R Z4126 u84 84),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u27 Z1560 27),(R Z5041 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2394,(R Z5694 u56 56),Z2394,Z2394⟩⟩,⟨⟨Z346,Z3339,Z7203,Z346⟩,⟨Z1113,(R Z4304 u84 84),Z1113,Z1113⟩,⟨Z1773,Z5137,Z1773,Z1773⟩,⟨(R Z2644 u116 116),(R (R Z6030 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3604,(R Z7643 u98 98),(R u91 Z558 91)⟩,⟨Z1324,(R Z4486 u112 112),Z1324,Z1324⟩,⟨(R u37 Z1969 37),(R Z5321 u84 84),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),Z6332,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z719 u70 70),Z3816,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1467,(R Z4636 u56 56),Z1467,Z1467⟩,⟨Z2222,Z5461,Z2222,Z2222⟩,⟨(R u121 Z2976 121),(R (R Z6905 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3245,(R (R Z7001 u6 6) u70 70),(R u65 Z27 65)⟩,⟨Z909,Z4170,Z909,Z909⟩,⟨Z1606,Z5071,Z1606,Z1606⟩,⟨Z2438,Z5741,Z2438,Z2438⟩⟩,⟨⟨Z429,Z3433,(R Z7323 u85 85),Z429⟩,⟨Z1163,(R Z4356 u56 56),Z1163,Z1163⟩,⟨(R u52 Z1824 52),Z5163,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2700,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2700,Z2700⟩⟩,⟨⟨Z603,Z3645,(R Z7696 u98 98),Z603⟩,⟨Z1355,(R Z4526 u112 112),Z1355,Z1355⟩,⟨Z2009,(R Z5339 u84 84),Z2009,Z2009⟩,⟨Z2857,Z6462,Z2857,Z2857⟩⟩,⟨⟨Z752,Z3858,Z752,Z752⟩,⟨Z1505,(R Z4666 u112 112),Z1505,Z1505⟩,⟨Z2276,Z5496,Z2276,Z2276⟩,⟨Z3052,(R (R Z6923 u6 6) u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3276,(R (R Z7029 u6 6) u70 70),(R u1 Z99 1)⟩,⟨(R u27 Z945 27),Z4222,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z5089,Z1641,Z1641⟩,⟨(R u121 Z2519 121),(R Z5796 u112 112),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z482,Z3496,(R Z7450 u98 98),Z482⟩,⟨(R Z1200 u85 85),Z4412,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1888 37),Z5184,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2753,(R (R Z6072 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z647,Z3708,Z7811,Z647⟩,⟨(R u91 Z1385 91),(R Z4564 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2093 121),(R Z5403 u84 84),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2910 u116 116),Z6590,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z773,Z3883,Z773,Z773⟩,⟨Z1521,Z4698,Z1521,Z1521⟩,⟨(R u101 Z2316 101),(R Z5566 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),(R (R Z6943 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z3308,(R Z7095 u85 85),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1060,(R Z4272 u84 84),Z1060,Z1060⟩,⟨Z1657,Z5109,Z1657,Z1657⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z5852 u112 112),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨Z510,Z3564,(R Z7522 u98 98),Z510⟩,⟨Z1242,Z4452,Z1242,Z1242⟩,⟨Z1905,Z5256,Z1905,Z1905⟩,⟨Z2794,(R Z6130 u98 98),Z2794,Z2794⟩⟩,⟨⟨Z683,Z3756,Z683,Z683⟩,⟨(R u27 Z1402 27),Z4602,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2155 108),Z5431,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2942 121),(R (R Z6887 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z790,Z4080,Z790,Z790⟩,⟨Z1541,Z4728,Z1541,Z1541⟩,⟨Z2354,(R Z5604 u56 56),Z2354,Z2354⟩,⟨Z3178,(R (R (R (R Z6961 u6 6) u70 70) u85 85) u98 98),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3205,(R (R Z6986 u6 6) u70 70),(R u1 Z15 1)⟩,⟨(R u1 Z849 1),Z4136,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u27 Z1571 27),Z5050,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2404,Z5700,Z2404,Z2404⟩⟩,⟨⟨(R Z350 u72 72),Z3385,(R Z7216 u85 85),(R Z350 u72 72)⟩,⟨Z1139,(R Z4312 u84 84),Z1139,Z1139⟩,⟨Z1791,(R Z5144 u56 56),Z1791,Z1791⟩,⟨(R u52 Z2650 52),(R (R Z6034 u6 6) u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z586 u4 4),Z3616,(R Z7650 u98 98),(R Z586 u4 4)⟩,⟨Z1329,(R Z4500 u56 56),Z1329,Z1329⟩,⟨(R u37 Z1973 37),(R Z5326 u84 84),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2836,Z6370,Z2836,Z2836⟩⟩,⟨⟨Z724,Z3821,Z724,Z724⟩,⟨Z1483,Z4644,Z1483,Z1483⟩,⟨(R u108 Z2257 108),(R Z5474 u112 112),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2980 121),(R (R Z6909 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3258,(R (R Z7007 u6 6) u70 70),(R u65 Z31 65)⟩,⟨Z926,Z4180,Z926,Z926⟩,⟨Z1622,(R Z5076 u84 84),Z1622,Z1622⟩,⟨Z2445,(R Z5749 u56 56),Z2445,Z2445⟩⟩,⟨⟨(R u65 Z443 65),Z3441,(R Z7412 u85 85),(R u65 Z443 65)⟩,⟨Z1180,Z4366,Z1180,Z1180⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5172 u112 112),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u37 Z2710 37),(R (R Z6060 u6 6) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u108 Z607 108),Z3663,(R Z7743 u98 98),(R u108 Z607 108)⟩,⟨(R u27 Z1363 27),Z4534,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2032 u56 56),(R Z5361 u84 84),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2889,Z6482,Z2889,Z2889⟩⟩,⟨⟨Z757,Z3862,Z757,Z757⟩,⟨Z1509,Z4676,Z1509,Z1509⟩,⟨(R u37 Z2285 37),Z5500,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3094 108),(R (R Z6929 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3288 u56 56),(R (R Z7036 u6 6) u70 70),(R u1 Z104 1)⟩,⟨(R u91 Z979 91),(R Z4240 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1645,Z5093,Z1645,Z1645⟩,⟨Z2537,Z5809,Z2537,Z2537⟩⟩,⟨⟨Z488,Z3517,Z7463,Z488⟩,⟨(R u8 Z1204 8),Z4422,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1892 101),(R Z5189 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2776 u56 56),(R (R Z6084 u6 6) u70 70),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z665,Z3722,Z665,Z665⟩,⟨(R u91 Z1390 91),(R Z4574 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2112,(R Z5407 u84 84),Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z6620,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,Z3890,Z777,Z777⟩,⟨Z1528,Z4706,Z1528,Z1528⟩,⟨Z2325,Z5576,Z2325,Z2325⟩,⟨(R u121 Z3150 121),(R (R Z6947 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),(R Z3315 u112 112),Z7113,(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1067,(R Z4280 u84 84),Z1067,Z1067⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5114,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2592 u98 98),(R Z5858 u56 56),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u27 Z522 27),Z3570,Z7533,(R u27 Z522 27)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4460,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u37 Z1910 37),(R Z5270 u112 112),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2798,Z6178,Z2798,Z2798⟩⟩,⟨⟨(R Z697 u6 6),Z3763,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u91 Z1423 91),Z4610,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2170,Z5438,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R (R (R Z6891 u6 6) u70 70) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4094 u112 112),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1545,Z4910,Z1545,Z1545⟩,⟨(R Z2376 u112 112),(R (R Z5634 u56 56) u112 112),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3186,(R (R (R Z6966 u6 6) u70 70) u85 85),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,(R (R Z6991 u6 6) u70 70),(R u65 Z19 65)⟩,⟨Z883,Z4150,Z883,Z883⟩,⟨(R u91 Z1585 91),(R Z5057 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,(R Z5704 u56 56),Z2427,Z2427⟩⟩,⟨⟨(R u8 Z363 8),Z3393,(R Z7238 u98 98),(R u8 Z363 8)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4328,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1812,(R Z5153 u56 56),Z1812,Z1812⟩,⟨(R u52 Z2657 52),(R (R Z6040 u6 6) u70 70),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3632,Z7661,(R (R Z590 u4 4) u44 44)⟩,⟨Z1345,Z4510,Z1345,Z1345⟩,⟨(R u101 Z1987 101),(R Z5330 u84 84),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2841,(R Z6420 u85 85),Z2841,Z2841⟩⟩,⟨⟨Z732,Z3825,Z732,Z732⟩,⟨Z1496,(R Z4652 u112 112),Z1496,Z1496⟩,⟨(R u108 Z2264 108),(R Z5488 u112 112),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6915 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3263,(R (R Z7013 u6 6) u70 70),Z35⟩,⟨(R Z930 u84 84),(R Z4190 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1629,(R (R Z5081 u84 84) u112 112),Z1629,Z1629⟩,⟨Z2455,(R Z5772 u112 112),Z2455,Z2455⟩⟩,⟨⟨Z462,Z3447,Z7426,Z462⟩,⟨Z1184,Z4386,Z1184,Z1184⟩,⟨(R u37 Z1876 37),(R Z5176 u112 112),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u37 Z2719 37),(R (R (R Z6064 u6 6) u70 70) u98 98),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3670,Z7771,(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1377 27),Z4542,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2060 u72 72),(R (R Z5378 u56 56) u84 84),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2899,(R Z6536 u98 98),Z2899,Z2899⟩⟩,⟨⟨Z761,Z3868,Z761,Z761⟩,⟨Z1513,Z4682,Z1513,Z1513⟩,⟨(R u37 Z2294 37),(R Z5528 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3106 57),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3292,Z7067,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u52 Z993 52),Z4252,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1649,Z5097,Z1649,Z1649⟩,⟨(R u52 Z2553 52),(R Z5841 u112 112),(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨Z498,Z3524,Z7478,Z498⟩,⟨Z1212,Z4436,Z1212,Z1212⟩,⟨(R u101 Z1896 101),(R Z5194 u84 84),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2781,(R (R Z6092 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨Z670,Z3743,Z670,Z670⟩,⟨Z1394,Z4586,Z1394,Z1394⟩,⟨Z2134,(R (R Z5413 u56 56) u84 84),Z2134,Z2134⟩,⟨(R u121 Z2933 121),Z6680,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4054,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1533,(R Z4714 u56 56),Z1533,Z1533⟩,⟨Z2335,(R Z5582 u56 56),Z2335,Z2335⟩,⟨Z3161,(R (R Z6951 u6 6) u70 70),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3321,Z7162,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1097,(R (R Z4288 u84 84) u112 112),Z1097,Z1097⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5123 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2600 52),Z5862,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z534,Z3578,(R Z7579 u85 85),Z534⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4467,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1934 101),(R Z5295 u112 112),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2802,(R Z6194 u98 98),Z2802,Z2802⟩⟩,⟨⟨Z703,Z3794,Z703,Z703⟩,⟨(R u91 Z1430 91),Z4618,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2194 u44 44),Z5449,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z6896 u6 6) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z804,Z4102,Z804,Z804⟩,⟨Z1549,(R Z4962 u56 56),Z1549,Z1549⟩,⟨Z2380,(R Z5643 u56 56),Z2380,Z2380⟩,⟨Z3193,(R (R Z6971 u6 6) u70 70),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3232,(R (R (R Z6996 u6 6) u70 70) u98 98),(R u65 Z23 65)⟩,⟨Z901,(R Z4162 u112 112),Z901,Z901⟩,⟨(R u91 Z1592 91),Z5065,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2432 u112 112),(R Z5735 u112 112),(R Z2432 u112 112),(R Z2432 u112 112)⟩⟩,⟨⟨Z406,Z3415,Z7280,Z406⟩,⟨Z1152,(R Z4344 u112 112),Z1152,Z1152⟩,⟨Z1817,(R Z5158 u112 112),Z1817,Z1817⟩,⟨(R u52 Z2667 52),(R (R Z6044 u6 6) u70 70),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u68 Z596 68),Z3639,Z7676,(R u68 Z596 68)⟩,⟨Z1351,Z4518,Z1351,Z1351⟩,⟨(R u101 Z1997 101),(R Z5334 u84 84),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2853,(R Z6446 u85 85),Z2853,Z2853⟩⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,⟨Z1501,(R (R Z4658 u56 56) u112 112),Z1501,Z1501⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5492 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3268,(R (R Z7024 u6 6) u70 70),(R u68 (R u65 Z63 65) 68)⟩,⟨Z934,Z4210,Z934,Z934⟩,⟨Z1634,(R Z5085 u84 84),Z1634,Z1634⟩,⟨(R Z2461 u44 44),Z5776,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z475,Z3488,Z7432,Z475⟩,⟨(R Z1196 u85 85),Z4398,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1881 37),Z5180,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2732 101),(R (R Z6068 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z640,Z3692,Z7803,Z640⟩,⟨(R u91 Z1381 91),Z4550,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2067 57),(R (R Z5397 u84 84) u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2906 u116 116),(R Z6564 u98 98),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z768,Z3879,Z768,Z768⟩,⟨Z1517,Z4690,Z1517,Z1517⟩,⟨(R u101 Z2307 101),(R Z5538 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),(R (R Z6937 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3299,Z7079,(R u65 Z129 65)⟩,⟨(R Z1010 u4 4),(R Z4264 u84 84),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1653,Z5101,Z1653,Z1653⟩,⟨Z2560,(R (R Z5848 u56 56) u112 112),Z2560,Z2560⟩⟩,⟨⟨Z506,Z3539,(R Z7500 u85 85),Z506⟩,⟨(R Z1223 u56 56),(R Z4444 u112 112),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1901 101),Z5216,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2790,(R (R Z6099 u6 6) u70 70),Z2790,Z2790⟩⟩,⟨⟨Z675,Z3750,Z675,Z675⟩,⟨(R u27 Z1398 27),(R Z4594 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2141 u44 44),Z5426,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2938 121),Z6706,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4064,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1537,(R Z4720 u56 56),Z1537,Z1537⟩,⟨Z2348,Z5592,Z2348,Z2348⟩,⟨Z3172,(R (R Z6957 u6 6) u70 70),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z300,Z3327,Z7190,Z300⟩,⟨Z1104,(R Z4296 u84 84),Z1104,Z1104⟩,⟨Z1735,(R Z5131 u112 112),Z1735,Z1735⟩,⟨Z2633,(R Z5869 u56 56),Z2633,Z2633⟩⟩,⟨⟨(R u91 Z550 91),Z3593,(R Z7600 u85 85),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4478,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1959 37),(R Z5313 u84 84),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,(R Z6298 u85 85),Z2806,Z2806⟩⟩,⟨⟨Z710,Z3810,Z710,Z710⟩,⟨Z1455,Z4626,Z1455,Z1455⟩,⟨(R u108 Z2200 108),(R Z5457 u112 112),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2956 57),(R (R Z6901 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4114,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1553,Z5015,Z1553,Z1553⟩,⟨Z2385,(R Z5659 u56 56),Z2385,Z2385⟩,⟨Z3197,(R (R Z6976 u6 6) u70 70),Z3197,Z3197⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41326 ok41326)
