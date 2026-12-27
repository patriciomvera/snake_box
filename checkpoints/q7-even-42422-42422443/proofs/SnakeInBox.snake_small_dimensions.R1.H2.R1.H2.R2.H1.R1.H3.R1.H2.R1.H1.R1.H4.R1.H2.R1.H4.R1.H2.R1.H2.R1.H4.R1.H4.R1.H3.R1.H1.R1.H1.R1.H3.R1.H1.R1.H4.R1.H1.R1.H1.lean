import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 1044936280432255112) (lf 1135043458626453624) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 57729259970569) (lf 1135012667536048192) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960547) (lf 122059079008326) (lf 7449960547) (lf 7449960547))) (node (node (lf 106507) (lf 3195245) (lf 106507) (lf 106507)) (node (lf 11216124835161333678124) (lf 8412499009715336232988) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 78074720927756) (lf 14430134419) (lf 14430134419)) (lf 13577380161132323209264)) (node (node (lf 5838725143) (lf 1116978477548462108) (lf 5838725143) (lf 5838725143)) (node (lf 16845873339) (lf 9297942726354516951070) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928845) (lf 103364025614356) (lf 123709890928845) (lf 123709890928845)) (lf 68727732019293)) (node (node (lf 990895282651824268) (lf 1035935128759353396) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575611) (lf 9298059827641410191404) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132933) (lf 130855172161606) (lf 130307766132933) (lf 130307766132933)) (lf 70926621089889))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 7315267629) (lf 9298167903037351002136) (lf 7315267629) (lf 7315267629)) (node (lf 1695949) (lf 1117002666804641864) (lf 1695949) (lf 1695949)) (node (lf 68726792429613) (lf 130856782774366) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 9297996768450533867548) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364932) (lf 130851279847436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131061)) (node (node (lf 1261038683667202056) (lf 1116999920575774750) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 35738221977645) (lf 7379535391378320605224) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 127553281785876) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719085)) (node (node (lf 999903581552427150) (lf 1008913531800387648) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11806492703664705601584) (lf 9150620983040286703660) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 131407277777095) (lf 129757942218856) (lf 131407277777095) (lf 131407277777095)) (lf 9482770506747171569856))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877965025420) (lf 6346436651858344083484) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 9372081019704308629600) (lf 15906480325) (lf 15906480325)) (lf 1957999)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 1564839) (lf 8412670146501176623132) (lf 1564839) (lf 1564839)) (node (lf 999917328870719638) (lf 127552744914956) (lf 999917328870719638) (lf 999917328870719638)) (lf 16443416757)) (node (node (lf 120409073885339) (lf 1116999921246863400) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399665325) (lf 9150593959243499175976) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 120956614574106) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726687)) (node (node (lf 10773348927599370584068) (lf 963886881576763476) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 62129454243881) (lf 127555160834096) (lf 62129454243881) (lf 62129454243881)) (lf 3326217))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 6862963500321660567580) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 107761266884616) (lf 16040714439) (lf 16040714439)) (lf 1144045712696983726)) (node (node (lf 99516071190675) (lf 1116999920173121560) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622761) (lf 9150620974244193681436) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 84671925010446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056315)) (node (node (lf 51131384569877) (lf 878304193596047406) (lf 51131384569877) (lf 51131384569877)) (node (lf 7084401006900703232156) (lf 6862999537914772619308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 127555966140476) (lf 15772475619) (lf 15772475619)) (lf 70927023841401)) (node (node (lf 1384489) (lf 123158389456992) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1008908578629353530) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 108864805060676) (lf 128108608659657) (lf 128108608659657)) (lf 3490073)))) (node (node (node (node (lf 286727) (lf 3244337) (lf 286727) (lf 286727)) (node (lf 15772000419) (lf 6346382606463792283672) (lf 15772000419) (lf 15772000419)) (node (lf 15638012103) (lf 9372081002112122585152) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 140750776959046) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094170578948) (lf 3285391) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702697) (lf 9297942725255005323292) (lf 11879702697) (lf 11879702697)) (node (lf 64327672045637) (lf 84671790792716) (lf 64327672045637) (lf 64327672045637)) (lf 1666398940121808978)) (node (node (lf 14429642899) (lf 878294296917508126) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261210) (lf 1026907583976079390) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218653) (lf 120956211920916) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 52228882882575) (lf 1144021519816441908) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 1900648) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002361))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1409359877) (lf 1409359877)) (node (lf 4094009357) (lf 9298275989428408090648) (lf 4094009357) (lf 4094009357)) (node (lf 1695939) (lf 9372062992111659581512) (lf 1695939) (lf 1695939)) (node (lf 13429788193594314358828) (lf 130857722298476) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11879440525) (lf 3449251) (lf 11879440525) (lf 11879440525)) (node (lf 134152768102548) (lf 8265006121918684200988) (lf 134152768102548) (lf 134152768102548)) (node (lf 9003002017000365523092) (lf 8117360102938608271372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852564565)) (node (node (lf 84122707067016) (lf 878296496611885096) (lf 84122707067016) (lf 84122707067016)) (node (lf 68723839311917) (lf 864783494948585512) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862871) (lf 8707854076080038838292) (lf 140202833862871) (lf 140202833862871)) (lf 141304224653501)) (node (node (lf 1859747) (lf 1116999922857476160) (lf 1859747) (lf 1859747)) (node (lf 141300197744829) (lf 9298276000423524368428) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143297191) (lf 140753327095916) (lf 131407143297191) (lf 131407143297191)) (lf 3162371))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 7084306414808068325404) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 1117019159479058534) (lf 15906480269) (lf 15906480269)) (lf 69826572574767)) (node (node (lf 945840594210685075) (lf 3506559) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 8707854071681992327180) (lf 6376087635) (lf 6376087635)) (lf 13872528070710125199416)) (node (node (lf 981886983952629915) (lf 878300894926897196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021037) (lf 1026913081534218280) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585337444088922204) (lf 140747824168986) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358985967)) (node (node (lf 6912548903) (lf 116561319690324) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 9297996781644673400884) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 8560280138883256778800) (lf 66528037642341) (lf 66528037642341)) (lf 3260685))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189365801) (lf 7895981168451274506268) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714383) (lf 127552476479496) (lf 16040714383) (lf 16040714383)) (lf 62129856946281)) (node (node (lf 99516071190661) (lf 878296495806578716) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 9298275991627431346204) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 108861181181966) (lf 53332555767837) (lf 53332555767837)) (lf 8523833403)) (node (node (lf 121506572230805) (lf 1026927929101942830) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808193998979228) (lf 7822257251347178405932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520133) (lf 1605700) (lf 59930162520133) (lf 59930162520133)) (lf 70927023808625)) (node (node (lf 7046766601) (lf 1035953271707844708) (lf 7046766601) (lf 7046766601)) (node (lf 98531217821735768159698950) (lf 8486403099391829803072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 122058944790596) (lf 136904835899593) (lf 136904835899593)) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 102266259734690) (lf 7379562404179991855128) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490495625) (lf 9298167929425630068808) (lf 13490495625) (lf 13490495625)) (node (lf 1958123) (lf 9445804931310846591046) (lf 1958123) (lf 1958123))) (node (node (lf 11611119757) (lf 3441009) (lf 11611119757) (lf 11611119757)) (node (lf 12953460909) (lf 9297969746852769595420) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726246480931749908) (lf 103363488743436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 6862963506918730334248) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 140747421515796) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 114852565098911132447113276)) (node (node (lf 122606218076303) (lf 1026927929907249210) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 9150548925446248644652) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611204) (lf 122060555403356) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 141304358969537))) (node (node (node (lf 106501) (lf 3408193) (lf 106501) (lf 106501)) (node (lf 11068532865974057410572) (lf 6346391615862070296604) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1925315) (lf 1135023662652325972) (lf 1925315) (lf 1925315)) (node (lf 139104127590605) (lf 8707908159957497610334) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1450127) (lf 3187075) (lf 1450127) (lf 1450127)) (node (lf 466967) (lf 9298023790048298139676) (lf 466967) (lf 466967)) (node (lf 1540278906820018198) (lf 7231970430594467725324) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16712114405)) (node (node (lf 1269787) (lf 878307491728326696) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 8265042157312772997160) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612375) (lf 1261594) (lf 140202699612375) (lf 140202699612375)) (lf 139104127525053)) (node (node (lf 3557138473) (lf 963880284506996808) (lf 3557138473) (lf 3557138473)) (node (lf 9445602264933595545776) (lf 7379562416274619760686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071983720075411622) (lf 8707709976285125509168) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 3391829) (lf 4764852231) (lf 4764852231)) (node (lf 12819243183) (lf 8412471988117571960860) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 9372081032898448162936) (lf 7449862223) (lf 7449862223)) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 9150593952646429409308) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 8707908114877520871436) (lf 14832853203) (lf 14832853203)) (lf 141303956283625)) (node (node (lf 15944730714125) (lf 963877534184423468) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472885) (lf 1116985074618597416) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 122057602613296) (lf 17248821471) (lf 17248821471)) (lf 141304358756543)) (node (node (lf 11342766215) (lf 1008923977362178134) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 900818889037381684) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 107764756545596) (lf 66527500738601) (lf 66527500738601)) (lf 3211535))) (node (node (node (lf 9740205152083657170948) (lf 3375461) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 62125695688745) (lf 9297933718055750565916) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843405) (lf 7305793433487435923464) (lf 1843405) (lf 1843405)) (lf 62129856913457)) (node (node (lf 6641530511650192507012) (lf 878307490923020316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622809) (lf 7379454321087469649950) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 129751902421006) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980598971)) (node (node (lf 103914386137229) (lf 1135014320159031342) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 9297996777246626889772) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 129755526299716) (lf 64328745918533) (lf 64328745918533)) (lf 70927023743041)) (node (node (lf 128105521225897) (lf 1144039662764933220) (lf 128105521225897) (lf 128105521225897)) (node (lf 7896134315035445444742) (lf 9371846814931498893376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425576) (lf 8560280149878373056580) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 128655344124066) (lf 9371810764144247308312) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 9150611991234194735176) (lf 745551) (lf 745551)) (node (lf 68726792478821) (lf 130856648556636) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4094074901) (lf 8412553052910864777244) (lf 4094074901) (lf 4094074901)) (node (lf 134705007206597) (lf 120955675049996) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 1261021641035644936) (lf 1008913529518686238) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723570860085) (lf 774711502401011752) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 8117450179329202356244) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768189)) (node (node (lf 855771350710796430) (lf 1144021520219095098) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222010417) (lf 8486529189186280128556) (lf 35738222010417) (lf 35738222010417)) (node (lf 13208364209916567371814) (lf 140752253354076) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304224555201))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (node (lf 15906349229) (lf 711654510547943452) (lf 15906349229) (lf 15906349229)) (node (lf 1810637) (lf 1135030259722092640) (lf 1810637) (lf 1810637)) (lf 1067481769849749676)) (node (node (lf 96766553849992) (lf 3416479) (lf 96766553849992) (lf 96766553849992)) (node (lf 1396149973103722518) (lf 9150485866255372320796) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809414) (lf 8560172032700990390284) (lf 122060220809414) (lf 122060220809414)) (lf 16980549845)) (node (node (lf 85232590957989897477251082) (lf 1008913530189774888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557187765) (lf 9150485872852442087464) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 96767358402586) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513899808129212)) (node (node (lf 6778429485) (lf 109964249923656) (lf 6778429485) (lf 6778429485)) (node (lf 1153027620096901296) (lf 9150485876150976970798) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273498697) (lf 108863462883376) (lf 57731273498697) (lf 57731273498697)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 9297915703657241051164) (lf 11745419407) (lf 11745419407)) (node (lf 1827023) (lf 81372987424776) (lf 1827023) (lf 1827023)) (lf 140203773485231)) (node (node (lf 83417800140907063963435012) (lf 954870333587488792) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825541145) (lf 9150611967044938924060) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 9445804899425009385484) (lf 16846151899) (lf 16846151899)) (lf 1153058410180968632)) (node (node (lf 51129237069837) (lf 1116999921515298860) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996946589) (lf 9372062974519473537064) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 108864268189756) (lf 6913040483) (lf 6913040483)) (lf 1153061709118423230)) (node (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 7379562422871689527354) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 120958896275516) (lf 62129453998121) (lf 62129453998121)) (lf 3227925))) (node (node (node (lf 13490135177) (lf 3457383) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446957) (lf 7379481341585722294300) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 122054918258696) (lf 14430150867) (lf 14430150867)) (lf 70926084186161)) (node (node (lf 7822230220957683957892) (lf 1008913529384468508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11585104751533025091610) (lf 8412490003615593103390) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103322218715) (lf 129751902421006) (lf 139103322218715) (lf 139103322218715)) (lf 16846250171)) (node (node (lf 846763051944411276) (lf 900827139937992756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341883) (lf 9298023798844391161900) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 120959567364166) (lf 130307766132963) (lf 130307766132963)) (lf 70926889590849)) (node (node (lf 1044936280432255142) (lf 1144040762276560998) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 8781695121958818873412) (lf 1925227) (lf 1925227)) (lf 3408169))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 155653) (lf 155653)) (node (lf 11745468579) (lf 1144050657881211000) (lf 11745468579) (lf 11745468579)) (node (lf 13490512069) (lf 1144019866925006912) (lf 13490512069) (lf 13490512069)) (node (lf 8255299691) (lf 127556637229126) (lf 8255299691) (lf 8255299691))) (node (node (lf 122891) (lf 3244397) (lf 122891) (lf 122891)) (node (lf 11216124835161333661736) (lf 8486285986010308657180) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8043744303020015894674) (lf 81373255860236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13577380161132188991536)) (node (node (lf 10671562903) (lf 1116999920441557020) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 7379562407478526738462) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 107762072190996) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492573)) (node (node (lf 1302559) (lf 107214464221236) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644037) (lf 140750776959046) (lf 134705812644037) (lf 134705812644037)) (lf 70926621089857))) (node (node (node (lf 873787397950718084) (lf 3391803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 33538393350157) (lf 1116976278525575192) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679555) (lf 1135017065582559304) (lf 1679555) (lf 1679555)) (node (lf 13429734148749317144620) (lf 140752387571806) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745353871) (lf 3375481) (lf 11745353871) (lf 11745353871)) (node (lf 103366442524820) (lf 9371783744745506291740) (lf 103366442524820) (lf 103366442524820)) (node (lf 990909030104334484) (lf 140746884644876) (lf 990909030104334484) (lf 990909030104334484)) (lf 8389566565)) (node (node (lf 84122774184073) (lf 1135014319085289502) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977629) (lf 7379562412976084877352) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 129752305074196) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719069)) (node (node (lf 1335331) (lf 1026927930309902400) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705568816) (lf 1116987273641852972) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407277777063) (lf 130857453863016) (lf 131407277777063) (lf 131407277777063)) (lf 1157564759124213952))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 6420223628153316507676) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1035953266137808996) (lf 13758931085) (lf 13758931085)) (lf 62129856929839)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 1564823) (lf 9150539909450900865052) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 129751768203276) (lf 1794139) (lf 1794139)) (lf 9298276040562678857908)) (node (node (lf 120409073901723) (lf 1135014319756378152) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665309) (lf 9298167911833444024360) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 122056126218266) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14093889002893577404510)) (node (node (lf 10773348927599370633220) (lf 1008922877850550356) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 129754184122416) (lf 66527500755017) (lf 66527500755017)) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 7084324429206577840156) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 108860778528776) (lf 13893165199) (lf 13893165199)) (lf 1076488969238724782)) (node (node (lf 117110136283283) (lf 1135014318682636312) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 1116978477548830748) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 96766553096206) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 51131384569869) (lf 878307492130979886) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697964) (lf 7084360466799689891884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 129754989428796) (lf 15504007331) (lf 15504007331)) (lf 70927023841393)) (node (node (lf 2751782921) (lf 1117015865977405536) (lf 2751782921) (lf 2751782921)) (node (lf 56630687899719) (lf 7822320312737077985344) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659625) (lf 8117459212916736180292) (lf 128108608659625) (lf 128108608659625)) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 12550791331) (lf 7084252369413516525592) (lf 12550791331) (lf 12550791331)) (node (lf 13490512009) (lf 9371900862525073948744) (lf 13490512009) (lf 13490512009)) (node (lf 1941739) (lf 8781641079862801956934) (lf 1941739) (lf 1941739))) (node (node (lf 1206988890263601156) (lf 3309935) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953460911) (lf 9371729701549977747484) (lf 12953460911) (lf 12953460911)) (node (lf 51132995510293) (lf 7231817308207136849932) (lf 51132995510293) (lf 51132995510293)) (lf 2056437)) (node (node (lf 10671546503) (lf 878296495940796446) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 9298194927933650157598) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 127553281785876) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658419772)) (node (node (lf 10551960982613777399830) (lf 878307492936286266) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325087) (lf 9298113870836938735660) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040516) (lf 1933420) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 141304359002337))) (node (node (node (lf 73733) (lf 3309885) (lf 73733) (lf 73733)) (node (lf 7315365933) (lf 9372062965723380514840) (lf 7315365933) (lf 7315365933)) (node (lf 1794255) (lf 9372081006510169096264) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 140753327095916) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171597) (lf 3473785) (lf 1171597) (lf 1171597)) (node (lf 134153036538004) (lf 8412580074508629049372) (lf 134153036538004) (lf 134153036538004)) (node (lf 1098999269653250196) (lf 8560081960708442816524) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7852564533)) (node (node (lf 101165338640532) (lf 878297596123529256) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723839311901) (lf 9150449844055423057960) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025162911) (lf 103364428267546) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527069)) (node (node (lf 3020234787) (lf 1135014321366990912) (lf 3020234787) (lf 3020234787)) (node (lf 141300197728441) (lf 9372062976718496792620) (lf 141300197728441) (lf 141300197728441)) (node (lf 1071984270166999238) (lf 140753461313646) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567662002214) (lf 7379454319987958022172) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989319) (lf 1135043453861691504) (lf 6375989319) (lf 6375989319)) (lf 62129856700463)) (node (node (lf 1220629) (lf 878287699444989976) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 8412724189696705167388) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 8781641047976964751372) (lf 8255168603) (lf 8255168603)) (lf 1693423836756607032)) (node (node (lf 981886983818403986) (lf 878307491996762156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021021) (lf 9150611973642008690728) (lf 139100906021021) (lf 139100906021021)) (node (lf 193522637217886) (lf 107763951239216) (lf 193522637217886) (lf 193522637217886)) (lf 141304358985951)) (node (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 7379562419573154644020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454227529) (lf 8560289146082511536176) (lf 62129454227529) (lf 62129454227529)) (lf 3293453))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622125) (lf 8412490002516081475612) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843407) (lf 129751499767816) (lf 1843407) (lf 1843407)) (lf 70926084202605)) (node (node (lf 117110136316053) (lf 878297595318222876) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 1163278) (lf 68725987057693) (lf 68725987057693)) (lf 17114833147)) (node (node (lf 103914386186381) (lf 1035935128356700206) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 7896044227642150830124) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 120959433146436) (lf 59930430971973) (lf 59930430971973)) (lf 70927023808609)) (node (node (lf 57727649128457) (lf 125357412712548) (lf 57727649128457) (lf 57727649128457)) (node (lf 127008023060679) (lf 900825486107148352) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 127556503011396) (lf 136904835899561) (lf 136904835899561)) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 128654538801314) (lf 7822284261949826400280) (lf 128654538801314) (lf 128654538801314)) (node (lf 128106595131529) (lf 9371954905720602493000) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925347) (lf 122060555403356) (lf 1925347) (lf 1925347))) (node (node (lf 918828892453707908) (lf 3457393) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460905) (lf 7084387479601361141788) (lf 12953460905) (lf 12953460905)) (node (lf 121510330785989) (lf 107761535320076) (lf 121510330785989) (lf 121510330785989)) (lf 2056403)) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 7379472340983537303592) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 96766955749396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792886373586534460)) (node (node (lf 122608365592731) (lf 107214866874426) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 1008900882047959084) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 127558113624156) (lf 1892455) (lf 1892455)) (lf 141304358772929))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 12685025453) (lf 6420178592157042720796) (lf 12685025453) (lf 12685025453)) (node (lf 1925339) (lf 1008923971792142422) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 8781695136252470034526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155209) (lf 3219847) (lf 1155209) (lf 1155209)) (node (lf 516135) (lf 9371810766343270563868) (lf 516135) (lf 516135)) (node (lf 122609976631495) (lf 103363488743436) (lf 122609976631495) (lf 122609976631495)) (lf 16712114389)) (node (node (lf 17044376608787) (lf 900827139132686376) (lf 17044376608787) (lf 17044376608787)) (node (lf 95507501207548606221221916) (lf 8412616109902717845544) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 122610245099679) (lf 120956614574106) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131228)) (node (node (lf 3020234757) (lf 1008916280780783688) (lf 3020234757) (lf 3020234757)) (node (lf 1153027620231151800) (lf 8265042160611307880494) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 7305793455477668479024) (lf 1908841) (lf 1908841)) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 16040468655) (lf 8486258964412544385052) (lf 16040468655) (lf 16040468655)) (node (lf 6375989263) (lf 76974940848136) (lf 6375989263) (lf 6375989263)) (lf 110621361578709332567638062)) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543145) (lf 9298167905236374257692) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 8781695091172493295628) (lf 16846135515) (lf 16846135515)) (lf 136905641238713)) (node (node (lf 33537051025429) (lf 1008913530458210348) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557073053) (lf 1134999473396514856) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821469) (lf 127555160834096) (lf 17248821469) (lf 17248821469)) (lf 140203773386943)) (node (node (lf 15503532199) (lf 1026938375871692886) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 9371846808334429126708) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 8117450201319434911804) (lf 57731139051561) (lf 57731139051561)) (lf 3244303))) (node (node (node (lf 10268778631) (lf 3539301) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446959) (lf 9371720694350722990108) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843401) (lf 8560172030501967134728) (lf 1843401) (lf 1843401)) (lf 70926084202545)) (node (node (lf 7822122132367603810436) (lf 900827138327379996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9150449853405299277976) (lf 8412471989217083588638) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 96766553096206) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816747)) (node (node (lf 121506572181645) (lf 1144021519413788718) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 9371783753541599313964) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 130855037943876) (lf 7852630117) (lf 7852630117)) (lf 70927023611969)) (node (node (lf 128104984289417) (lf 126456924340326) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 1008911877164236864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 8707854102468317904964) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 9371846792941266337816) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 9371972920119112007752) (lf 647179) (lf 647179)) (node (lf 68727060930661) (lf 140752253354076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961593105864873598986) (lf 3424627) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11363716799950966136852) (lf 8486340029205837201436) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330671253) (lf 122055186694156) (lf 121510330671253) (lf 121510330671253)) (lf 8389599349)) (node (node (lf 1261038683667218452) (lf 1026927928028200990) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 33539064438813) (lf 9297933724652820332584) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 108861583835156) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180253)) (node (node (lf 999886538786652302) (lf 900827140743299136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 70922862567473) (lf 1026915280557473836) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208337187768711561254) (lf 127558247841886) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 141303956119745))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 9150296715071022415900) (lf 15906218125) (lf 15906218125)) (node (lf 1941709) (lf 1144037459111051360) (lf 1941709) (lf 1941709)) (lf 1135037413930401964)) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 9298059818845317169180) (lf 1564857) (lf 1564857)) (node (lf 122060220809366) (lf 108861046964236) (lf 122060220809366) (lf 122060220809366)) (lf 16980549813)) (node (node (lf 85232590957988797898440714) (lf 1026927928699289640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187757) (lf 9298059825442386935848) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 7231970438291049119770) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9335178535360133824700)) (node (node (lf 10773132750418941853700) (lf 1117002671837872200) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 565315) (lf 9298059828740921819182) (lf 565315) (lf 565315)) (node (lf 57731273498665) (lf 8560181059691454447664) (lf 57731273498665) (lf 57731273498665)) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 9371702679952213475356) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 81372987424776) (lf 1958095) (lf 1958095)) (lf 140203773452463)) (node (node (lf 83418980840616371656237074) (lf 1008913529116033048) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639529) (lf 9298185919634883772444) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 81373390077966) (lf 14967070875) (lf 14967070875)) (lf 140754200461496)) (node (node (lf 51131384569883) (lf 1135014320024813612) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 9372080988917983051816) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 1540156) (lf 15504023779) (lf 15504023779)) (lf 1153061708313116862)) (node (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 9298023806540972556346) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 122058407919676) (lf 66527500509225) (lf 66527500509225)) (lf 3375385))) (node (node (node (lf 13490266249) (lf 3539303) (lf 13490266249) (lf 13490266249)) (node (lf 62126769446953) (lf 7822203199355556839452) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698586323) (lf 127552476479496) (lf 14698586323) (lf 14698586323)) (lf 70926084153393)) (node (node (lf 7822230220957885309060) (lf 1026927927893983260) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1414197357364863002) (lf 774706004842872862) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 139103053766869) (lf 8560289127390813863950) (lf 139103053766869) (lf 139103053766869)) (lf 16846119099)) (node (node (lf 990878240020267148) (lf 954870335466537012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 8412616112101741101100) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425541) (lf 122059079008326) (lf 128108474425541) (lf 128108474425541)) (lf 70926889525345)) (node (node (lf 1044931881915957384) (lf 136352529055856) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259987013) (lf 1026926275673751616) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 9445795923012080205892) (lf 7449976939) (lf 7449976939)) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 12550791341) (lf 1144052856904466556) (lf 12550791341) (lf 12550791341)) (node (lf 128106595147973) (lf 9298276011418640646208) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 129755660517446) (lf 16040960235) (lf 16040960235))) (node (node (lf 221195) (lf 3309933) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 783712104586002460) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7231790286609372577804) (lf 1744981) (lf 1744981)) (lf 1007733)) (node (node (lf 14429659287) (lf 1135014318951071772) (lf 14429659287) (lf 14429659287)) (node (lf 12819325083) (lf 900806794409476126) (lf 12819325083) (lf 12819325083)) (node (lf 123709890928797) (lf 108861583835156) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492541)) (node (node (lf 52228882915351) (lf 1116999922052169780) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575583) (lf 7896161321232462676012) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 1802332) (lf 134706081079493) (lf 134706081079493)) (lf 70926620958785))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 1134990677303492632) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 1144024264971518024) (lf 1794253) (lf 1794253)) (node (lf 13429788193594314407980) (lf 129757942218856) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892837519) (lf 3408249) (lf 13892837519) (lf 13892837519)) (node (lf 134153036562613) (lf 7379562406379015110684) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269653364884) (lf 6936768482219049484300) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389566549)) (node (node (lf 101715094446217) (lf 1144021518340046878) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311925) (lf 8265006128515753967656) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195735) (lf 130851816718356) (lf 123710025195735) (lf 123710025195735)) (lf 141304224719037)) (node (node (lf 1368227) (lf 1035935129564659776) (lf 1368227) (lf 1368227)) (node (lf 11806492703664571351088) (lf 1135001672419770412) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 128108608413863) (lf 140753058660456) (lf 128108608413863) (lf 128108608413863)) (lf 1157564758855778496))) (node (node (node (lf 882786900221427845) (lf 3162439) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26941189316623) (lf 6641584557038233780252) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 9150621013826612281444) (lf 15906611405) (lf 15906611405)) (lf 69826572574823)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 1368215) (lf 9298113862040845713436) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 130851279847436) (lf 6376104027) (lf 6376104027)) (lf 2039929)) (node (node (lf 837756402579759250) (lf 1144021519011135528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021045) (lf 9371954888128416448552) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 127553684439066) (lf 1843297) (lf 1843297)) (lf 14093889002893577404478)) (node (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 9298276001523035996206) (lf 1859779) (lf 1859779)) (node (lf 66527500754985) (lf 130853695766576) (lf 66527500754985) (lf 66527500754985)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 7379472334386467536924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845519) (lf 1114120) (lf 16040845519) (lf 16040845519)) (lf 1144045712696787118)) (node (node (lf 99516339658901) (lf 878288799225069596) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 1134992876326748188) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 103363622961166) (lf 68725718605909) (lf 68725718605909)) (lf 8389615707)) (node (node (lf 86322065875085) (lf 900827139535339566) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808194401697948) (lf 9297969755648862617644) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 130854501072956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023841377)) (node (node (lf 3288670217) (lf 1135030264486920288) (lf 3288670217) (lf 3288670217)) (node (lf 98530627489893313900199942) (lf 8265042170506912530496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 8707755023276515573828) (lf 136904835915977) (lf 136904835915977)) (lf 3195163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016803) (lf 7379481339386699038744) (lf 15772016803) (lf 15772016803)) (node (lf 128106595147913) (lf 1008916275210747976) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943843) (lf 8560289158177139441734) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988891270258698) (lf 3342703) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751766697) (lf 6862999529118679597084) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308438262509879364) (lf 84671790792716) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007267)) (node (node (lf 14429708439) (lf 878300893987373086) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 1134993975838375966) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 129752305074196) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672658288700)) (node (node (lf 87421577519247) (lf 900827140340645946) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9371900847131911159852) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004484) (lf 1949806) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 141304359002305))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 9372080980121890029592) (lf 7315234829) (lf 7315234829)) (node (lf 1925327) (lf 8412724220483030745172) (lf 1925327) (lf 1925327)) (node (lf 130307900350637) (lf 140753461313646) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 11879440521) (lf 3506553) (lf 11879440521) (lf 11879440521)) (node (lf 516153) (lf 864776897878818844) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 8707655913298387664908) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 101165338640520) (lf 878300894658461736) (lf 101165338640520) (lf 101165338640520)) (node (lf 33538661785629) (lf 9298023796645367906344) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862863) (lf 107762474844186) (lf 140202833862863) (lf 140202833862863)) (lf 139104664527037)) (node (node (lf 6778331171) (lf 1144021520621748288) (lf 6778331171) (lf 6778331171)) (node (lf 141300197728433) (lf 9372080991117006307372) (lf 141300197728433) (lf 141300197728433)) (node (lf 1071984270166999206) (lf 7231970450385677025328) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 7822176177757792567324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731143) (lf 1144050653250650224) (lf 7449731143) (lf 7449731143)) (lf 69826438291503)) (node (node (lf 15944596496403) (lf 878294296514854936) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639465) (lf 8486511165991677591580) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 8560289126291302236172) (lf 6376087579) (lf 6376087579)) (lf 1693419988130267192)) (node (node (lf 981886983952621714) (lf 900827139401121836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138605) (lf 1035920280788975656) (lf 106115557138605) (lf 106115557138605)) (node (lf 193522637217884) (lf 108863462883376) (lf 193522637217884) (lf 193522637217884)) (lf 141304358887647)) (node (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 7822284277342989189172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 8707908134668730171440) (lf 62129454227497) (lf 62129454227497)) (lf 3326221))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695688749) (lf 774704905331245084) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101173961) (lf 96766150443016) (lf 15101173961) (lf 15101173961)) (lf 62129856946225)) (node (node (lf 117110136348821) (lf 878300893853155356) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 120955809267726) (lf 68725718556701) (lf 68725718556701)) (lf 16980599019)) (node (node (lf 121506572230797) (lf 107214061568046) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 837764096207568940) (lf 4362592315) (lf 4362592315)) (node (lf 7315726437) (lf 122058944790596) (lf 7315726437) (lf 7315726437)) (lf 70927023808577)) (node (node (lf 89464347826477860678582280) (lf 1117018065000661092) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023044231) (lf 9150485886046581620800) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 129755526299716) (lf 136904835670185) (lf 136904835670185)) (lf 3440927)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 128655344124076) (lf 864774698855563288) (lf 128655344124076) (lf 128655344124076)) (node (lf 15638012041) (lf 8486529204579442917448) (lf 15638012041) (lf 15638012041)) (node (lf 2056427) (lf 127558113624156) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 7379535384781250838556) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330785941) (lf 108861046964236) (lf 121510330785941) (lf 121510330785941)) (lf 1859795)) (node (node (lf 13745439023113) (lf 954870333990141982) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064504365) (lf 7822194198753371848744) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 7231970434992514236436) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768237)) (node (node (lf 122606218043535) (lf 1116999922454822970) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 129757136912476) (lf 61029942616135) (lf 61029942616135)) (lf 141304224751841))) (node (node (node (lf 172037) (lf 3522881) (lf 172037) (lf 172037)) (node (lf 15906250925) (lf 7895918118056491204636) (lf 15906250925) (lf 15906250925)) (node (lf 1053962173398220994) (lf 9298185957018279116896) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1135037413930598604) (lf 8781713156148537688168) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1450125) (lf 3375485) (lf 1450125) (lf 1450125)) (node (lf 516119) (lf 8412616103305648078876) (lf 516119) (lf 516119)) (node (lf 118211661586583) (lf 107761535320076) (lf 118211661586583) (lf 118211661586583)) (lf 16712114357)) (node (node (lf 32437673631771) (lf 954870334661230632) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899919622172) (lf 8486403086197690269736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 127553684439066) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131196)) (node (node (lf 6778363945) (lf 1026930679290298440) (lf 6778363945) (lf 6778363945)) (node (lf 1153027620231151792) (lf 8412616113201252728878) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 62129454243941) (lf 107763951239216) (lf 62129454243941) (lf 62129454243941)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 756690506821730332) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 8117197971152999383048) (lf 7449731087) (lf 7449731087)) (lf 140203773485287)) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 9371954881531346681884) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 9445777877827245113356) (lf 14832853147) (lf 14832853147)) (lf 141303956185273)) (node (node (lf 51129237069845) (lf 1026927928967725100) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472877) (lf 1144006672785473576) (lf 139101174472877) (lf 139101174472877)) (node (lf 140752589668572) (lf 129754184122416) (lf 140752589668572) (lf 140752589668572)) (lf 1153061709118554334)) (node (node (lf 11745419427) (lf 1035945575126450262) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 1008905280094470196) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 9445615774628938547260) (lf 66528037642313) (lf 66528037642313)) (lf 3293455))) (node (node (node (lf 110511187370119) (lf 3359079) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416605737) (lf 6862972507520915324956) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159128408264) (lf 108860778528776) (lf 123159128408264) (lf 123159128408264)) (lf 70926084186217)) (node (node (lf 7822230220957885309074) (lf 954870333855924252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1531963) (lf 756691606333358110) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 120955809267726) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816731)) (node (node (lf 121508719730837) (lf 878304193998700596) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341807) (lf 7379562415175108132908) (lf 4228341807) (lf 4228341807)) (node (lf 7315693637) (lf 140750642741316) (lf 7315693637) (lf 7315693637)) (lf 70926889590897)) (node (node (lf 128105521160329) (lf 1117019164512288870) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 9150593972437638709312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129196200) (lf 8781641078763290329156) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3326245)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 1008889886931681304) (lf 4094042157) (lf 4094042157)) (node (lf 876635) (lf 1035937872975020104) (lf 876635) (lf 876635)) (node (lf 62129722662957) (lf 127558247841886) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81605370723245044522893318) (lf 3506547) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916265447573) (lf 837755300114546716) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 127552744914956) (lf 134705007206549) (lf 134705007206549)) (lf 8121131109)) (node (node (lf 10330428896601853558792) (lf 1035935127282958366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860077) (lf 9371720700947792756776) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 120956211920916) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180221)) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96718788228421268288241712) (lf 9150611975841031946284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777123) (lf 129757271130206) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124410592))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 130304812916909) (lf 9297870667660967264284) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679501) (lf 9298276029010826690656) (lf 1679501) (lf 1679501)) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 1515687) (lf 9371846795140289593372) (lf 1515687) (lf 1515687)) (node (lf 118211594469526) (lf 120955675049996) (lf 118211594469526) (lf 118211594469526)) (lf 16443547861)) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 9371846801737359360040) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 107762474844186) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872510601273245884)) (node (node (lf 10773348927599370633250) (lf 1135017070347386952) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 581699) (lf 9371846805035894243374) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 120958090969136) (lf 66528037642343) (lf 66528037642343)) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 6420241642551826022428) (lf 12819226767) (lf 12819226767)) (node (lf 1695887) (lf 96766150443016) (lf 1695887) (lf 1695887)) (lf 140203773255855)) (node (node (lf 83418980840616371454885892) (lf 1026927927625547800) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639513) (lf 9371972895929856196636) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 6936642382528994508814) (lf 14698569883) (lf 14698569883)) (lf 136905574121656)) (node (node (lf 33537050976269) (lf 1144021519279570988) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 7379481350381815316524) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772459235) (lf 120958896275516) (lf 15772459235) (lf 15772459235)) (lf 1148555359906676926)) (node (node (lf 15503515783) (lf 1144031966183538774) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 900822187572265018) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 129754989428796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (node (lf 11215908654132681343016) (lf 7895990175650529263644) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916691) (lf 129751499767816) (lf 14295916691) (lf 14295916691)) (lf 13577380161132323242088)) (node (node (lf 2080579607) (lf 107212853608476) (lf 2080579607) (lf 2080579607)) (node (lf 12819341499) (lf 9150359766565317345310) (lf 12819341499) (lf 12819341499)) (node (lf 121510733455517) (lf 84672327663636) (lf 121510733455517) (lf 121510733455517)) (lf 9372081034554964132026)) (node (node (lf 990895282651873428) (lf 1008913530995081268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 900814490990870572) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 127556637229126) (lf 130307497681093) (lf 130307497681093)) (lf 70926889525313)) (node (node (lf 1044936279962468488) (lf 138551552344176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 1035933474928508992) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742819) (lf 9445804930211334963268) (lf 7315742819) (lf 7315742819)) (lf 3457325))))) (node (node (node (node (node (lf 155655) (lf 3211569) (lf 155655) (lf 155655)) (node (lf 15772016813) (lf 6198808653873847435288) (lf 15772016813) (lf 15772016813)) (node (lf 110514274869385) (lf 9372062987713613070400) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726115) (lf 130855172161606) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 9150368772665060474908) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995625029) (lf 81373255860236) (lf 51132995625029) (lf 51132995625029)) (lf 1007699)) (node (node (lf 10671546515) (lf 1144021518205829148) (lf 10671546515) (lf 10671546515)) (node (lf 16845856923) (lf 9371846796239801221150) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218701) (lf 1212436) (lf 139103322218701) (lf 139103322218701)) (lf 70926889361469)) (node (node (lf 52228882915343) (lf 1135014320561684532) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 8412670155297269645356) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 1818718) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926084087873))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 1143997876692451352) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925325) (lf 9298276015816687157320) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590572) (lf 130857453863016) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927837191354310790) (lf 3424633) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1098981675520925844) (lf 7822284264148849655836) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1098995421161226388) (lf 96766418878476) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389566517)) (node (node (lf 828746454143238280) (lf 774711499381112872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221912093) (lf 8412580081105698816040) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862875) (lf 8560280123490093989908) (lf 140202833862875) (lf 140202833862875)) (lf 141304224653533)) (node (node (lf 15235080355) (lf 107215269527616) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421873) (lf 1144008871808729132) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 130857722298476) (lf 131407143526599) (lf 131407143526599)) (lf 1157563659344150720))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 6862945485923151052828) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738445) (lf 1117018059967430756) (lf 14832738445) (lf 14832738445)) (lf 62129856897071)) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (node (lf 104465954029718) (lf 8265105201110486532124) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869851) (lf 140746884644876) (lf 6241869851) (lf 6241869851)) (lf 1693423836756607080)) (node (node (lf 981871590655615122) (lf 878297596391964716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399599773) (lf 8486529186987256873000) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329693) (lf 129752707727386) (lf 70925010329693) (lf 70925010329693)) (lf 14093889002893577273406)) (node (node (lf 3154452519) (lf 1035944475614822484) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 7084387492795500675124) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 140749300564016) (lf 57731273269289) (lf 57731273269289)) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3162463) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 7822194192156302082076) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 120955406614536) (lf 14966972559) (lf 14966972559)) (lf 1144045712428351662)) (node (node (lf 117108525703317) (lf 878294296783290396) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526441) (lf 1144000075715706908) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 107761669537806) (lf 68725987057749) (lf 68725987057749)) (lf 8389615675)) (node (node (lf 103914386186389) (lf 954870335063883822) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401632412) (lf 7084387488397454164012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 70927023841345)) (node (node (lf 7046832169) (lf 1144037463741677664) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 8412616123096857378880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 120959433146436) (lf 136904835915945) (lf 136904835915945)) (lf 3244315)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 15772115119) (lf 7084360455804573614104) (lf 15772115119) (lf 15772115119)) (node (lf 15638012101) (lf 9150593976835685220424) (lf 15638012101) (lf 15638012101)) (node (lf 16846282987) (lf 8781695123058330501190) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652997285959254020) (lf 3408241) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686313) (lf 7084360458003596869660) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262509879316) (lf 96766418878476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007251)) (node (node (lf 14429642887) (lf 878304192522305566) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 9372080983420424912926) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 130851816718356) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792889672121417788)) (node (node (lf 105014032031887) (lf 954870335869190202) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 963864885774172204) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260036) (lf 2097280) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304358969569))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 6198817663272125448220) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794243) (lf 9298185950421209350228) (lf 1794243) (lf 1794243)) (node (lf 139104127639725) (lf 9445795936206219739228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171593) (lf 3539321) (lf 1171593) (lf 1171593)) (node (lf 466983) (lf 9150449837458353291292) (lf 466983) (lf 466983)) (node (lf 1540282755446358038) (lf 9445525676248111906828) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16980582645)) (node (node (lf 101165338624136) (lf 878304193193394216) (lf 101165338624136) (lf 101165338624136)) (node (lf 68723570810925) (lf 9371810772940340330536) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862815) (lf 108861986488346) (lf 140202833862815) (lf 140202833862815)) (lf 139104664395965)) (node (node (lf 6778363939) (lf 954873085252239432) (lf 6778363939) (lf 6778363939)) (node (lf 869299194305118384) (lf 7379508373079091216430) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1044962122311188646) (lf 103365904662576) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3252619))) (node (node (node (lf 1543626759) (lf 3162443) (lf 1543626759) (lf 1543626759)) (node (lf 11879702695) (lf 8264898035527627112476) (lf 11879702695) (lf 11879702695)) (node (lf 5302181903) (lf 1144052852273938544) (lf 5302181903) (lf 5302181903)) (lf 110621361578709332567834670)) (node (node (lf 46730922074131) (lf 878296495538143256) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825639449) (lf 1008892085954936860) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 8707863078881247084556) (lf 14967087323) (lf 14967087323)) (lf 1693423836756508728)) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 9150620980841263448104) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321437) (lf 1441840) (lf 15101321437) (lf 15101321437)) (lf 141304358887615)) (node (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 9298023803242437673012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738633) (lf 8781695110963702595632) (lf 66527500738633) (lf 66527500738633)) (lf 3162383))) (node (node (node (lf 9740205152083657170950) (lf 3514795) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 35737416622121) (lf 9150359765465805717532) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679561) (lf 103363220307976) (lf 1679561) (lf 1679561)) (lf 70926084202601)) (node (node (lf 117110136283269) (lf 878304192388087836) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622825) (lf 6346436652957855711262) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 127552879132686) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980599003)) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 9150422824656682041388) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 127556503011396) (lf 7047258181) (lf 7047258181)) (lf 70927023743073)) (node (node (lf 128104984289447) (lf 1135032463510175844) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 9298059838636526469184) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 130855037943876) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 128655344107682) (lf 9298023787849274884120) (lf 128655344107682) (lf 128655344107682)) (node (lf 1044945627757707400) (lf 1026930673720262728) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 129757136912476) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067773902854) (lf 3359091) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1146892) (lf 117112149942421) (lf 117112149942421)) (lf 137455329886418)) (node (node (lf 31337759285257) (lf 963877533244899358) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 8412490009113151242280) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 122608365592719) (lf 1135014320964337722) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356260913) (lf 9371954890327439704108) (lf 35738356260913) (lf 35738356260913)) (node (lf 61029808365639) (lf 130856648556636) (lf 61029808365639) (lf 61029808365639)) (lf 141304224751809))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 12684992653) (lf 8264852999531353325596) (lf 12684992653) (lf 12684992653)) (node (lf 1679557) (lf 1117015860944175200) (lf 1679557) (lf 1679557)) (lf 1135037413930598572)) (node (node (lf 1450121) (lf 3391869) (lf 1450121) (lf 1450121)) (node (lf 319511) (lf 900805694897848348) (lf 319511) (lf 319511)) (node (lf 122609976533143) (lf 8117450174931155845132) (lf 122609976533143) (lf 122609976533143)) (lf 16980549861)) (node (node (lf 85232590831888008332066826) (lf 963877533915988008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714830349899516968988) (lf 900812291967615016) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 129752707727386) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345000124)) (node (node (lf 6778429481) (lf 1035937878545055816) (lf 6778429481) (lf 6778429481)) (node (lf 1153027620231119024) (lf 900815590502498350) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755045) (lf 8781532981377116962864) (lf 66527500755045) (lf 66527500755045)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 9150341751067296202780) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695943) (lf 78074452492296) (lf 1695943) (lf 1695943)) (lf 131407411994799)) (node (node (lf 46732801187861) (lf 900827138058944536) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705081) (lf 1026906484464451612) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 9445795892225754628108) (lf 14967070931) (lf 14967070931)) (lf 140754200461544)) (node (node (lf 33537051025421) (lf 107213927350316) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 9298275998224501112872) (lf 139101174472861) (lf 139101174472861)) (node (lf 1859683) (lf 107764756545596) (lf 1859683) (lf 1859683)) (lf 1153061709118554302)) (node (node (lf 15503515811) (lf 117660831318102) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 1135006070466281524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 108864268189756) (lf 66528037642281) (lf 66528037642281)) (lf 3326223))) (node (node (node (lf 11342651529) (lf 3408231) (lf 11342651529) (lf 11342651529)) (node (lf 62125695672361) (lf 7084333436405832597532) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 120955406614536) (lf 5839167571) (lf 5839167571)) (lf 62129722695729)) (node (node (lf 7822230218758660702340) (lf 963877533110681628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414197357364871227) (lf 7822194193255813709854) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123709890978005) (lf 122055320911886) (lf 123709890978005) (lf 123709890978005)) (lf 17114816699)) (node (node (lf 121508719730829) (lf 878307492533633076) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341791) (lf 864785693971841068) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280644) (lf 1622086) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 70926889590881)) (node (node (lf 828759099802173576) (lf 1135033563021803622) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020815994978472) (lf 8707908145663846449220) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 3288702989) (lf 9150593950447406153752) (lf 3288702989) (lf 3288702989)) (node (lf 12175328519692063621130) (lf 9150620998433449492552) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68727060930605) (lf 129757271130206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480967) (lf 3539315) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025301) (lf 9150422815860589019164) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 129751768203276) (lf 134704470204565) (lf 134704470204565)) (lf 8121131093)) (node (node (lf 1261038683667218440) (lf 107212987826206) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860061) (lf 7379481348182792060968) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938719) (lf 122055723565076) (lf 52232909938719) (lf 52232909938719)) (lf 139105067049149)) (node (node (lf 999903581552459918) (lf 963877535526600768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705601592) (lf 9298185928430976794668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608643271) (lf 130856782774366) (lf 128108608643271) (lf 128108608643271)) (lf 1157564759124410560))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 9371657643955939688476) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832738501) (lf 9372063005305799114848) (lf 14832738501) (lf 14832738501)) (lf 1135037413527748780)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 1515671) (lf 8265096193911231774748) (lf 1515671) (lf 1515671)) (node (lf 122060220711062) (lf 122055186694156) (lf 122060220711062) (lf 122060220711062)) (lf 16443547829)) (node (node (lf 120407194837147) (lf 107213658914856) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472891) (lf 1008898683024703528) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 108861986488346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087)) (node (node (lf 10773348923201055637508) (lf 1144024269602144328) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1614019) (lf 1008901981559586862) (lf 1614019) (lf 1614019)) (node (lf 62129454243913) (lf 122057602613296) (lf 62129454243913) (lf 62129454243913)) (lf 3227913))) (node (node (node (lf 13355835527) (lf 3195229) (lf 13355835527) (lf 13355835527)) (node (lf 16040583343) (lf 6641602571436743295004) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 103363220307976) (lf 14966972615) (lf 14966972615)) (lf 1144045712696983758)) (node (node (lf 83418980840616371656237060) (lf 107212585173016) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526453) (lf 1035913683719208988) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 84671925010446) (lf 16846119067) (lf 16846119067)) (lf 140754200363192)) (node (node (lf 51129237020685) (lf 878300895061114926) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 9150368781461153497132) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789603) (lf 122058407919676) (lf 15369789603) (lf 15369789603)) (lf 2105473)) (node (node (lf 8486285992611741450374) (lf 1026943873429831776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9371846811632964010042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835916005) (lf 140750105870396) (lf 136904835916005) (lf 136904835916005)) (lf 3473689))) (node (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124826914795126824) (lf 8264925057125391384604) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698602707) (lf 8560280116893024223240) (lf 14698602707) (lf 14698602707)) (lf 111225898279995991999184944)) (node (node (lf 5838675991) (lf 1116978477548142603) (lf 5838675991) (lf 5838675991)) (node (lf 12685107355) (lf 8412499010814847860766) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766813) (lf 7231817312605183361044) (lf 139103053766813) (lf 139103053766813)) (lf 2072701)) (node (node (lf 990895282651873420) (lf 1026927929504596020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 9150485875051465343020) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 129755660517446) (lf 134706081112293) (lf 134706081112293)) (lf 70926889394241)) (node (node (lf 8560118009301034123400) (lf 139651063988336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 1116998268758130752) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 120959567364166) (lf 8255283307) (lf 8255283307)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p27889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ec2444cdd30e063752430c9a1135a1dac4d4483f90c2222441f4fd1899e14327e7c6f50eb13f3638486249f97009c0f5808b1d560a0a7e4cb5716861dac5ad4fc784ba0b1a7dec3851f7a06827e2c38b06113f0e1308e5299133f0c0b1815b19113f0e64c81571a653f063838e169f7f098430882129f7b0afc1d74fbb8d2e3e3c1e284349f73185434b4fb787360cd27dac61104293ece23c86969f6307ac73c489991321a227d7c03f02ca030c07c4fad814e3eae00b814c9f1b09843088f8c9f2f3e5c34b4fa9806615ac3d74fa788e62faa038c1911ed101be038800100dd3e9621b840f08e93e8e1218eae9f430b0c1d74f9f8932124c7c74f9d82063932361c6c30d2d3e6e0e782e703f13e6608684bc8fb322843ec47e38fc622c441c4f97878a184c21a4f958c2a184c34b4f9384c23dba7c8c4351f1f183c30686969f1b086400c80a69ce30b7c1d748819ce222027c5c01f08693e2617a82169f0f136c0a44f85835208627c1c74d0cc93e06357873a9eff0f1434b4f7d85d20eba7bdc54709e53ca617383b08837106c20c8f289ef300440a54f77877e10447a647cd905a1f327bac7490cc93dce3088f718482085242fc8b310bd3dbe30886649edb184421a473d81861cf27b5c61104313da60618f6789b6051a7b2c02701153d8e0cb8391014d3d8621384210b42198a7afc02700d93d7617f81489eb703cc1a780f68fd322243f447198e321c9434b4f5983ce3ac27abcf550115218e44288629eab397c3124f5387560b1a757c02703d63aba7a8c5a1080a0fca405c86910153c7e0198f1e9e9f07d4092807e9e9b010c21f849b07b13d2e2228e949e93072471b488590d222127a3c44301251506176812c8a7b1504215853c9e8b10b4219853a9e87042425d4eeb871a3baa7a0c6e30ec619243a24f3f81ca3c2e17182a68f9f1f3c45887ba8f7f22843df48bf9e1622fa79ec8b311013cee776829a9e730bc473b4f378a3236fa79ac13505f13cce15f82bb03313cc646088be9e5f0bbc36c4f2d899a061c09b4f2b85860eda794c0bf026d3c9e78e808a907722cc41d4f25826e39943e14f1f9e3e0222791c5ed09553c8623c84bc9e3f0f2c78ec7cd105a210a424c84911421f4a41ac835106e22f2408c8a910213c6e06a829a904323044104f1982b233fa78bc1d30b5d3c562bc86969e27067c14d4ec58bd61b6242cc385076d204e1c886628fdb1a7c25786cd1e1621620c5c18b05723b143f647b78f6e204a788c6eb0ea9214645c88509e1f05546964f0d86a20b7c35d82a69e1723044514f0185b63c023fdc8950ff53c2641988a79152229a783c6b70e6d3c163da88ac9e071bac39a4f0183da1b3477fc7fb112a22aa77ec2df054d067e40788a48337066c161819e9df71a443994ef98d761cda77bc7b710693bd61c383b69de7156c2c34879912a21e2778c6b11dde0af436c48978d6a0b9436c47b98f72225c34447db9dbe1f6a777c55b0b5d3bb6418880f9172203a775c6f70eb120563dc8815057121d646088749cdb046c15c8e6d0fb51f763ee88a910653ba635786d89127225444947df85b207b408f87fb112a1f7a773c6eb0d2d3b9635f82a88fc3056468447b58f6a1f82771c6f70d2d3b861ba86e705ed3b7e46088589dbb1bac3ab4edb88f2129a39ec4d5028d1ce639e868b0e713b660828ed788f212ea76ac6b11d813b4e35b873b0d2216222c8c36f07460ae4736882e8b17075c2b185ac87731a2c34984a4825f162c3468590825304bc15f8128876b0ee415d83b49da32fe461d8783187d3b3e5ff8c4b0ece3132766c0c3028d3b2e3c98ec9870e1d6243ec2ed03fd1ec63d8887c9107220c41ec8a110793b1e17586de9ca301047284ec5915220621f9c3c107e512ae17786de8947128c34784aa9d871a2c34984a09003225440042018e9a154433284330a7107ee0fd82bd04013b0617786dc9d7f03ac2534ebd85e21b7a75dc2f10db93ae60ed8eb78ab616b275ac6b10dad3ace0868537072612ec34987589d6300c410f8eaf81163ab613f8eab8f8a22cc4034e7987fe39e2754c2530cc53a9e1dd856b005a0f323d7c08b0f8e1ebc41e83cc9d4b0b7c1d94ea389e63a863e48e9f9112218274ec3bb0aea00e41e64e9b88f61a5a74cc6b70d2d3a5e01581e900d93a5630584349d27181421a4e9183521a5a747c23b0c713a3601c83bb079a0704745c8410fe721a43f94e8989ae1a5a743c6050c713a160288e83848e0262740c4db086939760188e5d011539fe3848626811702040454e7d88b6198a73dc03903ca0ff473cc04d00d939de35786da8133020c04c4e7585de07da739c2e9076d211645888449ce322cc3de4e6f8cda188a736c8c11029398601080131cc139ae02880989cb30e4c3758e589cd31f0c733c8b10f9d399645887e29cc71f9445987d09cc310dc1ed4e5f910a21a43e54e5d837e1f1c3f8c8a10fe1396e15882b5073d21b6437886c895f11dc2574e598a5e1e2c3ac4e5783a60b1a72ac38d0dee0c22729c469014d394622183da9c9f0dc41d14e4d85d204b2725c65b1c93076c2d84e478c8e072c1254e459c8a31242e68b4e9c8b16d42dd8b509c8716d42dc8c209c83074c2d64e3f8122060271ec28f1c77024412041f1820a12ea0f7c1f103de0b1a71cc2cb061a0e7271bc5590b31) (q (ReplayFast.packedGroup 6 0x438e233853aa1c3009c86fc6231cbe022a86ec02f0115436e83c8696900b399c40250d988be0fca86bc4db0341435635f82a4a0bb184482e4841879a210442187f30f8206fc869c00900d940361fe802d20190c2637883089d173a2c0df50d18f8201b2806ce7b0aea4032867c55b0d2d42e626c90b8a19b136426b90baa19700e42ba83cea19301442278096a0fb104c83e409b848e026a741c4551d05431e16886c8a18b1bdc1c68756903b21b440e50c38716052a819c03720654306433870aa17f11e425250bd89be137485dc57d0b0a1a5a85cc615086942de2228638a16b17ec261841e9cdf17ec73750b3899e3d2a858c451083d42be839808ea15b0f244d150ab827a0862854c49520dd3f1e12c8fc68903120425e50a782d2030c0a550a5899e142a851c7bd0f8a3e32850c2bb03393e4e02d805d058d063e2268f92831b063c0c6485590aa207284fd06f08693fde1e08ff6a13b018c163441b8836025a828c60b20a1426e04b8e69011142662fd86470c45425e222872b093a144a740c6051d0142560f48e78a1270b8c0965091808e01aa847d073011142363088e80a1170e241324e4388c2390a842c449210942262c08e50a10f16842f950858476024a841cf1d1ff9420610f808aa0ff06a42b2504f8d6a413a459c187116541f622085811ff541c68388e6aa0f7093c109507981e21b0407950778066087c2b79075811641ce78e83cca0e31f443e2808aa0df1824836c6070d2d41ae07880f30d820a92834c0bf02a2226a833c1a90b1941961f3824320c7164c33140fb81f606ea830cfdb0d2e182421a505f8b9e295a82ec2610431416e2b383cca0b30efc2208434a0af137c183814aa0ab114c796505388023fe2828c2350c7140ee229903aa09f0b9436d4ff78c0a3fda826c3e7109239aa07dc29701eb03ec00880f49ebf087c0f28f651f623d7a825c60b046a084a7fcc02703d240947fc8f5ea09311042be858507a23f6c289862b0869411e26e8696a08b3ec40455043888a18d46eac72b0e363f6c6ea8696a07f40fc6e95041843e39ec81fcfb11ec940f60af848b116d40ee0c38096a073182c11a901aa06f1c8434b5035888a1c9c31a503389160f2a818c47f0a6212ea817c7c3011d3c561c686f70eb921e62bf8f14903321e440c500988aa4022816c1eb080201b47fc83caa057210c814c7cd0111409e3e18088a04b15bc20083cca0470e2418441418282137426f8e91042d408622085850c7a1ae41ef4847908e1f14044501f8d721cda80ec8450f75406e22085810c71406605f8155026d042e16381070216008a80bce67012d405638186790c51404e35e858ea023186427a500f8d2a163a7d4c5a107dd3a062328e809f130c247c247e787b21eb635e8588801b02fc26380830f5a090c04c87d10fca00347d481a31f111eb6109821503460bd43d687e7027540367fc83cca0170b8c1525009808e3a0a803c4330cbd40164348876a007131c09c500182be00bc0474fff80860f7a7fec48b079d3fc608b80689f53131c05f813a9f2716541f34f8d804e02227c1c43f0086126c1ef4f75899a22ca7a8c047012d3d3e1138f649e5b011c04c4835906a1c32792c46300be029a78fc2471cd53afe0c3889b000e025a329c5fb048e194a721c5a107e520de02f88369c73011c3e18e670131230617a88b988d23e3245bc0811e3d1ebe01987ae916700bc79248b187763ea2100c465040122a61dd8ff09143183c7ba489f80763d3a44ec4651f05226e0428f2c8fc305443f048998d823afa1e5c3bb07950f3e1dd83ce879b0eec1e643e9877a0fa209dc085027504e6042813887cf0ef41f348958b6e390a09bc085026d026e041809a813b020c04e40978106025a1f2c3bd07c921be1b68e3881130204044408d81020232047c081011d214e2348f92906f11847a84829906e20a2401c8371005206e454881a902f22a440b482d9152214a3d9c82d0f651fd641687f48fd720b43f547d7905a1f5a006c8b300191fbe45987ee90b721bc42d485590de21523fec8950ff921a645c889890cf22e445b48239172208a3ffc8c10ffd20ae434882a8f5b22843d6441f9162107a3d4c8b10f51213e45888668d13227c344481d913a1a2240dc89b0d11107e427841e8573207415c481990360ae240bc81905711eae40b82b8801b1eac00647b38f6600323d6c7ad00191ea63d4800c9cd7113c0418e6a9ff700f41ed4f4186fa3d027a1c4811e853b161778ec49de3177c7784ea788023a9a1fbc3c107ed0fbe1e083ee89070f0c24143d9877e0f621fac3c107e90fc61e083f08acb0f142b243d7877e0f5a1efc3bf07bd0f761df83dc87b70efc1ed4f4d877e3d3276ac5eb1da939461df8e509e4b02040a880bf1e4a023a7fcc83b0f793fde23084349fb7134c7ed488b90d2222a7fac57b0b061a5a7f9c7410ca53fc6019822d0aea1eba7f7c6f1042d3fb602a8057058d3fae2fd86529fd3220c31147c1905a1f027f3c61104a6084a7f2c70909e53f8e0268f5e9fc31adc39d4fdf85be0ba40784fdd88f613820c6c18d058d3f6e26886969fb33e3c32f481f857220dc40f4f818f463e043d247e591661f927c2c6131f093f5e2fb85f50ab616c27eac3bf086e0f627e9cc911aba05646954fb18f7a1f1645987c49bab0f0c21a4dd3804e) (ReplayFast.packedGroup 6 0x232877c2d30bae1a843c190eea42b1acc76052138d36175c36452118d4e0a6a907c2df241b1aec152520b8f2e0bac73b520981ca05e28c9c6a12325481e35786d6a40b1d9c80bc6e30e8d3e3680b8f8ca40720bc7988744a403219c45251058d3644128ffc391220147f62898567090a0f3a8fdc6e90e8d428e0138047214601b28fcc2e11dc947de2b3908ea3eb102472150658d6a419220cc419026d0a9e17282a6a0cb0b9436e4efd889e419220cc419012d03b636080ed1df947ce69881591b0947c60ab8d30a3df34c40a88d06a3db1ca431d51eb8f7e01a28f4cceb030e361a8f3c7310c7547960aa8c8ca3c70f041e19180a3c31acc75d51df83b60992424c849031d47761a983b4a3b709fc1698280a3b308dc0bb5081806242028ebc4d5223947563978696a3a3133c22c91d09ebb13540b78f5c9f8f0b1c7e382fd0421474e0f2821f0505447e0b3911ea30701248c151d18a9e14fa8e7d009048e20128bac45322e92016402827ea39b08dc049433587360cd28e5c2ed03ed472616281f6a38f0b8c15151c596b6019c51651c38862008a8e0d079094203ca8dfc0190b160fca84ac02b212946f6226919ea377115c205805907e546e6108801d029540760a6801d042139e602683ff1cf240740c751b79d5a023219ac7070669001e0038136a36b017c72151b382ce01c28d8c0c1024603da8d7cea1011943d621290f4a35b115c20b51ab8e1217ec7aa51a986ee207a2cdc1c90ab2166a8d3c3550e71469617f82149f17137c1818f8aa26b113c89a51a3881211d42948aaaa0cb0144733884520ca0262316c62d163146862098ffaa27f10dc20183d6a00b15642b585ff200a38da89ac8451cce014489a8097095a44fa7fcc401008e3fe28cfc04d07cd4676113808aa33711e48ccc10d097540a621b840307b12196279902910c9465e21d855108e9465689d808e895f1ae425242b1a2760232090c101095d046609082b102311d0e3718742a3270b44365509d80c242728c8c6b505ca0a928c7c44307b143ce0b690f2a31b01dc17681269d7f3afc3e1518b80f204a2794c2931e5146263e1918782ae3afa1efc04107bd461602683fd00d5460e0258814a2ef007400980f6979b01e40964a1388ee123a507c28b0425282e8bb8a0b01a603445e64a0b9416283c06b8a129f53017c23183f0955711847d44aa7954a2a9c1e48aaaa303041425e517f85860aec096446b88d60fc28bec5f7228e36827c5cf8b029545ee14883b4a2f3113c89a517794162a3c06a8aa6913702fc44d5175830e3d428b9c229011d455e21f83d6a1d705d407a50d98d3e1b2a656c5030d721cca0bbc44702ee024a5b0c4bd21b212ea196c42f00ae008c01e812e86370c9c196831b178d297e5b08b6314be0c345314b6396c20c4418b8b6296ff455c59c85bd16692d9e02390eb00d91fa65be8b7b0b922dfa09dc0bf005e1fa409d4b6194c22d841918b6696f336c46564b65a2e62de45b2830d16e145ce8b98b6706322d8a8b9c313064a2d828b8cded1c0a0ff463e516f82021fb28afc0eb22bd45b6019808a84b7096c12f82c6a2d715ec2ce907e9d7f399473384531d7d45a62bc8fdaa11f00cc8475167907a0f328b2c1090045458e25d83eea2c306a47ed47e98fd21f240474ca5845632926d8c21f045236c28afc6c105514576371910b0e1a219c461486b9e6221aa8a4c26f038e16428a3d149228d431e35090c6a2b7229c4484adf8b8a2b7a8acc8211169455e2eb85c1183d2d3e2df85d50bb22d3a8aac0331e4e0f2a8a9c04700d9454621984250126004c10b514f82ae02328a6c06107e540b6016902c8f5f0eec3d7514b9cc6226a8a4d149229617642e58b4aa29745245a885d3188d45262ea85db0b9e2d228a3d1472292305c2e88c20a29317342eb8c18a28f2cdc59c85c9166545163e1808aa287116c23a5017808e405c3e15141844e19b4312513f830614ea89ec15f224e44ee75084f08a2b01441f3450f8a1e109428a41438866050c10c5139860a0c1c3ab51378de23f12446c7cd11193d567aa808ea26b01441f251338e1213d280cc4c7203144c641f84f48fd71fac432512f824a0a74078512d884e109417f912b829644a600e8216a24f00bc0af8088a24b01341f2512382b244860198088a0230eec019848b02be02243e187c70f92107c41e8e9f20220f3a88fc0c3223b0bfc0a5511b8eb61d5415d91198d161b6a760c5ed1d8118fe34e86c68c6f18dc213863e9d97019c2ed8f008ddf14a4765869303e1075601181d5058d1bb637686ef0869445e05181a0881b103402c8e42a22b0efc21f8434a1bf00c42b690dea2271bac3c58732a2231a84366510f8dd20be2886c6a509da1c32885c6e30e893c1635282d5064a3c6a08dc69f02363c14365510986e60e7a883c371073d3cfe21b8ffa86bb0d7479f4fc5827a3f12882c77905ae1b2c784839ea207181431d51018dd61d6287fc43b08e93dee2628f7a9097133c23284348f6300c4116808a8bbb17743d8884aa1fb0e4c3ae506d890641b287dc48320dd43e63028634a187430c76650f7899e438a87ac4330c7143ce26a850ca1e310cc28650ef8d923c241ce50ed807e05cc04950eba02e1eea874c159098e13c2836c63f0c721bb483650e78b023a1a872c49909261a5a3fac7f5110d))) (q (q (ReplayFast.packedGroup 6 0x2cfc5a2877116494c661c3866484ab095412b82c6a62f0cfc10a51d782de475a98ad25b0db617da989c233261915861e2856108694c4673b86db0d66144a987c40908ae496a7b7c2531edd4c3688f843323491d1e7988746a6170eb414a505b9076416a7f4c5fb0ad619a47f453098dfe4a52983c70525d931e663c83fd1c01220e2ba888298ef31dc1fe8dfea60b0b042d84f1da0023c747fe53039c2a0fec6ff4c75a6064c141fd8c74a60b31ec981c40107fa380a980c453083d4bfe38192ec9fcf08cc7f352afa55e1f2a97ece9f09e90fd602c83f4a5f71a4c39952f98b3e41fa84ec7031bb10fde84e84b707ed4bde00e801301f1421e2049086a26b133c89a52f58cd617ec979c70502ba3d52976c66b0c4941d67b28fb121211d3e2b3907483df11842d092ed229a1d3c0f752f1a50605328d1c16323454bbe97586b70bed4bb623085a11c8617d48a680630daa0b1c3a7c2570e9e1982975c5f70bea156c2c752e988c2168475452e78872154c8a152e580be0fc294ac0330a161444242814f25294b8e26a816f0a21496e21c925a9f7308647c28fb8a14b10e42a790a4a5c315bc84740fb801203ea96fce55117140be0a89019205d4b762cd91fb0c9d4b6e8208e049f57136c7d552d98ade389296bc1571ac544ce24584c522654b560af87031ea94b4e1fe8fe2819f033c035408588960212301c1eb1cf1132e30184cb083d4b462e88ad690d71adc2c745498e8e21ac2a44ead9d5a4672967c61504254b3616f82c6a033114404247eb8cb617c2278c4f10fd64062431c8630c5113c6263848b02aa13c21e5c4e707954b2e11287090c514b2672a8f72a58f1e3476e436986d208141b252c5839e07e2961c3830761220e1e688830c4d4b062fd8666a57f1af425050d38bf6113420f4e8b805a3a742ba822103ca210c74587c121a523060c188c0a57b0e1c3ad52bb8916361295ccd850e12356a95bd07f1fb5215623b8855142518962fd8624a56b196c1fb40cf819e1ea2959c86910ee3d22958c5fb0cda4aaa957c8850c514ab61c28353075d4aae01c857504423fa2060c03b0246030407952a985820672953c16702954a9608182c6a547048c0608110a54305d42864fcd844a3f328a8c3c909e944b67a1802280d31fcc3df80689ef318a4950828282d708dc17f816b225a45447bc8092a5433cf440347ab90461eaa946c74118050216042928ca4ff136c93f529f870a0eba853c4d5214d33f6029805f082d1f863f08cfd1a67057c6994cfd8fc233f294ec18124fe05fa750cea1011d4a6e263815909e53eae0c88fab1ca54a6621284330c7535766ae816302be34026aecd5d02ba342294bc47909414a560478f1d07951f8e81987e320314a1611e9284a4ab495481952939b26057c68552919a0e05746ad528f847a479a830c44520c149ce2109272a24b1134892528d899a107a945c60b0c694a2626a911ea50f1af425352858e6218da941c4df208d4a0610b90230425470630591c0a4ff030c0a6527d8d161a442c6527b821a0b1a93cc363027a0da293bc729220149d63d487baa443182c83382169fe711447f952138d6e16328d5c5670dfe18da25ac10909693a2e01c8e8aa34708bc8d5514988ae468a877c2d322910506219814096c709ec877431b86362d8a459c4cd116504ee0a8813a82370b7408d50df845a437a329c66d0ca5453e3ba921296ff08bc8a74b4f969e2dfa897c03b225d445e1c79116a04b00ac812503d877640f27fec0371ff93a1611c8e84a40b16d491051b1807646c28fdc3732409145622785148b770de48fd459b8b76166a8cbc459232d45ae309916aa2230b44888510f86f2443a7a4c5bb1e913fa67f483cc9ec7119c7b150ed888e43b2076c34f01d9483e1a8920ea31f01048c743df88860f7a83fc61320fd457e171915e86bb1aec1ae4f21820a3c82762c6b11d8949ce216863aa4e308e4398860b088a18ea8f3c44523cd49be1e08434a4db1154796526b82060682934c38304c9499e33686509d2b0f0422b843b1d29470617f9129028912d608284b52381499635f8586a4c7094c8d248139026197a930c55b0bc63902748c6b71d21420e0199083224d22de1dd88b6a4bf122c8654f4780823d1a39ec1690e7949762038ffa9e7f104479f525b8aa611d292cc7951e71188e33b8622a4af13540b785129d0b182c17e82149093014422788491d09495678e9000a4a71a3435885b10be5494617886daa49f115c1f8524d8042084a925c0e10045492627c8434a16f182c85b5247a09e17da3dcc4c90f7222d438648b1844e22c27bfc3c31efd491620081eb21a23a9a921c16500e1490635986d6a47f3bf43dd406980d206fe00481be9f230efc24984f71f213aa63088ea8a47b0ef4262844b083d48ee2978758a473159c1eb5237881e43fa91ac441081e16041ed5233898a13d2918c60b042548be01e840707b143ce22390f29d173a2c1e6522d829205340618180a457114c04b5229807e024a868d0d11085458e8a69162a16311e425c4667898a42c20c7c3ff031d1986333842d0cc1489e0618144a44b163422085888cbb196432e8434a4471b9c3864fd38d560a6a644cc891fa53c2e36080eb1e1548860e586471c6d487e34e85d1243b0b6c364521b85ba436290cc2db0bae1b3a90bc6271cbe) (ReplayFast.packedGroup 6 0x413c078535b82c644d29acc6771eb14d5e19e8216a6ab0e443ab53538d6e3bec2c74db1845a36c296cc57525b14d4606a8d1687130e2410b534f996a4d361168deca69740ac7678c51a05631429a4d34b1d9e40ac9a4534b8ed21dc43b18c0498a31df4628502b8f061db481553498ed21d84600502b8ef2313a7e8cdb51b7a122c6894b9d80663f440474b99806640ac1e74b7b97322dec2e18b9c900b201404c53478a8a44f29a2c1e321210c0e26f8302a2670584899534387be3d1c3198512a68308ec881533f87f23d3299ed29d1f0d05de11f8176a67700fc84253399cce3a0a99bc033077602042639336a543153c9505337883e1f0c9715335801e018c75b83daa667182c30985889f9b17ec3368fcca663064429f50cf89ae136421984650e9a440c31c865f0e42433a7cfcf9f25d54cbe2a89142a65b49743d6922ea56b14c495a532b805a0f32994c027011d158e0eb85630b5d42fe35990bea647075c01152b385d61ac43cd86da952715649594a5f887618ea18dca5f06362a4c546830f151d2a4e1908315152530fe991932917ea1dc461f53298ede1e1c60353238f061e043b48bf8a63b181c2b2531b8e063d5a975c3bf087e212a949d29319394b9637482f68a5b14b42938434a5c70564044522b808e48aa96bc6b30db51f9602f846307e504de3f28136948b035452252bb83ca3ac2953c605088a212a8c1d183105d4a4622085810c694a163948634838318cc2c74035806a070293acab106322a4a937c0f305c603e2830c57f20c149b615e82c1076544b602f846307824b948df912c8607030c18192a68ea31c643d387a30daa1d44163524f9dae144a910c6bf0d2d3b361198ecca2d315fc8b451f78322029a7e8cfd10f8d438e26d819121c534be2228d2e831f01340c751d58c1641628dec4db0322051a8d6c02b235946e606192a6a35b07a473c5177846646922eec5950cd20ffc0f4856d0bba46f28b9c2ff03013b3626a816f1d99459e34784baa26b00c48b950f5929206dc4aa50d78d261cd2859c105097d41b619d814aa0b71a3c97541c18532070282bccbb07f63302828c3c5084610c431d92130c713f4641e83ce9ed311fc25d43639dca0d8a6b1d2bb1a0d34be39892e299eb14ac25d471f8e3e4752672cd2f02a23412670c233042533765a78c21183a171459b4cdb8d7a128434a858c98cf4b5c69b4c5fa1ae052a62cc35901ed1ece2458e1683ab358c0b18d94819f0164205924e817702dc05d40cd83aa076416340bb99b61ecc05d903d18ce00cc1dd8081008e033c83680cd18bd033e01983bb011645543e380cf22cd02ee0d6843b0066338405d8c5904361ecc66d81ad017600cc62f8567079a423c41c8e671aba1f8430592630c164694687824324d9317e67781ac8f6706b421d803319c2337466d81ad087602ec3d990510ace423c98e8c5e8f6700cc1dd8081008e41b467280cd8ace0f3442187c122a6424406687b299cb4a149484cdd835a10ec0198ce1017606b498e82291a01336e0d6843b017600cc6708cdd19b640f467a4cdd99ba4c74677856719ca423a067c08b0f8e1efc3e18081019d317e0ae8c5e99cb057467241ab888a18dc94c81ab0a21337698e822919b93b3617f91b8835b22a46c540cf808e454c0d680ce98d33fbc94040bb817600cc3a78cef18d13a6e8d6926f082d39b68c880f69abf11642a7913483c70b6402381e29ab31abc39b4d2b846a18ea67cc7071ef533be21d905099c3022c3e3883d21e9337e219851298d302dc4548e2501764c6c63480cb115200cc83a8f650f861f1c73387bf107a454c1e6856705b207840238cf903c7078c04c809701fa0dec7364c69915231f23d4c1a5043106be606877d17c902ee11480ba8357053c8fb41338a9e3f4205dc0b7035e22a401980bb03c2317c6728d63008e10ec82d806c817706bc62f8ce50176053c83640bb835e33946b088a91ac610ec023821b00660eec040860b20a218ec2b385790afe0f3484788391086399c3e09153212206ac08987a9017631a46af84531e5a04cc04b82431a56060c14a923120ae3b349078e9b22ed31a66348d59089e432409981831ed234aa634c45908760f0420490b92166465c39b41af816e06bc66f8cef19c241b46344ce1835e338287ac3cd0ace4142670c43b04360f1c3059051251e18ec35b8d932442056417f8d3499bf06bc4548e24835f06bc670821b035e4c7421d860b20a218ec2bc857f0e3a47cc823911e835f337c45481af029e43d20d7ccdf035e49d2944cd9502b234da0d7c1af043622a46ca81591a6e447c98682ff018610cc26e84df09b6094491382170342004c86dc1a90206436a0d7ccdf035e49d645490f598d641b685181b5211d06be66f88a9006602049448c6b1a6e04cc22784551afe4ba46d34133808e0eec0d783cd1072210c73387c1012e454c09987b383561eca0d7c1b5035e49d267cc44f08aa35fc8438da699bf22a467c8cdf029e338266fccdf1152338467c4ceda1ea41b2670c43b23ee414266fc8a919f24c7467080c3263a10ec66f905726464142670cce119d9416e3de905b20a14c9e26d911ea64b43d4991c4dd10f14c8638a8696a63f1cc4222863ca63b182c9474cdf99da056488f8cdea63722a467c4ce182b2338293ac04716ce01b40999274964b)) (q (ReplayFast.packedGroup 6 0x37740ad8d36985f04d46984c2d985a13a42758c2e985b30b42768c34a7a343541ef50fb9aae43ec6b553ad85c602cc09650fb82b634b2570d1470bee2b82210c421084a14fa853c3832599391692591c69bef0e140ce4d61969e1dd43b08ae699bf1ddc5724b4d8eea2d32624d075183d039607291c6988f108c217850c83e730640f94ac9a44e471a3f4d20d0a1d0c762138cde83e71fa41278f0b05c6402c35d86b50d7e471c07480e507ba2b248538c4903e60a4414985f7063907ce62385f703e604b269ac5210241312614890ec9593402c35f8f0b238e03a41ee80e501c21ad435d87e9049e0a4c148828b0bee0c74570814b0866085218ec6371892337456b8a6b063a2b2456d4cdd99ba29c45338a6d0c36317a66ec1b514aa293430e8c5f879237da624ca4b156a06d453243f587ea0fc4230858a988f327469a81571ac1222662388891bb9311e38387051be52d3e5728ae90ed22bb25a6cae90f022b4a570cd611a6a056c6c945c78b8e33745a785c30bb62d3256fc5a90c0a118460f866494a72b8456f8a530b7a295256fc5d715bd2b8652b8ae30b822b82622c63b253243ea621c38511292a6e03a812c952b2a542e18a9a8907120c37e8696983f0e1c9664c1d8706076c96645c799ba2d3c62485c716a1225654c81988b9722542e58c1f0b92307260cc0791c99305e2b393ad1c893056171812a96f71d845a24ab99496174455c47e985c60a94346919121aa16cc1278c5f259a1fa410d829316964f1c2d645bf96f616fc62185d5188916fe2e185bf188d2dee60c8c150b7a305a2e5c5cb0b9e31223f4c38705c60a94346919121aa16cc9e9828d03fa01f43f493d116f622542e78ba0a7a339049e885aea7a70e1c17182a50d1a464486a85b3169616bc2d693d188c23dba62fc2e3238e0384074919121aa093c9e891c920ea2d2a54ccc5f02890c7656d8a99063a29aa83ac1d720e94f46010843127a20a1c10c53d19696076c218802104314eb62e885c9127d39164a089fb0b9a27b25a5d3ad1c8a311c5a58c44849f0e0417183af07020b8c96681a5049e471c0968fed249610c49e7c29104254f1627684eb138541d60ee924a968f009c83a4b35966a2d1c2e085d918292d1e59a8b330b7e2d1a59ac5b50b9a172c59a4ac98c3e377251fc22f0e1229c251aca35147e2b1c2908ad4947f147428d8ac8946b28dc51a8519147d4d161f584bca49703a492551c983a24f128c6c2ed231a01dc8e44f45805a114c851903d01121f1c3df87c31cce009c9a246598866150c7a28659072215443ab53cd8aa23e929e5c4d5274d41ce01690731ec94136028844f20994f2636b8eb50d5e18d29e3c2531f694f160e68022a7871a742e486c8a7831bcc3aa4b9d8aea2e729dfc48b22794ef620088a89d2711a474950f1884e43c28f4d1e91a614eee7758393033606847e7810702954c8635090c72183430445241c38c1608520dec1bd20de1c842bf8636837b18e431d857f0af24c82002c1c3000a06f29dcc6fb250137c62ba856d1be14ede5ab876916b54ed62b68deaa7534ea46b753b38d2a1a4427048838072220a587c68b0d22163a580cb0d1602192458753b182064ebe297819c969717045a553a787824e9a9d6d3ad275e2d242db8b4ca75f17442e28c428e271c4c36453ad8bae16f42e48b46a7571ba43a253a98ada15bc6b853a788ae10d29d2c5e71e2d12fe32293a087db3d0c01183ed021e12fa9d1c64927431d14340939f9126231a812c17120494e7616082bb03ed49160169244a13f0efc866909e80d7078c0354847804e211c28a539b8c0a119482c53998882010c1df845908223cfc7ea86bd219a125c84f53978cca197c0ed85aea72b11049175393808642ec1ed504988564122834c82124c5398e8348e6322e94e462a7938f88b211d2808c081098a114c8084b9d845a2e72729c01d0299098e1318e52a453137c26e8ff4a2b711f423d814aa04b112411f92289d7f4b8c0ac8ebe8f7b454c3de883b20491c4e8ad86808e1f0b8490646858e1e1a14389538d8b9218fa84ec2e1058d0e961c281a087430e9415683a098831dc46204fc19f8242746ee4fc18e0a3f025e3c32f063a2f1a9c5c45d08e94e261838fb8a70f1a8478990c6a70b0e7478490c697930c3c1948321179140ae61f8ecfa6923b3c8158c02a7070af4162812ca6f300f4203805900fd4d2639f934885ab0b548835051877e4142042c3bd0109470611c91c08ca7115432952a388b64de2861c0c32185498e1bc92e480ab0154951514f8c22498a88bc6b3252d3e4616d914e8903040c88b410982121202006c155001914062808f90a00b15c48025049877e41229c0c02d0c054dfe3798434835f06bc60851eb83ca009c8408e5d0f8e00248f5537d892e3fd29bdc6bd09494136332865f0486164c82650d3877a434a9bcc3bf086e3db2830c193060a49fa1bdc02b03ca01b216cc57920c1062e1bd82d9038e04540c553779cf64dd61fe923ea6e7010491a51418bf645027acc671048e3d629b8c3fd1df94dbe34a868d09494c6e116866b0bf64c6a9b6c40f22854dae24d9369808640a29b3c40922854d962078f4c8137115404d536387de4d868a68ed6a4c708cc9314cd98e12377a657ccd7195e19b466c535f8916057c89d90009d47057c7519000a6bb) (ReplayFast.packedGroup 6 0x2b6e4108f3115b52b2634f869b18612a8e373861f0e162b8434d8ac2952f29bc7c88a70952b298454e8aa115462a5c54f861f0dc62b8438588bb114e3e445238e5715922a543634add86ea0bda56dc18506a20c2c1bc86e9117e443c2dd87450262145c6fb8b01161a30743228b0a959301f40964a9ba21e16ec09885171bed074635281d09507163491283d894a7478c5294a6b85c634da533c185182a0384074834d06722b748274a53877e0f142118c450b1d231e56080b88f230e1c3c883b6834f069c64947e18fc2231a241c6f51d110f766458cb702aa3212039d15f00e507ce7878d0280e74eb45418c19182a03a41ee818500e6120c529834d069e0d441718d37153607cc533904f159229ac8a38cd094d734dc535828b228e4c3466a8a330e062b6a535d14719aa32ac3818221173d299e0f983ad07521e6c8a38a811956334465c822114ce2e1c2768a6a9537294c0398c15183203a41ee8a9a95bb0ea45af4ac99592491a54dcc9f0aea324a541c07309062a0c0598c9895072a6c0c280730906294c1a682e3150602ac69b8c55016232a456e81e5162d2a0e0c28c1501c203a41a68339275a2a0c05c4a9b9832305407483dd030a01cc2418a53069a0d3c5608cc90aea32da533cb8117160f245cf41d18ff644343718b7280e70b8c039812a834f35ac0af8d0280e707440398c190906294c0c2834d069e0ce417180e901c234dc0d385f707ba299c823928894cf29945358a671536317a0d3cc1901d20f740c281d100e6021c2418a53069a0d3c1a882e3034e0e9c1458a81228e4c345198a6519ba29aa0d3cc1901d20f740c281d100e6120c529834d069e0ce41a882e3185a34b46e685f7030a0a8407080e9010e0d3c19c82e3022637245198df123d6489c56b8c7f070a069a6e6cc1900e6451a696d14702b234b4019808b0f8e20f42fb92d9219613b45cf4d2d9ade34b45408385244d30b65358a710c3629b20e8c0731832294c0c2834d06720b8c6168c1501d203840e8822d1b99074603b829303a137361a78a9b1e1617dc10f8dcc9e170d3419c8a82985b3c2c1168c2c9e17294c0af8f350906294c0c2834d069e0ce40708f0b208f489c8dc8c430866028c10a4f35845a3432785c22d251130b62418a531b292b9e0748ae697431b9c45f91590ff501ce0398e4c95070e9c5af40738d6a30640c282e320ca1b6c09583a90f2201dc0398a830be52d7e0ec92cc95cf03840ec4adf96be30745d04ac1887a024a0f9cc2d03e5076656081a503b208420e8c1f703a22b0256ec21f0442332256bd1b90606411a560c1a51573470c10b4a83830a0a8407080e906720d4496681d71506470c37e8f7f20e92a0e2178022950317dc72b85ee815b0e140568198890706141a680eb06a20d3c18e83392252120a52dc385074a02b605683b68193135426880c88907296c0c2834f06a2120c2a7843903e211fc927448394b603ac0c2834f06a2120c1c387930a9e10e47e78512890706141718483054204aa241c18506a20d3c0759093063a0d3419c82e309060aa407481a714fb0e0c10a41a7878a4b347f681a70045120e7ed848294f74e741db4a5b830a0d3c1a8915f0a1d294e0c28351069a18da075c2e301d604aa51cc3b707063a12519cd931a8a056464e48c7990e479465e41f395b62b042738aca830b07cc1718185118b0b041d745498dc614741bf8548917f0ddc79a47fb863e488a104c8ef11ea241c47c89030d3e22fa0c2c1850b6641940c281f3041216cc17181f88fd323ec011424f91e6008a104c2090fd24eb4904818514a616cc85381f3049e0b8c152868d0b5a16bc56f8f72830b0b8c9069191183e06140f9879d076918fe2208ffe830b0b8c86a87e9275a482410492cd070a0dac8538c1f03e6093c78583b50ebe1e6c31f818514f628cc5458a8715022a1435488c7148648744518f31202e442c28b85210c82191453e8a8303e242cc34a83eb0bee16b20c2c2e31e160dac86a863f030a2b745608ad715b23d045708ab8830b0b8c1b590d50c7e1a8c3fd8ae3153a28e45738185118e29520c2c6e703091fee171836b21aa18fc35182e3118a2bac4638a5b038e0b6c90e827111561fec0f68e8d80ca04b2463c0772739231630d86491e82231c449867c8c7f2a845768a8915b62b9457486e90c921d1446288a70c7d391630d939f0cfd22fe3b588be9a6f01dc0964ae18d3e1a9457442fb914e4e320c2c1c705b6487445188211e62205417d8185202d2b263cd85f69573231445386c695372a6c55c85d320bd2ae656c85db14a12ad600e82188fd303943f448bf8d8e22fc2dd4a9b95722ad23f4c24f259a0e145644209a59a0e14127814f159208222dfc5cb0b7d08263f481f3076a1e640a790a7049e3c2c1718d371d1a10c421382090126003c0098e4484133c2c3f481f3076a1e640a78e8d063a10c417192cd21aa471c54d820924952a6e1da879b153601cc9ce8ae09d1b0b8c785824f03e6429c3f483b50f3234dc3cd92cd1d1a435487d917f183201dc8be50fb889218d2746c24f214e08541718f0b049e07cc85387e9076a1e6469b879b0aa60b8c78593d121f6435410d82970432068c2ba8e8d07f22b8405981f69a6f053c644831d1ee2435481a47e9829e4b341c2824f1e160b8c60a9227275a1fa46444c359b2a)))) (q (q (q (ReplayFast.packedGroup 6 0xcc5294a678ce207ac8e74a6188763a1a52dc0472489296603185a907e5294e77e9144948f011c8a987cf1d0528e633691ce920300c4822909491ff08b47b2450189321402464c4371e7e156c99648c38cd2437a45ec04d105b48fc0364829886e103c1ed48278e122192412c71d0d2d208e04193008a93139c3b2854890370e043cc833f0765141e2839248856b0e4437591011dba1cdc95387348237034c3bc9105056a046a40bc2eb0db12016175879b25ad042e1c7810a90030e3c95247fd8d66494235ac52106fe34d480b885b11910a9e35a82a68ff704f4051819a8fb71ad417282a8821f043c8b2411d81fe11dc06a84b10fb60472184c34b06111eae22b840b08e91c4637f88648ddf0ff405d464b8a0a1282321c5030941180e1fe919e8b8f39a491545bb8e9a3e022c4d1c51855157e9a4934b1811157621c939089cb009c7ab446d9c723d92209c0270c050e9e25e853c84d3009c134808a86ef3d9472f8e6e86d7091c22a880484d33ec4969418580a24ce2070c4031ca102b62e189ec80eb161484f405780ae3932039c6630ead015e0c28075015a299c03986bf069a0d4407480e100ae307c3ce40e9878a10c409340e180e60b8c77280e101d2008c2af915f00ea1afc69b8079150602b4533818506a21e7462485f4846300cc79383ce83bf0f0c1df84230a2212a20e2c1c515a22d3456741c5838a2ba43bd8ae2838b1e0466f412b8dfa3dfa03ac2e300e63b9407080e922be01dc0568a670d7e06141a6833906a204ac1d38075038a17d49668a531fda4c8a0e2c41500eb061419c82e300e63b940708351069a1afc53380ad00ee457c074812b038a01d40ef855f244a1624999863a83bf0d3419c8ab8838b0e9c35f92cd00ae0744541855b0abe077a095c3b70706294c095933314f904ae0e280750826008c2af812a838b17d42ad826924e643fa095ce850b1d02b653580ac81d70b040fc40ad85c604ac03986bf030a0d341a882e3015a04b40758415082204ba075c46d0c761054208855d0b1902b60748ae701d601cc35f82e3038a0edc1c180ad0ab608c4134cfd50b1d08c61718ae7030a28e40e2c2e3016e04b2093c3bf084618ec2c740ad815a03ac5338073030a0d341a7833906a20b8c2fa85c702561afc09381c51f0a16220e2d299237228cc0d9c31d23cd049e7a39025025d02b605682e315ce0742056c185069e02b45218127183229e2093c18506a20d3c544833914ea1b9c5338a870d362b9c18582e30f56228c410812704ce0edc1b582f6824f06141a78a67150e0d44544869b0bb62b9c1718b0b06a20d3c54481c5183e2a2c3b092cd074e371a056c0ad15ce03ac5338185069a0d3c19c835105c6049c1db838703662b8c52a8d6104d2371a0d9c26d1b8e35845a7876315d5049e60c830b04ce0e9c2dd81b315d22a845628a5915c2071c0938abb11461eaa093c37510421ffc56e926304961b840938aec8367187c1bb8ac3120223fc54f8a5715c21b9c1ba8ee1038e209c41488010ffa22f412582310e22192c32181b309ca107c81343778eea0ddc5238ee122b22a8a1bbc3771f2116ee5718ae514aa2b2455b87ab06ef1a6c45188ab114a208444988671dc22a743ba85d70c3e2a54385867f0dc2049e3208756815b2b9c5338185069a0d3c19c835105c602b45378a7114c2290416d81d114ba29b454b8127114507461c1828b076d049e7988f4106ea071c53988150dde049c5348101146102b60c2834d06a207445d281d114ce06141a68ba303a206141a6833916da02b40e88185069a2c6437386a509da06141a6830b05b616ec1bb88bf104a20a445e87fb0ec2206c60f86ef038a205c0808b8e903706141a68ba68f570b6c2ed86cc8b771a942768185069a0c2c3d5881b0b762e9a40dc829117a1fec3b08ba68f572b9c0c2834d05c6049c57d45bb8dce1d8488688b51e622a6c57d40ad95ce03ac5338185069a0ce418582e3162a2e245b482db0dce1eac5c68761015a138c2dd88bf221e2bdc0988159070a066465180a9076d16ee41188c30b76145c2aa47ab81d6061419c834d16d22b9c18582e3183e1bbc09381c5170a2bdc1bb88bf02021eaa056c0eb030a0ce41a68b690dce299c5c4869b15ce0d3c18582e30ff622d441088bf025604b457b80e114b602b48d98c4283a32b9c0758a67030a0d341a7833906160b8c56d8b0103a22c545c48b691f221a6c3ba8491a4021fea0e8c2e3030a0c2c19c834f069a299c0758ae715b62c0403986a503a21bbc09384910eea206c7c888a510a2219c3fd8b6b1dca032c509481b96222e8457744918d4a299c0398185069a0ce418582e316de2e44373847715fa22fc4128829105a206c45e85570e22185c77286bf019612441e3858e824f0e1c2978a5b0eb237dc181812683a31a945338185069a0ce418581d116de2eac3b1837922ba19243228ade83a31dd40e888bb116a229c4108f311f222c7458886e3153622fc5774adb81d6299c0c2834d06720d4458d8ba917162dc416d85d70d3e2c345d6876915b6228c3644b0d830a0d44075834d1716299c5d4869f0bae2b9c1718387183e0edc0e2826716173a347804b0189da2c545c48b691f221dd437388a310423cc445f8af7070a0edc54d8b8d0a5e02c49dd4ae7830a0ea496682e3025606141a6833915cd) (ReplayFast.packedGroup 6 0x10c42118ee90db21ac431a4dcd8862108c1e284291baa1bac7834dc999ba27fc4fd876d134d35866c78ef923221bac66e4d5d927e34de0db8982999333244fe89fb0ef2269a699cd3313c627943ba89e09a6b241447e8775120534ce69989fd0f022802699c77b0eee27ea4d9c9b3137a1dec4dc4d2d99ba27fc3b689fa99eb25f43b9898899bb33743b88783140530c611a8c3099bf337c3b8877d1409337e4ff876713f933764d687691351335603388e2999332e44d58775135132e63c1877d140132de3c189e299573a842794c318862108c01083c3186123ce47c847311e532a62de85c1128132462eb893c99071ac42c64c7f83a616c2634c34b042d29ee1738a7a98bf25dc18c898a98b342b44ce4c558a0a039c2514c4993d624ec2eb89ec988b024410b4b9588622e52621c423002a4732618c6390c763fbc43c41bb801606ea562c431084608f45624c1b83d6291a609c24720e1302e82780f68d8f1a7c3634bdf8d6e161a03ac44100e91ef60f484010f792f4e15f8f2a977b00f421284d71ff64dec1ec4aa1a4ea0c341928aa0975b0e341c882189757057489a4ba7899e0efc24c849316d92e8e34790d6972f182c17f82391ca6085a5cac021042d2e0e17f823922552cf6302845b0cc92c1e023902c96032c0478c8d1895cf2dbc777865e908f16544234817a2623ff23cbc797102d2af655e8ae7172e1da45ca4ae78ede1e045d54abd97462e9c3b58b92956b0b042d7881294fb2b9c22083da94eb03dc575919090c72ad40a5436ba31e3944242856710c613d2000c66d044e0dac12380011d59097e12f86110432084c17e824094371014555454180ee150241ac2d3106a07f2400c6eb0d5e1e2439a474385760af40518afb04ca145c32087428fbb1d84371910c8f6b3c2460c47a187060a2c7be46cf9aba1b3c641816119311cee378873a8d9f3574648469d89b6119c99843d188f612821d0cf3b07410d766b48d4f016a02c405d8c9686831af41e8428787060a1c1db43278616464213ac28714f907f63be827b0739047e0868cf482330d4c8bd40efa6de1eb2072c6331fc1038e5f88c4517a603bc071830b023230ac19580e515790466171830b2419038e08c8b83188a2f4c07782e301c60d6c90640e382322e0c6148c4517a6038c452886717e2304c3c28c2b0f421a6c6ef834106b22f7c55e84eb244504660778c29188a2f4c07188af1dee2fc4609878505ae04641719107073e0e84583836f04ea2ef44008b3c82330ca41938c2b06ba2af2077cc29188a2f4c07188af1dee2fc4609878505ae03bc59e8119023e2e0c13a8c311c9e2c1a08fc0ef167a304c5f88c29188a2f4c07188af1dee1e1416b87a518920e8c6e3836f050a2ef208cc0ef167a304c5f88c29188a2f4c07188af1dee1e1416b839f07420dbc1b68275175a2ef2077cc4517a60b846098bf1143630a407188af1dee22b43da878505ae03bc185920d0f42363a077c39f0742396c1b78267023e2ef40328a7481c72fc4609878505ae26fc86c8c0b1886286c36586cf0d361a742d98c2b1836315459e91f905c2032c07180ef241a472418581fd03f2019413381190fba0e8262ad2191849310e5f882d718261e146214c4598522fc46228c12989309ec6124c45988a1e1416b9193115e3bdc1d0839f06de0db45de8bdf040a2e0c13c8c24988b1e1416b830b06420c8c192830d17062af46158bdf040a44dc5de8b07232622bc77b8e4f04e63092621d0d922be302a618c32918560c3c1938bdf157a30b609e838b0611307e1ad870e983b1a74364428d85ce0a341d74c1986de0e7260ac2df069a0eba5d6cbdf040a2e0a5d4c4cf0a212e8607f8814973f07ac5b34b919f26029a5c7c2cf24212e3606b80d311a12e2e47388ed036e23ea5c4c0ab0fc12e1e8f78cb4970b0bac36d40fd81fa46a25c0c6a101a23c4c8884b7383b60b1a5b8cf33253d2dbe32f81db0cc92db685c8f9696d711049c94b698ac616bc1e2802296bf181432f4b4f868e08625a6c495093a3eea58ecdf11be52c6e01e8fd485b310bc16c4801839e2002534c033233906ce39891e714d206ca58ccc3718721de45f942d985b218d20a8c1511a612c5e308823923cd2c561fe81ac9623115c20490fe961b087c5334565a33a39a474143d7887e13442698ff507ae126421584331fb6167c2b2801907e52c2e7ed84931f1e4452580c1511a652bf621d863895f70afc15d81a087a30f4476d4af781ae0a6a318c62b0c6210d2576c2bb057e04f40ce4aeb98b203ca16cc4d108560b62574c7290472440a573d0cd27352b8610f87ae95bf4d5c0494add8862008456dc38115930e0c10c4ac5953e18ea1a1c343042d2b0e168938695771ae42504ab9840a1bf2551c7150e423dfa54fc71d0e5a3dfa420c02d10812a760d2825924612a6e0f2802b148d1d3e019873123ce18d410d874e8a6714cc8cc4a97880a124c8ab4a958396193471b4a8b886e0f5a461c4c51045221e242923890ff17ec46147cd844e39bc43f88871cce1f347418001233928e611081e514712a26634863a82cb059499d4a878c16112421a48bf8dce22fa53ec2e714eb073c0fb4a73814602e2538c353076504de8ba8187099a02fc09b87d094df116426b8434904b10ec2bf88250c7529ae259855494d310cc84b90a894a7)) (q (ReplayFast.packedGroup 6 0x2b7630d8954959301cc6c783bf076a2b748ee834d06760d5456483b705d60ba469a8d4b195219e46b84ca9802a007c07883bf11be260c56fc0d11a052b26218802115912b76218802115ba0edc1c1821295bb0ed456e8431004201f256ec3b5002a008416f82e905d6363c218842315be10c41df8021002a007c10b833d05fe2b72641c95b18e725643ba89569893254c49c81b112f9266600f842f029626644838c2f124930c6218924c982f14bc7754b01928624464f781b7130d0f764f5862113f90abe60b8c4882432c041ee407d867e085a039cc31055e320c1c18e7300e62444090807d1b1e0ed41df81e1002a006c54f83b11a6611cc0f2807f18e5320e1578c3119520ed2638c431004208e410b4b858672085a488c2af0862108c48886350afe2e142188423122218d42bf82af18620f0c6388879076a10c4211863b067610bc77a86fc98e310c4211863b055e30c46c783bf002a10a400f82e905be3dfc1da8353047e3e2c56ec0f1170e34d2488ce5b055d21c635c84a8855f21c411c82ae90e321c4157c2af129601f40908277134d21c643882af1222269a438c2af00fa25dc4388633036e268a438c431084618d4157807d03c2363c1e283bf002a006c1e08cc90d62163492888710bd22354439807f00ce31c2488cd8f08620f142149191199218cc8218d60826b04d469d48cda1ea06c40da897e90e726ac6c783c3078233244d38ef10ef61d8c4d289a1135a0f8c2ca899e824330c40904871933617a466442af98620abc09045b9999217a44dc457799aa26f2157c2af072a01f40f08d8f077e005400d839b1b6e355c2dc857f03ca318466485e924a201fa2acce3914021e144f243b18862108c1e283bf190618d2157ca9f077e37446188d8f073604861df8db480fb2b7403e86af055e10c421183c5077e00541e18429003e39dc8278f3905de233454f8dd5125a2444250892f126a03dc18680d51a2901f61578add024236dc03986171b1e10c421183c5077e0f0c1e088710762392c1c886390be217bc8808205183e145c03e82d70f0a1e0c4f08e590a52247c4eb81010fda190c4e4407d877e0f0c4f689fb13ea26544c287870ab20b2c18686ab13c615dc43987b71fa6032c03e89cb0d72140c254407d81960354470807d02510ec66c782af076234b2438c2af0762363c6968add0c6636dc2bf8431078a00841e18ee3042d0abe56e83b11b6e363c2188423078624c41578e6f12c61bac43c8638856f0f8c6f042af876224c456e8d8f134e0abc72b8cdc855f0ec456e8931183e25dc31989a30d56269c09080730c2e363c1e283c11c960e444d28edd22021564320857710e221d42cc82af056e36b44d48e5785de39da6d6c517077e0f0c3c089a10a52267c3f6899d0c871ae43214d5994061d9c5004add95ba36dc6c783b11cae332256ec3b11b1e2b744984121876204844988d8f0862008410c8ca91ab2244449f8783128135666c78add92861df449f49118862108c1e284290de237546ac41219b6e10c41e280210852086465481210bd6395c82186f11ab104866548431004208641d88db700e6363c1e283c3024226a44b18e551dd63b8c89c85171d0e269c38786b90f0225dc4ce89a105a23964294891122de267a4b1ccdd134d04866db83b112c6363c0908d2c92e71db44ff4121995210c4010821900e630c46c783c5078639547758ee32272145c743870f0d7225cc4c189fb13921e144f091111cb214a4451891f13ae3b7c0904973877e09cc56e8dac92c732a421880210432363c21489631d5a25cc72a913912da198c3c185e712dd3ab63b8896c9d430e4c76e4e578862108c2f586349b9b355c56ec39b1a950ec661884310042395c1738dcd076208e456e4e878862108c21486630bc618d256ec431084618ea1d8ce5705ce30c4218802115ba0ec419f8355042d39be21884230bd618e272bce571cb730c454f83b49caf30c46c78943127e1dd43b18941128a394e1758790956b393c55a89429c9f24fc17389a69c9b1ddc4d04e398ef21dfc4f14dcda58632441d84db780e60efc6f54ca98862008411c821299230e0410c4ab58eea250236cc3c50782269478b89308ba7174c2ed89ec8b8b0f141e089e91e2e24ea2cac529097101ce2d9843108464f246c785950b6601cc1e283c10b8a332466e8a9f1b9a19bc78b8c171c9a268a337c9f50b9227a22e2c5b318620efc6c785950cf619bc6db86d900e60f141e085c5057a0b9c2d78c9113e91b6621883c508520f0455a45c598620eda2cac5b300e630c41e283c113e63c5c2d782bd05821b6460b8e4d076e269a039ce571ca6393c6c785b31cae394c2e28593186210c421480730cf616f42ca89a91f36198a039c5b31cae394c2e28593186227ac4fd89a705ce38e46c78431077e10a44fe876124fa07e44ff82c1039e01ca2e2cca90b8a27ea729c5b30db2394c17589a70b8224c272bc5b30862108c9e48e4d1c9f16dc2da89fa9c9b0e546c78e4d1c9d394e17786d89c9f16cc6648e3913d939361ca85b31b1e1b143c18cc913d638e631990509be71bac7bf45b98862108c54f82390c7902b62dc80ad136916e62dc8df29b67139c47c4595877e0f046db85951b6537de1e283bf190537ce2db89ba986330c411a90508b8b171449f4df192da25bc3ba89708db3) (ReplayFast.packedGroup 6 0x4823dbccc91b1d0aae5648d8f055633223bcc42f003e052c60b814685c735643bc876d14090aae2d98a75062e0a9435d82b7029e108c00a82e301260d6c15542e3803e0adc0a7842f00e633d40a583bf170d0a960398cf5056e2b246c782a5163a1ce2152c6bb1be6007c0a784310042005415289ad0ed6268428180f30f6e402a152c6bb1be6007c0a78015091a140c07982e305490c5e15b814f1592363c00a801f062e03e435c8de30a06395c3c2878313c1395e4d0876b1be626b26f1c2b7029e005400f80f91a5b1ae41df83c309410c5e15b8ac900e60efc1e1898912ee0b4435083170e720c2c88888a5101e2bdc438899c862f363c56482b7062e26b43b589a10a06267406b83bf1a2d0c5e375814f085e108c1e283bf0786007c38f8f7f0d72267428680d71cb234540a383171caa262a4c4cd8f077e0f0c3b68d2d131201cc39c82b7029e108c1df80151bc601cc39c82b7029e38e6217801f223937961df814f084600546f1d1cd0241262615b814f085e108c1df850d196e340c0a7842f077e007c4c48e59028e3954486813512ea035c4c74135862204d2486c90d01ae24524c4c9cf01ae262265bc3c507861c7a53ac2b7029e2b246c783c5077e00541e1801f13521aac53a85031396034c4c280f90646035c6f240d39b1e0adc56489a90d56140c4e58073078a0efc1e18cf5132a0c4465b8de311c2034c6f2c71f1a29378e35d82e3055132de0a78015003e32dc0794cf58d761bc41a28734996f0b8c35d82a5854a2c7621880210f6d29d61df83c3157601cc39c8d8f056e2b244d486ab029e10bc21183bf002a007c4fd8cdd2226396435d814701f207cc090834901251ede1ad821683e7272c0a78015003e261407c80d7077e34640a7842f003e052c0f946ab8d56278a310c0d71a3112ae1e283bf24c90d0e3db87870ee2279a15bc6211c720adc1a1919102ea1f6a1a1c2b70956188471c80731b1e0d0c75685090d763c0c2464343886200841a142b79592363c15b8cc9056e12ac3108e391b1e142442bc6ab196e2782355c7870f0a27ea246c48d13ce1db44f1448d8f0a1dcc50142b7856e123471c86210a1212ac6c78e570d551ede4ff877313c11aae49f87871271123615b8e390c42142453a84ab00e6363c1e283c30e3e20040db8cf4856f29d458e89871dca1aac25582cb0c42138c71c8d8f078a0f0c6f18505139a337c2ca89db08ee123442b87b70372256c15b92511dc6238c4cb830d1e35378e6c78c6993ca1e1c4fe4b1d94ea12ac6c78b1d0efa34da58eca750d4612ac6c7877f0efa18842718e39077e0f0466f898313c224fc2ca850513ae272423b848d10ae1edc78288df1d7a3c2c6f04a758956188471c80731b1e29d41e283bf0a122c7443589df0f0a27b258ecedb13be1e1c4f54a758956363c53a89ef0efa27aa53acac900e6363c76d8cc889572b240398d8f078a0efc255858f1db61adc66444ab9592268c3108e39159201cc6c783bf0782269c53a89ab1992186c6f284ab126206dc0da89771dd2252a255cac91b1e396c2554a7588620f1401083c30a1226843b78781135a26a435788011dc639ba310ce390c4210c45648a7518d226aa53acac900e6363c1df8a75025e268c58e87031bd929d61df8d8f00e6378c4448ac91d4a3b6c4d18e5b126206dc0da8a749cb7179c2f689a7134a266c3bd876307c626844d68595133d29d64a5835912ed0d0e1ac83428c4338e41df8d8f00e629d4444862106b23a946c780731bc61dfc3be86ff078a0f0476d8cdf13c227ac4c1859513ae06dc49f8f231e1626e478b8e5a9e173c8c2f389b91cb70f8c4f94de3877e0f046f287031bc516561e183c10b2918866c7877d00e63a9476d895713d6188472d4ea59b1e1bfc7524a75886229d471c8c6980e61ce41af802118d129d653a8eac9e130f141df81b1036a261c4f78f018d7e163a756cd8f1d4b2b246644a759c723a947568a751dd30d648c84a75930e3ba417786db056f0efc00a801f0d66273415b88e314ea4d4215bc2ef077e0f0c1e086df23023c8c2f389db137a0adc4fb4ee9930e01cc76d89ef1dcb06dc4a14edf8d66128276dc3c5077e3b7a756ce3900e60f141df8edb1d5a3b7e358858e9db710c4010834323213ab675289ef12b606e44c34ea59c7201cc21880210e721abc39986f11cdf0d7c10b4e5b877e37b271ccac900e6363c4788e391cb6240c737877f0ee624144838e878d5e1bac3994e6f9cde23b472d904f120539be47c8e5b120638e456488f100e60efc00a83c3003e0a5c1658e6f119603c474389050e721abc18584a90e66444c47a86f1120e1ab478d88ef20d22032743c2971cb6240c71c8ac911e201cc6c783c5077e0f0c37f87671112241c1b28ded1dc61c0c3598d1901aa23d2737ce5b12062b244788d8f24b224143be88fc9cb72b244788e5b1b1d38e656488f11b1e38e44818e5b8f0623f271ccac911e2363c71c88f90f0e23f271ccac911e236dc92c88cb0a0623d400f801501e60efc827935111d936de6c7842f08460efc00a83c3003e2414289877912061ff482786b31b5b03c42534d6193f627fc3b089fc9a771dac4fd4d2d8d72129a0efc42f0d66077a564c431004234b4109828b159134b61488ac886a30d447524cd5886210a41c1931899530bac1c391190ead))) (q (q (ReplayFast.packedGroup 6 0x237c4c185db0362444464188a506a6203c69a834f81a22e3a0efca030eea27fa0dac1df08e606d2166c8cd127624b40dc8928836b077c0f9811d096201cc0da92b30db106d608e81df05d61e44149843108520f040e88291195221840f98073209e0b341a783c9129a06d4499434f927625540d8897e859b24d44a781b112f5077e08e82eb0962363c35587910526047416682eb1b1e12c4355838707660d3c2ca867503be29c43fb8c490ef606c449f46759b1e047425886ab05d60e1c1d982cd0ffa1acc1a783c3078a3b8c2188021002a007c0788a71042d0d3e1e183c50d663b8c2188021069a085a166cd8f059a26cc08e82eb09621aac3c8838707662b1476d80731b1e034c3bd82ab8556270a166c11d05d6363c25886ab0f220e1c218842f078610a41e082cd1d8e460436d85e50d163b243ab853b0cc6040c12a42cd823a0bac96b8d8f09621aac1c383b3002a007c1668595069e03cc3ed459592fa1dec4c142cd852e04741758d8f09621aac3c8838707662b142178423002a007c28580f7059a270c46d89e101aa16549e288f914e21fdc76d81b913bd1656694861b0cea277c2f48d26859b0a5c00a801f01ee1dec4e4881511bd04760548d8f023a26843bd89a6823b1edc054885b12ee0474239899a823b02a425889ad0b2a267c0f9899d00e60f244d18ec50d6221cc4989251059a2354033811c9113061c698485ba09e1eda40ac4e701aa34723fbc9530ef6255a355c9ff0ef6279a254c4e309511a9616f838106720eca310c431085e0e0409545d1877e0f0c44c44b19b1e12c439f8d610ed21d8c50044b180e6363c25885d103e61a9482786ab256627bc1e4862113791aae6c785d103e61d8c25880732566034c4dc86219e461882352c9cd0ec62722310cd8f16021d8c15b45d18ba21d8c3b289e08ba327f43b789e48b730f8c703457787c6274a258c0a91b1e26ac3b189a68153363c054873f19bd0ae64e683c913dd02a66c7839501523322152c6bd0b1902a60548a051b1e0f141e183c105723b143588ef112863b8c4fb82a513fa0b4c13d81c9132e17042ca925106da276c47180ff102a1fdc0f684730aed0ae605480731b1e27bc15281f3139a0f2423989bc83e70efc00a83c3003e1ff435992d70ba20b946d640a99b1e0a9405481f30d560ae46c7877d00e627ac06986208573363c3be8395078a0f0c1e08ec50d623bc49288cdf139224fc46f89f30b2a3b8c35282d30392275c4c9847701fe0db418988150572203442d8f1b0962260c1f185b9112d218677886628db326fc4f883c9139d1aae1df83c30d6617446db84a08c4326e4791893f209e34da2e8c3bf0786141476f455992d20f244b3448d92360f2448a40a99b1e0e540548cc9029e005400f848d0ffa413c07c448d829e005400f935c86870e4c9d84317872648ea054c0a903e50c4662187e0856f35744f542ab8792277a069c9eb07922722054c0d3029e0c440548d8f0efa0aac27689c88557053c1888d0881a7034c82781f39b1e0e5466440d3829e363c1ca80d306223322069cd8f0efa02a40694135971a25ec06888d881a7272406b898281530efc25140739b1e0aac0548cdf056e053c06980a9062e0c440f98ac900e6363c1df89ab12ee37b43818d1901a2035c46a87fd133902a61558ac91b1e02a42468121868626b43b789a6815304841e283c30e3e048428180d324b21abc18b81f3056e053c56480731b1e10bc1df801f0e6a1bc40a585591a0639dc0a7801f085e052c1df8a0b026a37340548f328ab315640a88cb102a6322a2accd1519fe055c642448d85562b246c783618686268209ac14f003e10bc0a383bf1416243409a897501a2234a090c0d30d5e0c5c0f982b7029e2b24039843108460efc21487390e663e2c3788361046e048218bc1f301a60adc0a78015003e0c5a155c1f301a60adc0a78015003e0aac18bc0f90ffa03c2155cac9062e0aac4bb89ab01a60adc0a780731b1e0f141df83c3062222241b28ee30d6626742768620862f034c171c6af1be50aae06982b7029e01cc2178423077e0aac3fe851305c60adc0a7801503e6007c06982ab0ffa03e4211842f0a260efc4c389cd0646035c68a8d1909d227943bc8de485570aac15b814f01a607cc00a801f01e20c4403983bf05c70b8c6f64311885e108c1df83c30a261acc25342e39b1e1c0c1df8d6a85570adc0a781f3002a007c07883bf11c62b7c4c342a598d21df43bf89e083e7413c069cac91b1e332415582b705c60a944ca8311091a363c35580d31be632dc35d81f2854b0aac2468ead054a262435d8df285572b246c78cc9159226a424682ab1be61adc35d89a3062e17442db86d8854b123415b814f002a007c15280f90a1b1ae46f9448d9b1e2b2466e89a71b1e2b2466e89731b1e2b2466e89fa83e70efc1e18abb03e5034e15b814f00e60efc00a801f0e72034c281898501f2272c06b8d1485c70adc0a78ac900e6363c00a801f0a1a3374246855905c61bc467a8cad01f226244fd45599b1e2b242868962891b1234430450d9592363c1e283c31dc629d42868559135239344d5450d856e053c039842f08460efc00a801f19ea1ae407c850d0e720d2404981a694eb0f0c1e28ee30dee0adc0a7807308460efc00a801f0ef239547568345195a1cbc1a480f90126) (ReplayFast.packedGroup 6 0x2294449880f1e0a25e407489b50c6a186c33f85c91c4919fe4dc83c5078216cc2f78e4b178e259432082730cfd03a600a801f0d7e47e486a8aeb01d112fe6c7878313360c9e14982e71de90b8e19389bf0f1e01cc17189bc864f0b4c1778327137a0d463ca8e76864f10a421882d3036a1cfc32f89b9136e191421186ff182e26d431a82db8c3638a2169c9b912660b6c4dd8351137a01cc3af879b0f1e266c4df827b0dc60dcc1698a6f136e170425f42d385b626ec1a889bd00e61e6c4cd878f137e0dcc3718933137209ec169875f064e07f44178f311e821d144b28645141626da193c9b912660d444de82db137601cc3cd899b0f1e26fc37183730da21d0c19389788e870b4c039875f077e0f0c353832503fa20d441984e31022128414d848b135d0d4616d89bb137210c401087951b1e0b8c4df877113360bac0e8881b04310b6e49989b90d8a0b6c2fb89b50e8626f46458d8f0f061da44cd89bf070e0d440db8978991726e43af878b243e26fc53788a3191626da3a1c9b51372175c21884230dfe01cc3ba8f910c3618d445588930e861e4c4cd827b0d051d0e4dc89bf14de310c4db86451c690b6e49989b91a120b6c3a1899b11221e644538f91137934264dc8d8f00e61da44de89bf16c71adc6f94743937224cc2eb842f0786007c1e0875f05b6266c3cc8793137a26fc7c888a31e623d044b2828b0706154425c89b116c62534684891301461d0c0cd83af255a41b2684c37f0a42405a5b1c61f04ee1a0a16dc75f12660b6c4dc85d7078a0f0c13d8b63137a1adc3c589bf06e6190c4578ef7073a2a8c34b87171a1230744bc4d0986161adc1868321131a2534319873a8c871b2434f8643135d2d8e1ca82db0d8a26e41e28021002a0f0c00d801f0dfe3e443cf88a5115e203c77b8a13131a1bdc7718b790d7a25e44d7832516c606c447c8371129a093c48983471f89192e1df83c30d7a192a67fc9cb13760f244f649f18d761a5a42bc9f1275626421b0c857134226a43c089a6824304841b04cf5844a362a65bc3c507861c6465b49ad933e14644d64cdf8982251266ec015003e3f7a65bc697085e007c378871702963222658ccb10ede1da44f14cb19a762782321c3bf0786190a656c7690f02279a537c3c50782310c2d54909921229bc4ff49098c9219344f94895870a040c44a44c1898214744844ca9a52623341a98b8a8983145c28c84c1126d322e43a86451e9132161df83c30d821282641c9cd0c362722254c0730ebe10c421183bf0786185c31a857f09521a124c0c9a5130227cc19281fc98e71a0c38986170c822c3c3ae4c69806642ba62fc0f90fc11d1e3a389fc98a3250c30d893e9893186c4f44c438862005400d8429003e0f045b4cb6f16d2197a3f4c021002a006c00f87e90c3623f260ec3c5077e3c025bcc3c507864882576c52f15d929664a58325129119be52c8c5e843b377410e8b788b6b16d44fd85b513e616dc4f545b58cde16d42de89ec982f17ac6fb4bc7878a0f0463f4b8d8b863622086c42f078610a41e084b9097a043429f44c187860f0408684c08d4710bc00f929f0299161e1e283bf0d321a6c351858713d92e1e353869b13092e0e0328416963b139c7094b1b815a17144db85cf13e92bde0e7926895bf008400a801b003e27b44bf87e91586032c3f042f78dce0db418982f695bb280460e89ee95930f0c1e08f98958b02a403989aa896301cc2588a0495770f744ad8add12ad0f761ee861f0c3a27ba53ac43108460efc539c63b025d0c66039875f137626344bc8319158529c628d89dc83db0b6c0f64a6f8c8e27e23a3c0730ebe275c4fd89ff123e1a6c90e86e306fe14843a388a294b30c94189897483db07b477f8f9094270b4c1b6831303f9282e2d980730ebe0f141e08e490bbe19044da8e450e89270e1b68313073926ce1b984be93130df49d146a5845e1a92310c3870c4104862a2812092e7182c5c14963805a46124a9c69f142523e63568af691b70f0c53748d5851629ca45fc23d23d90cae1678f1a82370cac08d43f580b20fd244cc329178d21ce3b88c50869f133c1a74287805e0a1a430c4592799216e01983cc863f0c7c45f481588b643fa099c43902651ff622090e68f2f1abc3cb47f988222c6a299c47f0a651fde2308a588f6f0e1c96340738dfe01ca3c8c02f205d1b362fd90048d57109486746a5805e4bca265c02f25a90fde15f83f6887f10fc9a1434f88724a82143c22f25e9077e22884ca836b0f141e093a480e7363c0da80731a6504760a587e080e711cc0da811d096202a40398d8f078a005400d83c103be0e1c14389bb13f61a941db82e705d22ad4470807f0bb2019c1a7896f1c9617d463a434f836a04746c784b103be0e1c1db82df130a0ba447080a905ce2ad416483b5061627ec13881c7036207b464187f923ba203c1a789028d4b047433ac4310042165614593ce850f04746c784b1036a077c1c380a90d361dd44dc859504ce19d41d9830b050e24fc16d85db0d9a228c41086a503a237c2352cd8f052231cc0d88ee113061a944c94287823a363c25881b503be0e1c054869b0eea26e42ca82670cea0ecc2188021050e338233ac3c507820ba472788df1d96071c0e48df11c9627ca2cacd8f0eea047425881b503be0e1c05483b5076e0c2c17482df1c9e)) (q (ReplayFast.packedGroup 6 0xc5c8c68319919e232c1a388d2862f24a44738347125d0b4e1858cc913fa28044d585d50d8e2b0c45780cb01aa035c77b88e3120a0b4c133827b231a250a169c2d113560c2c14b938510de0dc44cb8923068e49e41a1424f84e63062125c057023603940808cc9158a159c12582d313fa28044d585d505a2093c863830d115e265c77b820512e209cc1b783a285a7040466482d313520c946ad42f9877e0f0c95f42d3958a0a5c2b383c50786093c19283310cde269c4788ee30baa1af4863899d11562294449885107860f042a98551097238fc78a899f019619044a987090cf9093e2a983c11bae37641fe83fb18de2b0c05990831965092e02b811b01ca040421884230c76092c1698ddd049e0b8e4fd861f12b10b4e14b832f14b1093e02b811b01ca04041258423086218ec66483c5077e00841e0824f025e17d47258212849f0f141e0824f0b66170c2ea82b39e2e27ca127c423086218ec6ee83c5218e2b0c452880f024e1af4127861f0442269c16e8daf054b0a244b6424f81961a9c2188021129e0cac467918d0512084a125ccc913fa28044d5895b05ae175413c832103624e146d7894306de0a244b84101870e1e4c0398a01020245ec794824f12b504063c980730862108c0f6863b04963b2418b81011245092e1df8b0e82030b444fe85d508620f1428b852913b604043f689cd0d7a049a0f6c79300e60e1c14891dd06762f4c4828779132e30bc9d789228237108c21482d300e60a94169807303da046c1258976823707b416982b3130a0b4c0f682b31306015c2ea811a856701cc125c3c5077e0f045bc86bf0e9243542c681fd857a0b847eb411b85a601cc3af82d70d361b24455889303da1e9c02b83bf130607f408d824b0cde0e34102895f04e61544639424b930601cc3af82d70d361b24451882105f20a3c6d7827312be081418c41fd930610c4211863b1292187c1948ddc823701cc3af82d70d361b242b383c5077e0f0410d81fd125a0a3c2c681fb0d7a00e4002807712f61fcc46887cb0236023c476809120ad07f64c188af1dee228c3ff83c5078209ec5098975040a257c0e3836f0496391c32085ab130107b616980730ebe015c1e0830b05c6260c5c38977130a175416b86c9115e3bdc1d9834d125a29d413d81fd05ba0acc4af81ed050a0ff46dd434d80e61d7c4c185d505ae1b24452886710a2228c41083c507860d3437389751dc61af44bd8383061601cc3af843108461a1427688ed068e18ec71243b380e61d7c4c18057130a17545c382d70d92229443388511156224c451882106160f141e182f9069a1b9c4ba8ee30d7a25ec1c1868509da23b41a3894904f21a0a1c1c97b0dce25d4343861f0e022524247828f068e032c476918d02690d3618580730ebe0f141df82ed0c2e187c4a4858f0d7a25ec88688ed068e0c6617b897485f326144c180730ebe0f141e0892d0bea09ec72582dd12bd0b8e5bc86f705c50bb634d82d721821b2216ec69b05ae1ed436442d3930e2de437b82d305ba0b8e6388c1c85bb1afc1e283bf05ba43542c682e10be90b765bc8ac50e920f141e085b1057a4352169c2df070e1afc21883c505a60ecc1a6812685a7108c21482a58f2611d2127c1b1128504c64c783c9132103a647a83c911f50396211842908e9015e2148057084611d202bc9b905a60b8c4dd80e9137e1da46c780e505ae0b74168899b11ae25e43cc85d100ae26f44d78105020626c435a891281cb26ec4dc89bf0ed2363c1528021002a006c00f80e513360a4c3cc82e7137a1a6c37186c9114622944108f3110ce3d044b28383075e0c2c386870b0c3e253460a833b06a6263418c824f06f2055417c40e5937626e44df87691b1e0a941ca879f0c86228c457887510423bdc098830b01ca1c3c4bc40e585da2634378830b137e10c40108015003610a400f83230642093c4a68509040a03943328965136a2f1c54a89b685db0c341878979183e2532098c3730ed20e74139827912ca253410292e5131903a64dc82d305c626ec1528021002a006c00f84bf0ebe1e2c3c989bd13361a6c16b86c9114622944578821101e3bdc27880e9057e0aec17082ed12f2235c1928b8f05aa0344489824f0a5e2bb40ce898d02621b9c1b682f889e3099c1478289129a25941948c18854b0f141e085b30b7a3c5c4db40e993720b4c17189bb097e1e4c4cd8431078a10a41e080e900ee0a9478b887d136e073c2de866312ca09cc3238dce854b0b4c074807705c626ec4dc84bf0f26266c16b878b137a1a6c3af83c5078616cc36488af1dee0a94278857f03ee3b8c0e7898d12ca09cc4e144f193720b4c17189bb097e1e2c4de879313361a6c16b875f0b661b24452880f054a30748c6897901960c9414d42a593761a6c16b85b30d9222ac449867f137103a617189bb13720b4c25f879313360b5c3c589bd0d361d7c46b80e9135e0a942d986c91156224c278867f936a186c33f44f185c626ec4dc82d3097e1e2c4de869b0f26266c16b875f0b661b244578ef7114a219c45188210a8a0f141e186bd1dc62634373831324460db417c870b05aa13c430b8c1d06310a964de869b13720f141df83c11e2e26dc2de86c9114621d43a182a513691d0e1e083c51e2e26dc90292c512c903a646b899b137a1d7c4dd89b90862108c242921b1156) (ReplayFast.packedGroup 6 0xf0423a85511a5a128c25090b10f3e0bb42fb80e9113e01dc66a8a8120f20ebc02a816703350bb621884231a5a18d424283c120ae38941ee857504610b4e06a80a9084610a416942e39c1a38cc7188dcb19f6333411382dd848e0b56019907082230354054842308520444169c475055f140c2a984b0855b0f0463a411181aa02a4155811101aa02a402b83c11a5a31d43cf85f70bde0b9c0e981f68223035405482ab1a5a04443cf42ab9a5a12c2152ccb1140632b44ff429786c21e946c740ad878a0f042d985d3015a2c6c2e28f170b9e2502125c24b13ce29c4492424b8496246428c89168497147429089d082632504561892c822310c4211863505260a4415785f71576389206ac0a90db233fc02b84310852034c14d876901aa044462c82d706e6092c3208665054a0f249e188a31e621d1437086e9052e04c44bd82050372253a152c37305ae1da44e286c711463cc43a288570dc2081414b895512fe09e41909384849702a436c8cff00ae034c3b48d8f02221e9414d83c3078203a453785510972092c1e48b8d13d1092e1e089c7138219141f18e0e8223035405486d919fe015c06987691b1e108c214879908e903a62fb8bc70bdd035605486d919fe015c069829b0862108c21486350572035432f85ef1c4a186c4f486451c4d035667f805705721a6c05486d90dc6034c3b48d8f0f3e29bc2fb82e705262f1c3208cd5075e0c2c06a89c50c361c2c45d88b5114e3cc49e182ad2215035615c869b0dc6034c3b4829b0d8e228c4528f3110ce442c38587dd06fe2aec07492ad091902a602b80d5049604440698cff01ca0a9415c80730eea1e4c62c82d305ae02a406983c50782392c15582730ab10b4e0698431084618d42ea80a91c4a186c2c38abb19720b5c16a88af1dee22ac44983c5078610a416986410cc61d24389828504f624ec0e781f905c21b0a169c431084618d47128e2701a62aec30d866d13860b4c098820512d10b5656e85870d910b4e34186810c8e31244fb42ab8baa0f141e183c10b5619043a482aa8567314449d42a581ca03540888cff00ae034c2ea824b078a0f0c1e085f70bde392c5e38641054a1d7c3c9874918b20b5c2ac827305571a5c34c8712854b2b14152838705260eda088c4230852044423a424f923630bc4c84111849603540888ac5070e0a9412783b6854b2b1403982e705be2c02088c4310042093c5d68110849f03542188423049618d402b83bf078202dc63a85f7051e2aec8b8411181aa092c21884230c6a015c1e283bf00420f040888c7522e217dc2f7824f1576392c5a78e3c822304441df801500360a9403f8c55049d0a9606a84310846092c31a805703c207d496c85c5171a27b2088c111049f1d7c06a83bf002a0f0c00f85530aa232142508ec309461d7483c824f0bee17bc2d18330849f03542188423049618d402b842f003e0f049818c75016602bc03b8123055e06847128b010aea051c3848ade8223015c06a824b090a10c42118635078a0efc00a801b0782053c62a85051d861544858875d022231d4059807f20ae3c5c2df8b9d1c49044606a83c50036007c1e085f70bde2a042d18e4b022207dc2188021015e42ac0cd424b8a1a03943c58d8f0496035402b80d30f0633fa125c6eb052e035402b824f049625fc1e4850d12f50a5e1e283c313e1093e06a850d19fd092e14b86eb01aa015c2178015003e14340698c590f1a3b246c78781055639642ae811b067e0d5c1aa814d01f22b043f080e8823710c4211917b0c721ce206acb6301a90406394858e81ab015c1e283c302360a5c07281010496035412789cb0d7a3b8c3258364849f0354125830b00ae046c072810119920efc1e1829b1586093c065928713990a6e1e283c10b66176c2e185d5056624fa127c057023603940808cc904960c2c06a829b05a20f141df90c71586229445780cb10ce3bdc16a82a505a6163c12786bd13910b5618585670862108c1df812f0c2e18ec11f868521063302169d0c7115e3bdc45288671146208456180cb052e0f141df83c1054a163c35e89671c9617d4144918d11b204d416a88f5122a14bc3fd82f7131d0a961e283c30c2e15fc25482ed1dc61b9c4c7429b878a0efc4d589a7133a175435e90c71586229406588670b1e12a42c640d584960c2c02b811b01ca040466486ad05a603544d489a70baa464c56188a50916035c43392230d0a23c44c5861f068e252a06ac05702360394080824b05a61ab41858cc9077e0b2c06a89fb23262294407886705360cac47c80cb0916237c47e92230d0a264c30b8347025e255c2d981b1044224fc16e82a52319035608d82cb00ae0394080824b05a60c2c6648297062e0b8c2ea938505ba464c561837106da229424580d501ae219c342861f06320ca41a1834706d223aa1a1c9610686243a194c9470686242a171c2cb0d5a0c2c19488e1069a20cc418881110ce0a6c47c848b1206488c3428995068e0b8a1a6c24f073a25bc1b88921068714bc240432985961ab406a83a0862f015c08d80e50202092c1698cc9078a0f04133827304f609e418b895912de250472581cf13ea0cc447083291dda3c12198c07723950ca6242830b002a007c1e08aeb11c2035416a8921159227641f18d1a862f1ab418585d523262b0c45280cb0916035406b88672446))))) (q (q (q (ReplayFast.packedGroup 6 0x24c1fc811b035904862178429021a14e421883c1015602d40488fbd0496387c7008ddb19ee36fc82682251c4219b44ab41118152024c239807d0f1a043406a8415085e10a429c8431004232fc1258c2d11aa086206ac0a9012610542d9847300fa1e341fc80d5022202a40498473085e01f43c68429021a14e4090824b1f3a049c38b8f7e824f005400f8d2d01e63c3409a4121885e0f141e1801f197e02ac05a87191efe3ef46ed8717028e0aaa088c10d120e23cc47b85191efe1bc438b8d2d04110356043807d196e02a4049847307f210bc03e878d0852043429c890711e623dc28c8d8680fb02a404984731b1e0a946f9807d0152024c2398d8f06c20a941c3811b0e5e3ca40e0812680fb02a404984731b1e0d8408d843100421ce48d3807c815b0f141df8bde8153482c3578df3015a0f1405483c30e3e34b46c7811b024211cc06a40ad81520f141e187188153108c0568795085211d4054811b10021abc217810d0a7209d47608111029636bc6ed829b135a337c14a827b13fd0a6e4f089a104f624e214ac4c1135a146413d89d6829710bc00f829502961abc211842908ea3b04086853907f20aac48388f305363cdc47b42ab9b0a0a360ad8d30822302a414a811b08620084088821684eb02b438b8274815b046c76d80ac826b04d468340ad8d5e413c79c811b0e72363c40080ad0a120a32056c3bf002a0f0c00f80f1094e311c23980ac83e7090416640a9815239dc13380a90d5e108c214879508ea1b742d983f9077e0d72054c0b7023620040f98d8f0e7202a4157812083e710c42178423077e10a43ca86d51d3611d2054c11b1002363c090811b0e72363c00f82f105ca005407b80b1016e200414a843108520f04239854f0a12015c0568c7915f602a477881350cbe26643a08d24823710c4010811b08e6024c3578795052a363c0f98df305560bac0568633042d0aae08d847306a2024a08dc2ab0dd609d45518d8f055610c421183c508520d845b18dd5153e046a155caa31b1e0a941468d8e852b1bc413a4127824e483c166428da416048213ac6af1efd07061aa917a824f0f141df886a82230d7c71d40eb859e2e02074c42f08521d2c29c40d78126015c35786b10571035676d80ad80ae316406987710db102a647e88f10ee2241a049c0d50ebe02b405480570862108c1e280150786006c21483c10126035c093828d0b6609d42fa82950f3e1e7431d80eb01d216c403f866519aa04441d785510aa60afc16f82f90972070415580a307490aae15582770e8d0aae4ae895b12a2242c35a894e8537239c478827b11f90a56146827501aa0efc55192ee84eb035405683c5077e0a54056828d085210c405485e30cbe049c06b80d500421e7c13a8212852b1adc551858e851b035c056843108460efc53983bf078a484c056412781aa108c06b8431024e2a8c31d4127824e02a405680d5051a035c3af805708620f141e18429038224a44a08945127e1afc25585f50d2e0a543cf89430516187c332892b0c9238a214ac6e1053624fc133875f0de224bc14a828b131224aa14ac3791252099c1e283c1052a24c472482d7061e1904901839c851b0f141df829310d61e7a0e0c3bf12522504496812f05364bbc4a1832f0555049e06b80d5015a02a421883bf0042078409792ef141e1e7a06bc0ad078a0efc06b86b70381035e04980d5015210c4010879f01ae2b6c14640d7812602a406a879f0f3a0a4407580d7015a015c218842f0846005400d8429003e0f042fa80e900fe3f5c3328cd5182a049c07b82d30a260bb417b88530aa231dc8f4891511ca13b449142f781462dc2176c42f003e08140a542d38aa638fa093c431085e0f141e186bd15721a5a075c2bd118903a621883c508520f043d08f7d0cca4c1206bc0a901aa1e7c148809300ae0ab406b82e701d60a3206bc79f052210c40108015003601fc3d08c911ef9024e06a875f015a02a402b8431085e0f141df801f01d21e7c1d483ad01260bb41a98c150676052c37e80d705a6163206bc75f075a0ea460a80d7078621e206bc33b003e10bc1a9814b078a0efc2c7812f0d7a16cc06b812685db1e7c1d6843108460efc214863b025e178c32f8c3104eb2bdc057827481af035c34d869f1399024e06a80a901d21e7c1d683a90ebe02b402b8431085e0f141e1801f01260d4c60a833b02961bf434b82d38d321af4093829b01ad049e00a801f01f210bc21185130622240a06bc33b06a6035c4bd898712ea23b436384ed0921035e1a98015003e03e421784230a260cec0a5830b1586431c16888a3114a2084407886701ae23e409a8b89131e273444a831f1219035e47788f5120a122c911409381aa02a4074879f06161d7c0568431085e108c1e280150786007c53a81bd0b66307409386bd172a0cf428980f90126035c71c87e111ce06c447640d7929e25644a488e901ae2b0a155c943128a24a4496893f0dc6187c9904111878204066dc83fd18d903a606a80ad078a0efc35b810081ab02b405483c5077e363c25886b71b9203a414980d5076903a605480ad09621adc1e283bf0b1a363c6e484b1086210a41e080e9076a0a2c332926d1fad03a635b83c5077e035654f858e815b02a406a82d305560b4c08880b3015e02dc02b80ad01aa02a421183bf002a0f0c00d8429003e) (q (ReplayFast.packedGroup 6 0x15443d1401b815201f41594015815201f400a857513dd0056054817d0aea02a403e83dd157601e401080730b660f044d189eb1276274c13d80ff01aa25a41428db9002a0fe42f287af13d2329c0e480ab19e639ac3e887df10764caa00ac01500360f0402b807f0201035603e8021158a02a449d89a30ebe43ba03cc0d700ae108c21880a900fa18d421783bf07863a6c0398473016602dc832801f0d661284253851102ea07ca00fc07320ca10c42178423077e015c74d807908e602a403e8635002a007c07b92d900fa10bc211850b0152035206bc0a900fa0084562875f002a0f0c00d83c107f2024c072878f0aa20ab453784b900fe3aec8f080d7021a034c62c80bb0db21b8c2ec811a817702a44e383c913d102a605d80a900fa0084562842905f201cc2f4925a817702a403e8021158a10c41e18429078201cc2f485df1daa015c072878f0aa2197c25c810d0176276c4fb89fd01da2812086c4310852197c1e0893f128a24dc49e80ed8c8a16e205dc0a900e6177c214807d00422b142f480e50f1e154492d80570da216cc3af80ed1efe1b840868111133a271c4e780bb136504461e183c1097201f40108ac50ebe04444fc89a513aa0dcc13d93a10d6a2474090864912d5048600a801f09021fec0798d6282230f0c1e084b900fa0084562875f0222267c4ee811b84f626ca088c3c107c635da086c3c3078212e421884290cbe27244ff89d713e60f8c35a8e071bfe247c48484ed12da1fec47e40ed886202a4039807d00422b142f480e50f1e1b44217812a8177272413d899c80e701f40108073158902a603e8021158a37dc039c09308e61e9a010c07d021a01cc05d80e502221e741c380a9085e108c1df80150852007c1e080ed02361a2c35e80210a22128c0788cdd1e4201e49c18f9d082e14ec0a3875d02420a447be833b024e1fa4127861b132630bc48f41278616032c0fb86410b662e1c039875f02620adc33e8891111e229c4338f910e161b9c4ca4121885e007c0a38423086218d400a801b08522aec0908331118e1fac053412185260a2c9858c3517150086211843100fa02a408d86bd0c6a02ec076810d00e604443ce8387004204845078021024210c49ab83af05ce0b32090c29106a638ea08dc07d015202ec07283f9090a10bc21183bf07861284253851102e6053c45b8c96822302ec054807d086210bc21183bf00420f0c35982eb0c421284253851102ea16541d7410d817602a403e810d14021acc17580e5242a1b7407689430bd22442086c07d0d8a02ec6998d8f0f3a0e1c4fe80a90862108c1df8015003e03b44c3810d09460be4065863513de1724561830b036e06e44a1895b05260b9c71e8f7d20d5043605486c5017601f427189e51a6603b44c382d10d421b2c456886d0a9903b6217842301da144464240bb8152201408d40a9872a01f40548387029619d405d879302420edc6c7807312b60b7c1738ab50362261a05dc07d0176049c03e842f0846142c6c240bb81520e1c33a81ed017601f421784230a1610c4010819f26ae052c33a807d084610bc28580a9070e07b405d819f075e0b7c173807d0862108c31d842f0a1604440868d848223256c7848942821b01f421884230c7634cc217850b021a27244a7861f022104360868709026907b633a80a9070e10c40108015003e3df40f6820904562e1407c422b8cea10c405483871efa07b4104802126ad082600a801f182a0d4c07c41ed8296462c049419f86a638fa0bec8df0c3623720a5c0a9086200842ca8e52826b139c24589e312fa464c168819f2421049e09389cd120a13a44f24127a78a36cc47a41218f2607b41da40a980fa12c4054879b023711cc04941119392253c49a82771b8502ee00a801f01ee02ec738410d8f66348a054c423085202a423a40ad857e3e82054c0a900fa12c43ce842f0846142c05680bb05d610c41df810d20ca1b7474d8a6f07621ac403d80b325b227ac49d89e90b8232a2086c07d015a02ec17584b10bd217b436882a900fa10c421782cd067604aa05dc015003e3d6a056c4b1086210bc1df8015003e0f0403c8129082e1b447bf86fd06720cf407c40a980fa10bc21183f909621e7421883bf0786006c21483c1015201e48c0917f0f423e7420b853904963df405385b30bd20a4405a80bb0c7a2aec66740a980fa10bc211850b07f212c43ce82eb015202b40c0817d016a1a8c1c083ae815b005400f8e6c815301f4258879d05d610c400a801f01e60a9c0548385075e0a4c1488a5f1db60b32054c01f002a03cc05680a911e902b615381348153239447989070a92241203ec015015a1adc35d801f0d7202a407b807d0e46046c06a85751b1503566b189c4815302a404980ad0d7201f435d86b707f2046c21883c5077e10a41e0811300f2105c06a810d2706044405881ad051e32ec6298c810be2258c9ba85b082231c94120410d815a1adc35d811b0d7201f439280a9012601e406a83f9035a356c6618c53119a08ac2ba884081ab10c40108015003e04a48bf8faf01f20c2462240ad8152024c23980ad1be60a5a056c07d0152024c239811b086210bc21183c5077e0f0c21483c10f1a043429c80d514de310c74d80ad0b6a02bc05980b705c6092c38c8fbc81ab02a4049847300fa1e341fc811b01aa0d5c09081110152) (ReplayFast.packedGroup 6 0x17ec12384550f9a000474186531e3e026c8ed86510392166c027837f103116562b884870bfe2a4a2c3c033044e4abc8ce457f8ed62ca43cb8b508aef161431a43458d760d12255c4ab18822fda2b7d3c10eaa1bd4104455f888a00cc8b691210436053c31b929923f914e6978801d0a7115662e38f648a9b1c1c28645499432019c59743c3878625ca246cc3f091a15243c28773189915262468c3f18061dac5ff43458de20d1439b453b97d630843b68c2486e73084612876118450cd65f5877f184507b621581ec8447088c19a432f844a0dca172c4d9065d04de222813683fb0b940fe45398d264e22258c77b096112ae3be84aa829710cc0a543f788be0fda296c57910491486222874e836705d40d943d7880a0f5a28ec8c92375146696c93a8885b10b432c451382c628fa288c575276914360b188648a131a34348873681c7303c5f2876d01c513c661b84f1187113a63bd84e88a0f3f243b2877716b10f0628383c115c61e1455643c18f0e0f02283cad1159e1e0c5544505987630e43b38bf2856f181415b44f18ec230ea276c40120e513a63c08787180913366138781184513062608aad14aa09bc54244c1898209cc1388a488983290c13d8a76897f2c6425f8c3d0f062fda25fc77d0ef61dd45fa44b18f0e1dbc60444ab8ec61dec5fc44a995422a345488313151d129e7e48b7b1681128e1c980d2869b0d3481b879e89432ffc2db8bfc893b0e4c1c78664892b1ae4773448d987e3b4461b876d17e50e461c8848d0bae4b42246cae30b9a2b6218ac48d16ca22645e7831517b512469a4855f1d9e21cc3ba8c06891f30443ba8c0e891b0e545e48b648133011c22991530f9e0262240ca351c4510fe2249340886b0e4c8804431808e03b2217c5331f8510a624c8b0a874700ec1d144238916205a1f6c6b10db9070e12181c281bb0a640ae80dc87c71fdc76c937903f20f7615f84ba878b131c0ac91948377111426a82a481bb06ec06e43c389be4c921e0c781155d0efe11f91e68767111411d9085002604da19ac16306690ec69718d30875f0fec81e43ad8e9215521d2c6eb0f161cda1d1c0c300450e8661b847318410e7685e82088723295452885c914ad0e363a685510a7d0e0e01690d107990de61608eef10250dce3828fb686db127485443198c120c621b0c47f09710d76305823923490d4e2b3885a84c70e4c131430fa2d61a5a0dbc30f216d000e14c815d000502fe05f81b686a34b7c429434d8e2a1e7a07ec0fd0d1104ee266813b11823dd21a1d17302990cf60b18cf88673181444e432f884a135c7fa91a08657140c9484329805a1ef209bc60b23ce04da190c2b50b75070e17a81c2836f01440db431f907240ca18cc4d904110c5e23391f685170a2c3d2431188d20a42187d16904550c263058239263d0be626a829085ef11942678447049e183c0b98b4d21e10bb6267829085c7184412742d3892a12747ca42cf899e119c10442cd84660bfc80e42b788ca092c15b4035801600d215cc4490c163a3a15bc4651d12082215ac46504950ace119930a842b0c0410a42af84ea138200ac0150c610ab600a8b6c85570054283410b802a042a066c0150199043e00a810e8553005415a42a7802a2a1a152c0151d250a6e00a83ec852f00547404295802a14b2149c0150cb90a4600a8f6c84eb0054376424f802a212a125c015217108ae00a8f4a8413005421a4023802a008a0f9c1591a6107b629a80d283bb005495341b98ade08a463440d581aa16ba0dbd14b207506d611d8d5482fb12642c183de82a7135c43c414ba772085a093c56d03ce049a09bc60b1511046e00a811b211a395209ac153026d04c67a6849b02e63e0c824843e825b009c0168c928257058c7f241278c520014192828282431ddc59d411b88ca3dba088c6c105c20aa2086c3910cb63b72080c1d30bc63bba07fc7e71ff503b60c3845302b2426a074c21f22d9039635e8fb281bf033c8dd8f3f0ff2498476c937881b71d7c2aa400381be000c06d40d7802a43148468eea81ab00540eb81dd0045034e00a8fcf26fe1d6205dc1e718f502a60ce8b908127133c5de407d9e7e03bc3fc407b8a6a3f3a03cc457086e100c1f8933507dd01ce21c813308b22e9a02bd0670425008633b8fca803f009c45e4015802a0efc6b4401b8b1e17ca00ac3bf078601f40108ac5002a006c03d809301ca154c76f8431002a006c03d8093036a10a403e8021158a03943c7865f00ae02a405d80d30db219146c6401b802a108c21880a900fa18d40108ac5077e0f0c21483c10036015c04980e5055a06d43c785510aa61b4432f91710972128405d80d305721b64322861b0aee381a00dc473002a01f40108ac501ca1e9c1fc92150bda007a00ac07d002a108c21880a90c6a362a00ac07900fa008456280730daa005406a80d70036320c1e48bcd00ad006e05480211346006c4f5827b002a01e403e8ac500e6035c36a812d01cf02dc6a740d7802a03541e0807900fa008456280730786460436880a90ebe040c7bf857513de274c48d89c501ae11cc3c786b50db1035e05489c513a601f44f78021158a10bc21189df01d2142c28d8b1c81ab01e403e8021158a01cc368842f08460efc1e184a1094e039c2a98510802b01f403c8021158a01cc36883c30782005425c8f7f0e96))) (q (q (ReplayFast.packedGroup 6 0xbda176c43905d90b8e21c82e28893149414843d784a6184467085631d51095e8a4858681df010407080ef20510336721800f002e2aac25b85a122920f5c33082570512033436985f487b3010c21b840f10524df41ec41bd88b606f220ac40d0a390be620a9142837b10e417c415388b2054a031c0631d2a115c11d8449162210240a983f1037a15521c4c2390c1646ec0678e9508fe14b42c592310712477a153c43b054d0e8e7f683a28dc3105487f409381264752287c03d019e143c04e40df808648d203ac7f9092e3cfc22b807501bd0cb611b8ac08217030c0b3911f05fe0cb489792270216086236cc2ff15ad18a622c86288d971214099410f808248d40708457080640a403c91bf092e043c03a84ba8467091c10f846c842f08cc17f911f0866085c00982508b8b116426d85c4820f041c7664303886e115c2018079205246fc1ed810f08f21af47ca84bb274e14949c742518466030c88f93130606059c17f843309ba094454c922721b6085a10ac233042918c620184570c622a2a363d283274d171621d8cef002a176a1bfd26b0b890276201843720520dfc1ed40079cca001c04e43c382ce0f0a153c459054d092e22c824a8d8710dc22c88db00e91b062fd926680df00ac03743c384720f0a2e8c2210ba1037611480dc806300c498d409788a6025a01acebd006919d620186748d6b10ec57446ad88b62d7a353c43b22051a8e21d8ff6854b10ec152429788760a5a06ec02f01b914b62968afc873b11041ce46a184ea1cca285cf110eaa1bd4285434da5061cfc05686d106990b368bb843305990f563058cef046a0f5234fc43b08b233bc305824b11b621e2349d0390cf917668ad82ff0d9d16e608785d88b0b161424f863e880b19ac87041c38cb2406c94883b9047a407a09cc40500860f641ed85b926f902767338e65013a070c09c468783061cf44444035912e490407a400384522eac3e587c70fe61f640018887006a036209bc235026d036601880d88d0b08bc0474681805a100460d467f9b6a0ca4636467da0fa02e2153c4db054d19d622b83f326c6003c814466f858a16b48a643f787ee0b1a18ac491062a377a334cbb7163e09ec5d84659881e160454546538a9e10e4201938e8457182c1159169208506de2a78ba8805336140148c970ca633ac22b80b3016a353c32c823b036d197667a93068cb319646324653992e194467580b30ca631946a78d7720121f4c3df865d1cf635a232ed0890cb328e46c5465381660fe46328a9b1a9d194605a8c968c9335dc2eec3fd1ad1143e20784392722037a014cd85192e00a40598d890c8205cc6bb850f036b31942008d6882e70ffc63240299b1205cc3258c97005243b49b580b5043606d46738c57005a3fa411d8cf0836b086c0da8a6718c2177411d8c6a8bbb19c42fd92aa836b086c62e8d4b005a3fa40da40298c8202d42878ceb1a9e31940f58029148e00b4681450f88ae010403c8403205246fc249810f0aba12ea0b9cd890c96325c32890ed02e602d428786490bba33a4671938118ad177699d85dc8a1f02d40b990ed1e9a126c7c184730a1e18cc67585dd843617746318a671a99177642485dc8ca3192c64b8ceb016a19446318d0500523532328c8491a9d192e0598c968c93352c6b3884919cd117e22f84cf041119160708079008240a41bfd36f06fd190e2678459045517766a98d550bba317231ec21f1a9d18e61108ca485fb08cc17e93c687ab162c83d8eb6855b0f5435e82ac8c6f065c12e8f24851b34c414690028c632a5c24c804e8b4708842d1462989b60822014c1eb00510a4e95a82928b0f16842c340298052291a0dec47f037903ee2d084611556453425d40638476182c00c8063042e422c918406f83ca0dec07d806e8c4318bc5bb45e9a35613d21ebc465096616847ec43199b0e04d46ad42a78c1608220a9c44906320ae40a982a682ef01040bb860b047617a4115902122c2052a027c3d7009d068616292a8820f3d748eb8251020e068230cc8892455183e0338b3e8bd30104842823b0c160a9c81081408bbf1a3477d45db8c1634aa1b1c6f906c5110e22085850885176624b84ba8baf1a447c4459b8352084a221d06f073904ae117812a81cb1014728857b231e110c50d859b056a03922eac24306b90d8e37d8208834b08e4305835d05fe085c00e81a50352099493482bb071e2e5c97884250e5a0d8c31e45d389b64cf22e8c1e70ada3de22dcc45f0495000600085b88b9b131c0ac913b2245036614c815d01b108c611382308b8f089c000808a8b8b41e41e880f280031f2c00087c289973aac840441d82be1c0c80084cb0f92107497e45878c22197a2b5c56b18d1101e33b856b0b0d0fd6220803d20fa101c917925d0b0a0fd425245c38bf61e422e0c669234516fe0f28b368003202c4458e67000116ee13092c910a516e611390dc86cb447c1b2447da30e1f0c5bf40979112025a1b2c7db06c9049e33b8126884744cc41f903282c30584211436585fe0d92112c7c30f92208c74f86192465049e112812687eb016423e847907ea008a2dacf430b6a03e2095c163235e04aa2dbd09d01ed16d676c80f081f7044c07d45ab8bde31fc2fb45a3a5961fd4002459b880a1684230936114350dfe1dc80e48393124c7ca404f9f2a4452000c2270cda) (ReplayFast.packedGroup 6 0x93e3819151202908760f98d6a842b18e410e41e783ca00120c5c3291b4105462ce928281233dbc12982fd042a1d6201bca611e0e1a9a004cd691a0e00240f38037052e054421d845b0c0a024410484c30316361201bc009006e079c023843b08b618141278c97041202d42618d4f063235dc2bb8d63205a362218cc45b063e3612127c605049e325a0f3cd0700120c641d78d8703ce36121d7c0370632011c004843b08b6181421f815122421f0c7338e65012a47a404b841b1a850c6601b80090876116c3028319192e082426180b51ac636146a78b070dd2362218cc0090876116c302843f075e10741df83191a610ebe21d845b0c0a10fc9478d5b016a32fc09a8c8c85db294c77e821b10720d4c5304037806e341a0f3c4c50317122c81e818b227900de0048605006e0a5c2da81510122358c6c28d310b9a22dc0c5c54507f22052048c0870aba0fe429088b702f21b2a01bc009087600dc0488c650c96358c6c38d851aee13149a387aa8123024463280090876116c302843f1b0e34c445980b70c790246004843b08b6181421f864b0122314a01bc009006e16d4632845b1b0e361426283af277e36242a286e0806f014422780370876116c3028095087e47a42da8151213503360598c64801335a46c580cd03ce00240c58c870846019404a80b9190e06b41fe92e91a35062e0c583291a41062e21e80b51a263a2c23283f907fa450c2248d1a819b00240c580cd04af4ef46c4418b819a00243288586819b079c0048065012a062c0438b1504ae420c81e856707f235dc2d090870fee17bc17783f7065a033405c42578316079c0048257010e019404a849c84af2c5423282ed1bfd062e32881e708ca145c004841d087a1bb40c582571aed062e01683fd206620e44218e670dba1f04263818a8ddb1b9c0f3444988922aaa0c5d0c91cd642440c5915288474ef468541e79a0e361c211901103ce3612211c0090dda108c05a85878b0e353a211c6ed03ce002465e8423194e296c66044239982100421146ed8012079c6c284c508b6325c21e861105221ba62bb8d77063f0ff436e831e8847108c3748d5b229e3232374c1870fc5079e6838d870012079c73186e883cf002400581e70b0f296c6c441e78012002c0f3826700ca161c6bb441d80ca089604a80b883cf0024806800b8ca2353a004cc651ad2341c32580091aee362c05b800b05c6353c11382d50486089c3738d630c22227420e8d8e801702dc005822514d2079c20cc15f1b09079e00583bb1b0e358c6c281e7173108961dd8dbd1fa236fc0af82248017002c028844f0066426c04a81bd23d10896841912703cf1314112400b837a0542004cc651ad216d405b86ed081a025496c8dc31c4a348c10f908103ce420c3e18e5d1c2e399c73281bd0012002c2968d4723de47a420c46ed9a0e15d42da80b70dda353c6b182308ddb14b46c3822d11661ba60de8d308b6b192c63245878b0e10242ae85b4880f1c0c203441d8cf21072373c2e31b0916e6021840308ae4da403c91bf0b710f4635c83d0888f116c302865f102649da127c447049d027621b936c8023004404e81088dbb113c1de8083083e17e477e46d98d1e4bea33ac5a10ce919667ee90288b6b162c07d45a98d6e3bca2c5c68f201d161e20487f70b42421c73a85ee88bf184421c845e8b0b19dc2b6837b11024b2a098c0df03850386302845b20b2010421b840301c240a423a8a7d073a04c419c40ef843e40fa072c0e501dd15de22d85a108120fbc32f914d20610ece20481ef1ec24d9c0668554812302441d9449da5d202e221fc4d50411105e22d843b05210e9e11c86a6874b0e9c0bf413188b610ec302820902624ecc2c29373204a105c9cb83a5087d105e302845b0262155421d820926d2125c2708715087d0fb683e8f3f08220fb420b881488871494351441788b610ec302829515cd0fb622d843b019e11243d543a788761814530835f0c690d6621d8605019e46ec3d585a70aaa1ca452f863506b2336c8d891670b19030601d843b0c0a033c8dd840b0f563d0c2da80c11dae169c2aa82a10e522a0c31a433988f60eaa145c6b70ab61632048c6050876116c10484ff01221a9a0e1c45b0c0a103c3fe85810cfa48dc948828f0bee1e540e1428588b6181419c91970aa21d3432f82850dc2179414580b8850b465c2a8874d07da1ca4390845b0c0a197c21d8339074e02e420b82850b4e163453043a78e9a154422d87ab016e4e5c05686950f4a1b7415f8f33074d0fb622d86050cbe10ec31a87a30f3a178417583ec855f0abc1044441819e0a6c8dd432b88b6181432c832b246d0de6573837922010f8e3fc8411016e0f8c06744218086110422b840326d20f6c24b8442875712bc2bb84a485f3181421d82f910f24a142aa43a38c0a116c1ce8f3e86ff030c0b3912f05fe1b6491381a91f0a0e3c1d140ad88b60ed40568b710e9a1544997853d0a7e11fc9a2900686431544190432d8ea6109c22d8471093a10820b8cff5105100fe0b8803f06590bce0b382ff06fe489a0c9c40b0fee033c0618167225e030417982c703263d9a12dc25b11410dfe0b380c30c22447c24e837e85e700ec8dd80cf0b5212d425d82c709ba430a060c03b0246030483c929683eb049436a81f5053a0eac179452d8a9e10e43d542f78a9e)) (q (ReplayFast.packedGroup 6 0x13f48f7825f147628dc51e8fcf0eee120202ac00d007e00ec95184c308b6021c04a809d0cea02e42a283611e7e1fe42c1848508f613dc2528d4f0aaa089c02a9229018247cc158405586fe07d40cd84e100aa096a01fc03b2546130c21b845b001a3aa42c9803f008236140488d5b02561ec42a287c308ea21141fc84030a2a35da048c0412546116c7b786f51fce453c1eb80130cb1010622d8f6f1d52184412981bd008239547c287a91ed610a42d780132051010622d861107ae024420192e6807f00ec951845b1ede1bd400684c3081e02742a2803f1ab601040958d84808313442808ff522ad00fe207845b1d52094c3088fe701220acc2f18e60801b002c32580950076184407d843711b6092c64b804102e202ec05a81fb0c524bac30b800d015a0c8439c8127165a356c1cd8d8e801b16d402381230016325c05a803b008203ec21b824b0c22236c31492eb0c96185c01f823701ca05c40fd80bb0442249c0158d311a0e35dc227800c82471b9c07dc64b01f6048c64b41278c2e3f0466c8e1a8247361c09280b5012a3194091819b23d218643e887d510be3cf43f7880b026a07ec05d81591b12049c6ad4159846e088457741358076010495184c3081e0274414918f0a8a160c242847b094a00fc6c292b909dd048e0928c65008e00ec95184c302d604d405d8d851b124ae46ad82210ada19dc091413589be13740208170824b02d46a740fb80764a8c325865101f6325c09281fb00764a8c09280bb037a02540cd91e905da2bd2092c40f013a13dc8c740fb8c96194401d92a309a613440de8ca71b7e31b469c804123b203ec0158d5b1b8207a40c38453007604d45b3933f1a25048e2c285d10b460fe4191836a81f705f418740c19a82384c23e8dd880ff184403f40979cc206a43d6407f84263dac120830105fe3f72030c059047a298202cc605073900ee0048d68806f31ec70e8d4508623852004c097012a00dc043800900760164030860508760a5c14291f300fe4f246328d890802423c851856703c20e941c8407f8876168409240598012025c20580cf0326018201dc00908be025a004c0370246025c0048d8b0c0a319435185771ff23622004c037010e025c004803b0816103406780e704ce018407d80c100b205fc25a8f690d4501663fb8059081a1a8c26e84bb03e20afc0fc807e81f7018401b80e7037a2c5c6c380e91a6246246ad40618246362a01bc123012e002407d8159036a10f417b82b500c2409401b86a280c303ec09180610332062c63e41b5844a066604b840b019e02cc66181938886205207dc0610246002404a800b0c96325c6c5816523d231946c38d89005a114c0da8b9e81830d6406040618246025c0048095081a168407d806104ce02e421e91490d5a362a030c4090aba16840308ca71b8610f4092d1490d5903ee04b8409155603ec23f86a31b15048e1228087012a095c13380b9012a025c122808704ae099c09182d508c2002420580cf0fee12dc0928193265e1d342a88425065a066429f4193812e048c2968095048a021c12b826705aa36146c784071b11049602c803b018641841638511024a08c403f84850b6d048e122825704ce021c04b809505aa095404a80970c2e0914043825704ce0b5411380090076033c2208f430a2204bc11884850326066c8f48af90482080c5758aff02461504144827103dd064e30b8095012e0914043825704ce0b54004812f0a22089c0de819304822e6c176c6771b110b5620680b884af353c1228097016e4ba412b8c64848b0564133809708c2192c122843d0c220a442bb8254851302540cd91e915e502ee0f280ba84ab161c63242458c960564112c267044907be0cd812f1611056604b846102b207bc653843d0c220a442bb867f1b8107be05a81ef18a501868fa801700c107be04b92e906523302030c46123ea16841d98409001e01841f7825503de0a242fa911705e2302a0acc0b70166329a076c0ed1bfd025e18c809705e605646bb8087012a362c6b48d31050a363c12291f31b0a131c01982ed22420fe43e488151d3e151494d854d0dfe0e9c6ad424585fa15720acc2f3012e0c646bb86170c8235a4698831f1a9e089c07482d50c221f2c3e486e7048622744428e9f02b2131c6c786790e0640548a8824485e7025c14b8d8b001206f404b84db052e0c640438d691aee361418f8d4f044e03a416a8611223e1f2c1218d5b10563dcc44e816305ea0cbc6c74097863202541798d8b1ad2361c6bb803308a6014417c91e9012e47cc84d409788a600cc04b909b0fa247c43e2883b1ab61cc42af42f9887618146b4845b037a082426184df09ba3614019860505da0fe41fe83fb102a31946c4854510f20be431a8d5b0dfe1432179c3190c2e0bcc6b48d871aee014418f8d4f01d239a404b42f38c2e0c6422d8009012a06f46b48d871aee361422984c500a20c7c6a7822701d20b5430887c30486399c42290c926e2198c632859300760fa4179851b0256356a18fcd69035a0ff405b8c64806f08ec35580368633325c18c845b0016362c6b48d770c0a02cc9bb8c64863335dc6b48651192e02cc6a7900d18c90916458844f00660eec0418227233a45543d782d50f861aa42b48245108a45e428a84771c6e1b3443b8f57083e1b9443442fd87f20bb622d860505d9) (ReplayFast.packedGroup 6 0x55c994401f8aea049a001cc650006190400f802f00ae00dc01e8f4d07f2115401380011eca2d1c3e187c71cce1efc0f19152807b011c6f48f650f86399c07d903b03061cf469e4037803e35a402b8037000600bc6c58f650f8601ac01e8d850bf6020c91e8d76807b3d943e18e6708aa11b4121864101f6060c01e80610b7101ae3208f650f86399c07d818308aa11b41218e1300d638042dc83d90216039a035c8450106434c0c784c71c3a350c030c10b07b1015e01b8057045a387a02bc003003e00dc0178027008e11540008057269a4d947a6936b07f208b47128e05031e018473c4057803e35a4001802f00ae030c021821b0c8202541148d5b261a0bfc0b381d9028a0e3c10b826480af00dc11680bc806f007c017803701be35a201bc003003e00dc21d8deb1bd2009c32091ad03d237843058457161a36d467783d5046a176c35b858d00ae1a54121809907f2458a030c84d0f821f5c0354037800600bc076803708060182076c6411c3a46b42dc8e00806f00bc7a680370842000c030c0fd1b1100de001802f004e011c3208037235a16e40768d3e803f00bc00184550466353c00f8d86807b1154073401f80c2007c001845501ce0164890803d0f8617e47338d8520aa3d1467782350876090c1fe863b209635dc35b81a90d8d039e04a91e923e63e32030c01f0006361c03080bd0bf647cc01e40bd804e385c75f8d4680c3000c00f8d871b1617ec01e8059812a36140b182171ab500f61dd91210f86230c6c2401f9b0e007c343802f8002341a00fc0011a0e15641148d5b0ab2086c0d98d8b045a1562001cc651b1a00346c58095010e02e4302803b086e116c00f82090986025404380030262011c00080611ab6016431a86ff005e1f1c3e487bf1d3e36140b184f309ea151424288150c7e0fe474b8d20805f4d6c6c2401f812a00ec04380030262181422d8437004e00dc8f4819b000a07a400f823d117e1a9c530855506f2100c40a401fa3e6021c6ad817f045228bc1478a30800b025404380b88007025401e4001800200ec0018087003e025401f80b88007021c00f80030076100c05e8437001a00bc06580950cea362c05c88150c0a31942aa8047117e03fc6ad8037000a2eaa05ec0950aba00f601e80b8803f000c06580cf0816000401d840d0a3a4e541fa881508f2153c1f14001803e000c22b8d890002362c5888545017a35a474a84c3277e3614115916925f102f604380950d2500066c68455003e362400180cb012a08b40008d4f020e35a42878c650f62011c23687c3048609247338f510306039c6c280311b1e02f44308d5b059a47a2073c5fb0006102422b863124b6159c07341079b1a00046a7822d0bf6000c00f8d890812115c2ba8f1d1b0a02dc92d8c6501cf10146c740bf80ce2d5200fc01f18ca36347ac80e6803f3fe46b48d8d10fe2c342d9800308ae100c03c91bf003e34c47318d8b08ae10dc8ea860b08fe02fc3618cef1a9d02fe3058d51026e0abc2ed401f800610dc6c6887f1b16007c8938d850c164f2a00fcd8d08aa2c3443f80030b66362c22b8403237e10dc02380cb012a1f0c0028e671e5a090c82581a51b5d000e0018d8d1aee02fc08383ff001a362c0f4801e820f000c0658087012a041c08b8135001a362c6c4832b038504d60018d8c822f00ec6b9410780060f1c0048d8c8007000c6c480bf01fb46b46bb40dd9aee063c6c44003817e020c2d9800301fa35dc06e8d85224e1f0c81c8d8b0bf600c491e8d8f10c2361a07ec0bf08aa03f2001c455017e000c07ec2331a9d000e00185b3017e362c81c80dd812a35dc3778d68800702fc01780470aca353c6bb8617017e2c54001840f1ad1000e05f804708aa23fc3e188451cce3d44116846d04921f1c3df83bd010600bc86987cb1056221404a8617162a159421c855d23d235a46c3810703be132428f81891ab60fa40ae82870532000c2cb909901ba045c2b980fd066502fe6328d7701ce032c09a8d8d08b6003401d80bf1b1610dc3fc84e30c0a0ce41484135843e00bc60940bf9b0a032c006803b1b1610441d1855d23de34c405f8d868257087c16e41278bf608bc73f41239c0e171c702411b8872153c6af83f9271d04561fc855c81b319ac7f940bd845a449c3e387d90f7e1f2c415815f005e1c2414c833701ba02f408a80d881bb16448778ff0800b1f1c3ec87bf0f961fcc0f4822905323a5c06e800507f2221a085c68b0d220c1c29c40ff8876116c01d860504120e7419c8a8a81f73d4491584551c4103962e088471c09007e22d8605003d030641c885d0bd20f3a056c163104d025e261871125310246336828123f63faa03ed383066101560f2802b0f7e1fc40df837a808319c47d1403d807600f41958040807b362c006c03b001a021c04a803d007e02e4006803b007a00fc30892eb086e18a48f98f3f0822353c2b3932f044e02343e588850dce40546c7403f886e116c30882530cc6199414a809d08ea100c1eb856302363daa01ec00d010e025401f80b901220154006803f00764a8c21b80870c22185c01e8f3f08221fe403e80ff012e127c9d98d4f00fe042c12182411da6050405685131ab502b69ac8e1481230154006803f010e185c01d8095037a066c8f480b9037a4a8c043841508221fe47bb836125ce025c27b84fb2482)))) (q (q (q (ReplayFast.packedGroup 6 0x43cc64b4131805e358c9218c96824f12146c28115805e021c0578c65005a064423384390a9e429409991d1087e43dc37f814f0bf2023c7aa87c30f8e211441e855d1d4e0fe4058812700be10247928d5305260452093c4ad024e04ae3088d8c807b00bc0928d3108ce145c01381f3098e023c3e587c70f92221441e8e9f1b16353c7538d8902560fe41fe824f007a35dc6c78d5b00be0fcc1f885510b4a167c25984b70ea20ea47a9412b804e07cc04787c7107a3a746c54125816200ba085c02f0a2e138c32180b10216016408d855d07f2362c017854f099e10e409292950dfe0b3c2fc8882824f19b48928d4c824b328464792b1193d048e057802e823718f464b41179b62085208acda3001a3272085c02f1b0a0334267843906210336017810b087211a41308115019a49c459e84a306a10456017810b08720c4430880b11aa203a43e3883d015e31946ce8ea71b3615dc087d0411af5042e01780ab1935041e2dd802e81ff089c1bb40ad804e02b207ec0d3092103ee1378b3681db103c2ae40bb8bf602ea048c66d0bf6476c14080910c9e20bc884409190ea3cc433685fb01220a0413f844d25b9039e2a280e580e643fa070c6790d49037e7df834920b901fe22e92a304c211ec450807f002605c206ec14d002e3d8a06cc2bd05ce3f5a06ac6090185033e13a8e98819b4b9c1fc843b0aa61c9c04c40c388ba0822060c85304c21ad411c8e8503da3efc00c8fc2807311cc01c40bd8e9a227410086610c1a042406a40bb844e4c247ab40b98d5e1cca05bc40125c102d622e8433085a00ac2a140b38afa160475c866f0b5a3c94160839d0339026e42984db0a6a0d4204cc1ab043645b494a87c7086620f41a98634812b117426d81910719024e14b872d02a2111a046c45d08e215ba041cae5180247745d240759f6203a2039c45d005d01ae26290d280c719cc95d401f803e289a030cb5516a21d845a94059815600ba02bc3fd009a0e0a028c6b90d4100ee0b380f4807314ac235400180020932017c00119d500a602a87c6803f28943b08a22801b089c01740078daa17da000c00700020254014800d000e025400080290072362c00f8d8d0076116c0bb4039800e3612015c4d90de60822003c02b1b12007c0288d8b000e054c6c340078056362400f80511b164dcc6b4843d098a001c0b28d0702d6356c11d860b057218ec2b386ff02c1001e262802b1b12007c0288d8b26e635a401c84e31a6222240038d5b047e40946838d6302aa226c73280c0800f34c40158d89003e01446c593731ad200e401d8d8d08aa138c04a815b016608ec15c8c65000e02d42b3883900c6000c6bb402b8056014630b801f00c204940598a3918c900ae02b80610056015c00f84e300a236340708d7680a3015c028402b80ae00ac02c405180763632015c0510b66007c05a8d8d1a9e116c30280b318ca05cc05d802b10590166030805780ae007c05a8d4f016605cc42440578c8216cc00f84e31b16015c6bb810f0c89015e00f80571ad21a040664057824a007a01fc43b007d011e339928c807f182c11c91ec803f000464b40098bf60362002cf950b361a5a001c3fd0799000600f800500d6011c0008009000600fc677860b0d3e351436190531a7900fe000800500121714001401f803e00240018001000a01ac013843b007e115497187c31cce3cb4121860b19de08d42ed824b2462236c748401f9b0a00040048643000500066c58001007e17ec00f80090006015c7c1849b0ace4294099834f0dfe053c6ad822f242d015e02b8d6880030024001801f0002316c01380571a2e01cc329814f1a36022408d87c280af002400f8003022a06b2017c08d1cbe450200fc0051b0a015c0178009007e11540018d8b1ad217ec99b8d31264e01646ad91211cbe007a02bc0011a0e0024043809501720024001843700d6015c021803f0c8204e4181406b8012319202bc043086e0024001845900ae103c430882908ea3f542a28485092e01ac26d82ac80d7009c01f91f31b1602243e48e9f00d643a46c2406b9a8200c46a4405780ae47cc013803f00ea022202bc03f00ae356c035822f1eca01d63e1884501b901ae013803f1c2e381471281d507fe039202bc043012a094201fc0090006363401d803f000b0024002403d844e1c2405684f5090e0f242448627202a17fc2fe881d0a95002605b8d4f007a0f1c0048d8d08aa015c01e83c70012025409580e91aee1f0c8dd8457019e3a541c48e67109e12b4261847f01363d646c48b110b3e08ac2a285251b0e47a425d8555069a148a02bc03d078e00246c6803d1a9e362c123845500660f1c004822700ae0b742c991bb0245015e534888d0d8100f6000803d00ae045c79f87f9086e1af4030857d00d6349415b8d1e80d71fe47bb849700d60fb422d86050822205479f857d20fa0f8c2aa90bb0e924e5a035d3991c4101866c5800d801a363202bcd4f007a015c6b480010822018468f845901250186320807520fa42047ac87c3030a380a02bc0011ad23cfc3fc85670f9a348c70f849708b20ab41728f591c4900f66a78517007a138c6b480571e7e1fe435e84110002021c04a8d071b1a125c006845b1f1e362c33e881516d60f8c1d68ae680af35a479f85670f9a362c83e8f591b1100f66b480011a0e3ddc6c240378452) (ReplayFast.packedGroup 6 0xba02ec05d005d016e02d802e825311a4017411b824a370a088c1251aa103be12c802e81db098401740c5824a0ed2059c125076d02c609282408157097401740a5824a07fa051c12503ed014e029802e813f04940fd409d832200ba047c197005d022e04f802e80ff028c0174079814a00ba034c463005d017e02f802e80871f2c03487c6804b04946e24011824a36f2002c02f0246319400280ab192d00160928d4f005e049400280251b1216042c1857b00220f840438567086e117408d8d8b01fe079472e8d8d0346027482e8fbf0c22098418880b110a63bac1b18241068e198c9148fdb0f260f6408080418fc21302012c01101de059a008c02500223622012c125005e00142b385811a9e35dc6c58837029900460088d8d024a00bc0b38087023635dc02f84031f5200946c5842f0549009601784031f52009c0028567086e19dc04587cb1d5e221412186231e4a17e429980c2802304946a7864100ca021c002856703d619c407f8125005e001422e811b1aee362c20187e5018a18b436180b2800b0494017845d1e7e319403f80ab000a362408d8c971b1a353c2098d7700f221fc6c591d50a6601047924005805e0494055807f1e7e10dc22e840f10522a2c007802500860044053800510c23e9492d919b26de3ea42d586d10daa1f6c3cd879501da17cc0fb81a1192e04a4945808e81db00bc252847b0fb6466c7d4936f0b6206848ea80ed192e023e0408111011e1f0c6c28d8b1b1a35dc0358d868223086c93c80bc81db053c2ec4005805e103c545843702220014281938a800b00bc2078a8b1052003c22e8011014e03b421b807f0ade04440ac8499092639847dc8363071604c400290e5018610fc2eb84f7067640ac6c74159a5ae04e4098843e822300bc21b80ed081e15549c540ed805e20a4007845d0022029c021840f151601fc21b8195032e03b49b7804f007205942d882bd25ae2a02027d38b005d0046017845d081e004492d8a8b086e013c0ac811109ee15840b24159805e1174207801124b62a2c03f8e4902c9013e017840f1516004424c849308ba013a008c02f024a20a4021840f151601fc79f936f002204442aa81591c92076c7d48161217e0afc0fb85f682b304942f985ef039e1b540fb4111805e103c0ac4011805e20a4021840f151601fc79f8437002221849c5802f024a0ee49aa80ab02f64dbc22e81651c923ea429290bf08f208242fb84af022229ec1b48207041e0c520b2c5f30bde0bbc96b41179b4619b46d040bd824a045a057c125191d01fe03f809d086e450c20180bd015d05860178403227e3b5c7d4415d824a0af416083b68213214c017407f805e02ac084861100fd04a664b84191a0d01fe01781290aa610dc061847b08e60f6c02183ab094a1acc0178125017a3cfc03f812503f6056e8a38d888253042405e84370aaa00bc27b8310817b02c401780ab017a025421b8129008611cc1ed4129824a154408492410a9e3cfc3f0817b02b904262398a8a817b049404a8f3f18ca10dc04e80bd07be3ffc0fd812905c605ec3f08d891a0e07a40b08a07149a1f6c52240bd82b6100c04e83d3017a3e7c0b240bd805e11743a680bd0142028c29f853d086604245b44165805e02ac0b2416b94c218141aa863482cb049408d8f3f013a056c2018485192e31940b581651b1105ae013809502ce05ac0f983b10f923a7c6988027098e0f1427a877f0ef63f2c6c4416b812a47cc99487c70f7e36246e98dfe82cf04946a74165824a38246e3903f198d0586092815d9b1207ec1c8415b805e056621b938a82ab3efc0174143805e050c0534153948229940338a0882a30494657403d807a36120a6c0ff1b19051e0928d4b043e324a057c02f08ba02bc0558c651b12051c65d8cbf009a0ffc8d6844b212a33143dd82610c22211483183e6828f00bc05780ab18ca049408d8d77120236220a0cd7107fa35fa004cd651bb600246ef40a9815200ba09cc2bf2141037601784db0322431406e8edc826f0dcc09b8c2b0ed2309a09bc7630eea30a209ac4bf09d204d43bf877717fd04d62748c010f0a312a099c4ab0a0904c624c81c8824f00bc0c68b90815b361c64b84c5015904562a38d8681ab00bc21d84df01a9031e0b18027195503162c081fa816300bc951809d0a4e214a008c02f00b2031404a80b509b6064400880b0816b00bc26d80c30322119c8718543016a15448628fac818b10f464b802f024a025421c843d08e21a7439f90e308de10ec0578c650322009c0638f250fca090c2c980c51f0e053c04487cb1116049a063c471022903160178c65004e049404a84db03220bfc36781810112051c3e58017018e0314445831716c2090c2c981279b1a353c6c585fb0cda193a08ac02f087210f426d819121c60424058c343237902560178261005e0a5c09284670322029c7d5801901560bfc1208fbe81230c440174071805e021c03880b1023501c601780af18ca361426d819100e2362c21d860b018501c601784670a2e04946a78f4f22aa08c43e583f908020ff4442880b111636246bb805f07e646d47928d8d0b26090c7e692ff01224502006c02f015e31940168191090a04c408a81271ac646cc038927f1ab64ae40a782f50d0a1f2c415800d0162353a006c02f001a088c6c680951b1d04c624281310a9e)) (q (ReplayFast.packedGroup 6 0x9dc5ba8057040a2a945ec8149185d045e13d827916262bc402b8205149605246178b2082032cc413d8be4815f10ec2378105020e059c057800103ca11bc21c843b00b2001459d81011b2a327c0e58d70820b11bc00081070b7e059a078c10505e23a32036c1251b11015e102835f25390006238846f087210ec213810700b20014000807f00da053402b813f03de078c0b38d8d0cda362a02bc155000a0164083843b087211bc238800100fe01b40f087a502ce045c02b8c931ae23d3c33680f10f8d015e0028059020e10ec23781e1000210e4238807f00da05543d281170b66059c6c5866d031e015c10f9072831f059c33687a50ace17bc32d8d8c822f059c0c781af1b42327408b8d6f0c3a196c13481851af906be33b85cb0ce2196c6d3418f82ce063c33b8d8a831f32745708d6e82ab055421d8d8a82ab07840028059020e10ec21c846f08e2000403f806d02a3041c02c800502ce19e433b866d1aea328c6d28151044e09a20a6c00500b2041c21d843908de11c4000807f00da05340c782ef0f4e0554715418f820e00040e780a2829b05340d7415581da06243368e2c82a336ac0928d828203041c0b380050c3619dc33680571eca1ebc3e38d6f01e335cc3df81251fc6359a02bc10700b200146498c9d1942015c0928c94815f09e46c5861f17dd01b612181e1181a2fac582837102ce01b46118055025a059c13f88070f8a20ec7b28c9307963262036c12d02ce090c0f08101015e2df413f8205183e20245ee8bd10f7e0c34165806d23060e7a057c16700ab087c057400188e211bc21c843b084e10940838059000a00045f58bb700aa03c4135816681e303c45be41018f0a1dcc61081ef184903c660f80b106920d7c0ed821910c62adc0d0801d002603c40c7405597d62edc6068c2300aa3084177813f1cfa059c1358b7d0162028c0ed8347156e13ac6cb8d6b2562365202acc23181a05345f586c50d36055404f8bb704d62df416b836f0b661b2405888af06163bdc1cf400183c211c423784390876109c0838059000a01545f28bb100022fb43c081bf02aa1e9c5f7826d03a6186c3368be702a219dc6d29261024a04020a8ce7d030a05446fe82691c21074e6fd8e2f19ae072e2739154837f11c4237805517ca00140838427087610e40008bed0f022ec40e58be903aa2f9c2e481bf16ea09b430e868305f622420dfc05508de001402c8107084e10ec21c847117ca00045f68bb10f02072c5f481d517ce17240e98c1f1796075c0df830b06be2b0c55280d1034228420dfc73b037d075e02a846f000a01640838427087610e42388be500022fb460f8bcb05a21e045d881cb17d207545f393c3114a203c35c8be301620c2c1af88f9154907562f185a88397191c0e585bd02ce09b45ba8c1f1796431c4518875240a16645f3855710d500065d8813f1cfa2fa432381cb03aa2fbc0f78bf1000248145f385eb025d00061be887b100600020eac13f17d2191c04f85eb05b62f9a02ac47108de10e421d8427020e01640ea8bb303ae059c13c8b5d00aa0bbc04f80b1014617ac0ed8bb506920d1c5dd8a790c3613ac6ca405582ce09e40b3809f0bde159c02a87c71eca325a0ebc46f08e207545d98787087210ec0838059000a074c09f8bb903ae062413c8b5d013e028c05885b305c20c2c5d78ac3194635d492a8d9883af07542378107027e2ee40e9847108761e9c3d2816704f22d7460f8baf03ae04045da85c903fe07ec53c41ff864603ac0d08a0c83f70d7c71e41d78dd6041c237818102e214dc87e8125013d0756139816682ab04d43d38188827f179c09f40fb8cd2055407d8bea82ab09c41398b22829b0cd43c3877b17dd04fe0e982ef014904f650b80671659049e3078a1c81ab11cc246407d837a01f43538c9703aa01cc076814d0c220c140aa8e7d0032075c05e80a7024e04f452e8a6d02ce09c41398a4105ce298a03ec0b1087643e40de841709ba181406a800501da21e473e8cdb0ab6163435f81fb00be05c403e813f25ed07ee2b185af00ba01f20fcc2e91d19019604e85d2808b019402240a580ca0292051c0650145027e032809e80a7014c63240bb8cda02ea07ec75f01f90266222809883ef185c32e41f580e64c520a1d2531fad024e049841681b30bac06c407d8856050a03bc07700f901a6034866e829b03b40a641ef8f123a1a06ec0dd1e2107b627d83d0836f10e40db41eb82522dba0f1c1290cbd00ae22c802a83b703bc3d441d981da3ed20e4c0051bdd06ae0aa833b035502be0578221193d070e8e0807f06b905862008d88824b10240b041238876182c061410782463192060c0c1082d02360928106805f0234017407d824a01f2041c1250105030e061802e827704ec01741bf824a3dc204dc09b005d06ee167802e8183030401740df81be00ba0dac12510b106ce31b802e835b44b401741aba0ba00ba0d4c263005d06960dd802e83470d4401741a1824a0cc20cdc1251b99066634e802e832f3f0c0174195824a097a0c9c12517a5064654e802e831f2e24017418d972200ba0c5c1251ce506260928dc6830f438c01741858fca00ba0c0cfa9005d05f60c6802e82ef33f401741739f5600ba0b8cf25005d05967b1802e82c346d401741599f8e00ba0a6c1251ee504c645c802e814f029c01740a18142) (ReplayFast.packedGroup 6 0x59c02c80050cf619cc6fc8cd32082383a065c4b1026503265128c2300ce2d4a05ec77d04f61dc45ad40b788e6041c05480b70a921d8c09e40b797de1d8c5f840a981523e9a059c75f011a01cc0c6808b007211cc083800502ce192407d40a9942a019c59440a181a600ac3ab408d85d602ca044c009043e0042042c507094d01de08a806d8012361201ac39b1ab500ce002800d1ad100be002800d1ae500b6004814f0239008601081330efe1dcc627402396aa2cfc3b9857e804304cc6018765180100561138020801300146b4803d002a041c0118d8b000a19242008d89024a36342fd80351a6200b41dd8009029e022408587c32032361a011c023007a00bc0b388b1006601b46c6402f806a34c4083802d02ce00240a78015005e032c02c8175192e022405b88b7211e1f0c3548023006615a403b808d1b0101de422810709c60134225808507ca17fc42a402f807a00d469881070776059c00a8087043e02dc0068d8b1a0e04ec017403582ce002421c8073002a05b421f8c97006a362c019812a806b01cc21c843f0bf2041c004816d192e05a40b78167000a005420086491b16341c6c48d5b261e03846c7402f9b1a341c2e18d86804700546c54009813200f408380150012008c204816725b600241fc803d11520262011c16700120fe401e8099020e005401192d920e5008e10f803c801310e4004804e8037167c0c24009887201cc083854f0aa602c40048077004603c40c0801b087e02a401782f11fad008e00480770aa6001400a8ebd025e056a004c0730872153c2a980b1013201640028107002a0024097809f004606b4022803502b5008e083809f002a001409781670052079496c8b32801301cc21c854f0aa602c401e809900b20014083800902ce006c104843f055613dc054802f057e0aec0fe80d901ea01140648d8f01fa1b4c17791610046028426080fb07fa3392058c0cd021100be051802f1fad02a616282bd058203bc054401b8aa610e40028073002a10cc308861300360af498880bc8037184c3088439000a01cc00a80b100360bbc05ec5ab2026162c067831c803716c40a1801a8163184421985530872041c05193111fad00262a9854f00b20014083801500be06040c285a5024a3d0c08080090c2a02c4011804505a60c7407a8735053e4832058c553002a040c106831d02e22e8c08f4009813200f400a8059017a45b43e5888b0162154c062854f03023d0c21c8073020e082421f84d309a213dc299814b097605c400982bf0486408c07980a30546054c18d800918cd04060c281810aa6153c02c8439000a01cc0838101008a0a6c08782090556134429984bb02e2064c105820306cd043e0c081850b4a040c2a78f4323ae167c0028107002a083418e81710e3e1cbc09c858b014607d2081c54f087213dc8cd80c3041a05c2080c43900e6040416984f7041104060c2859f0b4a0014083801521d60a7415080a30b1e07d2078c005020e005403b81f101e2416a066c4a31dd604c205dc017001e016c9378e8d01e502660028d68806700cc05b405782063a3201bc775143d00be36d80a3028500a66c4840100ad005693880590132159c0178029002a111405d854f0376157485281b706da0d0401b40bb800a366c64d81111ada087c2768106806f061c0bc402f802a00dc2bc81008053005422280290c160532014c0bb0052145c2a980c500e60054222860b279210fc07e84910726068c01740bb8052154c6c74099802a00de222928a80530054039800500b2039408383f9192e02646ab8167043e1114305928b087e159c6988029006d00560a4872b0e4e01cc00280e5018a005405d80cd01aa05dc15480a71d42077421a40bb82921c9c0728073240e17940874015829203943958727088a005421981550c6602ec9e485e5256d02ee0aa86330e4e00542678e2309fe13ec26a8ddf031211140a48107018a039402c80050e5603345c18fdb20fe0fac2d3850b013e02ec8f88c96802b1114061862f00e6005485b4155a16e18ac395871b0246458426a9280819b0334072860b00e61114155814d85b2030a0a4c4f90245043e087822a819b0334080810f8af241fa066c0cd020301cc11540cd8b3a111430381bb0bc240d434887550c6a01cc15580c5091a363a05dca3500fe130205bc087016e003408340b78176367405b8111043e0c242b387ae816f01cc21c80b7017636740668d310222376c0ab81b91b36041c588810e819b044410f84d5034a10fc69792951b3e376c3938e23018a19cc1cd8620817702ec0de80cc817704449588d9e816f153c6c34033887203a43e58885043e19b431286ff0bf6455424287c3077640640198d310aa6495c6c781f71ab500ce0198081077602ec22890b480e341dc64b403d80b2325a006c00d192e15440b38d8f08e611c4039803d00be06140c080390a4a029c06182430cae018c6c6403d8202059a006cc97007a01c400683f90aba3612006c167043e0a9c006915480e30a9c038400d801a362a038c4e302ce087c6c5800d00e100f605b843b0079045e1fe81411af2360497f8d82807b059c10f810b007902de0b3804f016e04162048101a08235da05bc10b23e602dc6c440af84ea02e202bc3ff1bc10006238846f0872109402c800102ce03ec03f8105020202bc08b8b231606))) (q (q (ReplayFast.packedGroup 6 0x1f840f680f880370024000875f1e223b740b2805902ce003c00b86eb26aa1edc06e800b00360d6c1af801f0db2125407c8040803f1cb421d862f11b61a5a00dc75f00023b741608f1102ca0b0c15d801902b1002e000875f00163c4476e816505820aec05180528017008417781e1020e027c00f800b02ce1d7c06a80010e3a1cb4072801b020e009401c80d501ca151402c8005192e19cc027806181d2051c7b2404f80021bfc3e587c910163a7c94d821f1a62175413f40399c0e016464b8107039200d603a92d2804b00243af80d500021c7439680e5003601640028107004a332c6fa90411c15006e004801b030229ac34b402581aa19cc29d803d011200243398059000a00d43e5880b04fe090c6b5802502e200341ae8138806b0024994916d029e070c10e400b83c200d4121800b00b2041c01c8da70cf23ac464b403980b2018c64b400b8012002a01ac00900021d7c36c801f00420bbc06a8073057a041c04f8035091a11c4350868d0b62060408f8170806f00246ca8d6b1b2e15d407f403580121d7c002800126a603542f74021820e027c00f80a3039a073c00482c1000a0b14000875f006a08e41a486d926a63ee43578020806b002400082c1000a0b143af8191259e4d4c05c802181aa2a0200fc75f05ce057401040018ebe00040ae801f05ce008605181068003041c000816700b2001400f81e1192e087c7b287c70f7e00846b385dd1fc50086000810700b2325c0b3821f003e07841348d76800300040838073003e1d7c02f8021092200d40d480d300f204d201ac56f02ca0282010c13f1e460612000c107000a007c238846f000204d409f8185004200960048d7907fa35aa010c471026a0164012814f084a008464b836503e50096083846f003e11c409a813f030a10ec000842703c20024083816700b200143af8c97043e05047b281510f9646dc44282431cfa045c6b592ff1ae5008601281670012008402c8c8902fe00d45548ab10ef62ab2012c025006300d40b34025801211cc0108059191205fc002801f0ebe2ac455687750ec62abc55982ef1d8a4b5c8278e55154e12a46e840218012009406d802080570b0415d80a2804b0024010801f0ebe11c4083805908e6019404a90c5016a1244177813f0db6061434784bd058a028a010c009004a109c0108199003e1d7c083805900ca04d4862813f01da39f2012c009004206643af805901ae0192010c021003e1d7c0838059026a002477582ef027e00942f6804f084a109c015817d245900ae16081cf1cfa1d6a012c2ef1e5e029434582c10eb1007e0838009004a007c248875f00621554039800508e611c4293807900560364048816726aa0b047eb802901f500c60128135003f00c400f8473004a02140b381e5020d007e01881070ebe064c012813703f200dc00f8060806f009401b806700721dd43b18b58807300949db4037806e28b43b48a28806f1dd43b18a2a806300c408380250ebe0e1c0c5807b007211c40468083006e023c033848e811f00945a18775168100de01b8a20811b0094059808d0f021dec5ab80671451023601280b301921ddc5a880671445020e0938c0c80731d7c1c380730072031203dc75f070e01cc01880c508de00e203cc4730a52060201cc0a1032e00640d5401f80ce007a018c1070012009401880790ebe11cc09b8555000a022c01c864880f301e43af852f08e2128a018c75f036a0ba4012803103d20234033809d01661d7c1c2807908de020c3bd87650eee313403d808e81071d7c0da82df00fe020c5e280ab1895020e3af80c506160e543c08bd701d606c404140b3899a1dec3bb8c20813b01fc04e8bc3015630e204ec75f036a0ba4046806700fe02745e083a1015709c40b3409d8eea13c43ba875f036a0b7c174808d00ce0b241c2807900fe03141858c0d17aa2efc0d881c71726046419d81c508de2f8406880d306ea484429b880d174230ca046c08d1442287c3ba8a1c811b02345148781144902363bd8777144500c60128085006202343af8385004a021403d807908de023e0618611014102360128b3902422cc2018c75f070a064c1fc80050062027495e881500ee059c6c58679167d00c61fc819d0a6e00c2012c0090ebe01cc0838059011e413c0558077004a02cc05b80bd02ba064c175808d03a207e41c086db25ae029c0b88f850d1e1a643588017001e006425c85b101ee0864108819f086600b453f8ad5158e2b345278ad315962afc37184770c9a2a4a05ec75f01560094059808f004102de3af80ab004a0424059ceeb0262446a012c0ab011e041c00280730ebe009401084a31d6611bc000803183021922012c2eb0369002e0058025023600c400840ab80b200cc083402181960082047c0090ebe023c75e847108e601cc36f86d71d8e3ad42aa82bd05761a3406c8109017e16b459a8d88811f0024238847300b2041c039875f017a4a2c2aa808f011a036405582f1017e02dc3be87710b1102ae004875f00e611c42aa805908e602f4945808f01b204242f980b30db62dcc0778143096e0602047c2c1057602ac04781b30db6029c0a18019032902f60b380090ebe1ac4928847100e61b6c95985550576036405f80bd016d036605086110529033e0d4807b014d02fe0108473020e02dc0648767184a02fc51340cd820e) (ReplayFast.packedGroup 6 0xc0b380e90f96202c13e824302e2004c6c48409030214cc09140138026059a00cc00507c2059c02686491ebd005e00480051bcd00360028de8801701640028cb4800300240008e1a800700f404c8167020e000c082801702cd000e08381670006006400680210016000400e8daa8043003400fc21f22da1f1c41e80051b1a04943248e9c801b087c8b687cb110a1f0c043800d07760204185801f0bf603fc8a085710ad200849608d86804300240008d9108a2077c3dc841e803f0004004801f1b3200fc6ca401f8002087c8b687c3010e00341dd8027010201cc00e8da91c4610ec07384c50cce4d7c2fc8d11041208e41e181f3012d007601f8d8a8033059c0838017810e362420080708007059c083809900b200346c38009020e356c0018017013201642a28d851b1a325c07487cb0fe6221410f84c51f9a031c6c586ff064a10ec945856703cd005e0028d690012041c00185451ab6003c2a88059192e03a410f87c31cca01b40b18d87015a1314063935f05621bfc1898d07090a01f4146817f030602ec0cb400f8002363a001c107000a356c1cb83990006003c6b480e507f2016464b821f07760034074915520e61f0c354806d090e02046c68d8703be199c3008f5f0d120124025881e801f041c00180e500b2026464b83f9001641dc6c4400b81d21f1c3df81251cf635da001c0991ab6016464b806d043e3d943e588850006362c7e68d8c8007016464b821f1ab601b40b1800302c2362c2b58d888007190402c8c97043e3d943e3883d1ab601b400687c91d3e1f0c4228081000a04b40928d871aee48f401a80030896180c6c581630e1216549194001801600c400b8d870012003c00c87c91d3e1f1c3df87cb0fe600f408380010ebe002c39c816700e610ec13a901f1df2009c00286ff098a151c19e8f7b043e3a8c2778d571a02053c07a811303ca010c1e4806e801f002400b8e130012005c000800b0ebe01cc39c843b04ea1cdc3578f07018a1424007801d003e3c4406a85aa803f0024000875f00161ce400b8073087602c2007c009001e364a00ec00902ce005c000800b0ebe03140928f11008e365a00dc0091c31005e0b380170ce6002408380010ebe002c39c803d010e00bc04d8416803300f40838167000a021c0304017807a041c0b384cb23a5003e00485b300021d7c00587390a1201cc083843b03d2059c06282750cf63c1c39b86af002e003c06a8bfb165212847208f17021a105c02f80ce802f002c0838167007a00140cd8013880241da007c0090002002c3af80730e7210ec13a87370d5e3c1c08380c503d2003c08385b3013d003e5938b2b0b9e2c8a005c00f0212002a007c00b02ce03b40048019001e0164002800b020e04a4000875f0036105c067801700b6017400e92770576004c1af803302f5007600486051cfa10ec3968417000a011414b84d7090614c4438855b0b3a33b40b5809f003d006e0048019001e0164002800b020e00043af935303de007400d83270056440401083c108e611c414a86550bdd0086004834b02e605ea00dc0090016007400081ef0ebe00149a9800f0be2006c32a8355262d0076007800b020e000404f801b06aa0cfc0ec401982ce0024000875f00721b6401084950dd61ccc35d801d03de003c00581290036006400083c101ea39640d0805d014d0076000875f06ae0e1c0c580f48037130400cc35f06960762009c2c701460e1c260400f800a002c0008013082e07b4004800b002600dc00086330e5a18141a4835b0ebe070402c8005020e003c00c8b3d03d601fc00e81a70fc2024c04f816700364a4c33d8401004611cc59b401d8012053c02c80010ebe489c07a81a11e7203542fb9147146500660048417029e04a4000875f019e47fc32d829709061f8497b931c801f00240a78059002e003c045814518bd004e0048001006e0d241ad814f00b2002c094875f0db2008406f80ed0212007400c8013092a033c07c802c806f002402c800b00021d7c01c86d90042076417f8109068a125401b4039801610ec06040378012053c3f092f701bd00ce53080930516111a005c10700121d7c019802500161554072401b83ca059a005c00b003600940b3807703ca11cc0008b3f164a2d1490587691681008e01180008067002402c800500e6006c00580010ebe4d4c0108033006e0fe4239846f0d421abc06a835502ba2af42d6934f1696059c745821f19a100de004875f0066008400086d90016009401b818100d212ea01bc0090ebe0014000935302ce03340f28519169100ce00480210ebe0014000935300160094019842708de17cc97780b90de200dc0ed85b0806f0024000875f25de1b640c080010ebe0f7473b4033801200843af800500024d4c039801b00161a8435785f100660354204815d0b6100ce004800b003600943af800500024d4c019807300a21a8435785f10082060402c816700aa00f47b287c91d3e00dc35d86d90dfe01dc0f8929b1a6200ec01c404180421d7c00285b102ba01dc32480e28073016400280010dfe325c02a80371eca1f2c3e387c9110a20f474f803925da34346ce815f1ef500e66d38d7324be343a019c00900e600043af847308e202bc2fb402580b200ca010c00900021d7c2ef401b80021d7c37590c526aa3e1400d401f801200141ad835f0982)) (q (ReplayFast.packedGroup 3 0x32004c16700263d3c3e3883d1d39001e001816700263d3c3e180810002381c9608e008007059c0098007024a016464b82271b1a000c0074007800e00f2000c059192e059c0008007802600446c440018012000400a80188003049400080590026006c64b82270007004c2fd866d081206142d281811e9e03fc27287cb0ace1bfc405802100460784121800702e2015c93d8393070a000c3d140158026005c1fe8e8b02cd004e009803c8007000c054401180060052002c0050051002600480108047000c140402180060a0a00ec0051acd00660048dfe802702646c5801902ce00740f28012803b087c0b340139aee) (ReplayFast.packedGroup 2 0x107000600040b380131b12004400540038006000400281671d16004a000c00100b2325c320809902ce007c0094001804a01640018167002600040048c9701023d3c3e1800d07760ff40034009992e000c0b380131e9e1f0c0408001001200360e4801d00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27889 : (runProg 6 (evenMask 217) (s27889,get4 s27889 0) p27889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h72 h80 h82 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u18 := (R (R (R (R (R Z7404 u16 16) u44 44) u80 80) u82 82) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u82 82),Z4724,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1834,(R Z5748 u120 120),Z1834,Z1834⟩,⟨(R u37 Z2712 37),(R (R Z7777 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1225 u8 8),Z5109,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2106 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2884 u40 40)⟩,⟨⟨(R u27 Z531 27),Z4179,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1482 85),Z5233,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2366,(R (R Z7191 u16 16) u80 80),Z2366,Z2366⟩,Z3166⟩,⟨⟨(R Z723 u80 80),Z4452,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1580 91),Z5471,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2579,(R (R Z7459 u16 16) u80 80),Z2579,Z2579⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z1108 18),Z5040,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1889 101),(R Z5783 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2771,(R (R Z7825 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z332 72),Z3854,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1352,Z5136,Z1352,Z1352⟩,⟨(R Z2164 u108 108),(R (R Z6944 u16 16) u80 80),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4244,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1511,Z5353,Z1511,Z1511⟩,⟨Z2401,(R (R Z7274 u44 44) u108 108),Z2401,Z2401⟩,Z3195⟩,⟨⟨(R Z775 u80 80),Z4528,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1630 u16 16),Z5500,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2626,(R (R Z7483 u16 16) u80 80),Z2626,Z2626⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u82 82),Z5073,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1937 101),Z5852,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2806⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1387 91),Z5159,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u123 123),(R (R Z7018 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2982 121)⟩,⟨⟨Z654,Z4304,Z654,Z654⟩,⟨Z1531,Z5400,Z1531,Z1531⟩,⟨Z2433,(R (R Z7377 u44 44) u108 108),Z2433,Z2433⟩,Z3219⟩,⟨⟨(R u18 Z908 18),Z4592,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5569,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2654,(R (R Z7669 u44 44) u108 108),Z2654,Z2654⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1190 85),Z5090,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1996 101),(R (R Z6783 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2854 u120 120)⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,⟨(R u91 Z1422 91),Z5184,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,(R (R Z7061 u44 44) u108 108),Z2325,Z2325⟩,Z3105⟩,⟨⟨Z690,Z4376,Z690,Z690⟩,⟨Z1547,Z5431,Z1547,Z1547⟩,⟨(R u121 Z2525 121),(R (R Z7440 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3265⟩,⟨⟨Z989,(R Z4660 u120 120),Z989,Z989⟩,⟨Z1765,(R Z5689 u120 120),Z1765,Z1765⟩,⟨Z2676,(R (R Z7734 u44 44) u108 108),Z2676,Z2676⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1075 85),Z4906,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u104 Z1850 104),Z5752,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u101 Z2734 101),(R (R Z7781 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3823,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1233 72),Z5113,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2134,(R (R Z6917 u16 16) u80 80),Z2134,Z2134⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u91 Z554 91),Z4192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1496 u89 89),(R Z5299 u120 120),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2371,(R (R Z7196 u16 16) u80 80),Z2371,Z2371⟩,Z3178⟩,⟨⟨Z742,Z4468,Z742,Z742⟩,⟨(R u91 Z1590 91),Z5478,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2589 u82 82),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1112 18),Z5054,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1894 101),Z5787,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2779 u38 38),(R (R Z7830 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u72 Z382 72),Z3861,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5141,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2168,Z6976,Z2168,Z2168⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4256,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1515,(R Z5369 u120 120),Z1515,Z1515⟩,⟨Z2414,Z7280,Z2414,Z2414⟩,Z3199⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4544,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1636,Z5506,Z1636,Z1636⟩,⟨Z2639,(R (R Z7487 u16 16) u80 80),Z2639,Z2639⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5077,Z1167,Z1167⟩,⟨(R u101 Z1941 101),(R Z5863 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2815⟩,⟨⟨(R Z455 u89 89),Z3885,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨(R u37 Z2287 37),Z7024,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z668 u69 69),Z4320,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1535,(R Z5404 u120 120),Z1535,Z1535⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7382 u44 44) u108 108),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3239⟩,⟨⟨(R u27 Z945 27),(R Z4608 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z5596,Z1726,Z1726⟩,⟨Z2658,Z7674,Z2658,Z2658⟩,Z3376⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1202,Z5094,Z1202,Z1202⟩,⟨(R u101 Z2000 101),(R (R Z6789 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2860⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,⟨(R u91 Z1426 91),Z5190,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R (R Z7073 u16 16) u80 80),Z2342,Z2342⟩,(R u57 Z3118 57)⟩,⟨⟨Z704,Z4400,Z704,Z704⟩,⟨Z1552,Z5445,Z1552,Z1552⟩,⟨Z2547,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z2547,Z2547⟩,Z3269⟩,⟨⟨(R u18 Z1005 18),Z4676,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1791,Z5712,Z1791,Z1791⟩,⟨Z2687,(R (R Z7749 u44 44) u108 108),Z2687,Z2687⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5002,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 Z1857 104),Z5772,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7796,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u72 Z287 72),Z3828,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u72 Z1241 72),Z5125,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2142,(R (R Z6935 u16 16) u80 80),Z2142,Z2142⟩,(R u121 Z2939 121)⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨Z1503,Z5315,Z1503,Z1503⟩,⟨Z2379,(R (R Z7201 u16 16) u80 80),Z2379,Z2379⟩,Z3183⟩,⟨⟨Z765,Z4492,Z765,Z765⟩,⟨(R u91 Z1597 91),Z5485,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u82 82),(R (R Z7474 u16 16) u80 80),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3297⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3615,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1119 u21 21),Z5058,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z1899 101),(R Z5812 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2796,Z7843,Z2796,Z2796⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3866,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u27 Z1365 27),Z5146,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6982,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2974 121)⟩,⟨⟨Z618,Z4272,Z618,Z618⟩,⟨Z1519,Z5375,Z1519,Z1519⟩,⟨Z2420,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z2420,Z2420⟩,Z3204⟩,⟨⟨(R u18 Z894 18),Z4560,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1654,Z5532,Z1654,Z1654⟩,⟨(R Z2646 u123 123),Z7640,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1176 85),Z5082,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1972 37),Z5872,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2829⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,⟨(R u27 Z1398 27),Z5175,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z7031,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3089⟩,⟨⟨Z676,Z4340,Z676,Z676⟩,⟨Z1539,(R Z5412 u120 120),Z1539,Z1539⟩,⟨(R u104 Z2469 104),(R (R Z7429 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3247⟩,⟨⟨(R u91 Z970 91),Z4624,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1752,(R Z5613 u120 120),Z1752,Z1752⟩,⟨Z2662,(R (R Z7690 u44 44) u108 108),Z2662,Z2662⟩,Z3384⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3775,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1208,Z5100,Z1208,Z1208⟩,⟨(R u104 (R u72 Z2052 72) 104),Z6839,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,Z2866⟩,⟨⟨Z506,Z4148,Z506,Z506⟩,⟨(R u91 Z1430 91),Z5198,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),(R (R Z7079 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z714,Z4416,Z714,Z714⟩,⟨(R u27 Z1559 27),Z5452,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,(R (R Z7450 u16 16) u80 80),Z2558,Z2558⟩,Z3273⟩,⟨⟨Z1033,Z4692,Z1033,Z1033⟩,⟨Z1813,Z5716,Z1813,Z1813⟩,⟨(R Z2695 u120 120),Z7755,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5011,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z5776,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2758,(R (R Z7821 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u18 Z1324 18),Z5132,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2160,(R (R Z6940 u16 16) u80 80),Z2160,Z2160⟩,Z2946⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4228,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1507,(R Z5323 u120 120),Z1507,Z1507⟩,⟨Z2388,Z7251,Z2388,Z2388⟩,Z3188⟩,⟨⟨(R Z771 u80 80),Z4512,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1617,Z5494,Z1617,Z1617⟩,⟨(R Z2616 u59 59),(R (R Z7478 u16 16) u80 80),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3306⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3632,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u85 Z1130 85),(R Z5069 u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z5848 u120 120),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,(R Z2802 u120 120)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3875,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5154,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6997,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2978 121)⟩,⟨⟨Z642,Z4288,Z642,Z642⟩,⟨Z1527,Z5379,Z1527,Z1527⟩,⟨Z2429,(R (R Z7336 u44 44) u108 108),Z2429,Z2429⟩,Z3208⟩,⟨⟨(R u18 Z901 18),(R Z4576 u120 120),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R Z1658 u80 80),Z5548,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2650,(R (R Z7653 u44 44) u108 108),Z2650,Z2650⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1186 85),Z5086,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6749 u16 16) u80 80),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z2847⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,⟨(R u27 Z1402 27),Z5180,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z7036,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3100 u123 123)⟩,⟨⟨Z680,Z4360,Z680,Z680⟩,⟨Z1543,Z5416,Z1543,Z1543⟩,⟨(R u57 Z2490 57),(R (R Z7435 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,Z5653,Z1760,Z1760⟩,⟨Z2666,(R (R Z7712 u44 44) u108 108),Z2666,Z2666⟩,Z3415⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3789,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1216,Z5105,Z1216,Z1216⟩,⟨(R u121 Z2093 121),(R (R Z6864 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2874⟩,⟨⟨Z510,Z4164,Z510,Z510⟩,⟨(R Z1470 u25 25),Z5216,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2358,(R (R Z7155 u44 44) u108 108),Z2358,Z2358⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z718 u80 80),Z4432,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1566 27),Z5462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,(R (R Z7455 u16 16) u80 80),Z2568,Z2568⟩,Z3277⟩,⟨⟨(R Z1037 u82 82),Z4708,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1818,Z5737,Z1818,Z1818⟩,⟨Z2700,Z7764,Z2700,Z2700⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1069 85),Z4728,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 Z1845 104),(R Z5749 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u37 Z2714 37),(R (R Z7778 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1227 u8 8),Z5110,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2112,(R (R Z6902 u16 16) u80 80),Z2112,Z2112⟩,(R Z2885 u40 40)⟩,⟨⟨(R u91 Z544 91),Z4180,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,Z5258,Z1483,Z1483⟩,⟨Z2367,(R (R Z7192 u16 16) u80 80),Z2367,Z2367⟩,Z3172⟩,⟨⟨Z724,(R Z4456 u120 120),Z724,Z724⟩,⟨(R u91 Z1584 91),Z5472,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2581,(R (R Z7460 u16 16) u80 80),Z2581,Z2581⟩,Z3282⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1109,(R Z5051 u120 120),Z1109,Z1109⟩,⟨(R u101 Z1890 101),(R Z5784 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2776 u38 38),(R (R Z7826 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u72 Z334 72),Z3858,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5137,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2165 u108 108),(R (R Z6945 u16 16) u80 80),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z593,Z4248,Z593,Z593⟩,⟨Z1512,Z5363,Z1512,Z1512⟩,⟨Z2403,(R (R Z7275 u44 44) u108 108),Z2403,Z2403⟩,Z3196⟩,⟨⟨Z830,Z4532,Z830,Z830⟩,⟨(R Z1631 u16 16),(R Z5503 u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2627,(R (R Z7484 u16 16) u80 80),Z2627,Z2627⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5074,Z1148,Z1148⟩,⟨(R u101 Z1938 101),(R Z5853 u120 120),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2810⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),Z5162,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z7019 u44 44) u108 108),Z2276,Z2276⟩,Z2998⟩,⟨⟨Z660,Z4308,Z660,Z660⟩,⟨Z1532,Z5401,Z1532,Z1532⟩,⟨Z2434,(R (R Z7378 u44 44) u108 108),Z2434,Z2434⟩,(R Z3232 u59 59)⟩,⟨⟨(R u18 Z909 18),Z4596,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5570,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2655,(R (R Z7670 u44 44) u108 108),Z2655,Z2655⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,Z5091,Z1194,Z1194⟩,⟨(R u101 Z1997 101),(R (R Z6784 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2855 u120 120)⟩,⟨⟨Z495,Z4116,Z495,Z495⟩,⟨(R u91 Z1423 91),(R Z5187 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,(R (R Z7070 u16 16) u80 80),Z2329,Z2329⟩,(R u57 Z3106 57)⟩,⟨⟨Z691,Z4380,Z691,Z691⟩,⟨Z1548,Z5432,Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R (R Z7441 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3266⟩,⟨⟨(R u18 Z992 18),Z4664,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1773,Z5708,Z1773,Z1773⟩,⟨Z2677,Z7735,Z2677,Z2677⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1079 85),Z4910,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 Z1851 104),Z5760,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7785,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3824,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1235 72),Z5114,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2135,Z6922,Z2135,Z2135⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z555 91),Z4196,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨Z2376,(R (R Z7198 u16 16) u80 80),Z2376,Z2376⟩,Z3180⟩,⟨⟨(R Z747 u16 16),Z4472,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1591 91),Z5479,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u82 82),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3293⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3603,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1113 18),Z5055,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1895 101),Z5788,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,(R (R Z7831 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3862,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5142,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R Z2169 u108 108),Z6978,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4260,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1516,Z5370,Z1516,Z1516⟩,⟨Z2415,(R (R Z7296 u16 16) u80 80),Z2415,Z2415⟩,Z3201⟩,⟨⟨(R u18 Z884 18),Z4548,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1645,Z5507,Z1645,Z1645⟩,⟨(R Z2641 u123 123),(R (R Z7488 u16 16) u80 80),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1170 u21 21),Z5078,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1969 37),(R Z5869 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2816⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,⟨(R u27 Z1395 27),Z5172,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),Z7025,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z669 u69 69),Z4328,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1536,Z5405,Z1536,Z1536⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R Z7424 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3240⟩,⟨⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),Z5598,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2659,Z7678,Z2659,Z2659⟩,Z3378⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3758,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1203,Z5096,Z1203,Z1203⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R Z6790 u16 16) u80 80),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,Z2861⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,⟨(R u91 Z1427 91),Z5191,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z2345,Z2345⟩,(R u121 Z3132 121)⟩,⟨⟨Z705,Z4404,Z705,Z705⟩,⟨Z1553,Z5446,Z1553,Z1553⟩,⟨Z2553,(R (R Z7447 u16 16) u80 80),Z2553,Z2553⟩,Z3270⟩,⟨⟨Z1008,(R Z4680 u120 120),Z1008,Z1008⟩,⟨Z1799,(R Z5713 u120 120),Z1799,Z1799⟩,⟨Z2688,(R (R Z7750 u44 44) u108 108),Z2688,Z2688⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5003,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1860,Z5773,Z1860,Z1860⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7818 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3829,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u72 Z1244 72),Z5127,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2148,(R (R Z6936 u16 16) u80 80),Z2148,Z2148⟩,(R u121 Z2940 121)⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨Z1504,Z5317,Z1504,Z1504⟩,⟨Z2380,(R (R Z7231 u44 44) u108 108),Z2380,Z2380⟩,Z3184⟩,⟨⟨Z766,(R Z4500 u120 120),Z766,Z766⟩,⟨(R u91 Z1598 91),(R Z5490 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R (R Z7475 u16 16) u80 80),Z2594,Z2594⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1123 85),Z5059,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1901 101),(R Z5819 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z7844,Z2797,Z2797⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3868,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1371 27),Z5147,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2207,(R (R Z6985 u44 44) u108 108),Z2207,Z2207⟩,(R u121 Z2975 121)⟩,⟨⟨Z619,Z4276,Z619,Z619⟩,⟨Z1521,Z5376,Z1521,Z1521⟩,⟨Z2421,(R (R Z7301 u16 16) u80 80),Z2421,Z2421⟩,Z3205⟩,⟨⟨(R u18 Z895 18),Z4564,(R u18 Z895 18),(R u18 Z895 18)⟩,⟨(R Z1655 u80 80),Z5544,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2647,Z7643,Z2647,Z2647⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1178 85),Z5083,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1973 37),(R (R Z6724 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2830⟩,⟨⟨Z472,Z4076,Z472,Z472⟩,⟨(R u27 Z1399 27),Z5176,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z7032,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3093⟩,⟨⟨Z677,Z4344,Z677,Z677⟩,⟨Z1540,(R Z5413 u120 120),Z1540,Z1540⟩,⟨(R u104 Z2475 104),(R (R Z7430 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3257⟩,⟨⟨(R u91 Z971 91),Z4628,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1753,Z5616,Z1753,Z1753⟩,⟨Z2663,Z7691,Z2663,Z2663⟩,Z3385⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3783,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1210,Z5101,Z1210,Z1210⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6844,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,Z2868⟩,⟨⟨Z507,Z4152,Z507,Z507⟩,⟨Z1446,Z5202,Z1446,Z1446⟩,⟨(R Z2353 u38 38),(R (R Z7111 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z715,Z4420,Z715,Z715⟩,⟨(R u27 Z1560 27),Z5453,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u18 Z2559 18),(R (R Z7451 u16 16) u80 80),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3274⟩,⟨⟨Z1034,(R Z4696 u120 120),Z1034,Z1034⟩,⟨Z1814,(R Z5734 u120 120),Z1814,Z1814⟩,⟨(R Z2696 u120 120),Z7756,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5020,Z1095,Z1095⟩,⟨(R u37 Z1881 37),Z5778,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2764,(R (R Z7822 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z324 u8 8),Z3837,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1330 u25 25),Z5133,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2161,(R (R Z6941 u16 16) u80 80),Z2161,Z2161⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4232,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1508,Z5325,Z1508,Z1508⟩,⟨Z2389,(R (R Z7258 u44 44) u108 108),Z2389,Z2389⟩,Z3192⟩,⟨⟨(R Z772 u80 80),Z4516,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1621,(R Z5495 u120 120),Z1621,Z1621⟩,⟨(R Z2618 u59 59),(R (R Z7479 u16 16) u80 80),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1131 85),Z5070,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5849 u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R Z2803 u120 120)⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨(R u91 Z1379 91),Z5155,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7002 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2979 121)⟩,⟨⟨Z643,Z4292,Z643,Z643⟩,⟨Z1528,Z5380,Z1528,Z1528⟩,⟨Z2430,Z7343,Z2430,Z2430⟩,Z3209⟩,⟨⟨(R u18 Z904 18),Z4580,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5549,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2651,Z7656,Z2651,Z2651⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1187 85),Z5087,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6757 u44 44) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,Z2850⟩,⟨⟨Z482,Z4096,Z482,Z482⟩,⟨(R u27 Z1403 27),Z5181,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),(R (R Z7038 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z681,Z4364,Z681,Z681⟩,⟨Z1544,Z5417,Z1544,Z1544⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,Z5661,Z1761,Z1761⟩,⟨Z2667,(R (R Z7713 u44 44) u108 108),Z2667,Z2667⟩,Z3432⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3792,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1219,Z5106,Z1219,Z1219⟩,⟨(R u121 Z2096 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2877⟩,⟨⟨Z511,Z4168,Z511,Z511⟩,⟨(R (R Z1473 u21 21) u25 25),(R Z5218 u120 120),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2361,Z7163,Z2361,Z2361⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z719 u80 80),Z4436,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1570 27),Z5467,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2570,(R (R Z7456 u16 16) u80 80),Z2570,Z2570⟩,Z3278⟩,⟨⟨(R Z1038 u82 82),(R Z4712 u120 120),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1821,(R Z5739 u120 120),Z1821,Z1821⟩,⟨(R u37 Z2703 37),Z7767,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1070 85),Z4732,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1847,Z5750,Z1847,Z1847⟩,⟨(R u101 Z2729 101),(R (R Z7779 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u72 Z1230 72),(R Z5111 u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2117,Z6907,Z2117,Z2117⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z548 91),Z4184,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1487 85),(R Z5273 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2368,(R (R Z7193 u16 16) u80 80),Z2368,Z2368⟩,Z3173⟩,⟨⟨Z737,Z4460,Z737,Z737⟩,⟨(R u91 Z1585 91),Z5473,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z2584,Z2584⟩,Z3283⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨Z1110,(R Z5052 u120 120),Z1110,Z1110⟩,⟨(R u101 Z1891 101),(R Z5785 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2777 u38 38),(R (R Z7827 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z335 72),Z3859,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5138,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2166 u108 108),Z6971,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z605,Z4252,Z605,Z605⟩,⟨Z1513,Z5366,Z1513,Z1513⟩,⟨Z2409,(R (R Z7276 u44 44) u108 108),Z2409,Z2409⟩,Z3197⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4536,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1632 u16 16),(R Z5504 u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2630,(R (R Z7485 u16 16) u80 80),Z2630,Z2630⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3642,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1154,Z5075,Z1154,Z1154⟩,⟨(R u101 Z1939 101),Z5854,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2811⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),Z5163,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z7020 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3052⟩,⟨⟨(R Z665 u69 69),Z4312,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1533,Z5402,Z1533,Z1533⟩,⟨Z2435,(R (R Z7379 u44 44) u108 108),Z2435,Z2435⟩,(R Z3233 u59 59)⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5584,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2656,(R (R Z7671 u44 44) u108 108),Z2656,Z2656⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨Z1199,Z5092,Z1199,Z1199⟩,⟨(R u101 Z1998 101),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2856 u120 120)⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,⟨(R u91 Z1424 91),(R Z5188 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2335,(R (R Z7071 u16 16) u80 80),Z2335,Z2335⟩,(R u57 Z3111 57)⟩,⟨⟨Z702,Z4384,Z702,Z702⟩,⟨Z1549,Z5441,Z1549,Z1549⟩,⟨Z2537,(R (R Z7442 u16 16) u80 80),Z2537,Z2537⟩,Z3267⟩,⟨⟨(R u18 Z1001 18),Z4668,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1787,Z5710,Z1787,Z1787⟩,⟨Z2681,Z7738,Z2681,Z2681⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1081 85),Z4969,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1854,(R Z5770 u120 120),Z1854,Z1854⟩,⟨(R u101 Z2738 101),Z7787,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3825,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1238,Z5115,Z1238,Z1238⟩,⟨(R Z2138 u44 44),(R (R Z6925 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z557 91),Z4204,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R Z5308 u120 120),Z1501,Z1501⟩,⟨Z2377,(R (R Z7199 u16 16) u80 80),Z2377,Z2377⟩,Z3181⟩,⟨⟨Z761,Z4476,Z761,Z761⟩,⟨(R u91 Z1592 91),Z5480,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u82 82),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1114 18),Z5056,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1896 101),Z5796,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2786,(R (R Z7832 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z385 72),Z3863,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u27 Z1363 27),(R Z5144 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,Z6979,Z2170,Z2170⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4264,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1517,Z5371,Z1517,Z1517⟩,⟨Z2416,(R (R Z7297 u16 16) u80 80),Z2416,Z2416⟩,Z3202⟩,⟨⟨(R u18 Z887 18),Z4552,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1647,Z5508,Z1647,Z1647⟩,⟨(R Z2642 u123 123),Z7633,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1174 u21 21),Z5079,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1970 37),(R Z5870 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2824⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,⟨(R u27 Z1396 27),Z5173,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z7027,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R Z670 u69 69),Z4332,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1537,(R Z5408 u120 120),Z1537,Z1537⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R Z7425 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3245⟩,⟨⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1735 u38 38),Z5599,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,Z7682,Z2660,Z2660⟩,Z3380⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3762,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1205,(R Z5098 u120 120),Z1205,Z1205⟩,⟨(R u104 Z2048 104),(R (R Z6822 u44 44) u108 108),(R u104 Z2048 104),(R u104 Z2048 104)⟩,Z2863⟩,⟨⟨Z504,Z4140,Z504,Z504⟩,⟨(R u91 Z1428 91),Z5192,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,(R (R Z7076 u16 16) u80 80),Z2348,Z2348⟩,(R u121 Z3136 121)⟩,⟨⟨Z706,(R Z4408 u120 120),Z706,Z706⟩,⟨(R u27 Z1554 27),(R Z5450 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u18 Z2554 18),(R (R Z7448 u16 16) u80 80),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3271⟩,⟨⟨Z1014,Z4684,Z1014,Z1014⟩,⟨Z1811,Z5714,Z1811,Z1811⟩,⟨Z2693,(R (R Z7751 u44 44) u108 108),Z2693,Z2693⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5008 u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 Z1863 104),Z5774,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7819 u44 44) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R Z1249 u120 120),Z5128,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2150,(R (R Z6937 u16 16) u80 80),Z2150,Z2150⟩,(R u121 Z2942 121)⟩,⟨⟨Z567,Z4220,Z567,Z567⟩,⟨Z1505,Z5318,Z1505,Z1505⟩,⟨Z2381,Z7238,Z2381,Z2381⟩,Z3186⟩,⟨⟨Z768,Z4504,Z768,Z768⟩,⟨Z1606,Z5491,Z1606,Z1606⟩,⟨Z2600,(R (R Z7476 u16 16) u80 80),Z2600,Z2600⟩,Z3302⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3619,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u85 Z1125 85),Z5065,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5841,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2800 u120 120),Z7849,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3873,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u27 Z1372 27),Z5151,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2211,(R (R Z6994 u44 44) u108 108),Z2211,Z2211⟩,(R u121 Z2976 121)⟩,⟨⟨Z621,Z4280,Z621,Z621⟩,⟨Z1524,Z5377,Z1524,Z1524⟩,⟨Z2424,(R (R Z7303 u16 16) u80 80),Z2424,Z2424⟩,Z3206⟩,⟨⟨(R u18 Z896 18),Z4568,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1656 u80 80),Z5545,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2648,(R (R Z7645 u44 44) u108 108),Z2648,Z2648⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R Z5084 u120 120),Z1181,Z1181⟩,⟨(R u37 Z1974 37),Z6725,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2843⟩,⟨⟨Z475,Z4080,Z475,Z475⟩,⟨(R u27 Z1400 27),Z5177,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z7033,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3096⟩,⟨⟨Z678,Z4348,Z678,Z678⟩,⟨Z1541,(R Z5414 u120 120),Z1541,Z1541⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7431 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u91 Z973 91),Z4632,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1755,(R Z5634 u120 120),Z1755,Z1755⟩,⟨Z2664,Z7696,Z2664,Z2664⟩,Z3388⟩⟩,⟨⟨⟨Z176,Z3784,Z176,Z176⟩,⟨Z1212,Z5103,Z1212,Z1212⟩,⟨(R (R u104 Z2058 104) u120 120),(R (R Z6849 u44 44) u108 108),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,Z2870⟩,⟨⟨Z508,Z4156,Z508,Z508⟩,⟨Z1447,(R Z5204 u120 120),Z1447,Z1447⟩,⟨(R Z2354 u38 38),(R (R Z7152 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z716,Z4424,Z716,Z716⟩,⟨(R u27 Z1564 27),Z5454,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u18 Z2560 18),(R (R Z7452 u16 16) u80 80),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3275⟩,⟨⟨Z1035,Z4700,Z1035,Z1035⟩,⟨Z1815,Z5735,Z1815,Z1815⟩,⟨(R Z2698 u120 120),Z7757,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1106 18),(R Z5038 u120 120),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1885 37),(R Z5779 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2766,(R (R Z7823 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z326,Z3840,Z326,Z326⟩,⟨Z1345,(R Z5134 u120 120),Z1345,Z1345⟩,⟨Z2162,(R (R Z6942 u16 16) u80 80),Z2162,Z2162⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z589 u44 44),Z4236,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1509,Z5326,Z1509,Z1509⟩,⟨Z2392,(R (R Z7272 u44 44) u108 108),Z2392,Z2392⟩,Z3193⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1628,Z5496,Z1628,Z1628⟩,⟨Z2621,(R (R Z7480 u16 16) u80 80),Z2621,Z2621⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1136,Z5071,Z1136,Z1136⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5850,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,Z2804⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1380 91),Z5156,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7016 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2980 121)⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨Z1529,Z5381,Z1529,Z1529⟩,⟨Z2431,(R (R Z7355 u44 44) u108 108),Z2431,Z2431⟩,Z3210⟩,⟨⟨(R u18 Z905 18),Z4584,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5550,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2652,(R (R Z7667 u44 44) u108 108),Z2652,Z2652⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1188 85),Z5088,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6781 u16 16) u80 80),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z2852⟩,⟨⟨Z484,Z4100,Z484,Z484⟩,⟨(R u27 Z1404 27),Z5182,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),Z7042,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z688,Z4368,Z688,Z688⟩,⟨Z1545,Z5421,Z1545,Z1545⟩,⟨(R u121 Z2519 121),(R (R Z7438 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u91 Z982 91),Z4648,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,(R Z5668 u120 120),Z1762,Z1762⟩,⟨Z2670,(R (R Z7715 u44 44) u108 108),Z2670,Z2670⟩,Z3434⟩⟩,⟨⟨⟨Z187,Z3799,Z187,Z187⟩,⟨(R Z1222 u8 8),Z5107,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2100 121),(R (R Z6866 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2880 u40 40)⟩,⟨⟨(R u27 Z518 27),(R Z4176 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1475 85),Z5219,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2362,(R (R Z7173 u16 16) u80 80),Z2362,Z2362⟩,Z3155⟩,⟨⟨(R Z720 u80 80),Z4444,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1571 27),(R Z5469 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,(R (R Z7457 u16 16) u80 80),Z2573,Z2573⟩,Z3279⟩,⟨⟨(R Z1039 u82 82),(R Z4716 u120 120),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1822,(R Z5743 u120 120),Z1822,Z1822⟩,⟨(R u37 Z2706 37),Z7768,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1072 85),Z4905,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1848,Z5751,Z1848,Z1848⟩,⟨(R u101 Z2732 101),(R (R Z7780 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z1232,Z5112,Z1232,Z1232⟩,⟨Z2122,(R (R Z6910 u44 44) u108 108),Z2122,Z2122⟩,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z550 91),Z4188,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1493 85),Z5276,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2369,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z2369,Z2369⟩,Z3174⟩,⟨⟨Z739,Z4464,Z739,Z739⟩,⟨(R u91 Z1586 91),Z5475,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2588,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z2588,Z2588⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R Z5053 u120 120),Z1111,Z1111⟩,⟨(R u101 Z1892 101),Z5786,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2778 u38 38),(R (R Z7828 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z352 u69 69),Z3860,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1356 u89 89),Z5139,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2167 u108 108),(R (R Z6975 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z612 u80 80),Z4255,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1514,Z5367,Z1514,Z1514⟩,⟨Z2411,Z7279,Z2411,Z2411⟩,Z3198⟩,⟨⟨(R u65 Z872 65),(R Z4540 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1634,(R Z5505 u120 120),Z1634,Z1634⟩,⟨Z2632,(R (R Z7486 u16 16) u80 80),Z2632,Z2632⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5076,Z1158,Z1158⟩,⟨(R u101 Z1940 101),(R Z5857 u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2813⟩,⟨⟨(R u65 Z450 65),Z3884,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5165,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2285 37),(R (R Z7021 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R Z666 u69 69),Z4316,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1534,Z5403,Z1534,Z1534⟩,⟨Z2438,(R (R Z7380 u44 44) u108 108),Z2438,Z2438⟩,(R Z3234 u59 59)⟩,⟨⟨(R u27 Z941 27),Z4604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨Z2657,(R (R Z7672 u44 44) u108 108),Z2657,Z2657⟩,Z3375⟩⟩,⟨⟨⟨Z161,Z3750,Z161,Z161⟩,⟨Z1201,Z5093,Z1201,Z1201⟩,⟨(R u101 Z1999 101),(R (R Z6787 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2857 u120 120)⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,⟨(R u91 Z1425 91),(R Z5189 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R (R Z7072 u16 16) u80 80),Z2341,Z2341⟩,(R u57 Z3112 57)⟩,⟨⟨Z703,Z4388,Z703,Z703⟩,⟨Z1550,Z5443,Z1550,Z1550⟩,⟨Z2541,(R (R Z7444 u16 16) u80 80),Z2541,Z2541⟩,Z3268⟩,⟨⟨(R u18 Z1002 18),Z4672,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨Z2682,(R (R Z7748 u44 44) u108 108),Z2682,Z2682⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1083 85),Z4980,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 Z1856 104),Z5771,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u101 Z2740 101),Z7792,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3827,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u72 Z1239 72),Z5116,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2140 u44 44),(R (R Z6934 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z558 91),Z4208,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,Z5312,Z1502,Z1502⟩,⟨Z2378,(R (R Z7200 u16 16) u80 80),Z2378,Z2378⟩,Z3182⟩,⟨⟨Z764,Z4480,Z764,Z764⟩,⟨(R u91 Z1596 91),(R Z5484 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u82 82),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,Z5057,Z1115,Z1115⟩,⟨(R u101 Z1898 101),Z5805,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2788,Z7841,Z2788,Z2788⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3864,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1364 27),Z5145,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6981,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4268,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1518,Z5372,Z1518,Z1518⟩,⟨Z2418,(R (R Z7298 u16 16) u80 80),Z2418,Z2418⟩,Z3203⟩,⟨⟨(R u18 Z890 18),Z4556,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R Z1653 u80 80),Z5511,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2644 u123 123),(R (R Z7636 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3661,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1175 85),Z5081,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1971 37),(R Z5871 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2828⟩,⟨⟨Z463,Z4064,Z463,Z463⟩,⟨(R u27 Z1397 27),(R Z5174 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z7028,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨Z1538,Z5409,Z1538,Z1538⟩,⟨(R u104 Z2463 104),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3246⟩,⟨⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z5606,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2661,Z7683,Z2661,Z2661⟩,Z3382⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3763,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1206,Z5099,Z1206,Z1206⟩,⟨(R u104 (R u72 Z2050 72) 104),(R (R Z6832 u44 44) u108 108),(R u104 (R u72 Z2050 72) 104),(R u104 (R u72 Z2050 72) 104)⟩,Z2864⟩,⟨⟨Z505,Z4144,Z505,Z505⟩,⟨(R u91 Z1429 91),Z5193,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),(R (R Z7078 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z707,Z4412,Z707,Z707⟩,⟨(R u27 Z1558 27),Z5451,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u18 Z2557 18),(R (R Z7449 u16 16) u80 80),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3272⟩,⟨⟨Z1022,Z4688,Z1022,Z1022⟩,⟨Z1812,Z5715,Z1812,Z1812⟩,⟨(R Z2694 u120 120),(R (R Z7752 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5010,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1868 u108 108),(R Z5775 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2753,(R (R Z7820 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z322 u8 8),Z3833,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨Z2152,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z2152,Z2152⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z579,Z4224,Z579,Z579⟩,⟨Z1506,Z5321,Z1506,Z1506⟩,⟨Z2382,(R (R Z7250 u44 44) u108 108),Z2382,Z2382⟩,Z3187⟩,⟨⟨Z770,Z4508,Z770,Z770⟩,⟨Z1608,Z5493,Z1608,Z1608⟩,⟨Z2606,(R (R Z7477 u16 16) u80 80),Z2606,Z2606⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1129 85),Z5066,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z5847 u120 120),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R Z2801 u120 120)⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3874,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u27 Z1374 27),(R Z5153 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2214,Z6995,Z2214,Z2214⟩,(R u121 Z2977 121)⟩,⟨⟨Z640,Z4284,Z640,Z640⟩,⟨Z1526,(R Z5378 u120 120),Z1526,Z1526⟩,⟨Z2427,(R (R Z7304 u16 16) u80 80),Z2427,Z2427⟩,Z3207⟩,⟨⟨(R u18 Z898 18),Z4572,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1657 u80 80),(R Z5547 u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2649,Z7650,Z2649,Z2649⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z5085,Z1183,Z1183⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6733 u16 16) u80 80),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z2845⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,⟨(R u27 Z1401 27),(R Z5179 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z7035,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z679,(R Z4356 u120 120),Z679,Z679⟩,⟨Z1542,Z5415,Z1542,Z1542⟩,⟨Z2488,(R (R Z7434 u16 16) u80 80),Z2488,Z2488⟩,(R Z3259 u123 123)⟩,⟨⟨(R u91 Z977 91),(R Z4636 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,(R Z5648 u120 120),Z1759,Z1759⟩,⟨Z2665,(R (R Z7698 u44 44) u108 108),Z2665,Z2665⟩,Z3390⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3786,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1214,Z5104,Z1214,Z1214⟩,⟨(R u57 Z2067 57),(R (R Z6863 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2872⟩,⟨⟨Z509,Z4160,Z509,Z509⟩,⟨(R (R Z1469 u21 21) u25 25),Z5213,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2356,(R (R Z7153 u44 44) u108 108),Z2356,Z2356⟩,(R u121 Z3144 121)⟩,⟨⟨Z717,Z4428,Z717,Z717⟩,⟨(R u27 Z1565 27),(R Z5460 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2562,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2562,Z2562⟩,Z3276⟩,⟨⟨(R Z1036 u82 82),Z4704,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1817,Z5736,Z1817,Z1817⟩,⟨(R Z2699 u120 120),Z7763,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1107 18),Z5039,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5780,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2768,(R (R Z7824 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z331 72),Z3841,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1349,Z5135,Z1349,Z1349⟩,⟨Z2163,(R (R Z6943 u16 16) u80 80),Z2163,Z2163⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4240 u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1510,Z5330,Z1510,Z1510⟩,⟨Z2395,(R (R Z7273 u44 44) u108 108),Z2395,Z2395⟩,Z3194⟩,⟨⟨(R Z774 u80 80),Z4524,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1629 u16 16),Z5497,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2623,(R (R Z7481 u16 16) u80 80),Z2623,Z2623⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨(R u101 Z1936 101),Z5851,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2805 u120 120)⟩,⟨⟨(R u1 Z411 1),Z3880,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1381 91),Z5158,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7017 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨Z648,(R Z4300 u120 120),Z648,Z648⟩,⟨Z1530,(R Z5399 u120 120),Z1530,Z1530⟩,⟨Z2432,(R (R Z7363 u44 44) u108 108),Z2432,Z2432⟩,Z3211⟩,⟨⟨(R u18 Z906 18),Z4588,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5568 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2653,(R (R Z7668 u44 44) u108 108),Z2653,Z2653⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3743,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1189 85),Z5089,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1995 101),(R (R Z6782 u16 16) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2853 u120 120)⟩,⟨⟨Z485,(R Z4108 u120 120),Z485,Z485⟩,⟨(R u91 Z1421 91),(R Z5183 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R (R Z7053 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z689,Z4372,Z689,Z689⟩,⟨Z1546,Z5428,Z1546,Z1546⟩,⟨(R u121 Z2523 121),(R (R Z7439 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3264⟩,⟨⟨Z985,Z4652,Z985,Z985⟩,⟨Z1763,Z5671,Z1763,Z1763⟩,⟨Z2675,(R (R Z7717 u44 44) u108 108),Z2675,Z2675⟩,Z3436⟩⟩,⟨⟨⟨Z191,Z3810,Z191,Z191⟩,⟨(R Z1224 u8 8),Z5108,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2102 121),Z6870,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2881⟩,⟨⟨(R u27 Z522 27),Z4177,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1481 85),Z5229,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2365,Z7178,Z2365,Z2365⟩,Z3158⟩,⟨⟨(R Z721 u80 80),Z4448,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1572 27),Z5470,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,(R (R Z7458 u16 16) u80 80),Z2578,Z2578⟩,Z3280⟩,⟨⟨Z1040,(R Z4720 u120 120),Z1040,Z1040⟩,⟨Z1828,(R Z5747 u120 120),Z1828,Z1828⟩,⟨(R u37 Z2708 37),(R (R Z7776 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27889 ok27889)
