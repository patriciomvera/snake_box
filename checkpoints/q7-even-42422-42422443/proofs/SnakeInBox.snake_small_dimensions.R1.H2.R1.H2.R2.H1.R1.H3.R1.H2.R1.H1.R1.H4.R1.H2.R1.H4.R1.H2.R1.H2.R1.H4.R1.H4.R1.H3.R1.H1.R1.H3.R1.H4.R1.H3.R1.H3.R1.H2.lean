import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s30633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 1144052856904466556) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012103) (lf 8486511190180933402696) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 999877188910776334) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 221195) (lf 3293535) (lf 221195) (lf 221195)) (node (lf 12684992677) (lf 9150539910550412492830) (lf 12684992677) (lf 12684992677)) (node (lf 51132995624981) (lf 891811141905858572) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753462198504) (lf 8191345248612301635616) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14429642887) (lf 963877532842246168) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 9298185926231953539112) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 16577511494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8707854103567829532742) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18144022454287) (lf 954870335466537012) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091053) (lf 8265096203806836424750) (lf 16980091053) (lf 16980091053)) (node (lf 15101304993) (lf 8559928838321111941132) (lf 15101304993) (lf 15101304993)) (lf 70927023841401))) (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 8412490000317058220056) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 8412724220483030745172) (lf 1794255) (lf 1794255)) (node (lf 1941739) (lf 108861583835156) (lf 1941739) (lf 1941739))) (node (node (lf 122893) (lf 3309929) (lf 122893) (lf 122893)) (node (lf 16040583343) (lf 7084333443002902364200) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1044933529370951694) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 140748495257636) (lf 2056403) (lf 2056403))) (node (node (lf 88520954912905) (lf 1035935127282958366) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 8412553061706957799468) (lf 8120639513) (lf 8120639513)) (node (lf 16980353237) (lf 990900781685899334) (lf 16980353237) (lf 16980353237)) (lf 16846119099)) (node (node (lf 8191075032088930599054) (lf 1144021520219095098) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 7896161325630509187124) (lf 12819325103) (lf 12819325103)) (node (lf 13134568226422340206628) (lf 8707709956493916209164) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 17249067257))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 7896107267041817853976) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 9298194964217533874272) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639725) (lf 120956614574106) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (node (lf 434227) (lf 7379562412976084877352) (lf 434227) (lf 434227)) (node (lf 66526963769431) (lf 1062947928685772826) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 990895278289256508) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698143899) (lf 1116999921246863400) (lf 14698143899) (lf 14698143899)) (node (lf 12819341499) (lf 9371846803936382615596) (lf 12819341499) (lf 12819341499)) (node (lf 123710025162911) (lf 1112519965682810988) (lf 123710025162911) (lf 123710025162911)) (lf 139105067049149)) (node (node (lf 15100813471) (lf 1117002671837872200) (lf 15100813471) (lf 15100813471)) (node (lf 141300197728417) (lf 9371846814931498893376) (lf 141300197728417) (lf 141300197728417)) (node (lf 61029942616135) (lf 8707863078881247084556) (lf 61029942616135) (lf 61029942616135)) (lf 3383707))) (node (node (node (lf 4899282953) (lf 3490133) (lf 4899282953) (lf 4899282953)) (node (lf 102266259734690) (lf 8412724187497681911832) (lf 102266259734690) (lf 102266259734690)) (node (lf 1843407) (lf 16577003528) (lf 1843407) (lf 1843407)) (node (lf 16040943791) (lf 10738139168) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759972) (lf 8412670153098246389800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 12013830180) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2040055) (lf 127558113624156) (lf 2040055) (lf 2040055))) (node (node (lf 12684894357) (lf 878300895061114926) (lf 12684894357) (lf 12684894357)) (node (lf 106115557187765) (lf 9371972904725949218860) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329689) (lf 8117306057544056471560) (lf 70925010329689) (lf 70925010329689)) (lf 2089087)) (node (node (lf 55528357437477) (lf 1144031961552699403) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848834) (lf 9371972915721065496640) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500755017) (lf 6936714440123032567822) (lf 66527500755017) (lf 66527500755017)) (lf 3227925)))) (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 6346436649659320827928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556839325832) (lf 9150611991234194735176) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899593) (lf 1152999578523074574) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112161729912964) (lf 3440993) (lf 112161729912964) (lf 112161729912964)) (node (lf 15906349229) (lf 7084324435803647606824) (lf 15906349229) (lf 15906349229)) (node (lf 102762974726248130400632852) (lf 1062947927746248716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 9445723845626832846880) (lf 811091) (lf 811091))) (node (node (lf 48930482233365) (lf 1116999920173121560) (lf 48930482233365) (lf 48930482233365)) (node (lf 2023575) (lf 9298275998224501112872) (lf 2023575) (lf 2023575)) (node (lf 12839366271999406669900) (lf 16577691740) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 8523849851) (lf 1071977664975962200) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615247) (lf 1035935128759353396) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 8486529190285791756334) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 6936696424625011425292) (lf 15504023779) (lf 15504023779)) (lf 70927023808577))) (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419399) (lf 9150395792063801491480) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 9371954912317672259668) (lf 1925339) (lf 1925339)) (node (lf 2056427) (lf 127553281785876) (lf 2056427) (lf 2056427))) (node (node (lf 270349) (lf 3244397) (lf 270349) (lf 270349)) (node (lf 1071961176664227982) (lf 9297942731852075089960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631447) (lf 806234503185203220) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1071946878650351652) (lf 1728691) (lf 1728691))) (node (node (lf 6789122479188201341064) (lf 774711499381112872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 7896071249239915102252) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 120958292295768) (lf 69825498701911) (lf 69825498701911)) (lf 70926889558125)) (node (node (lf 1318945) (lf 1008913531800387648) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9298122882434240004148) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 122055186694156) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751841))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 9371846792941266337816) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989263) (lf 9372081019704308629600) (lf 6375989263) (lf 6375989263)) (node (lf 16980484269) (lf 130852219371546) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182981059645083369476) (lf 3424633) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466531) (lf 8486367057400671240232) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 12013797408) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 122059079008326) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952621714) (lf 878300894926897196) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 9371900847131911159852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976598687) (lf 76974940848136) (lf 122609976598687) (lf 122609976598687)) (lf 141304224653533)) (node (node (lf 12953329817) (lf 1008922877850550356) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620231151776) (lf 9150539929242110165056) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407277777063) (lf 8781316789903305113614) (lf 131407277777063) (lf 131407277777063)) (lf 3178765))) (node (node (node (lf 92919001325701) (lf 3227993) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124066) (lf 9298275989428408090648) (lf 128655344124066) (lf 128655344124066)) (node (lf 1843401) (lf 999897532694511624) (lf 1843401) (lf 1843401)) (node (lf 17114718383) (lf 129753110380576) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 3309953) (lf 1237015) (lf 1237015)) (node (lf 466967) (lf 9371900844932887904296) (lf 466967) (lf 466967)) (node (lf 6376104027) (lf 1062947929356861476) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 127558247841886) (lf 2039929) (lf 2039929))) (node (node (lf 14832607393) (lf 963877534318641198) (lf 14832607393) (lf 14832607393)) (node (lf 139100906021045) (lf 9372080991117006307372) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555800609) (lf 9127526408) (lf 53332555800609) (lf 53332555800609)) (lf 115457138711704186634747966)) (node (node (lf 88255274414894044227608610) (lf 1117015865977405536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023060679) (lf 9372062987713613070400) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 103363622961166) (lf 66527500738601) (lf 66527500738601)) (lf 3375385)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 8264898033328603856920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876611) (lf 9298276015816687157320) (lf 876611) (lf 876611)) (node (lf 15638012073) (lf 8707908115977032499214) (lf 15638012073) (lf 15638012073))) (node (node (lf 96217938911367) (lf 3391845) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 8264916056523206393896) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 806232303759261710) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007267) (lf 8707709969688055742500) (lf 2007267) (lf 2007267))) (node (node (lf 84628054144109948558278664) (lf 878296495940796446) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825639465) (lf 8486285994806401679404) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 16577790056) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114833147) (lf 1062977062656868440) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282383) (lf 878307492936286266) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 7822257255745224917044) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 8117288045344570212364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889394241))) (node (node (node (lf 1409392645) (lf 3440955) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 7379562404179991855128) (lf 1384489) (lf 1384489)) (node (lf 6241755149) (lf 8412724221582542372950) (lf 6241755149) (lf 6241755149)) (node (lf 68726792429613) (lf 990873288056700948) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (node (lf 4362461225) (lf 8264952085320225423400) (lf 4362461225) (lf 4362461225)) (node (lf 1108003719927611542) (lf 1062947928283119636) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 12617187388) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278472) (lf 878304193193394216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 9150449846254446313516) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 999920075568562268) (lf 69825364418591) (lf 69825364418591)) (lf 68726792364093)) (node (node (lf 53330676293663) (lf 1135012667535654923) (lf 53330676293663) (lf 53330676293663)) (node (lf 8657575997) (lf 9371846811632964010042) (lf 8657575997) (lf 8657575997)) (node (lf 134706081079461) (lf 140746884644876) (lf 134706081079461) (lf 134706081079461)) (lf 17249018081))) (node (node (node (lf 10134610055) (lf 3195211) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 8486457120597125791768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1958095) (lf 9372081023002843512934) (lf 1958095) (lf 1958095)) (node (lf 69826438291503) (lf 1044919782925336602) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925139) (lf 3539321) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 7822320299542938452008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865737) (lf 135800424169504) (lf 66526426865737) (lf 66526426865737)) (node (lf 16443547861) (lf 140750776959046) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832378011) (lf 954870334929666092) (lf 14832378011) (lf 14832378011)) (node (lf 68723839311931) (lf 8412724198492798189612) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 84671522357256) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104664395965)) (node (node (lf 1008911880453079192) (lf 1135023667417153620) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 8486466149786613104704) (lf 581699) (lf 581699)) (node (lf 9076870068535266394278) (lf 6936696425724523053070) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293453))) (node (node (node (lf 756688309476966532) (lf 3244381) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315234853) (lf 9371702681051725103134) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 1071955126732570632) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 8117459193125526880288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893331) (lf 878294296514854936) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 9298122875837170237480) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 12617932860) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950812216) (lf 129757942218856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832607373) (lf 1035935128356700206) (lf 14832607373) (lf 14832607373)) (node (lf 106115557138605) (lf 7084387489496965791790) (lf 106115557138605) (lf 106115557138605)) (node (lf 12987084341976450662432) (lf 129751499767816) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 141304358756543)) (node (node (lf 125905424130211) (lf 1117018065000661092) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466154191170060422) (lf 8412670170690432434248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757367775272) (lf 108861181181966) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 7084324427007554584600) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 8412679184486756958292) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 87970862596116) (lf 7449976939) (lf 7449976939))) (node (node (lf 113261375897743) (lf 3408231) (lf 113261375897743) (lf 113261375897743)) (node (lf 7449468943) (lf 9297933724652820332584) (lf 7449468943) (lf 7449468943)) (node (lf 134154714497172) (lf 12013649934) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023651) (lf 122056797306916) (lf 2023651) (lf 2023651))) (node (node (lf 84628054252200188107194376) (lf 878307491057238046) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362543129) (lf 9150395803058917769260) (lf 4362543129) (lf 4362543129)) (node (lf 16980353243) (lf 16577839214) (lf 16980353243) (lf 16980353243)) (lf 17114816747)) (node (node (lf 105014032031887) (lf 1026927929907249210) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 9298023803242437673012) (lf 12953575611) (lf 12953575611)) (node (lf 64328745951333) (lf 6936714439023520940044) (lf 64328745951333) (lf 64328745951333)) (lf 14167680481138641207360))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 9150449835259330035736) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679501) (lf 9371981935014948159574) (lf 1679501) (lf 1679501)) (node (lf 13429788191944442740780) (lf 90170288537626) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 368681) (lf 9371756729744811786280) (lf 368681) (lf 368681)) (node (lf 48934106603593) (lf 806234503587856410) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566549) (lf 129754989428796) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738740763) (lf 963877533915988008) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 7896107278036934131756) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 1071978769118249054) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224768221)) (node (node (lf 6510092321) (lf 963880284506996808) (lf 6510092321) (lf 6510092321)) (node (lf 106115691421857) (lf 8265042170506912530496) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099005867797004452) (lf 8191345237617185357836) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 15772016813) (lf 8265105198911463276568) (lf 15772016813) (lf 15772016813)) (node (lf 13893165199) (lf 806232303356608520) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538181550126) (lf 103364830920736) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12147957909) (lf 3416479) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 9298059825442386935848) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287234073) (lf 1062947929088426016) (lf 53332287234073) (lf 53332287234073)) (node (lf 991351) (lf 15838576728) (lf 991351) (lf 991351))) (node (node (lf 12684845197) (lf 1035935128222482476) (lf 12684845197) (lf 12684845197)) (node (lf 35738221977645) (lf 9371954890327439704108) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 7305631303900850290696) (lf 1843297) (lf 1843297)) (lf 9445872513900345000124)) (node (node (lf 1859747) (lf 1026938375871692886) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8117288046444081840142) (lf 1908841) (lf 1908841)) (lf 3326223))) (node (node (node (lf 900812294652502150) (lf 3162463) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538124849165) (lf 9371846796239801221150) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 1112477078286237708) (lf 14430134419) (lf 14430134419)) (node (lf 2105583) (lf 1044923081460219936) (lf 2105583) (lf 2105583))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 9298167911833444024360) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 1112510066856788028) (lf 16846151899) (lf 16846151899)) (node (lf 136905641238713) (lf 140753327095916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282853200012) (lf 1144021519413788718) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16980123837) (lf 9298023799943902789678) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 8707863076682223829000) (lf 17248821471) (lf 17248821471)) (lf 9445881521099733975230)) (node (node (lf 99517413531813) (lf 1135033563021803622) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 8265105225299742343240) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659625) (lf 127552879132686) (lf 128108608659625) (lf 128108608659625)) (lf 3277083))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 7822131139562495524888) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 9150593976835685220424) (lf 13490512009) (lf 13490512009)) (node (lf 16712016101) (lf 1044913185855569934) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 8412679154799943008286) (lf 11611185293) (lf 11611185293)) (node (lf 51133264076821) (lf 98415686647820) (lf 51133264076821) (lf 51133264076821)) (node (lf 958563) (lf 8560280130087163756576) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 9150620980841263448104) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 1466456) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 999920069864292440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165851) (lf 963877534721294388) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697964) (lf 8412670156396781273134) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821409) (lf 81373255860236) (lf 17248821409) (lf 17248821409)) (lf 70927023841377))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 9150359763266782461976) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 8486511196778003169364) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 9932832788) (lf 16846282987) (lf 16846282987))) (node (node (lf 122889) (lf 3342697) (lf 122889) (lf 122889)) (node (lf 16040452239) (lf 8412499016312405999656) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151126) (lf 1062947927880466446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 891802892078989348) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349909) (lf 1116999920575774750) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 9297996777246626889772) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 1112510067527876678) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9372081034554964132026)) (node (node (lf 8191210140627843104918) (lf 900827140743299136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 8265096207105371308084) (lf 12819325087) (lf 12819325087)) (node (lf 13134604255219359170596) (lf 108861046964236) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304358969537))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 8265042148516679974936) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 9371981940512506298464) (lf 7449731143) (lf 7449731143)) (node (lf 16980484325) (lf 122056126218266) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 3252619) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 483379) (lf 7822284270745919422504) (lf 483379) (lf 483379)) (node (lf 53332287348761) (lf 806234503990509600) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980582645) (lf 1044938474623008828) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 1135014319756378152) (lf 14698373275) (lf 14698373275)) (node (lf 12685107355) (lf 7896161321232462676012) (lf 12685107355) (lf 12685107355)) (node (lf 140202833862815) (lf 1153051258992459884) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719085)) (node (node (lf 106113677910169) (lf 1135017070347386952) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 8265096213702441074752) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 9445732841830971326476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178761))) (node (node (node (lf 79791760605869319544422404) (lf 3539285) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128654538801314) (lf 9150593950447406153752) (lf 128654538801314) (lf 128654538801314)) (node (lf 15101173961) (lf 891811141637423112) (lf 15101173961) (lf 15101173961)) (node (lf 17114718439) (lf 120957017227296) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295670933) (lf 3408255) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 8486457129393218813992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584173080) (lf 16577232932) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2089207) (lf 129757136912476) (lf 2089207) (lf 2089207))) (node (node (lf 14832378005) (lf 878304193596047406) (lf 14832378005) (lf 14832378005)) (node (lf 106115557187757) (lf 9150620983040286703660) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690018337) (lf 103363220307976) (lf 53332690018337) (lf 53332690018337)) (lf 70927023825007)) (node (node (lf 55528894308389) (lf 1144031966183538774) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 9298194946625347829824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 90169483231246) (lf 66527500754985) (lf 66527500754985)) (lf 3277077)))) (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 7084306412609045069848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876621) (lf 9371972920119112007752) (lf 876621) (lf 876621)) (node (lf 136904835899561) (lf 8191345238716696985614) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 7379472340983537303592) (lf 15906218125) (lf 15906218125)) (node (lf 12544308436063486623764) (lf 1071955127001006092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 111830139851395718072385586) (lf 8560289137286418513952) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48929945329673) (lf 1135014318682636312) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361316282518) (lf 9372062974519473537064) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861196) (lf 14899634270) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8389615707) (lf 1153042459476590680) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606352326811) (lf 1116999922052169780) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 9150620984139798331438) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 87970325725196) (lf 15772459235) (lf 15772459235)) (lf 70927023611969))) (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 9297969744653746339864) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 8486529211176512684116) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613))) (node (node (lf 270345) (lf 3260781) (lf 270345) (lf 270345)) (node (lf 3154485289) (lf 6862999535715749363752) (lf 3154485289) (lf 3154485289)) (node (lf 122609976533143) (lf 1112492471986126868) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 9445732855025110859812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 720660063086346376) (lf 878296496611885096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526441) (lf 8265006130714777223212) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 135804584968280) (lf 53332690001951) (lf 53332690001951)) (lf 70926889492573)) (node (node (lf 35736342749209) (lf 1026927930309902400) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 9298185932829023305780) (lf 17114325151) (lf 17114325151)) (node (lf 134706081112293) (lf 127552744914956) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751809))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 7896161310237346398232) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731087) (lf 9150621013826612281444) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 140747824168986) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645284720644) (lf 3449251) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1466515) (lf 9150449844055423057960) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 16577200160) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549861) (lf 127556637229126) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797013) (lf 878304193461829676) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 8412679162496524402732) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 8117197971152999383048) (lf 140202699579551) (lf 140202699579551)) (lf 141304224522429)) (node (node (lf 15100813465) (lf 1026937276360065108) (lf 15100813465) (lf 15100813465)) (node (lf 1153027620231119008) (lf 9298113881832055013440) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608413863) (lf 84671925010446) (lf 128108608413863) (lf 128108608413863)) (lf 3195149))) (node (node (node (lf 110511187370117) (lf 3277145) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 9372062965723380514840) (lf 1417261) (lf 1417261)) (node (lf 123159128408264) (lf 1044933528968298504) (lf 123159128408264) (lf 123159128408264)) (node (lf 131407411994799) (lf 130852622024736) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2080579607) (lf 107214463729675) (lf 2080579607) (lf 2080579607)) (node (lf 516119) (lf 8265105207707556298792) (lf 516119) (lf 516119)) (node (lf 6241869851) (lf 1071955128611618852) (lf 6241869851) (lf 6241869851)) (node (lf 70926621024345) (lf 129757271130206) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12684796045) (lf 1008901980485607470) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 7084360467899201519662) (lf 12685107373) (lf 12685107373)) (node (lf 70925010313249) (lf 120955406614536) (lf 70925010313249) (lf 70925010313249)) (lf 115457138711704186634616894)) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 9372081002112122585152) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731139051561) (lf 846754801177296910) (lf 57731139051561) (lf 57731139051561)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 8412471985918548705304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 9372062992111659581512) (lf 876635) (lf 876635)) (node (lf 136904835670185) (lf 8781713106670514438158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95668115988614) (lf 3457381) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812884109) (lf 8412490009113151242280) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283858) (lf 806234502782550030) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 108862657576996) (lf 2007251) (lf 2007251))) (node (node (lf 84628054252200188107210772) (lf 878297595452440606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 9150368781461153497132) (lf 3825639449) (lf 3825639449)) (node (lf 15101305051) (lf 15839158380) (lf 15101305051) (lf 15101305051)) (node (lf 16980599019) (lf 8560289170271767347292) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326799) (lf 954870335869190202) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 9297996781644673400884) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 8191075021639542636556) (lf 1876069) (lf 1876069)) (lf 70926620958785))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 7822284261949826400280) (lf 2751782921) (lf 2751782921)) (node (lf 7315496973) (lf 9150593984532266614870) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845590572) (lf 6936696432321592819738) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 385065) (lf 8412526037910170271784) (lf 385065) (lf 385065)) (node (lf 1108007568553853078) (lf 1112518860265586708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 120958896275516) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635262088) (lf 878307491728326696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622825) (lf 9298023798844391161900) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 1071977669606621276) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 114852675792889672658419772)) (node (node (lf 4362346521) (lf 1135014321366990912) (lf 4362346521) (lf 4362346521)) (node (lf 70922862567457) (lf 9298185936127558189114) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611234) (lf 8117459182130410602508) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 17249018049))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 9150539907251877609496) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695887) (lf 9372081032898448162936) (lf 1695887) (lf 1695887)) (node (lf 13503584176538450182222) (lf 6936714450018637217824) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14295408787) (lf 3187075) (lf 14295408787) (lf 14295408787)) (node (lf 93091568007182266614972436) (lf 8412616109902717845544) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972287513) (lf 1112511164489383968) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443547829) (lf 14764703832) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094669) (lf 963877534184423468) (lf 10403094669) (lf 10403094669)) (node (lf 33539064504365) (lf 8486511174787770613804) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 693629115311538184) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139104127525053)) (node (node (lf 1351843) (lf 1144030866671910996) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 9150548936441364922432) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 87970459942926) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326221))) (node (node (node (lf 900803497552822404) (lf 3277149) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094009357) (lf 9297969747952281223198) (lf 4094009357) (lf 4094009357)) (node (lf 14698586323) (lf 1153019920025387016) (lf 14698586323) (lf 14698586323)) (node (lf 16040960233) (lf 8191246169420499304480) (lf 16040960233) (lf 16040960233))) (node (node (lf 10671562903) (lf 878296495538143256) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 8412724196293774934056) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 12617441340) (lf 16846135515) (lf 16846135515)) (node (lf 113643491687329514818043960) (lf 130857453863016) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 846764701211852940) (lf 1116999921649516590) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12953559221) (lf 8486340039101441851438) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976316444704) (lf 130851011411976) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 140203773386943)) (node (node (lf 99517413499043) (lf 1135032463510175844) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 9150539933640156676168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757233557544) (lf 9530179598) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 7822194189957278826520) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 9150548947436481200212) (lf 1794253) (lf 1794253)) (node (lf 16040960235) (lf 8191075026037589147668) (lf 16040960235) (lf 16040960235))) (node (node (lf 927837191354310790) (lf 3457383) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 9371720700947792756776) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269653364884) (lf 9530433550) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023635) (lf 127554355527716) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929301) (lf 900827138461597726) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 9297969755648862617644) (lf 8120705081) (lf 8120705081)) (node (lf 15101305045) (lf 17181335680) (lf 15101305045) (lf 15101305045)) (lf 17114816731)) (node (node (lf 122606218076303) (lf 1035935129162006586) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 9371810779537410097204) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 90169349013516) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002361))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 7046766601) (lf 9298023787849274884120) (lf 7046766601) (lf 7046766601)) (node (lf 15906611405) (lf 9150612004428334268512) (lf 15906611405) (lf 15906611405)) (node (lf 15906726117) (lf 103364428267546) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 532525) (lf 7084387486198430908456) (lf 532525) (lf 532525)) (node (lf 66526426882133) (lf 16577151002) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566517) (lf 130854501072956) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404368998033136959498) (lf 1008913530189774888) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11585104751533025091634) (lf 8265042159511796252716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025195735) (lf 1153043562411065438) (lf 123710025195735) (lf 123710025195735)) (lf 141304224768189)) (node (node (lf 10625756967207516225560) (lf 1008916280780783688) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744801) (lf 8412616123096857378880) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260004) (lf 8707854071681992327180) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326211))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 12550791331) (lf 8412679151501408124952) (lf 12550791331) (lf 12550791331)) (node (lf 16040845519) (lf 806234502379896840) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 8117414157129253093408) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295441557) (lf 3441021) (lf 14295441557) (lf 14295441557)) (node (lf 103915996881045) (lf 9371846801737359360040) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769369) (lf 1112518861070893088) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040503) (lf 15972810840) (lf 1040503) (lf 1040503))) (node (node (lf 14832328845) (lf 1116999921515298860) (lf 14832328845) (lf 14832328845)) (node (lf 68723839311925) (lf 8486529189186280128556) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051161) (lf 720650713075810312) (lf 53332690051161) (lf 53332690051161)) (lf 9445872513899808129212)) (node (node (lf 1351717) (lf 1035945575126450262) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 9298167925027583557696) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 8191075022739054264334) (lf 66527500755045) (lf 66527500755045)) (lf 3457297))) (node (node (node (lf 900812294652502148) (lf 3211615) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477723173) (lf 7896161313535881281566) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698569875) (lf 806234502648332300) (lf 14698569875) (lf 14698569875)) (node (lf 1941737) (lf 1062937480238137376) (lf 1941737) (lf 1941737))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 9371954888128416448552) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 1044938479656304700) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 140753461313646) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990895282450497676) (lf 878304193998700596) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685058221) (lf 9371810776238875213870) (lf 12685058221) (lf 12685058221)) (node (lf 15101321377) (lf 5903597691702104670220) (lf 15101321377) (lf 15101321377)) (lf 9445881518900173848766)) (node (node (lf 95119098552453) (lf 1144040762276560998) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 8412679177889687191624) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016103) (lf 129751902421006) (lf 16712016103) (lf 16712016103)) (lf 3293467))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 7895918115857467949080) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147913) (lf 9371954905720602493000) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 1062927584633487374) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797121270128132100) (lf 3342687) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15906218149) (lf 8412724190796216795166) (lf 15906218149) (lf 15906218149)) (node (lf 12544308438262711230546) (lf 1044933529236733964) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 958547) (lf 8707854082677108604960) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 9298194933431208296488) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 2023512) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 1044956066809086040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52229017165839) (lf 1008913530995081268) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 9150539919346505515054) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 84671790792716) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841345))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 9297933715856727310360) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 9150593983432754987092) (lf 1794243) (lf 1794243)) (node (lf 1958123) (lf 120956211920916) (lf 1958123) (lf 1958123))) (node (node (lf 270351) (lf 3178861) (lf 270351) (lf 270351)) (node (lf 131403384938639) (lf 8486285992607378423848) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 1071955127135223822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859795) (lf 8191246171619522560036) (lf 1859795) (lf 1859795))) (node (node (lf 101715094446217) (lf 1135014319085289502) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 7379562415175108132908) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1062958375723958342) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 8191210140627843104910) (lf 954870336271843392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 8486457135990288580660) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777316) (lf 9395961868) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 17249067201))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 9150485864056349065240) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 9298276029010826690656) (lf 5302181903) (lf 5302181903)) (node (lf 15906676909) (lf 127553684439066) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981044251920580612) (lf 3375481) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1482931) (lf 8265006128515753967656) (lf 1482931) (lf 1482931)) (node (lf 66526426882121) (lf 846775146974248992) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 13288276038) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008776339) (lf 1144021519011135528) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845873339) (lf 8265096202707324796972) (lf 16845873339) (lf 16845873339)) (node (lf 122610245099679) (lf 1153052358504087662) (lf 122610245099679) (lf 122610245099679)) (lf 141304224719069)) (node (node (lf 123705863954585) (lf 1144024269602144328) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194305118368) (lf 8412670166292385923136) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108203214755541699262988326) (lf 5903624714399380570126) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211529))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 128655344124076) (lf 9298167903037351002136) (lf 128655344124076) (lf 128655344124076)) (node (lf 1679561) (lf 98415418212360) (lf 1679561) (lf 1679561)) (node (lf 16040911023) (lf 122056528871456) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283269) (lf 3441023) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 9150539916047970631720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297449857048) (lf 891811143516471332) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023655) (lf 130856648556636) (lf 2023655) (lf 2023655))) (node (node (lf 12684894349) (lf 878307492130979886) (lf 12684894349) (lf 12684894349)) (node (lf 12953559227) (lf 9298276000423524368428) (lf 12953559227) (lf 12953559227)) (node (lf 70925010329633) (lf 846751502642413576) (lf 70925010329633) (lf 70925010329633)) (lf 70927023726687)) (node (node (lf 55528894341157) (lf 1026943873429831776) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 9371981922920320254016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 738668410120208398) (lf 57731273269289) (lf 57731273269289)) (lf 3293461)))) (node (node (node (node (lf 286727) (lf 3375401) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 7822176175558769311768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 9150620998433449492552) (lf 876623) (lf 876623)) (node (lf 16712016073) (lf 8560280120191559106574) (lf 16712016073) (lf 16712016073))) (node (node (lf 3154370575) (lf 3514795) (lf 3154370575) (lf 3154370575)) (node (lf 103915460010125) (lf 7822194198753371848744) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308438262711230484) (lf 1153019920293822476) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2023669) (lf 8707863089876363362336) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233353) (lf 1144021517937393688) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515577) (lf 9372080988917983051816) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043788) (lf 16577708126) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8389615675) (lf 1062971565098647640) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357582479) (lf 1135014320561684532) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 9298194936729743179822) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 7305631306099873546252) (lf 15772475619) (lf 15772475619)) (lf 70926889590881))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 7822257240352062128152) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 68726792478821) (lf 130851816718356) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1224996691770441736) (lf 3309933) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 4362461229) (lf 7084360464600666636328) (lf 4362461229) (lf 4362461229)) (node (lf 1108007568553951430) (lf 12013699092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 9445795905419894161444) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278484) (lf 878297596123529256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 8412580083304722071596) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701903) (lf 130853897093208) (lf 69825498701903) (lf 69825498701903)) (lf 70926889492541)) (node (node (lf 4362346527) (lf 1035935129564659776) (lf 4362346527) (lf 4362346527)) (node (lf 1581121) (lf 9372080995515052818484) (lf 1581121) (lf 1581121)) (node (lf 130307766132901) (lf 129751768203276) (lf 130307766132901) (lf 130307766132901)) (lf 17249050849))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 8265096191712208519192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695943) (lf 9298276031209849946212) (lf 1695943) (lf 1695943)) (node (lf 9298226494919463764140) (lf 990876586591584282) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876947) (lf 3473785) (lf 10268876947) (lf 10268876947)) (node (lf 33538661720085) (lf 9298023796645367906344) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 891811143248035872) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549845) (lf 129755660517446) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805797005) (lf 878307491996762156) (lf 10805797005) (lf 10805797005)) (node (lf 35738222026805) (lf 9150548925446248644652) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 78074452492296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527069)) (node (node (lf 15101075617) (lf 1035944475614822484) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620096901280) (lf 9371900858127027437632) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131407143297191) (lf 693632413846421518) (lf 131407143297191) (lf 131407143297191)) (lf 3244301))) (node (node (node (lf 110512261111941) (lf 3178845) (lf 110512261111941) (lf 110512261111941)) (node (lf 4094009381) (lf 9372080980121890029592) (lf 4094009381) (lf 4094009381)) (node (lf 5839167571) (lf 1112516660436992008) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 140748226822176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838675991) (lf 107215269134347) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 8412679160297501147176) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 1153019921904435236) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943320) (lf 130856782774366) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14832279693) (lf 1008913530592428078) (lf 14832279693) (lf 14832279693)) (node (lf 139100906021037) (lf 8486313017503677579310) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010280481) (lf 122054918258696) (lf 70925010280481) (lf 70925010280481)) (lf 115457138711701987074490430)) (node (node (lf 88255274414894044227608580) (lf 1144037463741677664) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 7896161336625625464904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 8560136005003482988558) (lf 66527500509225) (lf 66527500509225)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9150341748868272947224) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855844362) (lf 9372081006510169096264) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9150634525732254580904) (lf 9445804900524521013262) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113260302033030) (lf 3539301) (lf 113260302033030) (lf 113260302033030)) (node (lf 1062952877763625100) (lf 8486276985408123666472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120960574963860) (lf 846775145766289422) (lf 120960574963860) (lf 120960574963860)) (node (lf 2007219) (lf 11006574628) (lf 2007219) (lf 2007219))) (node (node (lf 84628054252196339615170568) (lf 878300893987373086) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766869) (lf 16577822828) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 8707908159957497610334) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365609119) (lf 963877535123947578) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341871) (lf 7379562419573154644020) (lf 8523341871) (lf 8523341871)) (node (lf 59930430972003) (lf 8560009903114404757516) (lf 59930430972003) (lf 59930430972003)) (lf 14167680482238421467232))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 8265006119719660945432) (lf 2751766537) (lf 2751766537)) (node (lf 1810637) (lf 9371954913417183887446) (lf 1810637) (lf 1810637)) (node (lf 13429720636300764741676) (lf 87971265249306) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10403094675) (lf 3260783) (lf 10403094675) (lf 10403094675)) (node (lf 532527) (lf 9150395800859894513704) (lf 532527) (lf 532527)) (node (lf 9076798001593970114710) (lf 1071955127537877012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 122058407919676) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 900827139132686376) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9371810775139363586092) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 1153042462899437660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 114852675792889672658288700)) (node (node (lf 6509830169) (lf 1144021520621748288) (lf 6509830169) (lf 6509830169)) (node (lf 8657575969) (lf 7822320312737077985344) (lf 8657575969) (lf 8657575969)) (node (lf 9003074085041039229092) (lf 9445624755439914237964) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 17248821441))) (node (node (node (lf 13355835527) (lf 3260747) (lf 13355835527) (lf 13355835527)) (node (lf 11745468579) (lf 9298113859841822457880) (lf 11745468579) (lf 11745468579)) (node (lf 14966972615) (lf 806221308240166920) (lf 14966972615) (lf 14966972615)) (node (lf 13503516619794991923246) (lf 90170691190816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 8486403086197690269736) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865689) (lf 1044933530578911264) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443416757) (lf 14898937944) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684845205) (lf 1008913530458210348) (lf 12684845205) (lf 12684845205)) (node (lf 68723570860085) (lf 9150593961442522431532) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 6936696422425988169736) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345131228)) (node (node (lf 15235063971) (lf 1008923970718318603) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 9298122889031309770816) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 7305631307199385174030) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162383))) (node (node (node (lf 900812293645844612) (lf 3293533) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7315365933) (lf 9298023791147809767454) (lf 7315365933) (lf 7315365933)) (node (lf 14295916691) (lf 806222408020246540) (lf 14295916691) (lf 14295916691)) (node (lf 1958125) (lf 990879885126467616) (lf 1958125) (lf 1958125))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 8486511172588747358248) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 891816092325429308) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445145505848) (lf 140753058660456) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990879889287708812) (lf 1135002771931029550) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 139101174472885) (lf 8486367060699206123566) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 140746616209416) (lf 15101321437) (lf 15101321437)) (lf 9445881521099734106334)) (node (node (lf 125905692565667) (lf 1144039662764933220) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 9298113886230101524552) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 120955809267726) (lf 15638257893) (lf 15638257893)) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 7895981166252251250712) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 9298122900026426048596) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 90169885884436) (lf 15906726115) (lf 15906726115))) (node (node (lf 1006739465) (lf 3211625) (lf 1006739465) (lf 1006739465)) (node (lf 16040452263) (lf 6641611585233067819048) (lf 16040452263) (lf 16040452263)) (node (lf 134155184283796) (lf 891811142040076302) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023603) (lf 129753378816036) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 963877533244899358) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 9371756731943835041836) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218701) (lf 17181892736) (lf 139103322218701) (lf 139103322218701)) (lf 17114816699)) (node (node (lf 122606218043535) (lf 1116999922454822970) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 7822320306140008218676) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777378) (lf 8707601870102859120652) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 17249067261))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 9371810764144247308312) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14832738445) (lf 9298185957018279116896) (lf 14832738445) (lf 14832738445)) (node (lf 16980484331) (lf 108861986488346) (lf 16980484331) (lf 16980484331))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532521) (lf 9150422822457658785832) (lf 532521) (lf 532521)) (node (lf 48934106603545) (lf 891811142845382682) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852564565) (lf 140750105870396) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671579283) (lf 1026927928699289640) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 8412616112101741101100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195679) (lf 1062977067421630568) (lf 123710025195679) (lf 123710025195679)) (lf 139105067180253)) (node (node (lf 10805829785) (lf 1026930679290298440) (lf 10805829785) (lf 10805829785)) (node (lf 106115557171361) (lf 9150485886046581620800) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008067021611172) (lf 9445723834631716569100) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3514795))) (node (node (node (lf 2751668233) (lf 3391829) (lf 2751668233) (lf 2751668233)) (node (lf 15772016803) (lf 8486466127796380549144) (lf 15772016803) (lf 15772016803)) (node (lf 14966972559) (lf 846775145363636232) (lf 14966972559) (lf 14966972559)) (node (lf 16040943847) (lf 8191201133424225517600) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108257235077) (lf 3539325) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460757) (lf 7896161319033439420456) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426767385) (lf 846775147242684452) (lf 66526426767385) (lf 66526426767385)) (node (lf 974951) (lf 17180917848) (lf 974951) (lf 974951))) (node (node (lf 14832607387) (lf 1135014320024813612) (lf 14832607387) (lf 14832607387)) (node (lf 68723839311917) (lf 9150611975841031946284) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329693) (lf 8117288043145546956808) (lf 70925010329693) (lf 70925010329693)) (lf 9335178535360133824700)) (node (node (lf 55528894275619) (lf 1117010368419266646) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 9371954901322555981888) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 8560009904213916385294) (lf 57731273498697) (lf 57731273498697)) (lf 3178773))) (node (node (node (lf 106507) (lf 3244383) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 8265096195010743402526) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 12013633548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105581) (lf 1071944679627096096) (lf 2105581) (lf 2105581))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 8486529186987256873000) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 1071960077420576828) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 990900775847395398) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990895282853150860) (lf 878307492533633076) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139100905971885) (lf 7822320302841473335342) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 78074720927756) (lf 141302345490593) (lf 141302345490593)) (lf 9408965512754617893054)) (node (node (lf 125905692598437) (lf 1135043458626453624) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 9150548940839411433544) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 130851414065166) (lf 15638257865) (lf 15638257865)) (lf 3326235))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 9150296712871999160344) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012041) (lf 8486529204579442917448) (lf 15638012041) (lf 15638012041)) (node (lf 15638241449) (lf 1071934784022446094) (lf 15638241449) (lf 15638241449))) (node (node (lf 11610988677) (lf 3375457) (lf 11610988677) (lf 11610988677)) (node (lf 12684992653) (lf 6641602578033813061672) (lf 12684992653) (lf 12684992653)) (node (lf 12544200349672429731860) (lf 1112516660705427468) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007699) (lf 8781641058972081029152) (lf 1007699) (lf 1007699))) (node (node (lf 18143619751945) (lf 1035935126880305176) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023591) (lf 9371981909726180720680) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726983244) (lf 14765416540) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 1062970465587003480) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 1026927929504596020) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 9150593962542034059310) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 6051252709085342334988) (lf 6913040483) (lf 6913040483)) (lf 70927023808609))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 9371720692151699734552) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 9298167936022699835476) (lf 1925315) (lf 1925315)) (node (lf 1925347) (lf 122055723565076) (lf 1925347) (lf 1925347))) (node (node (lf 106505) (lf 3195245) (lf 106505) (lf 106505)) (node (lf 131404458745999) (lf 9150368779262130241576) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631495) (lf 1153019920428040206) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 1062939679261392932) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349897) (lf 1144021518340046878) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 7822284272944942678060) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 1153030368271532102) (lf 69825498701915) (lf 69825498701915)) (lf 70926889607277)) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 8265105214304626065460) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132963) (lf 120955675049996) (lf 130307766132963) (lf 130307766132963)) (lf 17249050873))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 9298059816646293913624) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 9372063005305799114848) (lf 7449862223) (lf 7449862223)) (node (lf 16980484301) (lf 129752707727386) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645284720658) (lf 3408249) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1532083) (lf 8412580081105698816040) (lf 1532083) (lf 1532083)) (node (lf 48934106505241) (lf 1112492472791433248) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114389) (lf 120959567364166) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073901723) (lf 878297596391964716) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 9150539918246993887276) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612319) (lf 5903588682303826657288) (lf 140202699612319) (lf 140202699612319)) (lf 141304224719037)) (node (node (lf 123708011454623) (lf 963886881576763476) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231151800) (lf 8486457142587358347328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777095) (lf 81373390077966) (lf 131407277777095) (lf 131407277777095)) (lf 3260681))) (node (node (node (lf 110512261111943) (lf 3424599) (lf 110512261111943) (lf 110512261111943)) (node (lf 128655344107682) (lf 9371954879332323426328) (lf 128655344107682) (lf 128655344107682)) (node (lf 1843405) (lf 990890333439754248) (lf 1843405) (lf 1843405)) (node (lf 17114718415) (lf 127554087092256) (lf 17114718415) (lf 17114718415))) (node (node (lf 7822230218758660702340) (lf 3211649) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 9298113868637915480104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 999897534573559844) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 140752253354076) (lf 2023639) (lf 2023639))) (node (node (lf 14832377997) (lf 954870335063883822) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 9372062976718496792620) (lf 12685107381) (lf 12685107381)) (node (lf 70925010313305) (lf 108860778528776) (lf 70925010313305) (lf 70925010313305)) (lf 115457138711704186634747998)) (node (node (lf 55528894275589) (lf 1035951072684589152) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 9298276011418640646208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 8707601871202370748430) (lf 66527500738633) (lf 66527500738633)) (lf 3326229)))) (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 7895963151853741735960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745539) (lf 9371981927318366765128) (lf 745539) (lf 745539)) (node (lf 16712016041) (lf 8781641049076476379150) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370723245044522893318) (lf 3375461) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812884133) (lf 7895981175048344272936) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785941) (lf 806225706689396750) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056437) (lf 103365099356196) (lf 2056437) (lf 2056437))) (node (node (lf 84626873552489231146975240) (lf 878294296917508126) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441812044) (lf 15570722920) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 8523833403) (lf 1153043558988234840) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326807) (lf 1144021519816441908) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 720652912099065868) (lf 15504007331) (lf 15504007331)) (lf 70926889590849))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 9297996766251510611992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628109) (lf 9372081013107238862932) (lf 7315628109) (lf 7315628109)) (node (lf 68726792429645) (lf 140747421515796) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 385069) (lf 7822230227550390878248) (lf 385069) (lf 385069)) (node (lf 1108007568553951382) (lf 16577101844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 108864268189756) (lf 8389599349) (lf 8389599349))) (node (node (lf 828746454143238280) (lf 878300894658461736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 8486367059599694495788) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 140749501890648) (lf 69825498701855) (lf 69825498701855)) (lf 70926889361469)) (node (node (lf 6509830175) (lf 1116999922857476160) (lf 6509830175) (lf 6509830175)) (node (lf 4362575905) (lf 9298023806540972556346) (lf 4362575905) (lf 4362575905)) (node (lf 134705812644005) (lf 130851279847436) (lf 134705812644005) (lf 134705812644005)) (lf 17249050817))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 8412670144302153367576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1827023) (lf 9372063008604333998182) (lf 1827023) (lf 1827023)) (node (lf 1957999) (lf 999883785980543002) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 9371810772940340330536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332377) (lf 98417028825120) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549813) (lf 130855172161606) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894363) (lf 900827139401121836) (lf 12684894363) (lf 12684894363)) (node (lf 35738222026797) (lf 9371909854331165917228) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265145767599913156766) (lf 81372987424776) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664527037)) (node (node (lf 123708011454617) (lf 1117009268907638868) (lf 123708011454617) (lf 123708011454617)) (node (lf 1597507) (lf 8265105220901695832128) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 6051252710184853962766) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260685))) (node (node (node (lf 110512261243017) (lf 3195229) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020201997) (lf 7084306415907579953182) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 1062947927477813256) (lf 6107619411) (lf 6107619411)) (node (lf 140203773255855) (lf 891800693055733792) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838725143) (lf 878288798956634136) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 9150548923247225389096) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 12616958003) (lf 14967087323) (lf 14967087323)) (node (lf 113643749955258445950943288) (lf 140752387571806) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14832607381) (lf 1026927929101942830) (lf 14832607381) (lf 14832607381)) (node (lf 16980091067) (lf 9297969756748374245422) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695200) (lf 127552476479496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304358985951)) (node (node (lf 95119098552483) (lf 1035953271707844708) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486430125394151096454) (lf 8265096218100487585864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 8781496933888400261134) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 9371702677753190219800) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 8265105231896812109908) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 84672327663636) (lf 1925227) (lf 1925227))) (node (node (lf 113261375774854) (lf 3359079) (lf 113261375774854) (lf 113261375774854)) (node (lf 1433647) (lf 9150359772062875484200) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 9529876494) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056439) (lf 120957285662756) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 878304192522305566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 14832853205) (lf 15973376110) (lf 14832853205) (lf 14832853205)) (node (lf 16980598971) (lf 8781695136252470034526) (lf 16980598971) (lf 16980598971))) (node (node (lf 87421577519247) (lf 1008913531397734458) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 7822284277342989189172) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520101) (lf 8707583855704349605900) (lf 59930162520101) (lf 59930162520101)) (lf 14167680482238421270592))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 7046766629) (lf 8412580072309605793816) (lf 7046766629) (lf 7046766629)) (node (lf 1941709) (lf 9150621006130030886998) (lf 1941709) (lf 1941709)) (node (lf 13429788191944845393964) (lf 720660608680460314) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 4362444841) (lf 9297969753449839362088) (lf 4362444841) (lf 4362444841)) (node (lf 53332287348821) (lf 1153019920830693396) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566565) (lf 127555966140476) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673615379) (lf 954870334661230632) (lf 32437673615379) (lf 32437673615379)) (node (lf 9150449853405299277976) (lf 7822320301741961707564) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 1062971569863491678) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768237)) (node (node (lf 53330676293657) (lf 954873085252239432) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288241696) (lf 7896107289032050409536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1062977070778040484) (lf 990868890010189836) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 9482770506747171569856))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 12550791341) (lf 9371900836136794882072) (lf 12550791341) (lf 12550791341)) (node (lf 16040714439) (lf 806222407751811080) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538449985582) (lf 8191093047033168429088) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 101716973625493) (lf 9150485872852442087464) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 1112516662047604768) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040562678857908) (lf 15570108504) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832328853) (lf 1026927928967725100) (lf 14832328853) (lf 14832328853)) (node (lf 68723570860077) (lf 9298167914032467279916) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371950412022486253726) (lf 87970057289736) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345131196)) (node (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 1859779) (lf 8486511185782886891584) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 720654011610693646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211535))) (node (node (node (lf 7379454317793297612932) (lf 3342685) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315234829) (lf 7822320294045380313118) (lf 7315234829) (lf 7315234829)) (node (lf 14698602707) (lf 806232303625043980) (lf 14698602707) (lf 14698602707)) (node (lf 1958121) (lf 999887084515426336) (lf 1958121) (lf 1958121))) (node (node (lf 14429659287) (lf 878300893584719896) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 9150593959243499175976) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 990895284127760444) (lf 14967070931) (lf 14967070931)) (node (lf 141303956283577) (lf 130857722298476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 990895282853200020) (lf 1135014320159031342) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953559213) (lf 9150449847353957941294) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490653) (lf 8560280116893024223240) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099734106302)) (node (node (lf 125906229436579) (lf 1117019164512288870) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 9371900862525073948744) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835916005) (lf 122055320911886) (lf 136904835916005) (lf 136904835916005)) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 8264916047727113371672) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 9371909876321398472788) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 103364025614356) (lf 16846266603) (lf 16846266603))) (node (node (lf 2214715405) (lf 3228009) (lf 2214715405) (lf 2214715405)) (node (lf 12819226767) (lf 6862972514117985091624) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 999897533097164814) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 130852890460196) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929289) (lf 1008913529518686238) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639529) (lf 7084387488397454164012) (lf 8120639529) (lf 8120639529)) (node (lf 16980386013) (lf 135802974306374) (lf 16980386013) (lf 16980386013)) (lf 16846250171)) (node (node (lf 122608365592719) (lf 1135014320964337722) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 9371846808334429126708) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 103363488743436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002305))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 7822320290746845429784) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480269) (lf 9150621011627589025888) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639781) (lf 10335485978) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (node (lf 1369129474180087848) (lf 9297996775047603634216) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53332287348809) (lf 999897533902471194) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852564533) (lf 891816086218522684) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550660251) (lf 1035935127954047016) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957909018) (lf 9150485875051465343020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862871) (lf 1071986465699643500) (lf 140202833862871) (lf 140202833862871)) (lf 139105067180221)) (node (node (lf 12953329823) (lf 1035937878545055816) (lf 12953329823) (lf 12953329823)) (node (lf 141300197728441) (lf 9298059838636526469184) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 8560289126291302236172) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 4899151881) (lf 3473749) (lf 4899151881) (lf 4899151881)) (node (lf 15772115119) (lf 9150548914451132366872) (lf 15772115119) (lf 15772115119)) (node (lf 16040714383) (lf 12013600776) (lf 16040714383) (lf 16040714383)) (node (lf 17114718443) (lf 108862389141536) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 8265096200508301541416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584173128) (lf 11006271524) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 974935) (lf 122060555403356) (lf 974935) (lf 974935))) (node (node (lf 10805747853) (lf 1144021519279570988) (lf 10805747853) (lf 10805747853)) (node (lf 68723570810925) (lf 9298185928430976794668) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051105) (lf 90169080578056) (lf 53332690051105) (lf 53332690051105)) (lf 9445872510601273245884)) (node (node (lf 29140078370853) (lf 1135024766928781398) (lf 29140078370853) (lf 29140078370853)) (node (lf 56629748359175) (lf 9298185939426093072448) (lf 56629748359175) (lf 56629748359175)) (node (lf 57731273498665) (lf 9445453619753585475598) (lf 57731273498665) (lf 57731273498665)) (lf 3195157))) (node (node (node (lf 122891) (lf 3277151) (lf 122891) (lf 122891)) (node (lf 59927477723149) (lf 8412670147600688250910) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 16577036300) (lf 1744981) (lf 1744981)) (node (lf 2105577) (lf 1153009474127724576) (lf 2105577) (lf 2105577))) (node (node (lf 14429708439) (lf 954870333587488792) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 9150611973642008690728) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 13289021510) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 1044943972181147718) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 900827139937992756) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9371846805035894243374) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 8117206980551277395980) (lf 17248821469) (lf 17248821469)) (lf 2105473)) (node (node (lf 125906229469349) (lf 1144050657881211000) (lf 125906229469349) (lf 125906229469349)) (node (lf 1477237858288345096) (lf 9371909869724328706120) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 15638257833) (lf 140747018862606) (lf 15638257833) (lf 15638257833)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p30633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82e109801904150a9602982a5012d41d6365875c88e711cc2805073832e0c2a838c4f10d5533e6124830a90570bb441f882a8feb23543fa47cb91aa1f2a67bccf719f20c2a837c1fd049d41b63958bdaa0d70f5421550699d661cac75e4201858e0802833c9a9136a1e1c4d750658e361de2831c7310c6d41865848af90f0e2c3282fc5670906309a82ec2590855416e14f830aa0b3012482bc03900e10d2616383a306913d763708f5ca0ab12c42a850538d3e188c2e98670a0a30b1c1a4504f854618941314dbd815236f2826c2832097074c13350498aa2411e27b84b18dce12c27fbc6251fed22fe45f868aa08b052400e8094a02340e435547f3a0221fca821c0f31fc11f7e010842a8f8b1f1446a87dea0830c041e2503f8a9a40f637380ff096140361e381d08fc3230c3f048679196219a2abc5570a9e0254238900ca077074c107503987ae189c21550378c52189c355503580923f2601b8074917b1b9c7e4485d917a2172819c567184d40c621a858108d540be3b98552a05b00ec093824300f540ae348869f0eb940a61eb86aaa04f1894215502583a60822811cabf069a2ada810c049012d407e19683c4a03b1574285501b854640660248f2ca02f0484039501585063dba3e9c8350fa5404e15180968fff22dc3ff501191a62042807c81310df2354437500d80a212c2805c2830411402627785770aa5401e15186251efd40163668756a007012404a50018c4a09a22abc6e70dc6155a7ffc41b082e3ff637386e30a993fee17d86a70ba11fe645b87f89ff3074c14a4ff783a609a27fac1930aa51cee39d87470d553fce2cd8e949fe30a040e9820c9fdf18dc7f6c55510e93fae1dd83c306153fa620c8fe785960b240144fe59e6218da7f1c6690f6d2066441881887e30f4c792830b07de0fc410e8455005211e42574f4988763d227f0c07500e60cc40964fdf831a064418548ad8432170a2aac883115915462aa84210aa1199e21184290a9d197e333865f08553f7607d84ae9f231b8c1d28f908ef31b8c3bc436d86da1c5c3ab4fdb858a036419382e290b3216420a47018dc21c027b2c6e11ec93eb6370860d1ed11c16370870491bf3eb446f48a791aa229a7a3c6e11e8d3f667c982d09faf0cd47a34fd38c1e3f4a7eac39f0f4a0f2a19ec2c30679238647088de9fa71b8419986fe9fa313b40c3813a9f9f0c041e54fcd839a0f227e5c13b1e661f227b2c6131ec93f2623884b0907b20f441f88dc903f232c40f4fc781820b42416c8e110593e7e3038f9e9f8b17fc7e1c2230ba53f060d282d09f171b841998f8a9f7f1b8c29f8779060212d27dec6e10c161bfa7ddc6e11f153ee636586430ea93e8636c83151f413ede37083330d86183c37f4fb58d421d627d9c60704213ec61958865873e0f1a412cfad10c91efe3df882485a30b041684faf91b221727d6c8e11189203e45d880e9f5719243ad4fa99076232646588c89f4f1b2c3ac4fa58f7a233a173c2c505cd3e8e38887569f431bcc16781a5903a231a0d0c1a1060206927cfc6cb0c8616cc34f87549f3b1b3c3ac4f9b8f7e20f23f6c8cb0fd9226e45d889a9f2b1b843628f9505e61bfa7ccc6e10d920ca437f48bd91b21faa3e0c7c1117a1a2a7cbc81d0fd53e562c485d29f2720e440ec8d910393e4638e8778904f1f0441382ec912f238444b4f8f8182353a7c6c22b0cca17527c5c6c30dfd1fbe351830a8f7b1ef43f74f89858e1b8c38e86aa85c30b1417042e5858a0b927c3c70d06770b0c19d4f8591c221927c1c7110eed3e063108f7f83a6098a3f1ca23099a286a3afc8b70fc50b7e16282de8eb71d7c347875a9efb0c6c18a8aac9ef71b843628f609eef1b847bb4f5b8d9a1d722decacb1586133456245b78dc23d6a1e6c6e5044e163c2e841338b6e1a442de412b82660bd409543c9879a0bc41e44f79959e2b143c38aca9eef0ccc36387029eeb2d2c2608b509ee71b442d94f7196561e245ac4f6f807e3cba450c13102be04ba3dcc7b911413db6148843f007e02227b5c2ff078d129636f84a49ed30cbc38243ef87a60fba7b3c6e11ecb0ccc382449d86560cc40e84495892a1a4c24e4f638d1e1a84249425384461752127c24f05e6094a7b0c3330e053d667ac8a5314be12dc5314f5f81be12627aec3350e093d6e19a870295df3d6c5778af7096e2b927adcf5b15d612ec56f4f5b8982133456e4f599eae296425d8a4c9eaf13042668a4a9eab08ac2c485d09ea71b1437e4f518f9623544094f4f812a025c03a807301fe0e9c1988f24915322a431a4f4d8a163d2e3e78873916e21ca7a4c6210855202644188089e8f1b0c3804f4580323d0e1458f2e9e83062404a4f3f80ea01cc79ec3310499210646988409e77007c00c80749e730bb440d88e1104d3cde12380748fab234c3ea4f35823e0c2a799c8d30fe51f5e3fa88d50fad3cc645688830fa13cbe21c8088900b230c4024f2d88a6025a795c41d084611aa794c2e905d60eda445c88d11153c9e23684a281af033406b80289e4b1b94111830a84030e9438e834883e307c410080289e470cc407b84b11e3204bc22a804f00de0fba790c32d039204b278fc22b0bad3c7611185d09e370c3c16081e506b20b3a78cc0f7095d170e2c385c283f7109c0f7c1ef03f600a2376c6d90dd928a618783191451) (ReplayFast.packedGroup 6 0x128c34282d08e2b00a47f3822506151c4e3898715085545561ca8768a2a7176c2e15151802a007c10842a7854e064404c514f8d6a1bca8a6c70f0679452e1cc9050a153015485451498e121da28a3c6b906320d6c7e351459cc61cac73451438f3a0ea43348f829f4b1acc26a81131f4a1bc28a0c6cf0e2e414417883a11ef60b8289fc785227b0e341db513b8cc61dea89cc38b076d44de32f8776a26b1a3434d84989fb70dfc7ed4c09899a1bc2603c0c102252b5e09f83488a3b191c28e875a95ab301c56b8ad50bb62b4a603cc090bd2178c6034c09981a177c6045133871644c63c7831b0de23ea67d483b6a25f1c443bc501d89d24072896c4ef08b610aa88cc3d1223144ae2e091298bde1ee442451278e2e099a892c3ab0ef9448e3dd88a50c6d199e21186670a9a0eac3bb5121901e208288ac4ef2229447e20a850790e6141a88ec45d0326025287cd05709d243e288dc297013122be40588aea2333d5c30c8850a22f1d24291511588ba153a889c4eb109d426e058909aa13b064c84e51118b960c2a882c45507dd42de36991049f43189485b48299f4220a2887c71720a1443601480d1042106760ce8094a217007c131510989f218a421551078aaa20a2428c84510a1441610282e0a043400c1d390209183116402788c0a2071cac2b5850ea2030c5437750ff8162436a87ec71d074a1dda87dc45d0336400a87cc873082942ae3fa90aaa087410c03950f7899612dc1f150f5908a1fda879c0ff096533e61208cf8a1e31f9c28450ef888e1eea460c3ed11820fba876c47d0d5543ae19382e2a1d303143f3c7e710ed1876247861ca1cf074c142820ca0b70a6c82d50e5833a067c18550e388f212c2870c17f0129437e2778522a1bb0bc40d150db83064366276813aa0e70144029830a9eaf110c7ab4199833241ca42fc89310bd435e092807aa1ab007c10750d380b20c2a868c0b10189433e30c863483b307642c850cd84c6099c10f83a10551171e22b85c6a1971f843fb50b18d9242c2864c4a12181431e195824ca18b064c22e9002a187128482b90bb2183110c2e083e08c3b187c30e86aaa17f02c444f50bd841208342d882e2a177211443850b989420f8a838d0710d56187c21550b7854609a285ac84f10f542ce35284aea1630ca438050af89e613d4828506b8e9a1cf4838906b0d5542b621f803705160222855c87b0a6942a622c8096a027117c80950a7874a1c743be50a58b121742851c09500a20c2a850c471095d427e01b8088a13b11742a9509b89da426642c87fd02753cd60938f34a0af13a482b50978ace1bac612509587424142849c535212321fc423508f8d9a1d623e1c8410f8511d623a80bca11b013c039508b8e420d22844c30b210f03e407e8028a10b02c409d5083885e1cac31c50818b3617ba82bc55b0a11414e36885b4a05f013c014500b817a00a27fdc42f0e5618da009c01310b13fe642b88709fbb01ec038468b8db61a2c4724fd1905e20e27e5c03101093e8645c86549ebf3ccc275813b001e1eea7abc5c107c93d3e32a8f2791722122791c12120ad048e27688b68237046c091830a91d3116402a809a91b318948008ff904c9235630c82990cad171e2e383ee91a7116402a80949197013c1e9907c918700fc805455788ba155a460c0491e9d22fe34b9052917711c479148b780623f2a458c6b51f4122b622d902e913f02047e8488d8dba22b241fc6d51ebd20d626d8f568b871b742e145c58dba171219fc2c3067d128e36f84a28ed71b7c79346f18db21bc237ac6d90de91bbe36c86ee8de71b6437946db8db61daa3b6c6db0ed91d9e36d87668ed31b6c3b443e787a20f9a1f0c3d107c10f961e883e48277020409d42cf85820b3a169c2c105a5023e03f808e87c70f441f1408580fa0212419c83f10651fc641f87f08d17232c3454013906a004a405c83510151ff641a87fc8fcf20d43f347d9906a1f62427c8d5109d200e46a880290c3223443048939176224a3edc8bb0fb5213645d884c9123236445f488391b22242417c8d9105d21e644188e890d722dc43548699186227a42bc8c310d1211646188448f77234c3dd485591a622c2429c8d310f11a2e460868a882b215420a485190a61052427c851082920a642b84148f77213c20a42ed90520bb2009c7bb00253f5e3708fd69f5b1ecc7d64fc38dca3f0a7e2c6e51f893ef623c8fdc9f071b8c7c14f9586663ef27c6c6e51f1917de2fb8f949f631e947d84f7d863e3df27a9c6e11ea53da63708f689ec31b847b04f558dca3d52129c6e504a50fce1e983f28eeb1b8c3ba4a29863628a23bec6e30ef91dde371877688fb0f5423e47038dc21c0a37fc6e10dfd1bf637086fc8ef71b8c3bd40bd859602f2171c2c505c5174e37285d29e3f1b9478f45d78dca175a2e7c6e50b9d3c6e35f8f1a9e3b1b9478e45d18dca17422eac6e50ba90fb61e983ec8b230f5c2c84f198dce3c62256c6e7095912d637384b4895f1b9c25744b38dce12ca152c45f05491a7634e8ffa9f6f114c8014f818f4e3eda7bdc2851f01182e3058f7aa0ff195c29b88b5916a21fe45b887e9f9701f40588fcb010941c62799070a0fb00ec83dc1d3005141e6250841507c6214446a88429173220c45c50778eca195a03dc04b009a0c2a03cc079002a01ea109c7310a15)) (q (ReplayFast.packedGroup 6 0x94c10f8ef107c23f7c8ec8ed90966211c19984a110fe297429a84db186d1ffe4508d71037636b40548e69014237ec8b08e47218a3bac2768453009202540bf90850fee3ccc422886d07c240c4771843122d63b621f0c1bb1b5a02a473488a11ae202846fd90c51dd623047668a751dee0fd42038ed921923bc20ddca751dee22846b88439203606ec0b3815f029a3b8c7158e470162405474e83e10092013c0268dfb1d9a0a643eb8eeb089e11ac20380671db2125477885d50906476411b8ae28faf061c44f87d723150f8653a8ef70376059c0b2815f202a406c1f082df1c563ae474e82cd1dc622846b88ed9092a120c5d185671df219fc77891d91de23ae47158e9d05be08dc1668aaf22e22e921f0c8a11ae206ec0b28eb902be38ac0b38ee3006e29d477b812700e601c48f5840304860c9477882531db2125474e91d909060b345d241bba03622846b891d304d610e453a8ef71cd202946fd88c108a6012404a901922f23b340bf829707ea101c2218ed91de2476480a91bd1d3a3ae411b83af057e204440a8817108221a43ff83e10be2132426081baa03722846b880371a2634542348461203639a40528dfb0092025480c9021206a01cc07e821f06620c2a80dc16702be160c0b281cd1dc638ac77c8eb90eb63b6424a83b10e5e120c5e54a758cf23be480d8dfb014a02847348dad02ce057c7718165029a3ae43ad8e4707621cbc8fd857b03820734775818714e947ee7158ee31db2125482f501b9142406c6b851f99eca3d7403851f786ee0f223cbc3b10e5e1e5a8faceb904e636b28f5c0730c2201c2450c8a123d51d463a886aaa3ab13bc22791d4a3e70c2c82d834104c147c602a8028a3d30b541228208a3ab15d42a948a1a3aa22848f451ef807e0a3404448a182ce405445051ed884e19c2558c32b079522868f48ee315623a7411a805b08a610e4235815f1c56125476c810b090622841fc83fd1d9a3bc402a88d307de07142ff8a0c914328fc568833111420c1412551e58af611aa558cab123ca47ae0538daca3cb47948f4c0ab1cd1479602d80a31bf63b648f48ef90cfe10243b58eeb0ab647928f4c56723cb059c77151d5814637ea558c05b23263a7411a80ab014e39a46d6846902be38ac8f28a9123aa284455882871d712ac61a582cd1562479e19382dea3ab057c8ea8e2aa3cb09b40b28eb89183100c85488d3074e015422c8d131a2a0fb41f788c101fe19941158037061636b48f3807904923c7435284af032647928f3cd131a2a3cd48f2c0a91cd1478e0278074a3c3011c7ab44e1890613828efc41d04cd4776302813284f309e404251db803e0f341f743e588860f927a7c4431e9e0f928ecc5bf0b823b348ebc44d0806013c1f751d582163b623e2c0630f8a030a3e1c7c300c5474e01b8f2ea3a30c9416f45c780aa171a8e7c28f0c4246e22d4c5b10b521aaa83fc095012e05fc14b907ea39b070446951cb862a0b4a8e4c7310c323f92415c2c3071e20aa8e3c3e90bfa3e328e2c2190b8b161c2e251c3850a412a8e0c04920863eda1f1c3f9008a128484983e28abf157c27491bf885e084a8dec03723770a1c79751b983a60d0c13343e5808a0f928dbc57508d546d604a81d100a2014c7f551b388e246c607f84ae9eab17d47aa5181887245a27f0c40300e60fb407b8fe0a22f106c23540bb817611f2603d18101091dae0c988d28d0b13bc2bb9116891b13bc7a44487891a1a1424342e98626301a08cc0ef0ed5044608c82e90221434e18a86f080af015c86951af91a21bca8d4d1a909a2132c5ec51ad977a2ed48d5c4cd177146a65e184d71791469e0e98210a34b40ec14a51a388da12228d0d12105a5467e02a845907d9467607b84b0a1ab005486a519b834a0b4a8ccc04101ce465e011820ea32b435403851938c22093a8b9c44522e546462298094a31f135435986f08a87150c8c6c3ab0ef544166f18dfb0b3637e283ec4b1220a12ba748c0dd019e00a2591c4af10692c7e25783f2948729145214b15962a2ccc58d834d16452c5658a8b1f06aa2c5a58ac35106b62c5252cc0f3034d18e606f8a588c670fe476540f181ea03c4014440b8c66102c31c429d853a0a841854da18b660a142dc4a4584ee29126cec42520f936662cd8daa97fb08dc16681ec97f70b346e34a6381f600a252fc4a10b362fea52cc6d505c92916139826f1d21290e6cc8da104da3672520c3a70746400226cc4d91482296452184c11489296626484c31805290626c8bf91482136c5fe44d994c6136452c84d714bd136626e84d91865298e25f84c5098e298a8c5c047088a023a6ccc27704e209d46cc51018d6a440246bc82d11ad462600c82669eb3166c67048359eb220d48c484c3097a30928c4cc1b099e30ca41ac4d5106a132460b51878866344a8c2c2770c6d460e275813aa3033d2c284517f8852051c13440fd81fa03cc039517d80e601d410f8f3ca2f712842ad8c16a2f3114c23551778eca14da7f2c4331fca02128bac4a122e7011c1f15171844609328b7c4eb210945b63108266a2d7120c82b5169880611aa8b3c7c9010945960c49002a2c7114c7a0516183123eda8afc2190bbe08f28aec209041a180c7cc515b8ef61dd4178868f0e013d863098f60a2b319948abc22b0ba11fae076831302261fa43f58f85103a) (ReplayFast.packedGroup 6 0x336e3498fb4963f1aa434e8b1e99b3336466d830aa5fb03cc0d147518a8212ba3a0c7410ea14bee37086e50d1a1a6496552f983c622c23f7c6970fdd4bde0a4817aa5eb13a445b52f39ee61a9424c52f186f6039a977cf7516b940ce3979032948f017452344e58ace1392976c4691069487e0278403243d4bae18282f3025908a638a822906154ba60278403202d449e89391a6a5cf13542678b54a5cb1b0c3ac52e38e5e4072970c4a1186b15843b28c34a5bf075c13452dd8ea610ec32652db8d36124a8bbc44b09da061c8bb50d7807201d486b8078a5b30cd409652d7a1621c04362820ea56f0b2c95b52d586120bdc09652d3858a0b2410451e38806478a968c78103494a1616382c904d131363969284987b30f4626879317bd4b3e3959284a59b3e6410752cb8b761852964cfd716a94b1e00f801900e531b6439850c98d731b4635830aa58b135437952c38c324afa960d0b1041d4afe3968fe4a57b1e143c08bbca55f1a642d94405880a478a07ec049203203f47db4d23a4a6348a86fc4350aea437a8b3d2af22cd3a9e13782771d4d4a260599288a5771cac7f252518882494295cc0491e6d07561eb81d500514ade16280e6a56b0a041e252b384561752958c6cb0b75401e1359006a43b0204276921ca55f111c92852ad82160312955c45d0326026a414c61910514aa67f6840aa54f2be402e8a64a54b0a8c92352a38dce1b8c2a852a184ea1cc4205529f99f23cd403c529d84d2098c1b58294a49700ec093924aa537087c126529987360f1a94bc69b01794a560228e5ca1df186487752938fea436a948c61908861eea947c6190886213a946c2750e62448a945c39f0ef54a1e2b59286a51302d40d15287876a1cac3cc52858c3218da941c5770a45226e44d88cca503074c14082d5042149ce0009272a4ff0dec107509b8102426a93ec39d06ee0f1293dc387069a30da93cc35b034902e605c8028a4ef0b14164820e946f06e40da8a36a4eb07e4192837b05bd49ce4208e5ca4e30b1416486950d4e49be2d9820ea4db090c11f830aa4d712847f7526981e60c2a211c0290166416a049c097083e108c22e802904d2024c0a2c0f90289499e140900685b70a0416d525388b2494a831c27520c5411622e819b208949962758508a24718648915263817205227f7c18309da14d22afc55f0e623fba928c08124a1490e27d924291973ef44655261854642a20a2c3a3028a068a92fc15903454976024803b1fcd496e0248055081149662a283f2a4af3c7c20085d0a4ab05f49218178833b01440ce52538dca1b9c02a83f2a0b3048482c5071887641c2928c4ed0f75493e22e819b012949360e991a6a497090c03852498092405a8d3c267212a098a16dc04105b6469a272c6eb09c9491e22e81930131491600d80270411490e05a8148a4831a3c34f85b8a1473f7c851523f8dce03fc185523d827e0e0a83bc44720ed48ee079812ca39309fc8e44bfd806a2ff27afc0811ebd155e4698556894b1ad4252483d8f1e20f21f1c44107c5461621991849f4b0c847d251338d5e44ca45dc6e71175069618a81a4832b15f40ca5175888a45d2319c3fd0c6530263598c0891630b044585229851248a2913c43f244d483e25b920ea3fb0c548fe501b871a406a5d2c391174946062269180a38b177c8e251cb8d6a472a8dcc281237114763d6851ca2830da48a0514f862a453a8a6c39122990a9e22f82a6a47310c47e5488d8bbe22328e1c62123851ea63d48fd683b3189c0ec4639864e18e27edc6cf1fb548de07b88bc9f7b1b9c7de4f958d8a3e5232bc8b30cad48d6310864ca4670e6c15452318d261c02917c24700f148b62748534a457186432a48a98da616ca2fcc44d080640c22c4c5890bf23c72402c805115148a6310834104c9489e1498088a44b158c25084410a69405e01c90169e6f00ec79b45ad8b5a0832911c3350e0148860c88cf8a43f11341f64fe1806e013c2268fe0a43b111c414521b885640a61ea9028a1c3010c87052198d8e1bf290bc3d109d211043dd508b8c42098a0a3c1472115485623884aca427071403950ef89d243ba8f2c3fb1ead434e22791e48faf0a643eb50b981621f5a252c4c901da434c41284a4834b47f40d291009cbb110485c466f81ee04b2336c66d0cde10aa719ce33030e3972908c70d0e69483e2958118a41b1b5406f90eaa4171ac42f49209863e1bba8c7c321231d044602e811094eb0e4453a5207835a44e2902c6af0de13d863638f60a4071aec168483d86361abc1a8870d076e20f439952018d1e1c0a8ffc60f1ecd47f635a82cea3f71b3c17051d989b644c635a90d2a0871b0c37e502187521dea80dc7851de31c2436d4e01a162084261bc6af22612e9638786da95c706147274aaf864a1b4c0ff82e494eb1c3c29786da91831b244604a5d86520b8a460c3290e0522d619486c905c106060c08dd7030638020c0c187030239da450c433010921a61e983d52339219619787a310c903f61d3807300ea03f48218125043e0c2a40bc6c70b6d06563b881950aa5205632c88b50a65204612680788fff3d747b3807887c31f6444241bb914235c46898d1514ea3bdc0dd8dad015202847348dfb1182114c0248095203245848628ecd02fe06347238eeb088613b43ff8e2b0072048403891eb00e6))) (q (q (ReplayFast.packedGroup 6 0x10e420d842d082e087c94d867f0cee103415483a70752154c5cb81bb196618d45618daf1b5235f46d18db11b06110c30c855b09d201fc1e8872b0906447a561cbbb010a1f3c43980a10fab37dc8b58dc68c6b37d40508da689b3382c0508db888fb305c5f784c5184910360de8fb6853b11941f88079043e2b0c14e82490c1e19dc15490c51f6e063425984d91a0a340c185429d9586119403c92c707e2106c20b847d0cf219a414e901700720074024804b081a40b45ca854d0296069c0b0900c893b4b6c99f926c881b106c20b929b17220c942a688bd01cd0a76232807908fa19e48ff83f11f1a2b0c1188437086a10e42168297053a2e5417a82430656127425984b102fe43140c586930d421d545e2840d03761f549ad8634978b09ac59e826f04ee379a5ddc277037510362168c3d03764d6c2064b9b9b4e120c6c14b979b4a02846f94b958dce01e494d803b00e6012c03d85918d5212c214ec46500f211f433c91ff0cd24b1c20d84170a9a13642c88b91007640b4039804b1a0a340c14e4b919586119421c841d25360bd424e81a7027e053c91282668b230a8c23ec3f11f1a2b0c2328079043e4b1c21b84350872107420d842d0d020aa486291611f6e012480b818d096605fc0398495002e00ec23e929b02660bdc177832b0666164426c817b0e761edc853826704d62b966d28e231da63b5497a8e3e95870e6c1d381d08b7b0e8413343f1a3ae1b942018417009e0fb42de8f37007640b403980751fd2047c1f883a70752119c20d84170aa645642e8c6a51e3116f62e891d70456100c2de807908ce4d7c3328a71874e0aa2537c3a7247d16f68c485d123ae100c20b804f07da4ba408f8435045610dc21c841b082e06a40de81cb1e424d7c33282a9052a0e141d483a106960e041bd85531e321a4c35285bb22b217642fd867f14e212542de8a6f15862f0c5e28bc9176a4cd45cb4a6f94de3df43c483b7107620dc464882d22024ce45c84a6f857a2b922dec4950b7a0af45378abd17ce1e0c5ec4abd8f021e1c5ed4ab5a35246ac5de4a6f892a3b748d48b95177a4c045dd45bd956a16f47bc8a6f158a14bc7874ab597362af455a8b0926720c3c7e8913e97373df435987891f521bba538c49526c62e6c5388acf15f62b6c5868b0b099644ca5cdc2bd17d22f845e08b9b23524be29b1cbcd057a2ba299ac4d725f14626201804f23ae10749b1830105e20e6c1d383a1266a072c9af918900e94cd62018417009e0fb49748437086a10e420d807303a2005c2c1857b029212bc0bd86930d420b9499a53638ba2475c115866505514d8617e86a9095d4d7e24e85ff25354d7619592988ba3475c11586e50806105c02783ed218a3edc99d818d095e1a943548f3500f233e415185d08c6b000400687d5010a1f442aa88090c6a07ac2098e1d116e38e23eacda3008e35f2206ccb3010a1f443e485550faa3ccc31a840d011e371c6fa916f1b9530f60998dab16b606ec6d38c3d1b614d6e0509104987b1cac61e4de78142379a59ec1331b562d6c59e9359837609c46cd4b5b8376166c6cd4b3d96b62cf42f08b5ca62f02846fc5225843e093414a82f1086e19d48bc82a8a167467c02a845307de234c79680ff21664562335c66b04564c5a848ce5d212248929abc25701314d5630c9063885e418a8dbc44f236d4d4e3638702a6a30e043ad534f811200648d3534d806e489a849c8d322f215048cf468588761a122c7c2270b1e174a211c1d30845112622484a1212645ca8d7c57b1e3120ae07584dd105646ba9a5c7b30c061bfa9a4c227005149e63c79278a27306ac89c5121859e448411e53478626030416953458bf61bf4382869105e617429a1c6031ea54d06139826f1d1d4b6e34692daa67f1aa434a8492a67b120c75940f581e603d404a447581f204f40698474a677025c1d38094a6731c3c19d40b980760834192926d00f602e223cc47901f602f299bc6c70e014cd63aa8382a6670b1c8e15331883e025a997c05508b20fba148c2c9058a00fc1488208a3e30b2416583d323e14cb630d843b22594ade09092b6a65709ac8b653298c424a12993c2c9058e3e82992c2c9059601a6034806500514c8e144916d85920b1c8b653218506098617d82f905920b1c13082670c4a0aa298ec62126394c7e638823519d5318e631823519c94c7616482c70516099a98dc4130a1940be01b82c905960f4c817504589f64112908c6bb24214c6609a8174a0e316ac8384c4d886609fc62653178b1a174216cc2d90b5e082a8f2c04523c94a0e27792828a6f060c87f84ed0a6d4c566d887651b514c4e22184a1252a1d94967c84710fe14ca921c19b248521461e884e910a24a52894c42f259d0f962e083fb0472166c89483e48f870fec02282390f863d5a287c7310a1d4c4627483e2a61f1b3c17350ab8f7217c27f7cfef21fd421627690ab2109123622e848c914748e47a5916a901717bc40588a284f300cc13c530d8a52194a985c0bd0d4a173a7f7cfef110b1ff444250c987ee4322982ce29260a3882984c94903c6255a983c6a10ead4c161fb8ad4a60703dc259530183c60692659ccb31b0600d46cd4cb3806600c470e4cb1996632c4185419d88ba067297fc6990b7114de3fa887b0a6d201e3af88069f6b2d6c54985e316b9350669f8d410615) (ReplayFast.packedGroup 6 0x94210ec21d005144fe30292f2a09b0a0c826841d011144e638c877489bf12842b084de9e4f0b340034e37843e0aa2571c771074e154a0f6c8d3012a01442594181830238dc5718dcc83d31884132400783da001c0f44d778e42469a6b0cd771e4e35826bbc237046a35da848c59b1dc1060e276818307ee1104935909110f6002c949511987a610227f9cff31dad38ce7198e66a21b1504879469f8d4a1a7c2804bd798da22aa5e8c68f0d3e16ea5e3cbd7178e12dc5e847df88a61f7c796510787a6441a719d0eb1cd137467198dd0a20f113421550eb8b363952871ced70c6635ba1f5cfbd00520fac08084b2a18717ac0f18e9aa1570bfc178824a8c7b1cf431e874d243541fe2268401206141ee00f809104d12216250916f110a48b2838c43921a5402e3b58fe988ba064c0ce92470af6402c2588fe8a0971884926500d850e05da805c6a109ee2b942a94fe98a9e154427c8ae491af1c3439988d706793f6619291fa94df087c5374fc18bf64562783c2c5064a0c2a760c7a115c92eb61878fd922792ea65d48eb90e563b025d4c72d0e5e3c1a5c7ca73175214c45d6435786be0d5c5c74fa98d6a3f048804b93869e0d741ac8b92828f10fc0a34f7d85164d3a7aad0ab10913d3611a8f2784763a6a55ec78915793c3e1aa92109d570c6489c48a38862228a752c3d124a1382e0df927c9bcf08ac92b483d870e20f246ac44b11a932ce197934a99571b049a34c3d87224ce2619c039256d30ae21a91b685b3091416c4c1f81f6438a60ec44720fd205622388148f8b00b43e24c1b8886446260bc04122192fce38c842a97db150c810809897c30fe494a4bc9a3ae00dc2ff91e28f8700bc3e144e18ab613825e2c45f054a0a9c85146558c32111c32a485187f221425d0c3d12521101612384048b4f169c838414785161884044842b0032051c1334b9da24e19325cbc619220e433a5cac6a50b692e4613881ea967b0ed475e4b378c32461224bc6a50d22125a577c45320261894151801f004210ac04c814720012b0e3328f54956b0a048254a59858a0c947ef48ad9f6e012490947d588ce01923e6cf4d247111260508dfe882f4784206cf2707e3170430c84430ca90a86275855b053b061c224407b86ee0d9413340658872106414e812700f6087c9928065172e3edc6828fde80cb01ec14e80650faa103401d84350242125408f846507e210dc21c841b085a105c15083a707524cec2a984b30f9a008c456847d23fe182c4608679042209ac31a8a591c4e38847168ab51c51296652c80a11b5636a46d18daf156b0fdc8614a599bee228c6be48ad83762e6c13b80a11bee371c4518df48f9b106483d42a1853a106403d9325043e0194206803b023e048479a869b054219e4154916103a6402a150c29d024201ec20c9325043e3cd42328435092a1b84373847d0d36047c0938065081a00ec68e87cd0542107420c81d32372402a3e6c34b07624a6455a42a1a67a32aa03dc3f10faa103401d8435053a048424a8127023e119421b8439083a106c9388f3b173a01d4024804d0f9a19e43ff82a1115a01ec561868d0d3243ac93748ad87360e9c45684b314b211f2150c03b24e20a845778d0500f52bbe1d383a125ed0a861508ac3807649c403d868d0d3216cc7f84a7da4fe0832522c4cb0972134461947d5881a0a740908465086a10e420e841b048e3cdc95c86771e762e7402687cd85520e9c1d0826702920a040bd440d853a049c23283f1086e106c20b840d0faa1f3433f867714fa1c045228f1f25952916352869f148929f6349868f148b4674572854c8f9b0fc43ea90c5081a0a7408f8121086a10e43e68ac3173629142418a7c948b02846e347cd886e06ec0998f8d086a125423287cd1dae2e5474a47cd886a119424a8f8d086e04cc0dd8b3d08722cdc6598105148a12c434985b7260a2bbc5dd87cd029e0a5259ece97172a3b8259bcdab1b3636645c847cda4721f343f080c5016202846e54aef967a2eec5a28b3709ae2d1a572c66914bf0ea43bb4a458836105c2a6847d0f423d723eac40d086a0a740908495023e11941f88437087210b42598ae503761f547c6813314be2914241847d1eba1e9c5778ee91d322e562cd8b9095df120c2ad8b95184229ee6cc8d9a948b3b1c74b8ee1148a3b7a52fce291c4e388470e8a4587ee297a3eacae5053a048421a8439148a2e6c52286770cfe0a740908439196610dc0dd8ae5086a10b45dd8a7b1f6e02143e887cf117221cc53e84830faa389c7178e2d08961d9446a4a7d814237d253dc1bd0539296657782bd1569291633f867720421194206843725f62b9414e811f07e212cc21a8121092a049c21c847d0bf6180c8588fd70e0229f434a8a7b03862e84522814f20b629625d0cdaf262a4d8a568c3112241291614a8a4515a22d1223ec47d17422fb426b8c1a974312fc2608bf2973b005c00e807495a32d0c25f8b3694fb29f46118c2118522b7c5d18c1717de0f740f185311d4929f65d084bf0a562b445f88b9d17ee29f45fa4ba198322b7460f8ba1183a14bc53ec1e30f063aaa53dca7714fa12fc53d4a59874e29625cac55b114630843188c2697232fc457085e518552b9614e8121158645847db817f086e10d421c842d1b4a2eec5724ac388722e5a206c29d024e04841f88437086a)) (q (ReplayFast.packedGroup 6 0x1a8c34a82f90cfe47ac3bb8757037a17fc461cd1b193a26bc4d982918f0226d20fdc6a305f60be417782c7058a26644d58987057a0d3449e824d0c1e19fc4f887771d7a1e244fa406780ce0bec17c8bab05521a5417782fd118607ec2ec8c9916ee25d45398d410cfa1bfc6a28d2d16de1bac1488aa7046e33aa539c9751756019c46181fb14e6475c64c8b7705f60be41548aa31902176434a82ef0b822a945888aa90cfa191437f8b890bd22e2a551c9751756019c46181fb14e632645bb82fb05f20aa417782c7058a474c55185c1154a2dcc5b682bd16ea0ddc1e3867d0f5e3ae41aa8b8c954725d44618a7323ae0bec17c8bab05524ca469249759756019c46181fb14e6475c64c8b7700fe176417d82f9055218ac3408aa30896344c5bc8975014a33324bac62b0d461a540b3814d02ca1d746908cbd19ea1cc421784eb12ea448a5bcc5c1082e2a942f682bd17161ecc5ba4aa38c56176417d82f905522a8c5b7803724e12a8e31585d90d4e1a542da8ceb046e166c5514b778532345a539ca731931230e03382fb05f22eac15486a70d3a17f42eb867f0cf62ddc461844d05921aa4163902f009e31d41f68269015201e479591af19212dde5d582fb0d4e175c539902f1a252aa60508c8894e7028c62f41fb85f60be417782fd03f629cc33f8aa894e70be40fd82fb05de0bf45398aa99942028c6354a73975629cc5548299014631c2554c2fb05f22eac15482610cf6028c5548287193d2aa66378c730d461a5417c82ef18ba0f1c3ab8b8e94e719ec03388c398ae0b241628a731926230c6454a7384c2315c6538ca30d461a5464f80ab050e32443ab8c8f192907ee03381fb1a1e19ec33f84070d4e1a5496585ff8d2a0bbc38041fb80ce2eac01d933525a619140fd927105f21a8c34a82ef0cfe180c3bb83c70eae076c17d82f9055217fc15982b5159e4c845b78651159117fe16382c5059617fc5bd8b6b16e22ddc1aa92d08bff0af454e9279154d0b2e55482bd16f107ee033803b05024b4a033c2ef05f60b2c12682c723862eac17782fb0596094412682f9055217fc03381fa8bff2eac165868105f60be41548c650b063cac94242cb975617fc308867f0cf629cc12382cb18e2028c65242cb975617fc308867f0cf629cc12382cb193e32a621c91ee993f322c62b80a118a9322e05380a318e90b2e64582fb05f20aa4351869505de0f1c3ab82ca991731bc0518ca285970b2c62b8c7318ba0a645c7c3b10e5a2de2165c0a70146405463a41fb85920b1c165826103f609a2539c2fb05de092c8eb8a731eb12dbe64580a1194929ce68b8a731926339414c80a51986057c0a69071195232e485c8ce694e729cc9828cac94e74c046838c650d2a1aa4351875505f21ddc17d82a905fa05348388165096a069c67882cd14e61cc43978d4294e70b145c78b6f14e6023464f45ff8bfe1a7299cc6490f0226ca99ac03b24ed22662c388991106168a993c3d122454c5666e823518b9408e16382c5155a0d5455d4aab858e0b1481182c7058a0d441ad8aaa993b0ec41da8cc497572eac98a4c819902028464e5315a64e3d6664c8d13814231f262dcf591a1d2eae33a8d1318b619dc33c932726022eaa982c15f18c92eae8178bab02ca31925d5c6a705f6174c17c82ef078e33c468d86950d4e16cc351875505de1bfc39683b117562f9c5f185db1a1d4c060b38c65993202946644bb38bc227c25d5c6a30d2a0be417782c7058a0d2c39683c70eae2f7c5d5834d1765316e33c8c5b18ca3154050930098cb028c053932718e9316e62d8c65014619d49938ca298cb19d46374c5b8cee0bbc17d8251262a4c1499286950dfe0be417e933518e631ac62d859b18ca2bfa99ac62b260a19dc3518695014602ac99a93390eae4cf49938c93194e3244647c72d191d4cf69938c94a6734c147ac828715254cd6051932719414c967a682fb05f20bbc17e8c6b046e316a632c6eb18c94c5617782fb04a24c543538695052216e298ac6950d4e16ca982c03f24ed4c069938c56991f0be417782c5078e32541d88b99059a057c64752fb8a960eac07f87790d4212d297cc39301d6209a97ac40702654bce1cd83ca9b830c7c26885ed0de535e66e080a71af14ae60548e66a56f02a4956c0a11ba51a2646688c711263ebc2d1868909094a5673180a91b4d4a4e3c6878316cd4a460528d7c99af13d427880bc990f335c0548c86a15742ac1e5527f8ace156c6e1527d8832109c326526f80a602520e7c1cf0f6a0f2a778c13522990e5e29783971de115ce467888b0ae547b620f91eca4d7016c0985257863e085c11e5251863e3022926c5d90ba62b52912c4f50a4541a6266878d1e153c861ce81a2823314c408c4c4b989641a475c4c4b8e5e1cb477141c3838648ea581c0d91e412bf63c08afa95ab2b5457e85dd0bd6179c5814afd95fa17842f28afe95fb2bf42f68c4aa437109c01382689aff03648f3409383ae014c0494d4b9afe028c6a5521387f20a828c8c053232148466be91f5814635228dcc42f0866369a1f4c3e9096108868fa827504ee367a10ec221043946de01684832559455e8ab83f2910b11140c3855b1109440e2179102a35715e434051898e5640722abc57509de064c92391d50aae450c86f41838ac6060a7ecc1f91fb1461603783310c22) (ReplayFast.packedGroup 6 0x214635d835b059d204e23680c10915204636392228f3f32ac7cb82e88e6b13e42a646a9807201ca353c0ed022d1a1e3cf8375078d17fe3648a5c85cb1b2419482e48203040453145d781e22c0a28cc6131181045607684bd0229127635f81e3234208f2244c36f221d0be635c82d110461efc43088dd09121a1c39a42cb8146356a025c2cb009a012c94f42cb80e601d41208f34859315841fc931284c30aa41344067838e025201fc06704d645b4164803f04c2019c24e827104ea31ec74d8cdd00ce09ac351869505f20bbc16382c50cfe0b2a24ec2c9007e0984033826b0d461a5417c82ef058e0b1469e8ce9191219fc1368eb9059705c40b2875507960e0a164c03f00ce09dc137932b19d100fe033826b22da1274033803f04ee175a01fc49d0596019c13582c9058a1464303803f04211466033826b05920b14104803f807e31f2165c06704d60bec1778251059512760ed826100ce09ac01d92d3048e146469e82770bfe3212130c06704d645b424e85d900ce09ac17d82ef05920b1c13b826f04c233a224ec5d900ce09ac17d82ef05920b1c24e85190bfe31ec130c26104ce0b2c213925d04a117fe033826b05f60bbc8e98251059633822dac03f209914669958066893b019c135916d037609c403342cb8d4e1a5416285b3041502460a081a280cf0b2c5d580910cf61a7403391d7265e11a428c42cb85de024433e849d0cf61a5437f8bab0d3a0bec16385ff263a470c8b6824d0c8a16d456a82cb00721a5435482fd08d201ac2588499106a320c0548cce8bff0bbc17c80910cfa12741e5867b0d2a1bfc3518bab0eee019c2ff80491fce45b49918649118517fe048849d263a0b2a2daccd50152321224ec0910cf60bbc34a867d0dfe019c17d82c7093a16d4128931d23861a9c34a82fb05f20bbc17e85b9249a31ac0538c848b6b114c21b846b05f60bbc7db9333038a204224ec067012219ec17786950cfa1bfc17d8469093a16d47db80492666093482c85ff037a01c22ffc6950d52126417e806b1646340a2dac0910cf6102228cc2ef05f6024433d82510d2a19f437f82f90d462eac3bb82c7263a470c8b69323264a19241e3851910a2323228ccf7920c21e143c78791188d127633e8fe88123019c0488519191216d424e85d7814e31ba24ec2fb05f20bbc17e8fb700924584862817f230e330469b81231962405c82c8c33080e09340b1849c8b6b024428c8c8905f60be417782fd0152336228cc09100ce2eac28c867f0bfe16d44098cc88b6b02442ff8cc90122146463e867f1756345c03385d72032431414b8d0f1a0616d44248cff2192342a409c45305fa01543b58b1e8bff02a463e45b591720fc467f45198a3216d40548cc88b6b14642198bab0d02019c2da8d450c3217fc4098851814e31ca409c4532032101c032846a8bff2eac6a2807d00ce11a42bd85811a7634d46979361088e228c8cf8cb71a4e49244288c728b6b019c28c82f90d462eac3bb84530d5216d42ac846708d215ec2c09361233e029c2ff8d331a62319c6948d210eca128480c9161169e278c280905c8bff10cc39585ff166e22ac439850b09d613a46349161197d17fe6388d391a5a012480b88a3196916d603385190b6a40642ebc0a718bd16d6033851917561a042da85ff0faa175a2ffd179080e175e0538c708b6b0a5c03382f90d462eac3bb84530c3216d445990770bfe101c2008fe90bad17fe229846b08361f547fa85d7814e31a22dac619114e029c7fd85b508d640c43ea8c668b6b101c62f4519812231f21f2c8a510aa0fc2165c2cb18aa02ac63b42cb814e02a462c41fb8866048a048cbab00ce17fc048816518be02ac66440919756019c2ff901501223cbc01e8cf105f60bbc1258ce103f608d462f41fb858a2a1c1668cac81232eac03382ef202a10e422986a305f21aa417e808723e207ec010809101320a5c12c842b05960f141e3814d0b06059c3d290550a010b2e28c82fb1756019c2ff82ef05f20bf416585b519fa317475c8cf5262a33741f282bf19f602ac409867f198a229c75e8167225233da2dac2fb1756019c2ff82ef049616d48118acc8b6b019c5d585ff0d460be417782fd264a4c7c631867f07a2110c3bb85b5046a01740558ce919da330c396815f025e28ea2dac4e718de31cc3968beb13621d948918c69085e13bc63342cb8a320bec5d580670bfe0bbc12582cb057a2aaa28cc6a30d2a14643ae42cb9756019c2ff86a30d5233f462e8eb919ea33741f28cfb0cfe3af464e814d02ce3fa428040919756019c80a81fb05f61a9c04391f10bae17fc177824b0d461a5417c82c7012241ec70586170b6a19fc3bb875705960af45558cf085970b1c1628975262a0acc5b58b7106aa0b2a4bac2c7058a2a8455d8ac9155a2b3c566865106aa33f22dac6a70d2a16d4992897514e6316c5634a73a64a0ad416382c5153e2a7462f834d19fa33d466e83e519f525d699282fb0d4e175c6378d3d1a7e34941fd85c11e9e0ad456441fb810e0bec2ff82ef0496114c3538695058e0b1404a8fe70b76382c0fd89750cfe4c9449789331262316c1a68eb892eb25d468d8c5f19e20ec411a893292eb1a54351875719d2337467683b10e5a26ca2ffc4390d4e1a541778fb70092427c01b8e0b1fce0a0c14385bb03f617fc62d81ba8bff)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c5d880d51492319c56d8325104e07e407182e117ee1a3c8c78ad7119e29e43de80eb035631da06ac2c5138a072c19380d91afe42dc41381db040607cc6058adb01e2482c2f48129119a016c407915f24ae303c5bf83a11755033e5e080cf173e03540978b4103ee3f6c60a83511762036493a8c6715b507de0678b9f01aa3f6c0978b411826033c5cf8bc1180a1e4c3db837b1d7904be15d8bc081cb0e1c7c340d581aa2b6c15e8bc081ab2f040678b9f01aa07e464740d5819e2e7c1928c05178229240db8c1309b603544688f9b119e1ef43c9831b01be0d2c16f82e123f61b5460a87b717ee141483481631cfd037e1db8f290712045c5bf805b0b6103565e08c050f260c6c4e28c0917ee037c52484db0de21bd435885d9181604bc56d8aaf064a07fc06a80e5043a0932097c31b0de21ac460586f50bc6303c5618c6481bf2f0418d8c050f2630245fb89c5064e18e406f838515b6482c63d8c0b168207dc10380f1025e482c605831b0dea178c6078ac3055a2dfa1c2cbc106361e4c6048bf701be2abc60586b10de21304163c0f717fd033e6098bc1180a1e4c18d8c91019e30245fb40f7866203dc41e812c819f304c5e08c05191a29243c98c91226213045ff910119161ad418d82c7103a20e40dc80ce858f17644e282cf05a2076c11b80bf15b60cc48b888ba819f2f04645879306360edc5e0838717620b1c1c28c8d14921e4c41e82bd019e0cc456d4c9197823014609831b191623447cd879303720edc1c4838716fe2ec412b8c8f85762d02646cc8b0d6a1e4c18d84db23b206dc46388cf11a220743de8f9b059e0edc79481db07120e1c08b8b7f1762016c11a825715b62d041278f1b0c0e302a645c359069a2d04644cbb104ae321615a8b7e990714847ad4c8197820c5c60a885103c6302c36286030b6d31ae3bf879118d531ee604920b17ee302c1028638825f13040978bff00ea013c91b4c77817e038c08984d517ed31d619880f100d204ba639d29b04c531c63d891fe98df04fc1d1848898d73d1c60a48d7a28e235a634c4c122612e3e1be8fd891af072c524483d97820af456d82b516fe0aec5a088d7107a2e3c602877f23fe304c3c78c150c9216049a848d7861a31aa41ec83d1076232440f8bc1056a2dfc15e8adb05762d046378a4911ae0bd41928333173e304c8ec918f226230145fb84c917fe15ec85048d798e2087c12681f9173e31a446b4c718bb2183c3038c1318161ac43774c6f856a2dfc15e8adb043e0aec5a0833104ae2ec46388c69173e07e4637882698d30d346344c718662087c1a5837b173e31a66348c131f02183c60a824d03b62142637c121049531a688091fd0bb2076c126483d97820ad45bf82bd15b60aec5a081a918d20cc441e8c6b861e0c6c5cf8c1303f2183c94d4c6997820ad45bf82bd15b60aec5a081a914920c6441ec83d11af095c5d8483d870e0edc1a5834d06a22e7c7ec8c14904f07e48e8466f86560f1a28ec1c9203d11863ab851d08c21c4a1c9c0e901e60e4c41340dd86a20e1c3158293107a235c0d49318819f0c544e291311812136c2608bf714922ffc33792370dce03dc23880dd019e015c185934920f9319e12b8c6585622dfa631c32306e20f1262ec215042e229c5bf4393872629e262dc6c5196531665f99136813741cc04d4c578626480a62acc3b14c213246184c498d7e078c8904b118b5e2c42379c4db0de530ce1918371078d2eae372822b06152e3e3c88793057a30546098f8115b52e3688490108d073b8c8488e9680c7011408580628b4b07f47bf45a18b421a0c2d24b5b96b636aa3ebc0b10fad2e2e0918e24971303045d64b1f966e2c7a5bdc421222d2de6275827b2552142a5bbc21f114d2dd61a385a896e71df43db4b71831a4882032d17900ca4062206c40d2191137e37584de96df17547c6822d1e592db63a9874b0d01169e14486211e92169c96e4b6b988e31243c78bdc966f2cdc599878116612cde3c4878516c92c7e5b48b350f1e2d9a2d3c4f10842169a588c3230656083a56ac427004e0e64564c39b04d12aee1438088955b106400d808895571d3c147927c95530c547d447378e6e1d0c814474f8e7e1d3c81441d783ae0a6c84542e38d9e0b8a553c71320092a9617f82f104a115162a291b08b87086c32885c295470e2461b4aa189d2111c88f4a9f86d648d254ec0b1236d1e8e217872b255246223a6c621087e10aa39ec7a30eed16c610f824a817309dc05c8e68868f18a41a28ab4817309ac8b68621017209cc13784371caa470c2d88e5919960d142d490290e7a11ec0508dd3068e01246ce473d8856114c95644f7889e13dc21540b9817209bc72a40b984d6074c05c821100760d1e0538d56817309ac137827301720d1c8e791c30c42450439e43478c42394c1a3873d886e19321a3c1d3068e084401d80a71aa90d1e8e187170cfa3e7205cc43b0c4245b432692dd0e7a1d347298cc72052074c8e19127068e029c6aa803b01720842539d33b034517365f090bb20ad016602c85cd07dd298e145908a880b00ec202450789d210bc841872b0aba141c4554a5da12642ca211c041084526c6160838b1e722142412c6b51062207c46491fd046e482208cc6b30976046441286f092eb0cbc37f48918d6611b444848c3874e4222453c3a724d1) (ReplayFast.packedGroup 6 0x3b446ba8e4b1c5e00ac058810b018a1f744208be107dd128e24b8db108fe0f4c7738ed108620e8c6ba83d30b9a0fbe7778fe9013b02746ff43a387aa0f4c1f783a30b0215ec2568edd0946125c24a84931b6a370c07186cd094205840e6898313be3af41ad89a689470f541e983a30af612b42c083ef1da236c47738eef02be12847178483138d0e8e1f78419083e11ac20383a3091636c476e8497093b272423089ce892f057c0b384948917006c01091f888c30f541e984db098223fc8ce89c688931b2c2d943a387de36c476e816702be0e8c77343ef88c20fbc773802109164474224448b9dba0f4c76883d5095a3bbc250855b13ad118600d8021039611a403943ef884a10642c0816902c60fbc29187251d7a00fc2128419083e3474717863d00623be413f8fe50c323bec577844887df107c81883f502c605442c0842507aa00841e983ef037a467404a854f1da23b747178e4b1bfe122c77743ef82c605a401f85810036008403883ef03a20f5424c86d5226a3af471784610891122e85f90f522e9118676e83d31da20f54010841f223a4cec0c684ad1dde49b42508ea1059a260a1f7c427084a10649ae87df08910e8e2418e2e872711a4456438b85ea3f3a1c4cb3b1672130459f43858d264c1a1bec02506d6052217cc0e30a450ba6295852f17fd0b4e3d58974858f039c97888b4855b23047bb80e6846719243d3875a840f207c46486ef0b360b3a101c33116ed07de38886c30f361d5a0f9c521211d06de1ce81bf078906c61958fd483570dd43d78323253104c638b875c825f1b142d941178fc6133c26d8b46822b25dc3c7897282271e3c3c48b0c821f1e747c140eb873a0e6c04c40df88da045442e848a81bb06d408b40cf8d5e1e3437840578d5a1b243628b9f18160b04067833500ae2f0406f8adb0622078c06e8f5d0bb217ec60786dd043207249798b7f01d602fc096812b0726016c406915e81d7078c18882c105a6127440d805b072604c206fd1ff01bb015c3d98bc080af1b1460586c9173e1b0c60a830f00ae21440f180eb15b5015e06780571eba037c40d889701ba29e406780571eba1b0c60a86c9173e0c3c3628c0b0d26078c2fd8c0f0dba471410c83d9136246740778bfe81d7033c02b80e58c1e3d7206ec0cf00ae3d742ec86c9173e0c3c1d683350d8a302c34a86e101e620f491d8131017e016c06e80df8c1e2b6a06ecc5d0939015e067833500ae02fc06e8a79037a48ea06ec057017e1dfc3618c150d922e7c1ad830f075a033c3638bf707161ec460281b1076e20ec40f88671902483c1638ada80af1dfc3618c150d922e7c1ad830f0d5a0b4440e883901ca1ab43618c150d922e7c1ad830f05a21efc46e877f019e0cd43638bf70d2a1a4c37080f301ba0be47878bb107461ec460284b717fe3c648ce854900ae0fbc7928bab18ca2b6a06ec6c717ee1b0c60a85050f623012067c6c9173e1b1c5fb86c3182a1ab43498a49019e1dfc06f8bc1228e037441181b7035621846028a7901d62ffc25e881281bf1ecc06740dd862603041ad9147104620743de883901ee3aac7948bff14f2044c07584cf1809033e3648b9f0d8e2fdc52480c10d8630543568693019e2f048a3881b10463e14430810f01be0372087c1a9036e06ac602812f14f1037e1998adb05ea1b245cf86c717ee1b0c60a914710461ef440d88970d8a302c34980f717fe12c41ec91c5181e1a441588fc116fd03760678bc114921c1406f810f14f206ac06e410f8d922e7c3638bf70d8630548a3882310c2206c7c280c10d5a1a4c08781b7180a04be0758bff097a11b407684a3234614942818584821f1b245cf86c717ee1b0c60a914710461ef434980f717fe03ac60284cf18d639fa07bc4bd01da0ba2075c0ff0ea1037e067883c81bb1b245cf86c717ee1b0c60a914710461ef418980c10d8a302c075810f23fe17ec56d8c0f03c608cc36e89b0819f1b245cf8a4906261b1c5fb80c10d8a302c3618c151ed217640678c571042203c8ff85fb15b6303c0f180d580ba457a067c31306960d7c1aa8b4117620e64337825715b62dfc10b805d0939021e0678087182a0e040974087810e037c5cf80d518262f0406e8c8881cb481c53c40dd8f1e4404462882d01c9021e60980df173e03540678bc1010e0dac1c08bb1182a0e1c3c780dd104a3e1a06ecbc1070230541b58bb1070e037440d882d1f0d03761b58bb10702305456d81f717821e3c38683870bb21ad418d82cf05a2076c05f80dd01ee2fdc24b905303e6302a07bc6b517820c6c16880bf15b6235c7e38a4906622f0407b923b17fe29e425d81ad226507de5e0878f0d6a0c6c281816f0a363c3c5fb88db103e23247e39131149212ec16340879826037c5cf80d5019e2f0415e8adb178232145e0812f182a1e3c75e85d90d6a0c6c0438c0b04ae2ec41c3870d03e73e1c4188833103e2374167859b0e65021e10f864503fa41bc14a824d010e0bc48be80490cf20aa206fcbc101be176415a82bd16fe2b6c19281f92535037e1bd80d5019e304c5e0831b03e63054357878f0dde233c46887bd1f360af456d8325104e07e406c80e314922fdc26a81b301bd07ce32487ad138a1b3c1be846081ab304c5e080cf01aa30541a5812f8a3e04a63d68faa81e3192c83a40d586960c6c3c7835b06a2)) (q (ReplayFast.packedGroup 6 0xa646fc8f7b2032093a37fc7e301ee3bcc37f80f700423ec4945816525564c5c6d547e395ca4a6c38e91c28dff008420f86ff0532206a37fc02b0e0a20922fbc0f71a1e344401589430bee203449986ff07621b1446b8eb68bef19d456a85f700561f8c4a2877725161a3c2bd86ff10c11f8e01587810e0a250239ec39904d117de07b802b1cce0ed449983c907964bcc914437586ea0f4c3f180f71a1e3444015873d0bee235a40dc0971bf10dd61eb83d30ba60bfc17985bf01ee00ac75b83c706e91f8e2df80f71a1e3444015874f13763adc1bac3b1129103de1eb83d30bb20dd407b881b0c92208c41e87e30bd2179c4df8fc31269208e1eb83d313ee256c2e78fc30cca250415589728fc7206c3218649007e0dd42ec842708320f5c013801b083e0f4c41e85e910461b8c388906b0e9e3e7410887e312af198c2e747e38832006c3f18958904700fc01589570f121e1c4a489bb10452716108929a93770f5c1e986e50ba61d3c4bac2f31ed5255e1eb83d313f63f0c4a2494987ae0f4c4d68fc3126520f6321803f00560f5c1e989ef0dca173c2e986630e9e0bcc17f89f5078e1e244d5481b81ee0dd42ec83d707a6206c41e88db8cea173a41ec02b13ee27e42f6878d137e208e23489e6903703dc1ba85d900561cf44fb86d513f224fc3c0878d065627ec4f381cd1fa91cf61eb83d30e7a173a3efc3d707a627bc7e1893c8e7b0f5c1e98fc30cc625044a18781128903de2ec83d707a603dc2e982f30e090b4e4a18785128903de2ec8f990dc200fc1ba80270036262407b86490c863e2c361874f041a256449f82d303be236c4d640f78bb20dd401589f901ee27ec3c28f69135903de1ba89f90bb203dc4d68975073e1a3c33a873c81ef3e644c486bb00560f541e9830f0f220d6c4f38f5d2432241c4e68fc710461ef41da80f713b616c629f84ac892f1b8c388902886eb125c2d885d9107a49f47c583750ea20aec4a44751935e176c4d54375892e20f42d885d924fa3e2c4a48751004e006c10885bf06ea26c440d87de907b125c0158649107a1ba44ab84690f552146187885093634d747d891ec907b1d4414786490b62125c01586750fbe0ec441e91ff0f5523764f985dd138520f641e91ff13f920f6234802b23fe26c44f447518b62125c01f802b00361d443d584690cea20f446e8f4311ae1e6c4a4864912ae27a44fe89b1935e1e0c7d889fe92af176c4f2878d13e525264ad85db12ad235e213841911ad237641e842708320ec43ef88d78e9e0a2432647ab8f562ecc4de47ab8bba1eaa3a8d1ff0b63125c2ec802700361d4432485b10bbe178c4f88f992432083c2ef89cb0bca26f44f98425083211a44f28523046e141474b45b18bb2006c010893d0bba176c49a85b112811d4624b803f0bb2009c00d927d041a1d4446b893d0bb625043708f991f761d3c497832f03ca24cc46dc3591d1d235e2ec85df0bc627c47dd832f056e26aa3a8c9570bbe24aa24bc5bf0bb200ac3228643092e1f743a882b9128625043c685e1127622ee234893490cf030470e40df8182037a430c9410f1a24ea42ec5e30bca270224bc675092d1f8e044879ba682367c1368d9a892f3e543218645007e16fc0158427004e0f541e9879b10361f7c24b87e304de099c1a2883d0b523a4c2e08e9e907b0f4c68085c11a3120ce127825105ee16a2412c11512c9206e00d82731e5e1f8a3cdc79b12ba256c4a7878d08d22552409c3d707aa206c4cf89b306b21e244c688131401206e1eb83d506be0d743c0897d132226d4409c6d31f11203639989428fc70f4c6d185c11b5d1f7e1e98eaf0b823aea3eec3d7004e006c8ae86c50b711eae2ed89c08dab1b544fc479b92b617844ac475192b625642f1892a8e6724cc3c789408dab27dc3c789ac8c97268c4e0878f138518e62128025037a4bda146c9850f16263a015c28d015200ac736428d851a36c21bec42506f917360548db08b633d7403891188a931b3c10744a38832006c8fb8088892f006c913448b865642aa1f7c51b01b61252146c02b1cda0a340528dfe851b0fbc01591d323ee34747368d1b0036008407e8f2d1f6e101c76e848b1dea0a3475e83af135e125c717816d1dce15a423489a8892f0f5c20f83d3017e042447d80f5040604b449982f30bc6174c4d6428d87de101c77a8edd23a6006c9138171051a05ac77c8ee7092a4bd47508e2f0b36120c4e543ef9aea00ac0558e6c87470d3c4a6835312f90d3e1a7834d1291027620c801b06ee0222015c09d00560e8c013801b07a63b446ba8edd07f20fbc4db849d081242c47b28609130224dc107849713950fbe1e98ed11dba0e8c6ba83f9013a00ac00d802507de10242518549099e135408589e91c5e42c407345499dba009c00d8903099a24248588f650c1223dc10788f1092e2412251c3a307a6027476e8ed11aea0fe41f7840907aa467425184b7097618344f444a39dba009c00d89d7099a27748588f650c12260c107893913b2125e0f18ea087df26ec25b84cf137221a447e43e38832107c062d11908d502761d185810af603141e985590042107c7688d751b623b747738eef09d20f8c0bf8095013903162bd85810746008420f83d3029a070404a8ed11aea3b747738eef1c96484c6ff402b9dba11fc1d183d3092e36c4251815102c6) (ReplayFast.packedGroup 6 0x12c013832f084e4a64131404b955a00fc1dc82ab1256253c55684190036107c02580611a9202846a6806708d501ee03d81aa8557109c013801b039e2ad41b08fb3041106ae0d58aad00ee00ac15586ff00ce0e6c9ae9299064649140e7895b12aa1e1c1b6866912bd0db63c3878d12be043c4ae42ab81de25d4155867724650aae0d58261884e009c13141ab81de01dc1bb897504c21d6c2c08677035648cc0b38427004e006c14a826907320db458883c683571d6c20c801b0dfe059c8bc935d035618148d2426186ee03bc0e6867712ea00ac213802700420aac1cf877725161c7488e826086bf080413440ef81de01ee213802700f50bb6213802704cd073e5dd935881ef0f5c1e9895681df01dc07b929901de006c010832d00e2106420f8fcd018903de1eb83d312ea174c03b8681079203bc0dd84270036008420f80970ce20e7c43283c7065a01c47e680f7039e01dc015823b014e250449d92110f1a059c3ad8942839f008420f8097079201dc0158d631a9a1cb4050921102ce06fc3ad8925011a25da07bc07701de006c0108427083e1a041eb83d312ea174c338839f078e0cb403880971bf2028c6b740ef87ae0f4c7e189b10d01037e4a189c313e6430c4c640778cea19ec07780df046203dc00d802100ee37e40e780a31ade0b0e0e48070839f19ec07b807701fb37e40528e6680ef0084998867b01de037c11880f70036008403b82c323864a647a6832d00e235ba03bc07701ee19ec6878d1101de109c0138021083e095c07e874f224e3d041e440fd84ae01dc077802b0042107c93e8c5b01fa0f240338f4104020aaa07ec25701de49f462d80f70cf6343c68880df046200ac00d8361068a40945728f4d055635bc033846901f901de077839b01ee19ec6878d1101be08c4015801b00420aa417989750e9e0a2416188d706c20d1462d902515ca3d341558d6f039e11a403b42c3884e009c144826685570aac16189ed0f0227aa161c7870f1a2802155c9fd13fe1e0c4f440678042107c033429192324bec4d340ef81de0a2441e80df03e70ae44a640ef883203bc41e894d01be08c416182ed0f3619cc1558965155626b436e803f01ee18ac0158427004e099c14889ab0c9a07842c385a12286449c38b87e319be3a7c44789b502a6056c0f989af0ec6387474b89a50d6212043e0429187ae0f5430186430b5626bc4d98f8905210bb6013801b0b590b0e41e80df01de253411880f70056109c013801b1d6e09b474d915d041a099c4d786430672204a077ca790c92223445a8ac3107a00ac4d989af0f1a26a435780df063e1b6432289ab0fba03dc315825715560ea43348991135a1dec1af82c30432161c29f89190b3a269c1c7889301de0bb2561c83d155e037a446c83d01be2234557c2b312c9223607b81db0c5620f453c82051356168444788970c9226cc06f802b155626b4446864f0cf63adc7cc872f135e1f74770878d204215d44d44aab87ae0f4c3328f1e94f320f44be80df0462009c00d8a790c8a083a53cc83d01be03dc32289ab03c6292633d8e9a93774c240ef81e1130d252630286030c9522ee3c8879313f921861aa89fd0f2627aa41ec2bd01bd20ce25d89d6904b24ec3c591431289208e0608e1e903727fc3c289fc81bf19ec06f47e38dc2109c20c83d7083e1c5c83592e48fbb26bc99c89b486eb0eac7c1435f805626cc4d787810f1a26d42a189a8851f0ec41da8e5883630e6490d40df81ee343c688802b1036037c3a786490c863adc3f183b11299037e40d828f24fa037c7ca87dc81bf00ac07b81b106ea49f418682f31a1e0f5c1ea880d064a0cc41c98823135e25f44a686af0f021e341af89b513523adc1c18f911f121c7429f86d11066269c4d2805b0976037a411c78f0576256a1bac9b305762572147c81b03620c3417a837501ee18ac01583d30c8a208c199832506621b5414789fd136627cc4c6890b0d6a0ec42c3859d112a220c3df88c71f8e453c4e884c9117a277a147c1b110361914411833300560a3c1aa89af0f1a26a21aac78f0f2227a2147c02b103606c4322882306660cc41c9832501ee0d54147439392121e3c47d435587ae0f541d8872f135e25f4770878106aa26d44c8851b0dae3e22147c02b10360dd40d8864510460ccc36a832501ee18ac75b828f0526093c6d580a11bf20e4c4d5858712fa26bc18682f507a61aec2ce889511061efc4638fc7229e269426488bd134d0e4e07b802b00360ed41c98e66904706c4186837501ee18ac015893f101a24cc4a1893d1f320cd41d885870d6e24bc478859d2432225449b87bf1f8d206e0d880f70056006c010832f06560cb44a088f11036250c3c6893b00e235bc02f88ba9037192432187e3125506c61ba80f71a1e344401581b10e9e3adc1d886490c861f8c495894d12b226c49ae8fb11de6251c328895e8fc703dc6878d110e9e3adc20f841907ae109c8358027003609b474d821123861c5c7ce45f7884e009c94c873d078d06c62fb867503611bfe0109330836303dc6878d1100560f540d8882310361bfc1d887e31d6d208e07b8ef3036200ac94d824f203247fc6fc829912ee25e43c08972903703dc40d935d1ef5206e6878d1107aa1f8e5ba8aaa8dff00ac4da89b30f021c144d741b181ee3bcc01587e30dfe399c0d883b512ca))) (q (q (ReplayFast.packedGroup 6 0x3d9a09bc37f06f626cc318894c81ef012c07289ab03b6004c2818077005603dc4d986b703761cb4318894d026e26bc3c689a90a3626940f081f9126617a475b81e7135a17f44d184d10d1237020f3c5bf08d218520f0c9ab03b60f5c013801b07a625f410791fd1f8a20844d688930bb607762c385a2826f03dc0728013084a1064013801b026e148c36390b11fa6083a09bc02b009603dc4d9807703761cb407280130036009428d89a5026e3e647ae897d11f6039c4114137804e006c30792c081ef039400985030096147c29089a9134a012c4d581db004e006c09b80f7135e3e2c96640f78d7a012c03b802b0f0e13344da871101ee1d5c4d686cf0bb625f409cc689229d04de02589ab0d7a076c03b802b0bb204dc4d78787099a26d43448711229e1d5c367897c826f17644d586bd03b6009c00d8f810bf6183410789ad134617fc2c384cb017e168c42f848681cb004c025807700560f5c07281370a3e1b2c3ab89a90b661c444da87870c0626ba09bc04b136601dc01583d707aa0f4c0dd872d0e523abc67981370bb216bc4a486070c0617d449989af135a1e043c6831f04320f744da89a9134e3e2429f92fb1e321b744c84137936606ec39683d71d6e16cc36289af0dd63ac2072c1db0026012c03b802b084a10641eb834b01ca0e041bd81fd136625f449986bb06220b3c40e88c7026e16cc7b986c5134a148c23489af1b82268a09bc9b312920d544d7878d1b8226a428d89a481cb012c21380e5026e0d9c55a4137936600ac2138027003608247ca89af0f0226d42d085a481cb109c1b78ab480270394213804b002619cc4d9412f804e0aaa009c04b00ee00ac0978013026626ac341872b0375004e0158077025e1c74625804b0026128c4d5860f1266078c0f08634802700ac03b812f0e3a1bfc625804b11da0f5c1e783d3135e1e040dd89b50e5612047e286110c0e26b44d189ab07ba0f6c1ef86310c5a18bc4d3894d25f60dec1b5837d123225f44c88e4103ce077409b813900251206025802b135e1e344d48781136a01dc39281bb0e661cf44d589490bea12044d6473d8c62078c31ac94d06f625f2240c3f5009601dc1ea83d30b7e0f7430a89a717a23efa097c02b00ee1bfc625872500960f5c013801b07aa0f4c09789af0db21e04357878d037626d44d4872b0902176431a8a7d0e6625242d785f5063e3e244d6899104320f744d3853f25f63c6436ec919105623ea31ac611048e268c6b583f91da512060158077009606ec39589af0f1a26a43c089b51dc203dc4d685e108d2268a097c02b00ee312c1eb8355025e00ac03b8c4b004e006c8ff8a7c86ab009c00d86030c1e29f2072c02b00ee0394625848106f60d5414086dc86ab00ac03b872503761cac3c7881b06aa312c1da914502ca0db431a471d9d3a1cac74b46ff87a63b343958ec68b630f541e985b08dbb01dc251802b0f0a1e4439283d507a606ec3958ec71d2e47fc36e86830bf6183437f81e305a624ec49f893507ba16c449c46ff87aa0f4c4c2898f131225fc1ee85b113051b761e98ec707aa27944fa893d0dba17ec30689ef137a0f742d889d88dbb006c0108ee11eba08e40388d6a8903109c01386ff0dba1204199860f18e5120603b84a3005606ec3958e970e3a120431889bb12791c7674b8077094624ac85889ba8dff00ac3c7804b0dfe1c7439982b7856e256a38ec0270036457237fc02b00ee312c213802700361b747ca838f04211b76015878f0e4a109c01385d31035039621380e50ce701dc3ad86718702009c2a1c36f04cd039607285428c27161c2d188950f7e0ec41674601805627f43c48a01084e009c2e945f792ba0adc4a145d38b42098a2d6c6d30b751686213802715ca1c741334543805627f43c48a01117627ac010841f06b216841d48669043e150c04a82a88b4300ac15a811483572aac3348ae503561a021b6c021083e025404b86690a850b1e1638359857a250a163c37b1afe242c413829502be06cc1d88e5881cb0db41ac80e5058e0dec45a42c781ca26342d08333058e1c022cec0c107ba3882163c077094627cc00d80250d8e27442d6890b0b3a0b1c0608e2b0b3638a43098e2309a6270a2d6c6c713a20ccc1ea83d30e0a46747b2860113be270c4fc85ab89720f7476245a1931a01dc25189f307aa0f4c4a181e30b420cd440889d10e0a467474a89df097218344e145a187aa167436384928b3b242c00d802513a20b1c43344a387ae128a072c07707ae03942a4c6c50c0616ca072c02700360094858898d041e0ccc99b8f6513a2270c072890b01ce03042698e2286b3009c00d83591c02009c00d8f9522b90d6603b83d709020d64251c6c50b7512062138027116a0e3e1b3826686b30db44f9895d009600ac2138027131a1afc1ac8f1b03ca208474788930706098c1a28aab1d8227e42c385a311ba177c7b282d286db01dc21380270eb61b0c3aa871705570e041334261835a02346e940ef807e1d040fb407b80ba358a033c02700361b2c2a4404b8096128c02591f7009601ec979832b155601dc0778067079200ac013801b055647a44ad837912ba1e343c0895512be2b940d5c46917a2185203dc04b079209841b1921a80cf012c19792f3084e009c39e83ca8097012c03d832f06ee17da025c07701de01ec370860d0c1e) (ReplayFast.packedGroup 6 0x70a18bc21f23090b4e23b854480b3115c02c42c78062459a160c031257d0ade01892ba856310bc2af42ab88621f32148c42f0a1d0a3e13f92c2851b0f44947421784da2ff20fcc36304d1079e10b821912e107860c38e3483570e6419181aa83bb15040d141ab86c20f1a09bc3d5107d0456159897681df0af449640e587ae0f4c4df8fc51269037e09b906680f71b8c3888077807e40a2025c6cd07aa124a009c04b00ee00ac21383d7004e0f5400980e500f603bc06f81150356147c09b86e3007e450c3a0828c835717640ed8027003621840dd851b035620341078317129217d436a821903ba1e3c4e8898d09a20ec445841dd9316273c4fe86b90e5a018489041ab8bb20f5c1e986070c223f1432586d50356225444187bf118e07744c5885113f907763c789d1131a13448a741ab83561e3c4e889f30b0e1acc2d141ab93e227f435b81dc822b03bc03d80e5009601dc015842707ae06ac2d9868f0d96078440d8ae5022a0ac42d2880c83c301dc01580ef009606ac1eb85b30d96039403d878f0c0207f40f041ab81be03bc03d80e50026012c01583d7004e006c1e9820f04223f0c0fc878f0356218436a89f30bb616041da8e6683571e4c1eb83d31f86147c1c081ab13ce176c0f341f981be01ec013801b042203bc07280130056109c0fc851f070204dc3888ae5051b0a3c0a8835e83f30f5c1e9807b0036037c013820f1f8603bc4fb89f10b0e262c35f81db01ca00ac43089fd10a2208423488930f56168a0b7c3d71151037e06f816e83c30af440640df80ee00ac077801301ca037c0dd807b03fe07e4300878f13e218c44ad416f80ee00ac077804b0026039406f807b101a05bc10285f70f1e0ada0b7c861004e006c53e8581051d03be03d8077004e006c8ff92c1013f0f5c2a4407b8026027c03d88b502de0b9203dc09f01ca004c03b802b084e009c03d878f0f12037c16385d31401037e015851f06fe03ba03dc09f01ca004c03b802b01be01ec28f80ef8d9e3e8c09b40df884e009c1bd838e80f700ac03b804b037627f439680e5013e004c6bf839301be1ccc00d802100e201ea06fd1d102c60a3a04fc0e50026012c03b802b07ae0f54077859301be078443081bb0a361b5c14889fd1316206c3968f8906da027c74781e3051a203204fc16902e20a3439981e31caa366c04f8de2851b109c013828c8523037c077859303c2004c01580e510c2146c36b842707ae009c1ea878f0f1228047c4837d06b10a361aa826883c300ac07280df0026147c09b86e301de01dc1eb83d5007e1d040f0879313160a340f2895b052a059c147428d826e3a3c1d9834d1caa26740a8820083c300ac09b914313d225b40f082b11275078601583d707a63f144f385db03c219dc0f3c3b11d6d07868a18427004e043c1d28268826f04dc4f6878913d104de3c9878b13fd037e072801300ee00ac06f851f0d8604dc0f081f71fa624ec3c5894483c31b8400983d707aa1d041778f46826f037c36180130a3e03bc2c980e500ee00ac09b86a319c21d5c1c089ba826f1b0c37083d707aa1d0481481f70e2e0a340f18e8f069a265c3c589a081bf03bc2c980e5005604dc4c6830f0d7e07844e191ff1286037c0f185eb0bf6184c4fc41e183c23d944a141e18026078c0f0860d1d35078621284190bb248642348522826f04dc15e80e4826f03bc35b80e500561e44009850300ee06ec39391ff125e24ec16982c10a3611a42d88937126a24e425c86df08da121442d88630f821efc2cb885081df0394009804b00ee00ac1eb801b004a0f4c077813703c2128c4f98987127a1e443c289e513ea3f14307851b08d216c44f78f5d139626f44ec890501ce16720f0c80d03c227cc3c789f083c3181c09940ef87ae147c07792b1035727943c989f081df0f5c1ea86e1094627943c580ef13e904de0728013005604dc4f987910f0a27944fa851b0b6211a44de89d9139608c400d802107ea12e403080751ad104de072807700562f44251813710362b941588114826f00ac07282310f1e0d62072c04b00ee00ac1eb80e5026e16ec5e8813309461b2c4d789b30f02181c4da893315ca2aba09bc0e50026140c025802b07ae0f541e989ab007e06ac4d9851f0a4226a44d286bd026e24cc7e28f81135a26bc3a88787099a26d4371874103c225f48a788c70d123ebc2438139859a3ac209bc04b135606ac4d98077037600fc072801307ae0f5409c8381026e1d044dd8ce28273012c00981ab136614844d286bd0a3e26a4072850303c225f40f181e7135e13342f4813883cf039402581ab1366004c28f89a903c225f40f18077084e1064013841f0d861d5c38b8269155626b42ef8e9b0c1a11aa0f0c04b00ee00ac36788b50eae26bc3888787136906ae03b81bb01ca004c025802b07a61adc39687270c6225340f389af0db21e043c689b51352146c4d282ab126606ac2f4831f12ca085c0f08e8f19de165c0f1897d1afe23ec96288c5118e4be444882908557109c01382ab06d60df6134836d06ab0ea43348e36855703940098077052a0db40b38de9014a39620f3c04b00ee06ec015872d01ca004c0f391ff1265079e0f08e8f116a078c4be41e1837605a40b8873d1caa03de0548d9a81cb009c072801b01ee29f41a5804b135601dc0dd813712fa1afc0f089af06aa)) (q (ReplayFast.packedGroup 6 0x248c1ed82bb056a080c09981fd128d039600987b10302069c07289c113ba12e41f789ce81cb004c3da87b10efe0f5c13080e5134626e425d89b7026e3dcc24a897f0f5607fa130c0130efe131426889a713b6271c2f08137092a260c0ffc0bf06b62aa20d3c01b00420f4c0398907121223f42f090e2830306044e084c713b9060626484dd1371052617a830504a1027e009867908320f5420f83d308d6027c0d3814903fe0e7425684b101fe07e43b8819d0f4238dc1dd818111f623bc13088f4877726a44b68261123d0e9624e83a509aa133c4f443a592060e3c484439d831e3d84175c2eb1202151447f42eb85d6151426189c885d7275c26789c683ff1ecc3d281f9031f07fc0c789d709b627720ffc9031212130448041f9884a0f5420f83d3095a06c625880ff0aa506061ea83d3031e06d426d8dd312e6277404684b101fe248a0a4c1a7013e004c1ef83d707a63f1401f8021083e0e94230832b0f661e940a48aa504a20f1410f809703fe06d41bb896d055e25520a4c013034e0e9423087a50f660cac04f841f07be0f5c1e98fc5007e1094010802500b606c41dd81f9078a0e7499d83990aa605240c089231242247c175892687770cac213802718e507e60d383a508c2109c1b28ab483630cac0d8839b256a4a6a0d8c32b084e009c0d881f907890e9604f8e60834f106420f846b07be0e92074c315233644c204fc419083e11ac1ef83d3013e01bc204409f883e027c00981a70cf20eec01080951c6e03a490d41a7813e0cac00983c1036d062e1ea83d301fe12d2081c8351a0903a61ef80130cfa027c3d983b307820eec3d2832b0cf21dfc1eb83d31f8a040c0d3845720a2062c24289db13c624044eb89dd12d21c2426d80e911be11b2242c3d507a612b222bc0130cfa0f7c1eb868f0b66115a0c5c425083e062c2a944578026027c1e087a50656107c2128457036e154a22bc013013e0eec1e086790656069c08187a50f660f7c1eb83d31f8a0f5422b84ad13b6278c4eb89dd12d2276448e86510bb614bc78b4457865606da0d3c427004e008420f8e3704ae02548b1911d034d040e1ef80130cfa027c3d983b307820eec3d2832b0cf2109c21280270042107c24f854d020638dc12b809522c6069e0c681a7234d0ece1eb86ad0d5e1adc2d989f08207107c2128013013e1e9424f854d07821ecc195867d07ae0f4c7e283d507663ad422b810322961a3c7b181630931115e21284190a4620d478187311e19040e009867d084a107c04f87a5093e15341eb83d31f8a0cac3d983c1076605346868427004e040c94e43b387662434294890287670e9c009877f031e03a446288e10766279c4f6896d0e1211b21d9c5290a5606dc49343a793fe14a44f44103829a107c0108097084a004c04f87a5093e15341e083bb0cfa00fc0128eb5037e0544081926d1af21cc426c41ff920e243448181ff121103a619086f0813f06a4009867907ae00fc213802707aa00840e8809f0f6e0ecc37183ab01d20e9c292911d0ede38dc35586ad08ae2b5c1b5826288af004c3bf8485031e14fc28e86f1119e222c2b884f6874f004c33c81a9013e1edc0e883b301d2106420f846b0cfa0f7c1eb90a7224a1a3c2d98457090a14fc1d386af0d6e27c229fc321063226ba1d3c1a9090a063c009877f074e1bc428ec9af0a370ad44b943a7831e06a41e988cf0f7a0e9a242c8fb1206242447c88f509820d445514457802619e40e890a70dc606a401f821f06aa3f7c52c830d08ae23ec481890911ee23e4260927a88af06a40c784570832107c23583d3074f1a9c11fc05b0811063e26484c313d103a6009877f1202275c4ee89a706321abc26d86f1118a233c416888b0ae21494853833b1329027e0e881a90832107c23580130cfa1dfc1ef803f084e10941eb83d507a61b841998f610f42027c29184850e461aac35686c901d20c0417f83a7032a12c412681db0a92063c4e989c911fe130c28e418f8a8a14fc28d80ed121903a620c841f08d644640098679007e109c074824d25364b7a074c1d10352004c3bf81db047e49b47ef923f01d2063c71b853f0a93278c48089a7138e260c060835b175914fe29f85451392130c47f4545897a12dc481453f8a3a24344e9879f131d147628d89a5056a259a28dc48709ef26a4251c2b512d9121e29485051e05121619986e103a200fc21383d7004e006c1ea84850d562b5c364836b138a098a242c3332401069e010841f0fde069c10f809689030e848e143db8f561f7c4df85e713ed027604e851c85d70cac0ff81b505d507fe35780130efe0f5c1ed88e511921bb489885db11ee24140ff86d30b710f6e38480130efe0d7c477846d11ea0f6c537864f120214a43b3446d8ca24552175c70900261dfc1ea83d30642033c46288cf11c21ef406e86a701d20bac36d91490a4a193c32884b512d2087c919446188c206cc0da89a888c323ec0dc890288af004c3bf87e90fe220b44689205135e0cec4ce43df8cfe004a19dc70d070e0d4419d43db843e29c21d9c3d507a640f21d2c06f22310e5e497835b12650e4e2148666858309fc160406580ca47021c7c4cd08c10df619086f286db0f5427b4361873e1a1a189c3131f8d024e14d809286bb10bc8c44065915a01921abc35d06ad0a3e018828e86bf1e0c1cb41c3865a) (q (ReplayFast.packedGroup 6 0x7fe4d49143094507f635885db0ddd01ee04f809d00f6037a0f3c67d0261077e33f867b0eb5069e4d385291369060615e82bb01ba2e3c4a9852912bd037606e894482df0bdc18183c481b7036c08fc6cd022b0f54290849a81e70de41e4409f826e027a06ec3210a5e243a062c9e513d2261435880e8813f02743d7802a813b03cc009809f00360084062807100ea016c434816f030202743d887b301ba183446085b70d5a047c08a84b712720af44d34115927627944c289a90432177c0f18114823f027c00d8021018a01c403a809d0c1a205c00987b3126e0af44d2411586b62b4204ec181022a027c00d8021018a01d4009867d00e221a41eb89dd013a11a430289e91ee612dc4e7409d822a027c00d8941004e27c404e811f041d027604f8115128205bc2ef80f30d6e086400d8021018a004c33e807100b60ae415982bd023e256c4b989af131602740f18ad106960a520c0c0130cfe060476b411f818a027c15c82b3057a256c4b989af0736047c6314181802619e476d816f07a61704762416f822a027c00d8021018a01d4009816f127e27dc3d982bd135905be1eb83d30bfa052633c85ce822b0454079809f003600840628075002601c40b7867f127621a449c84c10cfa0f5c013801b07aa0f4c33c85cf127e06040d3814903be20fc7b9820e83bf24ec2128419126e148c2828f0482930f4c1eb86790b9e24fc49d893909821ba433e877f084a106420f85db029224f43d28f730a9a251449b8523090d069e74d8ea90b823a8a0c0c3d307ae173c49f81db1dae47740ff416f857a004c33f8115084a107c04f801b004203140388869002605bc3d2854d07ae0f4c33c85cf0302178c4f389fb13b614a42608ed483030f4c1eb8013018a19e42e7816f063e045407986af0efe016c90488cd101e060411e821903ce279c15c82ac8303004c04f801b0042031403a867d0f4a045437480f30efe01c40ed92f51dae069c4f282b903c606044c241a790d20f54260838f13b220fc0f1898282df0c7c08a809f00360084062807110d203cc03a805b1352269c15984c112ca033c55588cd135a203c10c85e3047a3b5c4d4842508320f5430289ab03c625f441f8523134a14147694115813e006c01080c508d201d2079c09f00360084062807508d203cc4d9809f06b103ce4f5809f1286004c3bf801b0042031403887a50f660cb450089fd046209840b78115078a0d2c0d380f31606263489888c5118e238440e8ba523fa267c0ef836312b9069e0b780130f4a1ecc4fe826113d628041188425083e154c49281af1ced045604f8943073604520b7c09f0036008416180c58026069c2ec81fd034e176404f8419083e03141e983d70bb219e42e7893f0f6211a44a085e11269052649989430bb225041d9831b0bb61bc449e88c723ba05bc40e81db125e052416741a7855e027c10281a7128619fc6b780ab014e028c6ee8e111b0205940b38ded0e623832157c09f040a069c4a182af0042107c04a86790cfe0cec0c589391ade02ac05382e11d1636fc0b281671d6a3c4c3988f1485c314a417089450f4a24ca19dc021223a35bc0558e6686431494294818b12710b86292818b127214a44a287a1214e250449884c1070e0d4461b42af8efe24ec3d887b5128224cc35782b505760c6c377892d125623144168257067624c2156c77f155626b44ac87a50f6627ec4fb86af24122314470835f12420ab45d2825713350ab629285290316276a130c9eb098207e44ef42318a4a14bc29489250316277a0d3c231057a0f4c33f81a708d2438c4d142318f6a069a0c0c23112aa256c4af920b118a23841af891106e60602118c323084e009c1b882e1052a0b7c347815f02a6318c8a58ac8840b19f400941ff8bb624f20fed11907a60f5c2ec86790b9e106420f846b0f6221744df85ed13ed069e33f83e283030c8c0db40d9840a036208fc01b004201c408f8b0282930e5c4a140e587ae16e47b685b281bb1b1400d802100ea01c430485b6813b0e6c04e40d987ae16b204fc0d9013e0f7c1ea83d3223201bc234890b13d606d406e89df095a12c407f81f9033a24941aa8977011a374c0e88fb106ee0abc4ae40dd813e03641ef83d308d227ac88c806f121606d402d83d71f8a27e41ea80ed098603944fe832101ba1fc44688149034e176c0c089f31cde1b4424c81630925069e4f5842508320f541be914f0d5a263424c82f9092506061eb83d50b82176c4f98f730da219d424c849302c639f20a4c9fd064227ac4e88c09026f1dfc00940e5a23201bc485801b004a3d8428c82ad13a226340608e2281b3027c1ef83d707a63f144e180d901ca277c26384c50972242c4fe881713a1039600d83d50042039206cc09f13860f5c1e98fc513f20f7c00d83d5004203641ee89df01cb21a483e8073029103664e183d31dfe23742f0860b13f9027e1ef83d707a63f1401f823100360f5401080130cfa027c23487b10f6a15fc2c18579095a039406c8073034e04dc02f8d68826f268c0d98e6081b30f4c1ea84ad0766004c3bf8331026e07fc0c089a31cc20c6c0d686f11236231c91d881d017e03640fe897e83ff004c3bf89ad1cc20c6c0d686f11242231c91d881d017e03644c481fd86b6480a0c0c5e11dad04de11883d313ee27044d789dd1cc20f740d68d1f1dfe) (ReplayFast.packedGroup 6 0x19fc15e8a29074a06e4041825701aa1bc446688cf0fb6222c2b880dd0506093c94d805b05e202b40458e3681ab262c06c899c80f703bc03d80d481df027400d8419004e1924044407b8372027400d8419004e02241c0823300f603bc06c898a81df1c5c08f86a30d2e06e418d8131118a23444708f9b056a0edc15e812e80f7027400d8419004e02241c082330e2e047c38383d5133a25ec03d89a12262231447086db0a4a14a478c899481ab06e404e801b0832009c04483810eba1b0c06a898b01b2267412b851a81b30c3c4ff834d227a20dc4708ba514ea14941d380d91245035604e86c30d5a036c0dc831b04c21bc446288d111c23e6c15a80d5023e0edc15e80ef0d2a1a34097c34d125e263c4b08a7504062452077c419083e258c498831708d5035604e84190036009c06d82b501120f5c1e98c6f04ae07947e280ee80f707e40258995096e264a013c0ed005601ec04e87a70f3a04bc01380d48263036c10d91310de21acc4c040d5813e027421283d5083e0bb463781d10aa6036c78c82bb01a9047e1c68387134103564ad895f12a224444a9831b0231019e33f8408804f03b4015809d07ae060404e83810c920a540ed812f01da00ac3ce87a7084e009c00d811f00ce083c098875d1fb609a43838aab01c6035415e894081ab0c6c11881f303ce23340d2880f13f6251406a890c83e727d449e89cb034a4942071c0e30229079e90581fd127d06961c688c511c21b6c15e80dc823f02741c08649052a076c09780ed00561e743d383d707a63f145c7811f13d227b44f2898513ce0c6c2ed81fd034a23141a68897132e170c12b896c823f02745c783d707a63f141c08649052a076c135812f01da00ac3ce87a700f6027c08f871715ae04c412b8f5b03a21ab428d81e5883e0f5421285531e320c6c10d86f1118a23840f381e5056a25e20f2c31b071a14a40f2876d139a19444b341e7856a25a20f2c52902321db449086511225047e0d481e50636047c4c3899913ea0d3489e8f9323f907964c589ff133a0c3c1a6913d1fa230f208fc1a906361ac408f89fb1312266c1a6913d1d72081c41d411f8d620c6c0d487250bb6161c0fe88c5119a231c46888e1112620747cd859f237207944bd91cb017e047c31c8993195623e20f2c3cf070e0edc1a688eb131e1c3c5d287690a5a149c891412f81da00ac04e879d0f4e027c1eb83d3135e26d409783810c920a540ed81e51356079c7e28b8f135a25f43a89101118a231c44b882d103a170c8e58965017e095c0bd8991026a0e44387833e83cf027c4d581db005602743d389af084e009c00d8067041e24cc0988fdb063e482c13488fb119a2aac02e880f22be26b20f2c09d07ae0606365867f1b4104be04e8427004e150c076802b0cfa03b4015812f013a109c013813104cd04be04f894d013a009c00d86cb0d9e1d1c3a18211148503b604f809d084e009c3bf80ed01be03a48a1826281db02747c0809d0efe0314074809f03e624ca074c3811f5501ee09b807a818b0ad415e8825125901ee03d812f013901ee01580c5013a079c0bc8135005601ec04f809d084a49543d3879d135e26744ff83870e1e0cfc41788e30db614941d380d98316277203dc0c5013e0274213802700f600ac074803f092e04bc0bc817d03ca03b409a80bf12aa26a44f6864906360e34098875d052a265c38381db04d20cfc555883113ce207c46491cb03fa261406c89e4825f109c33840ed818a01ec01580e9007e027424b812f03ca0abc07681e7129503b64af838d02fa02fc0bc81350636027421283390e1e49540c0882f229a0d3c7ed80e311e625447d28c0901da23144a988e10316149436d42af82fa02fc0bc8135018a01ec01580e9007e027424b812f084a1924098875d052a495438381db0302207441791cb055e0e1c19f42af813a25ec5c782bd1261060618d88e3118e30240c089a1071a1b6c2928529040b062c4ca41819072238c04e8387076e0d340fc8205174a14a40c08982840b263c07189d2825f027424b802b013e10944da812f02f204d40f2894d0c9204c43ae925513221c1c1c8833f105e238c5d281ff8a4a062c0d341e5817231e46c48737035b09d4734412f813e02741eb83d507021cec4a680b918f101ee374807a81d3027404f846101b61ba410d8fdb0efe06b40dc89a512fa06bc3598315226224644638c6f103a2644097817d017e03a416881db03ca0e8a097c09d084e04ba0d6c09d013e118406d86e904363f6c4d48985035a44c448f88c718de20744cb834d057647f44aa81db070207963248294818b027c04e86ad0d9a1b2c36186cf03fe1184157821b040a1dfc3a3874302fa02fc16181b913ca261406281db03ca0a544aa42c3935625f407481db03ca0a544a642af813e26bc0dc89e8840b00ac0ff809d0d9a1b0c04f8461043608142b580a91b6d081604f83b5135107fe04e86c30d9a0abc10281ff04c30e9410dc49d10d209820ffc09d0d860abc102809f0056037c0ff802b013a1b3c365809f0042107c3c989ab12fa450c04b89651ba6023448c83750c9e198c4d685db0436453c44d9152840b027c01580df013a08144d742af813a1b3c36186cd003600943a3817d01ce398424e886904c20ab64f484b713b909862668832847b030470c4231857a24ea102d1430a35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e00b86d703ab07548764399873219ba1dacb5916561e145ab43b3943e4b9c5a243aba0c21e0c3c68b0a874f11e401443a596ae2d543c78b2a8747418457e8af6873b0eac04f435796d62af4622878517b10d4e1cd8b1506ae2e641a98bae87370eb45c98b14872f10fc7be4391958a2be43c28afa871f29cc04a438d84de09cc6f043878d1a4bfa1bec035059a085c40380c8845f0a2411741f383e609320f0c43109d6301a0c2c18503c1040608084b286eb33e486b4373868605f21b8c17f06c71104250855b24590d7e920869f0a021a4c2dc435b816a00a21acd0cb22dd0d56014835188f602f21a7cb9b1b490d0634284910c390cfe27885a8867b1bac943421389d6084a00bc017232d0b8e30f82e2867711dc256433989ea06ba190c4f3023d0c7e0bf8f5e863b1cbc5ab431ba30605fc2a84319829e361218bc04d05510c56312818e8623357c2cd8d7085e30bc416f430f86de2a7a176c28b0c423d145ce42eb84e209b475c42cf88b60b3a171c4f9023d0b863988ebc85a3312c77342cf89f2188c08f426384c63542162c34320890b0e7f8920d20750abe310828925b90ab66a790ff1aa10a76277845d023d09a625089d484cb0c8c16f426382b2358a130c553247e1532119c3af167908c60409112845f0d14133422d834a1402009c0130b4d08a60098b8c843b004c62c421b802631d2107c013154d081e0099086840b004c46141ff802608a20fec0130bad0406009810083f3004c3a64069802601a20f9c013043907c600983ea828f004c0a341ef80264cb20f5c0130845079e009866c83cb004c74841af8026409a0d3c0131fcd06960098712831f004c896418b80261c520c0c013182d04de0099108826b004c7a441318026197a097c01303e1047e009842a81af004c06b4119802607ba014c013005104561a0829f04c90446276829c82070044208880503d503c61ad850a81df35dc13340ed846e4202063c8710fc2031a072c28715dd038e1518f4514c5037e39792a681bb004c246409ba1ca026a06dc17f033645bc71a40d98b7e1d9424f881481ab1cc45bc40cb819603545ec84bf17a5035626b84c5179d032e5de8bb909822eda063c0cb000a031a062c49f243d02b60098227045a00a204fc01320ca2fcc3bc409d87a213a483c407b87ca012a03bc04d045d012e21990ce80572d4c5a885df1521009e13882751d1d0096357831b0dde237c80d402185ea410200dc3111891004e009809d0f5a027c04e8021026e00ac3d389af013e008409b802b013a006c39c8745135210941eb83d5083e00fc3ce86ab0dce3ff44d381a700490086010809f013a031415a8f8101be450c4b6879312e5008600d809d07ae0f5401587450e7200fc3558521004100962608d2a804300ac0128021013a109420f86e706120c0c37086e31ffa009c0258985139227b44eb89e9061e44c408c88c5123e20b463781bd132e068c1a68ef0809700ac37080250042006c281809d0372012c18d85730261012e212841f1ffa1b8c37083030dce27fc4ee80d50a5212240a88cd2804f1b84373821b055a1272012c025004e1b9c3708102804f027400d87390e8a01da012c01b0a420272010c09d00361ce43a2874b013e0f5c1ea82c50d560bdc1718fdb08c21b84373818f02c6334200dc09d0832006c0138089004a0b143678b8f092e008402582bd1289012e0108025013a006c20c802701122e3c118809d003610640138089004a1b3c0108fdb171e038c03d804b057a24da03dc2bd11e1012e04e801b0832009c0448381004a1b3c076802101de1d7438382c5092e2e3c18c81a518120af404e80250832006c0138089171e0e041198940804303b404e8025058a1b3c24b84190036009c7ed804b013e11840448b8f01c60e044d4802111f6269449989b513220c7403d88e511921fb46048111135e02fc2ff40258036009c7a1809f004a027400d8419004e02241c080ad136a1e743ad40ad803610640138089013a19243b0809f004a00844c8897d1352027400d8419004e02241c0875b0efe01ec47288c903f2269c06c8c69135d01ee38783910ec229d436d81ff1231008604f89a9013a006c20c802701120e042128021083e31bc12b8095123225940d7808d1ba6053410089b50aa614bc6fb4025813a006c20c802701120e040128985061e03b401580ef04661e744f489ed0d6a01ec64182610de2231441680ad132e095c25140ad869a30f203dc02501da00ac04e89850f3a27b41c6801b0832009c0448381046627a435a830f0d1e1c1c38b8997069a01ec13080ad118a231c468882d103a3e6c19e82d1076e04d405f81a902ed01ee04f809d022a036c05f84611759009604e801b0832009c04480250efe03a2012c09d00561e740dc8027013a01ec012868f0e0e1c5c08f804b01b228a406a80ad118a23444708f9b076e03741a6898f0db629d42928529122a062c4c140dd93421b6c292852f0a52081448b40d9813a006c20c802701120e0411940c18b363ada025c1f900960baa056c6f122621bd435885d901ca261a012c07b005603bc04e801b0832009c044838107ae00941e98c8301e21d7407386c3056a19fc33c85cf015a25cc4b0896f12ce23d44b880c10bb638a2056c02b01de027400d8419004e02241c0807b19061d7435686c30cf2) (ReplayFast.packedGroup 6 0xbe01785ad080e19fc33d80a1089e15ec23587d5085a0a642cf844b00fe073c6d881bb0ace44a430c896b161e22943dd8319052900be01785710b5b02848fa45718142366c2b892e90b6e023e33e85a11b56368c6d88237011e17042d645b78b0e368a2b8c2990b3e113c2bd8b9b092a15c421b846b080619f43278dab1b4636c42e0856718464acc5c04571892a2e6c14c8d9b026636ac2b88dad1b4636642018b830faa434a282c49f0a0916c63b28afa820708dc225807f085e09c42cd8b970012040a2d7c2c91b6116b63758f548b4f0f442d344e18942211c43584e08b4f1cac5504279886209e22d2c50d21ee142a064c433019100be28180a1005d158e13f88a08a5f029403441f18ac611da003d015014a001c0558d4c800f37e401b864f23a605b40f8817104d637cc6f18df107ee001c7a19104800f170411b85ef113a200c297800687b7100c90f83db23ad168e1a98ebc8b43368c1fb8daa8b3f4a44034459d8ba23c72047c3f723c101a60178e6300d200bc2ce8df5011e028c6b5408f82be2f24203814d20e2167c2039071029a2f2433f8edf1d8e011c720808f1dcd167e7188efd1e061f5c726408f85321584047459d9b4e00be034802f1b1616746e98bc9019516766c58dd30b3a30ac0b6815b1c6a397c70c87d71cc9167620380cb8146355a017c1671afa01a42ce802f20fe36946a483f91b4500be6d285f907ea1604615867f005e366c123803b245e40b479d930325ae05a4065402f87ea30ac6d4816902c605446c18d85005e367a065c3f5019516760b380692422059c6d284070b0219ec61585f90cfe059c2ce8247007648bc8168f3b02024b5c0b480cb8392032c1e6c3cd1b6116762c08c2b02d20a546d88da9039e158459d454580e6476c06b44159b4a0ff46a443cd8762367a034c64f082a167403485451bb2028c6ae804f23ae100c1e680d70d511516974815f1a9501a620a859d02da167c0348d7a83e3475c201921f079a30ac0f8406982da1514020864f0146351c02791d70806487c8f183cd18561aa47de80688a8b05b40518d470072013c8eb84030a8a478a2cfc4150b3a4ba40b692108b3b1054327859d0b3e16841d38fe08b4335ac0518df48b3f10546d3859d8b3a059c7f08d570146374a2cecd8b0b2f17e490843a7889a00dc0278403029a0e9a20ac4150b2e16746ec8e831b2239c473a8299007a1214797828b1d0916760b68d7b1b1a36546c7844b0532011c2e083f71eae212442588b90fb219648c5876102fe055c8ea81851b25165e20a816302be369a249c44f0a99105624984150b2e37d405190ad1ad5165e2498da7082b165c20a81671baa028c8568d58882b3db40b3859d014637746eb8dc5082a373a2ced0ad1aad165e6d18d7d1b1636ac2cb83f71b49165e2e0829908864784424884b11721f6432c918b0ec205fc8ea8da9030e05446c2449389263b1c7708df505323b4c2428ee28927124c6d181671cbd124e2c381671cce059c7348dd3092639822c3c5711b5515ce14c84168ae336b46d284931af9157e277844f0269154e1c290de8aa339840b38da48a931254610435d9d660d7475e454584463cfa287c4830a1d14fe74d8e45006a0f7e16684eb01620f7a18cc4eb063106b60d682711ca514be6f18bfb1bd114b643c8798818f120c1668109018d14ae0cf829f11d1149e188823715e5147627588288a37074c0498281250247ca28cc8990b8913ee27d811e85530aa485e45058b7e205227bc289055e004c0eb90a489b3095406b42ed887e0bb2263d1c31ef604d41d090ae867f0abc09a8347067d032613f8fca805f02c401a82cd113e1fdc3f080c909a6030a016c02f005a387211cc239063513063758b86897f13bc0d7441582161f0a18dc0b1059a1f12005c3d109d601f430c84150ff20a3445988430b82306c86086530016127c3b0831a89731d9440a44b58e3e12d2148d2650fce4342063c0c7052112d6390811e86fb02c41be42178b36085a251c7310fa21f3c2aa88732636418a24ec4710a450b7e17388b505be0c8c3478b72893715841ab44979fd61eda1f1c275059a08dc2cd83e289270a64242448d9eba42c47b38f5323290ade30c82b6890f166c84143ed8e5648e415b87cf082631b21dcc3bd07720c2a1d3c3ed23b60e9a1bec3f70b36085c11b837d1002200c420889d22e612ec2f943e18e620f4427582310f76210c43683e0890b0fdc20b448189d62e8223dc03304de021223bc4a11fdd11b612a8028820f041c0868e2288c309c413b8d9a88bf074c103445ba37e3fb49504457a4e621b21aac259031a09541aa811e85530bcc154442b846e166c5c84427909e22cc3294425a1e607b2211d0f115390d661ac8a9c883f166c06a44198d262e52208c1a51eb50fae08f866b07e50f9622f81ae87c74a84457800687c3084c87b850c87bf03243f3850c87b7476c0f843698d9e0da21ebd1390eea1c6c08f43d590de239a1d9c4f5026907a6853902103d1023e225818722ee0f840474117822e0eca1b4c71706d21d621e9c4811c6d036e0c980da879f10c49714213885e084a077c42901dd00963c4802480c70fe4031422f8c5208ba1b0c32306c10c4e3608312878300fc31e40d5885e0352187c30f20a10eee3bf8c4a80274c8c0094063805a018a1dbc6d1227d)) (q (ReplayFast.packedGroup 6 0x72c8c044df811a059c06544bf811a059406544878146357a230d0150119105675e872b0ace309c2418e1e87bf120c1ef43ed84e2121a167cec907ee3ba20c2c27902233d2c8df41039ada156c6b5408d814202340c286770222032c0468103011648446d68dab1b4e15ec33c8db10ace1cac37583ed091a0b3c2328c0287db36ac6d68d9b14f604cc11b8af31ece30ea167c48d188a0b3c3ad87550d9a05845cd8c24822310d4228808d097e040e0c28da31b52032c8ba884710d6040c6d382a11b0a19dc6d48da31b56052c5cd84df0a89040e6d48da30a8a032c2b0815102223612046c0cb07da040c046867707ea15ec6d384151b564ba433c8495173636c43ff9096811b0fb404592111b4e023433c85671b61040e1f680cb1b52040c27286771b5a11846d3855b082a29ec09992e91b062e6c1d385070b0636c2272c08b2422232c90f410387da369c6d4855b01164844046c0cb25d2100c24a8b9b02062fbc04682b514ee071c5da43ed8196022c2cb43a7817e120c2a4418f886a063a0d0c27707d9061633b85a0820717e420191d7092a19945be40cb819602940178e6a819702940658675014a068405281851cc639a42178451074e10e408191bd035e405472f8e5909ce43ac22280470e624a8445288ab108221cc2d2428382d60a0a081c4390a76100c0814315890638620c2c02f014a39ac1d3843d062a0612098c679026213942a6838508e2437a0c2c185014a068633b8e66830b028c1d3817102da022c0ad81a1014a38d433a85c308a2176421e81af202a13c42898517026638cc25685c5030a374472b8e1b1d1a0df473945c5950a29fc25b8a828b87355c2dec16d1fc1137e1fb84de89a713d408f4485890a134c26e8a80845b08b408f45b786be047a2d3c403211914ee21c918123ae487c29d865d220d0a0e14181d3035e054c077459d948a11f22a2c6791b61040e22881028a1f19dc2048c2a8a0b39141fb8e3c89f700e4092833300e113962ba84ef207e4752242ca07140612ec502433988a210d419c44559fda440a1e9c483021213947fc9102820711ac33c8584805f022c05285c507a6115401b8f43005e02941e98455237a39a408183d30a0600bc0bb8fe108720a64052844b00fe18642178e5f07a2386424190f91cb2121427d84071ccd13ee9aa88ab10e6143c73285591e560c6222ac02f07c30294065410387a600f47a18102809f00f45e4844d0806013c2a2410387a60294051802f089601fc6ab91bd02a6405471a84eb1cd2396472a859f02060f447338bc91cbd0f4e01783a7814a02846c54367886e18848834319889e13ea18bc44f0631012e798804a85534bac03c4137889e04da017c0a1014600bc1d38f6d1a920e9c0178f6d0552022c327831685530e9c6a4808b005e193c142c03b050a470c7bd81d305520f4c1b38208874f00bc0d4808b06ba14121d0ce931c72221470e435d82ca18841458f452116099c33d814d0b7a414492082ec862f188414291c31ef6074c86683a1062e3c8a154c621050a470c7bd81d3219a0e84154402f805e0d740518d7086bb0d7401785d286bb02840459211005f11540d4808b005e020c0af8069029a0d741d38bc907c10e9e1ae802f029a022c0d4808300d2057c22a864f074e0f867758e2b1c8e2214766435d805e05940a6808b0352020c034816702be115422586190b3a19fc5e483e109d20d747578e21090617421aec4e9085e1864225807f07a2485c2cf886d06b90f8603f8ec91c860f8475a459d811606a4017808300d205940a6815f0c9e0e9c80a85c2805f00bc0508dac880b101c917402f8bae06a4045802f08aa01fc2ce867f080e10149178121014210bc30c85031b52368c5cd8db124fe169a2cec1a9011600bc01d84550c9e16dc201804f243e475c8f1859d00e516de04580a10b6d175e0d4808b0b8b0284034445588aa171421f844f029a0b8c0b283978c420e5a2e2c1bb08aa17142e9c14d02be022c05181a9010601a46a78d51090613ac2e881651ac5174621793550e622f5a22ac1a9011611522e2c1a90116115480a81a9011611548388407006e057c0b2814d0af6460404180690b863d0c0dd45c3889601fc30c85c31d6e3b2c72283e1808e0f822e1c299090a3a4c75783e31c41005e93b801687c310bc1f044a3885e128a287c42f0a1d123601d848c8b770a1482540bb89fa02ea0eac1a703a90276220809c8b3f10bc946409b88ba026a1e0c6470781115605084548b0f113c2bd803b009e478c201921f23ae492c2358b7b095610dc34081950d3a3c9222ac50524220a642cf8503007615ec2278455048e101c33f922f1e7640b423592d702421f545cd849516fa2e0426b8b8488ab193c2c384550d3a475a2c3cc7d0b0d13062b384c08b0f00ec227864f18fe368c2c384370c423dec09b836d07a616a48734415882a36aa22ac405009e115401d864f0af6100c90f91d723c6492c8698b7b09563c9421b81950d0116b60d287548ae320d460f80e68a0b02840178d8a863346ac235408f8b823d52017c02f0142023c908859f0cfe49fc14c8da91b6213a43b283190eca167c274844b1b46128429988811172235433d8dac8633487c28291d6811f16b4050859f0532366c6d58da909d2156c0818dad011e487c8eb849f0b7e19f440a87651b61) (ReplayFast.packedGroup 6 0x16b2256c4ad09661a4c17a87028b3b486482190de89232e8411744558946137a207c45522510e362478491206d003e007840f027500be017838c8b3300bc8824597805e37322cac02f1bf515ce0178c9a8ac700bc6f74551805e372a2a6c02f1bc515260178de48a7f00bc6ef453b805e375a29bc02f1ba514be0178d7c8a1300bc6e34505805e372227dc02f1c2913e60178e0689cb00bc70744e1805e37aa26fc02f1bd113660178df289ab00bc6ff44b9805e37f2237c02f1a99112e0178dda888b00bc6fb4417805e384a1f8c02f1c050f9e0178df887c300bc7024395805e38221c4c02f192d0d561aa8a1d169a13545a1435586aa286c2648b4686ab12f425d8a2286171b8427d830a862f16741c442e18e96057494181a285430aec15e8a8f151a12ec54b42918ad2042401a848305210a663b284470aca14da064c0c90f9221043e888b90aaa00c413f843307ee01f430c83f1088617046268ba1219e43248608fe50ca61c2c23785950b320e54345427b88ba066c9ab9242845f00bc6f841f988d23032032c0651ad506c625092cf1cb9051e02a933b11a642a4310828b03f23d1414d814704ce0504117830f214a49641af4065814601943279019036209ec1508f010a8a36ec0548e850faa0a62150c27b00ca028c0d89019052e193c21b82e1062e151420191d7243e424c8bc85bf093e0d9c150855909ce12e433e8dbd1d110c5e73880a9215a36ca170c4370c9e3b1c14cc45322ca40648eb84150cd6441a13dc27b0cfa3b9c03280a303620a6413d867d218a0f643278453086e0f5c770901925660b843b28ede85c317047db83d921e630e476f84a11da50b2e2348bfe85433a0405490ad1b710a6613d90ad252909ee0328ee2836319ec7714065805e01940d88df51cc640647db84070faa45e40e2803f00f234245b841b180ca06c404180691cc640647db8453009210e48e9803722ca057c1aa41b1805e37d40328e630c9e019431586810362406414b8453218a459413d8ee10b823b1a13dd1b90c323b1c76f8e4107a248720d8d0190806398c3ea858322f101960548da7005e193c0548065035237d42a281b108d240647db804923a600dc80a82550052307c23a813d00fe035c038929b066620d476941b1a032012401b9035043e405479f40659b4e474c01b84070146012480c806509b201ca051c02f1be90286051811e8117101c235402f805e0284045852f0a09032e13d8f26814b001c03440a38726011c2a6402f814a00ba03fd1bd02ed013e35084f9008e06c42a6404789f21c6408f402f805e01fc0238e79009e137a03fc02f009e01fc33d8ed880ff14240278047005e14ec788404f8a0a14240278165009e0a6406580a3089610bc02385090a0600bc03f8d651d86474c272867f04d63afc1709326819714240278047005e13ac27480a30872032a14cc509009e011c21c802f01460a6427584e9019705340654299a6aa22940518509085e00bc03f8ba11ad2139476240cb9ca2354c727840721a5013e0178e60808f142421c802f0bb20f8431582a1009e011c27080cb09d239dc14c841707ea0c5a065c3e1009e011c03f844509c217041e8842f053220a2023c047088a1424017807f0a0a15cc1fa90711daa05941f38eb0809f00bc0278ec50a12139405180ca809f14240178e6f009e3f84165404f85421424017804f05950f860178ed90a1214fc85683e08a8b013c046453f8a1214ee7b6835c87cf1704274842f0c321cc45d0828d10da210c459850b261a0f9a1eac3d50f2d148e6d785c11b55142601780a11b49141e219827c8a0b00bc1508eda89c300bc1508e7c89bf19ec73d44bf886a148a243d1250f6d09f6019804b84fa166c0258084890b4d547f691be88c3042c1fc84e117c104460888562883f16fc32a436b86d641140ba431b846a0c6a20ac45900aa1dac85488d30d3e0b4c8ab4405810213ac2cf42e18c562ea41708f0a8543028401782a1080a057c6d24405805e029473043a18cea06ea1bec0a91aad0b3e7198b00854319d40178ed90142029401785511c4636947308ed30cee059476b8eb107c6405474a40778b9201da0c3cd5f1ae235bc1f686791ae9032e0178d68811b13947f0402f814602340178d730142032c85682ce8197023401781871dee032c0518d728197023401780cb02be38b40b384e5029a3b940b28ecf1c923aec4428eed20e2405420382a11d3d0b460908404859f02340178dae830f023401780a11b5d023633a808c8183114421b861b023d02360dd867708c2030425f80cb011a10e433c82d102be140c24a875b08a2121c0c381af059e10540a682a0859f139c241842f0ab2053428482a110ea3af475b855507d9061e0518d4e8183032c04684390cf21184168815f0a06125425f81330eb600dc0a684e5018215ec20a8731030e0a847178e291c2e159c20f42a18e6210bc24183a0830f140c24a8ea120be3872060c503092a032c33c845101820fd4167850508d61ffc0c381cb03824b1c080848481830df42818495085e0a8424180c108d2105439883a187c614fa150ce211c4e0a8470b40c197ea2fc439880c086fb0e8474c42d188c2023433c84bf09be19dc3ad813306fa093c6b0868305a22c021bec0cb02be05342728e971c4a3acc7708ec706fa3902272c0370b4e))) (q (q (ReplayFast.packedGroup 6 0x354418f801080fb001423780351a923db46af826d1ada10e41a5801300ca193c229867b0cfa35bc1278d7507ae08dc397855d0eca2a6c586812915f500d61be80351ae20014009806508de19f46ba807d1ada0f3c2ae876507a901f633e900a806b004c032843100fa00142379355239222940048031015243bc6a78d571ada052c3b58d510902359a002cd6300260194327846f08a6318462f8005086e038c6a4807d0862027406c8d6d08d219ec33e8d6f1aea0f5c2ae8765006a02a430b8d570512075c08a8b5921460aec1de8bdc81b3352404e846f0cf610243b5837c813b10dc33d867d013a35b4869837c813b35d4237845308d61564009806509d21d9404e90a9265e467c14b80d8813b15646b7846f08a6359c2098d68806b004c03284e9088e11bc2298c1d00aa359c1e885c1084d00166b1801300ca35c400280351ada02746a4807d04ee02a46ab810301b907a60b08d4e8207004c032842f0c3211bc42a92171ace42a49978297083d02766b18005006a35c42378453087211ac20781590b4d00d62378453006a352421c854520e2169c2354035802601946b8842f0c3211bc03e803516f60b146a884eb0152355c923876b213a0a5c6b3876108860a3432b40358af60df2002cd7108de00d400285c31ad900166b18005013a098c6a4409d8a4a103c1be40359ae2358c23781e91ada00146a880110312355c1318538802335b41fa801300ca10bc30c846f08a6234c04a8d67008635a40f6810304d20272002c01300ca0fd4217861908de114c040800502fe234c04a8d67008602746b440058102004c03284e9088e10bc30c80111a9209dc7af87c91142001400490988023111c0098065085e1864654816b1abe353c01a909b1ebe00441e888011ace10ac2008d6e83d335c4009806508de0b146a881e91a9205ac10b81930521085e2378453012a00548dd41e984ee01f4237801300ca10bc27580a91aae1dac6b38ba101bb1f240b092391a9d004e0098d49067e004c6a480dd202a357a06ec46f03d235b42ab8d57075e0d2c0098d4902da353c615819d09de15d421a864f08a6076c166919301ba35c48ee82171ade099633f8401014222f42a984b0842f076c2cd8237158e099455941e9802635240b68d4f03d202c42d490151abe17146ab829921b635d43fd867d0cfe20246b882171add171600981671a9116a60098d49067f05c46b141e9802635240ad8d508027004c6a8815106f9004e23780131ada155c1be401386fa004c6b88433067e11bc229903103d219fc2e2809502fe048c0b18d4e83d307a46b180131ae210cc30c864f1aea1a04626907f114a3a946b341e982d20df2009c33f08de114c09a80dd0026131c33e8d6d086a193c23784531aea0f5c3b2867b1ac635d41d88d5f08de114c6b7824f046e2b3c1e481c901d60f1c191851702c6285c55c8f8f15d1004e23780dd1ada114c09a84f109e6193c6308c5f00260a2433e82af1ade07a46ba85a90eca357c127823715350cfe237845318c2317c13b826f04e635c46af833f1ac5172613b87cb1141171692d846e8b8715ec6ab85a70a8a14e221fc5c11885103e30c8d6d088e193c23784530ab2160c2c08d69081e35d4032876509d210bc60e8015003e01540808d6707a212844f0843e8b4f169c1be8d488b4f35446ab85a700ca13ac2ac829102d600f42e18d62852335a46a88d571a9e05dc65480e31abe35c421782908b8712147a18d708b4f15d42bf816d1ada35d414c8d4e8a7302a46a44413888e12842e090c91092211c45c887f0a6614e4209817f2236196a2a2c43908a6066c822831904be026227fc43901c913f615190130132007c0288a4122fe068a0a3c777033e051a21fd0b50a65103e2298bec880b01a41efc0a70a5d0bb61da8b330f162da2149c05b025506c622081b0813f0ea404f40e380d210fc071861f0526114c08f84ff05da0f7c07142938c3e10fc149873f0c9a0f7e7b6867b2481038e071817102b60e5a187d1250efa051e1d4809881c7188407141438572045a071c069087e114c08f80e30d261a9427e814300d23db421f8293244e005400c8453267619ec2dc830f04cd038e21f806908a6047c0718147028710fc0348453023e0a2c7a2826702860e5a0a3c06908a610fc9a6922702b2005428080950a7a45e433d840900d23db4229843f028d038e071806886bb2b3c3c18acc80d30a2c8e9806908dd029601e8f2e80d33db41ae80c6801b140c04180a4800f06a403440018002003429b814d000e14dc0af8508800f4054202854d09be15440038035085e1cc41ef84d8880b059429b40c7815614da003c001010600340344001800e193c2a280c707ea101c117800107cd001e02d800700ca193c2a2816b02a607c611784df0aa20f442218404818f001c8e9826b0872031c227907108d615e429b84d900b6019428484d50906103a063c00700b60194217864f0a8a186406384d9045e1114284853722d605344368ea50aa1031e02d800700ca031c076d0150a99031e21784d90a1215a414880c70aa2056426f40078c9e1514041850302da056c0348007080e30ac26c822f088a14242a8844303e10036055846e800340542e080011eae21243dc80ed0a9900062e090150a9a000400682370b36202c21545a5988a11a4608459f8d9a) (ReplayFast.packedGroup 6 0xaa433f90171e6e19ec29784b90376073c26a82b70a1100be0eb805b044e08ac1118077054a01342038fc90b9619ec2fd82990a5e101c0268305000e16042598f3702d200bc14a831683af016c113822b044601dc15284070b960bfc18288bd0cfe17ec15480072062160489d84b9000e075c22285610eca30d460284c5188d0aa62038298854b0194272429985fe0bec183830506ea0aa2148c537000e1112146c59d1ed248642568f5d2086456c7b3934505222f1c14687910f163142148c46900f2098a146cbc718821e14621428980d2040a140c405000909f613e82630a5d09f625c8275800201a42ca426d88d22932134c0ab0009098e053800480071cc430c8431239218dc00188a484370a8c46c845324c20a9404c818904020d2433b88be80130b2c9704003885e000c00490ee841331048218c3e83e32d5482183b4801710c400541a196b20aec5ee40e585e20b7a064c453023d012e3b2843e80270a8c809862501ca442a008c00700d24adc2974007809610dc2bd844f000e004c26c80c9002219ec0c3867d0cea11ac1f3822f09aa12e42e085670dd6046c61f825325662bdc15984c082370f9c7b2848d268a153411b8af48193012c00984048097012c009826309b2004c0a6852f04ee052c00385092472120c0a784548097004c2a880130192057c29780a70026012c26c40ed8cee0fc2025c0130192057c297826304ee001c281846f25d203b408d83e7009615340b084df03e21cc425c867909aa12343ad85670dd61692025c0070862004c019804b08f612e43e886790aaa0fb426a411b8026057c29780070cee19fc16884b909aa153430c872b00663f92076c01301924ba4117812102be15ec1fa83f721a63cac96383e70faa0b4494e40c98026165400980c9023603b41ef801300020f9c0c9c677097103b60038013014e14bc0b284df07c603b208dc0130a1103260098509000e10bc009811b0192120c23783e70cfe101c26a9071034214ba08dc01309b2004c003811b09be10bc27584830326143443b87d302ca14bc13b92388327001c39580130236137c2ec842f09d6020423784d5237a19e429784b904fa09dc2a692390b0e12443e4411b84ea0f8c26c854d0906405425192390a5d002e221800a800f046c0098209000e032600984d8800f064c0098595014e0014003821b023605a400985f902c615cc1c484df0a1212e4064822e800f001c009867f07cd086e33c8006832719f4003c11b0326001c13481930026058c0b4821b09a909a62af82638026165210dc509051e137a003c013000d064e227843509de047c30b81af0abe004c27d841702c6064c104c1670a5d064e0098505058205a42b1411b8026028a033c3850939004e805803f032615f422e876b033a491c0098ae307524122009c57d03260674951919108ba46d4923911d002a00743b590c503fe046c19a80130a9e019c5bd4195957e2adc1a68acc8027447400f801d002a086c0c9819d232219f43b58195218a12c4352867f083210249269071218a004c0538daa832b064c2be92a308ba098c3b5819d0b2246d48238195223a007c00a801d248e06740c991910aae07fc08d821b202a0c9c1048257050241140bd4263832615f4862845d0a9e106c88e805500ce45e211cc6c30ea9085e2cd8ef883bb077476e41e98c8a47720eec1dd014e36c20eece2f09aa0534725845302160ff40b281671d7a3b9c11c90e106b1075e22984d4830f11348b4412988a64314212411586ba1e443c58b0c820702a429740dd80aa234c8cf933b01fe077201ac5610dd61d9401a40d988a60f0425f409d8eca104a01ac469188e3eb47b2904317ba0af41c84005800a35cc237803508ca2bbc0098d6d000a35cc33c8d7501ba35ac2ae80d907421cac274846f006a119404e91ef1aae352480382ab03d1037606e8d5702d211bc01a8465000a2bbc6b940dd800a35cc33c8d75002635b42b280a91a92405406cc03508d200146b986771ade19d46af919323ba149a01ac46f01b201f46ab80350ff614e40098d6d02da056c1564035800a35cc33c8d75002635b423780d900fa355c2b280351ac60ec41d0872d0cee35bc43c87990dd635a206cc0051ae619e46ba80351ac60ec41d0872d0cee35bc33a80131ada11bc6b5875b0aba036443a855510f24a840c387990bce17a41518ff7177e0e6456c40d9802635b40028d730cf235d41d0842f25c500d60028d730cf235d41d080131ada00d46b5842f0e5603644558873203903660028d730cea19dc2379267030d02760028d730cee35bc33c8d75074219d40098d6d015235246548d5f062209c43d1403588de01f401a8d5680fb114c8184035815205c46a4401388de00146b980351ac6004c6b5807d1aae02a46a4816b0a8a0a4203ec46f000a4a946b94035800a35cc23792a5000a35cc33c8011069600d43ad8d75076235c413a872d08de355c1e480a9166613fc6a44035800a35cc2378013831e1984854850e8023001433a8d72800b11bc2298005069600d46a48439002215140098d7105c60e5a009c01300ca001423780351a9200442a28d5109d60204217873126aa22944558ba110e6359c285876b1ad215a46ab4011806a352421c846f000a004c0328d6d088e01f46b8861904ea10bc9aa82b1114a355c207814d22f2)) (q (ReplayFast.packedGroup 6 0x1487d807f02e902b61518000804b001c05680cf00fe000400380ad019e009422e8095002a40347974025804a001c002810d02163862076c4b7141d0096003812b000a1254012854101da02ac06240ed800a292c076846918e228fc2628a5281db28340308469147d00960008495019e02b4003817701c632a40cf812b08721174292917923ba03b45268a4f2326283407e84010cee19fc306804f14a61ddc52b8787004903f671985691ac100962f4920b118a23845d28a2d18de0d9452a8025146503b600080cf087245e424a8ca9000e04ac076919301fa0a1c0a140fd942a133450840ed8002033c21c917901c632a4003860d23ba04ac00291931e9a284c0558e32819f001c0ba80ad815a031e2a28000818b398c18a8e60815b000400383732089028e0ce84b0811b493c000408b800215d421a925b22f101de0e9818080d311247b990de8063001c0b940118efe0042017c77f000e47747198a4300232c845a8856f1112221c46488e1174a2d843d0810f0a962d745af8f75019d0036000819d185615d421a845d09de0992000c0010cf6000433e8675006200341ec80690a5e0f9c25c84d909aa17041fb80a7051a1bac0028011181a11a4017856d0ac20a42018c3e7001a000433a867d0972028c26c803109aa17041fb86eb0ace004401784690ffe3032017c0010cea1364008867d1802046c61f4011801a0f6401785d4801b000433a822f001a0044974827c80230044000867b01f9004600884b90cea0002008c22f089a193c2ec8001001a09f4008803907b500c6140800180620004051853702c6003202cc403000900c60818001001a05b40514001801a00c4297815f0002031c00240018b2a00c42979015006214bc8e9826b001a054c8de80590bb200040af859909be1cc403b84eb0aa101de217840b115621cc28585690a6d01662ca83e70062022c2974001806214bc1f0800109f203b4018852f07c200340af853b04d2003400084f908a2057c29d8439237a13840a9859709d60a0c2a4859b08b615ac33c8394806302a42ca803109b2003429b82910a9a13a42ad818502c2137a018c0a90a6e13640188161001900c60548595001a098c97482d100620f9c275829109be08bc2ad811104260fdc22b4031801a052c2a8400d80620034051403180ee09a402c8011011a19e402c80070061023626c81bb0a12120c04680590a4a0a4426a83e70ad2042488183d30dd621c41fb8857045e0314271408d80ee0234081407780ee0162046c0690116165202cc00d01461364222850900b212e413e82750a5e228c04682770b290236222855b088e13a413a852f086245ac4368853011a14cc3b280ac811b127c250921f045d016626c84450a120e8402c852f085e003424a81af22d621d443c808d0a6e19e433b84d5067a0f9a046c62b0cf21354395816509be1d6c81981cd07622f2a02cc277114500c625c85370b2a0004081400d8062165433d80310b2a016429b800d088a0f9c04685f909b219d411784b907ee170486488490f720a142a682370be21bac056c67d09a9023601882810b2900c62848059001a1114046852f0a6e02b425c813107ce098c01885f909b208bc86485c9108504c625c8619086609dc131867f0bf21354117828f07a2137c163815d0aa102b602c800d0a12023429785370cee10cc13b8031088a0f9c33c84d909aa15843758169010a137c3e883b10e5a14b2046c1670a6d016602c82890b29016602c83e70206022e000819280b302a4297800d088a136413481a902b616f42a88183045d003603b80a90aea113c21a852f00b209f4045800d09710166297806900ee016413440778a4a0a4202cc08d02e201362ba84ef089e10d4098402f805e00e41118227009a035c038402f8446016403c80ad086a016403b802f029211a42018305106a0fa425986a506da19742e741498806061a056c05900ee00bc11182f3060a01e420180ad000e12cc0a492ec835f079405140ad8146088c02c80790a12016403b80ac830f0bcc0a4c7050e061a440a440ad890614dc2b4810904d9016603b802f04460134179830500b64bac00381af015a01d401d81d705323c6425986930d4a061c02c85b90e0610dc15285990a12120c1d38bf109ae30b214cc05b243e0a6433c87050a1211f424180a28533173c15286910e0611f40f2c4830a11075e5bd8f2b00ee08ac17f8151097e122496f40ad80d602b4057840325d6001c082802f060a079415481d70a5e053414c42a982a20a6633c930a83cb01ac0568403035e4bac03b802f060a07940a88cd7017a12fc352816911b60e120f2c02f00d602b405792eb000e0c1420181050456089c17f81d70a5e05940a680bd0d421a9482890010b9d075e0518509088a10c4241803121d245aa0d7c1cb25d5063e099863b0b6d01de1118227009a01dc01c81e500e101de01780770532100c179822305fe0bec18392eb092a075c7ee84350b9e00dc228852f031e14440d7418f892a114433c843505e64d4c17f865d0cc60f2c0c7811f0a2a02a429f849b08950a662018223009a3c8c24a81d7086a173c228865d0a2e047a03bc02f009a01dc80b8495206211440eb85f90b9d075e3528691093101de03b822305fe0bec18390d725d501de1118078805f00bc0268223080e3f24113822b00ee) (ReplayFast.packedGroup 6 0x3402a818104ba035a006cc2b009a08fc33d800c831713bc1588da500920f842ba819d06420f4c0188039036e049406b8023031506de1f08435053a30ac02c803f09de15d41e9804905620c8404a819d007201c413e8f07063e0974199802908ea15c20b7c007056205bc0758031203e0f1401c83ec82df001c1f1843502e600fc1ea82f902de0cac1e281b7073e475217cc007079215dc27782f906460d841a043d5800e0f241978865068306dc1ea416f800e0f8c0b98435053a0f240b78341000e0f8c01083e502e610d414e83c91b4a0fc4020903b0b1619fc03443f1800e05cc1e4857702de290c14a838d022d0fb6195807087d70c0c6d743e9800e0f9e0558d8a87cb0cb493543e3800e05e2123c03b048e07c403a43e18556012404b43d7809200e4236809686d711a418cc0490072025404b82e180ea080c002425180b20822127c2ab02a219d418c405b80b60942125c05b049501ce02d824e800b01cc002407580ea0012038c071000901e603c8004824f049c002411d823a0012092c1250009090e121800480df01bc002424984920012120c2410009091e123800480db01b4002406b80d600120f8c407000904860908004806f00dc00240398072001201dc03b000901260248004802f435400b41ef9ee207c2026c1ef0099085e28b8216813b158404e426185620982148c16905c109fe1b5817c81cb4c3c0724229856208a20d6c2370521000e13f8002816b06b473440b3816a02ca023c04707ad0a26370828884db17f413640a1886a02821efc55b262100061568000874310841d0404f8562013a1d3c63f074d0f6e158873487ab0ac48044073809201ca03ac04900e901c6024807087a70ac47fe43cf853e48a21e0c055055a0fca1dac3111a010e466cb82711b0d0b1e3a5815d21be11e423a82c687130974014430f80aa0aac187436780b6018402f8a271412288c245878914310c661b381850622015416984f307e60e242dd430f867a0fcc23282d3220d06be21a8055055611e466b83ea828f0aac18786290e360322059c01d01660df2023c047028d06560d781948307060c18c42f185561dfc178430b8eca0b2a17dd18d204202620c1c19b0562060c12f809885e3027c00442df88da3cba15bc40105bd09a633d839883c310e40094129886e18840644093825207846d180390092069c155832105e20adc21c815f1e5e024c12a82590052035c10380c901a60344944830b0a7a15c476241e183c2057c1348e5e83c3368c094c0a9014e00140248039034e0aac19082b7006609bc1c88e5f000e0bec1ae81290242063413e830b1d8e3b147648e3d0ab6078423f83a9838220d21c8c1631cbd023e11d808e822b04541c843a78b16112219dca4715b1075e075832f0789021e04392bd03ad0376277833a80030374000409d813a0002187c30f00010e8627e8000828f051c00040c98192000203ec07d000104a609480008437086c000429d853a000206cc0d900010e76212800084f709ec0004399882a00021cbc51b00010dae1b58000872b14ac000438fa4c200021c4c4f700010e167d0800086fb0e3c0004375a4ce00021b9d04f0001026e04d80008027004c00040db81b60002075c0eb00010d96937800086bb458c0004093812600020f6c1ed00010d5e8c88000869b2964000434995de000219fcbc5000103d607a8000867b4cbc0004321a67600020f5c1eb000106760ce8000863f43940004317a33e000218acd2300010c4692980008607404c00042ffa14600020ccc19900010bee82c800085e7496c00042f1a0320002171d17900010b7e2e3800085a3473400042cb983a0002163d11500010a9e1538000858b416c00042c19fbe000215bcfb70001025e04b800080a7014c000405180a2000214dc29b00010a7e14f80008093012400040998132000204ac09500010ace79680008337066c0004189831200020c6c18d0001065e0cb80008323064400042b188ba0002156c45900010aae229800080ab015400042a99416018451842a5847644ac8f2428d87ca0002076c0ed051a0a9456f40a38002028c21242a5897a2baa07ec0fd054a29b43c88a3c854b1e0c3c58a3a85472dbc00042998ac216c2047c08f23c90a462cd827115250a3e00088bd033a4852076c0ed14210a3626784c315b903b60768a0c85130cd44534285899e3b5c11d8a8715122e2454d4283822e3b5c11d8fb5152e176c54a4281896a2b5a13ec00100a6087c796409f80020e7404f809884eb2c7c2d141a386120c0c0d1426d80023e34796426586ae098e131878d0f0e1e4c5f5426384c61e2c3c88c5284c72f9c3c18be8845f02e46c5422796ce2da43c68b58844700042198277024605fc8018262842f144c0de88348413297400040a18002114c2ba84ef0141079627485af1b5d075e2d28789177d06be02e8a2b145e0d3451d419f8002379c2c6869f0191042e0858e6083270bd486e41878efa1c64190418591a600020c1d045000106068548000829300040cb926282872b340308bbe8263148c6d1412b8e5e1cac75c411b8dd6170410440098eca0fe42508008821f304c02b86fc821b000402881970129042677a8109042e3ab2084c59b1d41040e00084390802424a07eca6714ca1e1451a40cf8152369203fc025000e398400080070156)))) (q (q (q (ReplayFast.packedGroup 6 0xec01a81ce8127012c21a82ab00920c0c1f084d304b211a40ab815b0556043421a857f008e00d4340809d048e0282025c04b0afe15d42ac809302b6173204dc03b01f5024e777804905560c8404a837d25fa064c18480ff01f2025c0498ed11dba38bc725844108ed024e1f0803f0556012418c803903d607c40f98070809715fc7368049055610d42bf8303008e0f84025824703e2024c30b842904b2097c04d815b02ae052404e80a18a3e00d40ae8a4307922c7a04ed1ff25b201e204dc2ab009215d42ac8e351cca13b41858e6a812710d42ba85590192139c7358e650556012401a876505961864734404b809215fc1818681006b00d407180a70095023e01c8070806b023c21d809b0cf619f41558675006a024c0b48ebd1d6e3abc758809d1d75024e01a808f000e05a475a4035855604d427383e10092023c04a817f052e054433d867d000e038c025834b04e6131c0b180351dde3a647748e271c860ec411b80b102761fcc15f4035811e05441f0843b013619d433d92b3000e0aac1ce80490642061c04a807d0b0219f4049817f014203647688ecf006a3b2a06cc441094203647248efb0ac2421206cd2e11dea392c86480b121ea4362050cedd1dae3b1476d8765076217040df8be48127023c003843b01360aac1ce8049064219d40c385810cfa024c7168e2f25c2388a049ce2101263a4a047c43b011e026e33d8250811f023c15783cf02ba157c3108753009219d421d82ab0cfa19ec1f080c9028e02541be839d268603741c5846904ca145c06c8edc811f0124071855f01360aac33d8053012a0c84263819325fa0934038803902e5012e02580490cea10ec6d2867b055619f41288095011e028405140dda5fa064c002807900764a6a06cd2fd03261c1441a40a39b56368c6d48daf013a36c2047c2ab0dce443406e80a308e20362025c67b1b5608ec1f3804b087608242348da50cfa0ab433a80471b6236bc003824f1b5201cc14c404b9b56368c1fd80ab0cea10ec155867d0546362c0238daf1b62001c2c0808f1b521ba402541978c66065c76b42d3a3660b4c25f41e783ce397a182c7a720850c0619a926a85d314c41748bf885fb13bc24942f981d60f2a177c03f05560c8491f809485af03ac55842b7969614a45b042b18556012404a818d07c200fc093803b03a60b1494b8028853f00e409080708537053421c815f055601241f08037012a3cbc0c6825504b200a41a880c8852701947844249a02a0dd410d40bd8556012404a818d06ba0c8401d812707c200fc02981d3058a48fc014869b0dc24b6c05e812107510906124824105810a3601c8121000909d616981ec8097170411d876500962c1c5f2832b00b5098614f8191013108a61d0828c841f10dc32080c880a7014c14d82b2840303ac1e182fe80b709f402d41278076049a0fbc669030d049e09380fa83cf0fe4730410b821638620dbc495026603147198ae0832f0fec762418b8872160c171867f047d062624184610ab613a42118e3c826f049407dc24300e1038606481290cc21a02025c7650b82012c3c98c4e81370aac1d9408b801a022c6d2809b01f613d421a80c907c20b8c0f88661074e038207dc4f5086a03241f0813701f60b8c0f886610d021e9c0704137801a022c6d2813701f715fc19c800d0116369407d80e081370aac0248095031215fc1e483e109ea10d4064825908d2198407d809a826f0f8427a84350192096417181f109ea10d406482ab009202541f08137007609740b7c13d005104de5218b5b25dd03ee1558435034a13d40648049012a065c0c483e10792083c3ab868d0d2a1b3c36182c504b2097407d813d0a3e00a403582e281f70cdc1aa824314850386006808b09ea10d406482ab009202541f08da504b20974070857f0cfe0b8c25f8475076e00a401d806b14862d6c5108b5109862d2a070c3e109ea0aac21a80c904b2012404a81890792026c0f8868081371a04123809b23ce474403c409b86a6367a04bc059062d022e27a843501920aac0248095032e062419083e1096612bc12880590d261a84352867b048e19fc15b833d0efa290c14a82e707921d5c7e0825f04e9003600683e900920232033c2b1009200e40d383e10402425434b86a1026e0c64231805901460f6a026c02107c900361f184ef000e10d42ba829d07a60034026805105ea0bf41808305095612a407d809b04c2013c0f38a5f04ba08a4014874502e6038486f400d87c613bc2ba83d3086a0a74003800d0116019c86f408b89de15d4249809703ed00361f1800d01163692060c0071b15025e21a829d09de15d4249871901821d241c9408b8aea20d421a829d09de0f4c003806782e600fc1c6404d87c613bc158804d0aea0f4c033867f011631f4162809680cf10d414e86250abe13bc2ba83d300ce12c402a83950d02100483e803f2221013600683e309de15d41e98435053a062c0b780071b4a0bbc2af8625026e05cc1c690df009a019c1e6875709621b0c8d48681080246b2026c435053a13bc2ba83d305de0e3486f855f1b4a01343a28229094e06dc5218295022d06de02082d70ae1013627782b1086a40e42af82ef0aea0f4c19483330dee1bec1148069091e129c8cc8a43052a0132006c3e3001a062a026cda5047e3d343198a8a801b001c1498435053a) (ReplayFast.packedGroup 6 0x1dfc50c8a89165601743c3878303e22cc48218b3280c31dfc0308b2b0f0e1e0c5988fd7166501863bf87850f161e249648b56803701f400d87850f161e2415e8a91152e1ea454c401b80220aac03e87610efe2a245928061009201d404a8039007601fc00d8b310f0e3dc40e28584803700441558b2500c2012404a83e101ea1d8401f877f05120b9410a822b162e2cbc2f2809b16560b8c3c1843705da08e43ad8bd10696006c596409b838a4b6203ec07900fa017415e82a880fb282402f8a8a80ef027c023c2ab008e1dcc10e86690a8e0262034c2ab086e19d4023406386e6007c181402d805a0c0a01ac011000e09fa016c01f0709004601680ab002100b6034801100da00d40348e691cc2004421a816d202a05c40ad80771c3200b472a8e591c6a02c411a82cd01861f943af88090f8e032c0318e331cbe100400082e280ef041c085406d814e0f9a034c06d002201f480a8077055600d403681bb03a6001c04d8435019209d4278801100fa01a480a858102a2015483f8169030a06041e0822101de05fc0c68de70d22058c0d780310932046400881bd01da029c11d8daa813701b401a8007013601540a88581202a0acc83f816903760614335822104b205fc1e082d32366058c1828031037a045a04dc06d002201f480a8077847e029c03b406d806a06ec0b3806c81273af475a8ebb05923aba045c1391c4501b6008803500fa47740368d9b00ee01cc0b48dab052a06b203bc01100fa01a46d780071b52369421a82ab20fe19fc1ce8da3013e00246d8406d814e0042034c38f0cee08fa018cda51c7e3b540fd8e228023004401a806900fa01b401d91dd037600c40b38169052a01dc76b81ad1d2901de008800700d200c421a825100920aac04a90f300fa01ac2c08077060a024a03bc01102ce01a401c8151006a0aac2c081bb02d2022c01d82950092025421a8281037e001c03b83530cf20392045c0071d6a367c70f82231c7501de01a804900620c0c34040698022001c0248031055610d42c083e1012a0c8412890f303ee01a4045809b00ee1edc10b80e080ef022c01a801100ee01c413e83e1052e06ec02482ab064200c40d38007218e0cac17f82491a1a0ed4688840d1a31026e03b8011000e00c421a825100920aac04a90f30b0201a404580938a4220d2045c03500220aac0dd815102ce001c6d28e3f1daa088c0b18e2280ef004402482ab037a0252034c01100920aac04a81bd002200c41f0815100e2058c19982b12535012e7ae91ff00e100c600881f100f900be0678cd0805708941ad92ea8023012401a804b01260aac01f843500a60b8c04a81f1002200ac017803109de0f4c18f809b00d100c60158011009610d417181f100920aac04a8093006a00c41be80c100d302a45ad4031886a024c01a815d07c20aac269825f02ae022c0548010805f01241558321012a024c0258031005e4bf2018c43505c601ac01a8049060607c434082ab012a014c1f0803f053a13bc1e98183063e09740928029058e00c2015c04b086a012418182e303e20aac04a805307c200fc049802b053a13bc1e98183063e096412f8069024a070c193803116da0e0a034c035009610d417181f100560a74313806907c2097c12c80490556025427783d300a600fc18f819d00220c0c34080590642024c04d807714862db414883bf051e0e0c46080cf146e315203bcb51036a2882015c011006a10d41f082ab012600ac0ae84d304be055c054808a805f0f84155843509a6055c12e804b05c601641ce803500920c0c0f88681012a00fc96a806b014201da015c04b086a0b8c02c82ab073a00440f88049064202541f08093006a0df497e80f9013a00ac0548da5005e2d446188a6104b212f40648517184100be51b81b500420ddc510402b80920aac04a837d018200d404981ce802300d4025843500920c0c17181f10d0201641f0829705560c8404a803f0126332c008802b073a01dc1be92fd01f202740608e3301ba00ba060c03b08bd02760248133025e00ec038402f855600fc21a80350d02332c0178077a44a134c05d8745206d00be01a92fd1cd600bc03b8c31184212f4530407780ee293c2618c1880ef133c25b8a5a805f39ec7378d8f00f63b5a015c035086a0c0c34082ab064202541718053007e140c292829d21be060c18f825904be1d2c1d3830d02e601dc0174011806a024c21a804b00920c0c17181f119961a0402c82ab0642025402983e1007e140c147802b0a4a0a740c1831f05fa0304313825904be0e34018830d077e1e7405c8069070600447348e6705aa43aa015c43500920c0c0a3804b05c60164147826d03e20aac04a805307c200fc0498035013a477406c806d1cce00d471980dd021a00d47199353032605747328295056e00aa086c03501ba10d47da82590a2e032206ec0b907210366025843500920b8c01a82ab007e0f84029809d03e20c8404a80a104ba134c97e8193253601c2050c4750051027602480950076074c0148205016603ec12183b70585024e01b815b087a022402482ab07c2025412c8255053a081c1be404b80920aac2ba83e1012a024c1be80f9009600dc16f404b886a0f8402582590a260322025c04905560c842ba809501264bf4025830306fa15fc1c58469006a10d434080790c1e011c28f8b1f000a)) (q (ReplayFast.packedGroup 6 0x174154404b8022001c30682f305660d7428080e0808f1dfc016800100361c0437e83350666011c008877f216219ec33b860d0bf60eec1718079067a001c155804b03820262025c25704b206540648eb109ce024a023c0110efe1c0419983350dfa0004003801b050e053c33d860d0bf605840dd8079067a46e40538da51b4e36a40c48d82805b00443bf80e900350006008801b0efe0144016828700020a2c3ad40018022012c03f877f0872011c033800105560124085809480030044025807f0efe10e402380670ab2031c055806908d200040f3808680d30044055804b00fe1dfc21c804700ce031c0ce8287060211a400081e700221dfc9a191ff067601a433d8e6902561cb472d40698efe42c43749219021e46643c28f4d1581019e21c82870efe00d417182651eca183408681151eba017407e404b802210e414382ab0efe161404f803505c609947b2860d022a3d7407e805d006e012a016c05100361dfc050802d006a01b4008877f0b0a0244062810d04c900d60088faa805b1dfc01a806d00fa0434033802d00d20a54123868080d30aac02480950efe01a4094853d01de099201ac27b00690286028801b01960374036803f05561dfc08386e30141041e1f080ad0efe04341558049012a041c132810b8a7a042a086c039007e0aac370804b03e20c62085c3e101f3119c07c41078556012404a877f01de14f410783e1007e0aac079831908c603e612c80c881e7004434686970ea903be01f82ab0efe192434081f1063203967ff82e281bb032c15580b300da0f5a048c09107c1032e06582ab0efe01f406cc2fb1f2200b2065c381018b004424a877f00fa161405880c5019630a43c28c2681971e2c3c88c2e818b2f345e58783178502c600880c501520d3a03ec01100fd0186008877f04ca01fc2c2405180361dfc8fb401b80220aac3bf801b00a201f4036806105f20b5c197832d00f201c401c807f0b0a03cc1138465013d0186008805100fa01b4155809b056600fc3bf80610dc6024403f80a1808e119418c409185561dfc33482fa80c3004400d8b3500a201f403682ab0136025401f877f0122149403f819d011a05e40308b590a822d3c0508b1f0dc20daa050c34b00da00e405f82ab01360c84159837f163a0284513800500e206cc3f58f6509922d9a050c039007e1ea409283ef019a2d9c0ff8b49097600ba048c01100a2006c3bf80610b0a2d6203ec0110556014404d809500361dfc21c8f6f1e5e00dc01e807f013e022c59a82bd00fa2a6c171861100e5022e1e4838b02b23c8203ec01108721dfc1558f2f007a01fc04f80371ede014400d82bd153611a413e91ff04962d04198836680a30aac0288f2f01420054058807c80a3001c00d82ab0efe014403e808b08ce027a045c03f05562cd415e8a9b08d209f48ff8b4116ce022c04880c3809202c60e080948123029c02f8c7f144e0cc417f408b800e064419081ed00922d3c05384c51b4901f6003801b05561dfc03e82a705f62d64030cb350f22018203ec007003600fc155877f00fa068459586e305f644bc15e833f074a0ccc548407d800e006c01f82ab0efe022c3c6879116622cd437082fb013e47fc232833f066a01f2045c00700361dfc030912f16661e4c15e8b6523fe2a62030cb69166a1e4c15e8b671f022a6a028c011000e006c155877f01d601441de832f06560c8c19681cd00c20244058912f0eb6289c5b38a9b163a190c02e84db0416022a058ca99144a2c6c5b2805d09b6049c045c29f01163a52048c011000e0aac3bf809125250186008800700360aac3bf8b5900c2024617d8675077501865ab912f16b1014600882ab01d6001c00d803f0efe014463f8da71b520bfc19f855d06ae0bec0e38b5880a30aac05380490139006e008801b012202840038061007e0aac0df81cd012a0d940288049014e31fc6d38da90772157418e8d9e81430aac7978015013b06fc04a409180220aac00d80eb0efe0f241c5809b012a02440b5807f24bd024600882ab01360254159801b0efe0be419682d7071603ac036807900e207c4232803901c201fc048406180361dfc03080f2813700540248f2f00d90186008801b0efe001c030814d06ba01241bc80a70eb636a43b286751b5d0186003801b0efe0de402dc01105561d6c66d84370c4208b200dc77f0036026c8ff8b37013a1e240308b3f014202c402d805f0662288a058c0110142119c7cf91ff16ba2cfc13e803f055601241f0809501c214f40588f3d040607147b786e5190e17745b140b18022012413e83e101c210a415581a523fe288c00281b3003200e401d824d064a2c6405885430eb102c600886930d9a14045a3835d0479028600884671f3e47fc59f827d007e0aac33d85ad0d1a1b3c15a8b130142012418c809500fe09042c240a180be288c1018331012a4544125409d8022006c3bf91ff166e3e7c04d827d0ec20aac5928b310f0e2cb47b885e708ce027433d81df0b3e16b41a58b270d9e134458b88b1229e076c46688c7109a20741ff831304960cc450c409d88ce47fc5988b25007e0aac76b8209032e1374262804907c2286459480950dce080a04dc77f0c2211a40308b2b0f0e1e0c5988f8b166501863c2878b0f122d5c7c08b5480371d843bf801b08d201843c5878916aa18340f7406180c2) (ReplayFast.packedGroup 6 0x39a2002c0e300da0012028c00500da10e41a44035800239b400280110cfa19fc01a8e631cb239a473387310476029c6c5901500e604cc16740358cfe19f415587a7006a069421c806c808f0044731403580223d6c81584491cce08ec0538d8b202a01cc7198e6115fe2bcc2668ae0800b396400d8005006a332c01c804906060aac04a83e1007e0b840f8803d257239a473585071ca900f601c8049026e07aa01ac0111cb2006c002808302f900160088049000a01941818e86800b39a402482ab012a05fc6c58439006e4054044801d003e0f5c71a80af019a13ac09d80050ff607c42aa8e332541007e0088177003b0124155809507c210e401b808904b2050408f401b800219f47364009895e0f02000c001003a00d4023826b00363cbc07180370012056405580b480130044155800104d6006c7978015012a00f403f801d006a011c004877f032605dc04582e507060d1421c82b304be032491885008013004401a801b000209ac797803d00fe0aac00a8095003a011c3bf808b08720024030401b800200d413582ab039e1e6c310812900360d0c133801f0282025200dc011006a00040e7801d04d610dc310867b0c9a0e1c3bf80090252014c1af805104de36ac11b8f530002007401a804704d60aac00d82650136015a00dc0110002007401a8047007e0aac863801b02ea01b41b54051800200d400e804701ee08ba023c01104d6001c01381cf0f3610dc3108129029e193433d835e804f038c0b2802705d63a7201ac035008e0004135803f0556014c13080510dc2021c17f83330415014600882ab006a09843bf800104d6074c033805300c6001c7b7801d007e017c132846708d20ae415d8051014e36946d38daf1b5231fc0f2876505fe368c5678245041100d6000826b1ede00d402d8047000209ac7b7801d05561dfc03181d300ce083416b826508ce01b412392350d01016e023800104d61dfc02d81d31c01016e000826b00b5011e000826b1ede1dfc0e9806700be011c00a803b00da0aac04a877f268600740e08264808f017c3bf800104d6074c0338053003a00fc1558069204a01dc1308087008e0aec15c8acb0f022b3a043c6e106520bfa03bc00104d601a4812805f0efe074c0338f6f21620074132846900da01d2034c05f0efe000413581d300ce018c7b7801d055616247ca826508d2181c19e8681238604a4034809b012a00a429e814480d30074155877f000e014405380a31b49017e0088053000209ac7b7803f05561dfc075805f00d20b5c195800705fe0f1c63f86970d36053c13b850102523452034c2ab01d61dfc000826b03a6014c031803f204a0c8c0fe81ab05f201c4133800705fe107468683b51a321b9c1788d0480bf017c01d406780c6002487e91de80bf00041358f6f002a01b4155809c80b73dbc01ac06d00750076008803503a600041358f6f003a00fc155877f013601b404a82470076030402d871706d23ee4108405b8022074c8e182670eb603cc1d38396806b0074000826b006a3cbc0718037015639a41388e54806b0074000822f039e02a401a40578a7a025201ac00104d6018c00e8001045e36942b684370e4a1dfc33d9043006a368c0558250806b36946d586eb1b5e1dfc1ec82a30a4616840fc811a803b1c94000826b05561dfc003801d006a015c0e78063029e04a4273805b1b4a017433d80a280bb0044134405b802200041378e951d323a5c74f856708621d94285887510f21e543758a4880af00443bf8001003a00d41a38053055609841358063007e015c079875505fe0b6434040578efe000400e803506de470a01ac011000e09ac155875b0f3610dc0d28f9d1f4e45441ae805a803b001c0a6816500b5006e1d583a280130aac03b40018022006c155877f0002001c00480eb003a12541bb81bf039207341e3866f012a07b401a832f009220d476a8ed31d62157406f402d802234346848c7f195e228c682401d8012006c3bf8001003a18ac008815f055603ac0038377037e19bc0c2829f0436029c6d28da71b5207946d1401d80221dfc15580eb1866001c0df814b0392025400e801501ce3d8c23981290375002600484670059012e0088dad1dd63b8c76c88a31c5500b6000877f000e0aac016804b01b21dfc13282bd23fe0452025c00908ce00441558001005a002402b8049012a05fc1ae8439086e001c0258bdb08ca06ec1468bbf006212542658bca809700040168009086e10e4025805700220aac024809502fe0d7421b842d000e11940dd828d0e563b7c5c58e4080af10e421b8467014e012e00881bb1b4a369c2b3906c801300b4000800700360aac3bf809f001209941318469010e015c025805100be072c51c87811479012e02b826508d2098c04387850f1e012c02f81cb14d5015e13282ab018609942348263010e015c02f81cb14da1e24534405784ca014402f81cb14750146132804b8556030a023c26508d20aac0238143009201e40e28094808f0af40898b0880130004016804700221b14363868f0d5a1a4c3bf90b10dc2001c155809f007e47fc0258051067e1c149a285d90cf60cf40dd839d00ae1cac7698edf1d8e3b94004806480af0cf402b8af115ce2c142d58ad880af0af45df8bd517322f7c5f181e304320f7428c4051866a1be403c8209032e0cec02b87851582))) (q (q (ReplayFast.packedGroup 6 0x22e008868281130004084408785560c8203fc011062901ee00084a480f300fc1624077802205e203ac0011d79000e0018ac680e3000c544406f80023be2035c0110b0901a60088da680cf00447724063800239b2030c0011da1017e0088ee080bb00440008ee680b70004717404f80223b4a01ec0011db900c60008d1c805f0044684402b8002392a014c0011de9008e00182be802f004474b401580023a82006c2ab012900260008db0800b000c21c82e30f6a2b02001c003075e004400a80090072012400181a90556005c04a80050cfe007c00680b300520f8401f805303a609740bc814101921194170807505ee0932006c0a90019007e01c82ab08723cbc80a825107ae014c05980d101a603342bc808f049a0ccc2b88eb0803300fc01e4017800602ac002867f0556012404a801500720f8400c8005007e0eb433e80530266007c346874705ba00ac01180d3040a1bdc00b402b8072012401483d704b60e0a00fc019000a19f409983e1015a0aac0248015007e000c0d4801f05ea0bdc0928319011e0164129815503b20df42bc846500720f84024803f009e1aac05b838906d9007e00c80530556012400a8039000606a4126870300e2047400f815506f9007e029803f0556012404a83e1002a00e400c824d00e2229c17780050af2004400286e3075a1edc96d801502d6000c0d48381054200ba00cc005002a00fc020867d05b6002402483e1048e04dc0f5868d255d005600180ab000606a400a8035003d0056002867d000606a400c92d5002900660088003035202c424a81b30556012404a83e102fa05d40a0813f00560dec00c402b800606cc0dc8a4d075a00ac07c83828057000c0d9838100330aec50d401580220aac07a8003035204b4193803f07c2012404a820300fa0c8497e80b1092a06e400a8005075a05f40a0813f027a00ac00c806b00620e0c12c80c90cfe119c0998adf174630848618bee80630e0413387ad1e5500ae1558049012a0f8401f82e1005201640f8858f073a04cc05d8255247a076439d40178e8e1b5a00ac01100fa0aac024809506420f84002803f000606a41d68247007612540d9801505c201641ce803101ea4bf4015812d051201bc193817d028204fc09e805b00521a3c3a3801703ea0e0a02dc011055601f401f803b009202541f082e100b20e7424a8003035205f40a0813d068e0752018c01100760aac0248095007e03ec038827d033205d200ac01101621254372868d0d321b8464392d50b66294c52885db149d00260558002800b000400182330b9a02ac01a40038022000400280151a3a3b9c004803f055600c4717816102963af400187c904f2029c7508049053e049c04a827d0581000e00880011d7a3b9c0038eef0106016c77c821b00063bea02dc853025219d4053801100023b9c0038eef0556012404a805d1dba05fc1b18ed08063002400280150576006e00880011dce001c77788a31db900560048083000a00fc15583ad0cfa005402483e1012a0634018805b057a006a02dc011007e19f41558049012a06f40418007053e058413e81bb008634147698eb11daa0b040938003052a018c76d404380220aac003828d00b20e740f8829f04fa012404a818d07c2160c33e803f008602f4232929b028e0bdc1998497082220d2021c67d043500c60418277039e345409382c480370044024835d02f612541558095037a06340bf83e10b0619f401f8007005a012c018801b04fa0b041998b23022e1a841c08fe3090d006e155807901da01641ce4015814e0022007c01104ee020c8dc8ee91c8a048c7144009800a0aac1d6800f02be10e40a6800900360b8c1fa829b00b6074404c8095020a059400a80431e5e095c2da818b000238bc7258ebd06363a8202dc17f00a30044000815f029a0a6c0c58e2f1dba3b9c1ac8e4a8037000400882ab000e160c7178edd1dde3b9c76884610185002600282d1002200040028185031a4054013815f092a06040a684390556001c1d682e3071e0164200819f031e3d340398009061e1a4c350912504b22a345488a9302ca06f414086bd05ce28241418285060a0e6a007c001002200140038da71b6236a433e81bb003601541ae8d851b4a156c1f5818502fe060414b842f09d2111c30c800f088e21ec45985352456127c2df83c0801f1fd40078230803700040028db10cfa06ec6d180511b06006c6d28011029636140038da91b4e156c5f0884310de05841098d9e80370004008800500a2360c6d18da71b62160c33e81bb085e001c6d484e918fe0aac02483e1053e369400d8095073a087c1a6855b094221ec0b08ba710de03c46cf4051800200440028da31b62160c0038da91b4e0aac05f8da5073a12541a7917a803701246d283710129001600880050556006c0288d8b0872038c0b58287195201fc114808902b2014c00a8e3506fa025417a817f049600440408e631cd2386472a8e651cd613ac217861922de08d413884470ffa24a442c4051814e006e00d801100a202e41558049012a00fc0028e63199639a402b83191c3248e43e48f3301b639944518e6080af004405c83e1052e07c402c8e671cc2397c0568e6b081a01ec732859321d60b6c0124051800a362c01ac439006e2aea002c0110002014401a85591cb2398c7368e6b0af239942748005090a) (ReplayFast.packedGroup 5 0x6e00b80111dae006c00e84331d2a00cc11b80231ea2021200ec0091db1006e00880091d4d00560418011800a004c00080030012006c0f080150af210e4171805900fa00dc797809d183e034c12a80d7011e014c33f9015049a0ccc41a8011011a00d486381e9000e007c76c8e951cc238fc7f98a3701a9006e0018015003600e403e401b800a000c004801700d20054046801b003a01640f88da302620f446d68daf1b0a10bc22180810a3900760008013000600342bc80e5007d006e33c8000802b006c00a8da88037004c001800d000a00dc7978255053600741038090802b0084009800100d2369400a8da306c621f442280ad1b5e432433f8daa802b00340018001012e016419e80ff095e1a9433f91590025002633e800180060084009800d00ba00c40008009006a00dc03a8f2f007e095c02c81f10b6a00f4028801500c615a4071801d00de022406a802a8003003400180130062000400a80a900c60634093807880030004054806280030084001826f00ba10c401980850f92214c003801b000200f402d8363051a0164030402182fe003200bc29700250036002800c8027000c1f040058092000e053800501560024031800702be00040028003002e018402d8461007900160028013000e01b2009c0a70042004c00280030cfe065c11f80171b4636a402283df09d2156c23081d30362360c3b08041015604046c5858305d1008600280030cfe065c11f80950c5604cc7a6807315a6029c53d4005800619fc0cb823f202a3d340024013800619fc0cb823f1dae08ec0538da5202a00160398004800701541ec80950c5602ac0538181030a021c02f80131b1610e480a820902663d340398e33013e000c0b58153014a013404c8021012209646318a1315fe14941878ab300f6471c576401380aa0d74003805f030a05fc0c08297014e005c04a862b002636946d58da91b0a0d6411d855b1b0605841108d9f0046403c1094013830a063402a835d00be0604055831108724054009802700f23d34039802901260f0c064825900e1017e053867f0012100421c805f05a20b8a02fc4010872040c33f806b05c5005e02f807f012a18ac02e80af202a014c00b82350cfe04cc04580730156000c0508046815f029c034405f815e017c33f805c815f025431585d9014e0fec0348439202a004c04582a500cd02560dd80a701c619f4004402980c60054014815f0129004600882928147004405e403f807e0b82050c2ab007e080204fc011036d027615583d681370aac01f831881330aac0eb402580220092000c0011ddd025600081dc80cb0044032409380220e62048c2ab06f9)) (q (ReplayFast.packedGroup 3 0x6c23d87d11032005c007801f824205840214017802e08dc011401d80060014032830300cd004e00880130152011a009c0150012008400880030016073c0098431003239a471a84eb003a015c45b809b1c31007600a8076803302a400840138022002c17b8307049a004c0548cca8027000c0048015000e0a7c0e7802c80170034001801b0032004c00e83b519760fdc00580a30345002e0008011076a00bc2bc867900163462009c01b1a22004a00ec01300350066004801b1a2a004e0098003001a030400c8079004a049c0c9401b8012006c76c801104ee004c0018011004210cc0278d051c7e13ac45b80191c45) (q (ReplayFast.packedGroup 2 0x13a42ad88a30222386472c80570135002e000819b0019001e000800506b90006000867f0022004c005801b000e10cc0074007801200540018001039e001c00f804a801f00240108011002a000c000800b0026073c003801b001e3a6471c8123003e3872007c0090042004400a80030002002c00981cf000e) (ReplayFast.packedGroup 1 0xa00040068003000e00ec0e9816e800f0054003801d0012033c7304009802a00240058007000600440e780191cd2332c72a8e650066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30633 : (runProg 6 (evenMask 217) (s30633,get4 s30633 0) p30633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h24 h34 h78 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z4732,Z925,Z925⟩,⟨(R u104 Z1850 104),Z5769,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2682,(R Z7153 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3755,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1126 85),Z5282,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2124,Z6066,Z2124,Z2124⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7474,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4092,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z5406,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R (R Z6536 u34 34) u98 98),Z2325,Z2325⟩,⟨(R Z3101 u108 108),Z7784,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z726,Z4436,Z726,Z726⟩,⟨(R u78 Z1546 78),Z5552,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u104 Z2476 104),Z6897,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z4960,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),Z5796,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7248 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3799,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u85 Z1189 85),Z5329,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2175,Z6154,Z2175,Z2175⟩,⟨(R u121 Z2940 121),(R (R Z7530 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z602,Z4236,Z602,Z602⟩,⟨(R u27 Z1404 27),Z5448,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u78 Z2374 78),Z6578,(R u78 Z2374 78),(R u78 Z2374 78)⟩,(R u121 Z3150 121)⟩,⟨⟨Z772,Z4512,Z772,Z772⟩,⟨(R u91 Z1590 91),Z5617,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2564 u34 34),Z6989,(R Z2564 u34 34),(R Z2564 u34 34)⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5013,Z1025,Z1025⟩,⟨(R u37 Z1969 37),Z5845,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2788,(R (R Z7356 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z475,Z3837,Z475,Z475⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5363,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2229,Z6282,Z2229,Z2229⟩,⟨(R u57 Z2956 57),(R Z7712 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z648 78),Z4304,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u85 Z1475 85),Z5472,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2415,Z6704,Z2415,Z2415⟩,Z3194⟩,⟨⟨(R u78 Z807 78),Z4580,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1648,Z5716,Z1648,Z1648⟩,⟨Z2600,Z7028,Z2600,Z2600⟩,Z3341⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3713,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5036,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R (R Z5992 u34 34) u98 98),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 Z2836 120),(R (R (R Z7446 u34 34) u98 98) u108 108),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u78 Z503 78),Z3881,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1355,Z5384,Z1355,Z1355⟩,⟨Z2245,(R (R Z6362 u34 34) u98 98),Z2245,Z2245⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7755 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z709 78),Z4372,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1527,Z5498,Z1527,Z1527⟩,⟨Z2441,Z6800,Z2441,Z2441⟩,Z3211⟩,⟨⟨Z896,Z4645,Z896,Z896⟩,⟨Z1786,Z5742,Z1786,Z1786⟩,⟨Z2655,Z7084,Z2655,Z2655⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,Z4937,Z930,Z930⟩,⟨(R (R Z1868 u98 98) u108 108),Z5776,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2687,(R Z7157 u108 108),Z2687,Z2687⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3760,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),Z5316,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2140,Z6090,Z2140,Z2140⟩,⟨(R u57 Z2926 57),Z7478,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z578,Z4112,Z578,Z578⟩,⟨(R u91 Z1392 91),Z5415,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2351 u14 14),(R (R Z6548 u34 34) u98 98),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u57 Z3106 57),(R Z7821 u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z752,Z4452,Z752,Z752⟩,⟨(R u27 Z1558 27),Z5572,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z6935,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z979 91),Z4988,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),Z5801,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7253 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z3813,(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨(R Z1199 u88 88),Z5338,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,Z6178,Z2209,Z2209⟩,⟨(R u121 Z2944 121),(R Z7550 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z612,Z4255,Z612,Z612⟩,⟨(R u91 Z1424 91),Z5456,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R Z6630 u108 108),Z2388,Z2388⟩,Z3169⟩,⟨⟨Z777,Z4528,Z777,Z777⟩,⟨(R u91 Z1597 91),Z5630,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,(R (R Z6996 u34 34) u98 98),Z2574,Z2574⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z5020,Z1035,Z1035⟩,⟨(R u37 Z1973 37),Z5852,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2794 120),(R (R Z7360 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z484 u14 14),Z3860,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5368,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2233,(R (R Z6310 u34 34) u98 98),Z2233,Z2233⟩,⟨(R u121 Z2976 121),(R (R Z7736 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4320,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1496,Z5480,Z1496,Z1496⟩,⟨Z2426,(R (R Z6721 u34 34) u98 98),Z2426,Z2426⟩,Z3198⟩,⟨⟨(R u78 Z815 78),Z4596,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1656 u88 88),Z5722,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2627,Z7051,Z2627,Z2627⟩,Z3372⟩⟩,⟨⟨⟨Z181,Z3727,Z181,Z181⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5054,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6010,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2841 120),(R (R Z7450 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z512,Z3891,Z512,Z512⟩,⟨(R u27 Z1365 27),Z5389,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2278 37),Z6390,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,(R (R Z7759 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z713 78),Z4392,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1533,Z5508,Z1533,Z1533⟩,⟨Z2448,(R (R (R Z6841 u34 34) u98 98) u108 108),Z2448,Z2448⟩,Z3233⟩,⟨⟨Z905,Z4664,Z905,Z905⟩,⟨Z1799,Z5751,Z1799,Z1799⟩,⟨Z2662,(R (R Z7118 u34 34) u98 98),Z2662,Z2662⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z934,Z4945,Z934,Z934⟩,⟨(R u37 Z1883 37),Z5786,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2692 120),Z7167,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z343,Z3776,Z343,Z343⟩,⟨Z1140,Z5320,Z1140,Z1140⟩,⟨Z2162,Z6110,Z2162,Z2162⟩,⟨(R u121 Z2932 121),Z7519,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z587,Z4196,Z587,Z587⟩,⟨(R u27 Z1396 27),Z5426,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,(R (R Z6556 u34 34) u98 98),Z2356,Z2356⟩,⟨(R u121 Z3132 121),(R Z7827 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z758,Z4472,Z758,Z758⟩,⟨(R u27 Z1566 27),Z5589,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,Z6940,Z2537,Z2537⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5002,Z989,Z989⟩,⟨(R u37 Z1914 37),Z5817,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2771,(R Z7272 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z411 1),Z3818,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1206 24),Z5345,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2220 u108 108),Z6222,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z7690 u34 34) u98 98) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4268,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1428 91),Z5461,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z6654,Z2401,Z2401⟩,Z3178⟩,⟨⟨Z787,Z4545,Z787,Z787⟩,⟨(R u24 Z1621 24),Z5671,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2585,(R (R Z7000 u34 34) u98 98),Z2585,Z2585⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),Z5024,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5868,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2824,(R Z7379 u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u78 Z491 78),Z3864,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1330,Z5373,Z1330,Z1330⟩,⟨Z2237,(R Z6324 u108 108),Z2237,Z2237⟩,⟨(R u121 Z2980 121),(R (R Z7740 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4336,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1504,Z5488,Z1504,Z1504⟩,⟨Z2431,(R (R Z6769 u34 34) u98 98),Z2431,Z2431⟩,Z3203⟩,⟨⟨(R Z828 u72 72),Z4616,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5727,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2642,Z7071,Z2642,Z2642⟩,Z3378⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3745,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1108 24),Z5207,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2093 121),Z6022,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2858,Z7455,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z541 91),Z4060,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z5395,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R (R Z6494 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3075,(R (R Z7763 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u78 Z717 78),Z4404,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1537,Z5521,Z1537,Z1537⟩,⟨(R Z2460 u40 40),(R (R Z6845 u34 34) u98 98),(R Z2460 u40 40),(R Z2460 u40 40)⟩,Z3247⟩,⟨⟨Z913,Z4684,Z913,Z913⟩,⟨Z1815,Z5755,Z1815,Z1815⟩,⟨(R Z2672 u56 56),(R (R Z7128 u34 34) u98 98),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4955,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),Z5790,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),(R (R Z7192 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3786,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u24 Z1158 24),Z5325,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6130 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),(R (R Z7526 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z591,Z4212,Z591,Z591⟩,⟨(R u27 Z1400 27),Z5440,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u78 Z2365 78),(R (R Z6564 u34 34) u98 98),(R u78 Z2365 78),(R u78 Z2365 78)⟩,(R u121 Z3142 121)⟩,⟨⟨Z764,Z4492,Z764,Z764⟩,⟨(R u91 Z1580 91),Z5606,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2552,Z6948,Z2552,Z2552⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z5009,Z1005,Z1005⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5831,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2779 u56 56),(R (R Z7310 u34 34) u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5351,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2225,Z6238,Z2225,Z2225⟩,⟨(R u57 Z2952 57),(R (R Z7694 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z634,Z4284,Z634,Z634⟩,⟨Z1447,Z5465,Z1447,Z1447⟩,⟨Z2407,Z6682,Z2407,Z2407⟩,Z3187⟩,⟨⟨(R u8 Z797 8),Z4560,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1635,Z5710,Z1635,Z1635⟩,⟨(R Z2591 u98 98),Z7022,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1072 85),Z5029,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1997 101),Z5970,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2831 u56 56),(R (R Z7434 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u78 Z497 78),Z3875,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1348,Z5380,Z1348,Z1348⟩,⟨Z2241,Z6338,Z2241,Z2241⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7751 u34 34) u98 98) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 Z705 78),Z4352,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1511,Z5493,Z1511,Z1511⟩,⟨Z2435,Z6784,Z2435,Z2435⟩,Z3207⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4628,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1765,Z5735,Z1765,Z1765⟩,⟨Z2647,Z7076,Z2647,Z2647⟩,Z3390⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3750,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1112,Z5276,Z1112,Z1112⟩,⟨(R u121 Z2106 121),Z6044,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z7470 u108 108),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4076,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z5401,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6512,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3093,(R (R Z7767 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z721 78),Z4420,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u78 Z1542 78),Z5540,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u104 Z2469 104),Z6875,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3260⟩,⟨⟨Z920,Z4704,Z920,Z920⟩,⟨Z1827,Z5761,Z1827,Z1827⟩,⟨Z2677,(R (R Z7133 u34 34) u98 98),Z2677,Z2677⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,Z4928,Z926,Z926⟩,⟨(R u104 Z1851 104),Z5771,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2684 120),(R Z7154 u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R u85 Z1127 85),Z5286,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2130,(R Z6074 u108 108),Z2130,Z2130⟩,⟨(R u57 Z2916 57),Z7475,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,⟨(R u91 Z1389 91),Z5409,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,(R (R (R Z6542 u34 34) u98 98) u108 108),Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R Z7818 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z728,Z4440,Z728,Z728⟩,⟨Z1548,Z5553,Z1548,Z1548⟩,⟨(R u104 Z2481 104),(R (R Z6907 u34 34) u98 98),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4963,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),Z5797,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),(R (R (R Z7250 u34 34) u98 98) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3800,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u85 Z1190 85),Z5334,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2193,Z6158,Z2193,Z2193⟩,⟨(R u121 Z2941 121),(R Z7532 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z603,Z4244,Z603,Z603⟩,⟨(R u91 Z1421 91),Z5452,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,Z6580,Z2376,Z2376⟩,Z3155⟩,⟨⟨Z773,Z4516,Z773,Z773⟩,⟨(R u91 Z1591 91),Z5618,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2565 u34 34),(R (R Z6992 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3297⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z1029,Z5014,Z1029,Z1029⟩,⟨(R u37 Z1970 37),Z5846,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2790 120),(R (R Z7357 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z480 u14 14),Z3854,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5364,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨(R u121 Z2973 121),(R Z7714 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z654 78),Z4308,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u85 Z1481 85),Z5473,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2418,Z6706,Z2418,Z2418⟩,Z3195⟩,⟨⟨Z809,Z4584,Z809,Z809⟩,⟨Z1651,Z5718,Z1651,Z1651⟩,⟨Z2616,Z7030,Z2616,Z2616⟩,Z3351⟩⟩,⟨⟨⟨Z165,Z3715,Z165,Z165⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5039,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2048 104),Z5994,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u120 Z2837 120),(R (R Z7447 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u78 Z504 78),Z3882,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1356,Z5385,Z1356,Z1356⟩,⟨Z2246,(R (R Z6364 u34 34) u98 98),Z2246,Z2246⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7756 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z710 78),Z4376,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1528,Z5500,Z1528,Z1528⟩,⟨Z2442,(R (R Z6829 u34 34) u98 98),Z2442,Z2442⟩,Z3213⟩,⟨⟨Z898,Z4648,Z898,Z898⟩,⟨Z1787,Z5745,Z1787,Z1787⟩,⟨Z2656,(R (R Z7085 u34 34) u98 98),Z2656,Z2656⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z4941,Z931,Z931⟩,⟨(R u37 Z1876 37),Z5778,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2688,Z7158,Z2688,Z2688⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u85 Z1131 85),Z5317,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2141 u34 34),Z6094,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u57 Z2929 57),Z7479,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z580,Z4116,Z580,Z580⟩,⟨(R u91 Z1393 91),Z5416,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2353 u14 14),(R (R Z6550 u34 34) u98 98),(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R u57 Z3111 57),(R Z7822 u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z754,Z4460,Z754,Z754⟩,⟨(R u27 Z1559 27),Z5578,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),(R (R Z6936 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z4989,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5802,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2753,(R (R Z7254 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3814,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u24 Z1202 24),Z5340,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2214,Z6192,Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7560,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4256,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1425 91),Z5457,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,(R Z6636 u108 108),Z2389,Z2389⟩,Z3172⟩,⟨⟨Z783,Z4532,Z783,Z783⟩,⟨(R u91 Z1598 91),Z5641,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2578,(R (R Z6997 u34 34) u98 98),Z2578,Z2578⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z5021,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1974 37),Z5854,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,(R (R Z7361 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R Z485 u14 14),Z3861,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5370,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2234,(R (R Z6312 u34 34) u98 98),Z2234,Z2234⟩,⟨(R u121 Z2977 121),(R (R Z7737 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4324,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1500,Z5482,Z1500,Z1500⟩,⟨Z2427,Z6725,Z2427,Z2427⟩,Z3200⟩,⟨⟨(R u78 Z816 78),Z4600,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1657 u88 88),Z5723,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2630,(R (R Z7058 u34 34) u98 98),Z2630,Z2630⟩,Z3373⟩⟩,⟨⟨⟨Z182,Z3729,Z182,Z182⟩,⟨Z1095,Z5055,Z1095,Z1095⟩,⟨(R u104 (R Z2059 u72 72) 104),Z6014,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z2845,(R (R Z7451 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u27 Z518 27),Z3922,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1372 27),Z5390,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2285 37),Z6394,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3069,(R (R Z7760 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨(R u78 Z714 78),Z4395,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u78 Z1534 78),Z5510,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2451,(R (R Z6842 u34 34) u98 98),Z2451,Z2451⟩,Z3234⟩,⟨⟨Z906,Z4668,Z906,Z906⟩,⟨Z1811,Z5752,Z1811,Z1811⟩,⟨Z2663,(R Z7121 u108 108),Z2663,Z2663⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z4946,Z935,Z935⟩,⟨(R u37 Z1885 37),Z5787,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2693,Z7170,Z2693,Z2693⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3780,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1141,Z5321,Z1141,Z1141⟩,⟨(R (R Z2164 u98 98) u108 108),Z6114,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7522 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z588,Z4200,Z588,Z588⟩,⟨(R u27 Z1397 27),Z5428,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u78 Z2359 78),(R (R Z6558 u34 34) u98 98),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z3136 121),Z7833,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z759,Z4480,Z759,Z759⟩,⟨(R u27 Z1570 27),Z5596,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,Z6941,Z2541,Z2541⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z995 24),Z5003,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1915 37),Z5820,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2775 u56 56),Z7296,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5346,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2221 u108 108),Z6224,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7691 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4272,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1429 91),Z5462,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z6666,Z2403,Z2403⟩,Z3180⟩,⟨⟨(R u8 Z794 8),Z4548,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1622,Z5696,Z1622,Z1622⟩,⟨(R Z2588 u98 98),Z7003,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),Z5026,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5872,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2827 u56 56),Z7400,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u78 Z492 78),Z3866,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1331,Z5376,Z1331,Z1331⟩,⟨Z2238,Z6332,Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R (R (R Z7748 u34 34) u98 98) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4340,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1505,Z5489,Z1505,Z1505⟩,⟨Z2432,(R Z6772 u108 108),Z2432,Z2432⟩,Z3204⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4620,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5729,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2644,(R (R Z7072 u34 34) u98 98),Z2644,Z2644⟩,Z3380⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3746,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1109 24),Z5245,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u121 Z2096 121),Z6026,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2886 120),Z7456,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4064,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z5397,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),(R (R Z6495 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3076,(R (R Z7764 u34 34) u98 98),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z718 78),Z4412,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u78 Z1538 78),Z5527,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2461 u40 40),(R (R Z6846 u34 34) u98 98),(R Z2461 u40 40),(R Z2461 u40 40)⟩,Z3257⟩,⟨⟨Z914,Z4688,Z914,Z914⟩,⟨Z1817,Z5758,Z1817,Z1817⟩,⟨(R Z2673 u56 56),(R (R (R Z7130 u34 34) u98 98) u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4957,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),Z5793,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2729 101),Z7197,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3789,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1186 85),Z5326,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2168 u98 98),(R (R Z6131 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2937 121),(R (R Z7527 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z592,Z4216,Z592,Z592⟩,⟨(R u27 Z1401 27),Z5441,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u78 Z2368 78),(R (R Z6566 u34 34) u98 98),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R u121 Z3143 121)⟩,⟨⟨Z765,Z4496,Z765,Z765⟩,⟨(R u91 Z1584 91),Z5607,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,(R (R Z6949 u34 34) u98 98),Z2554,Z2554⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1008 24),Z5010,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1939 101),Z5840,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2780 120),(R (R Z7343 u34 34) u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5352,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2226,(R (R Z6256 u34 34) u98 98),Z2226,Z2226⟩,⟨(R u57 Z2953 57),(R (R Z7695 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z640 u14 14),Z4288,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1469 u21 21),Z5466,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2409,Z6686,Z2409,Z2409⟩,Z3188⟩,⟨⟨(R Z800 u14 14),Z4564,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨Z1642,Z5711,Z1642,Z1642⟩,⟨(R Z2592 u98 98),Z7024,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3327⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨(R u85 Z1079 85),Z5030,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1998 101),Z5974,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2832,Z7438,Z2832,Z2832⟩⟩,⟨⟨(R u78 Z498 78),Z3876,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1350,Z5381,Z1350,Z1350⟩,⟨Z2242,Z6340,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7752 u34 34) u98 98) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 Z706 78),Z4360,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1513,Z5494,Z1513,Z1513⟩,⟨Z2436,(R Z6786 u108 108),Z2436,Z2436⟩,Z3208⟩,⟨⟨Z883,Z4632,Z883,Z883⟩,⟨Z1771,Z5736,Z1771,Z1771⟩,⟨Z2649,Z7077,Z2649,Z2649⟩,Z3395⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3752,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1113,Z5277,Z1113,Z1113⟩,⟨(R u121 Z2109 121),Z6046,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z7471 u108 108),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4080,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5402,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z6518,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R (R Z7768 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z722 78),Z4424,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u78 Z1543 78),Z5541,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u104 Z2470 104),Z6886,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3262⟩,⟨⟨Z921,Z4708,Z921,Z921⟩,⟨Z1828,Z5762,Z1828,Z1828⟩,⟨(R u120 Z2678 120),(R (R Z7134 u34 34) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,Z4929,Z927,Z927⟩,⟨Z1854,Z5773,Z1854,Z1854⟩,⟨(R u120 Z2685 120),(R Z7155 u108 108),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R Z272 u14 14),Z3757,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u85 Z1128 85),Z5292,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2138 u34 34),Z6086,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u57 Z2917 57),Z7476,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨(R u91 Z1390 91),Z5410,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2341,Z2341⟩,⟨(R Z3103 u108 108),(R Z7819 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z733,Z4444,Z733,Z733⟩,⟨Z1553,Z5556,Z1553,Z1553⟩,⟨(R Z2484 u108 108),(R (R Z6922 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z4964,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z5799,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7251 u34 34) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3810,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1193,Z5335,Z1193,Z1193⟩,⟨Z2195,Z6162,Z2195,Z2195⟩,⟨(R u121 Z2942 121),Z7534,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z605,Z4248,Z605,Z605⟩,⟨(R u91 Z1422 91),Z5454,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z6590,Z2382,Z2382⟩,Z3158⟩,⟨⟨Z774,Z4520,Z774,Z774⟩,⟨(R u91 Z1592 91),Z5620,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2567 u34 34),(R (R (R Z6994 u34 34) u98 98) u108 108),(R Z2567 u34 34),(R Z2567 u34 34)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,Z5018,Z1030,Z1030⟩,⟨(R u37 Z1971 37),Z5850,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2792 120),(R (R Z7358 u34 34) u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z481 u14 14),Z3858,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5366,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2231,Z6306,Z2231,Z2231⟩,⟨(R u121 Z2974 121),(R (R (R Z7734 u34 34) u98 98) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z656,Z4312,Z656,Z656⟩,⟨(R u85 Z1482 85),Z5474,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2421,Z6710,Z2421,Z2421⟩,Z3196⟩,⟨⟨Z810,Z4588,Z810,Z810⟩,⟨(R Z1653 u88 88),Z5719,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2618,Z7038,Z2618,Z2618⟩,Z3352⟩⟩,⟨⟨⟨Z175,Z3716,Z175,Z175⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5040,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),(R Z6002 u108 108),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 Z2839 120),(R (R Z7448 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z505,Z3883,Z505,Z505⟩,⟨Z1357,Z5387,Z1357,Z1357⟩,⟨Z2249,Z6366,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7757 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z711 78),Z4380,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u78 Z1529 78),Z5506,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2445,(R Z6832 u108 108),Z2445,Z2445⟩,Z3219⟩,⟨⟨Z901,Z4652,Z901,Z901⟩,⟨Z1788,Z5746,Z1788,Z1788⟩,⟨Z2657,(R Z7088 u108 108),Z2657,Z2657⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z4943,Z932,Z932⟩,⟨(R u37 Z1880 37),Z5780,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2690 120),Z7159,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u8 Z308 8),Z3763,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1138,Z5318,Z1138,Z1138⟩,⟨(R Z2143 u34 34),Z6098,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z2930 121),Z7480,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z583,Z4120,Z583,Z583⟩,⟨Z1394,Z5417,Z1394,Z1394⟩,⟨(R Z2354 u14 14),(R (R Z6552 u34 34) u98 98),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R u57 Z3112 57),(R Z7824 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z755,Z4464,Z755,Z755⟩,⟨(R u27 Z1560 27),Z5579,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z6937,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z982 91),Z4993,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1905,Z5804,Z1905,Z1905⟩,⟨Z2758,(R (R Z7255 u34 34) u98 98),Z2758,Z2758⟩⟩,⟨⟨(R (R u8 Z375 8) u40 40),Z3816,(R (R u8 Z375 8) u40 40),(R (R u8 Z375 8) u40 40)⟩,⟨(R u24 Z1203 24),Z5341,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2217 u108 108),(R (R Z6194 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z7565,Z2946,Z2946⟩⟩,⟨⟨(R Z614 u108 108),Z4260,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1426 91),Z5458,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2390,(R Z6646 u108 108),Z2390,Z2390⟩,Z3173⟩,⟨⟨(R u8 Z785 8),Z4536,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1606,Z5652,Z1606,Z1606⟩,⟨Z2580,(R (R Z6998 u34 34) u98 98),Z2580,Z2580⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),Z5022,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5860,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2804,(R Z7377 u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z486 78),Z3862,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1324,Z5371,Z1324,Z1324⟩,⟨Z2235,Z6314,Z2235,Z2235⟩,⟨(R u121 Z2978 121),(R (R Z7738 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4328,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1501,Z5485,Z1501,Z1501⟩,⟨Z2429,(R (R Z6738 u34 34) u98 98),Z2429,Z2429⟩,Z3201⟩,⟨⟨(R u78 Z819 78),Z4604,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1658 u88 88),Z5724,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2639,(R Z7061 u108 108),Z2639,Z2639⟩,Z3375⟩⟩,⟨⟨⟨Z183,Z3742,Z183,Z183⟩,⟨(R u24 Z1106 24),Z5056,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u57 Z2067 57),Z6016,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,(R (R Z7452 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u27 Z522 27),Z3930,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z5391,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z6398,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3073,(R (R Z7761 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u78 Z715 78),Z4396,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1535,Z5516,Z1535,Z1535⟩,⟨Z2454,(R (R Z6843 u34 34) u98 98),Z2454,Z2454⟩,Z3236⟩,⟨⟨Z909,Z4672,Z909,Z909⟩,⟨Z1813,Z5753,Z1813,Z1813⟩,⟨Z2667,Z7124,Z2667,Z2667⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4949,Z936,Z936⟩,⟨(R u37 Z1888 37),Z5788,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2697,Z7172,Z2697,Z2697⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3783,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1147 u88 88),Z5322,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6126,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z7524 u34 34) u98 98) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z589,Z4204,Z589,Z589⟩,⟨(R u27 Z1398 27),Z5431,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2361,(R (R Z6560 u34 34) u98 98),Z2361,Z2361⟩,⟨(R u121 Z3137 121),Z7843,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z760,Z4484,Z760,Z760⟩,⟨(R u27 Z1571 27),Z5598,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2542,Z6942,Z2542,Z2542⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),Z5005,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5822,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2776 u56 56),(R (R Z7297 u34 34) u98 98),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3822,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5349,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2222,Z6226,Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R Z7692 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4276,Z618,Z618⟩,⟨(R u91 Z1430 91),Z5463,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6670,Z2404,Z2404⟩,Z3181⟩,⟨⟨(R u8 Z795 8),Z4552,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u24 Z1626 24),Z5708,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2589,Z7008,Z2589,Z2589⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1069 85),Z5027,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1995 101),Z5954,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2829 u56 56),(R (R Z7401 u34 34) u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨Z1344,Z5377,Z1344,Z1344⟩,⟨Z2239,Z6334,Z2239,Z2239⟩,⟨(R u121 Z2982 121),(R (R (R Z7749 u34 34) u98 98) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4344,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1507,Z5491,Z1507,Z1507⟩,⟨Z2433,Z6782,Z2433,Z2433⟩,Z3205⟩,⟨⟨(R u65 Z866 65),Z4621,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5730,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2645,Z7073,Z2645,Z2645⟩,Z3382⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3747,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1110 24),Z5266,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2100 121),Z6030,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z7468 u108 108),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4068,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z5398,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6498,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3077,(R (R Z7765 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨(R u78 Z719 78),Z4415,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1539,Z5537,Z1539,Z1539⟩,⟨(R u104 Z2463 104),(R (R Z6847 u34 34) u98 98),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3258⟩,⟨⟨Z916,Z4692,Z916,Z916⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R u120 Z2674 120),(R (R Z7131 u34 34) u98 98),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4958,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),Z5794,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),(R (R Z7205 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z354 8),Z3794,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u85 Z1187 85),Z5327,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6134,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7528 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z593,Z4224,Z593,Z593⟩,⟨(R u27 Z1402 27),Z5442,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2369,(R (R Z6568 u34 34) u98 98),Z2369,Z2369⟩,(R u121 Z3144 121)⟩,⟨⟨Z768,Z4504,Z768,Z768⟩,⟨(R u91 Z1585 91),Z5608,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u34 34),Z6956,(R Z2562 u34 34),(R Z2562 u34 34)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1013,Z5011,Z1013,Z1013⟩,⟨(R u101 Z1940 101),Z5841,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2781 120),(R (R Z7353 u34 34) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z455,Z3833,Z455,Z455⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5360,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2227,Z6258,Z2227,Z2227⟩,⟨(R u57 Z2954 57),(R (R Z7696 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z645 78),Z4292,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨Z1470,Z5467,Z1470,Z1470⟩,⟨Z2412,Z6690,Z2412,Z2412⟩,Z3192⟩,⟨⟨(R u78 Z804 78),Z4568,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1644,Z5714,Z1644,Z1644⟩,⟨(R Z2593 u98 98),Z7026,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3337⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3708,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u85 Z1081 85),Z5031,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1999 101),Z5986,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2833 120),Z7439,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z500,Z3879,Z500,Z500⟩,⟨Z1352,Z5382,Z1352,Z1352⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7753 u34 34) u98 98) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 Z707 78),Z4364,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1515,Z5496,Z1515,Z1515⟩,⟨Z2438,Z6787,Z2438,Z2438⟩,Z3209⟩,⟨⟨Z892,Z4640,Z892,Z892⟩,⟨Z1773,Z5737,Z1773,Z1773⟩,⟨Z2650,Z7078,Z2650,Z2650⟩,Z3412⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3753,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,Z5278,Z1114,Z1114⟩,⟨Z2112,(R (R Z6062 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z7472 u108 108),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4084,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z5403,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z6526,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R Z7776 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u78 Z723 78),Z4428,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1544,Z5542,Z1544,Z1544⟩,⟨Z2471,(R (R Z6891 u34 34) u98 98),Z2471,Z2471⟩,Z3263⟩,⟨⟨Z922,Z4724,Z922,Z922⟩,⟨Z1838,Z5765,Z1838,Z1838⟩,⟨(R u120 Z2679 120),(R (R Z7135 u34 34) u98 98),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z4934,Z929,Z929⟩,⟨(R u104 Z1863 104),Z5774,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2686 120),(R Z7156 u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u78 Z290 78),Z3758,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u85 Z1129 85),Z5314,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2139 u34 34),Z6088,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u57 Z2924 57),Z7477,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,⟨(R u91 Z1391 91),Z5411,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2350,(R (R Z6546 u34 34) u98 98),Z2350,Z2350⟩,⟨Z3105,(R Z7820 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z739,Z4448,Z739,Z739⟩,⟨(R u27 Z1554 27),Z5569,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6932,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z4965,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),Z5800,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7252 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3811,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1194,Z5337,Z1194,Z1194⟩,⟨Z2207,Z6166,Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R Z7549 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z608,Z4252,Z608,Z608⟩,⟨(R u91 Z1423 91),Z5455,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2385,Z6598,Z2385,Z2385⟩,Z3160⟩,⟨⟨Z776,Z4524,Z776,Z776⟩,⟨(R u91 Z1596 91),Z5625,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2568,(R (R Z6995 u34 34) u98 98),Z2568,Z2568⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5019,Z1031,Z1031⟩,⟨(R u37 Z1972 37),Z5851,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2793 120),(R (R Z7359 u34 34) u98 98),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z482 u14 14),Z3859,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5367,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2232,Z6308,Z2232,Z2232⟩,⟨(R u121 Z2975 121),(R (R Z7735 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z660,Z4316,Z660,Z660⟩,⟨(R u85 Z1487 85),Z5478,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2424,Z6716,Z2424,Z2424⟩,Z3197⟩,⟨⟨Z813,Z4592,Z813,Z813⟩,⟨(R Z1654 u88 88),Z5720,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2626,(R (R Z7043 u34 34) u98 98),Z2626,Z2626⟩,Z3355⟩⟩,⟨⟨⟨Z177,Z3719,Z177,Z177⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5041,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6006,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 Z2840 120),(R (R Z7449 u34 34) u98 98),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z509,Z3888,Z509,Z509⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨Z2276,Z6382,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7758 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z712 78),Z4388,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u78 Z1532 78),Z5507,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2447,(R (R Z6839 u34 34) u98 98),Z2447,Z2447⟩,Z3232⟩,⟨⟨Z903,Z4656,Z903,Z903⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,⟨Z2661,Z7092,Z2661,Z2661⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,Z4944,Z933,Z933⟩,⟨(R u37 Z1882 37),Z5782,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2691 120),Z7161,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z326,Z3775,Z326,Z326⟩,⟨Z1139,Z5319,Z1139,Z1139⟩,⟨Z2150,Z6102,Z2150,Z2150⟩,⟨(R u121 Z2931 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z586,Z4192,Z586,Z586⟩,⟨(R u27 Z1395 27),Z5424,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u14 14),(R (R Z6554 u34 34) u98 98),(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R u57 Z3118 57),(R Z7826 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z757,Z4468,Z757,Z757⟩,⟨(R u27 Z1565 27),Z5587,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R Z6939 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z5000,Z985,Z985⟩,⟨(R u37 Z1913 37),Z5816,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2770,(R (R Z7256 u34 34) u98 98),Z2770,Z2770⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5343,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2219 u108 108),(R (R Z6196 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7688 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4264,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1427 91),Z5459,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R Z6650 u108 108),Z2392,Z2392⟩,Z3174⟩,⟨⟨(R u8 Z786 8),Z4544,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u24 Z1620 24),Z5661,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2582,(R (R Z6999 u34 34) u98 98),Z2582,Z2582⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),Z5023,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5867,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2806,(R Z7378 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z489,Z3863,Z489,Z489⟩,⟨Z1329,Z5372,Z1329,Z1329⟩,⟨Z2236,(R Z6322 u108 108),Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R (R Z7739 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4332,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1502,Z5487,Z1502,Z1502⟩,⟨Z2430,(R (R Z6754 u34 34) u98 98),Z2430,Z2430⟩,Z3202⟩,⟨⟨Z822,Z4612,Z822,Z822⟩,⟨Z1659,Z5725,Z1659,Z1659⟩,⟨Z2641,Z7068,Z2641,Z2641⟩,Z3376⟩⟩,⟨⟨⟨Z187,Z3743,Z187,Z187⟩,⟨(R u24 Z1107 24),Z5197,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u57 Z2076 57),Z6018,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2852,(R Z7454 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u27 Z531 27),Z4056,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z5394,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),(R (R Z6493 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3074,(R (R Z7762 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u78 Z716 78),Z4400,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u78 Z1536 78),Z5519,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2459 u40 40),(R (R Z6844 u34 34) u98 98),(R Z2459 u40 40),(R Z2459 u40 40)⟩,Z3240⟩,⟨⟨Z910,Z4676,Z910,Z910⟩,⟨Z1814,Z5754,Z1814,Z1814⟩,⟨(R Z2670 u56 56),Z7126,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4951,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),Z5789,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,(R (R Z7178 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3784,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1148,Z5324,Z1148,Z1148⟩,⟨(R Z2166 u108 108),(R (R Z6129 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7525 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z590,Z4208,Z590,Z590⟩,⟨(R u27 Z1399 27),Z5432,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u78 Z2362 78),(R (R Z6562 u34 34) u98 98),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u121 Z3138 121),Z7844,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z761,Z4488,Z761,Z761⟩,⟨(R u27 Z1572 27),Z5599,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2548,Z6943,Z2548,Z2548⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1002 24),Z5006,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5829,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2777 u56 56),(R Z7300 u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1212 24),Z5350,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2224,Z6230,Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R (R Z7693 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z630,Z4280,Z630,Z630⟩,⟨Z1446,Z5464,Z1446,Z1446⟩,⟨Z2406,Z6678,Z2406,Z2406⟩,Z3186⟩,⟨⟨Z796,Z4556,Z796,Z796⟩,⟨Z1629,Z5709,Z1629,Z1629⟩,⟨(R Z2590 u98 98),(R Z7016 u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1070 85),Z5028,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1996 101),Z5958,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2830 u56 56),Z7406,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u78 Z496 78),Z3873,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1347,Z5379,Z1347,Z1347⟩,⟨Z2240,Z6336,Z2240,Z2240⟩,⟨Z2998,(R (R (R Z7750 u34 34) u98 98) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u78 Z704 78),Z4348,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1509,Z5492,Z1509,Z1509⟩,⟨Z2434,(R (R Z6783 u34 34) u98 98),Z2434,Z2434⟩,Z3206⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4624,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5733,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,(R Z7075 u108 108),Z2646,Z2646⟩,Z3384⟩⟩,⟨⟨⟨Z191,Z3749,Z191,Z191⟩,⟨(R u24 Z1111 24),Z5268,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2102 121),Z6042,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z7469 u108 108),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z5400,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z6510,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3091,(R (R Z7766 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z720 78),Z4416,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u78 Z1540 78),Z5539,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2464,Z6870,Z2464,Z2464⟩,Z3259⟩,⟨⟨Z918,Z4700,Z918,Z918⟩,⟨Z1826,Z5760,Z1826,Z1826⟩,⟨Z2675,(R (R Z7132 u34 34) u98 98),Z2675,Z2675⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4959,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),Z5795,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R (R Z7238 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 Z355 8),Z3795,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1188 85),Z5328,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2170,Z6150,Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R (R Z7529 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z596,Z4228,Z596,Z596⟩,⟨(R u27 Z1403 27),Z5443,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u78 Z2371 78),(R Z6576 u108 108),(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R u121 Z3149 121)⟩,⟨⟨Z770,Z4508,Z770,Z770⟩,⟨(R u91 Z1586 91),Z5616,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,(R (R Z6982 u34 34) u98 98),Z2563,Z2563⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z5012,Z1018,Z1018⟩,⟨(R u101 Z1941 101),Z5844,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2784,(R (R (R Z7355 u34 34) u98 98) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,⟨(R (R u24 Z1223 24) u56 56),Z5361,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2228,Z6274,Z2228,Z2228⟩,⟨(R u57 Z2955 57),(R Z7698 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z647 78),Z4296,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R Z1473 u21 21),Z5470,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2414,Z6702,Z2414,Z2414⟩,Z3193⟩,⟨⟨(R u78 Z806 78),Z4572,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1645,Z5715,Z1645,Z1645⟩,⟨Z2594,Z7027,Z2594,Z2594⟩,Z3339⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3712,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u85 Z1083 85),Z5033,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z2000 101),(R (R Z5990 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2834 120),(R (R Z7444 u34 34) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1354,Z5383,Z1354,Z1354⟩,⟨Z2244,(R (R Z6361 u34 34) u98 98),Z2244,Z2244⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7754 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 Z708 78),Z4368,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1518,Z5497,Z1518,Z1518⟩,⟨Z2439,(R (R Z6796 u34 34) u98 98),Z2439,Z2439⟩,Z3210⟩,⟨⟨Z894,Z4644,Z894,Z894⟩,⟨Z1775,Z5741,Z1775,Z1775⟩,⟨Z2651,Z7081,Z2651,Z2651⟩,Z3413⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1115,Z5279,Z1115,Z1115⟩,⟨Z2117,(R (R Z6064 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z7473 u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4088,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z5405,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R (R Z6534 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,(R Z7778 u108 108),Z3100,Z3100⟩⟩,⟨⟨Z724,Z4432,Z724,Z724⟩,⟨(R u78 Z1545 78),Z5550,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u104 Z2475 104),Z6895,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3264⟩,⟨⟨Z924,Z4728,Z924,Z924⟩,⟨(R (R Z1844 u34 34) u40 40),Z5767,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u120 Z2680 120),(R (R Z7136 u34 34) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30633 ok30633)
