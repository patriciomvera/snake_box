import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s39245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358756543) (lf 8191291194421656813580) (lf 57349)) (node (lf 106113677893785) (lf 1008893187278503966) (lf 8781650068370359042084) (lf 106113677893785)) (node (lf 103916399599773) (lf 8264916056523206393896) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612319) (lf 135805525033068) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 110512261243017) (lf 3391763) (lf 8707854072781503954958) (lf 110512261243017)) (node (lf 2751766537) (lf 131954281373760) (lf 1153035862406725702) (lf 2751766537)) (node (lf 9445602264933327044768) (lf 8486367059599694495788) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526567) (lf 999913478498795600) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7822230220957683957892) (lf 3293511) (lf 8781713109969049321492) (lf 7822230220957683957892)) (node (lf 8781505959783715618958) (lf 16107421726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595529) (lf 1117024662405972040) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 10738532360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 51131384569869) (lf 3219847) (lf 15973220462) (lf 51131384569869)) (node (lf 1564839) (lf 136354475212896) (lf 1564839) (lf 1564839)) (node (lf 1008923978503880856) (lf 936825696293617676) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089207) (lf 720657313635139596) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1138823) (lf 70926889590881) (lf 666610814874189838) (lf 1138823)) (node (lf 1017911383462019235) (lf 1134999474403246120) (lf 13959299142) (lf 1017911383462019235)) (node (lf 9298023808194401632412) (lf 7379508369780556333096) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1585337444088905808) (lf 1153019921904435236) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 1206988891270258698) (lf 3490077) (lf 792721505279934484) (lf 1206988891270258698)) (node (lf 828759099802157192) (lf 1135023663659057236) (lf 8781650092559614853200) (lf 828759099802157192)) (node (lf 44535120453641) (lf 1117024660526923820) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843396968520) (lf 1153051258992459884) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 1253401) (lf 3391829) (lf 114359544709146) (lf 1253401)) (node (lf 132503030833321) (lf 102266124582956) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 1135043461646352504) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 8707601867903835865096) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506840682637) (lf 12886040640) (lf 140748226822214) (lf 121506840682637)) (node (lf 8120639529) (lf 1080956279746527256) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 936826795805245454) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 7674539165976971395084) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 141304224686305) (lf 999887087736700942) (lf 11074084997)) (node (lf 99517413531813) (lf 963865987097739310) (lf 130856782774366) (lf 99517413531813)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 17248821457) (lf 16577691740) (lf 17248821457) (lf 17248821457))) (node (node (lf 7600842271574514024582) (lf 3506479) (lf 96766955749396) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 1144037459983581280) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 1080966177230372916) (lf 1794255) (lf 1794255)) (node (lf 16846282987) (lf 6051171642093026263048) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876937) (lf 3375457) (lf 990876586591436826) (lf 10268876937)) (node (lf 1466531) (lf 139649654702126) (lf 1466531) (lf 1466531)) (node (lf 2007253) (lf 806241099449761800) (lf 2007253) (lf 2007253)) (node (lf 2056439) (lf 846751501434454024) (lf 2056439) (lf 2056439))) (node (node (lf 52228882882575) (lf 954846693215076376) (lf 96768029491236) (lf 52228882882575)) (node (lf 138001394393243) (lf 7084324429206577840156) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 1112519959777230868) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 1153009474933358604) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 130851414065166) (lf 4765048839)) (node (lf 11342766243) (lf 864793392365174842) (lf 8707854091473201627184) (lf 11342766243)) (node (lf 106115691323553) (lf 9371981909726180720680) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520101) (lf 135802303070268) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 29139004497941) (lf 3391803) (lf 936830091722801172) (lf 29139004497941)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 9298167925027583557696) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091565) (lf 666607516339306504) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120409073885339) (lf 3342701) (lf 792723705108496420) (lf 120409073885339)) (node (lf 9002857885867424759972) (lf 125357211287616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 1112473779751305228) (lf 14430150809) (lf 14430150809)) (node (lf 7852433461) (lf 9445723832432693313544) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076303) (lf 864776894858919964) (lf 8191201135623248773156) (lf 122606218076303)) (node (lf 68723570860061) (lf 9298059818845317169180) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 1071955127940530202) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104664527037) (lf 140746884644876) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 90119) (lf 9445881521099734106334) (lf 8191345237617185357836) (lf 90119)) (node (lf 864779649745649816) (lf 774711504212951080) (lf 120958090969136) (lf 864779649745649816)) (node (lf 106115557138589) (lf 9150359772062875484200) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 12013830180) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7379454317793297612932) (lf 3326229) (lf 9445804900524521013262) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 1144019867797536832) (lf 1153042459476590662) (lf 97318121824421)) (node (lf 15302557896) (lf 1080973873275011116) (lf 15302557896) (lf 15302557896)) (node (lf 135255904018598) (lf 1112518864292118608) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 2080579607) (lf 3244363) (lf 936836693758705690) (lf 2080579607)) (node (lf 35737416622125) (lf 102265856147496) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159329751240) (lf 9150621006130030886998) (lf 123159329751240) (lf 123159329751240)) (node (lf 9372026984762366017710) (lf 936836692550746120) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914654638235) (lf 3383707) (lf 990888685782925360) (lf 103914654638235)) (node (lf 2023591) (lf 136354743648356) (lf 2023591) (lf 2023591)) (node (lf 1117015867118911640) (lf 1062947927746248716) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 13872528070710259515448) (lf 6936642381429482881036) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1335435) (lf 14167680482238421467232) (lf 6051225688587089690638) (lf 1335435)) (node (lf 29140078370853) (lf 864785695783780396) (lf 15972810822) (lf 29140078370853)) (node (lf 4362592315) (lf 1080966176425066536) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 12616958003) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 94567463469188) (lf 3457315) (lf 990879888884596756) (lf 94567463469188)) (node (lf 59926672416805) (lf 1035945571368353878) (lf 9445804936808404729936) (lf 59926672416805)) (node (lf 1712329) (lf 1080969475362652206) (lf 1712329) (lf 1712329)) (node (lf 1621361843262521384) (lf 76974940848136) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 1261038683667218452) (lf 3490135) (lf 130852219371546) (lf 1261038683667218452)) (node (lf 8855301943827497320616) (lf 125355869110316) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51132995624981) (lf 806221308240166920) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837104) (lf 103363220307976) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121508719730837) (lf 14362435670) (lf 1071971071261786192) (lf 121508719730837)) (node (lf 12416622745) (lf 6198817663272125448220) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 98417029316628) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 8781343810401557757964) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1155205) (lf 9482770506747171569856) (lf 6493992582353198022670) (lf 1155205)) (node (lf 125905424130181) (lf 864790093830291508) (lf 140753461313646) (lf 125905424130181)) (node (lf 17114325179) (lf 9298122875837170237480) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005126304) (lf 15972810803) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1812127763) (lf 3309873) (lf 120956211920916) (lf 1812127763)) (node (lf 130304812884133) (lf 1117018061242564708) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 8486403092794760036404) (lf 1794187) (lf 1794187)) (node (lf 68726792478765) (lf 639585918575034376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12416458905) (lf 3539297) (lf 1153006175592693786) (lf 12416458905)) (node (lf 33538661720085) (lf 125356405981236) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416725) (lf 936823494652878856) (lf 16443416725) (lf 16443416725)) (node (lf 2056419) (lf 999873890375745544) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615255) (lf 1035911486507892760) (lf 120957285662756) (lf 88521357615255)) (node (lf 1126003273486450842) (lf 1080959578549895196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218709) (lf 1112485875318915098) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768221) (lf 738667309400621068) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 8781442890692871716878) (lf 10134610055)) (node (lf 11745419427) (lf 1008908580441292858) (lf 936852081955356732) (lf 11745419427)) (node (lf 106115557171361) (lf 7379481350381815316524) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676963) (lf 135804450734150) (lf 15906676963) (lf 15906676963))) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 1071938082557181972) (lf 83417800140907063963435012)) (node (lf 11142328850567594819598) (lf 95667980976156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027448463) (lf 1144046259633373248) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399415980) (lf 8707529810309797806088) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 8043618171440365453450) (lf 3285391) (lf 990882088713158692) (lf 8043618171440365453450)) (node (lf 466967) (lf 139650862661696) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 135800424595468) (lf 14430052505) (lf 14430052505)) (node (lf 16712114357) (lf 5682236762817187397644) (lf 16712114357) (lf 16712114357))) (node (node (lf 7010483411371519295630) (lf 1026906486276390940) (lf 1062939679261245476) (lf 7010483411371519295630)) (node (lf 35738221912093) (lf 8486529180390187106332) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 1466528) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 8707655913298387664908) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 286739) (lf 9408965512754617893054) (lf 8707863078881247084556) (lf 286739)) (node (lf 1008911880453079192) (lf 864783496760524840) (lf 140749300564016) (lf 1008911880453079192)) (node (lf 139101174472861) (lf 8264925063722461151272) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 98417297113124) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 122891) (lf 3473689) (lf 6936669407425293664276) (lf 122891)) (node (lf 97318121808009) (lf 1035937874786959432) (lf 1071986461069115462) (lf 97318121808009)) (node (lf 15302557828) (lf 9150593961442522431532) (lf 15302557828) (lf 15302557828)) (node (lf 6913040425) (lf 1112519963803762768) (lf 6913040425) (lf 6913040425))) (node (node (lf 10268893331) (lf 3178833) (lf 6936714446720102334490) (lf 10268893331)) (node (lf 1369129474381430828) (lf 125355600674856) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1135039062526099552) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 1153009474664923144) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506572230805) (lf 10201686040) (lf 103364831002684) (lf 121506572230805)) (node (lf 4362543157) (lf 139653412798566) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 1112473779885522958) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 8191020978444014092300) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 872488965) (lf 141304359002337) (lf 8117261024846317568014) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 1035922481624170540) (lf 129756331606096) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 9150449844055423057960) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490641) (lf 1466438) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9961593097067773902854) (lf 3260709) (lf 1153009475470229524) (lf 9961593097067773902854)) (node (lf 33538124849165) (lf 1026943869671735392) (lf 8781713150650979549278) (lf 33538124849165)) (node (lf 647235) (lf 9150485876150976970798) (lf 647235) (lf 647235)) (node (lf 8255283307) (lf 8117197971152999383048) (lf 8255283307) (lf 8255283307))) (node (node (lf 88520954929301) (lf 3244381) (lf 8707655920994969059354) (lf 88520954929301)) (node (lf 1080969475564863656) (lf 138550008840236) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1745107) (lf 1112470480947937288) (lf 1745107) (lf 1745107)) (node (lf 1153054011597390000) (lf 122054918258696) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 8117414157133615939732) (lf 1966219) (lf 1071977668331552860) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 8264898035527627112476) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 12013699092) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 792721504743063564) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3162371) (lf 8781388847497343172622) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1008905281906409524) (lf 999895880608301104) (lf 8412490009117514285188)) (node (lf 1581121) (lf 9371954888128416448552) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 17181892736) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161191059) (lf 3506485) (lf 140747421515796) (lf 14161191059)) (node (lf 1062952877965025444) (lf 1135033559263707238) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 1144046258828066868) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 8781289765007005958152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 32437673631771) (lf 3391851) (lf 8781587012478017601562) (lf 32437673631771)) (node (lf 93091568007182266614972436) (lf 105565599039546) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248672278) (lf 990890333439754248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 8117504215927661133832) (lf 1859763) (lf 1859763))) (node (node (lf 88521357582479) (lf 1143997877564981272) (lf 140748495257636) (lf 88521357582479)) (node (lf 35738222026797) (lf 9297969746852769595420) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520916) (lf 135800021368858) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 96766418878476) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 22541666164743) (lf 3260685) (lf 999877188910628878) (lf 22541666164743)) (node (lf 15503515783) (lf 1135009370007896122) (lf 1071960072789737532) (lf 15503515783)) (node (lf 106115288670369) (lf 7084360466799689891884) (lf 106115288670369) (lf 106115288670369)) (node (lf 134706081079461) (lf 130853897093190) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 99516339658901) (lf 3408193) (lf 8707800032884510294036) (lf 99516339658901)) (node (lf 131404458762415) (lf 16107405340) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065200782) (lf 8486511190180933402696) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69826438324271) (lf 84671522357256) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 33537051025429) (lf 3391859) (lf 1153011675298791460) (lf 33537051025429)) (node (lf 1515699) (lf 16107765832) (lf 1515699) (lf 1515699)) (node (lf 15101239449) (lf 9396215820) (lf 15101239449) (lf 15101239449)) (node (lf 16443547861) (lf 6936615359831718608908) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843072142) (lf 1134992877333479452) (lf 8191291207615796346916) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 9372080982320913285148) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 135801498501168) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872510601273245884) (lf 8781496932788888633356) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1106053) (lf 70927023841345) (lf 9445804899425009385484) (lf 1106053)) (node (lf 6644080675) (lf 1008898684836642856) (lf 122058407919676) (lf 6644080675)) (node (lf 139100905906333) (lf 9150368779262130241576) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329681) (lf 936838890433151012) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1269899) (lf 3195163) (lf 8707556838504631844884) (lf 1269899)) (node (lf 828759099802173604) (lf 963886877818667092) (lf 8707854109065387671632) (lf 828759099802173604)) (node (lf 98531217785703672605851654) (lf 9371972904725949218860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 1071977669606621276) (lf 8121000009) (lf 8121000009))) (node (node (lf 10671546503) (lf 3293521) (lf 8707601877799440515098) (lf 10671546503)) (node (lf 106114751783081) (lf 138549740404776) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 1117024664285020260) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 738665110377365512) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88521223348365) (lf 11543863340) (lf 120957017227334) (lf 88521223348365)) (node (lf 4362543145) (lf 138555109113976) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 98415820718094) (lf 16846135515) (lf 16846135515)) (node (lf 8389615707) (lf 84671790792716) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 141304358904001) (lf 792721504877281294) (lf 2483134469)) (node (lf 88255274414894044227608580) (lf 810743599766863918) (lf 129757136912476) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 8486403086197690269736) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 13960110160) (lf 17248821469) (lf 17248821469))) (node (node (lf 783713206178758790) (lf 3359023) (lf 7674584206371291693076) (lf 783713206178758790)) (node (lf 11068532865974057410596) (lf 131956428505155) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 745539) (lf 9150611976940543574062) (lf 745539) (lf 745539)) (node (lf 16040960235) (lf 9445363544462503018504) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893321) (lf 3162463) (lf 8191201130125690634266) (lf 10268893321)) (node (lf 417827) (lf 125356003328046) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 135800424562696) (lf 14295916693) (lf 14295916693)) (node (lf 2056437) (lf 792708305905909768) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 756688309610414104) (lf 1153043561135997022) (lf 1302559)) (node (lf 9150449853405299277976) (lf 9150341751067296202780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 81368558493716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558109) (lf 990879888347725836) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 114358739402766) (lf 4764803079)) (node (lf 3154452519) (lf 1116991672963498036) (lf 8191291214212866113584) (lf 3154452519)) (node (lf 11806208975238779568176) (lf 9371972902526925963304) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15772442787) (lf 1112503468981616688) (lf 15772442787) (lf 15772442787))) (node (node (lf 7748434236364146507923) (lf 3473719) (lf 8781442893991406600212) (lf 7748434236364146507923)) (node (lf 8707709976289488437388) (lf 138554572243011) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 9298167921729048674362) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 6051198663690790535176) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 87421711769747) (lf 3195245) (lf 9445723842328297963546) (lf 87421711769747)) (node (lf 101716973625493) (lf 136351925076026) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1153019920025387016) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 9445669789237164769288) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 783712106397941788) (lf 8191147092427720228900) (lf 122608365609119)) (node (lf 33539064504349) (lf 1080969474154692636) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 1112503467505221658) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224653533) (lf 120955675049996) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9740205152082650513412) (lf 3211535) (lf 8117504219226196017166) (lf 9740205152082650513412)) (node (lf 2751782921) (lf 963875882702389312) (lf 990906273405468742) (lf 2751782921)) (node (lf 7121298999747529801888) (lf 7084387488397454164012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 990906279244038224) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 8707854076080038838292) (lf 6641530511650192507012)) (node (lf 855780697969049742) (lf 98966650126366) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513262256791076936) (lf 9150611991234194735176) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503584176538449985582) (lf 8117261021547782684680) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 51131384569883) (lf 3252619) (lf 13959954512) (lf 51131384569883)) (node (lf 2023609) (lf 16107880534) (lf 2023609) (lf 2023609)) (node (lf 16711950537) (lf 98415686500364) (lf 16711950537) (lf 16711950537)) (node (lf 1040503) (lf 8707502790911056789516) (lf 1040503) (lf 1040503))) (node (node (lf 123705863954589) (lf 810734803673841694) (lf 8191345250811324891172) (lf 123705863954589)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025195679) (lf 120958292852828) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358985967) (lf 1062926485121712140) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 155653) (lf 140204578824415) (lf 8707800028486463782924) (lf 155653)) (node (lf 123705863938201) (lf 1035914785042776094) (lf 103365904662576) (lf 123705863938201)) (node (lf 139100906021037) (lf 8412490009113151242280) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609976598687) (lf 140748226822195) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 756688309476966532) (lf 3195157) (lf 8781641049076476379150) (lf 756688309476966532)) (node (lf 3825606697) (lf 131954280783936) (lf 999920069864292422) (lf 3825606697)) (node (lf 9445602263833815416992) (lf 1080969475228434476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135255904018658) (lf 999913474472263760) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 7822230220957885309060) (lf 3457353) (lf 10738679834) (lf 7822230220957885309060)) (node (lf 1071961176664227982) (lf 94569274638376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353743) (lf 1144046260170244168) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735727) (lf 792721504474628104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478164998020038606868) (lf 3416479) (lf 17181180032) (lf 10478164998020038606868)) (node (lf 1564823) (lf 138553498501216) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227672) (lf 1112503466565697548) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204359) (lf 70926889590849) (lf 7674512145478718750734) (lf 1204359)) (node (lf 1351717) (lf 1144006673658003496) (lf 14764703814) (lf 1351717)) (node (lf 9298010295745849426076) (lf 1080962877890134056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321437) (lf 11811577904) (lf 15101321437) (lf 15101321437))) (node (node (lf 9887652997285959254020) (lf 3440927) (lf 846764700808478740) (lf 9887652997285959254020)) (node (lf 1417261) (lf 1144030862913814612) (lf 9445732879214366670928) (lf 1417261)) (node (lf 4899528713) (lf 1135039059036438572) (lf 4899528713) (lf 4899528713)) (node (lf 1621361843396968488) (lf 1153052358504087662) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 13745439023113) (lf 3490133) (lf 120956614574106) (lf 13745439023113)) (node (lf 132504104607917) (lf 105564659515436) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 1144050660901109880) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 8781388844198808289288) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121508719763613) (lf 13422911560) (lf 990906277968969808) (lf 121508719763613)) (node (lf 8120639513) (lf 1080958478769815576) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 1062947927880466446) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 8117261023746805940236) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122437) (lf 141304224686273) (lf 1062937482520002574) (lf 1122437)) (node (lf 95119098552453) (lf 1035923581135798318) (lf 140752387571806) (lf 95119098552453)) (node (lf 17114341567) (lf 1080980470076440616) (lf 17114341567) (lf 17114341567)) (node (lf 15101206689) (lf 14899634270) (lf 15101206689) (lf 15101206689))) (node (node (lf 1204243) (lf 3178801) (lf 103364025614356) (lf 1204243)) (node (lf 130304812916909) (lf 1144037459110920259) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 9297996781644673400884) (lf 1925327) (lf 1925327)) (node (lf 1126030764565946594) (lf 78074452492296) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 12416393365) (lf 3408225) (lf 999883785980395546) (lf 12416393365)) (node (lf 1466515) (lf 102266661453876) (lf 1466515) (lf 1466515)) (node (lf 1745045) (lf 846775145363636232) (lf 1745045) (lf 1745045)) (node (lf 2023651) (lf 8117414143935113560072) (lf 2023651) (lf 2023651))) (node (node (lf 52231030431759) (lf 963853892469833752) (lf 103365099356196) (lf 52231030431759)) (node (lf 855787295844221082) (lf 7379472334386467536924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053766869) (lf 98417029365786) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 90169349013516) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 140747018862606) (lf 9597689991)) (node (lf 11745435815) (lf 900822189384204346) (lf 8781641067768174051376) (lf 11745435815)) (node (lf 141300197744817) (lf 1117024660258488360) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 114361222430790) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190542357) (lf 3440955) (lf 990873288056553492) (lf 46731190542357)) (node (lf 61027123585039) (lf 16107372568) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 9298194946625347829824) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590573) (lf 7674512142180183867400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6862900449933387776138) (lf 3162479) (lf 846766900637040676) (lf 6862900449933387776138)) (node (lf 9002857885867424759956) (lf 16107700288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255881) (lf 87970325880844) (lf 15101255881) (lf 15101255881)) (node (lf 16980582645) (lf 8707863076682223829000) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592731) (lf 900805696709787676) (lf 936838887815823396) (lf 122608365592731)) (node (lf 35738221977645) (lf 9371846795140289593372) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 98417297850404) (lf 53332690034719) (lf 53332690034719)) (node (lf 139104664395965) (lf 792710504929165324) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 155655) (lf 9445881521099734106302) (lf 8707854071681992327180) (lf 155655)) (node (lf 1008894837821505688) (lf 783718703467708456) (lf 122057602613296) (lf 1008894837821505688)) (node (lf 139101174472885) (lf 9297933724652820332584) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 11006828580) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 900812294652502150) (lf 3375385) (lf 720660612706942996) (lf 900812294652502150)) (node (lf 92919941079177) (lf 954873081494143048) (lf 1062971565098647622) (lf 92919941079177)) (node (lf 14228717700) (lf 1080981569856520236) (lf 14228717700) (lf 14228717700)) (node (lf 1108016365720846502) (lf 1071971067906097203) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5838675991) (lf 3260747) (lf 990879889287249946) (lf 5838675991)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (node (lf 131955422773448) (lf 1144046261109768278) (lf 131955422773448) (lf 131955422773448)) (node (lf 8855513644349823500462) (lf 990879888079290376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506840682651) (lf 3441023) (lf 999895885037682736) (lf 121506840682651)) (node (lf 2023575) (lf 138553766936676) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 1112518859728715788) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 666609715362562060) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1335443) (lf 14167680482238421270592) (lf 84671925010446) (lf 1335443)) (node (lf 55528357437477) (lf 954857688331354156) (lf 17180917830) (lf 55528357437477)) (node (lf 4362592303) (lf 9297996775047603634216) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 12617932860) (lf 15101321425) (lf 15101321425))) (node (node (lf 94568470126730) (lf 3522851) (lf 999887088139354132) (lf 94568470126730)) (node (lf 33538393350157) (lf 131955757768790) (lf 8781650099156684619868) (lf 33538393350157)) (node (lf 14027399305) (lf 9298023799943902789678) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 6493884492663606050824) (lf 1925227) (lf 1925227))) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 792718201510559770) (lf 10330428896601853558792)) (node (lf 1080961229026328744) (lf 126455380754476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 64327672045589) (lf 806222407751811080) (lf 64327672045589) (lf 64327672045589)) (node (lf 1085498367919390896) (lf 9127378952) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121508719730829) (lf 15033524320) (lf 1153035864554602576) (lf 121508719730829)) (node (lf 16711622837) (lf 6641584557038233780252) (lf 16711622837) (lf 16711622837)) (node (lf 53332555816989) (lf 135800424661012) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114816731) (lf 9445426597056309575692) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074183301) (lf 9482770506746634698944) (lf 738668408912248846) (lf 11074183301)) (node (lf 125906229502117) (lf 900818890849321012) (lf 846773491667009584) (lf 125906229502117)) (node (lf 12819226783) (lf 1080987067146305576) (lf 12819226783) (lf 12819226783)) (node (lf 6778806307) (lf 15973376110) (lf 6778806307) (lf 6778806307))) (node (node (lf 5570256915) (lf 3326257) (lf 122055723565076) (lf 5570256915)) (node (lf 130303739076749) (lf 1144039659006836836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925259) (lf 9298167918430513791028) (lf 1925259) (lf 1925259)) (node (lf 1639378441399517284) (lf 7674485120582419595272) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 12416393353) (lf 3211625) (lf 8117504225823265783834) (lf 12416393353)) (node (lf 64324987297813) (lf 16107601972) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 936847137911209992) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1062924286098456584) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615247) (lf 131951597019160) (lf 122056797306916) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 6862999529118679597084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890928797) (lf 846775146571595802) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768189) (lf 7674584201973245181964) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 846754799969337358) (lf 11208351879)) (node (lf 15503515811) (lf 1035930178205564986) (lf 990895278289109052) (lf 15503515811)) (node (lf 106115557105825) (lf 8486285994806401679404) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 122057803939910) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 83418980732527781374738436) (lf 3309885) (lf 1153002877057810452) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 102265050841116) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845519) (lf 9298276011418640646208) (lf 16040845519) (lf 16040845519)) (node (lf 1135037413930598572) (lf 8781316786604770230280) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 8043618172539877081226) (lf 3309935) (lf 999889287967916068) (lf 8043618172539877081226)) (node (lf 417815) (lf 117661166649416) (lf 417815) (lf 417815)) (node (lf 16711868569) (lf 806234502648332300) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 6051171644292049518604) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191075032088930599054) (lf 1035913685531148316) (lf 1071946878650204196) (lf 8191075032088930599054)) (node (lf 68723839311917) (lf 1080989265364287516) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364451415) (lf 1310839) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345000124) (lf 8781442889593360089100) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 548883) (lf 2105473) (lf 8781650055176219508748) (lf 548883)) (node (lf 1008911880453062808) (lf 900812293779554344) (lf 12617039932) (lf 1008911880453062808)) (node (lf 103915996946589) (lf 8412499016312405999656) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843297) (lf 90167940005924) (lf 1843297) (lf 1843297))) (node (node (lf 221195) (lf 3490073) (lf 693635711173345300) (lf 221195)) (node (lf 101716168319113) (lf 131954818244680) (lf 1153051255569743942) (lf 101716168319113)) (node (lf 56630687899719) (lf 8486529189186280128556) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016393) (lf 1153035865829670992) (lf 8121016393) (lf 8121016393))) (node (node (lf 10671562903) (lf 3211601) (lf 738675005982015514) (lf 10671562903)) (node (lf 1369129474381414440) (lf 126455112319016) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839151123) (lf 1144046261780856928) (lf 5839151123) (lf 5839151123)) (node (lf 141303419363565) (lf 90169080578056) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 103914386186381) (lf 10470121500) (lf 990895282852692028) (lf 103914386186381)) (node (lf 3825639465) (lf 16644964472) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 98417029267470) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 8707529812508821061644) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 141304359002305) (lf 8707556835206096961550) (lf 1409359877)) (node (lf 88255274414894044227608610) (lf 131952939196460) (lf 130855843250256) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 9298023796645367906344) (lf 4228341791) (lf 4228341791)) (node (lf 123710025113761) (lf 974918) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9961593105863866925062) (lf 3309861) (lf 90169885884436) (lf 9961593105863866925062)) (node (lf 59927477723173) (lf 1035951068926492768) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 8486511175887282241582) (lf 745551) (lf 745551)) (node (lf 7449960547) (lf 8190984947447971807240) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268893333) (lf 3277149) (lf 8781442897289941483546) (lf 10268893333)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 806229004821676040) (lf 14295916693) (lf 14295916693)) (node (lf 679987) (lf 129751499767816) (lf 679987) (lf 679987))) (node (node (lf 8117414157133615939724) (lf 16644137080) (lf 1153042461624369244) (lf 8117414157133615939724)) (node (lf 12416524441) (lf 8412471988117571960860) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 9933086740) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 846764700271607820) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 96766553096206) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 1026919680415924276) (lf 1062946276331012144) (lf 8412526037914533249156)) (node (lf 35738356260913) (lf 8486529186987256873000) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369789603) (lf 98418102419504) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 3359031) (lf 792714902975676436) (lf 10403111059)) (node (lf 1062946280693858444) (lf 1144040758518464614) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 8265006138411358617658) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399468076) (lf 9445372551661757775880) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 85232590831888008332066826) (lf 3441003) (lf 9445669799132769419290) (lf 85232590831888008332066826)) (node (lf 93091568025196665124454420) (lf 125356808634426) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 999897532694511624) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 8191291192222633558024) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326807) (lf 711654512359882780) (lf 792723699068698660) (lf 122606352326807)) (node (lf 35738222026781) (lf 7084387479601361141788) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 936833390257528858) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719085) (lf 103363488743436) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 1062927584633339918) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 1144016569262653498) (lf 1153024867290366012) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 8486313016404165951532) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 135805658841158) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 3440961) (lf 8781587009179482718228) (lf 117108525703317)) (node (lf 131403519221903) (lf 136349911810076) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1080987069293789256) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 6936669400828223897608) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129237069845) (lf 3424627) (lf 11812470832) (lf 51129237069845)) (node (lf 1564857) (lf 136352864600136) (lf 1564857) (lf 1564857)) (node (lf 16711852233) (lf 16577036300) (lf 16711852233) (lf 16711852233)) (node (lf 16443547829) (lf 639588117598289932) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 1144000076588236828) (lf 8707800041680603316260) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 1080956280149180446) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 135802303807548) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 936825693676290060) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 70927023808609) (lf 720657313769357326) (lf 1138821)) (node (lf 10699552943005363372067) (lf 1026913083346157608) (lf 129754989428796) (lf 10699552943005363372067)) (node (lf 7084401006900703232156) (lf 9371729708147047514152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 1112503468176310308) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1155085) (lf 3277083) (lf 8781343814799604269076) (lf 1155085)) (node (lf 792726454291169416) (lf 1008922874092453972) (lf 8781641085360360095824) (lf 792726454291169416)) (node (lf 98531217821735768159698950) (lf 1080990365949673516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120999977) (lf 1112519964743286878) (lf 8120999977) (lf 8120999977))) (node (node (lf 14429708439) (lf 3342673) (lf 96767358402586) (lf 14429708439)) (node (lf 132503030849705) (lf 139649252048936) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698586323) (lf 1117024664419237990) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 7674584199774221926408) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 103914654638229) (lf 11678081070) (lf 122056528871494) (lf 103914654638229)) (node (lf 4362543129) (lf 139654620758136) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 135799216062478) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 6493947545257412608012) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483200005) (lf 141304358772929) (lf 87970460254222) (lf 2483200005)) (node (lf 95119098552483) (lf 837765197531136046) (lf 130856648556636) (lf 95119098552483)) (node (lf 8523341855) (lf 1080973873006575656) (lf 8523341855) (lf 8523341855)) (node (lf 15101304993) (lf 13959618640) (lf 15101304993) (lf 15101304993))) (node (node (lf 927828394254614662) (lf 3408175) (lf 8117306064141126238228) (lf 927828394254614662)) (node (lf 103915728511141) (lf 1117015862219309152) (lf 103915728511141) (lf 103915728511141)) (node (lf 876611) (lf 9150620984139798331438) (lf 876611) (lf 876611)) (node (lf 15906726115) (lf 5460875831733246869512) (lf 15906726115) (lf 15906726115))) (node (node (lf 88520954912905) (lf 3277151) (lf 8707709964190497603610) (lf 88520954912905)) (node (lf 417811) (lf 126455514972206) (lf 417811) (lf 417811)) (node (lf 1810645) (lf 806234502379896840) (lf 1810645) (lf 1810645)) (node (lf 2007267) (lf 7674638242969750470664) (lf 2007267) (lf 2007267))) (node (node (lf 17044242358287) (lf 810731505138958360) (lf 1071986464424575084) (lf 17044242358287)) (node (lf 11585104751533025091634) (lf 9297915703657241051164) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492372788973043740) (lf 98416223371284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 999887087602483212) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 120955809267726) (lf 1543626759)) (node (lf 6912548903) (lf 1135006071473012788) (lf 8707800048277673082928) (lf 6912548903)) (node (lf 11806492703664705601592) (lf 1080990365681238056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1053968771944571042) (lf 103358791122995) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1220629) (lf 3506487) (lf 846758098504220692) (lf 1220629)) (node (lf 1433647) (lf 139654083993726) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8486403099391829803072) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639725) (lf 81372987424776) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102815008792731) (lf 3244397) (lf 8707863086577828479002) (lf 102815008792731)) (node (lf 134702591025301) (lf 138550948364346) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101255893) (lf 806222408020246540) (lf 15101255893) (lf 15101255893)) (node (lf 8121131093) (lf 8191345235418162102280) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421577519247) (lf 810733704162213916) (lf 8707655926492527198244) (lf 87421577519247)) (node (lf 68723570860085) (lf 9298023790048298139676) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232471708) (lf 990876586591281178) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224653501) (lf 122055186694156) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740205152083657170950) (lf 3244303) (lf 8707800029585975410702) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 1008911878976176192) (lf 999913472794427462) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 8486340038001930223660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024071) (lf 990906275217506384) (lf 6913024071) (lf 6913024071))) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 8781641052375011262484) (lf 7822122132367603810436)) (node (lf 1071961176731410598) (lf 105563719991326) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184723389923400) (lf 1080990367828721736) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203907735787) (lf 8191047997842755108872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 33537050976269) (lf 3424633) (lf 14765260892) (lf 33537050976269)) (node (lf 1564851) (lf 125359358771296) (lf 1564851) (lf 1564851)) (node (lf 15101141145) (lf 135799081844748) (lf 15101141145) (lf 15101141145)) (node (lf 974951) (lf 8781289767206029213708) (lf 974951) (lf 974951))) (node (node (lf 106113677910169) (lf 864777999202385950) (lf 8781641061171104284708) (lf 106113677910169)) (node (lf 106115557187741) (lf 7084324435803647606824) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862871) (lf 135804451291228) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985951) (lf 1071933684510670860) (lf 141304358985951) (lf 141304358985951)))))) (node (node (node (node (node (lf 286725) (lf 140204578824383) (lf 8781587004781436207116) (lf 286725)) (node (lf 123708011454621) (lf 1116979578335592478) (lf 11811733552) (lf 123708011454621)) (node (lf 139100906021021) (lf 8486276985408123666472) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 140748226822263) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 900803497552822404) (lf 3227925) (lf 8781650056275731136526) (lf 900803497552822404)) (node (lf 3288670217) (lf 1116998270033264704) (lf 1062970465587003462) (lf 3288670217)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 1108016365720846502) (lf 1112511167710609488) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1237015) (lf 3162443) (lf 846764701211131930) (lf 1237015)) (node (lf 1450033) (lf 95668786282536) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 9298276015816687157320) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 846764700003172360) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521223397525) (lf 3539325) (lf 96767761236016) (lf 88521223397525)) (node (lf 2023615) (lf 139653010145376) (lf 2023615) (lf 2023615)) (node (lf 1117010369560772760) (lf 999897532962947084) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023639) (lf 81373255860236) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335431) (lf 70926889394241) (lf 8707529813608332689422) (lf 1335431)) (node (lf 55528088969251) (lf 810742500255236140) (lf 14898937926) (lf 55528088969251)) (node (lf 9298023808193998979228) (lf 9297969753449839362088) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212113) (lf 12013928496) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 774704907278172292) (lf 3490079) (lf 87970862907412) (lf 774704907278172292)) (node (lf 33538393350181) (lf 1008923973604081750) (lf 8781713142954398154832) (lf 33538393350181)) (node (lf 5436416009) (lf 1144046258291195948) (lf 5436416009) (lf 5436416009)) (node (lf 1621351947657871400) (lf 720652915320127496) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 31337759285257) (lf 3359063) (lf 122056126218266) (lf 31337759285257)) (node (lf 132504104607913) (lf 109962706092076) (lf 132504104607913) (lf 132504104607913)) (node (lf 981902380739747986) (lf 1144052859924365436) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419117745) (lf 9445471630853560107016) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 103914386137229) (lf 13422362691) (lf 999913477223727184) (lf 103914386137229)) (node (lf 12953526453) (lf 1080959578281459736) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 1071955127135223822) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 8191048000041778364428) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 141303956250817) (lf 1153009475067576334) (lf 10000375941)) (node (lf 125905692598437) (lf 1135002772938129454) (lf 130857722298476) (lf 125905692598437)) (node (lf 12819325103) (lf 9298113868637915480104) (lf 12819325103) (lf 12819325103)) (node (lf 17248821409) (lf 15839158380) (lf 17248821409) (lf 17248821409))) (node (node (lf 1812111379) (lf 3211569) (lf 9932685332) (lf 1812111379)) (node (lf 130304007577741) (lf 1035953267949748324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695883) (lf 8265006135112823734324) (lf 1695883) (lf 1695883)) (node (lf 1941613) (lf 6493893499862860808200) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 3440993) (lf 1062934181703106586) (lf 101715631349897)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 98415418064904) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 936823494653034504) (lf 2023635) (lf 2023635))) (node (node (lf 10551960982613777399830) (lf 1008889888743620632) (lf 11006427172) (lf 10551960982613777399830)) (node (lf 1126004373065261234) (lf 1080958479038251036) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733455517) (lf 12013748250) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419772) (lf 6493992581253686394892) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 792711604440793102) (lf 10134560903)) (node (lf 11342766215) (lf 954865384912748602) (lf 8781650074967428808752) (lf 11342766215)) (node (lf 141300197744801) (lf 1135039058768003112) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315693605) (lf 135803645329478) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801155093) (lf 3522875) (lf 999880487445512212) (lf 46732801155093)) (node (lf 11142112670088899641358) (lf 138548666662936) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966989007) (lf 1117024661869101120) (lf 14966989007) (lf 14966989007)) (node (lf 1135039063399416036) (lf 8117233999950018412552) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 8043492070650799079562) (lf 3211631) (lf 90170691469348) (lf 8043492070650799079562)) (node (lf 9002839869819446395028) (lf 136352327729216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950551) (lf 98417029251084) (lf 16711950551) (lf 16711950551)) (node (lf 16712114405) (lf 9445732839631948070920) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218043535) (lf 954848892238331932) (lf 990882084149575716) (lf 122606218043535)) (node (lf 35738221977629) (lf 1080987066340999196) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 135800693194788) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 7674638245168773726220) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 286727) (lf 9445881521099733975230) (lf 8781641047976964751372) (lf 286727)) (node (lf 8265006124671624773784) (lf 810740301231980584) (lf 129754184122416) (lf 8265006124671624773784)) (node (lf 106115557073053) (lf 9371720700947792756776) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161129118) (lf 846775147242684452) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 900812294652502148) (lf 3408153) (lf 6051225691885624573972) (lf 900812294652502148)) (node (lf 97318121824393) (lf 963880280748900424) (lf 1071978764487606342) (lf 97318121824393)) (node (lf 15302459524) (lf 8486511174787770613804) (lf 15302459524) (lf 15302459524)) (node (lf 8121016421) (lf 1071971072536854608) (lf 8121016421) (lf 8121016421))) (node (node (lf 2080563219) (lf 3293515) (lf 90170288537626) (lf 2080563219)) (node (lf 11215908654132681343016) (lf 109962437656616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131956429430990) (lf 9371981940512506298464) (lf 131956429430990) (lf 131956429430990)) (node (lf 9372026984762365821102) (lf 999887087334047752) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86322065875085) (lf 3473791) (lf 1062946279820984368) (lf 86322065875085)) (node (lf 9076653869361316282518) (lf 16108011622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 1071955127001006092) (lf 6376104027) (lf 6376104027)) (node (lf 16712114361) (lf 7674512144379207122956) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 729663413244969092) (lf 141304359002361) (lf 693632412638461966) (lf 729663413244969092)) (node (lf 55528894308389) (lf 1008900883859898412) (lf 120960238452816) (lf 55528894308389)) (node (lf 4362592287) (lf 8265006128515753967656) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 16577429564) (lf 17248821471) (lf 17248821471))) (node (node (lf 1171471) (lf 3195173) (lf 1062937482922655764) (lf 1171471)) (node (lf 59927477755949) (lf 1135024763170685014) (lf 8781713149551467921500) (lf 59927477755949)) (node (lf 1646729) (lf 8412616113201252728878) (lf 1646729) (lf 1646729)) (node (lf 7449976939) (lf 630578719320277000) (lf 7449976939) (lf 7449976939))) (node (node (lf 1261038683667218440) (lf 3178845) (lf 7674638252865355120666) (lf 1261038683667218440)) (node (lf 1080969475564880044) (lf 16107536428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308438262509879316) (lf 1112467182413004808) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445818464107209818288) (lf 114358336749576) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6936696433977169445004) (lf 15301959780) (lf 999920074293493852) (lf 6936696433977169445004)) (node (lf 12953526441) (lf 7379454319987958022172) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 806234503185203220) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 738678309214519308) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1220741) (lf 9482770504547611443392) (lf 7674584203072756809742) (lf 1220741)) (node (lf 6641602578041397330052) (lf 954862086377865268) (lf 936845484885590064) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 9150593959243499175976) (lf 17114325167) (lf 17114325167)) (node (lf 6913024035) (lf 16577839214) (lf 6913024035) (lf 6913024035))) (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 129752305074196) (lf 82814444134824463330082835)) (node (lf 130304812884109) (lf 131956831207435) (lf 130304812884109) (lf 130304812884109)) (node (lf 128657491869834) (lf 1080990366486544436) (lf 128657491869834) (lf 128657491869834)) (node (lf 1639370194860933164) (lf 8117206978352254140424) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 6789122479188201341064) (lf 3228009) (lf 8191291202118238208026) (lf 6789122479188201341064)) (node (lf 93091568025198314593337380) (lf 136351522422836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470535) (lf 936823497270362120) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 1071931485487415304) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282395) (lf 131951596429336) (lf 129753378816036) (lf 105014166282395)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 1112492472388780058) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8117306059743079727116) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 747680011046158471) (lf 3195149) (lf 936826793187917838) (lf 747680011046158471)) (node (lf 11745419399) (lf 131953878720570) (lf 999902477678067772) (lf 11745419399)) (node (lf 141300197728433) (lf 9150368781461153497132) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369789605) (lf 135804584968262) (lf 15369789605) (lf 15369789605))) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 8117504222524730900500) (lf 83418980840616371454885892)) (node (lf 131403519221927) (lf 105563585773596) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972559) (lf 9372081002112122585152) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399366828) (lf 9445399573259522048008) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1286173) (lf 3342703) (lf 1062939682751217700) (lf 1286173)) (node (lf 516119) (lf 123158724870216) (lf 516119) (lf 516119)) (node (lf 15101239497) (lf 9395658764) (lf 15101239497) (lf 15101239497)) (node (lf 16980549845) (lf 78074720927756) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 131951865454620) (lf 1153011673150832676) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 9150611967044938924060) (lf 68723839311901) (lf 68723839311901)) (node (lf 52232909938719) (lf 2023584) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445872513899808129212) (lf 846753700457709580) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 548899) (lf 70927023841401) (lf 8781713105571002810380) (lf 548899)) (node (lf 1335331) (lf 954855489308098600) (lf 114361826410556) (lf 1335331)) (node (lf 139100905971885) (lf 8486285992607378423848) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051153) (lf 135800692457508) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1155211) (lf 3522841) (lf 7674539170375017906196) (lf 1155211)) (node (lf 101716705222793) (lf 1135017066589290568) (lf 1153052355081388102) (lf 101716705222793)) (node (lf 98531217821735768226848834) (lf 1080989266438029356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016361) (lf 1153057308252569680) (lf 8121016361) (lf 8121016361))) (node (node (lf 10671546515) (lf 3244369) (lf 7674584209669826576410) (lf 10671546515)) (node (lf 97318524526761) (lf 16107503656) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586579) (lf 1080990369707769956) (lf 6107586579) (lf 6107586579)) (node (lf 132507192107217) (lf 6493992579054663139336) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506572230797) (lf 10604339230) (lf 1062952876890751036) (lf 121506572230797)) (node (lf 3825639449) (lf 16913399932) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 806234502782550030) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 8781316788803793485836) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483101701) (lf 141304358969585) (lf 738678309348737038) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1116987274916986924) (lf 140751448047696) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 9371810772940340330536) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 2023494) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9961593105864873598986) (lf 3326245) (lf 6936714443421567451156) (lf 9961593105864873598986)) (node (lf 59926403915789) (lf 131956428505099) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 1080987067548958766) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 8707493781512778776584) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520954929289) (lf 3293533) (lf 846761397039104026) (lf 88520954929289)) (node (lf 434227) (lf 109962840309806) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 1112473779482869768) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 130851011411976) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8117414155484147122316) (lf 16912572540) (lf 1062971568588423262) (lf 8117414155484147122316)) (node (lf 16711622825) (lf 8486258964412544385052) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 16577101844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 87970326036492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 103363622961166) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1035926879670681652) (lf 1071953475719970864) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 1080989266169593896) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772475619) (lf 135801497763888) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161207443) (lf 3408183) (lf 7674638249566820237332) (lf 14161207443)) (node (lf 1062952877965025420) (lf 136355549110392) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 9298023806540972556346) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 5682263782215928414216) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 85232590957989897477251082) (lf 3539307) (lf 8707854079378573721626) (lf 85232590957989897477251082)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 1062947927477813256) (lf 14967038163) (lf 14967038163)) (node (lf 9224480056518695862450) (lf 8707800026287440527368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282383) (lf 756690508633669660) (lf 7674638258362913259556) (lf 105014166282383)) (node (lf 68723839311931) (lf 1080966175619760156) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 936847139119169562) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 9395814412) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740061028098481635332) (lf 3326221) (lf 1071934784022298638) (lf 9740061028098481635332)) (node (lf 1384489) (lf 900825487919087680) (lf 8707854098070271393852) (lf 1384489)) (node (lf 141300197695649) (lf 1080962878158569516) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443547813) (lf 140749501890630) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136316053) (lf 3522881) (lf 9445669795834234535956) (lf 117110136316053)) (node (lf 131403384938639) (lf 138548935098396) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412361) (lf 8486529204579442917448) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 693629114103578632) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 33537051025421) (lf 3473779) (lf 12617777212) (lf 33537051025421)) (node (lf 1515687) (lf 139651399532616) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 1112485874379390988) (lf 14295834777) (lf 14295834777)) (node (lf 16443416757) (lf 7674485122781442850828) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357631641) (lf 756691608145297438) (lf 8781587017975575740452) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 6420241649148895789096) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664121374) (lf 16577200198) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 990868890010042380) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1204357) (lf 70927023808577) (lf 6051198666989325418510) (lf 1204357)) (node (lf 11208532131) (lf 1035920282600914984) (lf 130854501072956) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 6862999535715749363752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1585320401457348688) (lf 1062947929356861476) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1206980094170578948) (lf 3293467) (lf 738678309751390228) (lf 1206980094170578948)) (node (lf 828755251310133384) (lf 1035944471856726100) (lf 9445723872015111913552) (lf 828755251310133384)) (node (lf 1646665) (lf 9150620983040286703660) (lf 1646665) (lf 1646665)) (node (lf 6778593321) (lf 1071986465699643500) (lf 6778593321) (lf 6778593321))) (node (node (lf 14429642887) (lf 3342675) (lf 103364428267546) (lf 14429642887)) (node (lf 132504104607919) (lf 95669054717996) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 1144046262183510118) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 8117306057544056471560) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 121506840682645) (lf 12080734260) (lf 129753110380614) (lf 121506840682645)) (node (lf 8120705081) (lf 139654889193596) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 936826793187762190) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 6936669403027247153164) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9463472261) (lf 141304224751857) (lf 936836692953399310) (lf 9463472261)) (node (lf 125905424130211) (lf 900815592314437678) (lf 140752253354076) (lf 125905424130211)) (node (lf 12953575611) (lf 9150485872852442087464) (lf 12953575611) (lf 12953575611)) (node (lf 123709890896033) (lf 16577593424) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 927837190347636870) (lf 3440943) (lf 8191093040436098662420) (lf 927837190347636870)) (node (lf 97318390243469) (lf 1135030260728823904) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 7084387492795500675124) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 5682236760618164142088) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715631349909) (lf 3318163) (lf 8781496940485470027802) (lf 101715631349909)) (node (lf 1482931) (lf 16107552814) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 12013600776) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 8117360100739585015816) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870927) (lf 864774700667502616) (lf 1153051257717391468) (lf 34636696870927)) (node (lf 105016045559963) (lf 6641602571436743295004) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 936847138716516372) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492541) (lf 1062937482385784844) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 122055320911886) (lf 2617368583)) (node (lf 6912532515) (lf 1135006070465912884) (lf 8781587024572645507120) (lf 6912532515)) (node (lf 11806492703664705568816) (lf 9150620980841263448104) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876069) (lf 103366106071100) (lf 1876069) (lf 1876069))) (node (node (lf 15944596496403) (lf 3522871) (lf 8117414150532183326740) (lf 15944596496403)) (node (lf 26941189316623) (lf 1144050654123114616) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 9298059838636526469184) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091621) (lf 6493920521460625080328) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 120407194837147) (lf 3260781) (lf 8781713113267584204826) (lf 120407194837147)) (node (lf 103915996881045) (lf 109964048269376) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150857) (lf 1112467182681440268) (lf 14430150857) (lf 14430150857)) (node (lf 8121131061) (lf 8707854069482969071624) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076311) (lf 837755301926486044) (lf 846766894597242916) (lf 122606218076311)) (node (lf 33539064438813) (lf 8486403079600620503068) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 990876588403556378) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 129751768203276) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9740205152083657170948) (lf 3293455) (lf 8781587005880947834894) (lf 9740205152083657170948)) (node (lf 3288670245) (lf 1026926277485690944) (lf 1062963868517138502) (lf 3288670245)) (node (lf 9445602264933595545760) (lf 1080966176693501996) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927751) (lf 1112510068198965328) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309074) (lf 3227975) (lf 9445723839029763080212) (lf 7822230220957885309074)) (node (lf 1071953480082833550) (lf 116558836432926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184724396580942) (lf 9150620998433449492552) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735783) (lf 8707556831907562078216) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129237020685) (lf 3449251) (lf 14899478622) (lf 51129237020685)) (node (lf 1466535) (lf 126458870415456) (lf 1466535) (lf 1466535)) (node (lf 16711950489) (lf 936825693676134412) (lf 16711950489) (lf 16711950489)) (node (lf 974935) (lf 9445372553860781031436) (lf 974935) (lf 974935))) (node (node (lf 123705863954585) (lf 900806796221415454) (lf 9445723847825856102436) (lf 123705863954585)) (node (lf 139101174472891) (lf 7379472340983537303592) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862863) (lf 122057804480606) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358887647) (lf 1152998479011299340) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 548869) (lf 140203773386943) (lf 9445669791436188024844) (lf 548869)) (node (lf 123708011454617) (lf 1144001176099864606) (lf 114361021104176) (lf 123708011454617)) (node (lf 106115557138605) (lf 1080958479843557416) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194702) (lf 140754065555584) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 900812293645844612) (lf 3277077) (lf 9445795893325266255886) (lf 900812293645844612)) (node (lf 3825541129) (lf 1135012668542779456) (lf 1071977664975962182) (lf 3825541129)) (node (lf 15369674953) (lf 8486403088396713525292) (lf 15369674953) (lf 15369674953)) (node (lf 135255434215590) (lf 1062963873282097232) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1677910035) (lf 3195211) (lf 87971265560602) (lf 1677910035)) (node (lf 26941189365801) (lf 98967321215016) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080987069898670280) (lf 1144046260975550548) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 87970057601032) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521223397517) (lf 3359103) (lf 936845490254381104) (lf 88521223397517)) (node (lf 1368215) (lf 16107995236) (lf 1368215) (lf 1368215)) (node (lf 1117015867253129368) (lf 1112511163147206668) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 70926620958785) (lf 8781316789903305113614) (lf 1204363)) (node (lf 29140078338083) (lf 837764098019508268) (lf 15838576710) (lf 29140078338083)) (node (lf 1564735) (lf 7084387486198430908456) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 11812134960) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 85771370446980) (lf 3359011) (lf 936836693356052500) (lf 85771370446980)) (node (lf 26941055082509) (lf 1026938372113596502) (lf 9445795929609149972560) (lf 26941055082509)) (node (lf 1477224663142154248) (lf 9372062976718496792620) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1621361843396739112) (lf 6051162634893771505672) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 1261021641035644936) (lf 3424599) (lf 129752707727386) (lf 1261021641035644936)) (node (lf 864788446912544936) (lf 123156845821996) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 98415686901772) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 96766150443016) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 121506572181645) (lf 14228217940) (lf 1062963872007028816) (lf 121506572181645)) (node (lf 12416622761) (lf 1144046256949018648) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 1153019920428040206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 8707556834106585333772) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 9482770506747171700960) (lf 90169483231246) (lf 11074117765)) (node (lf 125906229469349) (lf 837768496066019380) (lf 140753327095916) (lf 125906229469349)) (node (lf 12819325087) (lf 1080981569588084776) (lf 12819325087) (lf 12819325087)) (node (lf 141302345375905) (lf 16577822828) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5570207763) (lf 3244337) (lf 114359142055956) (lf 5570207763)) (node (lf 103915460010125) (lf 131956697292900) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 9298023803242437673012) (lf 1925339) (lf 1925339)) (node (lf 59930565189677) (lf 6936615357632695353352) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10805780617) (lf 3514795) (lf 1071941381092065306) (lf 10805780617)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803989) (lf 135798813409288) (lf 14832803989) (lf 14832803989)) (node (lf 2023603) (lf 990866690986786824) (lf 2023603) (lf 2023603))) (node (node (lf 10551960982613777367054) (lf 1026904287253135384) (lf 114360215797796) (lf 10551960982613777367054)) (node (lf 9224227824150620029082) (lf 9297933718055750565916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 16577151002) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768237) (lf 6936714439023520940044) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 7674638246268285353998) (lf 11208302727)) (node (lf 15503532199) (lf 963872584167505978) (lf 8781713125362212110384) (lf 15503532199)) (node (lf 106115557171377) (lf 1144046258022760488) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328745918501) (lf 120958292295750) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 46732801187861) (lf 3195197) (lf 1062930883168223252) (lf 46732801187861)) (node (lf 11142328850567662002214) (lf 94568469331996) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040730831) (lf 1135039060378615872) (lf 16040730831) (lf 16040730831)) (node (lf 1080994218402152620) (lf 8191020976244990836744) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 8043618172539944263818) (lf 3244399) (lf 936838893184614436) (lf 8043618172539944263818)) (node (lf 9002857884217955877012) (lf 138551351017536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868617) (lf 87970326437900) (lf 16711868617) (lf 16711868617)) (node (lf 16712114389) (lf 5460875833932270125068) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592719) (lf 1008892087766876188) (lf 999889283538534436) (lf 122608365592719)) (node (lf 68723839311925) (lf 9371954881531346681884) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 1310771) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 8191147079233580695564) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 548871) (lf 9445881518900173848766) (lf 9445723834631716569100) (lf 548871)) (node (lf 1008911880453079196) (lf 837761898996252712) (lf 130853695766576) (lf 1008911880453079196)) (node (lf 139101174472877) (lf 6641611585233067819048) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918370892693662) (lf 90164651515940) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 106507) (lf 3424537) (lf 84672327663636) (lf 106507)) (node (lf 101716705222821) (lf 1008916277022687304) (lf 1153043558988234822) (lf 101716705222821)) (node (lf 125358554284164) (lf 1080987067414741036) (lf 125358554284164) (lf 125358554284164)) (node (lf 6913040457) (lf 1071971068510322768) (lf 6913040457) (lf 6913040457))) (node (node (lf 5838725143) (lf 3342667) (lf 6493992588950267789338) (lf 5838725143)) (node (lf 1369121227842879528) (lf 123156577386536) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 131956429430984) (lf 1117024664016584800) (lf 131956429430984) (lf 131956429430984)) (node (lf 9372026984762097385646) (lf 1062937482117349384) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 103914386186389) (lf 3309953) (lf 1071953479075741744) (lf 103914386186389)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 1112519959240359948) (lf 6241869907) (lf 6241869907)) (node (lf 17249018041) (lf 8117234002149041668108) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1089541) (lf 141304359002353) (lf 7674539167076483022862) (lf 1089541)) (node (lf 55528894341157) (lf 1026915282369413164) (lf 122059750096976) (lf 55528894341157)) (node (lf 8523358271) (lf 1080969474959999016) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 573491) (lf 15101321377) (lf 15101321377))) (node (node (lf 43433863667727) (lf 3227941) (lf 1071944682177413140) (lf 43433863667727)) (node (lf 59926672416781) (lf 1144031962425442390) (lf 9445804943405474496604) (lf 59926672416781)) (node (lf 14027399305) (lf 8486403089496225153070) (lf 14027399305) (lf 14027399305)) (node (lf 7315742819) (lf 7674476113383164837896) (lf 7315742819) (lf 7315742819))) (node (node (lf 1261038683667202056) (lf 3195229) (lf 8117360110635189665818) (lf 1261038683667202056)) (node (lf 1080969475564880040) (lf 136350985551916) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832804051) (lf 666607519627640840) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731607728) (lf 120955406614536) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 8117288054694580748428) (lf 15436177510) (lf 1062970469076795484) (lf 8117288054694580748428)) (node (lf 12953526425) (lf 7822176177757792567324) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 9932529684) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 10738565132) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1351813) (lf 9482761497348356702400) (lf 8117306060842591354894) (lf 1351813)) (node (lf 8412526040113757855906) (lf 963869285632622644) (lf 990888681219342384) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 9298167911833444024360) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 17181335680) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403094675) (lf 3391797) (lf 130851816718356) (lf 10403094675)) (node (lf 846773498580074636) (lf 131956831510630) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1135039059573309492) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517228) (lf 8707502788712033533960) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1269787) (lf 3309929) (lf 8707800036183045177370) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 1112503466297262088) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 1152996279988043784) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326811) (lf 1134990678310223896) (lf 130852890460196) (lf 122606352326811)) (node (lf 35738222026805) (lf 1080962877084827676) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 98416626024474) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 8191093036038052151308) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1122313) (lf 3244301) (lf 990869989521670158) (lf 1122313)) (node (lf 15503581351) (lf 1116994971498381370) (lf 1062952873400778812) (lf 15503581351)) (node (lf 141300197728417) (lf 6862999537914772619308) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443613413) (lf 129754385449030) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3375425) (lf 8191291198819703324692) (lf 117108525670547)) (node (lf 105015240155279) (lf 123155772080156) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714383) (lf 8486466154184659615816) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 6051225685288554807304) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 3482023) (lf 1071946882005975076) (lf 15944730714125)) (node (lf 93696104730989123072213014) (lf 126457259802696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950549) (lf 12013633548) (lf 16711950549) (lf 16711950549)) (node (lf 16980549813) (lf 6493893502061884063756) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104910) (lf 1116978478823964700) (lf 8117504231320823922724) (lf 8191210140627843104910)) (node (lf 33538661785629) (lf 9150620974244193681436) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451359) (lf 96767761080368) (lf 69825364451359) (lf 69825364451359)) (node (lf 9335178535360133824700) (lf 8117414146134136815628) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841377) (lf 9445795892225754628108) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 963862688562855976) (lf 120958896275516) (lf 2617548835)) (node (lf 139100905971869) (lf 1080959579355201576) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 936847139790258212) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1171595) (lf 3162395) (lf 8117261028144852451348) (lf 1171595)) (node (lf 6789194545579406164104) (lf 1144024265844047944) (lf 8191345275000580702288) (lf 6789194545579406164104)) (node (lf 98530627489893313900199942) (lf 9150611975841031946284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912811049) (lf 1112518865097424988) (lf 6912811049) (lf 6912811049))) (node (node (lf 14429642899) (lf 3260753) (lf 8117306067439661121562) (lf 14429642899)) (node (lf 132503030849709) (lf 136350717116456) (lf 132503030849709) (lf 132503030849709)) (node (lf 102157552558725185994768402) (lf 9150621013826612281444) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107185) (lf 6936714436824497684488) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121508719730843) (lf 11275427880) (lf 114359947362374) (lf 121508719730843)) (node (lf 8120639541) (lf 17047617662) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 12013649934) (lf 14832853203) (lf 14832853203)) (node (lf 8389615723) (lf 720660612170072076) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 141304358969537) (lf 10738581518) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 1144008872681259052) (lf 122060555403356) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 8412616109902717845544) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 13959299123) (lf 15101305041) (lf 15101305041))) (node (node (lf 81605370723245044522893318) (lf 3457325) (lf 738671707447132180) (lf 81605370723245044522893318)) (node (lf 59927477723149) (lf 131956428857440) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 8486529190285791756334) (lf 647179) (lf 647179)) (node (lf 13355992209000642732130) (lf 8781280757807751200776) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10805780631) (lf 3342685) (lf 8117414153830718210074) (lf 10805780631)) (node (lf 483379) (lf 123156980039726) (lf 483379) (lf 483379)) (node (lf 121510330785941) (lf 98417029218312) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 140746616209416) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615890572) (lf 17046790270) (lf 1071978767843180638) (lf 8117414157133615890572)) (node (lf 16711622809) (lf 1080956280014962716) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 846775146168942612) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727732019293) (lf 936836692819181580) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 9530032142) (lf 2617319431)) (node (lf 8412526040113757855876) (lf 131953476067380) (lf 8117504237917893689392) (lf 8412526040113757855876)) (node (lf 70922862567473) (lf 9150611973642008690728) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 936847140595564592) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3424567) (lf 8117360107336654782484) (lf 14161240211)) (node (lf 1062952877763625100) (lf 138554572365948) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 8486403096093294919738) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091627) (lf 720657313366704136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85232590957988797898440714) (lf 3178861) (lf 8781641055673546145818) (lf 85232590957988797898440714)) (node (lf 103916265447573) (lf 16107651130) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038103) (lf 1071955126732570632) (lf 14967038103) (lf 14967038103)) (node (lf 8389599349) (lf 8781587002582412951560) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326799) (lf 774704907143184412) (lf 8117360116132747804708) (lf 122606352326799)) (node (lf 33539064504365) (lf 9297996768450533867548) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520860) (lf 936833392875012122) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719037) (lf 114358605185036) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740205143286557491204) (lf 3162383) (lf 1152999578522927118) (lf 9740205143286557491204)) (node (lf 26940786663433) (lf 954868683447631936) (lf 8781641074365243818044) (lf 26940786663433)) (node (lf 141300197630113) (lf 9297969755648862617644) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260004) (lf 990906273405468723) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 117110136348821) (lf 3547567) (lf 8191345242015231868948) (lf 117110136348821)) (node (lf 131404458745999) (lf 92369580261406) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513262256791076936) (lf 1080989268317077576) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503516619794991923246) (lf 7674539163777948139528) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129237069837) (lf 3539315) (lf 1310790) (lf 51129237069837)) (node (lf 1515671) (lf 16107864148) (lf 1515671) (lf 1515671)) (node (lf 16711852185) (lf 846775145632071692) (lf 16711852185) (lf 16711852185)) (node (lf 991351) (lf 8190993956846249820172) (lf 991351) (lf 991351))) (node (node (lf 106113677910173) (lf 774706006654812190) (lf 9445669804630327558180) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 6641602578033813061672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862875) (lf 135803645984848) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634616894) (lf 999876089399001100) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 81373390077966) (lf 1335429)) (node (lf 15235063971) (lf 131952670761000) (lf 140750105870396) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 7084360464600666636328) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1585337444088922192) (lf 1071955128611618852) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 1206988890263601156) (lf 3326235) (lf 10738630676) (lf 1206988890263601156)) (node (lf 828759099802173576) (lf 131955623551060) (lf 8707863116264642429008) (lf 828759099802173576)) (node (lf 5436416071) (lf 9371981911925203976236) (lf 5436416071) (lf 5436416071)) (node (lf 8120770601) (lf 1112519965682810988) (lf 8120770601) (lf 8120770601))) (node (node (lf 7895918115861830975622) (lf 3375445) (lf 10335338522) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 98967589650476) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698602707) (lf 9298276032309361573990) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347153) (lf 8191093033839028895752) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 103914654638221) (lf 12483387450) (lf 130852622024774) (lf 103914654638221)) (node (lf 3825541145) (lf 1080949682676662296) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 936847138313863182) (lf 16846151899) (lf 16846151899)) (node (lf 8255266875) (lf 693631313126834188) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10000343173) (lf 141304224751809) (lf 990879888481943566) (lf 10000343173)) (node (lf 125905692565667) (lf 954858787842981934) (lf 129757271130206) (lf 125905692565667)) (node (lf 12953575599) (lf 9298059825442386935848) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 14765416540) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 927837191354310794) (lf 3457327) (lf 8781388850795878055956) (lf 927837191354310794)) (node (lf 130304007577765) (lf 1135030259721961539) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328519692063621130) (lf 8264979113515059462196) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040943843) (lf 720654014831771656) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805780629) (lf 3342687) (lf 936833390257684506) (lf 10805780629)) (node (lf 1532083) (lf 136351119769646) (lf 1532083) (lf 1532083)) (node (lf 14832803989) (lf 16577003528) (lf 14832803989) (lf 14832803989)) (node (lf 2007219) (lf 8707655911099364409352) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 900803497686532120) (lf 1153052357229019246) (lf 52228882915343)) (node (lf 138001528627387) (lf 6862963500321660567580) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890978005) (lf 1112503467102568468) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889361469) (lf 1071944681640542220) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 129751902421006) (lf 4764852231)) (node (lf 6912598055) (lf 1144013270727770164) (lf 8191345257408394657840) (lf 6912598055)) (node (lf 106115691421857) (lf 9298194933431208296488) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693667) (lf 103362079539260) (lf 7315693667) (lf 7315693667))) (node (node (lf 29138736029715) (lf 3359035) (lf 8781496937186935144468) (lf 29138736029715)) (node (lf 34637904994319) (lf 1144052853146370172) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449862223) (lf 1080987068756918336) (lf 7449862223) (lf 7449862223)) (node (lf 132507057823917) (lf 6936642379230459625480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102814874558611) (lf 3309933) (lf 11007164452) (lf 102814874558611)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868629) (lf 806229005090111500) (lf 16711868629) (lf 16711868629)) (node (lf 8389566549) (lf 8781641045777941495816) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 864776899690758172) (lf 8117414159328276348964) (lf 105014032031887)) (node (lf 68723570860077) (lf 9150485866255372320796) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 1112518860668239898) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664527069) (lf 130851279847436) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110512261111943) (lf 3326223) (lf 9445669792535699652622) (lf 110512261111943)) (node (lf 31338833158153) (lf 1035933476740448320) (lf 1071971067906097222) (lf 31338833158153)) (node (lf 9445602264933595480224) (lf 9297996777246626889772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6912794663) (lf 999913472794427443) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230218758660702340) (lf 3260743) (lf 8781650059574266019860) (lf 7822230218758660702340)) (node (lf 1071961176731410574) (lf 117658348077086) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184724396580936) (lf 9298194951023394340936) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507192058031) (lf 738678308946083848) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51131384569877) (lf 3187075) (lf 15839002732) (lf 51131384569877)) (node (lf 1466519) (lf 16107962464) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227720) (lf 936847138179645452) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2040055) (lf 5682263784414951669772) (lf 2040055) (lf 2040055))) (node (node (lf 123708011454623) (lf 963857191004717086) (lf 8707863092075386617892) (lf 123708011454623)) (node (lf 139100906021045) (lf 7822194198753371848744) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862815) (lf 135804585508958) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 8117504218126684389388) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p39245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c21483cf152228f412d830b06de30d422c49bb937a273c4e289bf103e272c4e887a110161bf434b89c891e3260c467489386ee0dcc04c809703d218bc0f9438f84b6096454e8a3f27062a7a1b6c393066a0a0413c92e306a10dae43088d306dd0c0e00d83030ade15e424543038efe224c3c8830306da0dac1d583b707620e3c1b98997151a15cc2b38a99149e29e44e18aa50ec203945338825103e0f3c5568aab155e0d3c3d088cf1016216438188f113752a363bf88930f220ec41b989971542157c53c8aa5151a209440f8aad15562abc3d0880b0dfa1a5c5544aa18036122a545caa1104a29da520ca5b104a2922449c9970eca1da44498a4f14a6159c34e8a4a91271d94449856726e128e685d861b2171270601480211016203438186fd0aae4da2449c7650ec61ce43bf8997154e2ab44498aa5104a205c53c8aab155e110c348880b0dfa2aa2449c765154e08b43b38a9900521da400d8253004e00842be857901fe270c0448a8d01ca01cc76c43038efe265c1b9838f07620edc44983030ae6157c2b78a8d14f2270c5338aa500e610a41e78825103e2aac5568aaf025a1e84447880b10b61c0c47989bb93762902181c99711260edc1d8838f06e60dc43bf80990606270454c8a770ace15945458a9b00e6209440f8a9f15422a8c09687a1111e0f2c405885b14ca1c0c4798429079e28fc4ddc30b08b1224e1d583b707620e3c1b983710efe02644dd8a49149e159c2b28a4b14a201cc412881f14ae296c52f812d0f42222c1e5880b10c2291c38186fd11a60cdc2148a3914aa09643bd836e8607009c00d83ab076e03fc1d8899700421d84181877b27220394449856701124d5c6974893866a0e3c53c889314cd4e164678859111a04a2181c3b106ea0dcc4cb809727124e1453c8a67270e096452083030dfe2aaa9c2c01b27094e3e3a48686a71b209440f93930f4e2b7a9c4d389004e006c1d583b701fe0ddc1b98099012e4e340f9938ea7270cd440f8a73112704a41e78893069e21744685391876e0ec41b9877f137a27244e18565271727144e7881f139627443d086fd10154e2612d9389270e4e2c533c37306e2026453383cb0f5a1e9c557881915594e3e010801b13922aa450180e50ace0224548807326e54e3600d938d270a2aa29c6c25b27124e1c9c5837706e60dc426484c50132025c53383cb0f5a181c308862f03d14e2e1b983710132159c2b28697151e298c40f83cb0f5a2a5a9c4c3b114f2159c34b8a74a70f1d8419a83b7071e006c21483cf06de234c43088cd069e03944e193858ace122a970c12906de4b84445538384de1bfc3445381911e25f4479537f8ec61e429bec4430f4204444064a07813227cc5038a3726f229ca9bdc41103654dae4d38991004e006c4c980fb26d6038c31781ff26e626529bcc15107ba44729bbc74d07194dd601380210aae074c08f41118992131404c80970052008400d8609022207ec0f453738132025c75d8ee7037e3b529b8c01b09194dbe0f48608a6db047c1c6536b81c63b5a9b4c27307194d9e7c0936582ee42a2302c60503e54ae619f92b8a6c70cfc3c087ad0ea928be517822b0452294a517ca2f045a28929b0ca7d045628a29afc33d06c10d9619e8364939f27144e7882513794d768e0920d056a3f429adc2b724054d663cd83bb866e0eea95cc7ad25714d5e03989a2a6ab262449242ff8f42202a17ec2fd07020bfa9a9c63b027e4d460ce821281eb03d4248534f843a09ca443c969110d4d362cd816486bf0cf41af47f18fe21ce43f6534b867e1e9c1e453498ed61fbc9a3c7490ced4d1619f83c2a6871db43f7534188564cfe22e933d86de30d697088ee89071e0c13586570d0911fe241837308fd30c661a8c2d103630c299dc37307020a7299ccce51a4220646915337833a151c2e9533583420124053483b9076110c4065333808e4c1a998c199265f025402280a6929f11cc231838c90af215c4a740a9812a0b2c02380a8a65b0eb414f932b870211ea994c045034e029a993c04909194c964be88d6a647025402480a8950b2b7455d881f15094c861d683b304214c7e15e80a8931b263445fc96f117d4c76133868885370a6c1ba82a08223044c0888609099200b298dc09701794c66349869f14394c5e137864f0d094c56509869515214c4e518869514114c4601c82a7261f027c986c30f261721b44c088c4a613128c9745307812a02a2982c285061d4c0e2dc930190e24bfe4b48932a5fb1dac3aa52fb806a0a0403c52f98d72133297bc13b01f14bd6391850c916724f445952f38b3a1d52978c7150d721b9a977c2e101654bb6274850aa5d7168426652c980724b2404fc08f013d4ba602c80788167024405952e787660a62972c98312e123e64bf88f8a5c70dbc46692e19312234a96fc291010d4b7602f80b2a5b71c5496cc4e70a154b5e33e8c86a57f113c3d092bea5ab21ac969c97f10ed4b4609a838ca59f25fc44b52cd9132260443c52cb92be24f443952c9846a22be4378979115d4b1e27480bca58b130c28452c386d20db422d52c18a22154295fc7810bfe20c440652bd89d61c3a95dc78304ce0e3295cc44907954ade27780c0849308f4124802c8d1709bc34552b59a361a4463152b38d1e3402684c2670d09090e3bd877d1a1108ee11d82430059) (ReplayFast.packedGroup 6 0x27145608a6914a229ec3ad86050452039421484ad14023c4c1b6c10906d9273e4e7881b1355273e26485d1139e26ac04c934b054600a400d882726e21ce43d08a2313a22a245398c35049a2b3c52f83d727114dc604c934b054600a400d93810fbe4df454086dd04a24dc41b3c33d06cd4df604c934b054600a400d8c35049a4e1c9c58a0f141a287c50a83d70dba03949be8a1aa71730d404c934b159e4e244ce83d7133d4e2685a89a701ca26729c3c9b913961b749c3538181324d2c3f4876f0ed64e044dc93878d36271a9c0c2a30052006c1269375141e283450a8a1b07ae03949bec22f21694dd634d89aca6e30a8c014801b049a29dc50889bd14c229249b080e507ae42d29b7c81b103a29ea9b4c70305f94d9e01480211372283450f8a2313aa1e0440680e110164dd437e870304e636c41c649bb81320cfc4dd4acf854608a45178a57159e297a9b1c7a10fd14b8e04c8095216a44440b78fc6a1bb0c8c4d850bd812a00a400d82cf0dc6094a848c09515b6424451b4c35867a0e941b14a87986a2a1a848c6e105a934be4f6832313ad30d640d8827151228a454087a115a71b843f44acf8f421b743f44aaf87de0f5c4ee49fb879a026404b8a4914522a244de89df066a1d7420180e114c20d3c84588cf02a221644fd888d089e07a40828128955b102c20a8aa79452209c5164aa382a2440a550ca191042288252dca511042296a54cca87157a208c53d4a879042209c5434a97804e006c54ac53f020107be22081e883d707ac1c181ee952328fc0be8a8d82e63e5a520c099012a2902545c78126f91816227860494f342440bb90dc94cf2aec26484c5074a11f4221844115ba183450285e922f9294e3b787ea90bf217c47a4a41a6ce422a51fc099012a3ee4854816f2215270e2648099012a06bc0d684170ba1116622c89bfa70204b2447c97d111d26ee21e83c28c0b026404b811b0c090e3e1d28775067a00a400d838e86070c0c4d9438f88160d841b1853f0fe21b7437082508607265c3bf838f124a0c0c2b987670ade292c3c88a5106ea0ec434b8a4914aa207c3448a570dfa297a181c925071e0c0c2a5877f132e13242628099012e26ec52889bf0eca1e441b9837707622924520881f14ae297c36e87a10fce1fa440689cf26dd26fe4928a510a96009c26485250efe132c0148a53137e1e441b8837307622924520881f14ae297c3d0875510161bf432d49bf8efe1ce43b18a4114b6205c52b8a5f0886202c37e869114a926ee492857914961a5c52a89bb0d3a294a4ddc77f0eca298c1ba8790924b1dfc3b483ab0f210e3e3bf801b071e1e443b2876709210e4e37e89c8871f265c1c9834506061df43bf802700360dc41b983b10f1a0edc4dd85790ae603fc1c789bf14ee29ec4de876101ca042c4e18a61147e2a2453387a1101a1774960892510c229d6445812894cf29dc53d84c90ba22a1c2d690c8947f1df421a836c938702641e587a70f5a2a1c40b8a88937f152c01384c90a4a0ddc1b983710efa270c08589bf15361d840728a670e9228fc53487a726c62af440c8ac0947f1d843be8a3e94cf02641e58a69147f10a41b649bf82160ddc1ba837306e20e4c3be854b0132207c51f938f0796299c54f8aa30dfa26fa533c10b0efa1d8407281292726222c40688610bba24949604a4fa6aa222a51fc81f004e13242928393147e1d24533876101ca293c9b1938c94cf2a2c3d08aa2949f20941c983350ec20394094939311161e844308ad114e2234c12d8a74947f131440f8027099214941c984cb013200a41e587550cb628fc304880d149d28fe4128099012e07a451f8a71151610a43b080e506d928fe51f86690fd128fe4e786690fcd273e2648a669387009c26485250996131404c80970052273c4e2938b14f10e3e181854b004e13244dd85730a4a15e41db878d07620ddc1b98371132e0e4c3bf84cb098a026404b8029138628fc1c789cf138a29e640f89cb13a21e843aa880d0cb6182436e81e90fce1fa4533c1a30ba50e3e1b9837107260cd43be80990216299c54d838f1516207c0968aa311161e8443083cb11a6299453ac42906dd299e08583350efa0264288876101ca04ac445888d10c2216449288cf12424b041a7852d079a0f3c30b934514d128fe3be8a7714f626f4288876101ca042c095888b111a218442c892512424b0430b852c938726ec2b98579076e0ec41bb837506e60dc44cb8393068a0cd4181877f013200a400d8a6304a61a1c3a483cb138629dc4de8a7d0ec20394085822d02560d4451ec8f11119270e013801b068a03fc1c9854b0992131404c80972716042c51e89c30c0e07cc51f881f149f2a8c3b080e5272528fe264854b098a181c54d8ab115822804072822d0be242f251ec393066a04b454f8ac7111a1d84072822d10b2233c1a849bf86ea0dcc40587490d0926ee1db83b106ea0dcc1b883030efa1dfc4cb8aa10ade26ec08589bf0d2e28f453f8a630d3a29f251ec07306ea28fc51e8a4f14c62acc40f8ad294c7193c3434a4f8d3a2b2c40f8ab0947f2b3c343864f0d3a2b1a51ec37506e60dc41c983350132270c5598825025a2b4444587a110c20f2c40588d314d61c0c2148a4304b20dba4e1c6fd0d1126fe1c98335013229d45478825103e2a545498a970f420f2c4058a630dfa)) (q (ReplayFast.packedGroup 6 0x216c2188335066e272c5308a3b0ede0c2c3f387171bdd216e04c80951422283c50589f5143a0cdc214825f06de234c46b886110b6222c4518129038a036c0a881af132521764eb87a1132e1e0441d85fb211a110c44985dd10161bf450189f7074610c41998335119a0e944e544318eee1a545218a6b15520964218836f11b6217449492c10d3e2a742b6931487f31e041c983031336110c1fc88930b5218ec31189d71076203c3a687931362423437e8ad711c21d5c48f8a03937227ee34a89c8923f247c4fa89d98d2a280a48fc91f141e1a54535491f82120e8c3bb83370866247c5058a1d04be0dbc46a88db10b221744b889292632284c2b68563142a285c28887350cf6154a48fc3a30eee247c43088d306de096c12c8a42923f009c010891f0d3e1a5498a856d0ac62a7408f8aa90a2214b41c680e5074a29524cdc303136a208c4d048e194421a5456843f987f226644d888e1211a266a470c393060623844c849a981c629024cfc69f15252386221889307461ddc4cb89b5133e096419b83df0f3610c41dd88e110b223541b7869f0216268c2b189a893af026404b85ff03d523363c080270042202c40689c115ae17fc9b6489381320cfc3d683ca87f326444eb8393060626c400d8027080e103407c83f9079a110c04c8095211a0c8c4cb89fb0902224c4668a4713f2276c0a88a41147e05f47cb48cd87461ddc19a875d13fe27644ee89d304b210c4084836f11a62184466834f01ca1a7c4f2856d13c527fe0708a4093f7006c01380f908861e0401084690c5e07fc406880f01061d3456b838d132626744ca811f01c24dcc2b1935693af110c4eb83a521ba11ea4fbc10b021227fa4ebc9b11387025419182d5012a00a400d83230dbe094c1674393872626aa4dec3a504a50e8655e8ac126de275c55b4393872626f4181882110360e844fb89c314ee2b7c51b840f212127de5108a09143e275e20786e10fe1270e1818821136a0e841c989bd01320254014801b0f42270c519840f13761fc456987eb036a29b4371876f13da094c5638a5707b208b48ef49c38742110c3c087a110160e4c4de83030f0e1bf44e185830eda1fac207931293870e8422187810f42202c37e8393137a0c0c30289d713861db43f5840f1331275e2218781067a0e944e049c3804e006c07f89c30fe21b8498949c38132270c1fe840f1456275c51389f7144a1fb607385af02a2425a1d0c303104e206c1c989bd0f0e009c00d8a9914522a045088a890dc20e843d087ed0fce1064556876d01f2160c4fd860504190e4e181839326de2914538ca89104e2b02522c3030726291450c9361156d296e479897b92fa25ea522c30315321e844138a81144728443c086950d3629fc53e83fb8dfa193c342838110150e4e4de8303158a288c55e936710420e4c2048f8313e10e4e4e88abd211a2914221878115420e8456283cd14b60e4c19a875d045227c41a6869507f623345688a7110c21bf421888df10161e4c1dd53678606288c55e89d115424d863c086950d362acc55886fd217b193c3414aa582160424552860514012af656f8ac1102a2af256fc82110362b7a7c1c9d11542026404a89ab104242345228f8308d645ec88181771f5d423604b831d26d13e0e04c8095060e482488d81771fa12b5e01480210dfa1c0c13949d1956e208456b439382da2a8456282a30052009c00d824d01f2296c21189d1072610f43c087ad1015288e18189bd158a0a8c014801b0822102c1268a231f06274600d802701f227cc4e8881b138a423452849d193a2297c846c0e104522b3a4f9c9e7103627ca7c1c01b004e03e43c084430f42202c7c183930d2a27b437e89ea9f07295c37e89cb8d2a29521c9c2290d2a2b3c070839313952b3e04c8095217642340bb8f829447006c0138303137a2b14208840b01f226e450c89d5141a206c0708a231482110c3d0846926cd2b161518099012a00a400d89bb1356208440d8acf158a28845078a230fe21e8456986dd0fd606d41288a1b0ede275450683dd045e477a562c2a31356208440d8acf137642f45388a7308862b1285ec2a31356208440d8acf217a4d842218ac51369477e04c809523bd2b163c087f10f421b7440586fd0d2a1a6c56253618546026404a8029003627cc56f83dd0fe21b741288acb0456477e8ef911102ee3f1a85ec9b7012a02640da89b515a7009c00d87a10fd61db43b780fe959f132c56d8ad70fe21e843738a9b8ed61faa4e7c47b088228040a8911c937b0c0c2648027003614ec2e985d1137a06a40ce80ff0ede273c54d83a508fa110c553c9ab103626da54dc2a30052006c9b78a9b104e2a045088a890f421fa436e825126c2457a54dd36f054600a400d8a1915821e8455b87e90dba0944558822b22bd273e26485d10ede2a6c9b789cf145a2b043d08ad3156d2a6e23f83a508fa110c4d58a7790362b6c1918a36937b0c0c3c3853b0b0613242e885d3013202544de89c3035a29dc4cc809521ba0b543ef8c35217929de9b789cf1582181410849cf812a00a400d8827150e28a43b7876b0fbe094c16b49c38822106455349bd860614ec26485d10ba6026404a802900360a8c4e781ad13861044202824d26de2a6c4138a4914ee28444de822901ca427254dc2a30052006c12687870b0616243bb8a191536) (q (ReplayFast.packedGroup 6 0x2adc19289ce87430eb404a881b15b60c9423d82d50882281a1c9c76d020a03c43f4839301e727cc079811194a2206c52f40f381324d2c014801b0222206c56d8a73064a1b7437083d9212209540798aca822302649a58029003629a41ec8110872703c41d684cb098a1e04221880b08f60c6438b831f0e161b9c181c26714c504160fd87a10fd62a5c0828a51104e2922082c1fb0f421fa404c934b0052006c0828a6913ce29ec1e78111956e1b743708255156203cc516410581324d2c014801b104e2a1c54089df05462abc36e8a7d04aa03ce11792e281e30c0c0788827103604440798393020a0e842118aa7075e110c1fd841108f9108e50f8adb133e15a454543fb875e13243c08a8b08861e842b086051016120443085d3071f1c5c3f340f181e60e4c1818029003628641fd8ab701e21a5434d8ab31562193c3b586dd0cee093420789c281e30e4c181810501e6044450c83fb08462adc1d784c90052006c19e876f13360e3c20580f108fe0d842e9813310ba0942211ca8b0ad21a7c54743fb86060e4c50c80f303f61e841fd411181e60e4c181811103f61e842118a1907f72adc3c086950d362acc1fd8ab088470c0c4138111072603cc1d0c1fb15021e84511436d838a09ce1b79325114507ee9b78a708223041409f80f307260c0c4cd820103f604441fe8993074204fc26485610ad2174c1b68272822304140fd8201029203cc1c98303099204444f98a8b08861e844f6856110c2174c3f54111820a03cc1c9830302220e865458aa6822326ec08281fb040203cc09f899b072613242b085d30fe209cc08889b084e7026450c8a15141a27d43f68a0e82670a8c53b83a08223026404a802900361b743708253145e4b8c567817102f603d60bf8fa281e70e4c08283031532274455e885b01e623842218781075e03d409b813302222034407874d15ae0e32099c01b0ac215a424540f58886224c8468781075e00a4010801b08fa12041918423067a07bc09980f5071a09cc56b90bc91c3279c41089f083df07bc52040f390b60c0c1c98a99157a110c3c08105075e274404c8097012a00a400d8201036606bc2408409081a03cc099824d03d22184248848b0ad20444406880f0e921c5c33b48618f02132426287390e7e20344e0860890b70e4c26485fb8a7617421a7c335069d0e4e082857b07260c0a218c7810f4220221fcc7810f42202496d87e68727265c1b6c69f134507be06d8099012a2a42082c3f9136e0c0c0828815136904164c8839311c2156c1fc83030eee04140f7899b086207fc4ce875d132e264c4db899501c210ec1b6443191c207bc4cd83930ab6026404b89930862188c0f5899d01c2216c4ca4431872623842ad899303de266c21889ff0bf510c647081ef133604141c9855b0a4e15b42188073149627fc4f141ef872623842ad8027003607bc07c455b8b9a081449441ef820a23841c98027003607bc10280fb0ada0e3c5498073132d07be08288e10726009c00d89b901f6149c2b6838f086201cc549410586060e8c4708393004e006c430891f1372041406d80f901f604ac20583a50ab611f422089f6820b0e4c47083030746218448f89b90132025c4cd89990256041408489a903de274a4d4c099012e008400d8a411dae188c04481eb0ac627da4ccc39311c20c0c1d18861123e26e404c8097133211040f48105025926661d1899301c227e4490c1090259247e10281ff025e04b406d81091336274c07089f890c30c0c47083930042006c4468859119e24844308527123e0814041936a923f1d6c29383a3004e006c4dc80fb133626643ad83a3143e247c52b899f0b5203942b1852d0a222aaa4ccc527004e006c07d8099012e247c31181eb1332276c07189f893330cd4072834f079a26ec4e18aaf1331247e29385fb066a27fc07289d5069e0d441e682291a5e11fa430c8e10726247c43089a91373173449449a9804e008400d80fb13ca266c52680e101063b5a4cdc33d08160e943b7836290c3247c218830311c20e4c2e489290ada21844cf4929813202549bd48618ada218434f89e290c315b42e4802700360e3c07c89ff0d3e292a218c8e10726026404a8027003628542e48a1f10c20e3c0d98430923f265c1c988e10606247c54f856d133d247e010801b010607fc102862f004e1a7c4d3856d071e292c4fe89e301f203849b948e187f20c0c4d088db903a26da469c78314c5233604c8095004e006c07d80ff082e06ca071c0e310b521864dc802700361044205843193aa283407c89fe87f30c0c1c9843107f117ee52689a913b510c64d887a10f0210c4317880d10120dec37e85fa90bb1b743f845fb8c7617ec3b5885d143a1a3450d485d8ed64dd22fdc5fb0996132401480270fce1b7432d87550a4a158c4d189970d3a26b22fdc56d1346265c34b89ae8863275c3d08781004e006c21886230b9a1724406880901f6112437e85fb13f6276442d885d13ba038c532485d81322a8c34a89ea90b7026404b901b215606fc84545fb804e006c07d80991372283c4fa89d5142a0544071908a88631e843c087870862216c404862b10ba17ea42dc3830f421e0440386490a0a1c543f3873d0eda15642c245fb889a1cbc39386e1064d10c642e89d70f421e043bb88931016203437e87030bba17ec50183a313ee) (ReplayFast.packedGroup 6 0x272e4d389349393119423a838c938f0d0c1a0802c938b4b2c36749c380620a1498749c1909e1c0c42449bb927a23224dcc475109d26de0268547091526d60e881d5071926c6021848c935700dc05189a9a5961b324d3c93d12bd183e027848e8c17183c260860a9343130c26386088df71c0437d84cc901b1e04406499f808612b4247499d876a0a7a4ccc6df04960b421e1c33f0785265638c850c90ef21dc4bf886293233ec40bb9188930f0ddc1b981f2930b18a42eb490f921e12fa4a1c09f127313e4494c87511da246a48fc63b0bad0f0e22383c291eb110c23d48f189521422470c09f11bf21bc46dc07910cf25e443348cf93022562071c81301c520d62c38581106a23363b384229073110c41c8480914726244c348938b2606fc0a94859840a11fa41dc0c502a51fb604e800302a5158e47c89568993054c262d2cf10d5116629f80fa87f323f44bc887a860724e44bf891083df23d447b898481e7050404240f19116262446f40e387f2268c07880f3136207bc07184c50c5e18ec3c884c9004e15ec2b185250fda187419083050052006c3c087a1257e10c437e838f101a1c5c181876b084e1fc412a83cd267601bc4c889a1073627dc22c47ed83de009c26480f30ac614944d880f101c6190c317863b0052006c39787310dba1b843f687810f421bf4406830306e60e0412a82988fdb038c07989b101e207bc26287910c391d2e13182f906e60a622adc44b05f11316321862f09961314014801b0ab60eb4192831913361cbc39886dd0dc2095414c83810712098c133847b0e221f3c41d40e387f226c407980e30a0a268a071c1ef01e6006c071848b0c46026404a857b119a06bc15040e3812e02640f5899501e619242e683f903de009c00d8993134e268c2bd80fb01c626421fcc1ef003612742454303899600a419e876f0fda1f9a0f7c0f303de190c07889b10f221db42e4856d098a132c181438f8f420e3c21841ef81e615b42e485710eda03c44d8879110b219241fc874b0c920fe43c88027003626cc4db881d1342156c23f840b03de264a42cc0f3098a15b42e4876d01e226c43c884cb0c560c0e18189b3135a1a644d1474b864a18764d088db13650d36133868686071b743f387310e4e1d043d0831b06061c4218cc027003604fc07d41fb887e07ea0f7c0f903dd0a860f7899281c303849c2834e83f7098c18c82f881e703cc4d841338042006c088c147010904163bf937e81e703cc0788029003604cc1d68325081e102c08287290e5e1b7412a88610541041607981330816104420780f1064a0eb40fd8029003604143f286dd0e2a095414c82a10702099c2408111028e0d344ce89ad045e1a34518434d803600a412a899d0e9628e41a689e90d1a27aa1a6c0e113921a344e3410581e604cc2058411081e0ff40788325075a07ec1e684cb09921314014801b0e6213cc082845f10c20a6c14f822304aa0e2413182670ed61c443d0880d0fce17742d485d3112615d430e89dd148e0cd41a6461d866e228c4ce834d872e1d741a688cf10b222344a1861d138a2a9407081289147279c4ed861d072e1d741a688f11285224e262850890c3131442ec4af0a1104160788133064a1cc40798411075a1e4400d84810702110c14f8105095e122c2a1853b03dd216e0a3820c8fdb1d5436e865a826704cc0fd474b95621a3455946058a5e1d521b0c76b0dba1f9a0fdc0f10f2226ca088c027003604fc07c410593e627ba079c0f3124a181407881050c0a03cc078833d074e1dbc1b0824106c602649a584c9098a07ec192847f08f604fc1c183850882183408880f7033a1fb43a587ea82231314264860d0132281c42d811113e6206c51693791401216e537881b14d1044604c8a35157628144f783dd02211fb62ac85828c0b03c4079833d074e1dbc1b0824704820d8c26584c90dce1fc43f4853f0f42174c302819d124a299c3f640f381e203cc3c8c77f076a4dfa1fdc44d0e1503ce07880f30fda0eb4014801b15aa1814221847b063e0fec3c882548fdb2adc56a882715010fee079809926960fec3c8c0f10996131455b8ad5104e181454087810f420eb4221880b08f60c64181870a87f7295c5368ac7146608bc1eb91c287430e041b9829e81e703cc0788105820a26cc099c9ab104e2682082c3ad08860c9423d40f3820a03c4014801b03f60eb4192847f08f60e0407982010b124cb414c84af0e621b74370825481e707ec04c934b0992009c00d85d3020204cc07987f083f707ec542410581e2026404a802900361db408285cf0fd61fc40d987410f420fec1d081fb075a181436e86e1064a095423d83810531181655b881b15b50fee1fd80f0874302649a584c9098a00a400d8abb14de296456e8a8503ee2b54502860d0dba1b842f48ac9146a095411783d723c104163b68099269603c408283a113661e041fd43a181e20e8454284238efe0fee1da8790874303c41d6813307271dfc3c84133875a13242628099157629bc52c89ef15ba0f6456a832508f61104502860d022317a40a89138820b1db404c934b01e213242628097004e006c082811101f22a5c2b0813f1516181c23f813303d60c94503881b156d04463b6810501e204443f587f10f4203ca088c0f10eda04141d6809926960e4c3d087cd13e604441d08a6907b2)))) (q (q (ReplayFast.packedGroup 6 0x3d1493c86cf08a2255c4ad895d12fe25e44b48897110a24cc2dc8613041e08440cc81870242438489f80c50066055c1e780e88fdb45dc27a87ed24de3fb493482af142627bc7a0802f006e018c51590da93f304ec04247eda2ee13d452087ed141e27e40e58a291f3e451450989ef02f63bd4017909300c628ae09d84ab010928a60ba8fd493f345dc27a8a410fda283c0b68a2b012e0c1426789f914c202fc4c0863d05b62314514820e941f133c7f98a0f02ea28440e5913e9457290404b84cf03ae27e45088981118a283c31980bf041e0b6c514c4510621283e93e8ff314263d123f6ca4122ee12d450781b90396281425b895f0fda24f47cf88730141283e52c917709ea29045248305099e283c5088a6108ae297c31e84df0a1a28a438c8a2b1e9d29862678a1114be137c51482d5165a2cc438c87f094bf4a2c7fb8a131e9129668bb84f51482292404b84cf096e12d40eb863313f202ec05f8a111302014416d8865118a0c44187845104220484284849d14b21b3c4af893d10e602841428eac94b33fe47a5803100ed28a65148f4c94af05b452ac0a714a302ac02382d0949b451c38c91489407291426784b524fa280c3674a4b895626da524c4b7096a49f44e78ff2941f290404b84cf096a27e44c088c506220c4c16d80c1003200940318a0f04ea290418284b712ba257c4b4893d11d221cc0508ead04f628347e44a0f8d9e283a51ac097141602fc51a8f40948f01e424e8508948b0a8c15282ad266647a2501c09714062562521c8c52609290615682ab1ff121d6476887489eb13d426b9056947f14ec2e944f589ea134c8bb81d7244928e6031931a940b1b3c91347ed896e12cc3f68fd4925f26044974a018032009450644f589ae135450d84d3099e12d42598a05140241d4839907120ee41ac50e87fd0d9e41bc4ac895d130225a4462894b126640ec31a860d0c16131c2d0902d02f216e42dd84f50a4e155c6cd8d99099e12dc25a89d11ee628e4764803d028e084422889c90626019c51dc275010528e698282db0e2219e414286a5145f0124516c65d0921280626a8a1b140a134c2678097145a49b493992711cc239745008a1d232218d45174a2d812e135450d8a0509a6133c8bb8a11145a3d247a68d451a8e3d3c50f86350ffa28be306860b0b3e02ec05f806b00d20bdc4e48a36945b45dc04b8a1b09a6133c5168a2f13f625644c088c5017e28d616d9304945b13542698a1b140a28b427983050fe21cc45ca4a2f89aa134c50d8a0522ee28b404b84cf0c6a28bc05d80bf00d601a416d8a350ffa0bdc306860b0b3e1e1451b8e31139128de3c282110ad60524424838d0e7e1fba51ac4b7096a12cc73992911ce227243678211041e255c4ac895b024205b40cc818712fe26044bc90e9228e225c4628885018a00cc0748311079e055a517ca2f244d28c61428078945f284c7ea4a2d899e289c5148a2b143a4a2c5098ff694574a4c5098ffc94534a445098ffa944f025c4ff8019017528964ae92ff0b71288e316860c944316543064a03930223145014a1f9e923d347a78a1d8b2a1ff4313860c9437484c503c2ad244d281640984d309aa135c2678a07140a41d4838903b0c5e286c83787f11439286e0d085950c1a174c2eb88030eda1fa2502ca07012a12d450286cf12b2260446284cf1436282c7a084571405282e04a8a0a9437281c04a84b5140a1b3c4ac8981118a204c26984cf143602ec05f801905b627fc18887f108ae49b4935862f143b186c5c14a1ba32212d450286cf12b22604462845714330a141894a07896a2814367895f127a21cc26b84b7140e3dcc83589ef014227440ba803702da41bc8169021142f026450a4a07896a2814367895f127a21cc26784b7012e281c5088ead1e8227bc05089d102ea00dc0b68f471dea3b8450ac0cf2699284604b8a0a940f025c25a8a050d9e25744b488e912b2260446284d309aa0c142678a1114263fec7f68ff708ae0c4c188827504f60b6c7e480c100460064012806b00d228340b68a151fea05e45038f9e942b05b43178d7b1af216549a6860d1f3e201c0b8838d1f16052422c4a13806227ba508c097017e0b6c18884572321281626b84cf20e649bc04b8457141e467405d801913fe4a1430d8a04941f025c9378305099e3fe44fc8981118a0c4418982db04ea03040118019004a018c7a5803104f6027c8f48873127a23ac506816d030205d4942934d228928361fb834505aa09324fcc097099e27e4505c0630175281626b9073012e49bc269928b140a05b40bc817f228a439c504c0cf140f16840b24a0589ae41cc04b84cf096616e449a893d1192280e18882db017d280693987fd24e127ee25a928b13f649b24ffc09713fb068405349fb855a1b3a4fcc86d12b212d43678f4b1ff227de018809e93eb13fc4f9c31313e326ec48c49ef896a276a4f6c7850f0218424f5c7850f02181a4f4c37d0ea21a124f3c09d10d621b44bf8981112e21940a9800b00f1226e0d1821284e700c403c41c792d2226a0aac71b0e1904360aa8157021a09cc0e349e58ffa18324f1c04301111f5e3e587d70ea9277e17c871093bb09f498847ed92ae257c4bf893d112e21cc3f649db938a027a4ecc4d32449275e09f89d58a8603ea4e9c2bb064d27463e182b70302273e36792cb0141) (q (ReplayFast.packedGroup 6 0x17549188a7d015e134426784b509661b3c4ac895d130225a4432894b1266284c7ff85bb0a4e401c31a87fd14ce167c44287ef0ed60a14984802f092122164248787050a128c98486a9005e28b22eac4d1096e22143e185d52005221626884b71ffe175601880a110da26044328a8e821b115c26c84d1099e04347a98a1d1eb109de1569230821b114c22a845708a2136426884b714e6400494f92a3142600c431f80a10f6a0f54435886d10de25fc4c08979112e2194442810d229a062c2cd85d5269a083429380c3019e048407590ee821b134426c8e831cfe016426e84b7096604340ab8277018a01d454b90ee94e7115c26884cf0c52165450e89ed254e401c7498a1314b31ed4536495f812e136c26c84d1096e12d495290052542075c4e8929b12be05b40ba817b14e5257e25a84d109b64a941569005099e136495081d714223d5c018809f10e624f44af86cd0cba21bc4bc888510da2604432886b12fe225c4648a13096e274494d8097060a2a44188831305b609d413d80c114b247d2548c4d909b61344950862900b23a2c74784dd096e12cc228845507aa114c1f38a91021a055c13b80c500ea43cc54bc121033a0832548d15103164d341068a73018604840744a25944a1b3a547c28526112a2e3c7884892e325c439a4a89808a06340678100950f1f0c9164a85a29628248764a81804a094253fc025049929f605784d122f129ee94b900113a24a7a452c947114929de87a8a1522a529ce8a88a1521e529c632e86cc815f02bc9094a6f90061d52511c5b713b324bc489488392b2260448940af815e2764511407d9302220a03dc07d000201ea514c121042127664ec863714522762536c5d10a8a14d45354a639096211c1d8847894a303b4520c9791109249e4be8926878b0cfc1e249d9a44202bc4ec8a239446489a50cc93d11922862511c7c32445287e3fe8a2293b3134c26b8a1f012a02bc3da830513b206844c2907114a227fa4c2c5951309276652089d894ab018c01e80869483287c26a84d7015e1ed42678595148241cc83a87bd20ee189c50e87fd0bae17443038195023607a42208a629483135450f80af0f6a29040f38a55012a0c14267919f2342165431387fd0ba2181c3c285190abe14f4424847906e229ae2668a698d821afc3aa4a41815e290452ac7bd244d29062678a5509aa467a50fc0af096e12d450f8a41244627449134a31894a28c2533c1d713c929963df928494bf025c05f4a419ff21f0c7fa4a1f815e45dc50f89d9244128d62a385da943f29043da84b70966165431485d70ba205b40ce818b0a4e287c7f990e114be44fa50fc5951482133c25b84d709aa287c8398f7320ea40b481087bd014241dc43589e512fe06e451a4a1f89aa290425b84b3143e1ef47fc90e7228a297e0508037018a21ac437897f12f2225c4428a64943f133c0eb8a110b2a177425b84b314be287c050803110d621bc4bf8979112e22145348a1d21d6299c8a44a69896e12cc874914714cf0314532c15707b603b252cc019004a2962531c55f1091297e7fe89e51ff5296616a825094ab28749154a498086281e256848c940b27ec93f84df24f527ee26a84d3251902be05792128fdb165450e93630c1902be50380ae89eb06742e940afa2ee1fb426784b3149213d49988a5f09c2295405789fb250643944ae817f12d224cc52c40afa2ee13d42678633015e143241dc28504fa3c62057d177149213d43f68a5f14aa4cc427184e114c61c643f88b31012a0c1425a82d1008e029c0b68187140a255c4ac897f1302225c4628a65015e431441d911e94cb0c4422b922a94c7133c946863311e1295604a83050342295252fd331099e12d4259907320421b3c4ae89691266292c837817f14b316e430988f09497025499a44f589ea48824f2c63513c929268bb87ed09ea133c5248a591496138c52f4a61900e183252fc30505aa297c59888130fe218f442e4a5f860a0b5459692290e3248aa525c4b7096a41cc7b989ef13a200dc8378a4b204129669138fd514263caa52bc7fd0e19293616a8bc4949312dc25a927d1fe6292483689d102ea05ec2709279227e438493d859b0c524cda522c7a7078928d644b883a9457061c05348e79302239a50dcc2b079e3092507c6170b71280e1ac80fe932b272410847ed812e0c143f68a57132a45dc3f6933121b649bc25a8a030372072c89a883b1436227c36788ed12c1280e04b84cf096a02ec00c930705461b3c4ac8981118a28d24cac7ed012e0c1452b84f50fda29148bb84cf096a280c0dc81d7039648849988a0f13f61b3c26f914521ce4a4441d889712fe230c51592930c8e2652507d1770fda13d45228a030372075c0e592212662025c2678959130223145158a0f00c600f498d80a705b607d451d830e9457025c409845706220b6c963801913fe029c3f881f716cd283e4ab897f112e133c50784df145620ec5268a47229120ee25b84b3107528ae51590eb148f191c2864a2ba1d21c648754a0f92b22604432895712fe225c26784b70966450c7a4928f141e054c32380030016291a501c4f50fda29148bb8097099e12d451380bf05b6280c50284b312b225744c08969118a24cc18884571452184c32385b9251128a626788f0941f0a147a44a03899e289c5058a45096e12d4259927d1406) (ReplayFast.packedGroup 6 0x2226476888890ff23b443f48d79302235a00bc981002d22b64c088ac9247251c49148a1928e228210dc96f043522de4b788b6920725bc481494d930625c2482c983120903364c180cc9103262444048b9931222e249ec93d131d23ae49e88ea90ab25e442a491d92f2253247ec97911f922ae4bf88aa90a325fc428490d92fe258a39ac9770e69242e4b98734921325d439a46b792aa1ada483c9530d6d24164a886b68a2f247428b44bf921612fa46cc909097d235e48384be91ab243425f48ab920a12fa1b7c8d906dd22a646b836e914f23541b7421b9152086a440c8a70435214e455821a819b2204066401790a6005a42ac855002d214642880169a13061c0534b5f89ba024496e48618c8621821a6c78306990bfe3c082fe96ab1e0c9c14adf81324d3256ec783262d2b6e3c1931c82cf02640b341638132058a0b4c09902d105ae04c816a8173025c05c4ad7812e4ada060c097018120263c0880887970cfc1e543c9867e0f22408c7811021202e3c0880a82cb02640b240ab812a02aa052c0950149203e3c0880e81b30d0c06c4363867a0d8a343c7830d0d1a2e3c1868a8d071e0c3414ad38f063422342c7830d091a263c1868884430d0411040bb812e02ea4f4c097258d029e04a80a68ab31e142ac40bd89de02f23a3c74713d12b462748a1092d3025499442438eee090a49dc96912751326047816f018a13240514acf8b362b1a565c04f0a8a2b2633a8490958f18ec51f4a598b322962562c295051a07340e4838c958313042e94abd85d64d3a55dc2eb071925ae49e896a956f14ec2484ab38fea1be2558c4ef05e61c2a557c0430a762ab6256848a953f04ec54f4aab88e22aa60328aa89533023c54c4aa980ce0e3254fca9f01f527f604a89fc954f19743694aa58cfa1a82551c36f11ae25f445e82e6954313ac2ca86290c112a7e0118082953b02540d0803d014d2a660188a9890d323b44344a999522244c436809c952f127c27d4a91894213ea046c2b52385022e045801901192a1e3b587e8950b14ec027848a94fb1f0c2dc4a7b80b209ca12bc36f0e6a4b9446a424f84ae007c12740bd812e01ac17a80bc94ef1dac3f74a7383b60e3252cc5970ea9281650284d909b64a82521c1b315cd28de7db8175221123761b788f711b922664c08898945b00ac07f49cf812e16840f089ce94573ecc8c98177220928961578fd294332194436c98110d92856122829a941b21b44c0886513cd282631585069403013c24649e780622a3a4e7c165004602ea4ccc7ab1019257e3e186ce92b300c4142809f26160c4a4a5c03113cd24ce22682fa91d3018c01f808291971ffc17b870c919323240c081791f2d23267dc81752215221625a84b30f8628922eac7bf16cd12de3a486c10d0e1c421e3cb6916be206c5b24277867e0f1a05fc7bd0f8646ca057c0af09a2485405784dd09a202fc82c410d828e084205fca7d015e136426884b7015e136426884cf142248bc79680af09a2136c91985d5015e134413b8097021a29f426780bf05b6289c25a8311118a26044ac92310d9e025c05d806900d61ef43e18e7d1cf24a744e488848bab025c0868a7d099e02ec00c8a2b017e0bdc05784d104ee114422b85d51191221604b80bf05ee02ec034806b0c6a1ff4533860b0b3e28da2ead34505b60c1425a85d5110a1b3a464c097017e0bdc05d806900d63a1c74492a7071a18d444bc149042122164ac8981148517561ea83e716422d5c5a182d10dfe09044cc8b5516121a445a9410d94fa02bc26c84d1021a12de0eb922e821b02bc53e895f012e136426884cf142204340b685d5096e3abc0ba817b1dee285477145d58baa4a5c0c090008bab05b42ea8fff02f205fc7d08a091f1917560b6817502f6060454244b7896e05b404b85d5200205d40bd914d142a43ba2eac097112e133c3148595143a27b453088850ba9225e0b6900302ea05ec8a78a1521e1221613b84cf096a1ef43678a1312c2221447688ca910b35fc0b68277012e0c14188831305b609d413d80c11f96008c00c802500d601a40b2838d1f420b540b8824d06b23e322eac16d200e05d40bd8a76896f133c5088457096e3abc7a98f59030228747a844b787da115c13b84cf0baa12dc4428a1303024a62442cfff200e05e453385a11f4117568008a13253d12de2678a1d200e284c953410d899e29f450880af09a2257c13b84d9096e12d40868eaf1ea63d542ea89d11ea117562678a11096e12d450e8f590f7a273a086c0af14fa043444284d104ee025c18284cf096e225c80180a110e624f446488eb06220c4c16d827504f603048f98019004a17545064897815e29f4086888509a209dc04b8305099e12d444b84d1150d2216268827709b212dc442900101422864439488589a2257c13b8097060a133c25b86290b2a28744f688851d0e400c0508873127a2324475831106260b6c13a827b018247cc00c802514b22832442c4d104ee025c18284cf096a221444bca130d9e25644ae898112d22314474831106260b6c13a827b018228047e5488589a2025c26787b50f7a3a4c536410d899e29f450880af09a2257c13b8097096e12d408688851d5e3d444e88f54910b02bc53e809712be134413b84cf1422043426c84b7096a29ec0578a7d012e257c2688277099e2844086845708a2))) (q (ReplayFast.packedGroup 6 0x3f4a936c59111ad38a606d808f056a3ca48ba8e2924265164018813f090a134402c816d12f203ec4898911122a030c47c8867002e125c24c8a7b00ee097432682870216220453a524b818a4dca8c8c4d109a613548c89271249641ac936946183ae28729bac1d726e9517e50e82f3136a11c41478326a8bb2b3c90a545b806e027a567d45902da3f4c8ba90c302de05f488e8acf242d51667e98f2912fa484aa2bc30f016a230e96988c2a8ab4b4ca21545380460222a28c24b01f9513e35c870ca58321fc4874e7f80924b0246ace7f11a95136006807884ef1e9c13b544b8a8603fa0f2c1e5017551263278754a88f167c2ce942ea88b269c46a544380be137405848d991fa2362a20c9250b054b060678a8925820292a1fca0b089628e29f6c16927da0592977c4e325dd50f60ca80a6a8770b845af887b11fa34ba5f1c7f517c550e62eb85d30eda1e8c3aa5437888e05a2a1ac2c5260d50ce2988a68a86316942d1942f8cd219bc3aa542d90c623e4697542b90f250a64679418a84f1bdca12c96b10f9508e31185d0a84306e454c54198d5a1b320a5c0431362122c334937128324dba09cc14b02720e32a0fc76b0ced507626f88aa957702ec55d931a9113222449b541b8b2a188c2e94abb88962aea96fc04100c64b7aa0cc5a50999505e16d931aa82b06440678168a82716542e8541190ca21b4548540f8b2a1332a06c28100f5502e1b981eca81308741c654078b26054a501c6390ba1050e0a18a02a80b01a4035838ca807013c2d285a30cea1242539c1df14e550069e684cca7ff01349fec54309154fee33a89b0a7f3009412948bf917e0b9a4fdc19113f54fde067803f0a7e050407d53f58aaa14929f9c0b125aa02729f8c6b925d7026497553ef8bb205a49f6c44712a14dee339937aa7d719cc53353e985024c229f3c05300ed4f9624c83f901614f8e30b85b4a7c300f405353df8596011c05253dd858a02aa9edc2a7013d4f660df84c8a7af13840df80b4a7ab075c2768a10a7a713bc05e89b514214f4631f85d694c313bc53053cf89b619f424a53cd8d7a4f2e35d8754a793162c2dd53c78ee60d9a9e2c0c502de224a9e1c49905b619e438553c1808619cc15f82910922093c1288775004a020c09d814506c54efe469870aa77b138450249d5809a27529cdc4e127354eee0688524a77300ac12853b78ce628029dac4c1158d4ece24c810387f22d7a07ec103003a03f29d8c2a704f64ebe4fb8a1904e54eb600692c8a757052410953a98f9a1d529d3c1cb01811b66334866f090e29642ec86d909994e9615389f6a747168c3aa53a18396477a9ced39d13cd4e7e0dc931d82de4c729bdc6b9057e4dea9ceca1913ed275e02689d6a73706fc0585399809e19cc55b5397876a0a629cac4ad01094e4e3ec86e4a7230b14991538f803212329c6c1b908a208429c5c86b01454e26027867309214dfe018937e9a5f136c697538789861b9a9c2c0bb00d20e329c1c54309214e063da85baa6ff2834051537d8d724dee38b86e6a4df138c9375379828e020a9bac4ed0c194dce2c9890f113e054a9b8c6bd0d764dbe29885410ea94db62c88156a5a30514968536b90ea02729b4c86b01394d9e47c84988d4f19bc375876d09211a86353822b0d414d96021854315594d8e47d886d01394d863b687eaa6af23e4431534f808e0af4052534d8a3a036299ac7fd0c0d4ca6062817302a54c9608a811900594c7e96980b0a63b03140a95319839a05a44a8891ea62f1ed4368531580922ada989c7bb0da54c3e0118084a5d713ac975530589164b963b88676a5c700ec11c80ed25bb19742938490a58f1eec3674a2988a228a2960c0fb0ee6092c1d4935ea56f051c04552b38c8a083a951c049014d49ce23b820ea4df014c977526982ee02828f0c4770421477e0c28a98a27318bc30451058e22182c86ec6790a96126a85ec5390ea9424623b871b065d42360be803701453e8e02684909f2f06144fd46758cda19d43aa45178b4225d2063c5290a9a031c28b4f838eca193c33b4e838ffa212a09ac135130139fe4b586f69cfb16446f7c0c502ad34be33e8498955725ac48047358e6a239647283ba9533033c0b24a9788c22aaa548c0310139299e026854709212986179931a948b164c2644a2580a602c209ec2af13ed04c6098813d0719287617984ef14bd281602980b293f7033c07d49e58b2e16643368754939f086c1b744498f5a11241e249ab85c22d7a4c7c1bf1126002c0584989805603e24c1c6ad05c21be24c0c28d052a0e3244bc471112d1fb627587ec896f1d0425b497f811e26aa264c037099125f62688a9892f3134454b497789a22a42417c2ad14490e3e417838e919713bc465497589d627924b9c4ef14cd25c62758a609127024c449496f82de4d924b1c095263d15463be855092ab1df496047898eee1e222a9c77d0aa51fde3bc87f68937121424d41578126055a24ac48509291266242849892a71a3495941538126054a05ac09101690d4e19a835286a30cd41a840b7812202da058c0910161125e2428496813b023c04e40a1811e0282051c08f0145254619f8a449217242c502494789da273a485c4d113f523de2758a1c90a723dc42948e591ee239244ac8f7112923b64be890a915325f445448b591da22d244fc8ed113d) (q (ReplayFast.packedGroup 6 0x21a413955a5894225dc4348a7aab47018c4f455a1807a4c1aa16c059094650b4984559fa61a0282acec8792b3721b4a63489b88d6226aaccc19f05820292acbc3a706bd56560cf80a4ab270d741265591833611bc212558f85160874126558d82ee054a980d3010141562e14883308ce319c43358754ab135324a6355878c2a134c27e55858086123aac1c7c30d5a2712207c40f0fe1560626a84fca9a71374a69557f8c860432abec6b9295a2664266498b93161fda9e1c05f25a623e49e180b2aaf70b3405555558c565552abcc03d155953d644186cca9a723e4969805f29a602c42a594f4aaef18dc2835575936a0842ab9c059093155c63128508aadf0abc04f556d8cd219bc52c85d093df0abc4f754ed81760844034806b13914dae320850e926f16e49b58936987b1f6c3764955a9da02821b4c395187904be0878954824f04bc1b481268f130e5c3c4548580625212ab5c037013a55a6494951a927324e48ca5567870e0a7aab2c98f10d5558e2728558aac307840b5555f8fea1bd2aaec175131d556e0248490a90b014c26b948500ed55660a08588892f136c24b4a2d809628b412a452d8a2214b2aabc91709f124e622b918c88fb24e404e43af875e11f29fcc01927f155562728508aaa700ac129555187a22d12aa7c4dd29a5553626b84f8944b06fc512554b8562028aaa4c4e90175551e0d480fcaa8b1d6c3c455438b921db43f3553f889e203aa94c1ab014936163bb83a3021222a2638c675177d2f065a58b63079e2d5a5dfc04f09210fa61f483ef07ba32f25decbbf07a62ef41e78bc087a72efc1e983d918e131fe15b953e98f30afca584c7780a6520c03c4a95867a0d0c54a4c6f818a00dca94815687c30cf463f8d8518ee0f845de4bbf977e31bc1f28c789b0b31fc1ed83d9178d31fe19f833d18fe31bc1f98bbe9abf357c6c281bf1ab55506155935b241954d619f833d2a6954fe15891cc990b54fc6428c77079e31faa9fd53f18f20f6c638553f87aa0f9c637553d833a151c0268100aa77135c059553980a601646cc553783461f742ed5535834611bc3ee841e931f4b3c96984e1131d54ce436891309f554c613e8349047154be38994b0aa5b014c02f8eacaa57045c0165529838e21c40515527898e1304a92c7830f021c42a91c8a312814d0618582592681548602f84dd016d541626b84faaa035414a80551f850a09f47904fc7855e0aa41568fc6aa3b131c38986e4aa37134427d551989ae4192a8bc4c7098254563c187810e0d544e0298078aa2305d4050550f894a014ca59550d809603e2a85c06d138d5426062817127af4f5ca83d2cd11255416a828c630d3a3462a82c69f0d323152a81caa90111540661d8cf70d36340208fc01d0032047aa7fc4e70e32141aa7cc52729f153f635684d5115553ee029931f10d553e627f86cd093a197424741558ffa0552a7bc2af0d9d53d60dc8608a9e705dc2c88152a9e300f404254ef82fa531ca76d3010b6d53ae2c684d311ad53a602f8498a9cf0214043826325cd5396042808704c604e2a71c03d286953862748508a9bf1fd42fa54dd8356536e16080aaa9b30ecc14e49c5938a028aa6bc46b065953560c58adea9a7017c24b54d18b42073c30453298b224ca2a67c4ef14215336322846f0425532e0ec8210a99324a427e5319a6320592a63c03702fa0272a62c059092d530e04280870226260251cc4ef147153061318298a97f04b430f8895912a2522a5ec5a102cd09a601689c704d20e32a5dc7a30f4a1332a5cc019004a0952a5bc2f703aa297aa33c1a10ba533f601c866528cd33e6216845a987b03940944c3799f230f461c868d186d33e667c869b0d2a33d267cccfd0d2233e2a5ac4d309ee0c0c2f94a5b90460e743c48a5b08b552ce26b84fb123602caa58c6b90dd152be3d0880c941f163450752c1812206fc2c992c1016152b62ca94ab89d61332a54ca590f9a1742a53c039056a027aa52c71709de1c2aa51c4b50d99528626a84fa91b3121446c549f92362d7aa4ec61509ed4af63fe92bca9370164a4b8d2ea9331a9442b8900a92f51bc4bb54958c3613daa39c63928e5524e3da85d092c7011c4b149a189862684303844f101550dea1b8a98a923075c10847338e661542a47c4c70dcd523626385d2929f01a44a7548b8722095aa44c045034e029285ec5492179521e0c68a98a90b21a427c53dd83424f7209bc149026e0e3299ac4eb2669520e98f8862897f12fca40d2ff0b6951fe0c281cf15314f2e37686e70f464f2aa3ec2b5243551ee42a886ea8f313b40eb80baa8ef1af435d94758a8a181248dc87f123551764558910959f484c7948acf1c52485245ac8b512c1236669786ad11b138a601a93e912f221a6434891a959f2b3c0248e28a3231ff43054e29a406258c8e14acfa42a38a40268ace9c535174714849d1fa6485479491912426518c02c803101b625e4488891511f2219c24b8a7b27d201dc143810b0252224445b82b8a8e71f642e854718ce60afc24893710dcd464626b9190a8df23f448a53bf8d721c5c17984ef017a4efc373546d925202729b9d37314c151ae2768608a6e701aca2f4e29893a4854a2e85431fa638a49b99212a8d300c4a33c6cd28cb4b2c04f5463806225e4a2cc929013d4dce4bc891310da27dc7944e299c52) (ReplayFast.packedGroup 6 0xb42b5ec313119e2312b5dc7f519d15ae6067818d01f55ade067818f2a195ad62cd8166ad6718e4b57568581265a12a1cd43909991f8eb5785d30fc62962b58d6af0faa2962b57c5d70bb614f452c54158b365052b56c17b214d442e04b80630082271a845c2ef14be1104196496f92de422c0be910aa11725bc84553b9803a4ee2b55c33d06820952b31c2b1238d06ce0db96630365079603481e4ad5316440bb85b8ad4f0d740cd96a588d61092b51c4c70dd12aee0358abaad430bbc52f569fad3e05d40c09156ad3f44f40bb9276ad3b5a740c0817d21455a768c9817b21515a6e0ba817b1da95a5eb4b91cead330bbc0ea80b89df716442c68efa9ecb185430d8f64ad2f0ac490e48e9827623a208cc2f32cce4fd435c84ef0e2e1c3408c832d0e9a11dc406569585861f943765693a8b213eab48c4d509a2467ab47c6150c3646e247ac2c311e95a3637284c70ba15a2e26a84f6ad13136ca62568789a65a162c988aaad07093ca5c968186364c6ab32c28f2cc959fe2c8858d229959f61a1833f02d159ee30c84f8acf313b40f080baacef062c0e58adf2ceb008c05d56738526020aa10c18f284159c6067818f00960d7408053a38b4a4e8ab37c4c70dd559b64899586acd74bfc5075669a9920272b33c4ed03ae297ab32c355049d598e067816aacc3130c375535f8ee64d7aa52c41d03120f2a9c2c9b52709046617984ef0d725294530870d06560cb452f8119089e0eb495d541780a2505ab2fc1af083559763c2811b0719596e20e815b084959663ed94aeacaf0cac19683ad053926163f281a313092ace26f8ab2acab1fd45cb558dac3e2442181c4b50605560e15b9582aa6300eca98534187324d02960c4e125810fa60bb958c83df208c0f743d387d20f4a9ecc59327b131be0b78c6ea9371294a4d4cfd856a33f273fce7f2ab5577e26a9494818f121406349d1811e274219ac2b70669563e31a95deaa230adca885541879a5502a9bc2af26b5023615b808ca94b0bcca5248538672214a10dc3390435220619c8880819b0cec06654e98082563a3cec4dd29d110d621a879ca96f18fca9b53f589de52da73ec59d27e9145e0e78516881305cc73e40f7881203daafcc40b2bf1594e024848a973b130c3744b6997362da44118b9ca7ef05b4a1046f183224fda089c11303e117d62cd818b0bad0c0e2c686150de2561c18185f4aca305dc19b564f901a1c32b26c03f02763e5a19bc33b066e4db21fdc3fb0e0d2b4e3278ad2ac971654b24c6290ba5564e0259592ac8f186c27e4a5194a221ba50bc191142d0fd625589b0866b0cdc19a81810f860fd2b22c599285d590e26884a12ae5590631b94e0a8471654a11563f8b36065c2ec52d183120ef40e68162826b4b440428135010d4b46033806525a22604045563d839e16840c48164ac770b3498356398b1a53bab1bc7230a1527e601f89f8a877017ca1d411180c6044254fc03f153d58d633e8b8cac670b44991563180ca558c2c3562f82ca130405d549d89a65272a43c6370a194fbe0d380cf0b364fbca43562d85961baaa7ad4f512ed58ae01a827b2b5558a62549326ac4f4f0c4314a6b8a6a16fc53556258cfa2dbab11c71d25b1588601889e7143255bab0fc4850b1a136445545ff8e161c2422786c10bfe2032b0ec4a311b1586e32e8488a70701349c1547f8b4251fab0cc59b03162b1ab0bc4912c2b4d84372561389522c32aabc5b709a64bfcaab56118502129401a95acac1f012429d848aac1b1384058560b808a0292b04c4e50a19581e321850ea83b1634a0e5605893e34bab01c4a31a5d580638e84ab25b157fe0318a60abb70a9c05155bf89ca56faa72c06315a25394ad1470f818a576a384c70f09861c22afec0cf02c5402e2ab8608945705bc0b9900a9193232451555fb8bce04ba4dfc109073626fc67c47c58c8614323cdc10b025107be1ce875707aa1e6c22d81ef0f8957e61d295f78ede4d7aa3ed1c328fa3f4aafac2b5238d57ce0d195ea8f131d743c455f1889a203aaf7c7950fed57b622283caa9f753ec54855b589c656d211bc8af046d296e3ab8a5aab1b1644ac684c5014157ae3ee85d688b3006c01384588f3b1e743fb54118062014ca08807898f31c5c63c55e3874e1dcc123836480bb578c0a9405b80b6017445455e987561da49af53c389ba4f0aaf3c2c90dd5579620a85d8abc712cc05840f78eea03dc61a55e18e421f6c37448f58fca1ba241bc3b1106e23d2a72c44b29c903ce01f80f2abbf20040ec860cabbb1d9421155db837e224c966952084cf099c14c55d9881a11faaebc97929a62442a4fd49f12f1575618783990621574e0d595c4a7b700e49ed55a989ae014c14295a8aba31f8c3aa55cf831a4cbaae6d26f05c2230a512c4e11449230e461830eab8b011cae255cb94d252b2ae4c4a509f5571e02382c7260d571616380a4ab8701ac17d55ab80b21284ad555c18c861422adfc6330a1156aead58976ab6b56d405955bd80be34ba4ecc9d90b715176a2e84f6a907520c03b55bb85de04daadcc053006213ec4898911122a21b49698867152202c403b816d037256de090820c9503006454055b590fa25ac37c53e9806a4fa2ad9c4db2ae51a0e3278682ab631294ad655af86922d3aad6c4d700a613ecad5c86900f156a625295a789f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5062079c063012e530c0795107916a1b32079c063220e03ccaff918081e7018c04b80f32987010c4e3426d82ea4422079c26d00c612b407951098072552a136c06304da441eb4c813494e7179437a4135808612b409a431592ae1b32136c26d26460b049518063095a2abc52a81b1052a0a3418a8a73017109b6a72826d1faa09b403195ff1fae19f424f97cf263613b402184ad155e021c042848b1f722b6c2b897bd19e124fe44f893e84db441c15180632f9e02e402184ad155e530c043848d03be111c22095e32cbe09b2883d1071faa442403180432bfe127c33e84ad010e2b6cbe851078086018cbe597cf263602e427681b9214a466c52297cd220d5f4667d8321190d5f2ebe591099f6e018cbe780b903724c6c2768043214e469425694c303be291488457cf80c60bac1778139808612b409c54e5808612aca7257cd83be12b4a6157cb893e1354b4980012f93546ca378d2e827304e404246a5893e1a92be3c49f2ad52fae3328c02845b2fac5db822d179d08de0bd8349046e028ab66c2c12d995f162578a5483cb13b40f257c39ae635bc1c657c180825e52bdfc88711615ef630a8fba992715c40454c039926300c34a8c96af7705bc89b4e9f9d3a3a7c1c6578383965e0a8f0c1470c8a478284bc7850b0529e653c81750302425abdcc1af15cd4d7e9af95f70dd95ede4b586f4af6b05ac0b2818907895ade3f296b6aba31f44ae85779aef2489a9bbc74126ed5ece3f497b18e761b0a63fd4c9013d02360468c7eaf4f066c1ae841aad375e9c76b52758a6e034407d4d019a0233ec34a8c3a9de75a6c779816f1dbd44ee89d81750302455289dd13b02ee49d29dcd7ad277131fe63f921aaf5f14bc29257ad851e0a241c656b5839a0ef4b5a5195a32a06048d757abacc64852136d1750562457a134c26904da0e32038c231001601c407457a99e520ac478957a782f63c125aecb2506462d72bd2c643095e143a970c177131d3d9621185889ec30e7c0298a05016209649704f5b9eca3d6c30c8f60ac9316540ce9648af4711ac10957a18f7e283abcfc2c318795e7626a9084a5c3042421b92e0af371efc2de5799819e061407c57978fca1baaa6fc6452e7925c62718593037e537a0f1c1e312e15bbe33c96eeaf23110c38656adad5a4852176c2ed2f215cb61a1972c953306e40b1418f831e2a62bcac33d068209329b5c72526d55e4e2579554af230bc41c6578f856e3ca2bc6c71d290d5e2e15d819727722b7abc4c7f3078e207440f8b80af0f106416b5785839605aabc1c18904115e060c0817522955dfe2d384cca567072c0c492b2accb0aecb325491acce0bbc31781d72e2a51e403584ed026e4e14238949093a711ac4e9566bacd621c2bbec4e111555dee3dd96d8a8cb51943695779856a471200fc025003e0212bbbd2ff0b755dd63a1838caee71ab4365548380a6520abb8c7810e115dbe2c685b48f8b1c7427387c4aedb40bc0b79022ad835b04a50576b8c765caabb4c4bd0b695d9e260850aadf704fc0ce853f2df628d2bb2c7bd17295d8e35697618f7a05ec4e2575f82f6028abaec9f714324f9abadc2db064d5d660b680a2aeaf0a4495b57558efe1e04426575389ae5a4aba8c7252ea15a9e15d96a6aea3191c287535182764d42ac1c1812b055d3e0bb9410a63f06e498f574d85e21ffc384574b83720832ba4d4750ba15d1e3bc877b0de95ade2cd81970bad504e1ae96b68c4b1894a09574582de0272ba1c92915215d0626a9692a7a7018cb3993d2ae7f191442556b583165ad2b9ec46f0312083251ac63b14690ff621e83fd12a15cee0ce85daae73097410d5737827e18ec0ce85db041a57e407e570b827e14fcb85573582fa1eec4e241438096050ab99c4d92d095cc6142942cae5f087c016572d867a03fa8c8c62d2321047e2ab811ea61b4c34ab75459a8b2546ab95c1a30bb55ca615391e8978706bc5e15727854e4732b92d51713d95c8e0b790ac858f011c163572180820442b17d62f1a115c7e314859512e15c760cc80f8ae3713b40eb80c091ab1ab446a571993961b4ab8bc575042558be00c801d0396061cb1749958c8a2652acac88309ed0b1e1639594ae2b1e143c0860a937b4c844de5713855a1f0c3695711848203f2b87c99b04a526f64de82108d4b19f4352570d8c3613fab85c19d01f55c2609f970783360d7407e57058f8605e42dc570383965352b39c041028a59cab80c8830da55bfe21f847aadfb1dfc2c356fbabee03f2b7cc43f05f55bde22b91aaaa1b00aca8656f58d5a136c45556f38d5a136c46b4e7d8886203a299c5331cf95bc629f9546addf0b6c38456ed8faa572ab75c7dd05a15ba62aa8754adcf13343d783c8adcb17442af8846adc70ab48ba4e7d81a239f2a26d44d04615b8610f865aadbf155499a56d1808e5b42b6ac0932da95b7615696db8f865b6635686ceadaf069c2ec56d58b2253f2925c09324955b4e19e834104a55b4616396ccad9f09041d3841306bd27c64f8830ead9b069405256cb8d362e4ab64c29305160e32b63c18f02d15a1eb438910a6cf24440009366ad8b1a0c67d540782da501ab3ac44505f5551e1ae954692bf0ab44af55e589da0784b3a816aa7df269c9894a89951206342cd94892bca4fbab5ed6bd0da55b0e00880ecad8353f448856bf8326) (q (ReplayFast.packedGroup 6 0xf4e5de83d317a62f2c1e88bcc97a70f8c1eb8bd29fdf0ac49014f9d80960d7412a4f899fde3e240b98f9c96cf20545b34115af122e12077c11502b203bc9a649db8f76276a2fed31b089602ea2fbc5fd0bee1332c34c673009e0942c33c19927c161960bb809cb0c705d415580a2943f13ac50f58618c6e617e274850cac1b014cb06585d80725d4aa4bd4972c8537e624f8e109b2f2a646cb98048c1f149c3074d97893a5d5c6f44a99b0ba61846cb8a991bf2382254cd505122621b448880df1c565444c2f8a989bf3037c3628de90e9a1cfc19f833d08d637e415d81a30fce1072c30d85d1b2e37a406f9505122624444368a992a6a617ca888e2ab0bf37a47298dc495334b4c43684d71bd20cfc1a1985f1b8a02647048e3f009e531c4e38db100a2061454c80b0b0bf21b406f8de92a2238247158e3f1bf2531c0cd8db0b0bb037cc2dc039056a33f425a969291c337a402688e0b0b3067409f984eb0af22640a958558502544ac29c3432e15613e29f80fcb08b168419f8343309d610e2758a56ae571f94b95571d867a0d0c022971cb07b2464a504d4185023502abdc19f2af559f61a48c22a8f70aac712544b84f64c42729c18b2cf9387e35c94ac9bf30cfc19e846b0576106a6e1c33f067a0b04c2a4dad830e4f824d9c33f06866112470c13b2895037e722983d11c2037c4d996111a7926ce70489a586fa0dc4c099843057e0a7a06fd83d01be26cc7044227a8b602846d6816d25ed037e25688e1012260f46f483410686394c6fc8e1f134600b4028833d168e269401c8147155e4d945708dc3044e38fc6d894c701be51ea6e1c33d168e2c941618dc29bf34e446fc875106fa1a1c6bc8b6f0cfa3634c17c71716e1394e4d8822306fa0dc414c8e531c4a09f4586849f1af24c1ca61c6df1629394e72980392ea6387e24f8e3091c3387c4708d9693671d441be867327124edcc21807f0ae61a1ca6189b3135e1a344d648e1b07a2384722582d84fa34ea729c2a330266102470d80106fa0dc414f8e53305a0d041a18097005a0144c009843308234f401884a511c1394ec16980104ea610cc208e5328c634ec6a0c27d1a81394ec178e52b0870d0419e867304a560b6c21982d30563822c16d843068260041be8371067a35ac339982cb0876004c05837106fa088c14b8de92c764cc47128d3d04f60cf45838dc39b8638aa70fcd97307a39146f480f31c3e046472598431a79387e70f939130a635e40798d290ea20df434397cf300e3632c29c2a31c3e0d041a18097005a0144079875106fa00e404f886f10ce1a1cc039857093e614ac2bd84b1a89614e01c809f10de219c43588f927d234bc6ab4e1fa72203cc70f82a3057e35ac69d94631c21387e6f480f33026046469d8e112936387ac1ed83d30a6365ac2ac46b0835614e02780431a7a584470458518092602ac27c1cf02d501c60068070b09b014cc25c4a525f560f6c1e80431a79612616d89dcb08f0cfc1a181cb308b06240b1583d8092602c027983d003261045308e4b3087526c71858419c4a0a9c704583d805e006404f886d122660f42528de928c6394c4e184fb05b6134cb8d8e6ab07b1294c1e583f8c2a58e2c1ec01914c200bc04f886d1226518ca508e70b003025cc00583b9c960b846cb5839812e503e276940eb01f13542688e70a82b1a1c3884df9893e35e26e1c3491b6136a619f980f030205d46d48df9282a370ac1bc2a51c5560d61519322b06700ccc18c2852b552d165a28b5107b62d9ac17cd4504f63842c16c29f04a560ae02482cb302560a625e85bab04f244c4bc5825812a01244e358238a86594ac10c031094a5a4ac0fc2b51c89607615e97c0b03719dc9935819a6464a8c9b29817858206c2a55c6b92955605615f97c0a8ab5154435581386820cf43398254b0230df41bf8049012a542aad7c7c32b5d5f0614897c0b01f05b40be816f1bf259f46e1580da5961b42c05c37d06f60dc41bf97c2a8970cf41a1944ab01319dc248580785e613bc35c87170e156016252849f1a89600e2528d2888fb00dc23e55e58b425792c00c06329852f6e5ed83db17a55ffe16680a4acfb166cb3e53cba7961f7c37654fd8012003ca7e53178cba4c5c2e856c7819e0f04b6357fd8f0e160abfdc2b70da15fe606b8674afef21b448995c8afeb0d5423383b8afe719745679326afdf5fbcbef57f190ce2622bf7d49b22f15fb60189740afd75b5448857e990ea0282241cadb0d06120c12854f58d5a53d2bf3c2b52e815edebdb8900afcb12749ff57e38ce64e0a4c4c03106ba012c02c8a7b00ee09d409089892b255b3602296ccafc30b04991447388e6213abd7c0d72f5d2ade0278ab6a8d716840f0946aafbf03cc78054939596013c248865d0cda1b2c52c9492afbb18e43ec968d28ee1b92b22c5972c895f6e29d9472afb321ac47c960380b2580abebc42b06d55f561da829cafa7024cbe8c5912c3b016426d961cacbf00d4b2f57cf806a0a04a1657cd8f765dcaad9c67d09460a0433294992b655f2e16081930155597e15a95ff813e4b7e437886727d139363b7836681e703cc25692de81e703ccb2f95ff1c99044602184ad0221597e0798e352cbe03cc3c1867d093e12b45b757bd8cee2922b2fd65f01e61d0c39b84e909560fd4b1b8676acbf38f4079554b92ae) (ReplayFast.packedGroup 6 0x303434d8c9897732f745dc57bb97162e6434d8b189f1f18548bc4f898d0e30da7bfc59b0ba13d0e10f87549a3748540bf8179212934660bf8f7098833be475881751e8516ce62085b3189d345e22081ec94f3087412840f581ea345c53c817d2f75345e07a8f889a2b28dc90a4d018926488262bc77f0f02211a5efcbdf1a021a4c34f8c5a97bb2f74349869f17692fbe138868697bb2eb434a8bdc97bf340468d869718c52ee65ef8bb90d2e2fba07acc5701ea3dfc0bc8f8e81eb05c407a4c5782f629e261bcc3718ae1a3c34e869918b9315e68a86930d2e315a68acc530d3e345a4a9c95319ee34543498d1892a7254c5b786991a353246600869b19214ad65f786911771315662a92b51a315d76018975cb1d30adc3e18bc6aa9301acaa458e780d60bac05c58e580d602e2130c26504c1638e02380a6b1c305f44be58df893e25e4a37954eb1bb051c256808aaa975b54aa546db8db61fc2c6dc6c1099963662939578b10f1eec50756d78b2a06845634a878b2a02540d38a670a8e61f42e996d70c4e52ec543577f837e1312b2ec05f093e621cb0252bf8d7202f4179980711a6297c38692bf0dc94bd627492f489f3510caa785e709f1330e1208cc284c3098401647a98f522022aacc5432ab1582630b94eea89b1c5428352f98cea31c43aa877504a9118604b84ef25f10a36254850a83a71f642ed411f828e4adc14a828d023e07640e9965d2dfa260208fd2b7028e5c541088a9708c2021408f898084732004225860c846700d446288c7115a219ca264005847200141195347a68e475c1428f1ca68f09f41408f3c99c31ce49a34ccb99960f3c670474f8e9e1d242d346318e4a18c232cd77712b90886110874f0e921964bbf533ba6760cba9acc4e9099931569ac8c550d1a316a9acc69b0d2a34521a6c64f069918c63189608834b06949ac429787020dcc14b5401a88e5002c6bc1d303b25b229b1c03126c61e72c6ac1cb1421634e26086d8b113110423d5887a8de5412ab2c86d2b894f16255956507e94b369e292cd144958c60be847cac1712a4aaa55f7a9a6131c9e15597ab2e2d1a29ec53d28455596021848b0a62190c0a395c101164e54aee963085ef0bdc56b5359859a582a99fd86502ee5592381c6090c16167c3814cc3874e57da1ccc77b0732096c99f4cbd867a0e9c1c643f188664d621efc3f107be32f21e8c3d107d60f8c6615339b1124ce4c438ce8b17b149c2da52e9806a09ec9744f17850a09f478b53ab8c8a4eaaaa0d541317962263f99888934b013c4d25745873633e27f7c2a71fdd571601b9744957b139cae2428985122af2b99c4852e655cde29f973683df10a40f74e7f831a39fa063c58d018d260e27189829b87067c6e15437819e50dac09c04f30250d463b08350af5f165cbd754e5b0025392bcfc7212f3d5c7e0ec971eae4b13acb9257398c9a5ce251ac19d14693a1e06f8e86a20b13ac882494b8126252a46cc4db11b16216c4295a2b1a31ea426658cf89522a12a7fc64129fd633643c886d27b54f5e062817327ad632e5e998c990da244c252949cb18f16840f08a1e83fb166c0268547142e4cdc0fe8f96b18b013409f85431f2d4ece02f87fd09d61c3438382db0cf24ecac61c6332c11630627780bd27ea4e129d5c475275562fe24296f482ab13ac0aa58bdaa6e486ab9fc4772e7d62ee01a827b00f10db621b839f04b2048c1b658b989f621a49f358b790da244cc5ac4a52a0962ce0189830929f298405e894eb1631ab4a229418b15f1d3c33b58ad85961b9ac55c2a9046962a628786df264d629e1fd82f8b14b12bc96d54f78d5a53dac51c9b10086197424586d10a4e60a2c50c2e113b9627e336936eb13b12a4b2949db856a1ab44ed53fd809a4ff256ec4a92c1d1bfe37f8adcb13718dcc4cc4e911e14e560219394b12f1eec3e1921eae530abcb94530f803a4c3ab93c2af2e4d625619e83a71369624e09d819b04114c0e0be9303211962461fc954e955756f4555988f8cfa1ab426d86f68e071c0cc46c44d101559ae0be908d0f7659aac45c43f08960842c44d3393112621e40e9886b1132054673588790463492c42c147095e190c045988706ee0ed42c485870a3262149ea8558b10b190c25781470116143c18d8263310a0be2c43c147095e022c321850f0636098cc4294c12e420be2c42c43f089655fa461c8c30165530618d94c0a7fb12a49fe55c189525702c41c1bf26524b34a2156c780f23d849f341918b3606442e9531d8b4a5b1a262c037263a1314ba25881832a4a8a9e8c7d927a161fe9a9819d30b257e451a587daab602ac37185d8b0f70adc0bd897eafbb14ecbee866f0cd22964a39509185e64242c3cc0431362122c3b886518ca219daa5ec4eb0e221c2c3fe8730836706cca5e5877859a54a2c3ad2d325dd61ce0319678b0e34dc4266414b8132052ac37c4ab2b7d59262a39648b0db1b7c28556ed8326251ab3ad67903c25794035967514bd55c62729570adcb189c2ca93350ffa1554b7696e4b0d7078430654498952588a741c6351d051f4e2ce859f098e13ac3fe87132a5e1b9c38387d328915b9e16687db2a5d571638a850c97a705dc54848a187921ec4b7346578062028a1a7c1932b8909ae13586570d0d060e1a78183114223421a8c39501ca0d425dec67307e9))) (q (ReplayFast.packedGroup 6 0x393a3cac7952da5262e17d966687a7262c1e98d8900fe3a74712842f16a639bc4218d552b460b6c88589dd1c39210e018973087a7262c1e98843301638fc049842f16a60dec03f837d05f6568c71285911c9634f47188b4d0279210e1e9837d00fe10bc5a9837b05f6568c5a4898b1c4a0cfc69e8e311ade371471f813d011e5794435961f1c850f4e217807f16a61d343a886c3012e4d642cd8dc5131610bc1bd807f06fa0bec5a984e914be1d343a886c3012e4d6459b859b06fe16540f695a31c4a0f4c39488432a6a0b541f08e2a87a72d241e995350e510f4e19f833d05aa0f4c6a18d772432397409e973310d52cde1bd859b06fe16540f681b9067e0cf40d185c7033a07dc16a8c851aee48646e58a451b6d262e5a9842f09d2025c03f87510e9a0df41bd837f05f61b0c4f48a5f26b20064053815d166e27fc4c54b37885e2d4c274837b00fe0df417d8a5f13d20064053815d0e9a1d4c2d381d71bd12c1617d95a2931716540f6442f885e38923cac6df2f2910be1be837b00fe0c045a9874d0e7e0dc41bf898b307610bc3ca8e9f0e3e202c1c98b371d451e5603f898b30760df41bd8301171638c2217c07f16a6262c3ca842f30760df41bd83011c96138c5828095007a2cecb438697166b12ac59a4b8b8cfa2cea582cb050d5a6412582c95712c22434c3a8875311e000404f8d78885f262c3ca842f06fa0dec03f83011b3260ec03f8da50cfa3054635827d1b2a2d8432e86df1b46623ca1489648f2b262c217837d06f601fc1808b530e9a1cfc1b88b8b160a368c695871f050a202c1c98da71306306c3ca8c190a0a206c6084b05885e0df41bd807f060230741428983160930765c5898b06fa0dec03f830116a61d3439f83711aae3554170871f10160e4c6ac8b378f2a141459b8b3f10362d025c5c42f00fe60445c58c1d1aae64246948c278d5a1b344ab896125a621d49778001013d30761428053016a3634c1d89c29717369469599071ab62e264fb8b1da59650624c5c07f0e8d260ec1d8e248f2b1e544c18c6919621b7c3468cac93071a3c3498c6d0dbe32e23caccaf18d632ec36f8699196d10be03f837106fa0a641bd8301085e3894122807f30762c72217cb5306e20df41fa829e816b0b8427188c280b71354356974725a60b844c192ef016a0c44aea8795085e53f42f7805b13152d8602096d296b30cfc19e846f083d2d4e03f8e3901be1b143954b4db17e21aa5a4c6ad1c952c4619f833d183e0f6c6134a1b867e0cf450d833f067a0f541f38c1c80ff640c7228de906e21cfc588871b072601fc97b87510e9a0df46e189630fd20a7433b8b490cca2d347108e0d0f7a2c625a4c33f067a2d245a98b2917162e2419183db19262d825a6c33f067a1a6c3328b59169a2e641ed8e0c962301fc69e92f700fe38941b8837d053e0a1458182850ea21cfc6f48e570cee2c446f182d09caf0cfc584833d160e1d3439f8047058e27f43f78b1907b638aa649c823243d01fe97b8c9300fe4bdc72b94a3303a3892a51c7510e7e5ef203fd2f7294601fcc7dc6c532015a1e4618051138d01feb43932331f601fc12298dd1bd101fec12932700fe63fac7dc30505a15a1e3a8873f2b8e5ef2a51d2f71927139c38a8c9310b94bdec7d8e39321e528cc0592f712f238c297bc0df1bd20cf41a1891310da55bc050945b005e05b497b8db0a9470df41bd837106fe5f0cc7d990131f638e4b43990f06e20df4182829f1a7a129409e80312b5221ccb499907134e528ac88ce39300a2a6269dc4a519fa34eac87ce251ade63ecb438e391c62127c54c5905b20a1b32c7dc71931f64f146f4590d8cee0fd2c82c65d07e963ee38c87150e3a6414722837106fa0a7cc7d8d3d06e21cfc1c982851c9e35bc09e895910e6269c6f486d32626208c4128e3f0c7a3132c85c6651ad5642632e866531fe34eac83c65d0cca63fc6ca58fb8cba1994c7f8e08ad0f63ecb4399058e3a3892b43d80131f638e47128de909de1d443a6837d06f61c6c1799461143a20340e586870e221aacc05808f1cd635146a98d33090a5a1c4bc4e6b8062518c2528e6b09a65a4a72bc6c50e2e037c72b58fbb1f6640e36287153203037c71c58ff809e5b4ac7ecb1716261a3458858fbb002391469e8d6f2c4238c2c7cc29131b9324e25795a10ea21cfc1fa95790cee091464958f78c6e14226f1c6651bc663d60cf92a2b05b0a14c165561867e0d0c2c585912ac237525adcb4f079e2d6a441c88309f9089e6f4833d0686529c11358f3886e04241b554018cde50025c2cc0517fa1a4c6044b8397022e0c40a8b8497db2fb457a46d580ce021a328c6d50ca163c68bd98ef82fa427ac76d10302de427a58dc815163563ae21f831d090162e67ec9209054e47223d9c7b30ce92a364b78a8d1f715c9e1579208abdf1eac979428b80820a2a546ca8d1f014d769ae82a91f85329e90482a92391311640a8c0c977705f485082af215928ae87c8a2b22a92ebe26b98b88b672eec2d985b10b5a2eba5ddcc45189e16bc5dd4bb19042205c65345b38b662ec295ad72726b90a2e1458a789f8b14ec2ed4abb87122aea64cceab05023f125f6caef10422bca5f4c4cb0dd52ece03580ba887717a421d95ee9147228c95a8bec9147228c5d9868d1769228e34a869b17d110d6451843497bb) (q (ReplayFast.packedGroup 6 0x8ae19e82e3045608bc6074225820e1c543a3808706e20df411182990e7e1c7c1c9837b05f6568c6a098fc820f3914043807f05523892043c2251ade01fc0438723303e021c3918e45063a021c18a807f05461c8c39281071bd10c76112807f05460cfc19e8e0904b60c9420e827f9ade0adc715425b86820cf4027824c844b60d403f4087b1f601fcc1a80871c1201fc74382b51add041e235825a810f021c03f82a32f8234f2043ce3900fe0a8c1be837b06e20dfc027979512c609d4be195a51c6101fe1e9808701e6041c13f8e87134a09fc08380df07a63a1c3908e9306e21cfc1c9837b0e9a01fc405874706664854161808701e60894217837d053a385c1408c05181a3024379881d17ea0c745fd427f84fe0f4c1b8873f0e4a0e4c1bd874d00fe202c19981070e46486c750874701be021c0798225085e1d44251867d08ba0c8c19082bb0cee387461b82810a0a30c4630881d18b911766438c9f193a141440d8c8c86670f4c08383330e463912199c33307a6041c04380f3134a3a1a199c3cd07a6041c06f808701e60894217807f0ea20df41b8868504fe0ccc3918315053a3874140867d1436301462f832316210cce0839900862b1d3439f87230e4a1fa213fc10701be0f4c73187231cdd096e3a6873f067e0cf420e841b03461f9a113c4ed0c52075c51041078d8a089c08383d30ea21cfc4b186772c51041e1bd874d00fe0f4c11387251016021c083831706421d1c21786ad01e60cf41a1825b1af2351473a803104fe0aec72e87bd2ec2560c4e28dbb1cce54f46d4427f8d8a1d4439f86771c22199414082e318a61bcc62c425b87a6041c11383710e7e1c941c9832100fe1d1c362875104fe19dc12d427f885e19f426d83d3010e089c39286ad0d8a03cc04b807f0ea21d3413f86c30cba4d642c58e4f062a580c25188fb1202233c4b588570da61bd440a8aa4844f089c362807f0e4e204c04383d3020e0c5c19083230e8e03cc04b842f0e9a0dec6f4966710221174c02866706661454027827f138e197402894190ac65812199d8050cce19f43a9837f0ab20ccc19f833d0cc2336c61c8cef195e332466b82bb0efa4d041e7854f24311986362873f0ea219dc33086670cfa33d228ac6c507a6021c079810706460c5c03f87271bd21d341bd966710221174190842f093a191428a88490f0e1984a0c895b123a2a94333cd792fda3512330d9092fda642a28ac49d085e1ed428a96d888bb1d443a6873f05820af40248a4b0cee123424887ef0ae619144244107810e19841e9932301e610bc0838d291af2580cad988fb1ad6233c13f865d2831041e03f874707a6021c079842f020e11746a284a52fd9117624f92d6820f1b1403f81070e4e0f4c6f4847710261d1c04380f3085e0c1419f833d093a5fb46a2867d18f631cc6408429079e0e4422e8d4311e610744bd883d0f123272330c107044f398c1e9808701e6352c21786ad2c0656cc47d8e17119e29c413f4107a646021c274807f085e1b141e980f3012e1d443a6873f020e197433b804f2f2a09d436184cd0b16089c18ac6ad1a52351404784852dea0c52113c2271af2580c33e84a32931089e047961d1c61041e1b8873f07a61c941c9808709d201fc3a380f306fa0cf4b41829d044e041c5f58e20844f325c60486911939041e1e9808701e60df41b884e9067a5a0c14e837b0e9a01fc392880b17ba0f4c04380f306fa0dc4274833d2d060a7439f8725072601fc3a3881b020e30dc2828c90820f0dc439f83931805021e1e987510e7e041c1138723010e5f04c864087844e0f4c3918e4507a6089c083873f0e461d44c86842f0d5a0f4c1908323044e041c03f874706e21cfc39283930e461d3402082bb16c21fa432e84ab010e0144366895711f2393c71587bd0cc23374675869319c5198650d87bd1c6219f4697869f1a3d0b8e1b8873f0726304c65c8695196d041e0838e393022602c69e83d305c609fc32e842f17120f4c1b8873f0e4a0e4c1bd874d00fe202c3918107044a3a842548661094639ba330cb5d16e620745ba42e386fa0f4c1b8829d0e461cfc3a886770e4a0e4c03f874704b712a461b4227820e38e2112cd4b0e463552083c107044e10bc06f86ad07a6089412d82e30cba506428ac9a730790b8ec088d6b04ff013cc7f83212d55096e06f86c50ea21cfc24e980312c6606a112c0df1532365c69d4107844e10bc06f86ad07a6088c0838d3b1531041e113842f01be0df4199837f00da60946948d5b1a4e35e4a7a80352a7225dca4b8091090a56ac25086670cc2244c12d827f044a52cc5d788cf2de6005c17181072db21e6428a8256844f037c21783d3160a089c59b8d5b1af219943ca856328312cde54c849d166d2cee24f8d98966f00e406f8b3b013d089e02180df166e2a646cb849d044e2cee43989a7283219744d84b379bd263e46b54b0587a6607406f86c529451e5602f9604885f01fc72543d386f62d4c03f842f09d20df459d837b16a601fc217837d160a0dc45a983d30e3e1cfc1c9807f0e8e38941be829f0f2a60b45a68b3731f92d367128b5307a60dc41be829f0f2a60b438f873f072601fc3a38b4d0dbe2e125a6c75106fa3e2259dc01905f64c6a59bc37106fa2d4c1e9829f0a0a1cfc38f839306f61d3403f880b0dbe1b746008c0b1762) (ReplayFast.packedGroup 6 0xbae0b782eb02fa448a175c16d02f605bc01b910305d6372c6e68ac70a76165c2cc8c7122220a04ad5913485d705bc881853b2ed61f943da816d158e16642cb8595094a00dc44d82eb054e0abc06f8ddf18e24462175c16f006e12940b69103158e165429d976b0f6a1f9444d85990b2e05ac17591311b920ad4638910e91375a4c2698a1322b50bae31d846b16ea14ecbb587e5296e2b1c2cc859705460bac6c8903318e20ad481442eb88d618ec5b0889b05d60cb25bac4d700a62ebca82812112224c7c1064b6188d613cc5b0872685d70bbc1758dc7026d2d86056830505e62984193805104ea569c2698b6096e71c5ca584b61a2364494a30902a87670ecc1da858696bb5cb452c9275275217625a9d44729552d361d283ad04a52d261648f9c968316343dd93e2967f1dbc1b14b3b894a503252dc42b14b502e6b8181cb004602e259cc5952be514562c68514966f006418b931a966b1eecb8c9886960b12b408fc62f023d2b6630a858d2aad2a96bd6832e94e3149cb0d4a6b8d5a33f252bc2af184d293e30a9588947b127cbe44a2f8552480a50dc2a9141309ecae649c5a886246c4bc49b3aa0e2892405c2852b611d4651281bf0b260314c2b887885170abc145917e8a6f034402581a906ba14dc080428b85160a9c339915e8a035cc48bb428b85560a9c151875122f6457c8ba89c50f6a1f3c3f087db23060a2c8bc85012302186c9db9389093a149cb868913125e5aa42da91030b1a4fc48be45018c3637b46f484d506825624489909f125e3e74b54821f22061d5429c96708517457c14593870a024eda145d15f25e227143ed87cf05163c048c0884322ed0a2e978828b10160dcc4d99181060a40dc17e82e11672041459f86991669202e8c19181060a0bec40595a3206e0b845a087f52f2645f24e3c4a9276d27165f4966f2cc237b46f49871271126ce03185fc8ea337a48af91751bda1d424c1d327313e594a480c6151895238614295cc8f33322450a8c3a8f2b11842cc8597285e4c523b4ca2309ed171627785c48eb7014ca89887725dd1d4e2c693130f76185ca40895c8b8b172c2e285cf14d91d469c494772f2d1cfe35c871711e91b0e01c95fe8ccf4c8cc0b92a28cc30ad44fb45458a8a29aa32ac6550d0d0fe61fc96028c5312a4b1b45e589ce1c8c95f92f480f30164b1380788ac71f0c49b455381a64ee22a7c4eb0e26295a195d31b00d20cac84597ac8a2b0244bbe451187620e4a1b4c75b0a2225321a8c351147a0da2286c41714a50f0e085812c82b7056c1e1445d8ed20eac1b2411d823a54aa095c10b0a2203942a98a4f025509de2028276885f1ea421886e887a71294a50434189aa591a199d3df0ce64e24a3b85cf2c590c7e2938a2e863b135c26a8f7a862b11dc74142e388221faa14ec6ad09c6243a0b5ce2502d609fe470822e84b7149c4cf422f84b601b4079822f1bd22abc13f8d9f1b7a39e47318e8102fa531cc41886b10e2375496992ff288606e48f089b31d265e8490a427f895a5d5c3a8873f01be1b1433b89b084b701b4079822f1bd2051c9ca8051095a4adcbab8aaf0c5e38e454c8b3b04b621ac13f8dbd298e39e213fc0df1532529c6fc425b80fe4b4c71c80df1532135c6fc80b1056a06e4596831f042108be03f97a51bd108ae2728a0883e3072c50e416b9c4a05ac6f4807f020e6444036416b9c4a01fc3a8874d0e7e0df41bd837102d607c41798de914c2518400c8687300e1c24406847721220cb414e8245057612345df87ef044b15cc2b6884e83e337a40f886c501be38e4254822483e33894112816b00da12a424e808f1d0e07c412d822b04fe08bc0bb980f05c60c546a297432b910c56356808f090a25f446c945d00a21854a3c8d5285c739c44be8d5684ff3a1c047807f0e9a1cfc19f95e5308e242c3f78acf056e1f0c5a486cf15b25112115c58b0b2208ac117425b9cce3544a4d8e98845f34cc6e7949b1bc108ae19f83432f0907c673c81f12ac2163474042258e8e01fc97682251a96398c74684a30cfa33ea112c07f300a2dc20f8cd4b1cc65874746416b9c4a34f46f4863b00fe021c036807f1c722dfc0b580df0d8a025c3a8874d0d86503c03f874d06f61d4c1bf855910222de45cb85e51c8505ae06f809b00fe51841798e6b0546535c13f408789524bb2036c08700da35fc254808700da35fc03f850f0c863592036c07f06f60dfc19f83430092609471c939127fa258c99180a70582089403685cb0c8612a4aaa81b10a165d9c27481f102d501b603f837d06fe143c28684ab09d201b2112c7510e7e6022083c6430952143a043ce3130a2041c043980b1bd227fc9988dc30e9a1cfc06f86c50fde38fc704807f067a38ac6d883490f86333a083c08701be1b143a8873f06fa0dfc08398252f7a01b2083c08701be1b1403f87510e7e0df41bf8d6b020e01b433b849f0cca12b467b4107810e35ac06f89c70d8a1d4439f86650cee26b2043c9631add01fe043807f0546041c1129813308108960438e25020e01fc1578e44820f0df41bd837106fe041cbe1807f010e0a8c1be83712b420a7c12d8e08820f041c36280df0456089471c422b810e01fcc1b8e24844b041cc05957b06e2041c38f837b0e2a021c03f82a306fa0bec3a3822305320cfc19e8481083a1b7411582251305)))) (q (q (ReplayFast.packedGroup 6 0x25c17984ef300e11845a994bb11a650bc1c383750702168c0f6486990d2527253ec18114f9373e3e186cf110a56526e6c6d3000a0f9c1894dcb8e7a169a4f9d70d08ae27ca6e4cb49069a564a6e3c55d0c1537169ef82cb271219cc1998095009e1ae4a558c8d2c5a1f4c9b7850d043e09526e1d7ef22ed36ee436891307a536de128824f043e1dd43aa43a7830a57f219dc339067621421b2c775074e0d926d4ca412d85369e98289b09b4706fc270817727e530d63ba8c34980b1f0c6024d9f8a4e56125ccc819103a2e6221ec6ad087936665ab8af107b22d2a134c44d04d129d64cc98d1101910b61cd842d14e9365e25092e89b2b129427f4d5589a235544bc4d91ad962e1a6c6c7650a8256126bcc78f1551318663095009aef00dc03c80a283db07b40604d6b8a4e12226b2c27d1e45356e25494fe932326448814a2b9456213a551c9c531be527c087843715453566a8d936728b1237e01888df0cad28be1598a2e9aaf00e49f94c278f0a309a6aad46f0931354e131870a9aa34a1433e92ac88f70de41c2847a9a8b037c70b4d43abd2066c22e4d4183265ffa69dc77f212d34ce156917e88f30de41c284789a5f5a5c7ef4d29a49a19f492e4d27a40e0b8482c4cef86ee559a1cec39d2a8908de01d82369343131c4d04cdd856e337266bccef19ad2ec60d18bb0862b1c6c18a4b3985865782313c62716710ccec1583329a3f1e04af7479b895a55621f5c3a30f350f7e1f583de997700dc65d443b902e10ea67bc4e7289933d602296b899df60544d2428980d60a2241fc763107d33ae255844299c713749d94071800201c211bc2b1046d337601b976099b700dcb9a4cd7809e51c20a5c4ad02953326c549322998700e4bf34cbb856e5d8a491c4852de5234615295308eef06fc881452d8a5a248c46847338eee0e8c096888b26aa1ccc1b54cb9914a230221fc43f2f2132de21f82f8996304241a84caf821e0dba17fc44f05fd32b61ba932a907320e41d698eb0e21327e3ba836693bf1e0c1c283890f02277a64ec0110461325e16d988e9927219c5474c91a9a64da2646c4ed012e32062cf98da98ff13bc9fa80bd14be599c0e589990e9e50525edcfa11f1a05cc7ff422f845e26025ebcbdb079e0f9c5eb4c7b82f6442244ac895024d31b631592f498d7186cbcd46478e3e191a5aec13f0a7e06745ae43438686035c338436386ea0d8ca7446478c8e617a634c4d32cf531864698bde98bb139c62cc86111a61c1a629c617126d30c660386971935309e3bf857e982b487c155921098273284652881b191d2b561c0868707f52a4e5a9848c935b30544698c128d3326b4549869915a93076b2993270a4e1974b8c85ba98370abc05a82e100024c3260cc8cf125e186c3dd9769258d20e61d68325107129deb4e8a771f0205fc7dc4a77ad3a3eca4f1c5a109da61aa216c109085a0daa41fc83f0a2125063718a768b9f173c9a14407882a330a1d2c3a5080e11e2466c4ad13c51d9ea9980a08ebb1d9c28840e1872a0382060d405018103863ae80e0914703d445148618e0e09bc38648358ce61b9a3d9c0390562027a325c26b0059111e3dd861b0c9510f693782e109c6509a21ac43512810e0e42292b51fb9046e0a38643095e303c045811b2642143c03f83831821046e08d84af028e190c045850f088e5d442c3883d106a0ecc2c0807f258a30349878c0f10c2010c1fa93950a6209845548299087a1eca422d2b526b9110e021848a8237046c32184af0a1e4f14221878f0abe20f44228c0d14064ff40a38643042612bc287807f181e23340e68c1195524e52466d5790369046ec3781470c864f14257850f08862114109855f0f1e5d4408d808b310a06240f98381053201042454443895e190c08d81470b121464ab195c08707190c606838106f60e141c18211132a110c22388cd0e7a14647b248cd8ab2558c30644478b0223342c3443d887a111cabf4c0f8f0a5bf2606c4c10a11220e30d8883262530162c8817905665c642dc4c038fb60d74164959097eb0b2437649e594ce4cdc56589e497d71664a5d85d89713075c1064a138f9e1f849c486730a723d0c5a449ef89ae31fa325c9ef12b105be6878d111046337a03cc07902de192c06d8ef31426440c0b6803717122fa63f28bdd8a765daa5c4cb891df92ec631f95ea971334d46998ac70a76165c2cc976b18e21ed477782b50cca51925b0d4c927b528ae37e884892b35324ab747e388de3a0a325caaf142509c63448b5504e227a226fc7f509be0bae33e97b72c0501e6175816f00f24482297d6af0fc614bcae8407980f205bc881816d276a5702258c53514b250e210dd6452cdd01e60be816f05d6452c88180792062048e27495c080f305bc0be82eb22962d84897803702460a1410d91552282210c251915709ce1ae403c421bac424502091c05302de440c0be82eb2296190c5b0912f1bb6377401b80db0136023c0b68285171228ac157956f13862564435886f05ba0b7c22892d310ce01d4090812502460374106836f037202c425884b510a233f4a34864b04352e264e38715222e455c5c2c2a711c12dd6ab792d525dd2d860be82eb02de452c04d80db01ea440c01b816d08d6190c25495c10426083ca7084cf024206e48a090310946520a509c17d02de448a44dc2a72d25) (q (ReplayFast.packedGroup 6 0x4e4a7cec819172d07a61c5838503d25c527c4d4770ba114f63ef853c9ecb1b8c991425b8cba096a791c2b32db53a8e1798de2892b1dec3be849493d713aca8b89ea9d430074a294e9f858a4efa74ec03d00c6539c51c4e99a5e61332740c09324d9287e2568a1f0b3e16749fd4e6b895a010c73549a99352516a199c33322ed39d638b8e7493131c84b6289b086670ccc4c48faf155e25e4489886d22f6531c9b2909e9ceb0b0c3e794b09ce31fe44254e6f8c3659a2735c5430282267c045930f048e03fa733c4ad02824c3c4ea4e5d8592284c3754e5783720b6c8824e4fa976169a725c4ed2801391625693b69b6f1baca5d8db69c87123459286df16e118063008a749c7f5a3c8d94a43a91e4fb2464c86d304d17164648a4286670ccc2e28e31955e3c02699d507273517168bb89890b8a34cc718917a99f30d2467c4e31a6460b044b182a322ea457c6f6c7c31bcd34ce99182c1007a50d44b1921b22da6064ae790ad0692127c67cc4ad2af2327c5a345c5a2ee4c8c71885c5059a37b467c91728b8b38c44c485c51c7e45ec69991729c7f17144c48e3f2319384613a80048b8b1714951816d13121ae470892eb2af2149c8bd917d093e2b622e2ce3100be17147214debafd652826f3c9790cca5c023e4d6b32d621f24a3a85d2846b0b84a594015802a12ec883823499f345ec26b805f22fe0f346f58de71c8a440c0c9834f0156457c151849f138a25e4c6f949f1aaa19fc332827d086e244c48c810f110622b44dd8857000a0c4c3548397267a33e2722c59100be121426b809109e6127c4e28979293e35540df891305b619e48be88d70d5652f2472c8e50d6d390e51e918e9c7f45ec718917f22ee34ce24f84d709f6244c46791751a661f0c369865d149138c609c90369c570ab4710c7c31839387616d8e1c9c2304e48bd9177220640dc8ba81790b22127c4bc8e111222460c4c78e0d22f9387633c94bc9c1b1ae47064e118f7e186c4ec954c9c1b1c4c6714e09855a1f0c6fcc4ad183937b609c85c5230a463cb2e90388b8b04e481b918122ee127ca1d413986665f7c2e2898909de50fc03180bd1bd237b409c4dcd8cca09f46e643c98f620f22503c58d0c2a16e22e2c5c52d2226248bb8aaf254605b49919181140e61cc8bd8df922f9281e24282a30092440c8bd954b0cba281a6fcc49f0b1a1854c6c87688b8b1714557898898e701f445692e293130ccc78045c5a54605b499182a3009245dc8b9917f230245ec054963b22be45d413e8979147a244c48c800d0002002c44c88ad137608c41898349079e427c9b689888a8b19f463944b1959613bc04b848d091619b42e285450961379633c8ab0866745dc71483329bc71e0cbb84ddf858254a26c2c2812b49359e0b887509547179ca624989ab9e440a199c333060a45dc26884a11bd2457c6ef8d851bc62b2c4bc94971222245447c8867298a152c6b38de512fa518cad2816d05460adc8ba86911bda2a8c4c4903731da025c277859b099a5ebc5344de59bbe3eba6f1c4a112f22454433917b1f5e25f4a31816d03020a8c8ba898931e137863ee8fc49547379c5514ddf8666258c8af4d85a2be0ccc6ef937b22fd2a8ea8789c5086e525c33f8059147a25dc48a88671232215c3bd84a115460b9c14388bd00f636143544ddfa2ee359e02c8a3d2301358e993856d2ab533d630a9630920b016496988f92a765bbcb2144cb8ffa31621f5c4cb2dc90e8e15e82f309de0caa199d17322ee58ac8bb8cf5120a0ccc26884a11bbe3ef47d68d671ac625dca4b8919122224544dd885711f2219ca628285306219fc03d80330242042c7c0854714ce551c32e8fb30d520ab41f583a3061e0c4cbeb888a9bbf45dc48284a112ee24544338ddf050a60c403d80330242427ca448547034e51445334ddfa2ee25dc48988cf1bbe2414199916d22e260c4019909d2912069c53382a30cba18e436987b51f89377e8bb89050666204c03784f312ee24644dd82850e623774ae9917f2dc60c4c22b91749bbb0a6c58a4333866645ca6edc7132fb936ae22b831286670cccb15917686672414199939922c10cce19989051bba00c40198fad27d63e02199c9051bd20ccc0198ddc977719cc376433397760b2c19994891b552eee04a8de5213a26dc2a381a714ce634cc3e4905a2ee12844828ddb177658ac7d8985b23192eee6ef8fb122c246248c68031094225dca2c897d122a0a8c15b816d1776219c6f04ddfa2fe25dc489886d027a3eba6edd1771c5245cc8bb8905306200cc8bf915f22f645dc4bb8913119e427cb68917513230ab43e186d30cba4e0a482d177094224146ed8ddf2c563ec44be93e92f9e2644433918f27e22454a4e918a9bbf45dc4828ddb1bbe3ec48b093890a8663848504de19312480a6efc9051bba00c40198fad2fc63e026eed83122ed376e7dc918919eb0a2ca314905a2ee38a46ed91770942377c6ee897930620a144898919122224540199497125e215c433867b00f602a409091770942134447c94c50dde025436284851bd2379484e9383034a150c67a865d16a6458c88186a922d61644b42817907d618542dc8797120a22326efc0a922d1377605491609bb745dc6ee80352f9e376a6eed17700b237740198a3d22de5f8c8574ddda2ee016451e8ddbb062463a2d1d37d16e6) (ReplayFast.packedGroup 6 0x616c9ed87b30d421e1c2bf92c722b63cbcc3294c71de2072c05d84c127423b6a963c147272915fe279863b155e14ecb0c85830afe01e409f8acf2e563ba2671c4770ffa338c42684c70d821afc3c596e926694b16a179382a57b1fec3e3973ea4db13acafb4aa3a5a623e45519442a39b0c140b59490a38300749f6518f834614ba09ac30502d604d28b1c2c329ad42ee5578f32911b166c5d84881a5a63d8235bd4eb2cd9144e00292c9068e085c10c86b6819b586403c4017821604840b6808f0252222c4468881002e030c28980cd13aa05dc85d51378f8660a44e840f1818a05cc01d892f00fa22642dd80eb01da4ca42048395021204b41a480f107e13ade0888eb6a25f233c49787c312be05fcc145117a6ae5a22886c4d1094200c46d851078336275286ec4eb00be4b4c47c80b328860b6c0dc870b21ba2a8272bd6190665390e0dc91de9c570604bd0454f8d72153a70ec2a70072382e30d89ee9b3f150cb264c1980be4b4c47c80b31cae510a441c61b09fa244c4418c190cba367a704c7bb0a962d042f8852710521e1c2c24deda31e3f9a6d8c2af2d2535961428d64939f1dec048803327ce0cec00b81250c9b19344e740dd81ba005a19bc49f066d365e2c6861513b2561a67cc8b3000932beb178332866f0ccc19b8187830e4a8a639c17f2435245e525833291bb530c9914337866e0cca2a2c2a50692151219bca4b066d1f2631d87c8866f0cdc1994855895a3a72429cee5293643ea19bc85322220cdc8e488532546067c19b91170446215448b885511ba214c99182a32546067c0b68337195e31cc90b80f320b6031402f8d33246e379c51e87b50f7a48ec18a923c98e7088c88b8c72995f088c46e892b8d8a0c1495f48dd866e237493691c8922f33e489b48dd90a60cdc46e94e32471237611192c510a70cdc429896323920cdc8974855866e2372429c33711ba4824c198f2e866f445c42986670092245c42993232b32258c151833710aa24ac4b1910d1bda4472495d1172132486c67c911890ab214c48b833712c644347148ef0866f0cdc42a8591254605b499182a312c60124acc9117125625e44898899265206e46fc87c30f76478490f492ba18637b48594855866e258c0249599222e486c8668cf923990cde04992a302da4c8c15189630092566488b84d1090a24ac4bc89131222245444c88f9066e365c0629329081210cc6d88059006638a4ad59497298a21547058279050e5ce46574db19e2637b47944d97a16638a476d48e7818a01f444c88e701d24ca41fb8121271924ae99182a312c60124acc921b254605b40249117219a473479980c50692458c1408db0922f4e44429cd97122e38248e0911b0666088c1639203222205cc0628591012613442428f2700b200cc0e39329241a25e43e195ab292e244c48882790cf624bc00b88f90b7616e442994c5125657ea704cd97122e47047048333058e25e448988cf125e60cc77892a302da4c8c1519127223a1f0c25698a29c1347046cb8917066605cc2c88047058e38747048e43022212b471590549c87044482f4e09890a13444bc89131d021aac0b98591122223e496984f32876620c5af879d05b619e47219107297a382490e51079c124862721d245297a48fa70ec9791226226499481b9306638744678ec31e5234fc7998d3d2dba0ab479a91071c863cda8e0c0a9122d444699184ad31ba09149934e438c8a13bc05e93f51c1b04dca7649179c1a446c7218d971c1a445c48b8333238201246d98c7399f2480a48bcc732381071e0e3891712ed31ce19980491b66480c1a48173018a0124793828127d2219499182a318e538367068e43a57e0cca70ec48509a225e44898e810d5660cc48888f909e650ecc41949f0f3a3cd470e8f309c1b365c721983322223bc264ec03b02fe0a941a48c9d1c194446c198f1312f2244c0b980c5009260cc456807d04fa38341998db31e513836152834925c536ce0cf97fe9b6331cc4324daf9e62383479b4d97a22e43046d78d97222e44448478979122612142689117066624bc2c88e810d564af480f90cd1b6236d49e98deb219d36be88b90c1222e423c6cb833312f2244c4978591090a134474086ab257a16444bc891510ce244447c89191376244c44c911709a23b6c6d98daf219a60c41429497298a63d4001807b0cfe430c0858179055a448c0a952bda7be4e24339816d0a4e4e04b16511192f2445ca1d908f122223e43ce867925a62d7c16d805f1226365c0239117012a134427984851d020ccc35590cf257a52f49ef82cb0ce658b40cf86a72221365e1998d97258b4afc721c03d260e0a8c2568e429b2f445c86091171db625e448a88671b2e42ca95fd8f52c654af6847939b21953d0e35c8c8109d61bac26684170fc216747a18254a56b06c4053526d815248e2540ca8126f1237688b90c88d6f237435b4d3380be34ca8c7ce0d2421463643288ad000a0d14c2c516fac92261eb9b89872df5458e8e693e91e65456e82393e91d8545568e4912f9c523cba892d11b27e2482a88bd117265d448e2168312a22f06641994a9f82765c4454f44cb89d6132a888ce0d19021faa884d58d2939441e467931325ba3062882c7c32ed2257a640c4eb1901425e2cf84cca1171c6c95e50338982131c2248710a06303cc7af50298d72))) (q (ReplayFast.packedGroup 6 0x1ccec198d748d4b071423084ef012e1ae46db8755059216940da88a281e303c419b8f6d002e10e419983371ae64f4a308d3b7095a3aa22dac5912e0910e619b84391fbd15460c483c102cd10e6199965d08720cdc7b644398222526c07842e5803a554a114c6bd212d071635d96e080c30ccc08880f0802f018400b83371f850186714806081e30cdc7544061802e0cdc7548061038a03c42568717093e2dc2078c229038a03c40308a490cba12b435c805f11ca16a436280df002e127c19b84f331be25e4a4f8d550a96246448882db0cf219fc42b92d3288606e4087843705ca10e45b88b6d13461c4c32485f7025d10e6524865d095a051c21c86a904ea09f44668d751fce00845a944398e662b82172c8e512f2246442b98df0a96018400b849f066e184c30d8333028e161c3c386a904fa37b2114c061038a127c1148717095a2dc2114c0f1093e2394a4e891125a6510c0dc805f2736010c03086c501be005c19b84ad26ca292424586690a4e2b64114816d1aea3e6c7c3936f0b4a05fc0b383c1240508a64728091093e442430a84f9125e16340308043095a122c29385b50f2e292432e949d122223e43ce867b2a9e15343be805f1232215c51e86c5002e0cdc13e86a9120e1d5c6b688ec838b03c402f8a3d002e0cdc7ef40f191ca018400b849f066e03c40e280430d8a037c25682291aba3ddc4d18a92838b010c36280df038a03cc6ae84ad26ca29242458f670cd2149c9b78ad91cea34620e2d49d122622b402184ad0916149c56c81c50453044419941c582da2924334865d008612b424593650d8a037c6ae8f6f1ece4dbc46881731ee20ccc7b4814707821694987816881e3071402188e500c21b1406f8017093e0cdc2568a4909161974341853105ca19f4a508229123203cc4c488571efa186c07842e59ef6363c80980971c9508a60308043095a122c2938a490cba4d944728017093e0cdc33e8a3d294233ec000800b1226246436f86dd00fa215c6438cff0d4a03c411485b104fa03b47c341c591ca010c24f949d1232215c30a8017066e12b4524848b0cba1a0c0788f7b1d6e0cca078c4ad093e19f451e86a519e2014413a85711199018603080f0825f13ac30884c70e21049e19b8fdc81e30cdc00b8fdc80c3005c19b8ea911ca2dbc484805f093e52cc5b5866512f2244c030891111f21e7433f89c5086e0b9c46088a5117a249c44798df021e0ccc0a382e50aa204bc0e2858f01e2049c2568ae085cb27140dc91e1028e637c4bc8919127a244c4978017066e18542568e091fc101864bc891111f224644b58913119e127c268867d2b7a1ab451e857f2ee65f34c4786f500c21edc21c87f7131a0b925b7cb6b002e0cdc7e84b6b92f2246442b89bb122622b44678665093e09f41548dcd0d520c3c6f38a5b06252d1ec4894429213005c19b8ea9002e0cdc0798f6c91cb005c19b8fd9002e22de19b85eb955e3aa22bfc979122223e448c896b093e134433e86ad147a4f3c37a85eb29f913e6268887911f6244c27c42ed8396533a046c2e71972071200bc2ed0afe25f4c7085a900620164046849f09a21214ae495a5292e244c488891504f20a1c33d88f910ce531400b80768f6725f472b80788aff0bb44be803100b201bc24f84d12b92244448a88f910ce531403b854b22aa05b41b5c53b02420ccc31d8fc50b0620fc10942ed811a3c4c176808d1e26023455791c885db25e4489886d298e12b404693ff2165055e4bc8913113221b424f84d1090a05dc2c88e8130ca00040018d5529e6055c33d879f08662392117c7131879074e31c81d2811b36141998ec100be242445b8039093e13441b5808d1e5e1ecc38b86b9045e3cc46d7862f2e1a49b4488422f80be127c2688615293a368c4a1891312223bc4bd4886d25a64f0ca6394430982508476d408db0b6037c01c84ad045e60bc963802301be12b408f923f1c8e18546d181351286449c968808c845f12b495b8295258e0194033804324721c5c9ff848b13623904117853111a60bb4a178427900a1c221b5c57f1e6a15fc7248909116e127cc2d80df095a010c9638147256e047c0328ae115b62dbc3bd867f24764ffc24585270a620d942ac8b4716d60e5408583c311160dac21381351d3660fc6e04ec19d820cca777d03121053b0648488b7093e616c06f857f1d823bbc3d98ec32922601c50e80bd203a11823d9c49f0f65407634381cb0e9d3bbe24f985b116e242406f80f3095a010c08f905b27fe122c293901f307e4172760cf3501be03cc25680432106047c24593ff210a149cc1f9026921322dc268849f11363c9c268849f113600e42bf84ad0086242476093ff0916149c777901d12f2244c436986522494076c1f90c09ddf134424f889b24113b06268849f1136616c9064909895a134424f889b24c64ffc86c817d2ad5226e01c889a916f127cc2d8aaf217622dcbd487e517ba0cca45bc49f007251623d9d85b1e6515fe2bf83328d4322dc484457f890a127cb2e949b147a0004a50857f0d42244c43687b302223c4a3d9cec1209e4d94a63901c8d435284489886d013a05b431d86a1155e14ecb0c8f211dde01e4c3f972b02ea42d2350c08f2d82162c51f457f893e528448888f9279e152c2688a3d00025a4c489886d013a2454433891910ae0144a4d867d2cba) (q (ReplayFast.packedGroup 6 0x20ae06e807686df1284ab4425980c227dc01880590942023c26884851222245496988f90676219c5af9443092a09cc03b830704b2042421b839f06de526c45f482984ea274a3ffc25f1e651fde1558f288fe73a5c03080172936518c95682a326e51ede778813f28251de612f8f2e8eaf25f4030425f8666005cc7c80171cd6097a0a0c141095a150c4ea8611133e091c750425f8ef2097c0308757006e05f4557806109a2127cb9396928eaf1d5c860478780c213446ac475780c2097c268875712f22abc86489110ef20ccc3c392d32886051c25681b900c2097c15784d102ee060444190c321a2537c847478780c2097c2688757002e12b4b90901e8ef31de40308aaf0f0e5f1c86b47878ef2232403094c721811df62638c1884b70abc050887125fe21cc4d3825b226d1de612f84d100c2127c3a24757806e127c6d84745855e1d9a3a0d02502fa4202363c181240519fe030849f147a5284000946c84bf2abc33f825f00c21b1c3a0913b1b3e46523a0d23900c2005c0bb83330276504c89346c78cfe097c03090cd02fa48e233fc67f1cd6005a33fc25f00c25f1c86646118a86050407e45f1a63a42f4b3845eda712152429c93cd0ce6397229bd3d30e8214da2efc6eb05461d9a2e9c19b16920d7409d950c88fb01e423e4537a7a613bc23093d50e8a63542d344f98fca2fd2097c4eb00be134427d94b312220b6c96988f92886553c3ce81b90a9619e44f68a6f025d0f062cd804f0576065cbc58adf02ce19b401580d707824be225bca670a8e26dc0d485372de22fac2bd86752a4e174a21cc2c92f2d0da635c87130e0d0b9e40184b684bf391400b422f8ef21df4a5a41c7859208ba093d3b70ada4e22030c25f0666018431d81c70d8e128421c83371fb613ac2ca95d680c3097c0e386c70942049c030830502d6005c21c8333066e3f646b98fdb09d618bc3088fe10c365c343dd95d71226162c2cf859d125e62f4638425f838e018421c8333066e3db4a308fda838f0b9c36380590942005c1998223066e12140e384f912f2244448a92d311f2219c5af944327361e7412f81b90382070c7cc8a170eae53520e3c3371eda10e4199806114c2008c17380192e1628740dc806909de59dc9fa80bd0c761b1c182816b066e35cc7cc97c31f0a04dc06284710426071ca0342e7866e0b9c2f68f6c85cf1b1c02c84a1024e10e403083050dde0cdc2688485012213e449785df11ae3f646b88d6d0f0e1abc3588615293a19fc48c891116821eec49e92d311f252cca4b94432a9e097c0e185f105ce20a41b488ba8f0f10e4030871b0d8e128427c809100b2005c1998223066e12147ec949d29d6244448a86ab25a623e4482886727862d7ca21939b0f3a1fe43ff84c104be06e40e081c31f325ed48ef87578186273c7c245ed8d8e12840938061060a05ac00b843906660cdc50e80bd03960a3c33f861918d2244c4978d730bda0aeca2f45ed9fb2178e7cc85b51fa50a3e05e8a1d0e3611dc322975521220a3c4da45df8bbe553448892d311f2510c2f6954e8bbf178c2ef8b468d8f0cdc00b833300c263e4754467f866e3f82308c62f0e36338a093c0610872005c9bd81268c0b179c5b641298e2640a2030c605066e04a4308806108720ccc33f96191f362714c6f81bf0372152c5508fe68cff1284056843906660cdc4bb891125a623e4a21954f0372152c550867f1ca6357a33fc439066625dc48892d3288606e425088f92a9e152c5508017066e19fc6c3863b13ca60cc7c8467f894225dc48888f92a9e4b4ca2181b9012213442428aa30bda51742a58977122a219c48c88571376128419982850c7614ec3ab86c70cfd1816308812900c2005c19b93991fd2005c19b843901be4e641998d8b0c7627947c9803309421344302901109d616543bdd4d310c62a3a302c2852732362c31d961913ca3e9c7c981bf006631da215cacb009e1244b70860482531844094842a8cff01ec35481212ff9184645b80608857037c030801708720ccc19b842b2732362c7f4863b13ca60cc7c9442b81be4e647bc8eb51b164f4a087c6152edd018619b806108563f44250805f0666005c19b84d10cfe52cc4bb949705ba246448889150ef626ec96988f910ce510ca62810f1ada1844c198285027e0ba403d882f22451d5e03d8a29062519fe19b8fdd002e0cdc33993830c2360cc7c2442b866e3f4419b8fd90856018424f86110666005c19b84d109f6244c4678ea91f0a051c2a182e9133e3f4c32e97128c23127c362805f08720ccc19b84d109e652cc27d82db12262464488893d25a623e4a21954f0f3a06e42a586791d52051c25687571fa618443988fe10e12186c3dd88830fe60c2441546118c8a4644b9e8fdb31063e62215c337002e18447ee40f18c5e200c9ba406180c203c4094c3371fa212842688977122223e4a62891510ce24644dd94970666005c19b9833050a19fc03d8121021604a47c282e98a865c1a094c4390dde0cdc417830f062610ac1cd8129111622e41744061866e01847b64757919e44bc12dc25b2e251cce1a68bef119903c619b8fdd01be03c2352c5a5274103c60788017066e19cc9c186a51ede60cc7b346a5802e19cc9c183371f0a10e400b93890a824edc2988673270615cc027833700661ccc00b8337292e56ac33c82750d49) (ReplayFast.packedGroup 6 0x63c44be40dd8172134425081fd01be005c06e81570666063e0ce813f031d055e0ab8332831f013c2a3927508b218ec69d8ac117d631c20abc33702ae037c06980b921021fcc930415783aa037606e815706de02e4030833301a625f4a4b80792c3235420abc0170ce64e640ab80d304be214a0abc061017200c402c84a1002e013c04784d1090a56944be84fb2d2609d448989150546094443382151055037619b80d300c202e401880590942005c04784d12b4a25f427d969304ea244c4888915054623e443394c500ee152c06e815700f20ccc0c7961901be034c05c87f32101063e3d9926082af05b41b590f881bb12149bd939930d2435c10a80dc825f1ae4164883481a702e425084d103fa04bc03080b901a644343ab818102ee05ac199801705d202e43ab816d051204be03080b90942034c3ab817702fa05b4097808f203e423c86789470d5a442486540d3831e034c182806102ae06040be816d025e0ccc12f801709e60dbc9db9389159e15b42ba97a286df02e4a4d9100866f0184c5980b8825f02e4097825986de222a097c061017204bc8868757030205dc0be816b0666005c12c82e9002e04bc05c8061221a1d5c0bb833302fa08d412c42e9a0aa38b433f911c8513018405c80310942005c26884fb2d26245415197f084b3430480f81f1211d04be05c84a109a204bc0fec36f04b213ea097c12f031f018419980172fc6055c0c082352435055e3ab80b8825f034c05c8061066616a400b937b0eae1d040be8177143a072c84c40d380c202e4018897d02fa60c486040b9893e097c05c80d32cba3cd2069c979002e07f4565818f02ae02e405680611532017c12f8913122221b496988f92886553c0dc854b01a622dc2a38a67142e19b47788d3f14b24e6c9dd812f1e61034ea2d95c506665e3c7788d3f29aa5ad41e080d32f5907f64bc818f002e018412f891310da07f445b86a5066608d609f82e8831f005c0ab937b0ffd055e12f818f12f2097c79380b9122223e43ce867925a6510c0dc8b5f05b6244c46782350d8a055c02f825f00c213442798db1055e00dc76d8a67142e197477886cd27361aaca5e8f30846b25e40ab801704be08d49f58f32846b244c436815704be018400b8235066622f4b0c8ef2846b3ccc33986b90871055e12f8157031f3c9c05c805f04be08d479a415792f2055c05c801704be01842688913122221b49698b5f288606e4144818f117e1eda0c7cf2f1e4e0b6c3a28d3d02ee063c7784289922621b412f8f2f04be0184a638eda83ab5f8c00b4157aa3602e419b825f00c2244c488886d25a623e45af94430f3a0b6c0dc86790666055c3fb88bd28b623240ea91df20660e9a0eacedf03023b920abc91125a602e40ea83cd288606e45af82db01be1bbc12f8061002e063c9c186731eba055c77e418f831e4c74b38851b2a4e15fa0eac91310da097c03081d503fb531c79741d584be228c00b40b984be3b0c4bc81d505121e1c182825f00c213cc489886d066602e4bc780a128b622ec4db81fd159e544477840b984be07543c38289096e244c436833308d64d4c48c896b00c217b4ae28ef10172325c79a45ed802e013c25b87870576120c0ea82890d8a097c030808f09e6121477596c12c6a162c5d88726896f097c76198270f0e005c0ea8289009e097c030886d0666298401184b72f1e0284a2d970b117512de18282f3066602f405c886d02d60aec25b945f2b8a34d225bc4ef012e12dc76d41d592f20a243c3825f00c2005c242891310da22940ea8d2d1d9a3b44a6386ad1bd63aec4e88ebd1d8e02642f641d58ef22294489886d0512097c03081d50d4b5e3c45f80a08cff4e8435294030a3615fe33a938283ab0ccc3c3846b002e0aec4368061298e025c14486c504be13cc2bf819b2d4e5e9c3d381d5079634fc2f641d585de0754196820f10821c9a2bfc25f090a3bac6f5857f0cfe3b54773816d128d229612f8ec30f0e244c472801710da0c140b5825f00c20cdc1998a1d114a072c15188c90141239600b878705760c140b5825f0666229605e8d3f28bd0a2612f801705124e6479945f18c723782144c787114a097c43682891e6517b6067830502d6013c15d835d0be25cbc33694b885130c140b58017009e097c279937b057e0a247778ecd2fde120c33e9635024e52445be87211eb50a2600b937b0ce64edc182825f00c213cca63828904be01842798acf2706060433f8eea85130c140b585ed0ce6599415f937b27124edc182816b009e4e0c2418eeb1a62049c2ba82892fde11acaba4787aad21e1a452c9132a3513e633984f89147228c7744787802e013c12f806109a222943c387b702da54dca2d88bb066622fc565854714ce2b1c54a863b027e19b469d8a5891933bc40bb8c40917f3ca40c08f2e9177097c030969b1de63b7c0c096191dc91ede3a2935b01411e1e452825f00c2005c45f88c928b622dc1ae833330b21e1c76681770f6d1e1e00b825f06ba0cccc2c80610f0e19e469f8f2f1a7a22ec0bb8ef09193097c03088c1855e3c9a45fc8a504be018426887451e4d22f605087f78fee3c9a452c25f114a3cca45dd3a10be2131c45cc66d2dc1229612f8061114a005a45bc25f1db5229645194c727323cba2f6cd2d1d9e17b475d48a38ce64e0c76d488b84b262d2417c28928bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc23098012a2a31643d594472862169a19fc2210d8a018435c80172fc63914339812f106a1b9490a82a30f6a0cfc8768f5102f64dfa19fc017242a4e24293830503024e7445e8ecb10e2118497f93c884430cfc00b90590946005c110811122f10dbe24e93b6867f1b14030833f05d21b1403097e306d5075627780970ce61ae437594bb271214c4027936f03aa36da1b5c017218e3cb49168a0d298d055e5948b2f0d1a1a6c5958b030f0609ac67783a102ad0cfe00b833f069f044482c433f94921b7c2568e450d8a018400b833f209a0a9c592433f9c8a005c19b84ef14921b7c9b284ad00fe0cfc71e814a867f026c4b78bc285d3005c1748017066f0a9c8e342e9a73a3cb212fc12f26c24e2211dc25f04fa3a9a0c6c74f099901f603e88ad193902e6c53870a80c3018482f80b9012a1ae4030818d09ce1c54266903731ea630c52382e918ba03344cc41598a9e1ff44308158842b52ec6e587ea831b005c82c41598ab6371a05cc0611ed9029604c94310999018603080b927fa029205cc0610172029438e8086817301840528fdd01720564c7a95c705363c3c25196132a3e0a048ed4159a6464a8c27795c1235e356caec87f1237a486c49c85d48173621405c84af1d3902e69f095a100c62b4404b95c70362056411d97c4814b005c918406180c202e405285e5042a0b1412c40a5a7fa02920b1cf17240502960b181a508c24cc419b86b909de005c90a9365053608b49c1833f0e26232c62c8449014a1b8c0c686e3034a13bc35c8c590892005c90a8b1916160f54584418d874a0bd2052c7fd0f561c4c0d28045014a54bc5fc818d106220cc41685a717f614e428f83cf17ee4d7c1d48582867f485435c84ef08fe0a245fd86df0dc603346198b11067d0a261449214867f118435c84ef012e54541748c5916a62662068c0d1285d0cde054816285135bdc8c34163a7fa09620b0c25304d6315205cc0b91d3e179412c40b980c2058c05c84a925b502e600b8289017205820e8c66f0dc60d9c17a416182c211840e8829b002e0bde1168b1485eb0bd458c42e9aab61b943b681fda9761faa0b0c46103a20a6c00b92150d721c4c99186e10dbe556c99385730a820d9c0b08c7f16aa5eecc7e934705d21efc7ac416188fe0a6c00b921503fa0ba417b816103610bde23f8017242a459c8538349183e2eac1f68c2482c30584bdd82f5960e0f6c58441fd9e763b8c78d8f59069209f422b8c1e81730b2c05c81fc85131ae42778097002e0b34b7382892a2a1b9ca588c59019a52ec4068e3916a50a2603f82cd2b4207f414d80492ffe63d4b738461012e005c11082e909462ff414486dd0822556c6b18bfb0ae63004604882723550a26b378c0b090e2ffc1448c010b5a48b2144c6b90c9215e45a985f71812311474a4221802e3cb20e8c4ef012e018c51c8a0b007a4f8417a815d03624f540e88221005a148c06c422d85d23cb20b1c06104b2271c19b92f1059e1c54083871509de1ae4a8a94e5138e0cdc37292f1082a106411684031f02058c3838679151a4fc475280590066128c12f930910c623e424c84d91fb508b614d822d0946097c2548bac845b08b475341638fb613bc04b94bb0d721c54230816305ee0e04403828907f50bde35c96590bee2af20b1d3f1101a077c17b802302c50cde27786b90e2a545423089c7012e3174066836b066e06dc53b82cf17890cde38a86b918ba0cdc37187ab067e06bc1e5834e86d7191cc618998869f356c4cc8b53067a0dc4240841e867f1eac9f88d5b10190cdea5887db2cb22d4c9f8833d067e0dc40d7848108350a263a78686842b005c10a828886570a948e342e9850a0a048ea425f850a326212cc0171fad0186151801700c20964144825f27223db2144c06d264603cc179811920061c7405e96568233601c08c87830b45096600b937b04b208569bd9323042909664b18f78842b0bcc27790031b12362c38e832a80c3018410a825884bf4c8c7bc425985464c8c7b6421585464c8c1c182a3042a4c8c0b584610d7213bc04b80171fca35d438a92f118ba03345a98d5b1331085615180172646085210ec017238d085635c84ef012e0a8c7eb871525e25454a588c5d019a3f0c1528fd31ade2d4cb2c40dd812a2d4c52440618546005c030821520b203749998f78842b0a8c277821501ba57048bf4215854601bc00b8fd7246207f605584ef012e013cc15867327121ae43538835099a58b428d871329761fac286834f049e09542d3821d1b8a0de414f41d599de0e8410f865b0d02055e65e8254819b0e0446983fa80c30a8c00b806120b2033406e8ece819b2ef4ad08f7880c30a8c0309333019a3ad406ec67325e10336a728bbd1b1502e67229323200501861518f2d2b423f5a00bc0610172518c00b80cd09e6097c4db80610172037488682b7159e06a414440d3856e485a066c0610172518c00b80dd01a602e403082b7242e25f40b68288802f02e412c8157002e02e43d98060802f005c05c949b219d005e0668333002e018405c80dd221a05ac01884a109a2525cb4986790546407c6da882e819b055c03080b906660754066897c83ab018405c80dd221a43020abc0b904b2055c00b80610172034c06e81d5221a05aca4d94630546525c33c923b20b6390441741d5ae4e518a0abc0b900c2) (ReplayFast.packedGroup 6 0x48540b487171fae05d41b581ad13250daea568097002e48540ba97ab0696028c435834720b10d2e01c803721710d1e26e90dc867b005c90a82e9146e3f5c0b4830502d6005cbd5833d03da416219ec017067a46920f6c71705e613bca278461012e1ae40f681290dca29d42e1844f0922006456b42e982d20cfc8b7801720b2005c7eb80172f560ba219fc717012e0bcc2779807017a4fd4a2788d3025255f219ecd33131e000c9c54169867a02a40b4425982f23e820b4c16904b10cf6030801702d20cf412c90591c7238f43ca433d82d20cf4c4080172c323eda19ec0170d722abc14d822d067a265ca56433d802e2abc116829b015a0cf40f58af70eee0d1a19ec017245e2abc0b4863b002e03e419e833f01563f143719314867f005c7e58eaf1f424fa443b8a24867b05b40d08eaf1f421d447c642e9a45e44849ec90c6850f00dcbaf4217a22a4e6c8f8416982d22abc0304169842e005c8c38061002e085c9cc91d502d22194436939923aa3cec31d80f90a76586486a972b00f248541588656842f0a1c00b8f09050e085c153822300c209ec14d8b0300b2005c29d82e9094609cc432886d0cae5ab43f2963f00f2429a174c53b136e3e8c24e865d0dc609cc432886d115a195c002816d068a3f142bd984e850f085c15380390446018400b82871a96353c31d8ddb0a7658647ac972b045a03e4779921501464c2c6d5428780b2085c15380390446018400b863b053603e429d96192e564854143849d31762194436865730c605ec84a4287802e485429d827b0072088c244866f06ce128c4f38c2110ca0d2443698632129085e00b8f2d042e018400b939922cd08766df8dbd0ea9085e0188061002e18ec29d93892c325cac88a9215030b279c50c986281f318ec29f8a3530b204fc27a8d3b0f9a0cf42cb92c480fb067c90a4061867e01f400b806100be05ac10e8217050e5f8c07c81850e2e0b7c174803900be005cbf2834b1b4644821a5cf53229a0a04ba742e99e3644548f881a58062368a0c2d7e31e7608b489697e52e9d05a600b93e91e7503e6bf1938302d60d2c11081850e2e1ae400b97e5034a21ac43182e9019e013478d8e1b006227dc9f39431013a0a8c090816903022dcc07c83ff24290d2ebf1938302d6137400b8e591e7608b4a1897e5006250449fb8c76868f005c8d242dfa7061ae4275951518b2200c299942e850f4d9410ec217002e018403e82df26f608741a3834b298e21ac1b584eb050d0dae38b86b9002e4f0c2518f2c869742e477190950502128cba74347843a01f4030821705be4dec9f88347050f531c4378867002e0d2c17494c710ea031c43580912c3e00dc26e805f02fa4fcc0e0858d25a62d7c21b886f10ce121419d80171e363864251930926c62a8c14382790cf624dca7788a70ebe1e5c4a6434b802e3d4c9f491f0843b01f4030821705be4dec38b809b02d6017c26e86b9002e088410e834b006e05f4a6393f310d606e49698b5f05b6458c90a81b513260dac91794c710e24bfc01b84dd00be05f49f981b9002e620cbd091e122a50dae35c97250a9e2d4c6409615133d0d2e02f80172172425401c98651b4621ac87784eb2786127408f421d80fa018410b82df0442005c38b8347298e21ac9698b5f05b6458c90a887125fe21bc520803709ba017c0be93f303724fc4021922f2f420d2c1a4821d093a26c4245865d0a4e5b0c11b421d80fa018410b82df0e2e0884a63886b25a62d7c16d916326f608721a5d37b002e47848fb4347802e431a110c01722f1085e00b821727223f5a10ec4ad2b2e4ada0d2d2d32786510c2608e4280c31b140308017068e485410e937b034a0d2c00b904d04423b2a1a5c21d0e2e1b140308017068e48540c0807d02d61ae408c84610546162c050887125fe07b437287b50b76149c248801914c10ba69f48f2c83db1c5c27782f3289e1ae4a8a8461300e025c5a980a5019a0d344698999070e0dd484881ec834b069410ec017068e4854362806100fa087486a93652fc63cec8ea822185621b0a0fec6b90d4e1b9c375871303f9087603e801720ce11842c586c500c20d1c90a8181298e21bc438886725fe087479d93e923aa19cc9c485270b761ed43df951d2421087603e801720ce11842c586c500c2087411092110e260ba21a3c07d02d6005c10b82c30232416216fc017240d088630b918727aa496210ec04329de149c5564219924a161210bc01700fa481a0d2c01701e6416206ec26b1b9101f600b922d042e02541b5822100be005c03e81a526ca608c2a19383093a39fc8e380dd10f6219c97d8f2c81bb005c71c8e3d1e5a44845a98a25245d01f610b804906d60884182801701ba08b410e963b242a005c8638f2d00fa21949f440dd802e03746d6917881bb005c71e8e3901ba0e0a10bc22104b20dac377805f09ba02443628017090a0cdc9ce8f2d1c6e38f471d8e39238e010c2568a4926ca09f401c93db0916197433490c710e621ac437852725924dbc0be88b325a62904008879327e62d7c07582df021200141a3834b2592086410b8513114e22ac2c7894c86d702a41b54383802e431c8909883245d0dae12c97e31c8a0daa19fc01724590ba602184ad1492122c298838284430cfc11086c505d20182110c221002e010c2568a49091614c482c83838d72)) (q (ReplayFast.packedGroup 6 0x4e635c809509d613346408717058a545419f412981ee0184094410f821e5272094d22320ae17dc91240f780c2008479582f50232118407b93f10792018474f826f00420a6c902813904f64cc4b33932328f22c2416d81d100a204a41869327118e127443398ba85eb046402480f70d8a037c74f809500420184730920316a62a4c13d955b053615cc1999667162a2d54c7e40f78042018479581190042018427a846124263a7c277920504f60f2404a829b06664cc4951932316120744094955b1616146c07b85a729760bd227accaf023111f635c87131196298a1ffc1d9100e182a19fc3ff0dce2a6cb51411982320886030922083db2c7c59083cf164504a61e783d5160e393458c411980c20cfc7e480211e32385408c86c501be12940f691d32b52412c04b84610442387c2cc859723ce50bc2698129270647b423e90b683db12947e480310d8a037c39f803b03da5d4c825433f80420cfc2a7447d8c3211f219fc4f5094a0464030865b09a60cfc2f68461059e584483245ed8d8a037c32382cf0546156c72a87e504350cfe26980350e7e00ec4fb894310de18644338333067e0a042f695130cba04a483b465b82320084030865b053619ec14089971c3e41c4ad492508cf71b1406f8061012e11841108e1f0b1616642cb91431cda4944a1793db13ba4ec49c1886b05b6014487292cf273e2b5a32dc03502321b1406f80610e7e00ec4fb886f10ce07b4140951320ad07b604b8e1f03d9191e01a96928bdb4eb49d744ff92222204ad64119823201848e244c592522f4a25bc1770b22252a1b5c17f2f410b7e2c881790705046608c806124450b3e252889a8233131427a802105be046425b84ef0d8a037c03084a5050213fc30d8333059e0a9c4ee889b275e0b6c2598051274e5c6c56b9143037205dc4a542cf89de025c35c8e5524a24844266836b059e1f4a27fc4ff27b6144e4948d9489ff1294030925127e244ac5e9886d122613fa262c4f500420b7c08c84b700c218542698039094a144c4a144b780c23ce49ed886d1226351c04b86c501be277416d9587096e3d247a78b532e1a0ccc24e938f2e3504662a784a505021b1406f8119054613149d745d58302436a2a7c0611e5513160288a6085bf008403082df0baa13147a395a920dd13160308021098a17b4ad4907127b621b448989dd094a5c3416d854f20ed17b6c6493da898b3b2470e8f4f096f4f6c43689132b0e3d24c24854e85bf00840308647004201842ea85ed0cb600e403084c5094a0a0416f90652e9e44aa16fc281094a018436280df0e2e12dc838902d05be2f4c0bb859110da252c48981b92e1a41dc33d8332896f0a0425284b72821131603086c501be3d2477a8ec91e721644c3284d70e2e21b416f89131dc2131419981b90cf6591c7a7467b8c5e1ae423b8b39036a083a32dc0610c8e01842c6865b2fca12947708ef52efe3b2232dc039293a244c48a886d10ce61947789855205917b62f6806127e23d24b0890708bdb01842f686479e8e584483745f780a6168a2f6c0610bda129479545ed80c2527448a88671e56613482b45d59ee6584475645a3b0961294434458f82ee4482010c061238a00842c780f310a9163e03080211faa018c277931b05b6277407992048b0b2abc7fa43c180164fca178caaf24450086030922100420cca158c5131fa909be8e29213054a481201dd1c505623f52010c26f0042051c01e930705464f840b68db330ce2a746d694e300c255e452498dd272a149c32e86df04ea1d2c03383c1244200ec8f282f123cd00ee9118585242600ec1a480051162221c97f80ed18d603148a4458585e24392137c021028e538c322826f0aff051c256842731ba4e540338065053215641d9455b9fde474c15591dc8a470b3c37644b782ee447a010caaf00410ac6158921285e318542c68a232b0d0086030922100c2488c36280df05e2010c35c84b709d6051c2568a490c5e122c3348733181e4dbc549880300421c443a588cc896f1b1406f806105e2010c21c852309ea12b4524842726ca122c32e942f0a4e14e425b93db10da244cb23855b0f9e561c947871308de1914738455ba7b621b448988731166561c87288d1243114e6928983f21a5148e6bd8e151caa366c7368039054e18544f74513854e481227ac0611fa912de85b983f23cd0bc613f806105e112060da80f513250bc671a82f08873134c26b9070884f010c25683698a62122a1a1c34302d109be31a84eb0d721c4cc2187fd06d209bcc4582f8821f244c497810e82b313ac35c87130c6a056220fc58d02fe1da21ffc6b909d61f4c26643fba94a5a921e5c1bf26510f0627586b90e160b9c469961681ab2aa406a802c875300ec0be823685e3010c38b84ad31ba292409a848b069a19a4178936e874f0d9c3ba866f133d08de1a48c7b046e36a443742f185e2109a0b4c18b02d10e9601d834911a25efc07643838f7e2764a4a436b8e261f6c3f1434784c20a6219ec17911250ba6a5d8a528443166c23041698b364c62030c16905d201849ee822085d305a49bd81690e2e1ae417488f500c10ba603082212c32018419e9103002e485419e8fa1222a0ac401c81690e2e1ae41749461205e0d1c43580a300f2592484a433d80c20cf41b581690e2e0c140b582de86d71ae419e94ad002e) (q (ReplayFast.packedGroup 6 0x20e206ec02127320184010937b0ce600a436281ef038e03743708a49022b19cc02797e31336093c12a83ad03a233bc1d0940881bb4dec12f812f0e921e8465686870f650206370824f0816196a014c0210152055c3b486c500c207bc0e380210052025c6468e1f04be1b8452480971c3e00849db849d27e24dec362806103de049c0ea97151a8e39547348d7b1ba206e414284b6805300849cc86b900424dec0ab84eb13be01849c493b70ae61da436281ef038e0ba43708081005248aa040c021276e1b1403081ef038e1da40ab937b009e13ac9f882e90dc2094408a80810d72277c0fe918504a6037450982a083fb635c1044029809e07f4014861d04aa200c28641fd809e13ac7a181fc822b00849c493b70ae61b1403081ef038e1db49bd81570ed21ae43cb812701c60454a558d1f0dfa5b82174d37b0d72097c3a487a115aa0be2149c2c905d1037635c84eb099a167411493f10dc21f847a187552dc22d5406e8a8d15ce2bb41848ae884a71d042e2425189d61ae412782510ede277c014821f04523a620e8c37907120a7a0abc021015200849cc8021276e12749c486c500c207bc0e381570f22074415182c90dc24d843d086810ecd0746010937b02ae1da4362806103de071c0e88e4509de00849bd86c500c207bc0e386b907420754a5783790e89074652493890a4e1e44bf183a10a72049ca57811525023d3c83b95a91ff9055e3b486c500c207bc0e380210d720a4c370824f30d209ac0e880a902ad0886110922083a31f343f28a6708560de459f415780421b1403081ef038e0a4c3708769049e24940ab8649077e07420abc0210d8a01840f781c705261b843b4804f14f2093c4928253082e1d04524804f02ad105e03080210d8a07bc0e382930dc21da41278417276e4e240939716887f0104492810527f20edc04142938ed200849c493b70ae6112a129c0210e2e0afc19840d581aa19c2110c61b0c324a0a0f7c0df1cc5071e01086b9052613ac0f782210e261ff421f8c592a3a071c12982f912e618b423e422184421da452445df9fda44d40bb926a84a71c5c15f86ec844300840f782930d7231e41108c8d0ed21bac164932d08fe075c31797152712013cbf1936f186a087c1294221804231e414993f106de07bc27580610d721da4b1686eb059211fc31785df27325f8c11081b501ea2fb22efccad0a2220dc1d8873b2dfe50522a7c1d72271088694090771ffa088426b85de87930ccc8cb41ef8526008435c86c50ef24e2433993992fc64fc437585732c5a0b2424081b501ea52ac1e481ee8527153c38986b90ed21b9206ac041052608f406a96c88fd7051c2c3454f8ed229242a746c79fc61b1c92747e380822a023e9c7d31fea3e2c0b98f9e8fa701e48624539a49a3f8c29c924e8e83484c3a092048f6732dc384474185563f52380cffd182a1d9a290c5210239153e010939900421ae43b4962d27125f8c37286eb059212042a787810dfa1c0453a96e1100a4dba2a7c0210d721da4b16875f0dd60b2415181270f260dbc03087d3265a1d9c2a78b830e820a143d947d380420dbc03085f70ecd1ede108821302ba06d23d9cf5b1e891e5e9408ffd1e9e4844ad490768f2b2d5461b4767a5024a247fe928f0ece487a3c9c0210ef21e1e2b993888ef34edc01047678302134c3b347698ce600823afd37b00411c36288875e823b04742ac46a5887e0be2234c1f30421107630b922c877f1c343b4877923490d563e783bf08390516149835508d205141dc43c79a1e1a946884115878e5e2408a882717351de630b91a28ed35a3c30c91ac8ebf5774198474b9f423ffc7c693d71ee9108e4928423049d1d161d08cef053e4aec13187108e831d0430b861b24b11d0692f861924ad0c1e58a8b2d060e2cf239fcb93172e20545ca47279a26344440c8cde87f711ac1fd470d9c7e48d2373c0e329751a9e5b18f9d17290c361d083ad06191a9640a8d128d031a045b143e387c62d2a34dc2f524291a065c9881d172d19ee5ca8b9310462d8a240c0990901196e37082e9049d113e90182851e0907b622781ec8a3f147c28d85828c8f2f5c5e58bd107aa2f322fbcb6917322d9c5b245ed84166224109454f96322c6c58b41ef95d62bcc57a81ef15d913d660a8fe0889f113c1eb9550889f2d0c1f18b5087b70f6c6658cd887b7113c1f383db19a5113e65f83d51989112e6c88b1485f3218417c870c87bf2d145ad83d507ce2d0a1e8d789172d096612c9214861b33bc186829e867f113c225870c8443088490f430da576354a110c30d0442403a186c18102ea456217ac2f51ffe05fc7c642f5830205ec8764259af0209647ff42c58ffa18d4426426f9a26343c40e8cde844305e47d541d196f62c3c34d8b808233046464283df198e0f5c66a415989a633d209cca430dd9046622883d119090086010822081ef014c270951310ee02ca010c061238a00840308f2b0042046407b813905360a0446e931482734f7419940f780c203dc8e241298f620f1207bc11901ee01246d9833281ef03dc03080211e5503de030922302321b1406f812902720184137811900c203dc09493f1012a320436280df0272012401a81d10d7213ac266859d1b364194549942f04f60a9425289f32706556c83b8159256909be01a880b24090746835880b2405) (ReplayFast.packedGroup 6 0x4e44409842f043e1ed404180e305ce0e5c0b6969f02ce4e1c09c94bb003a4d8424841678c324e4410f88130106093c3da866f03da2a6c0ff84c10f4e059a173c0171ff5059e1cb816d02ce5a7a0ffc81303fe1c34340424f9a5e323a10fc6ed0ce634bc59640d590260084161842f0c321b1406f80d50fca23d4b4a83592d4619bc29d873f0efe15942bc93cd0a4a007424540d585ce008406a8813058610bcb2a40e79026093c10f40d589a61864010801727223fec01086c501be005c40980d50f9e039c06883a12b124a1a1d0c02121d10e5e26983972cd10d8e1b183a11b2e4032068c04d0a86066c09f80fb1f4639cc06843a189a60d8c25b83979b2e00e48fd43938cde14421b1c36308723e521b1c079201a05cc7d443598fca0f1c3bf87e5058623d4b518f8886531ea440487ab09990c2e3248b7e860f005c7f142f79a2639f421882eb871205ba173c8130c920a4e30c8b7e84df005c912424d896624da120d67f0b26452a110c0171e55087e2178ca4842b008491941f3802e48a20c1c2fd179105a6ac490b682a3005c8e940e78fca068c16196a3123d02063df808081c300840708e7d01aa010407381510e7e07cc288415185360bda073c0211cfa005c39f85110eba19bc244857904422dfa070c67b00420e2435340d5858611ac376842f0dd219bc99c86bd072624941b983fa81074e2441a87a326c10106054847d02d20104137802105d610c41738083027603543e687e50fbe067493a80e10eaa19c410f93cb153e17249a88b4d0bd9038623d868081ab05a404182eb05ce09bc0108431060e0ff433985d301c2294c3d280d50482136c59680170e8103862e982e70042039c07184f101c1039e0108431054103860f6813b00825e6407086db042a1332070c13b145a52e42b689f881070384175808302d20b9c0108431060e266c1fe85a9054217242e681ff15e22e4c5a58b57170e2ddc6cc8b010eb20e5c0a880e70305038617580830fbe1f940b482e704de008417e84310dc619ac19483630d0a1a044cd80e0840f081c5e28c7507b231f2103c20707de0f74660420797aa0f5c5e740e1965a2e5c59e8b4b171a2d5c37983d72439020e0b482eb010603540108adb02d20bac1738b93171a1a345c340d58042038c27887e30526102a041c083060e091c175816905ce0084071814709e207b4a5d83cd0822117c06a878517262d2c5718b7915e2042c070408380420bac371816905ce01042188307133609340128083040e0a82183c2eb02d20b9c01084310d010b9e1738791087d0b9e02086e32bba04144928480849f328440e8c8283db52ec54d416984de0bac20b87e502d2067431d9859027e0d642f6416985d6105c3f2826f00420bf421881ed0dc605a4908921f08960c2c20383a112a22f020b4c02108620b9c3f286810f22041449282e506ee0dcc1db863b02d211a20f6c7e503da13d459641ed8fbe1f940f684230d02266c996824e83db1f9419482e70d021e44492830703da480a20bc26f00420bac21885370592105a225c83f265a112a29bc26f00420bf4175843127120c3409388350542484418381d126e114860c4816686871d2c800426fa73209ba173c83f05cd0ca63f287cd26960d0c4a8426f857e0084175843127120c3409388350f461aec9b0846b04de48d401082eb08624edc9c4830d024e19cc15f88350f461aec9b0846b2b1609bc1948275002e12747a78ffd20ee00c4ad64329857e0084194426f84de4dbc11080171c790f8e59683e316c5136e150820503fe059c12c8af086530ca43458c54896f13f4489892f096e40347ca90131f5205cc50344b7acd201e421cd0fb02ee426a185cb1516c60c2c59e42eb88720bac010867327120c3429a8acb0dda1b949e682bf0f5211ec99c8e5088fb48ac00b923486870e141a144398152008421c8e7d05d611f420bc30d276e127409382a1082d120653f967288fb0afc5dd443981520bac0108bbb057e0c3433993b70dca12743d49339082f48443808017255250ec83f440b80824fe49bc412982524d1404c84cc87cf0c245ca4389901e20241b9873907250c363c393b686132d8c1f38b4a85d70b245dd42e98c5a5b7a129c55504a50b9e31d82a196fe2e4c40d8b96853b1304300426b89d60b9a12fc7212579095626d82ea84a713b42a74251803a1482078c59f01e104be1be812e8413442c9e941fd8e365d320fdc4d1087107ce2568d8c838b19ac0e241d58d8a21120e3c021297904ae1ca812a82af024414e412f870e2aea08ac18131d103769419141131e41ba030d32503e500a62ef818101b90086362806103de008435c81c700521c4c3af81151066013c339812f09de1c1c72297e304d60c34b87412f804219cc52481150d8a01840f781c7005200843af88330e2619cc41f844b075a33bc1d081fb25761c2208ac7691492045208bc6990b0e254c08b864a822b1b1403081ef038e00a4389875f022a04bc0e880210d721da4c5687c70fb61f649c493b72fc61204093936f0aea2134b708705099a1edc0db8a7715e104be1d08cef105a0ed44ce92bb04c61c2208ac79300521c4c3b4844a81bb05e47cf4081830224da014c0290d8a01840f781c700421ae49bd9389009e19cc06e809709de1184a5d85c304be4d8404086e10816045412a853704d6)))) (q (q (ReplayFast.packedGroup 6 0x2ad455c89131b2e1adc43686c90f8602847f6420189a6005c0b0801709a6185467984a51d5a562477040d989a6005c06c81619e8e3fd409ec2af3041036600b86151faa04f479540b9915e234203ed23104ce02e48bc82bf058e01f490a80d9034202ac98a865d0cda092c12282f7050a3d646a78d4b0f91036605c8f2d22f2099c15f807d058e485406c8199270602ac32e824b048a0a149168bb718461f0c1f296bc81b3099c8bc82bf0172085491a80d9218e0b1c90a807d006648b42c687c302fe307424e816110ca233c897831f2e2505861428a8f2a2641b206cc07d2c5e488499192a3058e088c14284a3052619141128475040207dc06c824b048a121c6218ba117e632c461140d9812a013caad85310ae630d40b08cef053e03641304225a64608941b18b14844b013c2b98225109a1e8404142f798462edc1f283f32d790afe15f80b91e590afe7eb96212441099e05c822d053645e415f807d04ce16a40d0960f262a14ec31d8fc5093a197462183970f6a1884b5e86d3128a256c4bd891d073a1aa2133c07d246a488414d822d180e0b443228397053608b460383cd033e11bc5db8c2f245a099c2d88c4318ca100c20a8c29184610a41c8845b11e625ec447878918c615cc2bb855f05262e8462384a307850afe05c822d05360b9c15f42678b5e16b45db841918c908f60c0930114f904b639e98ae8173010c8bc84ad155e051c05c8095254636b48889579264e53c40cf98dd003e14c432e8067242a04749cb85870c2619148fb929d180a454a08bc1cd077a148205cc4ad13620bac8bc8147022e19b439984ad06b214c402180b91912326c5198c31047a04746808c8a817345e408b8359042a0b540a38043095a19b4399865d155e0444293854305ee303c863812d01721aac4d48fd6817309140448067017104b627892351c7214c49b7846f0fae39c208bc21522f22abc1ac85270a860bdc2988147095a010c173812d05a6325464481170d3a1a3c6038c9b0766099a08bc55f0ab2019408b412d85ce0c2c1ac9179025a4b92185c2d3146504b63278653042a2abc293854305ee14c40a384ad008601bc08e87eb08ba0b4c6458c89174631d464d810b072a124c09684a71206224217bc6130c8a401c17b929c8173197405c90c7245a3f5c0be830a872f0a6c1168c4a872712b4993957926464a8c024809500c629549ca824525ce539c13080ef31c90d8e14d8a15177d0d6625684428663234c1a686d4861748cc356941912ae2584bf48ff30cfa2b34b0f407d85460ab403e80aa85ef58e487a423782f608da008c01125910bae1578fd684a300ac12842e785520abc7e542bf85a6301a149c799264d096e32e860e843f005c7a484a5043d093e0c0825a843f005c7fb985b23cd0856137922e827b144c09e4207916a00120ffd4f912a9059e35682e109c6295c60d86910ded04e607688890b7503864398871134e4bfcc5140d18fba2f72041c7ef26862b2200ec01d10260084068816701061fd4070843127322abc14d822d18cd03860108813049e07fc40487ab0bf5020e0b380211026034400e8e8d1d22497404191a9155e14ec7ab93892e560384142829b242a10c46338457103630bc41f8c628107008492e881301061f9490a845719be2abc7ab932d050a312a068c01d01a2008440984312caa0852068c30502d6008406887f502ce093c0ff8781027107fe4098d25104a208467481ff1a45059e06887f5003a008420e824e827314ec070d56d2d19034600e821480e747ac938834921d100760398293003a3d946b1401d8526008440980730862007406886490fca049c557847f05361a0458a892503da113c37183e281a300844098073086259540688293003a005c010812701c2156c17340d185260084409807308621ed400e86190fca1f3c0939655002e1b1406f802101a20d8c0c4813905362c545788d65268e3fac0be90d8827339cc06ac427285e2922039c0170042186406a87f500e6093a06ac61916fe0354409802101ce04ac39f40e78ade15e4b2940d58042186406a8b7f043e0a8c070c12702cd035630c88130042035402482cd1b6661dc21786ed0c921c9c1c983c681ab005c00e84d30042038427c8aaf01a9020e4098d11049e020c40a81ff1a1d038630c88130616005c00e84d30c321b1406f8813004203845bf81270222035692a8f4d1ff60b3c8f5401d803a186401080d50fea093c4098649155e049c0108b97101e39f4af8933a81ab007406a84d30c32204c01082eb052619242e085cd0b92049cc3e82bf05ee039cafc83fd1a5e081c09c8ff081cf008407342f7802e0a8c09c8ffa81cf34bc07342eb80420074269861910262dfc32482eb025618642698b7f0e7e0bae29d86c501be1dfc0f685790cd219bcb29848b14b200bc2ec801702da59a47fd41ff8eba1444337968c803b00743fa861903fd0afe3c8883f06621b8c0f6424f90260bda0ffc813004207fc2188b9683ff00845bf801700e7204c0398b97025739f433d4073871224942be856f0af207b42b28cd1174e341c68195dd1a16319c039812a83db15bc2bc84888107204c041401d803a0afc151939102cf134c30c802105ce04e600b84fd122621b404f803923d5020e1758726803b035430c8021003a4e6431d9391049d0076010861901aa) (q (ReplayFast.packedGroup 6 0x3521f5d1ef02ee445211bd235046e045402086350fb611bc62b884b0ff638e406a4237822a01049b2921500424f540218e45149212b432e848b0a4e0fac1a582ab014621ac96983ed1356413411b902287db0d2c870823723c50fae1a591f5046e43ca1e1d31709210e6e31a81cf028e5cf2188c25928fe1a6a0bac17502f60be68a9947f21e90b160e78189041d0a0e09d83c283770abc28b858f03071ff431a84dd07fa02840dc886b0efa25d208ac1bb022a2abc92b411583760454020862f028e4f542ee806f0506060c1e682fd246a48cc23782f885072abc7ff418383062abc94c418380824f5490a82830c5e051c2ee8183155e41e20c1c2ab030605b40508197832e21ca0c1c2e1058a05ec0c142c580de0fac0ba82c51356438489f86f124f10b1617082ab10f221f446789bb29ee0fb41884283955e4a6a0ddc115008218bc0a393d50bba01bc17e923503763f9492e8d2705060f3423782c4850748540c08282837701049ea9235022a18bc0a385dd00de06ec1e6846f05fa48cc17ccd27058b32d46548ba50c3e0e6c4a494bf10be4b0a0ddc11500823f5c90a93d52a8206040dd8287058a48ca141d25d24b6485414190d505d300dcac14283aa6e493424293d520ce51fc89685912fd2055a0ddc2ab27aa0ba415593d50bba3a2c9528e8f24fe41f4879947f01420be48a8887310d606f40dd859113764b4c11e8b5f0c3e0b744a288a908aa0a0c18943eb97ca10445cf42f9a4fe0ff483e42e981420b1643592d310e6269cb6e907b135649f208ac0410c5e4f5427589eb022a48d471c87fd245a5c7c1f582f8822b010431789eb09d64f5491a87fd022a11bc162878b1c720ba417c84cb07fe159c4d843e189ba3062174c4c705d229a208ac041246a145c20e80db0b5206d416a92150b5201041f092a7200e1fc408a43e185aa48542d4862f13d613ac9ea87fd083e1b0435f8043095a122c9b793431afe51ec1f0441f85f21a9419f885a883b4d948634411912a187a1f3c615083d0f761a4867d1999010603e804130ce02a49f0819f074e00f498383dd149215fc90f86e3040a0f9a1a1c5910b1a450a0f7c0392bb5037626b979c808301f40888e4501ba48447f080210082005c83b91ed31424a5206ec043095a122c293936502222abc0a380210d8a191460784f101ba07bc06f801702963fd429c8f731f163fdc7fd8f9f05c24f5a0f7d365155e00847ba8d7f1fca4014170814b0685037601084f1008612b42458527149219bc3349365084e391455786c503de037c00b814b0eaa4f3429c87d30f8e1ba415180a110d621b406e89132b0e4a3483898a123cd07be9b28aaf004213c40f78e25249a495c83390d524b2052cc41912c83df3914208905903de49ec8f8841b80be105e153827d016907be2088a490cba391401086c505c2105c1b8837b06fa07bc6a28301053219f413e89ac882f1044170802109e24d94722834b149219bc3348427155e052c3aa93cd0f8e1ba41518417013e21ac4ee92e12229105e93c90ed229601e43874411804213c49b28aaf20fa49fc94d92a121e63a34c41814b22a1010601092a91d2641fc02082e113ba47da205c0172455101eb3495890ba900a630a80292cd1100e83381bf22590ff6a2a80a087f7496c00b925280fb01f41f9d20707df005c90243e5a2220f721f1c34919f222721eec03d012a19140a398dd095a4e5400f8067272e03421ecc18915dd0d5e2379893039623a4031819b017a13bc169829926360d5cac8841b0f9657b21ebc01709a6493c52790d287ab066c1e3c13b0c8a12b42a189d5063209442c04011856a00441f443c38336084a1dec4d90c8a051c088906700be0f0c8ea823521aa05f4c41803727e60ef489643c380be529c01c886b1b464b4c8969443077b06e4b9e43b789822ec21d9c4a329890e8600b9203249e1b1c3e18d96840f081c369419792d6059a089c1970b36044a1cec2af28b50e5eaae886b2a210e4600b905686ff0b4c95c84208227285ca1b811328250d8e1bf837d2a150d6600b9222863f1fc45ca40d18b12161c28c811c80fb034403e8309802e489a17bc0ab28a2556a0b0d56512250346068807d122e01f4199807d042a034495f8333306a005c269816109fa244c46782c725464c8c5bf8d63040a197412586d30612484a15fd713063e4412149d3db10e622cc4d382af04fa27743328dcd06261b4c52d86a281a301f4068833284cf005c2c2420184fa1994c5540d1842a01f4068820101b1089600b90c48403005c15784d3022208045b084fd12b2244c4888001006e21b496980a102da089482590b72736150cb269112844b005c0a090c484032abc0b0c017027b185491140d9802e3f52068c07d066603447f080d100fa085479b84d30279034603e821501a20a6c322801701b214eca5b82d91f8e20ec60340d9802e134c06c849d09f6244c4368161055e4f6c4fb8f1882c30a6c7fa823b1201036606c8201055e013409f8543061616047cb825102c205c60cd89d681b30a6c11d8c3b189618542528eb081a3013c06c9619150a14ec0688bbf093a19740b89853031d05c6269801709f6244c48c886d119e22644dd82251d5a3e2c7f68f9f050a0ab42c981711bde0c4c1ea86d2844b0abc4fb8ef301410586269801702c2005c30a95870052) (ReplayFast.packedGroup 6 0x10410b846f0276066c16882d9245e18d410681b90282008417a907b20f24134817866504fa004217ac021013605440c19443319a0faa173c13b095a150c3cd910730f23a844cf878f1f06530438842d9873648ba168c00b0336010410b85dd078d03d63328004807f1a0c344864b09220e1c9a6400b8222002a016c77f1381007e077802c80172abc00f80410e56002c99186df1491002e005801f240e010439593652406010c2568e451492122c32e8527002e493c7f190d30752474a00fcaaf0016010410b80210086051c2568645007e0b4428b87fd09d6007c07a9111264e08941989879269211d43c789c10e2103d690180f5002e494c9278fe3225654dc2c882d8803f00fc256920324ae496c00f912d0f86164417382eba6460a8c60e42e7a4063f94a9b82d885a3010410b803f07ca0b449018fe524ae496c92c801f2a6e163416c403f8c8a00fa168c01724a60e84928423d93a212f411e42678a8e5cea00fc16d25460bd2005c041095a010c17382d1003e00847228a4909164ffc32e86df0a4e4c8c133831d002e3dcc7fd8fed1f163f24170817f054a09f41d2800b1185007e02082170c8a2abc256814700861cac00f809522224c9c1f28225264632044a087fd08ea2a2a00fc07f003d0b4617384ad0082485416880211c8a29249ff83a70dbe1a0c9918ff3200a3f2c2a28f8c85a30bac991911105a10bae7eb82e78082085c03f809b003d086600b821881a31854033d58921cd007e25681470c8a303c5578043258e04cc00f803f00ce01944e48995042606d40e781cd1af2034216cc0a110e24bfc43989a7226e0c4453e42b189a2546206ec4d301b9065e82c91c7314248ca04fc2af032e027a10cd06f002e4a1c10c91e4853327244244225810a022c0338298842f1cc4010872e82a30b9c15391f280b7016c826404182a20444722822502a2085c010804105622a74902920f20a6017c9049605093e0b62158caaf044a010410b82eb20ca474c7f1924f0072186c15889ee85d7005c11242d991fa2454aef4225a40e085e0888151042e00841124217869e02b40a8802105fa085a132c34b27b602748f7817d2171089600b82fd167a038482b4219854e617424e8088842f48cc1708b3c82a305441fd8aaf0082085c0a882250432010410b81510222005c7fc9073250a135c30d95891cd6439a10cc041042e054410c8225b1ea089210cc041042e054408880171ff241cc8f48e1d2509085e918815182a24444557821702a201040888219002e3f8c92790650c36135cac48e6b21a5086690382178432010410b87bb06b1085ec6e82190082204c5ca8791172a005c10b82af1fa9085e00b84ad0222051c10b862f03f6220c9114219808205442568e6b245a0bac7eb8219218d085e40985890a821f9c3d08c13081e0f420a8d2bf02a107566e78885097a276427b4151955e085c0ea8151042e075418381110082085c0ea82b50072005c8328e0b249d085e90381d5842e010408884ad155e099416c8f6b1f9a135c0ea888285b30aa40208265095a044410b8267002e220c26b8f7284cb2abc2568111042e01041578265002e479482584d71105099601c844704c3005c1784219822a423429388732b0a269c32e9312842f085c10c424f895a051c0218543033618444cf80fb068a19747088ea084332abc91642178082204c1738aaf0f76085c18587bb05ce204c10c824f21723f2ca2d811519b60d2c0be8873097a269c1888936849f093c332931312c221d41ce8fd6843312b40a380430a86066c07d80fd05f2094410c424f9f1a4f6c33293ef10e5085e16c8216844b204c3f8921b002e29945ca42178fe2328a08ac17d0f76423466d8871097a5dda02dc21700be478a020c041022a016c11298f526622a7404a9111028e18bcabc84ad31ba4e542988365264e303c13293970b0e093c36280df053250043019320849f487c3f88017251243ac8f695af25250896020805b0c6a444413092be81db0b8491d40e185c248a202dc1150816045402d86c501be01042568043091a19a42458635028e303c9b787fb0f8e211c425878f08ca3042044c2e127b64c44435827525a6022402892ee80b7016c1f7811480b70454184811501b204549b28041002e4f540378147155e016c83b906f2042093ca63906b01c221ac1cd846f20ea4b3c81696d5265227344df8a8280b7005c9158aaf002e488c26b82af00de093c112803702fa531cac4887310d621bc43889a7137625ac9678a4125fe0c4407580e1002e016c1cd8167228d03ae2c880c5265210242dd80eb01da0fc41ca88e3111e2482188c5270b5a2a9c4cf405b855e005c9388e5b00b653da070d4c702fa12b455782af062211bc74187b501c10c4628b81b501ea293201fc13b007e12b42a1879b1cce39ac9878d4301fd0be6317879b124a184211bc17707d2000c1e04115822a010411b92350c6a098601e9307015202540a38a49095a637498786e304c24e5c4dc8298846f045488892be82eb453c0b990f0822b481c0208175200e18d408a8d831afe08dc3ed846f07d908de90a8021200a391452493651fe63f2c1d3868307ba3e320bac115008208dc0b682f9130a165490a93d102e90be611b811500820c4494e817d02ee0be2188c31102da18d43ed846f18ae2d641f6c84b0ff6))) (q (ReplayFast.packedGroup 6 0x2f4c098d1132c2240b2068c0531b464512046c2b7047900a60468333005207ca044c1cb31ce11ac161978329b256ec193402982d65184014815b0112258c2528fdb143a072c30a949d1226244449780d10576178a068ca1d039602f4277945f01a235ec6b086ab2e650226279816b0052056c50e81cb03722984011946127ea02f42778021012e16a4098932331ea4a8c151816d03f207dc0d981bb02d248643e180890c36490a0b4c4f30c2a16340b487c3011104c67cc8fdb094a1854a4e8913125e22642da93291fa635cc7c28131220d06ee05e871b21225f544274169a43e2b3c3dd8c1c82b728740e58a6100d251849fa84f30042056c4b18ff91f4e362c80884d109424dccbd686150576424490d82df202d056e2528169143a518427784f30042025c2d4932331ea4cc4951921b02b606cc91f8a1d03ee07e40b684a509e6008426986150b1a0e0c1ed92472d9e42420d9d4bb0b9e065e9a4955a82d328740e581b914c2008ca3093f5017a0bcc27980211ff23e9c6c5901109a2630409b861508e205a480b871b0c8a1e3c9d5832d2f0e213a0b4d49505be244c90d8899220e4ca47c94029943a072c530806900a251849fa82f302d206cc014871b2122378cbd64029802e00c42528029251e065c8a14029802e00c404d85a909a6569c41480288367005c04d84f300425de44fb886d12261294a4e821e82d3005c50e81cb28c213cc010928b31964512046c391011a05a2058c4a50062135c30d970d290a58c427f408d802e129404686150b1a08bc7178182811b00c402984d7094a62d4a87891312222ebcad6886d25a609e45e980b1086e0424046416982d2036208bc1cf0b4258f4b8a80d78aa2035c33a82bb0b42045c2a9963c832f05dc30d87bb049a39ba0c1c03100a6135c25298b52b4e2ebc489891110da4b4ca638f6082d30ccc9c892a302da05a43ab922682d34a8c0b69323057a0a8c0249599266205a43ab8175ac2247120b4d01f208e199414090550f8605461a48206828b41d401090728283005c88f413b87a624544338b3a822309d4bad40d1a6e60bcca9240c7ac0651bcb454089894a075202dcdbb298d010626b9820805b246c1e940118f621332005c5a103650016008800b31ea03640024011955e0104008872b042e002c02d9365005a001400598f5008612b42458527002e14e2016caaf008200443958217001600b402dce450c6a1f6c237804300fe051c2568c0f01aa1fec424878f044900b69b2800500820044395890b1c8a044400b8043028e12b410c813b0c2a4a348f3808920e10046020800b042e004403f805b028201040058217002200b40638005002e0f5c928402d88de01fc3ee83b7296e2ec431f84c70b3203440318209005a4c6a068c5350c7e277c0a840c78222050400280110042010410b800b002e01fc322805b018e07ec88f8145250a03449454145802e0abc911926910da244cac392248283002c008819b028100460888169001663d40208217004200440a28005079a01bc158817524a6493c8e990d300720ad4a53817d2b1221cc435886f10e218544d392cf14824bfc92883110a2e03ac8954175802e00120b4c00b31ea010410b802100220514002801724a6474c15a94a710e622cc127401188de00420a2c005002e0084b948041042e002cc7a8043028a018c27782ed06ae0b4c98d8a110fa62b9c16d81f51476567a0a2c0410016085c0028021028a13ac3fe85170c6a005cc7a82e70fa609849138005002e0084b9480a110da244c43989a7008605a427e84b3096a07fa0b4c005002e0084b9480a110e24bfc4378a4110d64b3c43988571376269c25698790082002c10b84eb0c6a1ff41738517079a01bc1888169222642dc01b80ea82d3277414982db0cf2071a0a2c1fb002e0f5491282610c2a04ee00b8b6102d100460d187dd0c7e17d41338144800b488400598f51fae0444903804103060044020821700160014313922e8023010410b800b002205d4833912d155e495c09d872b24ba065c8ea8c031a4e4f5c86a4197802205d45579257225a05dc833805f080613646ab413b804204ea0bac04102ea060e3958e45032d05d6008800b0082085c23798f500fe008400281a30fba0edca5b8bb10c7e151c29a84c70b32277c0a281518cea28042158573145505161bf82d31092117421240118082085c005888d00223914395800524ae04ee09d925a80230044903413b877a002a008c00b0082085c4468197000b04440058041042e01fc0088005027648bc02dc6350086051c2568c0f143e0764c6b805a8277008404d8151245e04ec28b907921da01e40c1413b8042026c0a890590a2e00840c181bb02e90016008800b0082085c002813b20b248b48909883218d04ee005804100fe1914063c18908de010c0a384ad181e216c0e481cd2d92016ea81878f028900162ee802101360f340a8813b0482001483d90791b3a3684bb6904d205e408c33281ef18de29144bf887310ea10cc3cf83bb0d5e269c06388e30da61f0447640058bba09041a5809b02a21364047848500be0994439886b10ea269c4dd88b325a622ac19d805b2736510c5af827d2296453c6eb90950386070416e8313018e199435786b10da600143e0948a827719140c4846f10b606e4132886b25a6510c82c40118016) (q (ReplayFast.packedGroup 6 0x202cb0884fb0066244c91188cf07924714163921313224312016c029002e002436284f3050a12941998051058e02bc27d8913122a219c03d9331244613cc00480290d8a02bc00b905724264314b1782ad0f8600b4897803302fe447c30980e511cd0146014892b001100b6004802909fa244c49788cf057d002600b8f2b061200b448b8008805b002427980210052005c0168ffb27321294ad491eb028a0b3ca2593b1007f133ca0b402d801200a49cc81608013005c2798021245200fc054803f002e00b49118029050a005c8e28017006a489425283d30276168c4898911001a0024007805700aa22b4a0e8333002e38cc71798f502b6484a016c029002e0144087802d2095043e00b961120ad014600b91c507a62454433984b00a251e4199403f89e6008401f890b027a4edc24e93890a4e19cc00b80df2fc606547fa8d7b1fee3e2c9b8810f07ce1ed4af38fec832b4edc24e801709f6244c43690c5298e488a01fc13d276e4e2402784f3004200a400b80df032a4a1c7398ffb00625f8cad490e9024e15740a294c7012e13b4a35886f0452219c9b78a31038a014401f4195827a4edc24e9389009e13cc0108029002e037cbf181270aba06546bd8f8b050a0f4c01995ad122a3dcc433809709da51ac518822900a24dbc01f81c4832b135400b84fb1226244443692d3152249bc3e9946b20ad04f62798021032a242c09e802882b71854152815b13ea08c41818349085904f600b8fd5238a005c5b0813d2449065627980210052005c0ca91eb1ff64f6c43788672b522774c25814505b60144b8d8332805b00b493741958052058600b8fd5238a13541674153850a054a0adc9f12b01054e019875a81f70c141428ddc80c318ec0ce93530a7e04fcc3f804b063203ec10589fb0056110403040c184c60302098c59b032a50f48e085d68223005c8e240f98f0209a2014c02907dd03760d1964a805300a411040d3856e0a1a038c0c5037e054c49f897080831dac67087e880530104014891706b101060388041005205ac199801709e6008406e922280830364038802902d60ccc0698391002e13cc0108041244e586429d8021056e03e4bbc9225223e063c96690c481f3592c0d1921281a7416c2798021247200c402082a301a611ac08840dd94c2006405e853b0c76124446980dd098e1b0435f948d0ba2068ca0f876b051e1fa206ed3f5143a0bcc2778097099a2ac4388871b053901ce22895b680e300a40b580dd06b20364199801702624e6431d853b2c3203e4b95803b13ee21cc437886d1166219c520891307a647ac8748073309601e40384131802e13cca48890b2452586429d863b002e04c40c78a8502b6127435694a11c6a244c467949282635864c3f815b094a04c20adc017228a439cbfb95c48263005c66194a1216e058488940dd805203741ac839101b216543118a3f02da62dc54840dd805205ac1ac80d9002e056c82b801701ba05ac098928d0d5a087c19980171cda14ecb0c863b2286063ca4990e512c221d4ae241318666005c0b596190262451c51292cd10f243a4436818f294e47aa098c63b006213cc0988a85093a5d04adc82b708d62b3a098d619002e04c451292d3122262d20adc01720ae03641ac826f0666005cb0c815b2732063c8a292cd21cd056e00b815b2c2247a20add619002e03e409892cd02b50446252950f022256b20c1c6690cde14ec61394a9285d05e63bb960c82eb151c0c84169888a02c20acc04f18e219d42ae848c805300a41f741418ed63e8a094c179220500a6014822080b70cfc030402980b600a2008c7af002103460189582819f19bc06840b1878a1ebc094408994ee06dc57a4067819e05c202dc33300ce016c4b1816b01120504a4880b12b66472a0a0c05b030e019c99182c10546258c0b58089238a00d40ac8957223e199414080152da9016e0b5806700b60ccc0a08fd48163128405841598d5a13cc3668f232fe5031e23581cb2f06639c09b969900464b42044c4f301125fbc0ac9391292212840638615247d0566044805b09e65fbc0a0d49109423f6c058c615018d02260449391244d02267ea805b80b60ccca4880170162022430a922481131b1400b84d52b025624489886d13ee5de471a90c50cfe447a02dc33300b6005c04d83d3122621b454889f7298e060401d90db2fc6486a02dc05b0162050202dc46b002e072c0c49783041e048409f857100b64e24044813b1c29019e033801720ae005c06c896302e9019e0338333002e00c4ac1815920d629ac1e9904b122608d443694c72041056619980170062560c35684d52c2205640b48235094a0f4cad68baf12262464488886d12d64b4ca6397471b723d820b4c0171cbe396c0c14159802e383c709818280cf019c00b9227022f4e447ea40d1a79a0292033c333002e05ac03380d11b762f4c54894c72126060481090e521b618bcb088117216d016e00b805b21cd034600b804d027e150c7cb80d12fc602c409840d1802e4514058c4c507a5019e19980170062135430a80d100ce101c00b86ef058605a40279389276e19cc1b784830aba15ccbcf8159048643ac8108db9016105a600b83d3122621b4a63902102b7584485b4067802e135403340d1802e00c4026813f0a863e5c0ad97e301a241ca0adc01727fe1274a4e891310da) (ReplayFast.packedGroup 6 0x1aac9e140d7839e0c140b580d689ef0014183442f8f7624da109c42f04250b0e16194b089eb4624b10919889e7467498991a089b7341467f8695187d135e3dd8fc0834b014c0d244d58f761b2a269d723215a1d448da44d1a30a466c852828b27b1132e72784cc898b316406694ae896f0abc06f44b589d62a1a259cff716823ff2041d4bb010512c620589f6894f1b7c58144a592d207fa087c10f01162c4c2bb8693162d0d9e9e383670eea556a250c6751401028678780a11e0d127e1558656890f0ab44704483833e536a240d6dd0f8619620d9c095036505663c2815881f701bc07d4083809e020a1bac03913b5031ec2380c6803b177400e42538b3a094a128d8a5004104be1ba812e804f009c128447b8bca008223accf7004111a696d802088cb1c54010445f809e12c222ed4bb0fcd116e157836488a301e404e444f8b4a154206bc5a101ae58f204fd1af013e4622225c2a90ea5005613e84e301220aa433298b1000e0052223cf3d013e3d7221fcf4b1e9e10fc7a4444593965f32221c66f0a923e8a220ced91e3e3c8478c8f2502fa1634c4398bf125910febe689cb168110e6937825e88671ab401a84e30122199414086d1002a5112217c121037200c4a41442d8eee0c22215cf15013e3c82214c6dd0a1d02d6273802080770b844d59425311d000613e82a90076000405a403b84fa0b84154803a84b3594c2e592a281b30364304400980120962213c0090d350cae004832a845b0024116434b80120d2a144c0090511108e004967e843b002410e433780120cda210c0091a51107e0048bda883b002468a44118012346a207c0092f55102e00495f4880f0024b3144038012375a1ffc0091ba50ff60048d4887e300246a543ef80124a921f6c0091a9d0fae0048dd887cf002474443e5801248521eec0091afd0f6e0048d7c87af002480243d5801236021e9c00920050f1e0048e7a8783002473b43bd8012398a1ddc00923510ede0048e388753002474643a580123aba1d0c0091f6d0e760048fa087370024803439580123a421c9c0091d090e460048df6870f002430f438380123d521bfc00923e50dbe004927c86cb0024918435980124a7a1abc009254d0d5600491a6869f0024878434d801249721a0c00924ad0cfe0048e58867700247ff433380124a6218ec0091cf10c66004929c8623002494b430b80124002184c00923490c1e0048f528607002486342ff801243ba17cc00921e50bd600490ec85e3002477142ed80123e32173c00921e90b7e00490a685b3002486a42d180124a82167c00925350b1600492a8857f002492c42bd8012461a15dc00923550ace00491a28563002471e429d80124252149c00922410a3e004902e850f00248a742838012454213cc009222909be0048dd484d300248a5426780123bda132c009227d0986004912c84bf00247964257801238da127c009245909360049220848700248bc42418012416211ec009246508c60048e3a845f002493f4229801249ea112c00921c108860048f44843f00248f1421980123fca106c00924f10826004924c840f0024732420180124a020ffc0091ea107ee0048f5883eb002478441f3801235320ecc00923e1075600491d4839b00248fb41c980123c6a0e2c00922cd06ee00491c6832b00248f74161801242e20adc0091f95054600491f4828b002470b413d8012386a09dc0091fc9047e0048d82822f00248114111801240f2087c49d04ea1a7c34b808b0aee2e3a01dc0b5061e003401d88c481d71c9452340df80123f5a06cc2ff0c0d02be1708aaa81433c04ad9915e80f718bca654065b10e487a028c2b302a100ee4568200802f0b7412b400989e60024028800901e60e441998065002e0024279827f00760084c7c977900f6028424e8111007227bc30a811f2449028600b985d238901ee00b82f10011019603297e101b101961998009007601ec279827f0042010c00b80d9264636b49f08963054605b425692c7256e047c9938da700ca0d343a1898103fa489c993865d24460d0c710921f166a486203dcaaf001100ee0048aaf00750156079839280a30014199403b86b207cc199800909e6001402880550076005c1a080090d8a037cac38e352456489412f80d48077005c00484f3000a4f049c8891310da00ec7ea80a10302484a02bc2c308d612b452480d5256e015c09a4055802e015202bd5e306a9015627980090666001423584d500a201ec057805500ae528427e849d0c264edc14190b680af244c436805680ab135436280df00125624a63861510da244ca50849d276e0152057c4f3001200149c88e451f9101ee27980090666001423583cd09aa0144021806f00f600e402b886b10de21c443692cf14824bfc48994a109fa561c24e861309160a0c29390c5015e05f407540afa23e0b149124057a98e015a03dc4f30012045c0024057a18a4d940044051802e48a400b9227002e0ccc0048051254636b499198f502da0a8c909911f0f8616446fc405186660024279800531f2014202ac11f23cd014635680171faa33f48e240098012088201fc813005100b6306860b0b3a00fa014c72b00f900260148017001200b4ad49056807f167c0ac40098052002414284a5005a0abcc1089c3007e4eba016c0171faa245c0148017001213cc01684d7094a))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec58283030376097c1a48281199e0c84612408d80060234067d33101bd0236067806d00ee000c04680492b324c8c4b183e50546035c127825f03760a0410a8293060619940df83e32651035e00180492b320f944b19323004212b4c6e92c71362369c14a832106624d243a18aa903fa1482046c08d0675033e0368077000602b431d853b019e0134c2c813f031e0674b8589870be2009ca2040cf8006292c17680770006292c1ce830b0c7601b410c8aaf074a128c01980c509c206fc08f853b1ace34cc0898c7707ca05b433c82810a5e523445c815a811b0bb41ce830b3106086203bc02106ca01dc067808d01670fccb10824c811b000c27e8077819e000cb0c98c5004201dc275862f039e168404689ed026a02cc1a7833307060dbc01b817d09463242059c0770b4213ac001862f03ba02340e794d10aaa183440180cf2c3263140598031049e042c06b8303093a531c43594d30499042e205825081af093c27585a1039e27b4182816b0136013c06b97ad0cea123cbda8303084e149c06182e5298e0d1452840b380ee13ac00181cf0c5e16844f6808d026a097a03bc02106ca02cc256849d019e000cb0c98c50216191412f824f00621c6c23b8813060a093410a830304ae566c03b410b84be00c4127830308fa070c10a40b380420d9406781650816000c059864508ee1c6cbaa810b04be094612686c30375042e182816b021503d617381cd069203d20f1c20d2cbe0652059c003318a033c0b280b308160854181966b08f9070e2c6817d0f76314a0b2c30502d6033c0019619318a0084bab81c306b20f9c1a783330706138401b817d29f602740dc886d02ca0d5c322871b024a0dba0b2c17d006e027443892ff0b1a013c30b8e2b29de0f942938189089e500c24797f902c9070e06780032eae5864c62824d049e0854181825f006e05f404e887110da4bfcc43847d0c8a1c6c092418d89460db20b1c6170f761634270809109aa096c25f411d8092594c993853125ca4d243278653187e317c08e8493189104a647c83b2821b0d240ea410bb1ba2b1408640f5850203d203bc05f09ba219443c88fb2a2601dcb0683b30f3a042c0e185e70732337a092c8792c1a23ec26e84a30766179c67940cf8006061c06f40b380060266b0c824e8007000cb058242811b16840f14081855a0c4a001c24327fa033c00198ef0251000e8be808d04864ff40678081220604a400184d0811b04a42c680cf09c2090c27380811ab64ff4254809908d21424309917f02c60234029803129f6027449b887310d621bc3dd89bb25a6219c85892111c06381414280b3051601d418982dd024a5d14c7988ee813304a412180cf0102356c9fe83f519d6026432e85270b1a06348de9609215906360c690b121420a2c3a9418d8b1a53bc30b91828253090c273917b014b12a4c7b4081819e090c6ad93fd0952139cb00871d0a0e184c09480a5220616440c690ab23723c3401b8081126e48643da87bb0586134a0c6d10309c21ddc4c794fb10d6531c76b40a5a2fa033c09482430952139c38e85070c260c140b596011ab64ff42c6818d04a200c404e887125fe16dc2938489014a45fa128c4e71dae10dc6b594ee831b1634273871d0a0e184cb008163006224dc3dd918282c73b5c7888037085d04a612184a909ce1c74abb917a814b1ae4a8a80a4819f090c6ad93fd0952033c0b68faf15ba0124b2993270156149c32e82a302c6440c8bd812902e642ac85890a30ea65ffc8564163aca6149c9938049012a45ec0668163031a09420b1c16d01560a8c32e816322f9094663990ac831b35048bf41638ea6460a067c4351f5e45f412184a927fa2b74067818d2206356c0b18f110ea242c20b1c24327fa033c88184a915ba06341548777092a24b405681eb2ca614c429384e70c2e2d042de87bf099614b44e382510536058c0d88ba88a5b1d4485644cb9e1e09447824495a5a64b3c9948a251dad0aa68d690a90ea23c2a067c2430952594c2a08531264e2b7404a8d5b09ce45ec24a8dff1bfa462c8dc8a69019e13348da858b0b4a1eec2508c1d055245aa24ac2431ab6460c12184a9092a11a48bf44379e1e34e469b8436892b12a456e96530a6215048bd858d264e1974c438935134e12540c984cb2dc64c4a265c7bb012a139c0b58df114d213342d284a122c228bc60e449589522b748bd93270cba02ac1518b3484a3025435c8465059a132ca58418d8092025427393e104a206c4ae39879031a369a21bc6b9014910d6a24824281330264066442d80a64bec0dd441d85be359c184439f9ec25d721aec2a706fd000e0bb805f1b46000c699435382360012089c4dd00be4f92080c435070d012e29f85a90096088c06d80ad079a0d7408981a903d610b40808afd15f2009c3b08aff0a5a0d4a19cc09b085a10749f9425d84ba137447c849525a60ce45af944300ee544c21b8109073e193211dc23b1931149601083648a4313ec5ca4515853608b457b44d58a2a1352109c4a30ef5083e109820e83bb0774805436da8862d7c9f3836d2a25045615781148a330684c714517815a029ca1e9307035610b40f595d905122bea26ac95709a9144e08d917e8a23046c8bd40cd8042139c23286b918b2033453a44ff860a13f6002825e89f71ef43e1831889f3137424280911156) (q (ReplayFast.packedGroup 6 0x49949469201054e4b7c32b40dbb19e032c06a85a90056016c92897cf23b1032e25480ca81ab586429d802b259a16a400180d500b644a206ac02b259a190c2548c0d0ba21ed406a80e322350356254800300564b3406a98cf0082122488791310cba0ad433086ad3019035689980cb81c6010202dc02b00a600dc5ba92ef10f221b4065805b01aa27dc153802b2c3214ecc6780dd23fe4b3488c40d580b600ac02992ef10f221b432180372d6e114202dc02b00a64bbc43c886d00b600dc5ba921b00b6271cb0c80790cae0a9c8e140cb806e00ac0298b75247200ac182809b138e62e447040b38d5a137a02dc17b093d00ae015811b00b502365b88b930d262e32038c723020d016e02d802b0006271c25480e31e6a3c9cc508f1280af185c038402b84be0014182816b00b6008406d809b015a015c1f2817b0056023455784ad258e0e9c27881330562035454b814b297606d4450864680af016c002830502d6036c158805680b7032c07e810b04be2abc127817d011a00ac0a386ad006e102c02d95830166336c1f28279039a0624a66410b81960d9207ec0cb01d3000c11e40cb8006032c09a8037023612a408580e901fa3cfc09f94c6826b00dc08d81630952042c09a80fc82c7046c25480e981d2042e01b8f330082586454280790215010631e8c0d2ea22a1429d8a3f091217440d18040827f21ac96989ab1e9504d646086ad02fa00dc4bf865d1402042e059842a81fb111c0018f5e81d33cbc07480f580063cd2074cf3301d256fcba886ad006e05f405980db01221104500804f0cba122c293843f090a058c79b40e9ab7e3cc2071c7232c0d032e08d8f3481930f941b282b701bd030e65696f8807300e4059c2b50cca2c74051407787de5fbc1b740739b860eea036c17d02ee0a7202ed6030499009e20095e5035d003627696748013003446d40038006002400bc4e72b810026010836500ba000c00480db002e02cc1f282b7004e023412f89f710e623ac039833513ee21bc433886b25a600c4118806d049901ce4fb886f10ce21ac9698031078e0f04106806d89ba128c1cf93088013005c05983e5056e01dc04d80270012000c02e808d0c5e06d4064887310d621bc47592cf1482030c1a5806d01fa1f0c12880728187032c00b407383920bc41a480c526520fdc07481b900e502ce001805d011a18bc013801700ee038c07a813f033605c4061840b00da03f412f80b307d211acba540f581c6005c205805d0006005c071802700da02343178077019203f4128859110d621d41e68091044203d424284dd0ffa243c35583e080db023403640fd811a09e413386c304c903d643892ff10d64b3c43a809103fe0ff40f982f1044207ec0bb859108124ca424284dd0f76243c2dd81bd0d5e1ac429585290e69038e0018017046a032e06580e3006203f40bb986510d621bc433803100a6088c0488303049a031407a40fd804e093a07ac4850946214412e936281c7000c02e80d7811a097a065c00300ba02342ee8027002e01dc20183ff053a09a41338037298e0994435886f25a6219c0c6408d800a09fc582405d842a005c02e83e5072e023202ec05d002e000c11a817100464b1c20580cb060e07643618228819702340df84e1000601740b88023258e08d40138017046e01b60f181fe80bb023400b805d0606016e205805a80bb009c00b8077000600ac149805d05fe0bc40d282f480bb000c015801704be4b3410a405ba7b20852015d8f90009009e5578003004e592400b853b01ba0f9415b8077019221cc4d394230c7600ac1818293018a21ac96792d31166592c0b6825f00a601740dc88f701ea038ca5686ab19b900ae1f282b70b2a00840278acb07861fb425e81b90526132418140278a76000c31d8077015a01b4026813f266e5cecc2c819d2e165cb422c8d3b0982131c015802713ca160cb9b8925107a016a036caaf002e01dc03640c99aee27dc178406d84be085414992cd0605005e010800300da001400b862f01be5b5c06485430a6604fcc1181991f460bdcb8e8d3b093a02ac07e8a15045a0a8c1a287730cee29a432781c705b6032c2d98415032d032e116834103fe0654119830e819301b400b80df0006035cb6b80c90c5e023418183f309fe06ec12680330b2213ac9f484a30195035e036801701be000cb6b80c9012a320431784eb000a01dc12f82930b220fcc1588303076e0a144c18033093a0934a8980cb8426218c26380ca8193000c31784eb000a0bd41a081ff006608342518213151e131c43180c92785032e27584f901930f843fe821681032bc420c8b94802f000c03680172662000c00280ad0102093c0468303042a05cc062988313660882046c077052502060248095000a008431d853b034212445609467015652345f585db06c6165c04096eb042e1312040c9df0ce9005e001806d000a01dc05683d507b60e74185813b074a289443c887d119e22644dd80d705da04fc030833b050a005c1f2819b046a5334046401789c206fc1568081067a5c4c4af945708a6115406580c90cbe198c358801681af04ec00283a5144a21e444c81bf07ba047c0628d672652224c1f2833b02da2f743e887dd0a762b1c2cb8c71011b085c07d406d8042000c036808d09d6037c0248a4b2b324c8c4b192a326620f941b381b3062a) (ReplayFast.packedGroup 6 0x49bc15e4133860a05ac0258037024214cc07a80ad01ee188c29f96490322508c0f481298f9a4b1207bc24f005700ac181804b04be090c094804b01ee00da094c03130ca21ac9679651024a138c43682312fca04a207bd47f052503d607b80f5009600dc0158133069e59241aa40f781ea03dc02580cb006d04d6a5d97b281ef012c12f8125009600dc07a86ad026a00c4311853f0b2a299c51f94230cba05b40d487b5013a0f9407b8872826b00ac1818133809600dc06580f5826603d401593fd219104ce12780f5809603d412f804b00564ff476d40f581ea0d949fe813301eb012c01b960b024203d40258037024a00c4048947f27fa04d443582930b2262fc1264135b0ca0a4a07ac24327fa03d2092c0e900cb012cb05803680974d940908aaf009603f408d800300564ff41fa960b0d06019485890a92156429430b87f50cfa2e345be8b91135e140c1944065805642ba030c45b07e5012e015806127fa4304030804b07ea4ff401590c505c2000c056868305fa2e2a030c00500564d9416f404b8006012c00283ba8097000c01593fd219d00de02593fd024a04cc07a804b0c86049403280370056018409a84a9218a0244b0e84a30cfa2db42d59362826b12a4020975121c643dc05990fc826700ac8664125824a012c01593fd2182012c25480e3138e4ff4032803700564294be7909c80c3049403041298062014c015886510f25b1a092c04b27fa00dc032804b024a271c0158b8521650496029803116ea00ac9fe90cc81eb00ac84f406180564302025c0650056085402581290266289443c886d024a018407a987f27b60b6207ac133042a02b409281bf009603d40f5851480c302b4094804b0056058403081c4824b012c0dd821500ca04cc512887910da06fc094804b006e0c140b584e329f609b44fb816d07ca0a8c29d81250fca2fa42ec8391043504ce07a8292825303d41498065042a012c0188a25267e21ec0ca886727d20832025c02b0606085407a8065009600c4149933f049d012e07a82930a7e08540328a2510f221b4bf1812907ca5c240254129aa220d92092c4b106c90486015830281eb090c01598c50605019612f8f2b0056019407a93fd1dd103d69fe80370d5a017c24284e30056024477384a91dae03d4772858d11ae25940b38edd2ea23bb433e955e81eb00acb0c92c11da9019601b802b27fa271c76c806508363b72032c02b27fa12a40718ed6806f03d4001803100a600ac01b80651b4643fc9fe82d080cb03d40018037029e00c4029812527fa150c16883a9059e138451281bf136e08bc43d849d10ce4c24a4180650242063caa38338824b00dc01582f921fe43ec51298cf10f642fc43393e921d100de015803705064ff484d4037806e00ac8674037a7fa63141dd402b805600dc085c0032301016e001919e806f00dc08584a30cfa044cbe7802b024a016c04881290266633c8bd4133a2d245b406586ad2c3a45ac2f78254825304a44e391688253633c8af4125805600dca63886b11f2580c8bb410f8952036a01bc03700563c0204fd16522da45c48b58485011b1ab426a4037806e0fd402d403782160234001802b006e2abc0878125013e46c2092c02b298e21ac9698125000600ac8c0410f8006017c02d802b138e043ca63886b25a646040158125935645ca087d1b122d2105c8c4408d80b612bc0858ceb00860cc408787230a1e15bc046410f80b633acb058aaf01fa12bc001802b024a05f4a63887125fe043c8df91b7310e46ea087d4c710d623e401595bd021e0a448af918306ea45fa092c02b22f5042e015917681fb12bc9b540f7934e5fea070c4a90455035631b80a50a7612a4260848908521742065c4e50149026629e93cc80eb2abc12f40658502054202dc243005701d402d802b00ca21ac47c805c80eb016c0744065a98e016c01b809d013201e202dc02b0006032cb05806500b601d4a63886b25a603549de924081ab00ac065960b00ca016c03a94c710de219c01b8003151e038203ac003006e4aac0768285000603dc251928680cb582c00180652482190c254807500ca032c001802b006e138406a928709462db407e816d02f6083c235927681fb1384a7d809d0bce04a443540d58056000c03284a900ea5d4407192cd09c2190c0be94c729f621ac43888f925fe035494a83b30946181206ac617310e0dac577915d0312486a03ac003241e019606a80650056138ca63886b10e24bfc437886702fa53ec0dc887510da582c3218003095200dc90592cd0b1a070488d80fd00ea480c174920d0e3e0494902407590264b4c7118e2709c62814a7d81b900a65cf40c4846f024201d49a089e102ae483438f8bd881fb48441b586170fea480c0c4844f10122f9a032c02b09c6531c43592d3140a0b6c43892ff10de219c43989a702fa53ec0dc960b0c8612a402980372ea203f435689d100ca11ac108812100ea09d44e9832705465deca34866523a10196032921881fb12a432180e32ea200aca63886b10e24bfc47c817d2c1603f4966924706d6185c89383d9243503f6b01928a81ab032c25480d501c648e401580cb09525d44b0586ad247a48dc26f922281bb47f48f284df23f1016e02d802a81b7013c1b484a080b7016cace926e81ab4824065c4a92ae2032c06a800300565864c67807901b6))) (q (ReplayFast.packedGroup 6 0x3de00090c8813f131c35d86bd0dae5d22025c09f009503d636f9628811b0004797405b8002000c8d8404b8002016c046804b012245ea02dc05b013f012c56e808d813e023206bc4a90081035675297cf1f69027e000802b1fb20354025c0530096027c1b240a18002093a04fc001049e090c04f957b07c9027e001823d013e0fcc1218a9d054a282412f409fa7ba090a02bc38b06f2053469d404b80ae012c07a836480cb18ec8c740578096015c054805700b614648bf405b800248e202bc9c70119012e0dd804b00563f0a025cadd0002472200ac6ad04a9003e4d086070b3e6342000c00f00b6005406b809f01420194000804b000616a402498f50952123408393232546342490d8683054605b4470810b00ae128c33e8cff0fe21c94906405780ca0004998928b21ce45141a1805701ed042e00087bf01ee040e251962481ef494cba892928143027c00a80650002012c356804931ea12a4246810726464a8c684865d054605b407b86cd12ae23e4b018343183a1eec3e1921f0e4a480a04fc06531ea0194998804b000602840859219030e027a050c01501ae040c14283050002012c00180a125220a6c08ec4a32c25042e00a80d702060a1418280650002012c3e182ad26460124254848d2546342450a816d161a307425183428207019400093310096000c081926524ce480c86c858d0215040e032810326460194000804b000649144b180950b521f0c91491cf0952041c14083210239040e001921c81af019400080918c86024200ac0650002190c00a80918952332200ac0031e6a035c2c680650206005404898f52435024633e805f090a163427080650002024435688d91246235424e896505c21bd43fa812109065d4490f4121b1ea480a00ac0651e963d0424195c71e72005478c410381ae163403280012662040c7a58ee102171f0c0bf84a905d5040e27080652662024402f810b1dd2040c0b692a28217017c270809102fe3ccc081c67d0b1a1ab43e198bf124624b447d89650b7229cc24d40d780ca0004321804b009263d425493232546342490c8cc9054605b477d8e211ec502860329331008e02a4684910125224ac4c41915c813f49c486f98832279016e04f805b001e028478184a3230902868bb810b0076035a04fc00f0216035c02d800127fa45cc1708aab1e0e054c852405b800212a400080d70216003c9b595550002019402d806512c61b148be858d00921234991865d0546027c21980a081af45fc06b91732722019206bc0d70002271c8bf40d78216003c06b8eff24de21ec47e960322c9035e08580d7006a140206bc00f1e01016e9fe85a90f761f0c90f803daf96199a007c00f007a144c000403d80ca00f400093e1023612bcbc995a10006025416582cd29c633241fa8ceb0c82039c42c86df0dc615c4987808b068e0dcc40793392305003e00084af00ca003c32e9326801f000408d84af2f26000c08180fd0c821424267800f01ae4602007c06500024f840b695a1054612ec242800f09721b348cd805b230a33ac4ab895d05c2149c969890d25fe02dc37c85e90b6d040e03293e102da5684151810301ae12148cd8b352341040e9f0816d2b420a8c8db8b35237d035e35680652b420a8c048941912ae50748be40658002019408d8102811b00ac7ee406580ca00ac04680d700963ef206bc0650056023475a90111f7a0004321806527fa00ac7c98033000640542548ff901ae5cc47f440d7aea2035c80b408d811a027206bc61709462db2046c0012c1600ac7ea808d005654b406b858d0122248c43c812100564bbc755408d8056035c3568001095202440468ea51d5a5d44b0f8eb9125a255cbe68a71168102362c6800109520244092961d000600040158fb51f92190cba886651ffa1eec3fa8617011a2b0c2188abe824b0004254802b1402013c32e848b0a4e04947da97511ffa111425941258b1a0486048961c81ef50ac93740658006019206bc02b1fb5019601580651fb6000425495550001019600089c70206000407b835300ca00ac05680d705c2048438f829b04760bf460b41218206000432180f706a61774032802b024200ac7f041218fea185c14d823b18a20e242188e7d189a313c4118c2c82270fe493740d781ee035a081c02b1f5d03de0158faf00e20002009c4a30225001e08196028003014c000939106ca090c9988243030e001c12180e90096108c10a8157113e0a4c1e58302800f000412198f5030e258c998841106ce06ec18183e50f8612e400980070d8a16a41a4813914ba149c0cb4001848603dc1b283f3000a00041f280f5065603a4470825e81ef00041f283f3000a03a4b6e895725a610e2000c00106ca0b34991400187e603dc00080e881ef06ec163824281eb02a402940d780563f4204ec00300cb00ac7ef404bac16035c029804b00060194c7a8963030e4c8c1f282a3047a0a4c2c887c3086606ea032c04b01d2019404e843d143619f410f409d83aa56cc1044065809603a4ae383e5090e0fca025c003047a012c029c02b01bd012e025836527220fca025d26f11c221ec47e960306de0a8c055819f01520cac1f2403780a60b84ada402b80ca03d4025803700560484299809d03fe0fb41f8853f0252508a04ec13300620484092804b006e03dc29f9649283605b404e886b25a6) (q (ReplayFast.packedGroup 6 0x8f2086c0ad0c2e043427480ec821b185c056821481eb13dc0aa8306815b13b4272803a815302b4c5f809c80ab024402a84e92c5212a4c36932280ab0154998824280ab008411e809100aa4e4407a83cd01520d9c14d822d160e06840d1810d05b1068e181803306925cc410f41a18122015412f40f5809258ec07a4161840e0cfcb98839481eb0f9499180f50122021c1f24095812a025c09d415581e600ea048c03b0122044a0a5c13f007500f69fe803c827f04fc0248d09022504fe0d1814b02c216a409f81a131ea055209fc13f034b4ff433341a183461f0c356932305461b3c0d185910126255cc5f810a829705840d181a1012616440d281a90296587406e41a9834202bc0d181730b22024cb0e98f5024a1204293989c834b06940d185910126068405f81a7ac3a054a0d2d3310225068e56e8002834300ec08d8112833f1dac22e41998f1e11ca0c9c4d90765064638d82f309de298452f894f00d2077c552400180023b420c6c001210105fe000907282f70004821417980023b120b3c00120490596000901a82c7000483a4161800240aa0abc001051d0556000905482a70004810414f80023b220a6c0012091052e0008ebe828f0004822413f800240e209dc0011ed9045e0008116826b0004834413380024222098c00120c104a60009082824b00048354121800240fa088c0010221047600090528227000481b410b8002415a07ec001203d03de000904081db000482e40e98002419206ec001207503560009076817f000475d40b78002418a057c0011d8502b600090508143000481a409d8002412a046c001209d01ee000908680eb000482f405f80023b4a029c0011a55012e0008da4808f00046c9403f827612dc1e9403b8002090201bc059006a62ec432886d274a00aea1683d6802702f4179908b0caa0552007c4e903ae630c31995bf2cce2ecc38182fb2df215a403d400794ee2ee2001d05b000300dc015800f0096000c00080071ebe00ec7a34007808e00ac0098003000200fc015800f060a012c00088e1194e014c00782e1000e00ac1828120808f00dc029802b001e012c0018001059e07fc50d8195090e571c1f240378056003c0258003000200dc167803b041900de007802b0026012c00180012f264aac01d9282805700dc00780130096000c0158aaf008e0c2c8098eb3319e286c7e74047955e00dc00780030056032c1eb83a50226086201bcadd008e00dc2ca862307ca06ac51f4047806e5b5c56e8125001e011c243804a808f2b7401b800300bd00de56e8036801f011c007803780260852007c037001e2b74029400f87e6014c4b18053006e003cb6b81c4801f003c0468037009656cc03a400f813a00dc2ca862300a6025402580030d8a0934a6e84e50c6255c4266800f0aba04d4312400f801e133204ec209008f011c029c053002600ac7ed80cb006d023601b808d0056000c009901301960f5a046c04701d1017eb6b83ba808f2b7401b403fac164aaa01bc013000248dcb0580a0802700fc9fe809d007e000c000801312d20b3a009c0470026012c35680370fea0c142ee80d48027011c01f804b000200ac009808d00be05ac19d83a10432063cad9815a811b000c01593fd07ad004e01f93fd000202341a08001007e004c13485432d9a39fa009c00300020b3c02381bf041a19f4009408d808e03f401f853f1512011c02289fd02f221ec43381a7269e608c24e842c80bf4ff401f4047807e000401593fd008e0cec55783a4808f150c9fe80012af2129201fc047007e2b7404e405ba9ba04c2023c03f0096000c36280dd008e016c394810680b7011c06e809d0bba012c00186c50002016c8c491b30d5a0b843fa8ab3006e25b4785887f233256849f095212bb21ddc0c987f1232602fc22b8ced2be232aa023c0dd007e03dc00080470216017c046804b0002286cad9924e80bf000c000805b24c6046c6b28f5f05360474943404781ba027407b80030002011c02f805b24c6571c684927722ae03b4a84405f81ba00fc07b800100be02b40a99208815b012c00080ad231202bc8cc40ad8002046c797405f813a011c01f864101ba03dc00180010252017c08d98e31a123cf47a3816d1df203b4387405f8002027401f80dd09c2012c00180ad23124664170805f0cfa623c17e896712da23f443f9629093602dc34185e7196504a625181218096000492784872b8e49aa085c0030002475c8fd916902363c748f284a302a5037601f80d701ee042c04e85dd12c6012c0018001024247ec35680dc8243012c001800105021994090805b255e120c02892768243012c33282812b66012c00091992512120c93580518f7a0142085c03f00020236288808c807f0284085809d0bba048402580030d8a012401f85168243042c0908125955e07d2090c09d021617740248ddf07ca620420e91028217027452580a081fb17740258003069a03f435687f504aa082207ec04b01ab000c3628028813b014c06a809d00563f440158fd50076012a06bc4a926d5035601580d500023f6206ac0d70e4a041c06b810b005603f406a98cf1f59042e01580030e4a041c7df40d7800600ac7ef8aaf00961b14015810b01ae3a92085c10b00961b1401584a9008202cc7da410b80961b1401580d71f8103de07b810b15ba0c0a085c02b1f09) (ReplayFast.packedGroup 6 0x163401d84a91ab6149c02e80790c86046c23a802f00be01ecb04816680f3051c2c6861729de059202ec3050076356c2738527008204ecae08079005e017407e40798076139c09d95c12c52356c2a080950122117402484a927c2568442e95d90ae215bc045930f048a0d1c1b98a750bee051a02ec0b7006602440bd8b41192624c200ac015020204ea00ac03b0082044c321811b005e0094098805d011e00ec25489c714020634341867d0946587400a85e119e1006e01d804119d6006c0178025025212a4245804f00bb5f3c046401b81fa00ec00b803b0082356c25484892ca6122c027801b027619740668121028e05ec050817d056a2cd2020c05d008101c601d84e70a11017601d84e701490106098804100762abc01780dd319e5f3c050404182620174020803b319e027401d80e9095214ec244865d15ba04ecb0c8a6b02a605fc03c8be903de02e4092405d808200ec09898cf155e2b74017813b10865f3c0a640418076046c098802f00e200ec02e804080eb0a84218812a80e301c401d4009856a00c4a5392c9001221ba020c4a926d601040a380f702f602cc06e4067804a000c02ec0cb0075009601280ed001e044a012c02f0262040409d802500ba019c2c6808f298e4ff40d3406782222a440be818102ee045c1f2806702ad017601d813b011e163443598bf27fa054c254813b011e21ac43892ff0b1a62fc0be805d0a4e122c02780390276023c054405d827605f42c685b700ba0372012c075005e04c40808025027501d603a84a9007501d603a803b01c6044a012c025023904060988091029601d2075c7392f610306274978c801707844f18449001502bea5d92fc806f025c9ac402f9e0202bc091825e805b1904c4c402b85020a148b040259086042a007d60b00764734016802b004a003a016c02503ae13b401691cd176624ccb33402d8056473410b91cd27aa00bc116802c805f075c317860b26ea167c129803702b100b60eb862f0c16155c060816d005a00bc1c080eb0ad215ac63040eb82da075c317820a805f4734017402d83ae18bcb8a91cd006e4f542768297005a05241d68b888183089c0eb862f0c16155c9ba859f13c65c548e693d5006e00ac27685dd01820a5c01683b5075a0f4423e40c197e6312c5db8c67018231942868c2301d60e1c0808945185225ec13b878906e6041463140eb9036207c6318c2f0ec60b8a060c8170876548c1c3402b805600de0b5830506f600be01281d709da2ecc4c5402d81820e32015c11901d600b48e693d5045a050409a82530a96075c31a9715004a13b404b814f00aa5004248825f09120064017849d2e360b6c01b81630056086201bc34d02a200dc117416382c60824a25821e82c7445c53d414f829e15a4a76414f8e560a6c244868317bd050609a81d70c6a5c54276856b29d904d60eb86352e2a13b409a94ec827f07540ad884302a104d60eb86350c1620042769715176604da075c1d70c6a5c54276966729da03ac11c844d027e182a075c63503ae5c54aa484ed1c1903563e18c2b184a0f3c619402d83ae18d4b8a84ed01aa00b402394ed027e563c0758134827f15a46064135acce075caa4802505f5046606a856103ae18d4b8a84ed29d900b606a802d03ae18d4b8a83b709da1584a76402d83ae18d4b8a802527aa13b49c482530232097c09a802d0ff631c209ad845075209bc18e83bd2fa63a1a08cc1d70c6a094c02793892e2a13b404b8595144e189c5108acb0922592426683e50ff619743368675043a1aac1ee987b1d0d03568e694790c6a075c3058801004a570cb33402581aa015401240d5a8c2048c010803f27aa035412f4107875a32f408c40f1a68605043f7406d883e01e403682f4807f018401f4025820e03c4a3081d70c5e5c541298049318251e495f8149004a19d44de410d89da025c2ca853b2b9629b43b58490820f011c1db40e19026085c60340d581be0fcc9ce824c817f07ec00282ba816b079cb5040538a76060c244404b89d20784af296ed02d2297a023c07f01c2011c03f84a925b1011e0b5807f016a617c023830506f60df4180804b0e9a204403f83710236014c3a3829f050a319c62d86f3182d02d6321804709d201fc146405fac42042a02ed5c10003017405a800100e213a408584e909ce04c408d84e9015e0474048884302750006086805d09d2139c05a817300be163406a813b011e01d40838001026662fc435811b02f24ff4157908d017d04ce08d814e820f023c0b9858d00ba13a4083961d0215041e02e84e709d2058cb1081348003046c00040d589ce13a403a813f0261017e02f81070265017e2c6810701aa01ec08d813f00be04ec047961c820f1c94083417380ba13a405680ec816b0174274811280bb068401d84ef0346001412f805d015a133c06f821506ca08f412693312c5e1634356848500b20c0c1498e8102e65ccc47d924b12ae24b42f38497093a4c8cc7a82a307ca1f0c05a41a3800a097c02e80ad011e085401d83650b1a13bc11e8155ac3a093205ac5bb14e21b42002c1550009017602e83f300ba0684002825f00aa02d406f823d108609320d0c0ad1f1e0c2202ec03b016a0434309847d0e42017410383952eaa11dcbf7405d82aa097c02a80b509861c8459c8cd707ca037c01884070302028c43588f900ba)))) (q (q (ReplayFast.packedGroup 6 0xf9430b8c0480af000c07995b3005d00ee9b98002802b258c06f401381be258c00382930006002c06f8013009227fcacc83e506ca003c00380f3005e4a8c998816d06ce093c21187c303760c0c01a80c5069204e42938197169d004e4b1800300e6000c009805f060a05ac00380f305e6287453080bd009e01a41c68d172675004e03b8003002611f400184ed025e017c182816b016a07941c682f30746015c53080190046004c50e8007002a199c98a812d0c46043200ac00304d613b425a80f12706234c096870b0bfe29a43b2835b0a92005401d4057800603cc1609656809f0ddca05400b80aa037a003c07100166314003400b8122000a003c0712c32013c03380570016001c213847d000601c40e58a1d001e001c02b83e501e6016c001800700ae01c400781cb143a08f4c738689060a05ac151840f024e4e24339824f0562093410a801d0a824dc4375867d0c2e1fd41c78d0c80b700bc11e8031014621ac47c805b0f7e21c497f8a0f0429016eb01820c809f000c079802f006201c40e58a1d001e019c00380570016025c21383e50192028c43892ff009e016c04e8cbb0479027618c95830589025eb0c80708123001cb1780de80af000c02b81f100e1022e1a7805b85ce0bfcc4382f480af000c00382b1018e01da027c35706665e841ac403b82de00ec412882119c900ee67388271a41002e001800b0c72016c01d81cb031649ca01dc003001618e400380f30a7605d402b83a10006001c0398003002e03cc0178031000e002c2cd8639147e05b402787d50fba00ec182816b09de631c26680c914d25ebc2a580a310d623e412681930429013e005859b0a76280a01dc00b0b365f6a005c00300ce00ec005808b318e025c02780910006001c079802f0946093204bc03b0016022c00385248123001c04b840b0121025e001800701e600bc10c815b00b20a0404640918006001c079802f011e02444fb886b11f20a040ec8195043e587c02c84d909321aac6f2409587a60dbc361837e8123000c00380f3005e102c4fb886f10ce29ec10f80098cca0022046c0df04e62864258404f800600ec005808b000e017c182816b0321002e001830502d6072c23b864531ce5d54108813705de002c196832f009e091424885750919022e0038077847a370c001403b8006001c38d803b001e01ca01dc003007611b49598071800e090a01dc7210e36019c00383e500e263141d0803b000603cc045802e80e3000c00383e50e36019c079802f084e01c403b83a1011700c41599583077501de0018067000e1c6c079802f039611dc322821100ee0bd4167833b041a5f6406940778006001c079802f00ee163416880d1061501de00181cb000e037c00198e7060a05ac079802f0062560c2b1839500025a8409b40718e42001c1b24067800e000cb17824280bf000c10397ef1d460e5201dc0770005002e00180f305de118c99d400781ae000c01d864309525904005800700be13a409780f3005e024434491b10206488a023c00303da123461b80192d01001e0038047007615ec2b89652808f000c27480072f9601c4033805f008e58a2044c00309d202ec52f8019062e4c1a023c00309d2258c9fe8047025e4f1cc4c84a92646021c073965306460c8497283b92ee9001e0018017007616a406b806709d2023400385790ade0ec43c683ab0112122c22e8019000613a405d931b2cb60c5c0434089807616a406b86430116019cc4b87f127fa0222003c003011a0de401d86430b52035c04584e900e2019c02f812f010e14149fe8095000e0c6c1908325197a27a452f8019091a122c67095432cb60f14c4b81b714ee041ca3e8bc6800f000c9fe803b010e1414274812f00be16a406b800b01221a240468643012e119c0db8006812f000c04385a901ae13a4097805f0076002c04886890a0a30dc033808d012a33841b0880f011603cc01785f724564744ad99248812b000c9fe83790076190c2d4804709d201c402f97ad009e02542458a770ae25fd204ac00306f200ec30980d70116011c274807100be5eb402780db1402122c2d2865d0a4e15c401b86ab012a5fd4c4b40958b7a272c365408d810e000c04580d70076190c2748071025e011c02f838d1c0e1eec001806709d201c4097804700be0e3401d85050b52035c9bb87370fce1dfc3c180f3005e023419284db094638d2046c00309d2017c2d480d70016019c038812f26ee011c1c687370fce1dfc40685f680776264001400b800613a40f0803b2bca18ac4f18a5f0f5a0bccc468003002e1904392804709d201c400781e12bca59e44a389e30016297c0af84050032066407c408b811a022a048c00309d204bc38e82f314be17fc34387490d7e593a046c003008e019c02f84e9025e072c32188971c8e4e12045c06722fd021e043800280f70cbc19697ad05ad01e63df87bb243501c6001806903b602ea033c00309d218a202fc00309d20bbc0ef8a5e80bb19cc14d404b8006029c59b80aa80830a147d8403b8096000a006c00d00050096007824280370b0495a4017812e000a00ac3af01fd000e00193fd0075000e01d8003002a019c31584a900e1005600197930075000e0768003002a0372001c0150076000c00b803b004a01bc09940038082000a00ac041000600ec254801500360174b11811c80bb) (q (ReplayFast.packedGroup 6 0x20e003835280fb001c0614027804e000a00bc017010501ee00392be80ef001c2914073800e01f2038c0071fdd01ae003822c80d3001c1444067800e1082032c0070e5d018e230800280bf6304001405da216000a02dd3f50005015e00b86d880a302f4001404f802e1bea025c4ef0005012600383fa808f001c10b4043800e0d02020c0070e5500f6003872c8077001c15f4039800e0982016c00708fd00ae00382d48047001c1f9401f800e0a6a00dc00703a9006652f8002802713a400140118006048c2548013005e008c00880491f5d00460038013005e008c00c8011053609149918fae8023000c0038011003201ac469848b0ee25384274850b002600bc00d86730072007c99182592b8e092c01583851be238046fd84791be602c414280d48057000c00b84e90a160064245877100fe00ac26694330006001c274850b0032006ca7086730c821ca2015c00309d2142c008801900d6234c00d94e109161dc43398039003e4a8cae382590cda01fc9d193fd0361007e009802f004600aa00dc0030022006403588d309161dc4a7084e90a16004c01780230036194401b85bf003e3ed47dc84a3187219f47df84650e3200e47de8fc10f7630fa00fc00329c200643b884e90a16194401b85bf0a360154670801f2c16169a00fc00725464c8c02a96be8023000c00c848b0ee2149ca7084e90a1627a405d86ff0022007c32880370bf216fc016805525464b940ae874e805b001c0018013005e006c274850b0046006432e8fb51f5a3ec47dd8fb9094630e433e802d1f7e3f04232844b1f79007e00184e90a16122c008801913d21bfc05d877129c2004c01780230ce6007c01c802b9ad200aa01cc0171082172422e401f802e4c8c951823f003d00ae00180190ce601fc009802f00463ed401c8fbd094630fc61c867d1f7e117c38c84d71f7100460018007002e13a405d85fd00321dc403f8013005e008c0e8802b053609141238cef053e09243369323075a14740778755015e109400881071f65004e25580128047000c003812322e6000c254802d010e59040918019050a001c145806f004601742534023851600c432e802313ee21cc43789a710ce4c242794039800e0102015c00300d6098c4f44023800e13d48d7401b800e00aa00cc003000e12a424498990ade13a4285848d003227a450083f505361e5200ac00705a5004e001804300c633aca7085710109001e00180150246000c00a801b143a06e453080690032008c9fa830502d602f4179847b001e004c04d800701e600bc1588293042a0d94c6081370b2611c401c84c906064d4c0b88543049e0f9403d814301fe06ec3e1871b05ae625414087f1181500e60018015060a05ac00d847b06ca0ac400982a30076102a00dc23d049a000c079802f2f9e08f4001801b002a003c009808f000e03cc017803906fe09e40ec8051043d00e600d8003000e00540078039007a03cc0178013011e05541b2403d88460c442c9826880730054182816b00262adc0c7865d0cda00e4103836f044a0194356987b07c900e60018015001e004c047800701e600bcb0188fb10da00e41f5839300a20f9a01cc00315960054182816b01e600bc0098031013629640328ac701925d6200dc00303761b1400a800f121603cc01780130062023c0038215049a08f414982b104ae08c424296030b2623ec47f886d125e235c49d86b50d664e6412781770146006c23e872119ad006e00983050fea185c7158a0f0be60ae43dc854d0d4100561218003002e004c04d989b000e4ff40d78a8d0952588c04382710e4600b4c4c84e901e600bc00a91bb233e46c48df84a3008e1eec0cf8be0802b005c00180130136626c00393fd035e2a3404387230952588c016960b09d20ca4079802f002a006c8ce91bd09462f8a00dc0170006004c00391032c16626c0438723002a164c04d93fd035e2a342549623005a13a4194830502d6023c079802f007258748b28df52332468408787bb0fea1b9c5f840158006001c8818013011e03cc01791b5235a5f448cd40138006005401e847b1fba000c009803d14c200643e280c1003500f601e804b1fb6000c0098c6d009600f400a80132c164042025c01300aa00f400a960b247d00f6001801309d223c4001803d00264ff42748007009e012c04481f90c6e199a027c087002500f67ea8fdf0026035c001801309d204bc3448fe1002e000c33e85dd002a004c27488130fea0ca468e87231fb90056001801309d25704009808700060054c4d8012802b004cb05800300261c743928015000e03cc017803d1f6a013c7d59019012601462c9961c809f000c00a80f3005e02cc7df403d8006004c38e800701e600bc7d290132012024c2c8961d1fed005600980150006005c4b1803d011213a4025871d0e4a4ff4362800726460b0419191c3114206c402883df06be327c312804e80a3005c00184e92976171c3f480eb006d00f64b180512386537401e4051a546000c1e693fd000e61840d8401580260054028401ba7fa001c00d930680a3000cc308007034900560098007034a000c38e93fd01e600bc00a90cf2b66431200ac00301e600bc140866529ba1c948c1805122e9004e121800b06ca00540dd824d0026037c001800f000e0a4c10a8057047a1c6c530847d003219944ff9599049e) (ReplayFast.packedGroup 5 0x171c0b6802300aa005c0128597002601fc029821b050a127415188df00b20932012c02f0485000e009807f013e000c29d801328e6011a00bc5eb002e00cc0088048802f004c232801107ae023c10c40138026090c5f48016803b003c10a4017803a18dc02a80250562005a012c01d000a0f940108673278e18ec02283bb038a00941a48ad3199a19f41e44025804601140e2827d2cf9005e00b86e500ee00945df401d8022015400e80de804b0174a3b401d80460f94155800500aa008400b8fc50a764e640b685d12d1a3dfc03385990b2e19743378669035a02440178657006e21cca1788b311a2051200bc0110fb2008402a8017017e0e6c16280890401005e00b801d005a009401087d900d637a41c88029061100b602a80210fb20f7408f830b0053021c2ca80970aaa0262012c3e50046115c5b18017003a00843ec802d001e0b440448228802f1f343ec85c100c6188c40486370c7600b4034830907765aec15d40018022000403d82428003020c00880010096009400c98f5030e292c02d805107ca005c15883b700be00a4bb280728053013c02340198022090a000c011004a020c0088041004600a4409824331ea292cc7183e50fe21ef422b8ce703ee081403e8d1100320004127408380220d92027c377001e04dc3c786450532013c3fc851f0b4d00fec1a8011007d01be38c836f01260f4a00fc06f003d00be041802e80eb204c03a408b800a022a013c027036d025e05680d8812b03ec00d4093a73a006a048c0050439023e021942c80130024011407b80aa01ea046c337004501b6002806c8113210c00d405d80ba2692038d621003501ae00780f480cf00141a54061800a0c0a02bc00505fd013600282f8809300141764045800a0b7a021c285003500ee0088206807300441ca40138026521a01ad53f2be2006200dc0110045002614583a0800b093412180092fc6033c0308004801b011c0394005800a00bc9ce8022801300240068005005e01644db849d003601ac046401b801226dc533819d003604f40a2837f276a015a00dca67009a00140178035003600842218669006e2d7200dc9b7093a299c32e800d000a00bc02c804907a609ec153918d3175003602289fc8013033c002802f001e00c400f806b001a010c00d803b0946136400480490042019c9c198c52ae61a0c01c88fb02ee21b45da80a3033601c2004c005005e128c00d806b00110036002802f26620224b10800c8113016401093ff011212749d8400d86ba0252003c007001900de0038160800700dc0014089800e04fa043d8390005021600380e080c3001c030403f800e00fa014c0070051))) (q (ReplayFast.packedGroup 4 0x3400b401f81be004c0be8060802f011c578400d801a004e001824e801b005406f8005002a005c10a82a3004a05b432b887125fe00344098e2b07ca0b240238094801b0054015801501be003403f80030826106400f801300a20054002801702da00941518023102627dc5a7887125fe022c507835907260c2408a805b01ca04dc572401f902601e4023800d881a05b40064013902605b401e801f00f21034006c00d0025007e409803d02da02040018813007a0c7a00ac0550001003600687b50101003600080050cf6003400b8af0801b000c00088130c922bc4209800d0029005e001800f004d004e5b18081104a2dfa006c22303f2080c2b78b7715c62c0408483511695000e00980030002004401f853b004600344098047002e2cb45df824500862c5200dcb331036207c40b8b2f164620fc5984017800600fc0068013050a007c00a8084801b000c00880170576003c00640178052004429d94b707ca005c009801b049a01c406f401b8052586400b80110026006c00183d306de0a1c01881848053005c008801300060d541d080710791005e0018000802700bc71840038026000c31b8639008d000e0018029002e00ba014c0290005005e02a80170026119401d8089007100a600883908007004400180130a76074c02340038006) (q (ReplayFast.packedGroup 3 0x8403980470042026c01f806f00e20932001c019005e0934044823c80030044409800d0002000c0078007000a006c00680070002008400180090026003c40980051666002c0be8ae700462c9c1028b2308ae20641f293030312108a005c04d0fea015a002c021000900260058000800f000402a8813000e011c001800f00020084093830d00e9001e04680de800b00d421880651739000e00080550012000402a8021001a204c0018005002e001c03697b8802f000c32483bf164d000600180170666008c000833b055e003440980471659005e1b2806104861eec000803f003a185c2c6930301bd003600a8813003e) (ReplayFast.packedGroup 0 0x110002005406f400180060064000802f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39245 : (runProg 6 (evenMask 217) (s39245,get4 s39245 0) p39245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h72 h85 h98 h99 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3247,Z7011,(R u1 Z3 1)⟩,⟨Z815,Z4226,Z7559,Z815⟩,⟨Z1534,Z5320,Z1534,Z1534⟩,⟨Z2424,(R Z6340 u16 16),Z2424,Z2424⟩⟩,⟨⟨Z187,Z3403,Z7160,Z187⟩,⟨(R u52 Z1005 52),(R Z4538 u56 56),(R Z7775 u99 99),(R u52 Z1005 52)⟩,⟨Z1657,Z5459,Z1657,Z1657⟩,⟨Z2633,Z6610,Z2633,Z2633⟩⟩,⟨⟨Z510,Z3649,Z7290,Z510⟩,⟨Z1199,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1199,Z1199⟩,⟨Z2043,(R Z5783 u56 56),Z2043,Z2043⟩,⟨Z2840,(R (R (R Z6780 u16 16) u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z691,Z3868,(R (R (R Z7421 u16 16) u21 21) u85 85),Z691⟩,⟨(R u91 Z1387 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2271 108),Z6071,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6902 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3276,(R Z7044 u99 99),(R u65 Z24 65)⟩,⟨(R Z878 u85 85),Z4306,(R (R (R Z7597 u21 21) u85 85) u99 99),(R Z878 u85 85)⟩,⟨Z1550,Z5342,Z1550,Z1550⟩,⟨(R (R Z2461 u16 16) u44 44),Z6398,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3456,(R Z7190 u16 16),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1041 u116 116),Z4614,Z7810,(R Z1041 u116 116)⟩,⟨Z1825,(R Z5503 u56 56),Z1825,Z1825⟩,⟨(R (R u52 Z2668 52) u56 56),Z6706,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨Z565,Z3708,(R (R Z7324 u21 21) u85 85),Z565⟩,⟨Z1240,(R (R Z4801 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u121 Z2106 121),(R Z5869 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2900,Z6803,Z2900,Z2900⟩⟩,⟨⟨Z712,(R (R Z4006 u8 8) u72 72),(R (R Z7460 u16 16) u99 99),Z712⟩,⟨(R u27 Z1403 27),(R Z4948 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),Z6139,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),Z6924,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3304,(R Z7077 u16 16),(R u65 Z64 65)⟩,⟨Z920,Z4390,(R (R Z7625 u21 21) u85 85),Z920⟩,⟨(R u91 Z1585 91),Z5383,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2478 108),(R (R Z6428 u21 21) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z352,Z3542,(R (R Z7215 u21 21) u85 85),Z352⟩,⟨Z1135,Z4670,Z1135,Z1135⟩,⟨(R u101 Z1895 101),(R Z5594 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2740 101),Z6734,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z606 108),Z3758,(R Z7364 u99 99),(R u108 Z606 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4825 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z5982,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u121 Z2935 121),(R Z6830 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z742,Z4086,(R (R Z7489 u21 21) u85 85),Z742⟩,⟨Z1483,Z5091,Z1483,Z1483⟩,⟨Z2358,Z6228,Z2358,Z2358⟩,⟨Z3175,(R Z6945 u16 16),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,(R (R Z7105 u21 21) u85 85),(R u1 Z104 1)⟩,⟨(R u91 Z964 91),Z4470,Z7675,(R u91 Z964 91)⟩,⟨Z1640,Z5411,Z1640,Z1640⟩,⟨Z2548,(R Z6500 u99 99),Z2548,Z2548⟩⟩,⟨⟨Z471,Z3591,(R Z7257 u99 99),Z471⟩,⟨Z1158,(R (R Z4741 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z5736,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2794,(R Z6755 u99 99),Z2794,Z2794⟩⟩,⟨⟨Z654,Z3817,(R Z7399 u16 16),Z654⟩,⟨Z1355,(R (R Z4853 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u108 Z2253 108),Z6040,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2956 57),Z6873,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z765,Z4147,Z7517,Z765⟩,⟨Z1510,Z5155,Z1510,Z1510⟩,⟨Z2385,Z6286,Z2385,Z2385⟩,⟨Z3202,(R (R Z6970 u21 21) u85 85),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3258,Z7022,(R u1 Z8 1)⟩,⟨(R Z824 u72 72),Z4254,(R (R Z7572 u21 21) u85 85),(R Z824 u72 72)⟩,⟨Z1538,Z5324,Z1538,Z1538⟩,⟨Z2430,(R (R Z6350 u21 21) u85 85),Z2430,Z2430⟩⟩,⟨⟨Z191,Z3420,Z7172,Z191⟩,⟨Z1016,Z4550,(R Z7786 u99 99),Z1016⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5469 u56 56),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6620,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3665,(R Z7299 u16 16),(R u27 Z518 27)⟩,⟨Z1203,(R (R Z4787 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R Z2059 u72 72) u102 102),Z5829,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2854,(R Z6785 u16 16),Z2854,Z2854⟩⟩,⟨⟨Z700,Z3881,(R Z7428 u16 16),Z700⟩,⟨(R u91 Z1391 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2275 108),Z6090,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3075 u44 44),Z6906,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3285 u56 56),Z7054,(R u65 Z29 65)⟩,⟨Z894,Z4326,(R (R (R Z7603 u21 21) u85 85) u99 99),Z894⟩,⟨(R u27 Z1554 27),(R Z5359 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,(R (R Z6405 u21 21) u85 85),Z2465,Z2465⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3483,(R Z7196 u16 16),(R (R Z296 u72 72) u102 102)⟩,⟨Z1108,Z4630,Z7817,Z1108⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z5538 u56 56),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z6718 u21 21) u85 85),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3722,(R (R Z7330 u21 21) u85 85),(R (R Z588 u16 16) u44 44)⟩,⟨Z1249,(R (R Z4807 u8 8) u72 72),Z1249,Z1249⟩,⟨Z2124,Z5954,Z2124,Z2124⟩,⟨(R Z2907 u116 116),(R (R Z6807 u21 21) u85 85),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z716,(R (R Z4018 u8 8) u72 72),(R Z7466 u16 16),Z716⟩,⟨(R u91 Z1423 91),Z5057,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,(R Z6174 u16 16),Z2329,Z2329⟩,⟨(R u121 Z3142 121),Z6930,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3313,Z7083,(R u98 (R u65 Z68 65) 98)⟩,⟨Z925,Z4426,(R (R Z7632 u21 21) u85 85),Z925⟩,⟨(R u91 Z1592 91),Z5395,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2485,(R (R Z6441 u21 21) u85 85),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z417 1),Z3550,(R (R Z7221 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1139,Z4682,Z1139,Z1139⟩,⟨(R u101 Z1902 101),Z5612,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2762,(R Z6739 u99 99),Z2762,Z2762⟩⟩,⟨⟨(R u108 Z610 108),Z3764,(R Z7369 u99 99),(R u108 Z610 108)⟩,⟨Z1324,(R (R Z4832 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u98 Z2163 98),Z5997,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2939 121),(R Z6851 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z751,Z4102,(R (R Z7495 u21 21) u85 85),Z751⟩,⟨(R Z1498 u85 85),(R Z5111 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2367,Z6248,Z2367,Z2367⟩,⟨Z3187,(R Z6950 u99 99),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,Z7116,(R u65 Z125 65)⟩,⟨(R u91 Z973 91),Z4486,(R Z7697 u99 99),(R u91 Z973 91)⟩,⟨Z1644,Z5421,Z1644,Z1644⟩,⟨(R u98 Z2573 98),(R Z6580 u99 99),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z480,Z3602,(R Z7263 u99 99),Z480⟩,⟨(R Z1174 u21 21),(R (R Z4754 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1988 101),(R Z5749 u56 56),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2803 u102 102),Z6761,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z669,Z3823,(R Z7405 u16 16),Z669⟩,⟨(R u27 Z1365 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),(R Z6044 u16 16),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2976 121),Z6885,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z771,Z4166,(R Z7536 u99 99),Z771⟩,⟨Z1514,Z5178,Z1514,Z1514⟩,⟨Z2392,(R (R (R Z6298 u16 16) u21 21) u85 85),Z2392,Z2392⟩,⟨Z3206,Z6979,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3263,Z7028,(R u1 Z15 1)⟩,⟨(R Z828 u72 72),Z4270,(R (R Z7577 u21 21) u85 85),(R Z828 u72 72)⟩,⟨Z1542,Z5333,Z1542,Z1542⟩,⟨Z2434,(R Z6366 u99 99),Z2434,Z2434⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3436,Z7177,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,Z4570,(R Z7794 u99 99),Z1027⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5491,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2651 52),Z6624,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3689,Z7309,(R u91 Z541 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4793 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R Z5848 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,(R Z6792 u16 16),Z2858,Z2858⟩⟩,⟨⟨Z704,(R (R Z3974 u8 8) u72 72),(R (R Z7435 u16 16) u99 99),Z704⟩,⟨(R u27 Z1395 27),(R (R Z4897 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6108,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3100 u116 116),Z6912,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3293,Z7062,(R u1 Z36 1)⟩,⟨Z904,Z4350,(R (R Z7609 u21 21) u85 85),Z904⟩,⟨(R u27 Z1564 27),Z5370,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2469,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2469,Z2469⟩⟩,⟨⟨(R Z322 u8 8),Z3493,(R Z7201 u16 16),(R Z322 u8 8)⟩,⟨Z1112,Z4650,Z7846,Z1112⟩,⟨(R u37 Z1878 37),Z5548,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2708 37),Z6725,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z592,Z3745,Z7340,Z592⟩,⟨(R Z1253 u72 72),(R (R Z4811 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 (R u98 Z2145 98) 108),Z5964,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R Z2911 u116 116),(R (R Z6813 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z720,(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z7477 u16 16),Z720⟩,⟨(R u91 Z1427 91),Z5081,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R (R Z6182 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u121 Z3150 121),(R Z6934 u16 16),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z7093,Z88⟩,⟨Z932,Z4442,(R Z7655 u99 99),Z932⟩,⟨Z1606,Z5402,Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R (R Z6448 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z441 65),Z3569,(R (R Z7226 u21 21) u85 85),(R u65 Z441 65)⟩,⟨(R Z1143 u85 85),Z4702,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1959 37),(R Z5649 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u38 38),Z6746,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z621,Z3803,Z7375,Z621⟩,⟨Z1331,(R (R Z4838 u8 8) u72 72),Z1331,Z1331⟩,⟨(R Z2193 u44 44),Z6006,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),Z6857,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z755,Z4118,(R (R Z7500 u21 21) u85 85),Z755⟩,⟨Z1502,Z5125,Z1502,Z1502⟩,⟨(R Z2376 u102 102),(R Z6260 u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3194,(R (R Z6959 u21 21) u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z149,Z3376,(R Z7140 u99 99),Z149⟩,⟨(R u91 Z982 91),Z4506,(R Z7703 u99 99),(R u91 Z982 91)⟩,⟨Z1649,Z5432,Z1649,Z1649⟩,⟨Z2585,(R Z6594 u99 99),Z2585,Z2585⟩⟩,⟨⟨Z497,Z3615,Z7269,Z497⟩,⟨Z1183,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1183,Z1183⟩,⟨(R Z2009 u99 99),Z5769,(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨Z2821,(R (R Z6766 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z677,Z3835,(R Z7410 u16 16),Z677⟩,⟨(R u91 Z1378 91),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2262 108),(R (R Z6051 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2980 121),Z6890,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z775,Z4182,Z7541,Z775⟩,⟨Z1518,Z5192,Z1518,Z1518⟩,⟨Z2401,(R Z6304 u16 16),Z2401,Z2401⟩,⟨Z3210,Z6990,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3268,Z7036,(R u65 Z19 65)⟩,⟨(R u1 Z840 1),Z4286,(R (R Z7583 u21 21) u85 85),(R u1 Z840 1)⟩,⟨Z1546,Z5337,Z1546,Z1546⟩,⟨Z2443,Z6371,Z2443,Z2443⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3443,Z7185,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1037 u116 116),Z4590,Z7805,(R Z1037 u116 116)⟩,⟨Z1788,Z5498,Z1788,Z1788⟩,⟨(R u52 Z2661 52),Z6666,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3694,Z7317,(R u91 Z555 91)⟩,⟨Z1232,(R (R Z4797 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u121 Z2093 121),(R Z5857 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2893,(R Z6797 u99 99),Z2893,Z2893⟩⟩,⟨⟨Z708,(R (R Z3990 u8 8) u72 72),(R (R Z7455 u16 16) u99 99),Z708⟩,⟨(R u27 Z1399 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),(R Z6134 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3111 57),(R (R Z6919 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3299,(R Z7070 u16 16),(R u1 Z41 1)⟩,⟨Z909,Z4370,(R (R Z7620 u21 21) u85 85),Z909⟩,⟨(R u27 Z1571 27),Z5377,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2473 108),(R (R Z6418 u21 21) u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z347 u72 72),Z3536,Z7207,(R Z347 u72 72)⟩,⟨(R Z1117 u21 21),(R Z4659 u56 56),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1882 37),Z5574,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2729 101),Z6730,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z600 108),Z3750,Z7348,(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4820 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u98 Z2152 98),(R Z5972 u16 16),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2931 121),(R Z6820 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,Z4058,(R Z7482 u16 16),Z724⟩,⟨Z1446,Z5085,Z1446,Z1446⟩,⟨(R Z2353 u38 38),(R Z6197 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3170,(R Z6940 u16 16),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3331,(R (R Z7099 u21 21) u85 85),(R u1 Z92 1)⟩,⟨(R u27 Z941 27),Z4458,Z7662,(R u27 Z941 27)⟩,⟨(R Z1627 u16 16),Z5407,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u121 Z2532 121),Z6464,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z455,Z3577,Z7236,Z455⟩,⟨Z1147,(R Z4715 u56 56),Z1147,Z1147⟩,⟨(R u37 Z1969 37),Z5691,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,Z6750,Z2784,Z2784⟩⟩,⟨⟨Z645,Z3811,Z7387,Z645⟩,⟨Z1347,(R (R Z4846 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2222 u99 99),Z6026,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2948 57),Z6862,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,Z4134,Z7507,Z760⟩,⟨Z1506,(R Z5144 u56 56),Z1506,Z1506⟩,⟨(R Z2380 u102 102),Z6264,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3198,(R (R Z6965 u21 21) u85 85),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3384,Z7146,(R Z164 u8 8)⟩,⟨(R u52 Z999 52),Z4522,(R Z7770 u99 99),(R u52 Z999 52)⟩,⟨Z1653,Z5443,Z1653,Z1653⟩,⟨Z2594,Z6606,Z2594,Z2594⟩⟩,⟨⟨Z506,Z3642,Z7280,Z506⟩,⟨(R Z1195 u85 85),(R (R Z4771 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5776,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2830 u56 56),Z6773,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z681,Z3854,(R (R (R Z7415 u16 16) u21 21) u85 85),Z681⟩,⟨(R u91 Z1382 91),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2266 108),(R Z6066 u99 99),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6898,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z807,Z4202,Z7552,Z807⟩,⟨Z1528,Z5315,Z1528,Z1528⟩,⟨Z2412,(R Z6326 u16 16),Z2412,Z2412⟩,⟨Z3239,(R Z7006 u99 99),Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3251,Z7013,(R u1 Z5 1)⟩,⟨Z816,Z4234,(R (R Z7567 u21 21) u85 85),Z816⟩,⟨Z1535,Z5321,Z1535,Z1535⟩,⟨Z2426,(R Z6345 u16 16),Z2426,Z2426⟩⟩,⟨⟨(R Z188 u72 72),Z3413,Z7161,(R Z188 u72 72)⟩,⟨(R u52 Z1007 52),(R Z4539 u56 56),(R Z7782 u99 99),(R u52 Z1007 52)⟩,⟨Z1658,(R Z5460 u56 56),Z1658,Z1658⟩,⟨(R (R Z2641 u99 99) u116 116),Z6611,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨Z511,Z3656,(R (R (R Z7294 u16 16) u21 21) u85 85),Z511⟩,⟨(R Z1200 u85 85),(R (R Z4784 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2045,(R Z5785 u56 56),Z2045,Z2045⟩,⟨Z2841,(R Z6781 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z694 u16 16),Z3875,(R (R (R Z7422 u16 16) u21 21) u85 85),(R Z694 u16 16)⟩,⟨(R u91 Z1388 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2272 108),Z6072,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6903,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3277,Z7045,(R u65 Z25 65)⟩,⟨Z883,Z4310,(R (R (R Z7599 u21 21) u85 85) u99 99),Z883⟩,⟨Z1551,(R Z5348 u56 56),Z1551,Z1551⟩,⟨(R u108 Z2462 108),(R (R Z6401 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3463,(R Z7191 u16 16),(R Z272 u38 38)⟩,⟨Z1095,Z4618,Z7811,Z1095⟩,⟨(R u52 Z1828 52),(R Z5504 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6710,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z567,Z3713,(R (R Z7326 u21 21) u85 85),Z567⟩,⟨Z1242,(R (R Z4802 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u121 Z2109 121),(R Z5870 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2901,Z6804,Z2901,Z2901⟩⟩,⟨⟨Z713,(R (R Z4010 u8 8) u72 72),(R Z7462 u16 16),Z713⟩,⟨(R u27 Z1404 27),(R Z4962 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),Z6158,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),Z6926,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3305,(R Z7079 u16 16),(R u98 (R u65 Z65 65) 98)⟩,⟨Z921,Z4402,(R (R Z7626 u21 21) u85 85),Z921⟩,⟨(R u91 Z1586 91),(R Z5386 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2479 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z406,Z3545,(R (R Z7216 u21 21) u85 85),Z406⟩,⟨Z1136,Z4671,Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z5596,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2748 u85 85),(R (R Z6735 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u108 Z607 108),Z3759,(R Z7365 u99 99),(R u108 Z607 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4826 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R u98 Z2158 98) 108),Z5986,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R u121 Z2936 121),Z6833,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z744,Z4090,(R (R Z7490 u21 21) u85 85),Z744⟩,⟨(R Z1494 u85 85),Z5092,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2361,(R Z6234 u16 16),Z2361,Z2361⟩,⟨Z3178,(R (R Z6946 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R (R Z7106 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),Z4474,Z7676,(R u91 Z967 91)⟩,⟨Z1641,(R Z5412 u56 56),Z1641,Z1641⟩,⟨(R u52 Z2552 52),(R Z6570 u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z472,Z3593,(R Z7259 u99 99),Z472⟩,⟨Z1168,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1974 37),Z5745,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2797,Z6756,Z2797,Z2797⟩⟩,⟨⟨Z665,Z3818,(R Z7400 u16 16),Z665⟩,⟨Z1356,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2254 108),(R Z6041 u16 16),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2973 121),Z6875,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z766,Z4150,(R Z7531 u99 99),Z766⟩,⟨Z1511,Z5156,Z1511,Z1511⟩,⟨Z2386,(R Z6294 u16 16),Z2386,Z2386⟩,⟨Z3203,(R Z6973 u99 99),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3259,Z7024,(R u1 Z9 1)⟩,⟨(R Z825 u72 72),Z4258,(R (R Z7573 u21 21) u85 85),(R Z825 u72 72)⟩,⟨Z1539,Z5325,Z1539,Z1539⟩,⟨Z2431,(R (R Z6351 u21 21) u85 85),Z2431,Z2431⟩⟩,⟨⟨(R Z192 u72 72),Z3432,(R Z7173 u16 16),(R Z192 u72 72)⟩,⟨Z1018,Z4554,(R Z7788 u99 99),Z1018⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5484 u56 56),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2646 u99 99),Z6621,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u27 Z522 27),Z3666,(R Z7301 u16 16),(R u27 Z522 27)⟩,⟨Z1206,(R (R Z4788 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2060 u72 72) u102 102),(R Z5834 u56 56),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2855,(R Z6787 u16 16),Z2855,Z2855⟩⟩,⟨⟨Z701,Z3883,(R Z7429 u16 16),Z701⟩,⟨(R u91 Z1392 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,Z6092,Z2276,Z2276⟩,⟨(R u108 Z3090 108),(R Z6908 u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3288 u56 56),(R (R Z7055 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z896,Z4334,(R (R (R Z7604 u21 21) u85 85) u99 99),Z896⟩,⟨(R u27 Z1558 27),Z5361,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2466 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3486,(R Z7197 u16 16),(R (R Z297 u72 72) u102 102)⟩,⟨Z1109,(R Z4634 u56 56),Z7835,Z1109⟩,⟨(R u98 Z1857 98),Z5540,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2700,Z6719,Z2700,Z2700⟩⟩,⟨⟨(R Z589 u44 44),Z3724,(R Z7334 u99 99),(R Z589 u44 44)⟩,⟨(R Z1250 u72 72),(R (R Z4808 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R Z2908 u116 116),(R (R (R Z6809 u21 21) u85 85) u99 99),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z717,(R (R Z4022 u8 8) u72 72),(R Z7467 u16 16),Z717⟩,⟨(R u91 Z1424 91),Z5075,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2333,(R Z6176 u16 16),Z2333,Z2333⟩,⟨(R u121 Z3143 121),Z6931,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3314,(R Z7086 u99 99),(R u65 Z69 65)⟩,⟨Z927,Z4430,(R Z7634 u99 99),Z927⟩,⟨(R u91 Z1596 91),(R Z5399 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2497 57),(R (R Z6442 u21 21) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u1 Z424 1),Z3551,(R (R Z7222 u21 21) u85 85),(R u1 Z424 1)⟩,⟨Z1140,Z4690,Z1140,Z1140⟩,⟨(R u101 Z1903 101),Z5636,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6740,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3794,Z7371,(R u108 Z611 108)⟩,⟨Z1327,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1327,Z1327⟩,⟨Z2170,Z5998,Z2170,Z2170⟩,⟨(R u121 Z2940 121),(R Z6853 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z752,(R Z4106 u56 56),(R (R Z7496 u21 21) u85 85),Z752⟩,⟨(R Z1499 u85 85),Z5115,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2368,Z6250,Z2368,Z2368⟩,⟨Z3188,Z6951,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R Z7119 u99 99),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),Z4494,(R Z7699 u99 99),(R u91 Z977 91)⟩,⟨Z1646,Z5426,Z1646,Z1646⟩,⟨Z2574,(R Z6582 u99 99),Z2574,Z2574⟩⟩,⟨⟨Z481,Z3603,(R Z7264 u99 99),Z481⟩,⟨Z1180,(R (R Z4756 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1998 101),Z5750,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2804 u102 102),Z6762,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z670,Z3824,(R Z7406 u16 16),Z670⟩,⟨(R u27 Z1369 27),(R (R Z4860 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2259 108),Z6046,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2977 121),Z6887,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z772,Z4170,(R Z7537 u99 99),Z772⟩,⟨Z1515,(R Z5179 u56 56),Z1515,Z1515⟩,⟨Z2394,(R (R (R Z6299 u16 16) u21 21) u85 85),Z2394,Z2394⟩,⟨Z3207,Z6980,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3264,Z7029,(R u1 Z16 1)⟩,⟨(R Z829 u72 72),Z4274,(R (R (R Z7579 u21 21) u85 85) u99 99),(R Z829 u72 72)⟩,⟨Z1543,Z5334,Z1543,Z1543⟩,⟨Z2435,(R Z6367 u99 99),Z2435,Z2435⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3437,(R Z7179 u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,(R Z4574 u56 56),(R Z7795 u99 99),Z1029⟩,⟨Z1773,Z5494,Z1773,Z1773⟩,⟨(R u52 Z2655 52),Z6626,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3690,(R Z7311 u99 99),(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4794 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u57 Z2080 57),(R Z5849 u56 56),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2887,(R (R Z6793 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z705,(R (R Z3978 u8 8) u72 72),(R Z7438 u16 16),Z705⟩,⟨(R u27 Z1396 27),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),(R Z6110 u16 16),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,Z6914,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3294,Z7065,(R u1 Z37 1)⟩,⟨Z905,(R Z4354 u56 56),(R (R Z7610 u21 21) u85 85),Z905⟩,⟨(R u27 Z1565 27),Z5371,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2470,(R (R (R Z6415 u21 21) u85 85) u99 99),Z2470,Z2470⟩⟩,⟨⟨(R Z323 u8 8),Z3495,(R (R Z7202 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1113,Z4654,Z1113,Z1113⟩,⟨(R u37 Z1879 37),Z5567,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2712 37),Z6726,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u108 Z595 108),Z3746,Z7341,(R u108 Z595 108)⟩,⟨Z1254,(R (R Z4812 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u108 Z2147 108),Z5966,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2928 57),(R (R Z6815 u21 21) u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z721,(R (R Z4038 u8 8) u72 72),(R Z7478 u16 16),Z721⟩,⟨(R u91 Z1428 91),Z5082,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,(R (R Z6183 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3155,(R Z6935 u16 16),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,(R (R Z7095 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z933,Z4446,(R Z7657 u99 99),Z933⟩,⟨Z1608,Z5403,Z1608,Z1608⟩,⟨(R u121 Z2523 121),(R Z6458 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3572,(R Z7229 u99 99),(R u65 Z443 65)⟩,⟨(R Z1144 u85 85),Z4706,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1960 37),Z5656,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6747,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z640,Z3805,Z7376,Z640⟩,⟨Z1332,(R (R Z4843 u8 8) u72 72),Z1332,Z1332⟩,⟨(R Z2194 u44 44),Z6010,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2944 121),Z6858,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z757,Z4122,(R Z7503 u99 99),Z757⟩,⟨Z1503,Z5127,Z1503,Z1503⟩,⟨(R Z2377 u102 102),Z6261,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3195,(R (R Z6960 u21 21) u85 85),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z161,Z3378,(R Z7142 u99 99),Z161⟩,⟨Z985,Z4510,(R Z7704 u99 99),Z985⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨(R u98 Z2586 98),(R Z6596 u99 99),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z498,Z3616,Z7270,Z498⟩,⟨Z1184,(R (R Z4765 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2011,(R Z5770 u56 56),Z2011,Z2011⟩,⟨Z2824,Z6768,Z2824,Z2824⟩⟩,⟨⟨Z678,Z3837,(R (R (R Z7411 u16 16) u21 21) u85 85),Z678⟩,⟨(R u91 Z1379 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2263 108),(R (R Z6052 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2981 121),(R Z6892 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,Z4186,Z7543,Z776⟩,⟨Z1519,(R Z5204 u56 56),Z1519,Z1519⟩,⟨Z2403,(R Z6308 u16 16),Z2403,Z2403⟩,⟨Z3211,(R Z7001 u99 99),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3270,(R Z7038 u16 16),(R u65 Z20 65)⟩,⟨(R Z852 u21 21),Z4290,(R (R Z7585 u21 21) u85 85),(R Z852 u21 21)⟩,⟨Z1547,Z5339,Z1547,Z1547⟩,⟨Z2449,Z6372,Z2449,Z2449⟩⟩,⟨⟨Z247,Z3446,Z7186,Z247⟩,⟨(R Z1038 u116 116),Z4594,Z7806,(R Z1038 u116 116)⟩,⟨Z1791,(R Z5499 u56 56),Z1791,Z1791⟩,⟨(R u52 Z2662 52),Z6684,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3696,(R (R Z7320 u21 21) u85 85),(R u91 Z557 91)⟩,⟨Z1234,(R (R Z4798 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u121 Z2096 121),(R Z5863 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2894,Z6798,Z2894,Z2894⟩⟩,⟨⟨Z709,(R (R Z3994 u8 8) u72 72),(R (R Z7456 u16 16) u99 99),Z709⟩,⟨(R u27 Z1400 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),(R Z6136 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z6920,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3300,(R (R Z7073 u16 16) u99 99),(R u1 Z43 1)⟩,⟨Z910,Z4374,(R (R Z7621 u21 21) u85 85),Z910⟩,⟨(R u27 Z1572 27),(R Z5378 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2474 108),(R (R Z6419 u21 21) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z348 u72 72),Z3538,Z7209,(R Z348 u72 72)⟩,⟨Z1132,Z4662,Z1132,Z1132⟩,⟨(R u37 Z1883 37),Z5578,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2732 101),Z6731,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z602,Z3754,Z7350,Z602⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4821 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u98 Z2154 98) 108),Z5974,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨(R u121 Z2932 121),Z6821,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z735,Z4070,(R Z7486 u16 16),Z735⟩,⟨(R Z1469 u21 21),Z5086,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2354 u38 38),(R Z6198 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3172,(R Z6941 u16 16),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3333,(R (R Z7101 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R u27 Z945 27),Z4462,Z7664,(R u27 Z945 27)⟩,⟨(R Z1629 u16 16),(R Z5408 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2537 u97 97),(R Z6497 u99 99),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z459,Z3578,(R Z7239 u99 99),Z459⟩,⟨Z1148,(R Z4718 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z5712,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2788,(R (R Z6751 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨Z647,Z3813,Z7389,Z647⟩,⟨Z1349,(R (R Z4847 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u108 Z2250 108),Z6030,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2949 57),Z6869,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z761,Z4138,Z7509,Z761⟩,⟨Z1507,Z5146,Z1507,Z1507⟩,⟨(R Z2381 u102 102),Z6269,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3199,(R (R Z6966 u21 21) u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3385,Z7149,(R Z166 u8 8)⟩,⟨Z1001,Z4526,(R Z7771 u99 99),Z1001⟩,⟨Z1654,Z5449,Z1654,Z1654⟩,⟨(R u52 Z2597 52),Z6607,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z507,Z3644,Z7281,Z507⟩,⟨(R Z1196 u85 85),(R (R Z4773 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5779 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2834,Z6774,Z2834,Z2834⟩⟩,⟨⟨Z688,Z3860,(R (R (R Z7417 u16 16) u21 21) u85 85),Z688⟩,⟨(R u91 Z1383 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2267 108),(R Z6068 u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6899,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z809,Z4210,Z7555,Z809⟩,⟨Z1529,Z5316,Z1529,Z1529⟩,⟨Z2414,(R Z6328 u16 16),Z2414,Z2414⟩,⟨Z3240,(R Z7007 u99 99),Z3240,Z3240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3252,Z7014,(R u1 Z6 1)⟩,⟨Z819,Z4242,(R (R (R Z7569 u21 21) u85 85) u99 99),Z819⟩,⟨Z1536,Z5322,Z1536,Z1536⟩,⟨Z2427,(R Z6347 u16 16),Z2427,Z2427⟩⟩,⟨⟨(R Z189 u72 72),Z3415,Z7165,(R Z189 u72 72)⟩,⟨(R u52 Z1008 52),Z4542,(R Z7784 u99 99),(R u52 Z1008 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5462,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2642 u116 116),Z6612,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z512,Z3661,(R Z7296 u16 16),Z512⟩,⟨Z1201,(R (R Z4785 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2054,Z5786,Z2054,Z2054⟩,⟨Z2849,(R Z6782 u16 16),Z2849,Z2849⟩⟩,⟨⟨Z698,Z3879,(R (R Z7425 u16 16) u99 99),Z698⟩,⟨(R u91 Z1389 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2273 108),Z6082,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6904 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3280,Z7050,(R u65 Z26 65)⟩,⟨Z887,Z4318,(R (R (R Z7600 u21 21) u85 85) u99 99),Z887⟩,⟨Z1552,Z5350,Z1552,Z1552⟩,⟨Z2463,(R (R Z6402 u21 21) u85 85),Z2463,Z2463⟩⟩,⟨⟨(R Z294 u72 72),Z3465,(R (R Z7193 u16 16) u99 99),(R Z294 u72 72)⟩,⟨Z1106,Z4622,Z7815,Z1106⟩,⟨(R u52 Z1837 52),(R Z5505 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6716 u16 16),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z579,Z3716,(R (R Z7327 u21 21) u85 85),Z579⟩,⟨Z1245,(R (R Z4803 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2112 u97 97),(R Z5871 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2905,Z6805,Z2905,Z2905⟩⟩,⟨⟨Z714,(R (R Z4011 u8 8) u72 72),(R Z7463 u16 16),Z714⟩,⟨(R u91 Z1421 91),(R Z4975 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z6162,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),Z6927,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3308,(R Z7081 u16 16),(R u65 Z66 65)⟩,⟨Z922,Z4414,(R (R Z7630 u21 21) u85 85),Z922⟩,⟨(R u91 Z1590 91),Z5388,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2480 108),(R (R Z6438 u21 21) u85 85),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u1 Z411 1),Z3546,(R (R (R Z7218 u21 21) u85 85) u99 99),(R u1 Z411 1)⟩,⟨Z1137,Z4674,Z1137,Z1137⟩,⟨(R u101 Z1897 101),Z5601,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2753,Z6736,Z2753,Z2753⟩⟩,⟨⟨Z608,Z3760,(R Z7367 u99 99),Z608⟩,⟨Z1307,(R (R Z4827 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u98 Z2160 98),(R Z5994 u99 99),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2937 121),(R Z6848 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4094,(R (R (R Z7492 u21 21) u85 85) u99 99),(R Z747 u16 16)⟩,⟨(R Z1495 u85 85),(R Z5098 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2362,(R (R Z6242 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3180,Z6947,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R Z7109 u99 99),(R u65 Z116 65)⟩,⟨(R u91 Z970 91),Z4478,Z7680,(R u91 Z970 91)⟩,⟨Z1642,(R Z5413 u56 56),Z1642,Z1642⟩,⟨(R u52 Z2554 52),(R Z6572 u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z475,Z3596,(R Z7260 u99 99),Z475⟩,⟨(R Z1169 u21 21),(R (R Z4749 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1986 101),(R Z5747 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2800 u102 102),Z6758,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z666,Z3820,(R (R Z7402 u16 16) u99 99),Z666⟩,⟨Z1357,(R (R Z4856 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u108 Z2255 108),(R Z6042 u16 16),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2974 121),Z6877,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z768,Z4154,(R Z7533 u99 99),Z768⟩,⟨Z1512,(R Z5174 u56 56),Z1512,Z1512⟩,⟨Z2388,(R Z6296 u16 16),Z2388,Z2388⟩,⟨Z3204,Z6974,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3260,Z7025,(R u1 Z10 1)⟩,⟨Z826,Z4262,(R (R Z7575 u21 21) u85 85),Z826⟩,⟨Z1540,Z5326,Z1540,Z1540⟩,⟨Z2432,Z6358,Z2432,Z2432⟩⟩,⟨⟨(R Z193 u72 72),Z3433,Z7174,(R Z193 u72 72)⟩,⟨Z1021,Z4558,(R Z7789 u99 99),Z1021⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5489,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2649 52),Z6622,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u27 Z524 27),Z3668,(R (R Z7307 u21 21) u85 85),(R u27 Z524 27)⟩,⟨(R Z1222 u8 8),(R (R Z4789 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2061 u72 72) u102 102),Z5846,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2856,(R Z6788 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z702,Z3884,(R Z7431 u16 16),Z702⟩,⟨(R u91 Z1393 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),Z6094,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3094 108),Z6909,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3291,(R Z7059 u99 99),(R (R u65 Z34 65) u97 97)⟩,⟨Z898,Z4342,(R (R Z7606 u21 21) u85 85),Z898⟩,⟨(R u27 Z1559 27),Z5366,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2467 108),(R (R Z6408 u21 21) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z300,Z3489,(R Z7199 u16 16),Z300⟩,⟨Z1110,Z4642,Z7840,Z1110⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5545,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R u37 Z2703 37),(R Z6722 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3742,Z7335,(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1251 u72 72),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2140 u44 44),Z5960,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2909,(R (R Z6810 u21 21) u85 85),Z2909,Z2909⟩⟩,⟨⟨Z718,(R (R Z4026 u8 8) u72 72),(R Z7474 u16 16),Z718⟩,⟨(R u91 Z1425 91),Z5078,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,Z6178,Z2341,Z2341⟩,⟨(R u121 Z3144 121),(R Z6932 u16 16),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3315,Z7087,(R u98 (R u65 Z70 65) 98)⟩,⟨Z930,Z4434,(R Z7652 u99 99),Z930⟩,⟨(R u91 Z1597 91),Z5400,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2503 57),(R (R Z6444 u21 21) u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z429,Z3563,(R (R Z7224 u21 21) u85 85),Z429⟩,⟨Z1141,(R Z4693 u56 56),Z1141,Z1141⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z5643 u56 56),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6742,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z612,Z3795,Z7372,Z612⟩,⟨Z1329,(R (R Z4835 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2181,Z5999,Z2181,Z2181⟩,⟨(R u121 Z2941 121),(R Z6854 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z753,(R Z4107 u56 56),(R (R Z7498 u21 21) u85 85),Z753⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨Z2371,Z6252,Z2371,Z2371⟩,⟨Z3192,Z6953,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3373,(R Z7137 u99 99),(R Z139 u99 99)⟩,⟨(R u91 Z979 91),(R Z4498 u56 56),(R Z7700 u99 99),(R u91 Z979 91)⟩,⟨Z1647,Z5428,Z1647,Z1647⟩,⟨(R u98 Z2577 98),(R Z6584 u99 99),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z484,Z3613,Z7266,Z484⟩,⟨Z1181,(R (R Z4757 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1999 101),Z5752,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2805 u102 102),Z6763,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z671,Z3825,(R Z7408 u16 16),Z671⟩,⟨(R u27 Z1372 27),(R (R Z4861 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2260 108),(R (R Z6049 u21 21) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2978 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z773,(R Z4174 u56 56),(R Z7538 u99 99),Z773⟩,⟨Z1516,Z5180,Z1516,Z1516⟩,⟨Z2395,(R (R (R Z6300 u16 16) u21 21) u85 85),Z2395,Z2395⟩,⟨Z3208,(R Z6983 u99 99),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3265,Z7034,(R u1 Z17 1)⟩,⟨Z830,Z4278,(R (R Z7580 u21 21) u85 85),Z830⟩,⟨Z1544,Z5335,Z1544,Z1544⟩,⟨Z2437,(R Z6368 u99 99),Z2437,Z2437⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3439,Z7180,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1032,Z4582,(R Z7796 u99 99),Z1032⟩,⟨Z1786,(R Z5495 u56 56),Z1786,Z1786⟩,⟨(R u52 Z2656 52),Z6628,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3691,Z7312,(R u91 Z550 91)⟩,⟨Z1228,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1228,Z1228⟩,⟨(R u57 Z2083 57),(R Z5853 u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2888,Z6794,Z2888,Z2888⟩⟩,⟨⟨Z706,(R (R Z3982 u8 8) u72 72),(R Z7441 u16 16),Z706⟩,⟨(R u27 Z1397 27),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z6114,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),Z6915,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3295,(R Z7068 u16 16),(R u1 Z38 1)⟩,⟨Z906,Z4358,(R (R Z7611 u21 21) u85 85),Z906⟩,⟨(R u27 Z1566 27),Z5372,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2471,Z2471⟩⟩,⟨⟨(R Z324 u8 8),Z3496,Z7204,(R Z324 u8 8)⟩,⟨Z1114,(R Z4657 u56 56),Z1114,Z1114⟩,⟨(R u37 Z1880 37),(R Z5568 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),Z6728,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z596,Z3747,(R Z7344 u99 99),Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4816 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u98 Z2148 98),Z5968,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2929 57),(R (R Z6816 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z722,(R (R Z4042 u8 8) u72 72),(R Z7480 u16 16),Z722⟩,⟨(R u91 Z1429 91),Z5083,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),(R (R Z6184 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3158,(R (R Z6937 u16 16) u99 99),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,(R (R Z7096 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z934,Z4450,(R Z7658 u99 99),Z934⟩,⟨Z1617,(R Z5404 u56 56),Z1617,Z1617⟩,⟨(R u121 Z2525 121),(R Z6460 u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3574,Z7230,(R u65 Z447 65)⟩,⟨(R Z1145 u85 85),(R Z4710 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),Z5661,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,Z6748,Z2780,Z2780⟩⟩,⟨⟨Z642,Z3809,Z7385,Z642⟩,⟨Z1344,(R (R Z4844 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2197 108),Z6018,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2945 121),Z6860,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z758,Z4126,Z7504,Z758⟩,⟨Z1504,(R Z5134 u56 56),Z1504,Z1504⟩,⟨Z2378,Z6262,Z2378,Z2378⟩,⟨Z3196,(R (R (R Z6962 u21 21) u85 85) u99 99),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3380,(R Z7143 u99 99),(R Z162 u8 8)⟩,⟨Z989,Z4514,Z7720,Z989⟩,⟨Z1651,(R Z5439 u56 56),Z1651,Z1651⟩,⟨(R u98 Z2587 98),(R Z6598 u99 99),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z501,Z3619,Z7271,Z501⟩,⟨Z1193,(R (R Z4766 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2016,Z5774,Z2016,Z2016⟩,⟨(R Z2827 u56 56),(R Z6770 u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z679,Z3839,(R (R (R Z7412 u16 16) u21 21) u85 85),Z679⟩,⟨(R u91 Z1380 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),Z6056,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2982 121),Z6893,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z804,Z4190,Z7544,Z804⟩,⟨Z1525,Z5313,Z1525,Z1525⟩,⟨Z2406,(R (R Z6316 u16 16) u99 99),Z2406,Z2406⟩,⟨Z3219,(R Z7003 u99 99),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3271,Z7039,(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z4294,(R (R Z7586 u21 21) u85 85),(R u65 Z859 65)⟩,⟨Z1548,Z5340,Z1548,Z1548⟩,⟨(R (R Z2457 u16 16) u44 44),Z6390,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3447,(R Z7188 u16 16),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1039 u116 116),Z4602,Z7807,(R Z1039 u116 116)⟩,⟨Z1818,Z5500,Z1818,Z1818⟩,⟨(R u52 Z2663 52),Z6702,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3706,(R (R Z7321 u21 21) u85 85),(R u91 Z558 91)⟩,⟨Z1236,(R (R Z4799 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u121 Z2100 121),(R Z5865 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2895,Z6800,Z2895,Z2895⟩⟩,⟨⟨Z710,(R (R Z3998 u8 8) u72 72),(R (R Z7458 u16 16) u99 99),Z710⟩,⟨(R u27 Z1401 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z6137,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),Z6921,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3301,(R Z7074 u16 16),(R u65 Z62 65)⟩,⟨Z913,Z4382,(R (R Z7622 u21 21) u85 85),Z913⟩,⟨(R u91 Z1580 91),Z5379,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2476,(R (R Z6420 u21 21) u85 85),Z2476,Z2476⟩⟩,⟨⟨(R Z349 u72 72),Z3539,Z7210,(R Z349 u72 72)⟩,⟨Z1133,Z4666,Z1133,Z1133⟩,⟨(R u37 Z1885 37),Z5587,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),Z6732,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z603,Z3756,Z7351,Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2155 108),(R (R Z5978 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2933 121),Z6823,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z738,Z4078,(R Z7487 u16 16),Z738⟩,⟨Z1476,Z5089,Z1476,Z1476⟩,⟨(R Z2355 u38 38),Z6202,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3173,(R Z6943 u16 16),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,(R (R Z7102 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R u27 Z951 27),Z4463,Z7665,(R u27 Z951 27)⟩,⟨(R Z1631 u16 16),Z5409,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2541,(R Z6498 u99 99),Z2541,Z2541⟩⟩,⟨⟨Z460,Z3579,Z7242,Z460⟩,⟨Z1154,Z4726,Z1154,Z1154⟩,⟨(R u37 Z1971 37),Z5715,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2790,Z6752,Z2790,Z2790⟩⟩,⟨⟨Z648,Z3814,Z7395,Z648⟩,⟨Z1350,(R (R Z4849 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u108 Z2251 108),Z6032,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2950 57),Z6871,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z763,Z4142,(R Z7513 u99 99),Z763⟩,⟨Z1508,Z5152,Z1508,Z1508⟩,⟨Z2382,Z6271,Z2382,Z2382⟩,⟨Z3200,(R (R Z6968 u21 21) u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3388,Z7150,(R Z167 u8 8)⟩,⟨(R u52 Z1002 52),Z4530,(R Z7773 u99 99),(R u52 Z1002 52)⟩,⟨Z1655,(R Z5450 u56 56),Z1655,Z1655⟩,⟨(R u52 Z2600 52),Z6608,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z508,Z3645,Z7282,Z508⟩,⟨(R Z1197 u85 85),(R (R Z4775 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5780,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2837,Z6776,Z2837,Z2837⟩⟩,⟨⟨Z689,Z3861,(R (R (R Z7418 u16 16) u21 21) u85 85),Z689⟩,⟨(R u91 Z1384 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2268 108),Z6069,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6900,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z810,Z4214,Z7556,Z810⟩,⟨Z1530,Z5317,Z1530,Z1530⟩,⟨Z2416,(R Z6330 u16 16),Z2416,Z2416⟩,⟨Z3245,(R Z7008 u99 99),Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3257,Z7015,(R u1 Z7 1)⟩,⟨Z822,Z4250,(R (R Z7570 u21 21) u85 85),Z822⟩,⟨Z1537,(R Z5323 u56 56),Z1537,Z1537⟩,⟨Z2429,(R Z6348 u16 16),Z2429,Z2429⟩⟩,⟨⟨(R Z190 u72 72),Z3417,Z7171,(R Z190 u72 72)⟩,⟨(R u52 Z1009 52),Z4546,(R Z7785 u99 99),(R u52 Z1009 52)⟩,⟨(R u98 Z1752 98),Z5468,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6618,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3663,(R (R Z7298 u16 16) u99 99),(R u27 Z515 27)⟩,⟨Z1202,(R (R Z4786 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2058 u102 102),(R Z5813 u56 56),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2853,(R (R Z6784 u16 16) u99 99),Z2853,Z2853⟩⟩,⟨⟨Z699,Z3880,(R Z7426 u16 16),Z699⟩,⟨(R u91 Z1390 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2274 108),Z6084,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3052,Z6905,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3283,Z7051,(R u65 Z28 65)⟩,⟨Z888,Z4322,(R (R (R Z7602 u21 21) u85 85) u99 99),Z888⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨Z2464,(R (R Z6403 u21 21) u85 85),Z2464,Z2464⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3477,(R Z7194 u16 16),(R (R Z295 u72 72) u102 102)⟩,⟨Z1107,Z4626,Z7816,Z1107⟩,⟨(R (R Z1840 u34 34) u44 44),Z5507,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6717,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3719,(R (R Z7329 u21 21) u85 85),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1248 u72 72),(R (R Z4806 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2117,Z5879,Z2117,Z2117⟩,⟨(R Z2906 u116 116),(R (R Z6806 u21 21) u85 85),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z715,(R (R Z4014 u8 8) u72 72),(R Z7465 u16 16),Z715⟩,⟨(R u91 Z1422 91),(R Z5053 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,Z6166,Z2325,Z2325⟩,⟨(R u121 Z3138 121),Z6929,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3311,(R (R Z7082 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z924,Z4422,(R (R Z7631 u21 21) u85 85),Z924⟩,⟨(R u91 Z1591 91),(R Z5393 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2481,(R (R Z6440 u21 21) u85 85),Z2481,Z2481⟩⟩,⟨⟨(R u1 Z415 1),Z3547,(R (R Z7219 u21 21) u85 85),(R u1 Z415 1)⟩,⟨Z1138,(R Z4678 u56 56),Z1138,Z1138⟩,⟨(R u101 Z1901 101),Z5606,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2760,Z6737,Z2760,Z2760⟩⟩,⟨⟨(R u108 Z609 108),Z3763,(R Z7368 u99 99),(R u108 Z609 108)⟩,⟨Z1321,(R (R Z4828 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u98 Z2161 98),(R Z5996 u99 99),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2938 121),(R Z6850 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4098,(R (R Z7493 u21 21) u85 85),(R Z749 u16 16)⟩,⟨Z1496,Z5100,Z1496,Z1496⟩,⟨Z2365,(R (R Z6244 u21 21) u85 85),Z2365,Z2365⟩,⟨Z3186,Z6948,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,Z7110,(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z4482,Z7685,(R u91 Z971 91)⟩,⟨Z1643,(R Z5414 u56 56),Z1643,Z1643⟩,⟨Z2559,(R Z6578 u99 99),Z2559,Z2559⟩⟩,⟨⟨Z478,Z3599,(R Z7262 u99 99),Z478⟩,⟨(R Z1170 u21 21),(R (R Z4753 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1987 101),(R Z5748 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2802 u102 102),Z6759,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z668,Z3821,(R Z7403 u16 16),Z668⟩,⟨Z1358,(R (R Z4857 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u108 Z2257 108),(R Z6043 u16 16),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2975 121),Z6884,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z770,Z4162,(R Z7534 u99 99),Z770⟩,⟨Z1513,Z5177,Z1513,Z1513⟩,⟨Z2389,(R (R (R Z6297 u16 16) u21 21) u85 85),Z2389,Z2389⟩,⟨Z3205,Z6977,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3262,Z7026,(R u1 Z11 1)⟩,⟨(R Z827 u72 72),Z4266,(R (R Z7576 u21 21) u85 85),(R Z827 u72 72)⟩,⟨Z1541,Z5327,Z1541,Z1541⟩,⟨Z2433,(R Z6365 u99 99),Z2433,Z2433⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3434,(R (R Z7175 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,Z4562,(R Z7790 u99 99),Z1026⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5490 u56 56),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2650 52),Z6623,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3670,Z7308,(R u27 Z531 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4792 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z5847 u56 56),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2857,(R Z6790 u16 16),Z2857,Z2857⟩⟩,⟨⟨Z703,Z3891,(R Z7432 u16 16),Z703⟩,⟨Z1394,(R (R Z4895 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u37 Z2281 37),Z6096,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u108 Z3097 108),Z6911,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨Z35,Z3292,Z7060,Z35⟩,⟨Z901,Z4346,(R (R Z7607 u21 21) u85 85),Z901⟩,⟨(R u27 Z1560 27),(R Z5369 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2468 108),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z320,Z3491,(R Z7200 u16 16),Z320⟩,⟨Z1111,Z4646,Z7842,Z1111⟩,⟨(R u108 Z1862 108),Z5546,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u37 Z2706 37),Z6723,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3743,Z7337,(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1252 u72 72),(R (R Z4810 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2144 108),Z5963,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2910 u116 116),(R (R Z6812 u21 21) u85 85),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z719,(R (R Z4030 u8 8) u72 72),(R Z7476 u16 16),Z719⟩,⟨(R u91 Z1426 91),Z5079,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R (R Z6181 u21 21) u85 85),Z2342,Z2342⟩,⟨(R u121 Z3149 121),(R (R (R Z6933 u16 16) u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3316,Z7089,(R u98 (R u65 Z71 65) 98)⟩,⟨Z931,Z4438,(R Z7654 u99 99),Z931⟩,⟨(R u91 Z1598 91),Z5401,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R (R Z6446 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z437 65),Z3564,(R (R Z7225 u21 21) u85 85),(R u65 Z437 65)⟩,⟨(R Z1142 u85 85),(R Z4694 u56 56),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,(R Z5648 u56 56),Z1958,Z1958⟩,⟨(R (R Z2777 u38 38) u56 56),Z6745,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z618,Z3799,Z7374,Z618⟩,⟨Z1330,(R (R Z4836 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2188,Z6000,Z2188,Z2188⟩,⟨(R u121 Z2942 121),(R Z6855 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z754,Z4114,(R (R Z7499 u21 21) u85 85),Z754⟩,⟨Z1501,(R Z5123 u56 56),Z1501,Z1501⟩,⟨Z2374,(R Z6258 u99 99),Z2374,Z2374⟩,⟨Z3193,Z6954,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z141,Z3375,(R Z7139 u99 99),Z141⟩,⟨(R u91 Z980 91),Z4502,(R Z7702 u99 99),(R u91 Z980 91)⟩,⟨Z1648,Z5431,Z1648,Z1648⟩,⟨(R u98 Z2584 98),(R Z6590 u99 99),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z492,Z3614,Z7267,Z492⟩,⟨Z1182,(R (R Z4761 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z2000 101),Z5763,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,Z6765,Z2806,Z2806⟩⟩,⟨⟨Z676,Z3830,(R Z7409 u16 16),Z676⟩,⟨(R u27 Z1377 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2261 108),(R (R Z6050 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2979 121),Z6889,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z774,Z4178,Z7540,Z774⟩,⟨Z1517,Z5184,Z1517,Z1517⟩,⟨Z2398,(R Z6301 u16 16),Z2398,Z2398⟩,⟨Z3209,Z6986,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3267,Z7035,(R u1 Z18 1)⟩,⟨(R u1 Z833 1),Z4282,(R (R Z7582 u21 21) u85 85),(R u1 Z833 1)⟩,⟨Z1545,(R Z5336 u56 56),Z1545,Z1545⟩,⟨Z2438,Z6370,Z2438,Z2438⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3441,Z7182,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1036,Z4586,Z7803,Z1036⟩,⟨Z1787,Z5496,Z1787,Z1787⟩,⟨(R u52 Z2657 52),Z6664,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3692,Z7314,(R u91 Z554 91)⟩,⟨Z1231,(R (R Z4796 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2086,Z5854,Z2086,Z2086⟩,⟨Z2889,Z6795,Z2889,Z2889⟩⟩,⟨⟨Z707,(R (R Z3986 u8 8) u72 72),(R (R Z7453 u16 16) u99 99),Z707⟩,⟨(R u27 Z1398 27),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),(R (R Z6118 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3110 57),(R Z6917 u16 16),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3297,(R (R (R Z7069 u16 16) u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z908,Z4366,(R (R Z7618 u21 21) u85 85),Z908⟩,⟨(R u27 Z1570 27),Z5376,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2472 108),(R (R Z6417 u21 21) u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z326,Z3531,(R Z7206 u99 99),Z326⟩,⟨Z1115,(R Z4658 u56 56),Z1115,Z1115⟩,⟨(R u37 Z1881 37),Z5572,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2722 u21 21),Z6729,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u108 Z598 108),Z3749,Z7347,(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4819 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2150,(R Z5970 u16 16),Z2150,Z2150⟩,⟨(R u121 Z2930 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z723,(R (R Z4046 u8 8) u72 72),(R Z7481 u16 16),Z723⟩,⟨(R u91 Z1430 91),(R Z5084 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),Z6190,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3166,(R Z6938 u16 16),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R (R (R Z7098 u21 21) u85 85) u99 99),(R u1 Z91 1)⟩,⟨Z935,(R Z4454 u56 56),Z7661,Z935⟩,⟨Z1621,Z5405,Z1621,Z1621⟩,⟨(R u121 Z2529 121),Z6462,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3575,Z7232,(R u65 Z450 65)⟩,⟨(R Z1146 u85 85),(R Z4714 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),Z5667,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2781,(R Z6749 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z643,Z3810,Z7386,Z643⟩,⟨Z1345,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2203 108),Z6022,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2947 57),Z6861,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z759,Z4130,Z7506,Z759⟩,⟨Z1505,Z5136,Z1505,Z1505⟩,⟨(R Z2379 u102 102),Z6263,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3197,(R (R Z6963 u21 21) u85 85),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3382,(R Z7144 u99 99),(R Z163 u8 8)⟩,⟨Z995,Z4518,Z7721,Z995⟩,⟨Z1652,Z5441,Z1652,Z1652⟩,⟨(R Z2589 u116 116),Z6605,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z504,Z3620,Z7278,Z504⟩,⟨Z1194,(R (R Z4768 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5775 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R Z2829 u56 56),Z6771,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z680,Z3841,(R (R (R (R Z7414 u16 16) u21 21) u85 85) u99 99),Z680⟩,⟨(R u91 Z1381 91),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2265 108),Z6058,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6896,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z806,Z4194,Z7545,Z806⟩,⟨Z1526,Z5314,Z1526,Z1526⟩,⟨Z2411,(R Z6320 u16 16),Z2411,Z2411⟩,⟨Z3234,(R Z7004 u99 99),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,(R (R Z7040 u21 21) u85 85),(R u65 Z22 65)⟩,⟨(R u65 Z866 65),(R Z4298 u56 56),(R (R Z7587 u21 21) u85 85),(R u65 Z866 65)⟩,⟨Z1549,Z5341,Z1549,Z1549⟩,⟨(R (R Z2460 u16 16) u44 44),Z6394,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3449,(R (R (R Z7189 u16 16) u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1040 u116 116),(R Z4606 u56 56),Z7809,(R Z1040 u116 116)⟩,⟨(R u52 Z1824 52),Z5502,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2667 52),Z6704,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z560,Z3707,(R (R (R Z7323 u21 21) u85 85) u99 99),Z560⟩,⟨Z1238,(R (R Z4800 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u121 Z2102 121),Z5866,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2899,Z6801,Z2899,Z2899⟩⟩,⟨⟨Z711,(R (R Z4002 u8 8) u72 72),(R (R Z7459 u16 16) u99 99),Z711⟩,⟨(R u27 Z1402 27),(R Z4917 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z6138,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3123 57),(R Z6923 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3303,(R Z7076 u16 16),(R u65 Z63 65)⟩,⟨Z916,Z4386,(R (R Z7624 u21 21) u85 85),Z916⟩,⟨(R u91 Z1584 91),Z5380,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,(R (R Z6426 u21 21) u85 85),Z2477,Z2477⟩⟩,⟨⟨(R Z350 u72 72),Z3540,Z7213,(R Z350 u72 72)⟩,⟨Z1134,Z4667,Z1134,Z1134⟩,⟨(R (R u37 Z1888 37) u38 38),Z5591,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2738 101),(R Z6733 u16 16),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z604 108),Z3757,(R Z7362 u99 99),(R u108 Z604 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4823 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2156 108),(R (R Z5980 u21 21) u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2934 121),Z6826,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z739,Z4082,(R Z7488 u16 16),Z739⟩,⟨Z1477,Z5090,Z1477,Z1477⟩,⟨Z2356,Z6204,Z2356,Z2356⟩,⟨Z3174,(R Z6944 u16 16),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R (R Z7104 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R u27 Z954 27),Z4466,Z7673,(R u27 Z954 27)⟩,⟨Z1635,Z5410,Z1635,Z1635⟩,⟨(R u52 Z2542 52),(R Z6499 u99 99),(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨Z462,Z3589,Z7246,Z462⟩,⟨Z1156,Z4730,Z1156,Z1156⟩,⟨(R u37 Z1972 37),(R Z5734 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2792,Z6753,Z2792,Z2792⟩⟩,⟨⟨Z650,Z3816,(R (R (R Z7398 u16 16) u21 21) u85 85),Z650⟩,⟨Z1354,(R (R Z4852 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u108 Z2252 108),Z6038,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2952 57),Z6872,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4146,Z7516,Z764⟩,⟨Z1509,Z5154,Z1509,Z1509⟩,⟨Z2383,Z6284,Z2383,Z2383⟩,⟨Z3201,(R (R Z6969 u21 21) u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z177,Z3390,Z7151,Z177⟩,⟨Z1003,Z4534,(R Z7774 u99 99),Z1003⟩,⟨Z1656,Z5452,Z1656,Z1656⟩,⟨(R u52 Z2604 52),Z6609,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z509,Z3647,Z7285,Z509⟩,⟨(R Z1198 u85 85),(R (R Z4776 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5781,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2839,(R Z6779 u16 16),Z2839,Z2839⟩⟩,⟨⟨Z690,Z3866,(R (R (R Z7420 u16 16) u21 21) u85 85),Z690⟩,⟨(R u91 Z1385 91),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2270 108),Z6070,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6901,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z813,Z4222,Z7558,Z813⟩,⟨Z1533,Z5318,Z1533,Z1533⟩,⟨Z2418,(R Z6332 u16 16),Z2418,Z2418⟩,⟨Z3246,Z7010,Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39245 ok39245)
