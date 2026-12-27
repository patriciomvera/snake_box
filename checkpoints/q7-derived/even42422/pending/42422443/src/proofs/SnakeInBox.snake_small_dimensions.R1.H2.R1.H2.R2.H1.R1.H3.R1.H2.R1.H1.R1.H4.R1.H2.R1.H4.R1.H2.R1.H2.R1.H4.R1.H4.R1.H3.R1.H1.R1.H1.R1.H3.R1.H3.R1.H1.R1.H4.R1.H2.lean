import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s24474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351119769646) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 999897532962947084) (lf 12416524425) (lf 12416524425)) (node (lf 1827023) (lf 8117450174931155845132) (lf 1827023) (lf 1827023)) (lf 68726792364093)) (node (node (lf 756688309476966532) (lf 6862963500321660567580) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93696104730989123072213014) (lf 98417029005344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 8117459183229922230286) (lf 14832853203) (lf 14832853203)) (lf 3375401)) (node (node (lf 102815008792731) (lf 9297996777246626889772) (lf 102815008792731) (lf 102815008792731)) (node (lf 95507501207548606221221916) (lf 12013535342) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838113) (lf 1048684) (lf 8657838113) (lf 8657838113)) (lf 3375461)) (node (node (lf 35736342749213) (lf 1117015866312949856) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630403) (lf 74774173548552) (lf 1630403) (lf 1630403)) (node (lf 2023669) (lf 7305793448880598712356) (lf 2023669) (lf 2023669)) (lf 878307491728326696))) (node (node (node (lf 1335431) (lf 15034024032) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 882803942785318926) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 999876091680899084) (lf 14698602707) (lf 14698602707)) (lf 140204243140798)) (node (node (lf 112161729912964) (lf 9150593952646429409308) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362543145) (lf 98417297588260) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 107762877497376) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3473719)) (node (node (lf 51129505521677) (lf 7084360467899201519662) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971885) (lf 639585917098639368) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604253569890156580) (lf 8191237158922709663770) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3260783)) (node (node (lf 106113677910169) (lf 9371954913417183887446) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027664488512300269574) (lf 103363488743436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121131109) (lf 103361341259824) (lf 8121131109) (lf 8121131109)) (lf 95667712540696))) (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (node (lf 61027123601455) (lf 2023472) (lf 61027123601455) (lf 61027123601455)) (node (lf 134154714497220) (lf 6051225688587089690638) (lf 134154714497220) (lf 134154714497220)) (lf 3416479)) (node (node (lf 5570256915) (lf 9150368779262130241576) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 990899676335603763) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 12616958000) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3227973)) (node (node (lf 8117414157133615939724) (lf 9297996781644673400884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 9127854088) (lf 8523341855) (lf 8523341855)) (node (lf 1892521) (lf 882793492458635296) (lf 1892521) (lf 1892521)) (lf 3187075)) (node (node (lf 29139809902627) (lf 98415417884680) (lf 29139809902627) (lf 29139809902627)) (node (lf 1646729) (lf 693631317019148300) (lf 1646729) (lf 1646729)) (node (lf 16443416757) (lf 882808888305942588) (lf 16443416757) (lf 16443416757)) (lf 123155772080156))) (node (node (node (lf 11208302727) (lf 1008916277895102488) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 1112479278249050138) (lf 417827) (lf 417827)) (node (lf 6510272537) (lf 8117306060842591354894) (lf 6510272537) (lf 6510272537)) (lf 3260687)) (node (node (lf 1253401) (lf 963880282695057448) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 108858899480627) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 122058944790596) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424599)) (node (node (lf 122606352326807) (lf 9298167925027583557696) (lf 122606352326807) (lf 122606352326807)) (node (lf 35737953509409) (lf 990866690986606600) (lf 35737953509409) (lf 35737953509409)) (node (lf 2056427) (lf 990879886334459936) (lf 2056427) (lf 2056427)) (lf 11543085067)) (node (node (lf 6912548903) (lf 98415418392584) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 8191093036038052151308) (lf 1925339) (lf 1925339)) (node (lf 17114833147) (lf 990900778263347270) (lf 17114833147) (lf 17114833147)) (lf 102266124582956)))) (node (node (node (node (lf 155655) (lf 138550545711156) (lf 155655) (lf 155655)) (node (lf 15772016813) (lf 98415686828044) (lf 15772016813) (lf 15772016813)) (node (lf 14966972559) (lf 882782501369053196) (lf 14966972559) (lf 14966972559)) (lf 139105000128732)) (node (node (lf 900812294652502150) (lf 6862999529118679597084) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515671) (lf 90167939825700) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 87971265249306) (lf 16846151899) (lf 16846151899)) (lf 3178801)) (node (node (lf 981871590655615122) (lf 954873083708735532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472891) (lf 5903588682303826657288) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304993) (lf 738675004505620506) (lf 15101304993) (lf 15101304993)) (lf 3359079)) (node (node (lf 53330676293663) (lf 1144039663100477540) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459221260487139394) (lf 6051171644292049518604) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2056439) (lf 882795695508586532) (lf 2056439) (lf 2056439)) (lf 1135014321366990912))) (node (node (node (lf 1597603) (lf 17047289982) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 98415821045774) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 84671925010446) (lf 1744981) (lf 1744981)) (lf 70927023808609)) (node (node (lf 9961448981879698046982) (lf 9372062967922403770396) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120639529) (lf 135802974158896) (lf 8120639529) (lf 8120639529)) (node (lf 123709890978005) (lf 10738303008) (lf 123709890978005) (lf 123709890978005)) (lf 3440955)) (node (node (lf 103914654638235) (lf 9150422825756193669166) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401697964) (lf 639585921259388936) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369543845) (lf 999883786920116250) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 123705863938201) (lf 16576774195) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486430125394151096454) (lf 122055186694156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389566517) (lf 107759522054192) (lf 8389566517) (lf 8389566517)) (lf 13423018008))) (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (node (lf 12819226767) (lf 13154312260) (lf 12819226767) (lf 12819226767)) (node (lf 6376054855) (lf 8191048001141289992206) (lf 6376054855) (lf 6376054855)) (lf 3211529)) (node (node (lf 2080579607) (lf 9150395800859894513704) (lf 2080579607) (lf 2080579607)) (node (lf 12819341499) (lf 999906875724562483) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701911) (lf 14898937904) (lf 69825498701911) (lf 69825498701911)) (lf 3162439)) (node (node (lf 18144022454287) (lf 9371810779537410097204) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114341567) (lf 693629116653715464) (lf 17114341567) (lf 17114341567)) (node (lf 2040009) (lf 87968178372640) (lf 2040009) (lf 2040009)) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 882803942382665736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 876611) (lf 7231844329804901122060) (lf 876611) (lf 876611)) (node (lf 974951) (lf 8191246189211708604484) (lf 974951) (lf 974951)) (lf 105563719991326))) (node (node (node (lf 13355835527) (lf 8412670144302153367576) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 738678303241830432) (lf 1466531) (lf 1466531)) (node (lf 8120868889) (lf 891790796242944014) (lf 8120868889) (lf 8120868889)) (lf 3195163)) (node (node (lf 3825475609) (lf 7896161319033439420456) (lf 3825475609) (lf 3825475609)) (node (lf 33539064438813) (lf 108863664685126) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918370892693662) (lf 120959567364166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195229)) (node (node (lf 122606218076303) (lf 9372062987713613070400) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557171361) (lf 846751504118808584) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639378441399517228) (lf 87969521041440) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 13087752250)) (node (node (lf 15503581351) (lf 12013633548) (lf 15503581351) (lf 15503581351)) (node (lf 1679501) (lf 882782497342357516) (lf 1679501) (lf 1679501)) (node (lf 17114816747) (lf 999920070938050652) (lf 17114816747) (lf 17114816747)) (lf 123156845821996)))) (node (node (node (node (lf 548883) (lf 116561118134336) (lf 548883) (lf 548883)) (node (lf 15772115119) (lf 693632411363393550) (lf 15772115119) (lf 15772115119)) (node (lf 1843405) (lf 891789699415851020) (lf 1843405) (lf 1843405)) (lf 139104597278908)) (node (node (lf 221195) (lf 900825489059872796) (lf 221195) (lf 221195)) (node (lf 1564823) (lf 1112497970618089508) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 120956614574106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326257)) (node (node (lf 1286173) (lf 1144024268058640428) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 7231754255613330292744) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181492323) (lf 738675008532152346) (lf 7181492323) (lf 7181492323)) (lf 3178861)) (node (node (lf 10625612834976808796184) (lf 9298122900026426048596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125908377215173) (lf 8117206980551277395980) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056403) (lf 8191345250811324891172) (lf 2056403) (lf 2056403)) (lf 1008922877850550356))) (node (node (node (lf 2483101701) (lf 136353669906516) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 12013797408) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820741) (lf 103363622961166) (lf 6241820741) (lf 6241820741)) (lf 70926889590849)) (node (node (lf 81605370723245044522893318) (lf 9371810767442782191646) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622745) (lf 12013387824) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 103365099356196) (lf 139103322218709) (lf 139103322218709)) (lf 3350935)) (node (node (lf 121508719730843) (lf 954873083842953262) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 9127198728) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400238163494748198) (lf 738678303040503840) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473779)) (node (node (lf 1008911880453079196) (lf 9127223304) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512069) (lf 5903651734897633214476) (lf 13490512069) (lf 13490512069)) (node (lf 16980582645) (lf 999920069864292400) (lf 16980582645) (lf 16980582645)) (lf 136349643374616))) (node (node (node (lf 4764803079) (lf 8264843990133075312664) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605737) (lf 13288529990) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951430) (lf 6936696425724523053070) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195149)) (node (node (lf 10671562903) (lf 9297996775047603634216) (lf 10671562903) (lf 10671562903)) (node (lf 16845873339) (lf 135802840252484) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424664186958) (lf 107764756545596) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3342663)) (node (node (lf 52229017165839) (lf 9298023806540972556346) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 720650715760164872) (lf 12819226783) (lf 12819226783)) (node (lf 1117019166727536808) (lf 8117450185926272122912) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 990866690986631176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679555) (lf 720652913441243148) (lf 1679555) (lf 1679555)) (node (lf 2023655) (lf 990899677543759940) (lf 2023655) (lf 2023655)) (lf 102265856147496))) (node (node (node (lf 9740061028098481635332) (lf 8265105198911463276568) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103916265447589) (lf 882793492458659872) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248285167640) (lf 78072707940366) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3211553)) (node (node (lf 101165808427158) (lf 9371954888128416448552) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311925) (lf 120958292590684) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329693) (lf 122060555403356) (lf 70925010329693) (lf 70925010329693)) (lf 3342685)) (node (node (lf 7010483411371519295630) (lf 1026937276695609428) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115624304800) (lf 882780301137838088) (lf 106115624304800) (lf 106115624304800)) (node (lf 13503584176538450182222) (lf 891802890870849572) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 14362894422)) (node (node (lf 31339370061833) (lf 1112479277309526028) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 76973062094860) (lf 1695823) (lf 1695823)) (node (lf 9372081034554964132026) (lf 120954869891164) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 98967723868206)))) (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (node (lf 128655344107682) (lf 738668412200583182) (lf 128655344107682) (lf 128655344107682)) (node (lf 102157552558725185994768402) (lf 990868891218182156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 115457138711704186634616894)) (node (node (lf 1206988891270258698) (lf 8265096193911231774748) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653869361316282518) (lf 1112510065246175268) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 10335813658) (lf 53332555767837) (lf 53332555767837)) (lf 3473717)) (node (node (lf 33537051025421) (lf 9298276000423524368428) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 630578722004631560) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 990876586591256602) (lf 59930162520133) (lf 59930162520133)) (lf 3309933)) (node (node (lf 10625756967207516209176) (lf 9298185950421209350228) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8412634141899923931268) (lf 84671790792716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1728691) (lf 999889284478255140) (lf 1728691) (lf 1728691)) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 136353804124246) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 11006828580) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206597) (lf 122055320911886) (lf 134705007206597) (lf 134705007206597)) (lf 3162371)) (node (node (lf 113261375774854) (lf 1117002669354844190) (lf 113261375774854) (lf 113261375774854)) (node (lf 16711688377) (lf 103366106398780) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 122056797306916) (lf 139103053717661) (lf 139103053717661)) (lf 3522881)) (node (node (lf 121508719730829) (lf 9298194936729743179822) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 120955406614536) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 8191093047033168429088) (lf 1892581) (lf 1892581)) (lf 3408249)) (node (node (lf 11208532131) (lf 806232303356608520) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 7305604284502109274124) (lf 13490512009) (lf 13490512009)) (node (lf 16980549845) (lf 122054381387824) (lf 16980549845) (lf 16980549845)) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 7822284261949826400280) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381414440) (lf 1466478) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6510272597) (lf 720654012952870926) (lf 6510272597) (lf 6510272597)) (lf 3326221)) (node (node (lf 14429642899) (lf 9150449844055423057960) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 990900775847247923) (lf 1548349) (lf 1548349)) (node (lf 123710025195679) (lf 12617367612) (lf 123710025195679) (lf 123710025195679)) (lf 3260747)) (node (node (lf 88521357615247) (lf 1008916280579457088) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356162593) (lf 738665112927502344) (lf 35738356162593) (lf 35738356162593)) (node (lf 8255283307) (lf 8191246169420499304480) (lf 8255283307) (lf 8255283307)) (lf 3309953)) (node (node (lf 8412526040113556504708) (lf 999897532694511624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 6936714439023520940044) (lf 1794255) (lf 1794255)) (node (lf 8523849851) (lf 999906878006476868) (lf 8523849851) (lf 8523849851)) (lf 136350717116456))) (node (node (node (lf 1188972293469052934) (lf 6862945485923151052828) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 846777897163571364) (lf 990890335050367008) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869851) (lf 7305793436785970806798) (lf 6241869851) (lf 6241869851)) (lf 3195173)) (node (node (lf 1269787) (lf 6862999537914772619308) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 122057804071006) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329633) (lf 14899052638) (lf 70925010329633) (lf 70925010329633)) (lf 3277151)) (node (node (lf 8191210140627843072142) (lf 1008923977697722454) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 581699) (lf 990866692194926600) (lf 581699) (lf 581699)) (node (lf 13503584176538181550126) (lf 90167335845924) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 16913031292)) (node (node (lf 11342766217) (lf 1112496869495832588) (lf 11342766217) (lf 11342766217)) (node (lf 7449862223) (lf 8117414146134136815628) (lf 7449862223) (lf 7449862223)) (lf 70926889492573) (lf 117659421818926))))) (node (node (node (node (node (lf 155653) (lf 139649654702126) (lf 155653) (lf 155653)) (node (lf 828755251310133384) (lf 1112511163147206668) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695887) (lf 8191237151226128269324) (lf 1695887) (lf 1695887)) (lf 114852675792889672658288700)) (node (node (lf 900803497552822404) (lf 7084324429206577840156) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515699) (lf 98417029152800) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 990869990595592206) (lf 16846135515) (lf 16846135515)) (lf 3424553)) (node (node (lf 120407194837147) (lf 9150449846254446313516) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899919622172) (lf 5239505895649074839560) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321437) (lf 1048686) (lf 15101321437) (lf 15101321437)) (lf 3391845)) (node (node (lf 53328528793629) (lf 1135030264822464608) (lf 53328528793629) (lf 53328528793629)) (node (lf 1728707) (lf 74775381508104) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 8117450188125295378468) (lf 2056437) (lf 2056437)) (lf 1134999473395925003))) (node (node (node (lf 1597575) (lf 15302459492) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 990890333842407438) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 76973196804108) (lf 14430134419) (lf 14430134419)) (lf 70927023841401)) (node (node (lf 112161730035853) (lf 9298167905236374257692) (lf 112161730035853) (lf 112161730035853)) (node (lf 4362543129) (lf 90168544387108) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 108862389141536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522871)) (node (node (lf 51131384602653) (lf 9150395804158429397038) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905971869) (lf 6936615357632695353352) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789637) (lf 882790196742488090) (lf 15369789637) (lf 15369789637)) (lf 3285391)) (node (node (lf 123705863954585) (lf 9150621006130030886998) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044231) (lf 107761535320076) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121131093) (lf 891820483057057840) (lf 8121131093) (lf 8121131093)) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 126459138850916) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060943) (lf 12617932860) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269653364932) (lf 693632411162066958) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3547567)) (node (node (lf 10403111059) (lf 9297942731852075089960) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751533025091634) (lf 990899682174271556) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 13153894448) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3260741)) (node (node (lf 990895282651873420) (lf 900825490670485556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575611) (lf 693629112627183624) (lf 12953575611) (lf 12953575611)) (node (lf 2040037) (lf 891800691847594016) (lf 2040037) (lf 2040037)) (lf 3219847)) (node (node (lf 55528357437477) (lf 135798813229064) (lf 55528357437477) (lf 55528357437477)) (node (lf 745551) (lf 6051252709085342334988) (lf 745551) (lf 745551)) (node (lf 2023543) (lf 882808888440160316) (lf 2023543) (lf 2023543)) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 1117002668952191000) (lf 13355786375) (lf 13355786375)) (node (lf 417811) (lf 84670381686810) (lf 417811) (lf 417811)) (node (lf 8120885273) (lf 8191093037137563779086) (lf 8120885273) (lf 8120885273)) (lf 3293455)) (node (node (lf 18143619768329) (lf 1117002670025932840) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064504365) (lf 108863664521286) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 13154222148) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227993)) (node (node (lf 105014166282383) (lf 9371954901322555981888) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862469153) (lf 999873890375565320) (lf 70922862469153) (lf 70922862469153)) (node (lf 68726792429613) (lf 990879887542419488) (lf 68726792429613) (lf 68726792429613)) (lf 13087637548)) (node (node (lf 11745435815) (lf 74774777544712) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173398220994) (lf 738667311950757900) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16980599019) (lf 999907976175927366) (lf 16980599019) (lf 16980599019)) (lf 105564659515436)))) (node (node (node (node (lf 286727) (lf 105565599039546) (lf 286727) (lf 286727)) (node (lf 15772115117) (lf 98415686975500) (lf 15772115117) (lf 15772115117)) (node (lf 1843407) (lf 8117459182130410602508) (lf 1843407) (lf 1843407)) (lf 139105000128700)) (node (node (lf 900812294652502148) (lf 7084360458003596869660) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564851) (lf 846775147242684452) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 10335158298) (lf 14967070875) (lf 14967070875)) (lf 3211569)) (node (node (lf 981886983952629915) (lf 963880282963492908) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399665325) (lf 6051162634893771505672) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709958095008) (lf 6936714446720102334490) (lf 123709958095008) (lf 123709958095008)) (lf 3408231)) (node (node (lf 53328528777241) (lf 8265105231896812109908) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459212463387459588) (lf 639588116121894924) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2023651) (lf 8191246171619522560036) (lf 2023651) (lf 2023651)) (lf 1144021520621748288))) (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 33538124849165) (lf 98415821193230) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820755) (lf 87970459942926) (lf 6241820755) (lf 6241820755)) (lf 70927023808577)) (node (node (lf 9961593097067773902854) (lf 9372080982320913285148) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120639513) (lf 135804584968240) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 10738319392) (lf 139103322218715) (lf 139103322218715)) (lf 3522875)) (node (node (lf 121506840682651) (lf 9297996778346138517550) (lf 121506840682651) (lf 121506840682651)) (node (lf 9298023808194401697948) (lf 84671522357256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099004218327990436) (lf 999883787054333978) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359091)) (node (node (lf 123708011454621) (lf 806221308240166920) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466154191170060422) (lf 9396125708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564565) (lf 990900775847247920) (lf 7852564565) (lf 7852564565)) (lf 116558433779736))) (node (node (node (lf 1006706695) (lf 139654620758136) (lf 1006706695) (lf 1006706695)) (node (lf 104465350049934) (lf 16577495108) (lf 104465350049934) (lf 104465350049934)) (node (lf 103367511432038389123694614) (lf 693632415188598798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227913)) (node (node (lf 2080563219) (lf 9297969753449839362088) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559963) (lf 999906881429028932) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 884784) (lf 53332690001951) (lf 53332690001951)) (lf 3211591)) (node (node (lf 52229017165851) (lf 954873084245606452) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325103) (lf 693629116787933192) (lf 12819325103) (lf 12819325103)) (node (lf 2039977) (lf 87968312590368) (lf 2039977) (lf 2039977)) (lf 3441021)) (node (node (lf 88255274378863047984037892) (lf 882780301741817864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876635) (lf 7305631306099873546252) (lf 876635) (lf 876635)) (node (lf 974935) (lf 891820486949388356) (lf 974935) (lf 974935)) (lf 13423067166))) (node (node (node (lf 13355901063) (lf 9150539907251877609496) (lf 13355901063) (lf 13355901063)) (node (lf 1466515) (lf 806234503990509600) (lf 1466515) (lf 1466515)) (node (lf 8120967193) (lf 990869989521489934) (lf 8120967193) (lf 8120967193)) (lf 3277083)) (node (node (lf 88520954929289) (lf 8265105207707556298792) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860077) (lf 999920075568562268) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371950412022486253726) (lf 13288439878) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244381)) (node (node (lf 122608365592731) (lf 9372081002112122585152) (lf 122608365592731) (lf 122608365592731)) (node (lf 869299194305118368) (lf 7305793433487435923464) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429788191944845590572) (lf 87969521057824) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 13087801408)) (node (node (lf 1384489) (lf 806232303625043980) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 891789696731316236) (lf 14832738501) (lf 14832738501)) (node (lf 17114816731) (lf 999920072146010204) (lf 17114816731) (lf 17114816731)) (lf 136350985551916)))) (node (node (node (node (lf 548899) (lf 123158187999296) (lf 548899) (lf 548899)) (node (lf 102266259734690) (lf 720654013691068430) (lf 102266259734690) (lf 102266259734690)) (node (lf 1843401) (lf 891789700623810572) (lf 1843401) (lf 1843401)) (lf 2089087)) (node (node (lf 1155085) (lf 8265006121918684200988) (lf 1155085) (lf 1155085)) (node (lf 2023615) (lf 990882084149420068) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 122056126218266) (lf 1810525) (lf 1810525)) (lf 3375413)) (node (node (lf 18143888236557) (lf 8412670155297269645356) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557138605) (lf 7305541231908302716936) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772459235) (lf 738675009874329626) (lf 15772459235) (lf 15772459235)) (lf 3195245)) (node (node (lf 10625756950164884652056) (lf 9371909876321398472788) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125908377247941) (lf 8190993956846249820172) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056371) (lf 990882085223497764) (lf 2056371) (lf 2056371)) (lf 1117009268907638868))) (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (node (lf 12684992677) (lf 10738393120) (lf 12684992677) (lf 12684992677)) (node (lf 7852499029) (lf 107761669537806) (lf 7852499029) (lf 7852499029)) (lf 70926889394241)) (node (node (lf 96217938911367) (lf 954873082769211422) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622837) (lf 882808893070671932) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 107763145932836) (lf 123709890928797) (lf 123709890928797)) (lf 3375425)) (node (node (lf 103914654638221) (lf 963880283097710638) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 103363220307976) (lf 1564735) (lf 1564735)) (node (lf 15504007367) (lf 6936714450018637217824) (lf 15504007367) (lf 15504007367)) (lf 3539315)) (node (node (lf 1008911880453079192) (lf 12013600776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 110514274869385) (lf 6051225687487578062860) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712114405) (lf 120953527566384) (lf 16712114405) (lf 16712114405)) (lf 138548666662936))) (node (node (node (lf 1543626759) (lf 7822176175558769311768) (lf 1543626759) (lf 1543626759)) (node (lf 1369121227842879528) (lf 14765416540) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951382) (lf 7231844330904412749838) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244301)) (node (node (lf 10268893319) (lf 7822284270745919422504) (lf 10268893319) (lf 10268893319)) (node (lf 12819325083) (lf 107764152909892) (lf 12819325083) (lf 12819325083)) (node (lf 105784551419033653416149022) (lf 120958896275516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)) (node (node (lf 52228882915343) (lf 9371810782835944980538) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 738665108900970504) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 8191237162221244547104) (lf 1925227) (lf 1925227)) (lf 3408255)) (node (node (lf 8412526040113757855906) (lf 990890333439754248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794253) (lf 720652913575460876) (lf 1794253) (lf 1794253)) (node (lf 2023639) (lf 990899678751719492) (lf 2023639) (lf 2023639)) (lf 105564391079976))) (node (node (node (lf 1188963496369373188) (lf 9150548914451132366872) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702859493557) (lf 882803943993278496) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 7231970431693979353102) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 101165338640520) (lf 9298275998224501112872) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221912093) (lf 122053039210547) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051105) (lf 14764834908) (lf 53332690051105) (lf 53332690051105)) (lf 3162463)) (node (node (lf 8191075032088930599054) (lf 1117009269243183188) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624272032) (lf 891787500258377736) (lf 106115624272032) (lf 106115624272032)) (node (lf 13503584176538450182190) (lf 990882084149395492) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 15033983072)) (node (node (lf 10920724719606218145828) (lf 98415686320140) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6375989319) (lf 76973196312588) (lf 6375989319) (lf 6375989319)) (lf 2072701) (lf 102266258800686)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (node (lf 128655344124066) (lf 846754799298174990) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 990868892426141708) (lf 14430150867) (lf 14430150867)) (lf 140204511772894)) (node (node (lf 9887652997285959254020) (lf 8412670146501176623132) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543157) (lf 98417297424420) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 90170691190816) (lf 68725987057693) (lf 68725987057693)) (lf 3359031)) (node (node (lf 51129237069837) (lf 9372062976718496792620) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 630578723212591112) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328745918533) (lf 999883785980215322) (lf 64328745918533) (lf 64328745918533)) (lf 3342701)) (node (node (lf 88521357631641) (lf 8412724221582542372950) (lf 88521357631641) (lf 88521357631641)) (node (lf 8412670172895966150788) (lf 87970325725196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224480056518695862450) (lf 999889284612472868) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 86871619387416))) (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (node (lf 103365704188044) (lf 417840) (lf 103365704188044) (lf 103365704188044)) (node (lf 1098999269653364932) (lf 9530343438) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195139)) (node (node (lf 113261375897743) (lf 8412490009113151242280) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416524441) (lf 891820483057057843) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 11006738468) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3547567)) (node (node (lf 846764701413228684) (lf 9298276001523035996206) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341791) (lf 122054918258696) (lf 4228341791) (lf 4228341791)) (node (lf 15504023721) (lf 738678307067035680) (lf 15504023721) (lf 15504023721)) (lf 3424633)) (node (node (lf 1351843) (lf 738665109102297096) (lf 1351843) (lf 1351843)) (node (lf 1646789) (lf 8117261023746805940236) (lf 1646789) (lf 1646789)) (node (lf 16980549813) (lf 7382859824) (lf 16980549813) (lf 16980549813)) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 8265006119719660945432) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 2023534) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 738668407435853838) (lf 8120885333) (lf 8120885333)) (lf 3162383)) (node (node (lf 10671546503) (lf 9298023796645367906344) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 990900781685899334) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 12617515068) (lf 123710025162911) (lf 123710025162911)) (lf 3293515)) (node (node (lf 105014166282395) (lf 1026930679088971840) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221944865) (lf 738665114269679624) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449960547) (lf 891800694397911072) (lf 7449960547) (lf 7449960547)) (lf 13087473688)) (node (node (lf 8412526040113757855876) (lf 999873892053663752) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 7231862344203410636812) (lf 1925327) (lf 1925327)) (node (lf 8389615675) (lf 107760730357828) (lf 8389615675) (lf 8389615675)) (lf 138549740404776))) (node (node (node (lf 1188972293469052932) (lf 7084306414808068325404) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1098981675520925874) (lf 990879886938439712) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255168603) (lf 8117450176030667472910) (lf 8255168603) (lf 8255168603)) (lf 3227941)) (node (node (lf 85232590831888008332066826) (lf 7084360466799689891884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810925) (lf 12013387884) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838173) (lf 14899069022) (lf 8657838173) (lf 8657838173)) (lf 3293535)) (node (node (lf 8191210140077751713934) (lf 1117010368754810966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 999873891315466248) (lf 680003) (lf 680003)) (node (lf 811091) (lf 7231970443788607258660) (lf 811091) (lf 811091)) (lf 17047249022)) (node (node (lf 101716168319113) (lf 891811141905858572) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989263) (lf 846753703007846412) (lf 6375989263) (lf 6375989263)) (lf 70926889492541) (lf 123156980039726))))) (node (node (node (node (node (lf 548869) (lf 102266661453876) (lf 548869) (lf 548869)) (node (lf 11745468579) (lf 98415686811660) (lf 11745468579) (lf 11745468579)) (node (lf 14966972615) (lf 882782500026875916) (lf 14966972615) (lf 14966972615)) (lf 139105067049149)) (node (node (lf 900812293645844612) (lf 7822194192156302082076) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564857) (lf 90163376422948) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 990869991937769486) (lf 14832853147) (lf 14832853147)) (lf 3457321)) (node (node (lf 120409073901723) (lf 9298023798844391161900) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187765) (lf 76974940848136) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212065) (lf 6936696432321592819738) (lf 123710025212065) (lf 123710025212065)) (lf 3457381)) (node (node (lf 35736342749209) (lf 1144037464077221984) (lf 35736342749209) (lf 35736342749209)) (node (lf 1859779) (lf 74775381524488) (lf 1859779) (lf 1859779)) (node (lf 2007251) (lf 8191237164420267802660) (lf 2007251) (lf 2007251)) (lf 1008913531800387648))) (node (node (node (lf 1335443) (lf 16644636792) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 999877190588547086) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 76974404763660) (lf 14698569875) (lf 14698569875)) (lf 70927023841377)) (node (node (lf 918828892453707908) (lf 9371954881531346681884) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120705081) (lf 103366105989168) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 120957017227296) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3359035)) (node (node (lf 51131384569869) (lf 9297969756748374245422) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 7231763262812585050120) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 882790197950447642) (lf 16443547845) (lf 16443547845)) (lf 3309935)) (node (node (lf 123708011454623) (lf 9298185957018279116896) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489772093634) (lf 108861046964236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121131061) (lf 990899676335603760) (lf 8121131061) (lf 8121131061)) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 16577429564) (lf 61026049777679) (lf 61026049777679)) (node (lf 134155184283844) (lf 6936669404126758780942) (lf 134155184283844) (lf 134155184283844)) (lf 3383707)) (node (node (lf 14161240211) (lf 6862999535715749363752) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 990899678147739716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 13288128560) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3293509)) (node (node (lf 990895282853224588) (lf 9150449850652492824628) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953575599) (lf 7231817306008113594376) (lf 12953575599) (lf 12953575599)) (node (lf 1876169) (lf 990879885126139936) (lf 1876169) (lf 1876169)) (lf 3375485)) (node (node (lf 29139809902597) (lf 846775145363636232) (lf 29139809902597) (lf 29139809902597)) (node (lf 876623) (lf 720652909414711308) (lf 876623) (lf 876623)) (node (lf 991351) (lf 882808889648119868) (lf 991351) (lf 991351)) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 7896161310237346398232) (lf 10134610055) (lf 10134610055)) (node (lf 1482931) (lf 999897533902471194) (lf 1482931) (lf 1482931)) (node (lf 8120967253) (lf 738668412804562958) (lf 8120967253) (lf 8120967253)) (lf 3326223)) (node (node (lf 1677910025) (lf 1135017068535447592) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504349) (lf 135802974470214) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194654) (lf 13154238532) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3277145)) (node (node (lf 122606352326799) (lf 9371981922920320254016) (lf 122606352326799) (lf 122606352326799)) (node (lf 96718788228421268288241696) (lf 74774038839304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441399517284) (lf 999887085454999584) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 11677491246)) (node (node (lf 15503532199) (lf 98415418540040) (lf 15503532199) (lf 15503532199)) (node (lf 1679557) (lf 738667312084975628) (lf 1679557) (lf 1679557)) (node (lf 16980599003) (lf 108860241969222) (lf 16980599003) (lf 16980599003)) (lf 13423181868)))) (node (node (node (node (lf 548871) (lf 138550948364346) (lf 548871) (lf 548871)) (node (lf 12550791331) (lf 135799082319884) (lf 12550791331) (lf 12550791331)) (node (lf 15101173961) (lf 8191246158425383026700) (lf 15101173961) (lf 15101173961)) (lf 139104999932092)) (node (node (lf 106507) (lf 7822230220953321111580) (lf 106507) (lf 106507)) (node (lf 1466535) (lf 882803944261713956) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 103364428267546) (lf 14698569883) (lf 14698569883)) (lf 3244337)) (node (node (lf 981886983818403986) (lf 1008916279237279788) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399599773) (lf 630578717843881992) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040483) (lf 7231862351899992031258) (lf 6913040483) (lf 6913040483)) (lf 3424615)) (node (node (lf 53330676293661) (lf 8412679184486756958292) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459221259480481796) (lf 7231763265011608305676) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2023635) (lf 891802893555384356) (lf 2023635) (lf 2023635)) (lf 116561655914580))) (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 78073916481550) (lf 59927477723173) (lf 59927477723173)) (node (lf 5704933445) (lf 90169483231246) (lf 5704933445) (lf 5704933445)) (lf 70927023611969)) (node (node (lf 9961593105863866925062) (lf 7896071241543333707806) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953526453) (lf 12013371440) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 10738466848) (lf 121510733455517) (lf 121510733455517)) (lf 3195197)) (node (node (lf 103914386186381) (lf 8486367060699206123566) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 87970057289736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 999883788262293530) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 123708011454617) (lf 1112466082901360648) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486466157489704943750) (lf 9396142092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564533) (lf 999907975236206640) (lf 7852564533) (lf 7852564533)) (lf 117657945423896))) (node (node (node (lf 1543577607) (lf 139654889193596) (lf 1543577607) (lf 1543577607)) (node (lf 26941189365801) (lf 13288128563) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 6051252710184853962766) (lf 122609976631495) (lf 122609976631495)) (lf 3326217)) (node (node (lf 5838659603) (lf 7084387486198430908456) (lf 5838659603) (lf 5838659603)) (node (lf 138001528627387) (lf 999906877402497092) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 901168) (lf 69825498701855) (lf 69825498701855)) (lf 3227975)) (node (node (lf 18144022421519) (lf 7896161325630509187124) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325087) (lf 6051252706886319079432) (lf 12819325087) (lf 12819325087)) (node (lf 1646761) (lf 8117414157129253093408) (lf 1646761) (lf 1646761)) (lf 3539325)) (node (node (lf 95119098552483) (lf 891787497708085256) (lf 95119098552483) (lf 95119098552483)) (node (lf 12175328519692063621130) (lf 8117288045344570212364) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2040055) (lf 8191345268403510935620) (lf 2040055) (lf 2040055)) (lf 94569274638376))) (node (node (node (lf 7305658333200028598407) (lf 9298113859841822457880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 738678307805233184) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956272724) (lf 999877188910448654) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3440927)) (node (node (lf 101715631349897) (lf 9150593959243499175976) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221977645) (lf 135804450865244) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 13288456262) (lf 1843297) (lf 1843297)) (lf 3277149)) (node (node (lf 122606218043535) (lf 963886881912307796) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 8191237149027105013768) (lf 106115624304824) (lf 106115624304824)) (node (lf 1639378441399468076) (lf 846766893926055972) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 1638595)) (node (node (lf 26940786663433) (lf 1112477078286237708) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 990868890009862156) (lf 13758931085) (lf 13758931085)) (node (lf 17114816699) (lf 120953661915228) (lf 17114816699) (lf 17114816699)) (lf 138550008840236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456722931776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654538801314) (lf 738668407637180430) (lf 128654538801314) (lf 128654538801314)) (node (lf 123159128408264) (lf 8191345237617185357836) (lf 123159128408264) (lf 123159128408264)) (lf 70927023726687)) (node (node (lf 1206980094170578948) (lf 9298023790048298139676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1368215) (lf 990890335318802468) (lf 1368215) (lf 1368215)) (node (lf 68725718605853) (lf 10335649818) (lf 68725718605853) (lf 68725718605853)) (lf 3391797)) (node (node (lf 33537319477275) (lf 8265105209906579554348) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557138589) (lf 8190984947447971807240) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 882790193923751962) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244397)) (node (node (lf 10625756967207516225564) (lf 8412724220483030745172) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670172896167502018) (lf 639588120148426764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859795) (lf 990882085357715492) (lf 1859795) (lf 1859795)) (lf 1144031966183538774))) (node (node (node (lf 2483134469) (lf 139652204838996) (lf 2483134469) (lf 2483134469)) (node (lf 11611185293) (lf 11006271524) (lf 11611185293) (lf 11611185293)) (node (lf 7852433477) (lf 108861181181966) (lf 7852433477) (lf 7852433477)) (lf 70926620958785)) (node (node (lf 113811198828687) (lf 963880282023968798) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953526441) (lf 990895284127760444) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218701) (lf 108862657576996) (lf 139103322218701) (lf 139103322218701)) (lf 3408193)) (node (node (lf 121506840682637) (lf 1008916279371497518) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 107761266884616) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 7231862355198526914592) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 1008911880453062808) (lf 9127780360) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1646791) (lf 6936669403027247153164) (lf 1646791) (lf 1646791)) (node (lf 16712114357) (lf 120953661784112) (lf 16712114357) (lf 16712114357)) (lf 139648178307096))) (node (node (node (lf 2617368583) (lf 7822257240352062128152) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474381430828) (lf 1466476) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108003719927611542) (lf 8117288046444081840142) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685)) (node (node (lf 14429659287) (lf 8265006128515753967656) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 135802840268868) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664121374) (lf 122058407919676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195211)) (node (node (lf 86441664369572064459407374) (lf 954873085050912832) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 8117306057544056471560) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 882793495143153696) (lf 7449976939) (lf 7449976939)) (lf 3441023)) (node (node (lf 8412490009117514285188) (lf 990866692798906376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925325) (lf 720652914783420428) (lf 1925325) (lf 1925325)) (node (lf 13872528070710259515448) (lf 999906876664299588) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13423149096))) (node (node (node (lf 1188972292462395396) (lf 9150593950447406153752) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134702591025317) (lf 882793495881351200) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376104027) (lf 7305757407988951777294) (lf 6376104027) (lf 6376104027)) (lf 3391779)) (node (node (lf 828750302635278472) (lf 9372062974519473537064) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311917) (lf 122057804054622) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838175) (lf 14764851292) (lf 8657838175) (lf 8657838175)) (lf 3211615)) (node (node (lf 8191210140627843104918) (lf 1135023667752697940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115490054304) (lf 891787500392595464) (lf 106115490054304) (lf 106115490054304)) (node (lf 13503516619794991923246) (lf 999889283538354212) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 15302418532)) (node (node (lf 10920724715757726105608) (lf 135799081664524) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449731143) (lf 76974404272140) (lf 7449731143) (lf 7449731143)) (lf 68727732019293) (lf 105564793733166)))) (node (node (node (node (lf 1597573) (lf 14228717652) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 846775145766289422) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 999876090338721804) (lf 14698586323) (lf 14698586323)) (lf 140204511772862)) (node (node (lf 95118293049477) (lf 9150539909450900865052) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639465) (lf 98417297440804) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 10737811488) (lf 68725718556701) (lf 68725718556701)) (lf 3408183)) (node (node (lf 51131384569883) (lf 9372080991117006307372) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 78074452492296) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162274341) (lf 84669643489306) (lf 59930162274341) (lf 59930162274341)) (lf 3162479)) (node (node (lf 106113677910173) (lf 8486511197877514797142) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 90169349013516) (lf 1630279) (lf 1630279)) (node (lf 2007157) (lf 999889285820432420) (lf 2007157) (lf 2007157)) (lf 92369177608216))) (node (node (node (lf 11074084997) (lf 136354475212896) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1466416) (lf 1433647) (lf 1433647)) (node (lf 120960574963908) (lf 9530359822) (lf 120960574963908) (lf 120960574963908)) (lf 3227907)) (node (node (lf 927837191354310790) (lf 6641611585233067819048) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622825) (lf 891820490371940420) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 11006754852) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178821)) (node (node (lf 990879889489084556) (lf 7084387492795500675124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 9127690248) (lf 8523341883) (lf 8523341883)) (node (lf 2040039) (lf 738678307201253408) (lf 2040039) (lf 2040039)) (lf 3449251)) (node (node (lf 1859747) (lf 806234502379896840) (lf 1859747) (lf 1859747)) (node (lf 13490495625) (lf 8191048000041778364428) (lf 13490495625) (lf 13490495625)) (node (lf 16443547861) (lf 7305793462074738245692) (lf 16443547861) (lf 16443547861)) (lf 13423050780))) (node (node (node (lf 9597689991) (lf 954873082366558232) (lf 9597689991) (lf 9597689991)) (node (lf 434227) (lf 1466496) (lf 434227) (lf 434227)) (node (lf 5839167513) (lf 6936714440123032567822) (lf 5839167513) (lf 5839167513)) (lf 3211535)) (node (node (lf 14429708439) (lf 9371810772940340330536) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 990900777659367494) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610245099679) (lf 108864805060676) (lf 122610245099679) (lf 122610245099679)) (lf 3342667)) (node (node (lf 122606352326811) (lf 1117002671636545600) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862567473) (lf 882780298319101960) (lf 70922862567473) (lf 70922862567473)) (node (lf 8255299691) (lf 891800695740088352) (lf 8255299691) (lf 8255299691)) (lf 13087506460)) (node (node (lf 1368103) (lf 98415418376200) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 7305649320498383061004) (lf 1794243) (lf 1794243)) (node (lf 8523833435) (lf 990900776921169990) (lf 8523833435) (lf 8523833435)) (lf 139649252048936))) (node (node (node (lf 92919001325703) (lf 7822176177757792567324) (lf 92919001325703) (lf 92919001325703)) (node (lf 1098979476296319140) (lf 98417028988960) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 8191237152325639897102) (lf 6376087579) (lf 6376087579)) (lf 3309861)) (node (node (lf 85232590957988797898440714) (lf 9297969755648862617644) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 16576790636) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321697) (lf 14899216478) (lf 6510321697) (lf 6510321697)) (lf 3318163)) (node (node (lf 1318945) (lf 1144031966519083094) (lf 1318945) (lf 1318945)) (node (lf 811075) (lf 999873891449683976) (lf 811075) (lf 811075)) (node (lf 811059) (lf 8117414159328276348964) (lf 811059) (lf 811059)) (lf 954870333587488792)) (node (node (lf 12416524453) (lf 990890333708189708) (lf 12416524453) (lf 12416524453)) (node (lf 7449731087) (lf 846753703142064140) (lf 7449731087) (lf 7449731087)) (lf 70926889361469) (lf 125356003328046))))) (node (node (node (node (node (lf 90119) (lf 105565196386356) (lf 90119) (lf 90119)) (node (lf 12550791341) (lf 135799082156044) (lf 12550791341) (lf 12550791341)) (node (lf 13893165199) (lf 882782500161093644) (lf 13893165199) (lf 13893165199)) (lf 139104664395965)) (node (node (lf 7379454317793297612932) (lf 7822203199355556839452) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515687) (lf 98417296932900) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 78072708431886) (lf 14967070931) (lf 14967070931)) (lf 3522857)) (node (node (lf 837756402579759250) (lf 9371810775139363586092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187741) (lf 5682227753418909384712) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321377) (lf 8117288053041151606810) (lf 15101321377) (lf 15101321377)) (lf 3539301)) (node (node (lf 53328528793625) (lf 1117018065336205412) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (node (lf 2007219) (lf 882795694166409252) (lf 2007219) (lf 2007219)) (lf 1116999922857476160))) (node (node (node (lf 1597587) (lf 16913072252) (lf 1597587) (lf 1597587)) (node (lf 59927477755949) (lf 98415821029390) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043744303020015894674) (lf 76974404780044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70927023841345)) (node (node (lf 1171471) (lf 9298275991627431346204) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 107764152565808) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441811996) (lf 122056528871456) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3391803)) (node (node (lf 88521223397517) (lf 7084387489496965791790) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084401006900703232156) (lf 639585921125171208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547813) (lf 891797395863027738) (lf 16443547813) (lf 16443547813)) (lf 3342703)) (node (node (lf 106113677893785) (lf 9372081019704308629600) (lf 106113677893785) (lf 106113677893785)) (node (lf 7896134315035445444742) (lf 120955675049996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389566549) (lf 999906875724562480) (lf 8389566549) (lf 8389566549)) (lf 105563317338136))) (node (node (node (lf 882795696314450053) (lf 139653278580836) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11745419407) (lf 13153894451) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 7231817309306648477710) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 945853788618670227) (lf 7084360464600666636328) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11585104751532957909018) (lf 1112510067393658948) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 14764703792) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 1302559) (lf 9298023803242437673012) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8191047997842755108872) (lf 12953575583) (lf 12953575583)) (node (lf 1876137) (lf 999887084515098656) (lf 1876137) (lf 1876137)) (lf 3391869)) (node (node (lf 55528894308389) (lf 882780298319126536) (lf 55528894308389) (lf 55528894308389)) (node (lf 745539) (lf 6936696424625011425292) (lf 745539) (lf 745539)) (node (lf 1040503) (lf 990895279497248828) (lf 1040503) (lf 1040503)) (lf 139648446742556))) (node (node (node (lf 11208351879) (lf 8265096191712208519192) (lf 11208351879) (lf 11208351879)) (node (lf 1532083) (lf 98416626335770) (lf 1532083) (lf 1532083)) (node (lf 6510256153) (lf 882783596853985294) (lf 6510256153) (lf 6510256153)) (lf 3162395)) (node (node (lf 2214797321) (lf 1144024267790204968) (lf 2214797321) (lf 2214797321)) (node (lf 68723570860085) (lf 108863664537670) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 13154385988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178845)) (node (node (lf 87421577519247) (lf 9298276011418640646208) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691421857) (lf 74774173057032) (lf 106115691421857) (lf 106115691421857)) (node (lf 1639370194860933164) (lf 999887085589217312) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 13087703092)) (node (node (lf 11745419399) (lf 806222408020246540) (lf 11745419399) (lf 11745419399)) (node (lf 1810637) (lf 738667313292935180) (lf 1810637) (lf 1810637)) (node (lf 16980598971) (lf 999920070803832924) (lf 16980598971) (lf 16980598971)) (lf 117659287601196)))) (node (node (node (node (lf 286731) (lf 13423345728) (lf 286731) (lf 286731)) (node (lf 15772016803) (lf 12013649934) (lf 15772016803) (lf 15772016803)) (node (lf 1679561) (lf 891789699281633292) (lf 1679561) (lf 1679561)) (lf 1139548161054572732)) (node (node (lf 122891) (lf 7084387479601361141788) (lf 122891) (lf 122891)) (node (lf 1466519) (lf 891811143516471332) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 107762474844186) (lf 16846119067) (lf 16846119067)) (lf 3309873)) (node (node (lf 981886983952621714) (lf 1117002670294368300) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 6936606350433440595976) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778806307) (lf 7305649328194964455450) (lf 6778806307) (lf 6778806307)) (lf 3457383)) (node (node (lf 53330676293657) (lf 9150548947436481200212) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 7305550241306580729868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056419) (lf 891802894763343908) (lf 2056419) (lf 2056419)) (lf 963886881576763476))) (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 10737836064) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995625029) (lf 9529851918) (lf 51132995625029) (lf 51132995625029)) (lf 70926889590881)) (node (node (lf 9961593105864873598986) (lf 8265006123018195828766) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622761) (lf 7382392880) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 11006246948) (lf 139103053766813) (lf 139103053766813)) (lf 3309885)) (node (node (lf 121506572230797) (lf 9298023799943902789678) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 90169080578056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13208400242012121219110) (lf 84669778198554) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424627)) (node (node (lf 1008894837821505688) (lf 806222407751811080) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13490512069) (lf 9396289548) (lf 13490512069) (lf 13490512069)) (node (lf 7852433461) (lf 108858899480624) (lf 7852433461) (lf 7852433461)) (lf 123155503644696))) (node (node (node (lf 2617319431) (lf 7084252369413516525592) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622121) (lf 13289021510) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 720654008926339086) (lf 122609976631447) (lf 122609976631447)) (lf 3178765)) (node (node (lf 10268893331) (lf 9150422822457658785832) (lf 10268893331) (lf 10268893331)) (node (lf 12685107355) (lf 1112511166905303108) (lf 12685107355) (lf 12685107355)) (node (lf 69825364451359) (lf 1048624) (lf 69825364451359) (lf 69825364451359)) (lf 3260743)) (node (node (lf 34636831121423) (lf 9150449853951027707962) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325179) (lf 6936696422425988169736) (lf 17114325179) (lf 17114325179)) (node (lf 16711753897) (lf 846764698258341920) (lf 16711753897) (lf 16711753897)) (lf 3359103)) (node (node (lf 95119098552453) (lf 891787500996575240) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695949) (lf 8191075021639542636556) (lf 1695949) (lf 1695949)) (node (lf 2089207) (lf 990899677409542212) (lf 2089207) (lf 2089207)) (lf 95668786282536))) (node (node (node (lf 1122313) (lf 9371900836136794882072) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136882) (lf 846775146974248992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549291054145634328) (lf 78072573722638) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3178785)) (node (node (lf 87971199107208) (lf 9298167911833444024360) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738221977629) (lf 120958292443228) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 13288603718) (lf 6510338141) (lf 6510338141)) (lf 3293533)) (node (node (lf 122608365592719) (lf 1008922878186094676) (lf 122608365592719) (lf 122608365592719)) (node (lf 869299194305118368) (lf 882780301003620360) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 69826438291503) (lf 882795691481890852) (lf 69826438291503) (lf 69826438291503)) (lf 14228676692)) (node (node (lf 26940786647049) (lf 806234502648332300) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738445) (lf 999876089398820876) (lf 14832738445) (lf 14832738445)) (node (lf 16846119099) (lf 120954869874780) (lf 16846119099) (lf 16846119099)) (lf 139649520484396)))) (node (node (node (node (lf 1106053) (lf 136352327729216) (lf 1106053) (lf 1106053)) (node (lf 128655344124076) (lf 806234502782550030) (lf 128655344124076) (lf 128655344124076)) (node (lf 5704933395) (lf 990868891083964428) (lf 5704933395) (lf 5704933395)) (lf 115457138711704186634747966)) (node (node (lf 1206988890263601156) (lf 954873082634993692) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2023575) (lf 990882085961695268) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 10335666202) (lf 68725987057749) (lf 68725987057749)) (lf 3424565)) (node (node (lf 51129505521691) (lf 9371909854331165917228) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472885) (lf 630578721870413832) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 891797393312710682) (lf 1876069) (lf 1876069)) (lf 3260781)) (node (node (lf 10625756967207516225560) (lf 9150593983432754987092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7822338331541218279556) (lf 639588121490604044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859763) (lf 990882086565675044) (lf 1859763) (lf 1859763)) (lf 1144052852273938499))) (node (node (node (lf 4630618117) (lf 123159664394326) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 12013830180) (lf 12684992653) (lf 12684992653)) (node (lf 121510330785989) (lf 120955809267726) (lf 121510330785989) (lf 121510330785989)) (lf 14167680482238421270592)) (node (node (lf 113260302033030) (lf 1008916278297755678) (lf 113260302033030) (lf 113260302033030)) (node (lf 12953526425) (lf 1112510066856788028) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 120957285662756) (lf 139103322218653) (lf 139103322218653)) (lf 3440961)) (node (node (lf 121508719763613) (lf 9150620984139798331438) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592303) (lf 108860778528776) (lf 4362592303) (lf 4362592303)) (node (lf 1108012517094375590) (lf 8117306070738196004896) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375481)) (node (node (lf 10699552943005363372067) (lf 16577003528) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 13490512009) (lf 7231817308207136849932) (lf 13490512009) (lf 13490512009)) (node (lf 16980549861) (lf 122053039210544) (lf 16980549861) (lf 16980549861)) (lf 94568469331996))) (node (node (node (lf 4764852231) (lf 900825488791437336) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381430824) (lf 2023532) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108007568553853078) (lf 8191075022739054264334) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293453)) (node (node (lf 10671546515) (lf 8486367057400671240232) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 107764153057348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424395685918) (lf 12617351228) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244363)) (node (node (lf 88521357615255) (lf 963880284305670208) (lf 88521357615255) (lf 88521357615255)) (node (lf 1581121) (lf 8191093033839028895752) (lf 1581121) (lf 1581121)) (node (lf 7315742819) (lf 882793496485330976) (lf 7315742819) (lf 7315742819)) (lf 3539327)) (node (node (lf 8412526037914533249156) (lf 999873890375589896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695939) (lf 738667307924226060) (lf 1695939) (lf 1695939)) (node (lf 136905708437688) (lf 999906876798517316) (lf 136905708437688) (lf 136905708437688)) (lf 125355600674856))) (node (node (node (lf 9740061028098481635332) (lf 6641584557038233780252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 134702859460773) (lf 990879885126164512) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 8117414147233648443406) (lf 6241869907) (lf 6241869907)) (lf 3522851)) (node (node (lf 101165808427144) (lf 9372080988917983051816) (lf 101165808427144) (lf 101165808427144)) (node (lf 68723839311901) (lf 135804585082974) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338081) (lf 14764998748) (lf 6510338081) (lf 6510338081)) (lf 3244383)) (node (node (lf 8191210140627843104910) (lf 1144030867007455316) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 990866692060708872) (lf 565315) (lf 565315)) (node (lf 13503584176538449985582) (lf 90167201628196) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 16644595832)) (node (node (lf 92919941079177) (lf 882803942651101196) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 7231970430594467725324) (lf 5302181903) (lf 5302181903)) (lf 68727732019261) (lf 13423198254)))) (node (node (node (node (lf 1204359) (lf 14362935382) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 846754803257671694) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 999876090472939532) (lf 14295916691) (lf 14295916691)) (lf 1148555360443547838)) (node (node (lf 112160656171140) (lf 9298113862040845713436) (lf 112160656171140) (lf 112160656171140)) (node (lf 8120639541) (lf 90168543830052) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 103364830920736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3424567)) (node (node (lf 33537319477261) (lf 6862999539014284247086) (lf 33537319477261) (lf 33537319477261)) (node (lf 103915996946589) (lf 6051171642093026263048) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418382426148) (lf 8117414153830718210074) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211631)) (node (node (lf 123705863954589) (lf 9150593984532266614870) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511682) (lf 9395634188) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389599349) (lf 90168544296996) (lf 8389599349) (lf 8389599349)) (lf 94568200896536))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 974896) (lf 61026184060967) (lf 61026184060967)) (node (lf 134155184283858) (lf 9530507278) (lf 134155184283858) (lf 134155184283858)) (lf 3252619)) (node (node (lf 5570224147) (lf 7084333443002902364200) (lf 5570224147) (lf 5570224147)) (node (lf 16711622809) (lf 1112497972765573188) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 11006902308) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3195205)) (node (node (lf 990895282853224602) (lf 7822257255745224917044) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228243487) (lf 9127706632) (lf 4228243487) (lf 4228243487)) (node (lf 1892553) (lf 738678308409212960) (lf 1892553) (lf 1892553)) (lf 3539321)) (node (node (lf 1351717) (lf 738665113665699848) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 693631315676971020) (lf 13490495625) (lf 13490495625)) (node (lf 16443547829) (lf 8117450201319434911804) (lf 16443547829) (lf 16443547829)) (lf 116558702215196))) (node (node (node (lf 10134560903) (lf 963880281621315608) (lf 10134560903) (lf 10134560903)) (node (lf 483379) (lf 806234503587856410) (lf 483379) (lf 483379)) (node (lf 8120967255) (lf 7231862345302922264590) (lf 8120967255) (lf 8120967255)) (lf 3244303)) (node (node (lf 14429642887) (lf 954873083440300072) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 999907980940656710) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 120959433146436) (lf 140202699579551) (lf 140202699579551)) (lf 3162451)) (node (node (lf 88521357582479) (lf 9150593972437638709312) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862567457) (lf 891787497708060680) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925347) (lf 990879886200242208) (lf 1925347) (lf 1925347)) (lf 11274838056)) (node (node (lf 3154452519) (lf 74774173081608) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 8117306059743079727116) (lf 1925315) (lf 1925315)) (node (lf 8523833403) (lf 990900777055387718) (lf 8523833403) (lf 8523833403)) (lf 98967589650476))) (node (node (node (lf 92919001325701) (lf 6641602571436743295004) (lf 92919001325701) (lf 92919001325701)) (node (lf 1098981675319574692) (lf 135800424333344) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967087323) (lf 882783600880680974) (lf 14967087323) (lf 14967087323)) (lf 3326245)) (node (node (lf 87421711769747) (lf 7084387488397454164012) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570745373) (lf 12013535340) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313249) (lf 901228) (lf 70925010313249) (lf 70925010313249)) (lf 3342687)) (node (node (lf 18144022470681) (lf 1026943873765376096) (lf 18144022470681) (lf 18144022470681)) (node (lf 1614019) (lf 999873892657643528) (lf 1614019) (lf 1614019)) (node (lf 111830139851395718072385586) (lf 846766897147379748) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 954870333855924252)) (node (node (lf 11342749833) (lf 1112510063635562508) (lf 11342749833) (lf 11342749833)) (node (lf 1695943) (lf 7305793435686459179020) (lf 1695943) (lf 1695943)) (lf 68727329366109) (lf 126455514972206))))))
set_option maxRecDepth 524288 in
private def p24474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15da0f9ce8500e60a9c0f94f3987de04d479bc03b013d389e22e80728c9b1ac4326408b87d6389a044c089002e022a79ac60109453cce0288e849e63039c27e819883b7014478141d383b6006c0e94f2f883a1242796c4810b353c8601b863e9d8f39cc2b54d4d84020a62351c2810d761a8a334c7430cd132362af8ec68dd332343744d1f86fe0f941cb4d05891605a47904bb59a0a2f1c5da811717f1341668281130242347a682cd4d02363412795c649156f1d0c3284ab5956a2adc14c4f2986c617e440c4f2786c6336a792c37f008a0e626e2cdbf0bf23712376c6ed0e461b0a791c47f09793c860848f1f803e02da70dc6010ad123de70d825891df23cc477862911ed3c7627d8d029e3708241f14f199c36095278bc2490531341e3248072979b174c032845685af099c1a682d697632ec408f811502462eea5d8cbcd024a04745d84bcd979a04646834f158c022062789c81b102618a440b4f1189fe128a787c26705ad3c362fd8601190911562e984549e1719cc0c84f0986b60952783c6510e863c163248f0381ce01ca780c5610b353bfe10583e29dfb06ec10c470d8e7a1c32348c6b10d213bee0d881af056e0db277cc41b0b351cb6396857e9def02f477ac01f021d3aa601081d48e271c4c3a18ea89de73b642cd4ef18a2e159a777c4fd09413bb606882ba9dd7104c4074ee981ce01e2773c14b09ee3b9607381928c970adc1b5829101e501ee07382590d1a1cd4325807980f6000403c4ee38862393a770c2590c961cd43464edf8caa19cc0cc4edd89c2174c06e84548dc31cf43704ea59d1a138c05b841b1d493b6e0dd81d69db30e142af83e29daf158476ac55f0b35397e23f8e5e9c9b174c7264ed386b60652767cecf01793b4612a8195047a051c05e4ecf82d204ea74ac15d1d293b3627d849e9d970f9c28484149d93122c0854ec7837a086a762c03d01da07ec0454ec387d23aae0208eaa9d830e142cd4ebf8376084a75dc1bb03a123460938ebb013d1ab63a186ac9197234416d88ca9d7b13c42514ebb87a6042275cc01902193ade0f78bdc9d6b08d47114eb3808206ec74f4eb18916043a757c05d1bf5196635886589d5b008405c4eab846a0292339c7230ce53aa634582549d4f1d0c3744ea580ca1152751c70d0e7a1d52750c017016d3a7e11a81d09d3b11fc2734e9b8b72182a74cc37f07da010c29483989d2f017405b4e9589160422749c3ef026a027a748c02f012d3a3e1e28e789d1b174c2e784ea9d17174c2e784e09d1305bc1a980bc9d0f06ec0154e85805e01d2741c2cf021519ae391866a9d0306ec10d4e7f82ca139a73ec2331cf706ec0ea4e799cde025a73bc601046204942b48dff013139d62b48e738e321bba738c26b04d200aa737cdff0ad139b60f781c88d1f1bf434742bb810a020c15d80f09cd7057c0b18298839f07840e74e699bfe159a38cc6fd0e3113a61f680a489cb13a41ec84e49ccf0f6c1f084e29ccb0364229461f8b9e187a731c0730cb7196c3a086469cc32f1408d8d449cbf141426046dd8dba0f3271fc7350c951d3e71f874e9cbb197472dc7430e2538362e68e0c9cb30afc7064d1982423462162c25f05891d463a8874e9caf11f40a980fa9cab0a441b94e539c92025a35fc7430d7d3946333864e9c9f0ddc725c0371c960252726c41b08a9392e1c58e498cb21ac43634c8f8d9a1cd432f46978e7a1a5a352c7510d491a5608d8c8e8c83190434a826e9c1705dc13746818b6e18220f9c1f30502382c3404e478b7609f2137c25d04dd39162e785e10c35390e0a98c889c7f1d4439b46858e521a1239dc6b70e731cf439d427f84ca09fa0bbce3f0e7105ce0b9829102ed39063288c8d8e8619c2395c58f0c111ae6646811b19a5190e32186b88e1f1ca438746458c8a1cac2bf4e3f8e921a5234dc6450d360a02341c73d0d051c263a887089c7b04846444e3b8b260a6271cc5bf04f938de08d8113194909f6132827c9c6b176c161c25f058538ce38487510d0138c62f0861c9c5f06ec10a4e2d88361102308c485021109e613282788c1b18442c1860c90f721ec46382e5119938ae152829f118d38a62e980d50836114a46ac5b90c1d234e46c88d308ca23521bac5830b2210fa07bc431186d03be07b828901dd0dc61ba828506e1389e09a8e258086027a711c0411bf937de38a86c18e6a1b0243ac0431bed0ea61c083a890e7010c1f680a0888b21cc1488620887b10f42c284448877160c2c8843a90e7173c22985910c3521c6438886b10e6116443a487190ca21c422d886690cb117c23288649c43037426f835508a6164430f4e1f806a088404b8e1d84a6386e32887430d15079605b80b9010a020c06e83510576079231fc0970ca618fc360838c86df0ab41b74e198caa385e39186ec9c2b0ddc28e80390719384e362867d8dfa19f2708c243015919ee01a867b012f023404b4e0f807207bc02880749c1b16c42eb40ad811e02b2364c7410d91382e3a8869a9c13015c0564e0783fe0212702c64f1c071d0432d4e0181d60a62333c7410ccd37fe38c86fd0cad37f61f480a08cf7072c32987350cf537ee20180b89bf30f541ed841483cb17440f282989bef0fb41cc4df5856e069c0784df383d214da4d1c0d508a514be2e485cb1345073e286852e839b0f7c0e681cf0055) (q (ReplayFast.packedGroup 6 0x8bc04b502786aa187a812c12f0145399e34e87110ad11a661ed8e6709c20d5430e46858d0a1a62811c485097940861f084bca03f00bc80ec1210129406e242810ca0333d843235017879a405670b849ea02710240b280b69fa73d7423a8fd2a02308f405d500f828e139a33fc67f0e35403620484e2a017396c2b35009805e159c6ff8096a00f11e4350500583020952801ce030d1114d629a8298a00310141d44fff9c063fca3abc0330ead3ff633286dc9e0b00cc7824ffb801601d2707c0331c1d3fe62f38f0e9fcb10c47f24fed84463fb27fbc0311ead3fb62aa869f1f79384e70981ca9ddf00cc2188eef0dda0e2a0b6c16d016d383e7f68e0e9f9b12247e6469f8e321a7a7fac0390a3a0e3a7f9c05707ee02aa7f8c6cd0da53fbe21886eb9dde1b9c37586670d8203ec001838a9fdb192428e86bf07193fae3328fa29f57039c7d54fe9848602ba7f2cfe5071507962038063075207941d34e1187fa38427f3c3ef025e027a7f2c6ed1eed3f8e2fc84ff094d3f8614f85c49fbf130425e85b90bc6166a7eec4bd0bdb10a41c5434f8bda0d3c30e4fdb828e395a7ecc2231f353f5e37186ce9fab106c21f4fd39c2e0f327e8c65d1cb63e6a7e7cf771f4619943784fcd8ac20f8a7e5c14907fa02bc7e4c5751f8f1c943314eed9dda020a7e2c45907413f0e0a48e569f57012c7d54fc18a52075a7dfc4791ddf10c47774fbd8a3a3e6a7ddc44909a53ee606e84569a9b07e46a64fb787f21a72391c1210e453c5e1238f169f6b11740c94f7789e63dda7abc1db00a20fcc7ab4fb388fe12ea7d8c44d084d3ebe14281749e0f012c783466b88f2052433580fa8e470de43914fad8042075a7d5c15109ee3e8c7d4c1931f4f19cc3304fa58c8e380c7d1c3fb02a202aa7d0c0ef0f513e7e02b83f70292044c7cec0ab1c0a02527cdc5550acd3e660738e4a9f2f13c424f465b8cb601d27cac221012d3e4e2a9821a837b06f428a4f838b6a3e0a7c6cf8d1c111c8e21887229f230fec0a980ae9d2f05942048e969f1f39241c64f8d8cba2adc04b45bf8b7e09fa7c5c6cd0dd53e261488e309f0f1a8437a4f859eaa196c0384f838566175a7c0c22103de3a447958e849eff12342cd470f8892207a2f7c03f0bdd1c1632e8ab701311b560f78f328a3f147c38286d485031c3c1404f7d816e019414c4f7b8836114a7aac3fd1ea93de623c80fc9eef11d42504e0181da38027aec4751eb93dd632c80949ee70e847b8c38b1edf1b2435e4f6d86963c3a7b5c4d30df21b3a7b4c6c90c8d3d9e01986c10ead3d962b387150d820e322f7c3b300c6020a16bc5ef05ad3d8e14c80db81ae036c0154f619c0602aa335c66b0cc202aa7afc5f90ad93d7627784a09eb7018c0154f598bf215a27abc4490c8e1b241d04e2587da38927aac04b1c213d4e218838e9ea31a9c35a4f4f88ea1b727a6c0370eaf10c41c546ab8d561d5a771c3cb09453a96333847901f6004434e4e9f805e0252743c0370715395e02580aa9c9f08a47484e4b809601ca682c04b015902f620380690179219602b875988920e823a4c2431c111d1e0a985d50e87002405547418aaa090c2bb473d80ae0e8239ac40700d202da399c04b0c9e380c056473187d63d2a397c06307023a1a37ec70b0dfa180a0f9c02f03e51cb60208e9e8e53102475241e580ba0792391c08d1c951c760468ee28daf0234727463f86ee18fa2eac0911cad073e2e481ce888b173c22245cb88d62192298c5c90a610e2e1bb838a871f0ddc1c7438986ee0e221c6c37707190b1e12f82c68897172c22545c58b8a175230cc5c70c31185e2e3861681fb024407e439f86f20e7a07dc09101f502be04780ae84db097413640a9811e02a2058c08f016102ae04780aa87430de41d04095811a025204cc08d0131026e046809a8d77102468241b78d7606da355c6bb0d551a1e35d86868d631cf436b46778e7a19da33fc6b10cfd199635886648d431d0c35040158e86005233cc7430cf11c1639487048e071d24396463b8e9218ea37ec7490e8d1bce3a487028d4f1d2435346e58dfa1d62357c6fd0d5d1b8e39186e48c7b1cd431e46df8e6a1b8a366c7350d9910663a084188d3b1d0434e46398e8218e236dc7410e391b663a086f28aff1ccc2bf46d78e5e15fa36ac7310afd106636f8418879b1b641e646d38dae0f32350c6d507991a7e36d83cc8d3b1b4c1e642818d420a0233bc69f050119d634e8280836f19dc0db463b8cea06da00ac63b002918f631e80148c7318e400a4e0987ee023c7044f4b807e0e6272cc5cd1cb139962118e649c63173c7184e2b855238aa710c5cf1c410eb61c083ac874b0e041d2461b8b9e186a30ec5cf0c39109e1c18426872f0dfc1cb46218b9e1882063c26b018d175e2e685d684f7099413d4df38ba237ca29bc5d10a6d0eae1c083aa874f0e041d34515870a14521cac37f07290e6e1bf839a87330dfc1cc49a38ba6268a228c5d308a1114e2e9845288af174c22b4f4988063a5a297c5c50a5d21d61bf88749e8f10a425e4f458aee1354390c7210df31c8c37c4d078d7e1922328c0970ca21d0c6834f2d89063cb2743c03d1d0d3d0e22483cd07421b543a186ca9e830f3c1ec84bc8e4b1bf43924f3f8a4614942cd4f3d8c2a15da31fc037045e147431f4f3b80be018414c42a78aaa) (ReplayFast.packedGroup 6 0xf94792509b8aaa157428f4eed80ba3bb47a44feb90ca015c7f586d0a0db048c27984751e69404601d82371bf91cf60a390108e530efc7a543f18d92380c02b873d0156111c83643c383760b3c10c41e583ca0f0c23f8cfb07e633b41da909a83cb426c1da83c303ca14241f383f119da0fdc1f98c3d19f60594394509b878607941f88eca9fdf08a404b4f4782223d1a42ec3c1082907961e181e519da0fcc67d850307ce0fc420a885d07822cfa42eccab00de039c0778d030a021eba0f2ccab03ca2cfc07780e7076a1ea20f2c38119560f0c1f383f114b2296c03183b707520e9c42e8f49082a079405c835101ba140c01d81e9053205d46818bad090a0f8c2a08cff199a0224114820906c60adc3f1485d876e0fc41e183e7187a0fec67d840d8a0610521e1c85d19da0fcc67d83f7187a33d42068b3f00ba3d2474b814702d232ac64b83c319ca00fc1de8eec8787045c1e18fee9e3b0e2c376849e881b2174676806f07e633ec2068507082632ac07780e70f51103678e8ce5081a0fc41dd84149e3b33d41c38431087a20742098f1d105942663628e8f8e321592206c85d19da0f94672840d167e0fa45d683d307e633ec1fb8c3d19ea0fc41e18e8f1956059405b80650176141c27184e708aa0d4c2c8861c9d1f0484777440d87ca33941f48bad10ba33b41f98cfb07ee30f467a8f491d2e05a4655813d024210f421884fd112e103444c485d99ea296442e8cfb07f630f474783b703ca00b401f803b007a33945d68cbd213233fc117851d0136194c7a9c6c11ea53a3e42e8cfb07f630f403483f11d1e1cd484d83a70836427606e8452a1370ebc21e4e8f90ba33ec67a8b3f19fe42740168e8f005a13bc1e1843121360e2c5d686c307d2385c7ae849f02221804051823719b142767ba8ce50862426c019838b175a1b0c8348e1702223d7284dc43107f630f4017838b0d86385c7ae90998242046c6558c9702b21cd27bac3e5075e0e5a42eccf5078633fc84c8f7510ba2eb484d84ed0a0e32ac68181210bf2128c3788659213a407c59f509d99560edc68f906119c9426e1da909b1a3e339284dc3b50862426a42ecf7510ba0ed41f483f1082921761f8850710ba018c15dc3b701060e9c06a82ba90bb32ac1f48b3f213a0e5c672843110b942761f483c3075e339404f81111ddd3dd667f909d09da141c6558d030bf23dd45d6803b0086339421883b510b93dd601683c30242128c7ba86f0a13b00b467f909d08623a3e67280431d1d42761da909b9e3a25ba84cccff19ea0fc421e83e5075e42641d3844d087e16f41cc8875005a3a3e0228bad197a08bc74785f91a05426621e83af07ca0fc400b83990b7a10fc22690978a720e9242eccab167e03bc073885ca12b059439a5093824241ae8358098a1230fa479b502387da0e5a34dc12f20450e6e021839a809f013c34d508f8a020662846c113208d422e0348407074d422606a845481eb0a4414280f49f5b005c7d6508788021052328c04b0ca14216223908387ee1cf2840c5870b0239ac7a4507f82a6395a83ec3eb072941de20180b6a0e70fbc09a80a2a00312c42dc860891ff0d5431048fb87de04e4052488388aa4004229488188a6172a179c04507350ba617982f905d224f243fc88111f221fc16d888291f3220416f82e511f5220644088f905de23fa4bdd07712f524061158bf091fb41cc5f548b9826e0cb245bc8b7120a23f416d8900916f22dc47f82e711f522de17082f111f11946017865082f703440bd48b5916e22e422f88b492af25644ae845f12ad033e06980cf005541ee0198072a0f300dc04b4e638096398c0565077845208aa3a3c6671c060fec3a34fe18096015c5894da181b200aa6bfc5c104f92fee5fd822b1fc235b6118822f1ad908ae6bf8da1045635da6bfc225044235fa5fdcb9f12f73f845fd8863843e2f8a430c7e90fce117c3f540a9809602a2230c97b08c2218422f886288c3118c230898092f725e442f846b12f541d602b83f701613f861148223044e2f62729c229131d267e2d28fe0932f1a943a2498f806e394c1c5498b87c20f4c052801b043101ae03583a890e309548018e088b9721c42e5898b08c211744cb498b931e119c4cf45cb88d2172c231898aa0e711245f74f6180963d84327507182d23d22837c2290ad141b60a384e28e871d0c07d506b9c321282262d0511d2112fe25f83d3098941a61f4809ea0cf09543458689156e380c04b800101513f2e1218fcaa0cb044c1148098a0c713ec4105061806e407281cc4030829135630a84d48e5302ec2738729207212ea82fc019013d417636c86bc9cdf39bc04d505b8dda129282cc43120af0e2c37684a0a0ab056405b505382b23d22828c02f009634140558e8500e60cfc064824d03be07ca827c6570cc6025c00080aaa09b0f541e982cf021a009410c504b8862127a824c0510741411e01b8094a08b0b3c086504388f2405a2f2c6210c360a142c185d68bc7178c2f283e2a083005c01081d8a07f0dfc1f583e2a07b0fbc09a84bc9e430ddc79042c58bbe0b1281dc069080e02e230bc5d90c2d40e61a98e30a06f189c19c8364a06b0f947a550338b021634220473b8e760d92818c5e10c3d40be1ff83b5072a0e5c29c902d802e0ea275ec4751d7940ae047815308fa3ff40555029806a))) (q (ReplayFast.packedGroup 6 0x44a600b801902b2049c8944d4d9a9a38040444f6d843a3db28d7c601023a128a8d6c4490f1d46ae1988207065546a61a2836ca34f163406351a5871a468e6fb856aa3431b2488a519f8aaa3eda8cec55507ea1a727fdc55507ea1a82709c0331c2a147411181ef0d8e384c3268ffaa337089c3008e669dd31afc3ab43038d8e193477442c185820c0a8ccc5550ad1465e2aa8b3e9cf74384599470383d6010411a8e7a839f1c0c38581cea32b15548c4512f88ea44ba8c9c09108fa3e1c26951918d8a1c642b6436b868e0c641b5518f85e205da8c2c51d23094636061802aa3170a140785189807214741118f64a30f099413481d69e13089c78451858aaa3d92375c43108f2045c3755183822a3b4a8b4c40722d1386e1138e1a9e3f10240b48f1f021d128623c84a08dd3066437484a6a3031bbc38c8f5e9ccf1554733517f8cfa446e71f911a8943045c25050df87de437a7f6c3771fd945f61b184f903293ae60dd8eb8a2f7030c08746ab8d5643fa826c0390a3a3ef433f81ca9d730b3c119821293171c642b544d3829611f426940a5846e0b3c096904d13163ae4052515f8122457a8bcc51d0446159a8bbcfdf07c545d6732872ea2e7396c7de506d824613cc83686e91da545c636d8710a2df047c0ca4e3d80ba00f47384e379c6e38f4648516d9c32026a0b6c06502d945ae23c811b094545a62e885d300d20eb28b3c159021545966528125193d353e6a781251ac1458e08c8b2a9c93026c724838a968f11e423a8b46a2c3268c2cc8e0094a710c45294f7782423dda824c3f52091457e23e869ca2bb09ac133810ca2b704ac0ac8f1f0c213dfe2478f7e9edb08647b68214a2b30094083427184e2074a7bece6b1ef9455e2e980dd05314556194810106613cf61fc8f3ca14b03440784e138072384a815c23121493fae1fd902a8cd7045c3354ea581223a92728c11b1ca123e61fb8fea85d30ba447c515380663c0a73bc08d1ced0976018825c82ef0a7c0bb486587ee21926b6c2291ad940be1f2902e836f09840db463b84c218ea20cc37b083106e601e81b8a1ff0ce487f50fd867a43f21e1c233078545461f480a2858b0cf41624e8988123a22870c3ef21c1408e021902287370fb41cd41bd8abe06f26bfc2b11afd453e06a8e4c9ccb174c732514d9096206c318884ca297121409584c0a293056c741514786c609528a2c3450495450e1568372a28316142eb513f8cb2411a89ec1ff011144ee23a84d2a27315542ba51378c7a197a89ac5f90aaa405a7bcc11b04c6097c7bc50ed87fe0edc7655035889243b2282c47f0a0a12f27a3ce871e8e411a274c04309d13d2e1d98f4a9cdb0ef481a425d84c20974736507b80a241ea7dec2231f7944ce2428131098544c60ae848b02520422897c4f708920fcc269512d828a1eda895c3ff074d0aee01d806307fe0aea894c10907b202da893ce27074144962188f5ca247263c35e86c71c06193482845ed8bda3d02255c4ab07c53d9e7b38652a243012c7d147458c8a1d143014ec187063b0288fc6c70c9a076a7d2c04b1f4a3c0a77fc12f090a0fa420190690146006400e8eff021944767538e5b09420f2c2b3511b80e2002c0e54f258a2e3e6a294c3bb0a523c923e6c1ef0f9944661bc847507e61a7288bc5170729445602887588d3700fc1d9839685af0fbc34d4105820a0b5a709ce13071942ce0a883fb09e611d4859511388523a1a888c41b08a1443e1f2805d1e9200fc1de9039221b068c0414fb788ea3eda882c2210135430620090c082ef44140bb899e9d4341a42018ea08eb30fcc3ac4bb581aa03c22edc5db0c0516b62d6826e97632ec45da45a18b42442e15485c48d271a9434951099916046c5cf51078b5209ba882c5a504d9440e15c8e0ca2031a5c137462186a6188287fc6271ec3176430c4e9f9ec23a7a85bc3fd216d42ae1a990309ca311e48558e51013143f62ef8618a1f7014c02a8676a1f3142425e50f79c7e01c2369c6c10da543d63b9802a91a3056409388d1013e007c1e780b6a1e707a412550f1887a20b2877c5790e421342859d0b309a51bfe33286fea1db13d441b50eb86320dc2057c0af2006095231bc35d0bfa18da7ddc4751f7543a60908098a1cf00f413881fb03a1439612982a104a937066e08225180923ee11b88faa1c7087c78450e18272431286fc12f01494376041854d01013e5601a8f94a08b121482250db8c0e166a32dc65b1ea9434623f840121a13a0e24281311d050b2614c8f170592084a86cc1ef0442096286bc2cf020d013e026804ea1ab013403850d380d200aa868c50309cd433e7aa8243219941fe1fd907ea19b400c12950cb846e028a862c0412189432602082390141431e1ad8f30a18b08e405250c3880e01a439a83a7028e111c26950c18a0e105213cc2b104f1190633a85ad0c8142de85b80aca17f018c04250bd87aa086285dc3df0055406680c8072a17318544144ea9802e3aa285bc6630e4a15da85ac3ff076e018c1d450b38dfe199405550b1807637f2857ce1d013142b61f7812f1e6d055e0618157021138be157827883ef08cc71741b983ee06e40e850ab823603ea854ce1901313d1605b80b9028e08f47a250a7833e1cd2852c6010aaa39ba851c1e121431434298509f8636183210bc2cf042d0fc61fb83f09e4b) (q (ReplayFast.packedGroup 6 0x7a41f483d3079e05f40cd81a91bea1504125823b06660d4c1a582d9064a0c7c27389a30b0a1654295853d105210f42d18955106238ac31583650d6e1acc39c86a5133e0b0c49f45a3887a1cec46485a31049232646488cf12ce18944af48cf8c4618a44b048c992862574920895a8e77234c2d188cf119223cc161829b1ea240da2d1ce2b0b4618ac39d85c4a51f0a3c2cc8452a3530ad48d4528d876e1f92945d0b503d217441db83cf00c60e9c74b8f490bbe057c22985991a994a2611782291add481e6718be904462f6a866d0cd01594176903865ea03b194c3608f4c9f9f11242778f4d20ba44ea7bbcf7702423f3c37880010cb2407279bc1271e6d4a1e28b839aa10b42dc32f86130d9a42142705285828a3b22941ce031c214a062028063075214ec042527f877a430290dc3bd081902ae3278e031eaa02aa865c1392195474e09990caa31f155470d440d88021032862c16909cd3fce3ab80330096486c3634f6b845243a432b86550e32385c7ac83cb23a53b8e39a903909b6422a079c2b701e52ed6017809a911f04b4862488b82923fca444cee30ad521fe1fd84491ed6420a342c631231d0ba60d682b7176909b6136868503e9073e2e4850d039d034e43f82e901a6222416e888a81a70bb4171888e81a3034406980b6a4fb188c40c527ba3fe210293cc5f91cf1177e05c8351016d0b0e2ef82c2a4ef046c04a44238096052433580032031036621180d9018d49d603484070751434e134826b0702434a939c12b22b949c61218afaa4df09a4135807f00fa00aa936d15d14bd22561338265112a222a935c35b0ed5224e17788c490b708d40c3c28d051609a4133824b042505fe42d818702fe224a42dc85b0306213a934c26704ca201e403880b05ce2062933c9e103de2a72932d0031e113ac61e584a495eb0dfc0218e7094cf099c1358a671d622bd27adc03b1eb53ffe7ff864e9f8309a41328fc09eb709a413583811eb5498e097915c9e3f122c78f524f80ba493a44ac89505ce223a930c13122b9176e2d485daa2bb12148ae5235a46a2f82925c1232495497e7db864ea4bb08c48fc525b845e15aa13ac2750a4e074a70cce19094d3c0e0188f02a01b01141f583989d5b122c0b4900c842f0b3c10b821307b63ab292cc3f50892445430a92578d9e1be42684f1188f2045c7885255a3ea3762929c37908ea3fc67f89114a3d317e48f45251859e0512925c601094d443e887924a8cff19fc2b3524f86fe00fc738524d87ea185427a844909ad3a9675286e6a49700fc1de8eeca4931644305524781aa115a922c33f19bd490e4c2844512f149060e38176a44b2e8c37bc0351965134e224814b09a611f408a86f50dee19a4366922501f505b6204816ca32711248c9523f88622e9a91ac61517cd09e613c808895fb2bec57e82989e8348d47a085910b06110235cc6b902320494648523d8226325253fca7d14fe0a6291dc13d0f6d48e60688174a46f136c22950db8c0a436a2c5c5cd0ba216042c591f29c77162471d523587b20f3c7a08e9b098148ce9088b2ca4630484679500f8c26403a917c43119e53d1e1f391e10a06193c35e8f46a45b47fc85b522b87fa4062914c351036144ae03183b72255489e062810ca44b00243ac52238242334a910c0e719513b560a38e829173121409b82cf117204343028607004a031476a8218a3c3100428191e0a207396488181b49343112427a86151341487e1f084c29e47140c791521d82421c7222ec45d2105486e3268f02a433060c0c5901889ab0ff423e815309a916ce0a88ff2857f0afc07841d79f06175c2d981d6a42f04c4086830f226548562c385d6a427099413481d0a17f0edc85f5211823e2cca822c1312089483e2148fb2a41b3e0c0e9520b87862caa894c2652251482632992079c7e454a902c1eb03a5480e088810aa403188c0bb51ff8c263c4c315862d107947f61338269043547ee2f991d0a3f317ec8cc51f7a3421d5a8d2c51d234947762fc91dca3eb17e48cc51f38a5615421e6c3cd23e3385c25243ab80c60eaa8f7c5910c1147b630a90b6a3d714241f384c0a033012c80c51e98aaa15928f3cfc71e7947961328267064d478e0928cf6a3c311fc1f851918a3a464470a51df8bf639e28eec0371cf13cae28b8e7c9c973a447958e4a8193057409482cf1d9102ae1fe804b0c9e194c7018e3f015602b40648072892b023436286bd0d8e1c6434e86590ad6125404d51db9efe043a8ecc65f0d9a2192815c14720e9392601b8431024a392219fc125205509162aa90b683e710c44c740c981920cfc12281f2a3af14742b551a1a3421af28eacab70d7e3d1a8e9c1211e2145f6089814b22f93c462fc8f10a3a300dc25d84c10852044472451cf886232928e6c5c70b9215c28e5c48502621302893c051224d3c0610d8c8d1e013ece1f385031f6547261178caea38f145c0ff8e7ca38b428c87f85729c4f41240288e269f6b11647da51c380ba381a2aec3f322bd11ee2ae847b0d39470670e8feea37f14b42ba509b826e12fa2adc55b213508562b08214a37b05648d95129855a0a62790c5171e41381e01e8e0691a344a4468505ba0b638528ddc43120b61d5a8dcc3f922bd46de3ab8479233a1af27f6c3f91fd946d61fc8e66a3670f0c167812907c2042a8d8ce730ad9) (ReplayFast.packedGroup 6 0x45c5cc46a58d4a305c1118bde892f20cc24b4f0b99ee046c5d749a589f613bc61047c38f8a1f1c31187c293330aa40ef81f4932b18bc31288a8893b009410d449b890a12ea24cc49d0932126c4cc449d932a12744d2483382223c2c4194f47868e05d20f3c34503ce44a2455c6291155228e45088a30c46229235cc6b91e8e2e827a8c3d5243d37167a88dc519ad3d462fe85fb1b9d3d1e35c8b99023a2e9a478c62311e13d1624e849b0f213c2e24e849b1059269e30a89a69b8311243b847c180ce41da24bc8330f82125c3df48338f8a20cc24c883e97ef3704113822917ed265e4cb82c29e0f44947c5875887574a041d548e9805e23a277ec5f9104d3ba61f080d309d53b7e27d85f922d53af62fc8ebc9d3300cc7ab4e979c0a3e8a71dd15323c2191a71cc47f1e8d38d624289409c5700dc0908fe49c3300cc7c78e909c17112492b88649beb407c0908ede9be700ec0504db982a2132a6cec4130f8135b62f4861a89cb10a42724d2987aa40825e6c735179a02da625c8651ede3852269c3f309a5291669481511895267e1f9919291133a9c72d8888932747c438b4991807246924c6c3f324a5163e2c1858f0a5525061c083ff07c50cd619a83370fe50e8e732802b0746037c22b44e582221b5a0b2c4010a0e05940b680bb09ca250422a40f581ea48e24bac02f1ead25ce11b813e92e316e4716496f87d24302247c48f091a3cfa4b6c41f083a04324a0c591090e034c27344e589c6139424480d2927b071c34245ef84ca0abc14c433b867638d21d9c2fb05d624f2176c5a51c16267a16ec2dd05ea0bb44a043ab80c60ecc01f85ef010a38a429d83aa92cf00fc1d98063010d176e17385da92c70fac90d455d86f215721b5c19d06d51d061fe8740867b047c5214045808a3f02161c33d058510361f3840c84eb07f413a46f7806e1bda4b0c3c12385257e1fc8f4492bb0fe4877478587c23f7a27cc4c709f218543c289630c36120c4adc5e907c525563279046929b197455b8f949297049c83449438a7249d233dc1ef005e3e5433d8653001643da49fc4fd20d5242685a803b0a8242fa479c3f31f9d23a6783901e91bf13d423e925891a70de48ce48cf87ca49fa464c0631c0d22ce1df8e98912f155434f8f9a90ff39b41de803f0a8e021239dc0391f7a14747a987148e733d54774865c8e5708d485846958d961b4455b864d0cca3e5426245e5843a263a2cec55520dd1656218812120c213f470c458b845e155493c44cd87fe0ebc76544cb87fa3fa2230c36301ce423a1e7cf0b0cc101ae1d2806b1ef503ce0d780f303610d2e201915a85d317e43008cda8457044484841e984663bf20d9cf4900ba44320d0c41100f9050e01a809680ff11e4277815310fd01f603e840f07ce0fa41ea83d303fe381c8e181e30bca0184125834506a20d2c0d88219021e08cc0a1407d836603b420782e907ca0f4c1e7807d00fe07a42eb81a11be647ca0d0c5950b1e06820f4c5850b06068684484e101a70d4c30e407f81a60f941f48ba307ca0fa4069922519c6103c03e85e507ce0f4c2d1807f1e920684088810903bb1a5466f41a18136195c3928c3319c2339c6618ce507fa18543a0407f87ca034c207807d0b16338c0d9807f05d206cc07580ed081e01f41f2858b06a207740d0819b01a6168c22b83e707d2154471c872b235608ec43041dd9be607a42cb829880ff0f941f4922501da0f9c1e98f831cb2175c2c3807f02f61334668924519c901fe076807e81a706cc07582e908ae01f41f283e7087a03b420783e900de034c91f87390b9a150c7c18e590bae188423085870b3a22cc1a8819b034238040ee8975112e255417b88df12e2252c0e3829d04d9034e0d980eb05d2115c03e83e507ce10f420783d30b16132c31087390a7a150c7c18e590456034a39cc96f12da117c4b9472b8b6e1cac29545e58032007c04244cd82520b3c08581a1065508ae075845701da154490a822a899748bc2188cc7066333d42aa8330845703b423088b302b6066c79d80850032043410382cf121208366b6822a81a717940d98e591f06150c207807d07ca162c07582e908ae0f9c21e80d3041a05ec459846192de133426588df12e2252c4bb846112e913364c688e9132625344c884cd08c3071c3128d9c82f70d440bd4331a31232da106c377245e03dc2188ce919e2324467a80570aaa3faa0f1c02100360212069c0ed0bae161c03fc0eb1e2d01f60d9840f07ce0f941f483d307a20f3c11e81eb00fa078c03f926f01a6092c1a2835106a606c42738111087a08345d185a3215e330a106c20d0662331c39c923f08c2306a39cd0af0d4b08841148d9288c313d44b743319b2236c470f8c14841b10c44b784fb09de30846dc8d9d044242ba069c0ed01d60f9c1e883cf20a63d242ef90811efa066c0d08e3b04fa18242c680c700560814106833101a629120d9c40f05d202240f181b30a96092c74b8f4902be115c23045a3a512338a199d23f174506ce1a2835103650ba685a8541216a0edc174821d251607a403183d5010a006c125834b04310ba61db80631c0e42d41db82e90a820222174d28d251642d40f485d1076e0f3c03183a707ce0fa407580ed0666168c28382e922c2268c1a585850b2209f4304832b0475168e0f4824b068a48a2199c3e507ce)))) (q (q (ReplayFast.packedGroup 6 0x66c06681df15fe147456b41dfa0ce1e1c3c486230f15005600a8a3c80db402c38f401580da00520e3c7fb100218a440141c58aaa159c388871b1c0619647088001012d07067488dff1f3501b60368a0e815307bc86c86270c6223d2036c28d0b2e14dc1ff85390a7e14b4036828b04960a0c134828f04ce02a47ad8063132e39b41d381c115fe28145338a7f04360f54860928e838309a413381c114122a745698a8d0a3a195c38c8f930acd070612183fd0aaa15d438f8ab71cb62a344f78fbd13ed02a629c853f0a5a01b4146828b049602a44f089e513ba090c1fe8555038a15d40e3871f1356396c7ef8875137a3ef44e440a98516164c30e806d051a092c1418269051e099c0548afd1602070450481870436077c2a98ab906ba0a720efce910cae1a3c146828b049609a41338187043608cc2a99267053a09ac12941c185160a3c146828315fa14e429f8fdf10ea499c54e8ad30a3a1f5a00ac01500da0a34145824b050607041b68a0f03be278412181c483bf161c2c9860b0152232c58041c18382103c209801500da0a34145824b0b320a3c1da83bb0a9211542978a0f03be27740548afa83bf0a34145824b03be27844f289c9048615540e39189135643244de41df851e166422a80a915ce2b4c43081df1c2608e454e41df95a600cc1fb825b1412263c34a845d1c9502a60258243039a02a412a81ef03bd071e2aa885b038d077e7aa865d0cc62adc72d87251d22077c5508a9b06c647d43a08a6b152a18b428487fa83bf077c2aa87410542282c7788fde8543189c8cc41df95fe28141ae804119ae08e490941c1802a0a2c2c9861d00da0a341258587050609a413382650382061c10d855303be090c93889e1160209ac14e8a090e5a08dc933836d0c162ae42fd88da853b27840178e79012e17ec32b8ab90d1e08cc933825884d7093c1ae8ab9046e28240178e790c4e1f720efc28d0516092c3fb41c7937a00d473c81430cae1a3c39282550c4e1d020e2c9dd13ca164c2c3828b050627141b6860b108502a6025828b0b2618741468283051e1a2c3448e5b1c063d5405480ad15fa2c040a383c507f63d6457c90d115dd0706145828d04960a0c5148a27145626bc2aa81c106da0dcc1348267030e086c11b831b06320f844f391eb005e39e42fc8a22838328a4146828b0496164c2c3826904ce061c10d83d51bf2070450b823304d507060c389af0062289c2c985870382279c11b826a83831554515826704ca39e404b85f30bf2195c7e78a230e3208cc195906b1f3612cc88b401580da0a34145824b0b2609a413381df053a187410d801514560f541e08df90782165c2c98587019a1544295803f072e400440788270c4e453200ac3d50516164c30e83c1051a092c00a82a8819b161c14185d6802b090c04790b500de165c2c3825b04ce09943fa80890fe21ffc3f988030f9e1d94150833505b617240f082c30d521a0c87d867703ea38440e381c5038219743fe80150a56033401f8397229e1fe2154c3db07822c041548a8106c6203a154cb0105160a3c146828315fa0f042c985871d96182477e8aee853b01b4146828b04960a0c1e08373011206b46fc91fc83bf01bc03689971046077a136c7f105b61fca0efc1bf051a0a2c12585930b0e0a0c13382650a860db430581df04da22fc4908927125a24bc14e85a90e7d09b6133826505520a841368925125624ec49c82db0b4a1a1a136c2a104ce099434289371252248c0f082e10b5209b2342c26704ca18c43428cdb05c2247a154c8bd11821a1446141df83be093c44a8ab9048628720efc28b0b261874133826503be25a44a4896b12a6259446e82a90b3e1cfe173868783c209b20efc8d91032077c13382650d0e25144a7829d0b520b9c13646878b3e266431186870e7e442a46cc26704ca231c46688d911b60b9c900482380da00f4119921280db15042c9858705160a0c2a3854d104601b45588b0110b60db430588cb9f822ae242dc233030d211e1f490c890870d742fd892e80db15042a3854d104607fc294826500da0ffc1d4904110862a9c4e0803304662ab42aa8ccf154a17ec73c885b13e5210e2a085470a9a208c132806d07fe0ea4820804903d6073414585930b0e0a0c119836d04d7182c7e741cd84860ff4866406d8a82151c2a6882303fe0a34145824b051e01b4134826704d6061c0e6821a90470a341418203216a39b414585930c3a07ac125828f1086211c57e8a9d15a6147441148478ffa211c510851d142e232c5474a219442232c55e4847944e232c571484395622a1c5538aad0a3a1ff642187fd0ade211a835ca171f7a28824cbc03d230d1bce286870b0de61482449c35d04a921e602b928290ef2a2c0f789c485bf099c132887705be224a43bc26704ca21dc16d88789197015c1fb8243219923164cb860285db0a7c176489584ce0994465826704ca0b8417888c485cb17ec44a895105ca251a833c35d06c629ba810c3af10e9400e4f28fc113893fa67049003228d2a367f78143006e2a32533d27106c6419c0a3814902a2299a7f2c1331c493f7e0209186901b202416d880c9f9f28ac50e8fc186ba49a27d1c83d107e188c4204f8f8a8e15140f14f7b8c461f727b7c34506e53d4e1a4861e906738dc4198ba697eb2fd42fc8bf08b1b163421f48339736) (q (ReplayFast.packedGroup 6 0x347084551889213d430a92428a6f11cc8f5452f9e5a45da1d2c5d30ba20e92295c5f30b3914567f78e051c2112d61f5848109063cfc1ca8439096913e6110867a896b0f641f08f2d0a66145401083a8895f12bc4828623120512be3158627123112ae48e89070c62246a24cc2370141117623a85f91f2d0a760f780310539110e2f18e9a878b137484e43ab868e05e21b5c47507f2405a19fc3e5072907162149116810f08a40e2406380c60ee4043433d807e0eaa19ac22319810b9e11181ef219d0b961148ca883d3158416881e885bf100424383e285b7104c41e42c3858622a431688a0858718ac31a88a485530fec12186150af10a862ef817481b30364397429d8096196a078c4751ebe17e427890150e2d033e06780f0851b08bc748428b87ca0eec1cc426d896a12aa134c3511ec5099e2da82b304f9037e06f8da084cb0c447fc425b88524a1a109c0190211080e1e584ef2095077e0ef806100be35320efc083010a07e470041d189ea49620e3c55507fa1b720a1c51d105d01165da8e410321005651e8143008a005410e826904ce0744111822713de2a2c10c83d5002a08742c9858705160a0c1338265038d07460a18045002a08742c9858705160a0c1338265153628141f4821f19ae071e0518139026618241b983288287011400a822904422a6a022c015008a08a452a4045802a08741348265008a151c0ec804113d103361c68989130e1b143118e8e808b005410e826904ce09940e881d3008a00b402085170a86151429c89f7140a061c1098219141249d411e855313f6282c1fa838d0d8a1c6439291e90aca0a9c79e89fd0c4618945008503130102a60178e78813b1ccc748401594aa28f400a859305160a0c30e81df038e0dcc04e841301522c0454180cd0cae43a40a140cd8aaa1c64066924f12c22b5c8bc8aa0819b1c642ce85f30d1e1554046828d0506099c13289e5005e393c32786531c7e0334578833f19b60ca4119825b04061d7c3e887dd04b23edc35582c2819b140c94781db21162ba2054c28305160dcc2c9861d0b2e0a3451883631ed6206c3f181430cae1a3c8a3823d1d5e47f481d85530a6e033414e409d85060a2c0e3837303be164c30e809d147a00542cb858714ba09b454080a90cae1b1474889b912c2493c1e08a6b14e614ac81c80350a3a3fd41f3809b0852182424c8a7881531554141828b06e6161c146826704ca1c64347859d24ba3e6c2f98a6f0a2e0ca41198a6b22f229cc73682031372175c054426d88060a34145828304d20a3c133826506c63dac0a186570e321a3c8a38259047a07ac75791fd0426154c1ea83e1053a15a42b3826d24ba17cc28b90d9146e08cc76d8ab5002e130427c8ecf19a9050e83281430132044419e91e5046649b454a426d8d1e451c11e8eaf1365071e52e801503be0a2c2c9861d147a100c2c38599038e104420985070a121824947908b04da0a845778aeb13a62b6c30a84491d5e414c48b879509223c6a150d28f211602342fc8a590b3a1c4415088d3149d0a8623c847513b2414c532426d9c9e193c3648efd15d6445456d41c7802a077c14585930c3a28f42cb828d04ca09b475791fd207637ec2a983d51bf214dc00b82a10a8a0eec2a685491db60b6c01782a91cf2071c2b7862510750b6e4e4918913790aa60178e79108218bc425426d802a077c14585930c3a100c2c3826d05420f4c1f38e7f0c122bbc57c85f909e220fa150c599051e40e41da8ae702ca115481a8af884db08f400a828b0b26187451e84030aaa09b432486cb0e3e3cf415083c1076a0eec0b28acb13b22b7c4c780371c4d0a8620184151d960f4c1f28e7f15d64774565426d8aaa2adc72d86bf1d223d642ce925d0be609b420a8ecb0342274a136c3c10776274c4e289c92226426a135cf3d22e247d20efc09d13d103362b78814813b005451e80cd07d2165c2c3828d05063ad4101809d046e21cc051852b027228dc0ef87cd13b9077e2c385990886077c3e689c883bf14745298912813b0a3400a8a3d019a0a0c75a82030b2e161c04e88730a5629540ef887715162acc28e88ba83bf0a0c2c385930516099c132860b06da22da04eceb5013a295451e8015019a389452c855503be2a2c8c48ab283bf161c14682830406164c145826704ca077c305836d04b60d74172425b854227920efc28b0506099c13282df06da21ea04ec015147a0a0c75a83e908060a2c04e90d303be008c12d80bb04120f8c1b6826d051a005451e80cd0506080c135926910ee1f4a135c26d051a005451e80cd0506080c135835d112a400c150c1ef154109b62c98587095e183a135c015147a164c2cc8cdb20ce234409a81650921096e00a8a3d1d6a077c1468597013a434c29b80cd0506080c2c98587051602cc1b5861d0c16096c1358895148509ae1338265049e09b443b425b84b649a443b425b84ce099445f88cd11ae231c46e88db0ade0b9c55c41df813a0a3406682830406100c2cb858715ea02dc738852b06d61dd40ef826b0a3a277466b825b15fd09ae56b89c91566096e1ae81ef0f01077e2c385930c162a6c5458aa106ba17ec3c440cd87d2165c2c9858705160a0c7a4924f00ba37cc01d909106d639c411a82370a561dd412d90dd0c3a2a84305819b019a077a12dc5930b0e0a2c86e861d0c16) (ReplayFast.packedGroup 6 0x1dc61ad8f268edf0244803476d869e13aa343c3e3092119fe01a8c9a803b007434344c3803a130a2e8c01d0ba114be00e852e8c6300743184443803a110a136c01d04d9036e00e80da84d3007413440df803a037a067c01d019d0e8e00e83a28bc7007471e43e3803a178a1e4c01d1f990e6e00e83e28057007401542799c5e09e20e5c4390a4a0e6a009c013079219fc0e5476b844e180436e4769824a3cd23b3c26104c618e20c4c15307f6046c7ce418585ca41e20bfc17f031206140c088508ecb16f477c453ba25642d473684210a7638a44b34763846e21ca3aecd071c291d6e6638431198519ae313862b109116d62aa85b487ef015c1fb866b00063e7a17cc2fd05f21fb23a7c37908ea3d0a382c1130e091cbe00e83e70802140c1f18ed91d16160a382c70511151cb639681131a311cb67308c888d33193c814421b859e04a48ac821a8cf70f9c25784010e6518be1138d7a866b08b419a43d18b3e0f422f0c1eb0399173e01a8f9c8b8b19ec30143d1854a17143a790fe870b015c8594383806e39ba1c0c115192d0dfe64a8cd7023a33ca1a1c243023300dc7c640299fea37dc8bc4027864a1832011c22719510076014801d0046009c08c83d121ea0d0c2f085cf070a0e0c00a859b0b620e0208cc77b02320f443b94119823218a41bf87768bcb36bc6db84d31a39083666b820d10c624022d7c45501ba139a16fc3e10d3101f603e8eec84df16bc13741b387060b7a03ec1b300f90ece17a83b28bb70fbc86545a788064152257c3e71e4510861de84ae878b10841e24349869238c2055c02f0155168e93988b88b070f543c2447b87f211ea25cc3791ff511ae111904c86871de408c837f07a200a400e8023004e1ddc31790f4860b0d0c156830506d905d626d817486df16e42204317862e0dba1eec5a3240d0f5e0ee8ba286ff15243b6431f86aa38c213bc1471f3907668b684a28233340439683d70e5e04641bf846b18122f5458d803303b2145c88f838c83b31cbc235872d199e0f5c58d837f1812383c5f38a0d14160c7c014801d03b20f741138cdb04ee07a4760446b999e08a41eec31f0ec50f5e1eb83d188261db21c0c38307021ddc235845f0eb642243b842458486091218fc72f175e1dd41ee83d1004e0c7c2c18429242e160c25c87648b0717943b2431f993208743b290790ca61b04889858302261d943ba877f05b21d743b78325063e0c6418687790ece1dac3b485a70536176a3bfc72f0232124c09e84b90efd1df60178e628eeb333c66d872f02320dc43ba926b17a91dd608c837119b60dfc3ba926b1aad1dd610e803720f2193c32986c91c7e263c3b68cdb02320dc43b5835b0eea35ac1e08e2716a11dd666d811907023574667837124d51cbe397811907a20074050809f21d61daa397c1190eea1cbc66d477587a2007424c472f999e0d6c6564583823232b21efc031203104661bf8ce70b060f7c3978baf0e5a046401983dd07a212e468191d507ea192436591268e5b0e0467743df87be1e342c185490f0d046608c8b408b071424283858307be0e043ba872d1bc11dd61c1838108a21cb46e08dea8e5b10c43b7458387060e04228837f1b9637046ec454f826641a21efc42906fe0e0c2a78baf0f021dd4088812b026e11042c18ce707be00a401b838b0d8e19647b6809a8a9f0dfc00e8e93087904661bf83d70a1210f41c1838107ae141c2288509023200743b2854f20d2304c61084b92359153e3b2838307020f5c283845102320074011872d03521e3c04180810efa153c231879287af0f441eb885c8f0f1e443c98383070211ac22f877d21121e3a3c0c37f08791cbe21483dd207a12e2396c4b91e722eba08cc37f19ce04641bf843d0ede12e62188cf682330464088801d0706008c1eb85091d9604dc25c87650e5a02dc809815f033602042a788808e5b00dc1c0872d0136193c32986c90d823a1c61f8cef0052007401180272106116487a44b986fe04641c184410b0612e409b812b0a120f7c01487651eda1cba3b2c37f19cd1cbe1ee83d123a1046608c87750ec904663ae811919b6024c0138f0b193244c43ba837f19ce33dc397843108261e32397c37f19ce33dc67e803708623d14277872e8eeb0f741bf8383087a11042dc91ea8ecb0f741e890f882331d748f1802707ba046416c8c99021a0f448f585090bce3a6c25e475f851239523a5cfd708dd1cfe486890b08be243a399c47f06fe10e421b85d08d2b161492444d389ee134a0dcc28704f606e2278c47509e23c722ebc6950bae047c0918ba68e5f11d478e472d99b60894667449d893a043236ed02310ea10a428b91b10949073611481cd048600048e046ab8bc216c430546a9837608cc8734695a2ca2e6a2ebc6952446175c5fc4695a2ca2f1a343c05f23190d1e245840921890d161a3834501751a1606e92368bb7176c880874a869b12e446a426582020d341324683856a0db233dc74b0d2e441a32dc47f098118c64ad861c8c1f0ab4189836c8baf048c5d045d19f9a3bca2dacf5504860ff47e445a581220ddc8db45999cd240a2257c03f1a3d12ae25784aa8b2f0f641e984148b2710c478e4587806e3fba261c4830bc6130a166c2cd065515be1f5803f077e1ca41cb85230a4a10dc79690db098101f681c807d1d5d159670185550d3a))) (q (q (ReplayFast.packedGroup 6 0x246411d824b1752312c5d54335983a00a45f7424b9812300c1ee84f5121908361e08509002a103487684211cda00fc29491110a8e150c042808900c235fc79c8919041a0b3414989f51406092c12184491265083611d873f066a083248ccbe1246a2f9c22484f52485071e0198f550cba1afc0e384731fb9245e27a856e880b101423f839a9227233c29d490f863e13822dacbe3171216d458541618a060f9c200847f21a213840b08e4d08aa141434a8fb2921710f43ad882c850f3dbc143914491f30fbc24288f889ab11f426a49079b7e241675e8cda84d300f40dd82470d5209a2481c43108dd08d687081b9807608d486f81b89203008c1118d3291f304bc260442b88561d52001c1490005134e68484d31ae923d62c0827c87270e4c2de85d0817b05bc12480bc91e303243ee45c59c061712476c87312e6389246ec43903c113a610e825109d2044479848db9cca4112379c6f3214123662af8e4e91af122c1cd48cd9066232e09e87989013039c65546a183de2e72109c12f090a084c7f345dd86b620222d1d08d0292168a2bbc1131655156e296895c8a3f15e42ad86a10aee15d42ee850d0a3d15e62e385c90af1135604785551f0e13521d8c5fb045a46421d3c3ad0a7e0e9a1c8cc4314c641420f0c3b1074a0e440f04505826e1412464c1491f523f0a463d0db0659230e8dc87108e974454224874a890f039c5cd41bd8a7e06f21f5c3b107d6101425a83c9072e41f400c84871e7d2306091811d191122fe0738c9c891b3994229848d0211123e30a895c85ab149479f848f1dae0b5424e476984621da245ec5f90db922ee00c8398917346fc1d448b79f7a397426548aba31e090c38d86911e1122a630088a78a3a3fd482d86c50796262a029c0531901229644a80988ed339dc1e587689147180432b86550e32385c7588e1a892b12547fa4863886213ec253913f0de10896112822919ad201e20d84ba80a737747f7864f1c06195c392868f15b2014c6ee47318452157c04b45a39c0a132a2b7c8071f21157e32b88630c9d0f0e1ae8808859b04dc01f83eb072e10dc39885230ade3cfc86d81ad059a077a094c233026e12148d982cf02520f0c2d1855f034a160a401c0491c21014e56e805286cf0da41b382988007046c72880031005014e0298dde90f321e435e476f86ee10c41e643d38c020de423c876f0d3a1b2c37383d2914300f403148958486089432e86631cb61a3c2ce82f704a9223e1bc8848911700d488246d18da2199483a487b9ffe026243bc0331f4900060008f0690c71a3c3928e0300a5216e111822917b5018e0ff806280531554014485187e63fc2425c4311ee221920e3c377038e3d52417d1a11c291d3e1bb81c71b711bb62188ff50dda20ba101c057011e0fcc432874f1f16080a424c1c70e91171642485648b5316a42e2458d8b021632424c741099e132a212c069080e010c1f688d110e640ec39a820902be0814212839a90873ee45e6480584120e6a3b4c12521521da2165c15b0596201241ec15120d9194607386509077155492f482f88ea13bc300849e8feb11d43fa48239e5a3b5c1cd46ff8dfe44ea34dc14923050ee61dc88c8867b10dc76b4281867a1a6a0f0ced7207d014e114855504860ff404381cd1c221d043a484cb21ca15d40f090a300a60d041404817845207ca1e9c3d31f8a12920e3c665038d1ffe3ff8bac902b11e4649480da2fa390484645eb9ada186c2f5839a90171be426b4809844a3c6483c40b187fa054c26a86ff0161201e37f84d4825304a491348058252042a3ffccf50236325a10ac48904291cbe23f872e8e5b024c39647cf8f9e353a3b2c5d30ec90f4631583d0890f121c7d8473386360dc22b2c08f0ac912d61f5873287230ec425a433d87220cf20e3c08f038d1f6e1ed8ee882cb42540b241a9835202223ecc2ad03a50bc617888268f731ee463e8d53029234823dcc7ff18a6052c62342ff9e2647fc93d863510950bee2a1866a85eb3c2c64c42eb85d60bd440542f985f60be440482ff0fbd0bee3dc87b705f61f12335d14d0cd649f440b47438fb63dec3ec466f91de23c447643b39146265445588a685e32094311882885c747fc8a642e1900e203417082f110090b7616e88b70766251c171895085bb0d5c16e88b686ab0d5481842a1854202da334c6710cde19a47018742900700247ce46b182a23b4a219c151015d10ae219842b0d6120061b887c88fff054472147fd81be115a3fdd01d1f2913fe1b184ff03291fe61b18ed08feb048449f44258056031e21280c6820f007c08347f3887a0ccc3df47f19666049459c47ed846208a466047dd82362caa3e9cb31044a2cca3e8c11f19b11f3e090811f1b8d1f36582911517511e565cc81531751149e231882487a711e48d7427b9ed2412210ac3d3090e3cfc39441b9837608d401d81ff03aa3acc293827b03720a1412582151e1e3afa317c3350c5d1e4e218881c8f23049c74a478f8446087c66b478d84b6492a3c5c2cf1e3d1e2609190c68f0f2cac4478b328f0b23e45d44171852e0a4c0b88e8c86bf1dc4667835f19811e0623f840907351dfe1168601024622223bdcd0d014a35ea3bcc60100860fb481183990eef10a428b8ec7249516ce23a8ffd0b651dd659580a51665139e273915709c11dce3a4824324c9) (ReplayFast.packedGroup 6 0x437c097926311f61cbc6578cb1048608741fe835b086632e214fc3bb2046010c14585230396010c47d829f1982335c65882c785ce2cca14fc4370852145c1fe829f058e087c18080ad19290c061ad824307fa052405742c799160524045c08b16610a7e1f78caf053e0f7c52f8d1114c21dcc7968ed71282343a14fc0e7165d053607489090782424485890ad081a04e410e817d02e6053414f82c7060229143e5430182921f2a163c2c719aa05443a788b708fa342a163c2430ee63c2465a91730d150a7e121817d07fa1ee43b880ae829b3304661814d0bca33246258cc4829b134c6b840e987de05f41df87292046242484890b112c606bc09c91110a860d7c8758956815b0d6c12183fd0aaa089c3b98255015e1a2c344868d02a205240a7814d1cb61ab470186db0dbe15b40568741239a15d42fd85f71ec201543a987550d4e1c3437082c70a6215ec2be844b21f603a4238846f053e060c18043df86b6052408a83de87e305f40a48b31006622fc91543df879e132a16ec0e716390a1e02582dc80c7018c5d3406b87fe0ea403580171ee9091628b828a8117039c1ef4063836a022c5c38063048a0fc42948287081507de5f48c05180607dc604440b962e2c3458a8b1b0aaa090c8f38db887e30ed42064323828e4342143c04b050e380c8908ba885bb41747aa42458a52018c16e87851626091460642dd80c614a47f0828723c22e92143c647160a454c5d1424590ee2ffa106cc131eae308206ac2dd19b5018e5c3820d216a00f4031912b173e45d406a852d07fe0f9c0be850308fe090c1fe84050aa615d439386650996051c74e918b0c6108361e0820d173d037e281840108fe0f9c0dd83c907360b7c06f84551c9a16147d984af0c160c8c1928eba841b08345d2824b1751083612183e702fa11fc20085030736154c1068c1306c614044ac82871269083602b90851c1105862f9920e811706d40b0820d17162e245818b95048a2e3c04586d0848b46547fb8b8d089a2e4a106cb05009608341da840d048a022c205887717d20b9c602408b802a0ffc045424597c62f5c91a8244841b2c1410683f1089b0eec206440b9806307425a8be087e33f84281840108fe102c22683f11626303c5ff84b58eba454a226c6470d7a3c0c58b8e151621102e7f08b0b17b638ec5ee4161836a2e1c5cf840b04860ff41e083ff225642d40b083a50a5a14cc25a85d1184a113460e8db91f8e0aa2226c3fd140a090c1f38503080a11342c185530aea3f2c3938bbf0d2204c48718cd68ba3155411185750e3e1c9c72d869122f2451c60444b584860ff45f185550aea179c39386910cca3c242658ed517b1102e5cf83c10816103425a85d1181e092c60e45d1844617446068bff0a3a1c4a2e8c2230aaa090c70488710cba0d8c72d9179181112d65ee824b17c1102e5cf84211cda149421b85170a46102c25a83e70ba2281c50288228ba3090c11187130ba230347f48c208ba30f9c23f85031d1600542e844b58842090c4f88bdd13de2f8c02b8555216e12d491a440b886e10048888b9d08020f6c1ec85f1181e307422484f7081620da2f8c2230be21c4e7e88db88be315541218c0d1402280c02b87730b3642dc66a860505a2184c2f846d1a32a2e320a9c1530841179e5f18bb30aaa3f2a2a8c5030cb50b5e38c8f9a85030a047a541b580be329402f81b5186e3ad416b8cb7198e14de14e8b3885af0f044b783e91e6e24246748cc719e2324467b824300ae0b5a271c3ff212d0b5e27a80b0836b2e9c02fc05f17360b5c0da43358a0612bc221865a85af30ac4848c9d05ae43846548243066a3d5432e8e5b06cf32b464f802323f10cd65a88b4f00460d7438991f885af326c59681d785ce32a20dacb9b036a30aa0e3ce2d063d06d60da840d193a328c1258ca6836b0eec1e084130a920fbc6508b2d193a32a46568243038e155409c8371009648b20d7d023096638920b0ce6d0a7242d20a9c4010969022e817843711b901ce27a891480bf017c0eb808b026a05840d88ec300e6054c0d78c2d187615548c48c32835f31bc6338c5b18d220bc6364153963e2c845939195164901ce839821d026a41a4016850907fa0d9c121815300963d5432f8e3f00e603840d781b5028e0d5c057415386ce090c09a816120e608748348019011606c47618509165e054c80d88f905ae179c1878e9a82a7138c19a8b7b1692054c5b944e396d62db45a2815390ca054c3684367826a3b0c0458caf20e608746618ccb066b0ff4047855506ee38544c886bd0be614dc34e431f921e138a0b0c1b108fe05ec0b0424ba3b21d220ebc05f170e075c58281b1041b2e945cf87cd191e3d520fbc2430aaa47b20ebcb0503620584309804b173e09145d541b187fe0ed4765417b8a1247ac18f8349036104ae048847d06f215544284061889225f202fcf3907821424876840d00be2e3c5c98551172d017e1e08509081a43b479c805f182630345f5861509ea090c49a86211309017e10683c10a1200547658df90b2e103487683e71e72092c0ff803d1c0e44f476281e30ffa018402f81d7025604dc25e903303be0d9c8a481b102f607da095cf410256066c3ca88b4849714242cb840d07ce24641258137097a47ac21491110e7e0cd42248c4b12f213d4612473f9c8a302485c8c028497)) (q (ReplayFast.packedGroup 6 0x2f544f589ed080239b421082150a2e10a45e885f923d21c5c70b84a7093e044423c8393191225b416785d681930b940f9406b88620daa01cc1d700d60a340788039019209ac3fd826b006e0f7a135c3fd196608847ca86570c9e1c6439285d10b8a338a064c0c9006a09ac14e85e7044241e432b87191f7a1c946f3829f216a37bc29682a8853f08841a1803500a509ae064803515822b143988dce8193360c5498a97006e1cc46c9403980c609ac01c80c908621ce4225403980c6090c4d2829f086200e40148c1d08ea212c5d2912b216a111c296848f18490a7e03189a50486300c60484750c2a0a7c30a806308ea0ff45ff844909a21bec3928741180909ae12183fd17c22f6c23a84ef0e722c2c91a826b053f44ac26590b484d7382c5ee40f183ae01ac14683fd01e2331c1358323053d0dae1bb80350aaa08bc28e8494853f35bc5a98a89150a10c4891875684d703c4663829f1986332c01a826a853f333c1e08d6f1aea00dc2188615109635c48958445087a25da146c06b03ae0a34169836b08de14dc39c87fb006e0a7a29bc0370bca0a742f3446f84860ff4659803504420274237436b80c60dac21887391616112e0148b1686d703245ed42d38486100428383c1082a06843fb428d80d6075c2838ccf01e2330c146843109f643c2165c19b11310a3601b8d731b6609ae117918481e3018c5eb8be917ea2fc421885551fea147484c40c9853a2c42035c1d707fa032403580f1048609ac146822105960b4c23a8f95013a193c2b28b3c85a709ac29b42cb8442090c1fe8f95013a275c4ed855f16f50a36225824484d7244c7368517010e32ec7ca864f1c061d2467541df896a378a078c1d7019201ac0788caf1992331c1358ccf0c2a17dc0ef8cca84d711d4047826b198a023c4c68555199509ae5af8b6511a61a620efc3ff07760ff42aa822f051a195c80487250a2e15c4145852d205903c604789131cda108428b8429199e03c466481df04d615b46d7426b88ea333c30a84f507fa023c22484d10dea12e466541df9b661554117859881e335cc6ba8d711aee13bc1bc857a80d7018c03580f1173e090c0ef829d162e2c6c2aa822304d5077e58a82e71839056e7088c8f08ea0de488a8849162d03c61dd808f122639b421085170b7a148c21489a506d6156c0ad8c0d181e088c078415b848600fc1fe837900ae056c23a84490c2a02c426886f50df63a9c372845d0c6e28145038bbf19ae077c7bf82ca82b700fc1fe808f1402280c60e81df044617e48f488970e2e11cc23c8e17177a129c169815b2405156e1fe808f184a30841118475112e0de4609436b97de2fc45f58bf50aaa0de41b544cb888e156a009c005002501ae0318bd717c2132c5858f550cbe1b3488a8bdd075e2f5c2da852d00d5132e5f084ef08ea0ff4047891308422f74214837917c644d45f340c983ae233c20085f10996032401a83a9053a333c2c58cca875300d41dd83fd0bee090c7ca86570c9e1c947018e110e92012423883a90a5a15d4308c555167917de01a8b650b16333a064c8cf07fa091401785f704863d5404e865d12f608a455b80c924ee34422fbc50708020eec6bb8ccf09f617e42fb424596a60a7c5ac802d048a021a265c5f10802141c4678b9d09960a742838401077617c46678bf509f617de1f2898307c61a0430485b9067d132e1fe8b0d162e2c6c2aa82231eb21c4470186db0aca132c3a08473201d17c646780630bca00d42f3829d198d179e5b08b7713aa274439845e59b2635cc54b8a9311b22d522e8d2551ba915ee2aa857a8adb15b48f4457d86f215ee2fc836a8adb39cc22e45338da63fd228fc5530809134e21684350a3d12d64a6874888e32d7c5b989cf139a1cc2237cb5d138e272c3988b6e886729d45388d550e623502191ccc30c7e332a166cfef0cae193c392832283af0b3402f8433089611bc0eb8c9c88df0a7466583e707fa08bc14686570c9e1c647018e57028e333c92e9199198217cc09b8e831cbe322c83f8cc8889700bc1ef4433965e26d44d88b31006a1cc459e440b93422d02191ce0307fa1d042e284cb0c260c8c59d43f1818a436a166c05f059a19fc64e8a33145e1cc465442cd87ce0f0487690c1059a1bdc1ef83f10442102c1a19079149a29442af8cea8817291c524873119c50fc66628cc91996312c66143df995e32ec51c8a350e610b361e08509002a0f9c86090ed1cda108428b85470a8644440448d7f07be0fc4110808710c2295c166823a87e343b45208cc5199e332466582cd089213d4117823b12290f7e657808719750d2669880871a750c066d389a11b450a7e5a98b59137e26ec39841cb88360c7a0a6c1b500c6053404581cb025e05f40778301053e00c407382c702ff039c1f78cc310ee332491584010a06196c0a38e9d069205fa14fc3011662029409783ef16660d6c10f829f028e05443088b3b018a140c257836f0cb50a7e12183fd015d072e0a68301053e072c5958b35029222dc59e4301965e32bc1438cb2853f039c14f82c78062012c0f78f84853f322c1f88cc283972d741f88b4281170a7c931812f090a0c041dd9023086e10a4021828b0a2e072c1fe83ef11f61cbc04583df058e335a1efc0ad14ae33e459e8ed71fee2504675408b81160544664430180860a7c1dd9023086e) (ReplayFast.packedGroup 6 0x9841319136825302c40be80a7007206fc05581a1036a03c40fb8ccb04960a741ff83b5074a090c5bb8b830786245c66b812916910a7601b847115c2061a0fbcb7b15e6061c6db41a1815605f40538039016203c40d081f7006e0ee414e884b19d50a766db83331bc507de0558baa834302ac0be80a7007202c40da80370342332c121824b07820ee46f28e071d8a014c5718ae5078613d42b78f3b19ae452469341a1814e05f40da80b101e236dc6f3850907ce43b46f187490cba47541e08596815705f4053803901620ddc078808f0aaa0684055829d006e07dc7db864f0d7a3fbc3ab8b30853b02c40be80a70072068405584310aaa0ddc07883fd011e0a7423a84ef1f6e405c35e85f90eae2c6a14ecb150e722fba055c0b102fa029c0da8037053a0b5c058829d014e05f40da8555037e0ddc598804b1fd6331c51d8a3f1482322c05582d285af3fbc32b864f0e4a112a169c12905190a76053817d036a03c40fbc3fd1992090c114809d1675068605881a107820e1c249843d0f2506860be80a7007202c41bb80f107fa06d401b83c1077244f47038ec5248e012400a8515199e332427a84d5034207dc6d58aa91a2e452479d41f78892331c2848978834315543f691df198102c60fb8ce303ee029c0be81a1012606d424980b101e2010c1dd828b2046149421f841b08662cf467c8ccb1eaa197c366911519d507de0d080b103ee2cd475a8cb305ce330a0fbc0a702fa068404981b501e2010c7f28e2510e6252c088821d07760a2c8118517085215541fe808f05a63f4c7ae80110dde1b9c38c866723ea175464c41a182fa029c0eb8ce302fa029c0eb80b107fa068459a8cc3048608a404e41a182fa029c0eb80b101e22c4402581f68163068414e8ce307d23cdc053817d012606d443f804905ae13bc6658243192a02c468042d781e233e214ec1a12162087484881110076153c1f48f37014e05f404981b51e7203c41fe808f0aaa242416b830109de0a7466e84750aaa0ff404783792232466c37389068603023c6e48d2107a6335216bc5551cda108428b842905a63d7416b86ee85a73354300856b0e2e385c25384a509f611e469641a182fa029c0eb81a119c50aa61e0913c834306840be80a70072075c078808f0772338423a84ef053a223c66e429d8aaa124c6d1875b0afa333a0d0c17d014e075c67180a702fa06d401c803d03ae03c414e81a103fe0f0489e924705523cac04342a99b4a333c28481370602165c0bd41a182fa029c0eb8039036a0a7407887ed03420f04703804919a21554661824319ba223c70490b7112a133c43d429d807a0aa42f090be83431fb45668dcd1b4e2b2466a90ed0486157c6e488a51c11055e1fe808f0aaa18043b740f38a3a3fd411691a281e3029c0be80f1012606d41698157086203cc0d08739167a00a414e8847165d0a76595837707fa023c23c919b16650686665855501e2055c053817d012606d416980f306ee0ff40478b310eae1af434e84791915055e078815712de06841dd8ce2834303c416980a702fa024c0da81a1166a3d5414e865d1966396c423918f19a1072e8c7860113250686078815d877625ba0abc0a702fa03c404981b509260b4c1fe808f12de03cc1da83bb1b46338c667875b1a2a0de42aa85f909f6410a079c50702ba122c093815701e5061e01b837704860ff40478f550cba198c35f8725071a134c74340f181e20c8c0c3873902fa029c0d082d303e60894478871c830f05f405381a1064603c412182d307fa061c7aa809d0cba08a455b86bf208e3a1c0888429095e33ca0c3c0370bce0f9c23f85070802029c1cd8553072208741128187026e141439781cb09810e4601b824307fa41e41a186570c9e11c43928e03076a384402488b8864705f405381a101e2075c1698b351eaa00bc32e8ab71fde338a078c0a702fa06842378323086200dc1bb80f1037e0b4c1fe808f1d0e1af43638e030cb21934598804b0e3a263c682876724ee049411e83911d723302191c0a702fa0684283846f01e206fc24783fd198e28fc51d8322891f0b4c598446f82fa029c0eb8cc285a705f405382d3078225ba1e9c05707a50cd6200833488970ff42e2444586f22142219c3b509c50e4e11688a886d7488459e4129a4e604a21a4c3f31f750c8e1f3847f23aa02ac324865d09890b4e1698322866721e47a6432383ae0c8c2498507199e13ec485432388020f047658cc6855343b46d241a183ae2e7c03181a117461ce458241a18486018c249850708020f0420a81a1066610f4498428d8fda3a4210ac3e30c11075e294806b842a075c01c806b03ae00e40788215194a0eec1f2828d053f0ffc2858414851b326c1468ca71952023c2aa8b2d131a328a146ce6d051a356c25a8d48851b145c0438c9c84d70ddc1fe808f0aaa14ca10ac039173503c601c81d701e20854035c3fd04d600d4219828d00d603246a4428d94ee29ec6af87311a8909ae69a8a6d14d234ec01b826a842b00e45e180f11792018c2188bd100522f12078c1d7007203c410a8ca5195200d42c58cac842b08545368a691a762d34017826b8e6234c210ac3e5080239b421085170a460d2401a8c9d04860b94043809714fa193c1e48e030eca38248958d5a81e300e40eb806317862f5427d80f116122f441738bc481e3))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc26083e30b7238b416f40ad8156015c23f83e708020e6c28180a70926018c01f82c7070e411c32b871901d200f405684291f660f8c0ff82df0342036406f41a188fe140c20083e7199e497466081312396181c0e384ae81d3029c055849300c600fc82386570e32015c2aa80370dae10a47d983df0be6147492d4057814e02ac2498063058e00e40748113023e322c66090451d06030c732817922560d4475c805681d3029c055849300c60b1c01f90470c9e19543648673199213dc0a888650326331431f80e1114232ba056c6d7007d02ae5cf8cc70117487401fc08b048602ac01f817f00722cd415d90b119ba0874438836319cd02ae01f80a7011602ac2498063148e338c52480870abe1cc411481cd0a2e00b437b809903d6047c73e8cd0815700fc66f808b007e05fc59a8ce304962e8a045ccc3007f022c01f8039057602ac07480ad02b733a467987732022334a056c03f00860fb40558e6d08420ef4858821d2122044407480ad09fa16f421f8529085200e415d8ceb0e9219743308ea70df2129c14685f319f240440d985bf19ae43ac10582e0815b13f42de843f083e10a428b8039071a44747c781b30cba200c85d408b807e05fc294808b167200fc1dd902300860a2c2148517015613f40bf83fd167a155405680b10ee902ae1638421085200fc858821d212203a405540f1a0223302055c03f07da010c1fe8ccb198e155427e80ab016233040968c8a807f056c2108e6d0b7a029c0788063092610fc20d912b0a2e00fc2948bab014e018c5d287490cba396c7cd91e904462f9a078c03f02b603c40d08e6d0a2e021c52a8a5702a633ca0d0ce6d0a2e021c21085bd092610fc20d912b034103c60ad8e6d0a2e00fc053853b01e2018c04381a199d61d2432e8ab70a523e5465d40f1807e056c73685170a7606841fe852903be15545d2874901e219745f08e5b1fb1077e27e8c1d181e112413041a1850e021c0ef85291b31056e0bf80a702b6068403185290776091420680350bcd06860ad817f160a10040bf8529075209120adc0a7007e05fc294815b00c6091401a85e7059a2cf20adc3bb007200fc0bf8493053e06845898b151fc2056a0d0c17f050e2cea02bcccb199233141358cae807f14a41f28039014e0b1c7368421050200fc0318cc712c610dc02b8ccb198a32bc1318e0880af28f411e80570222044c52082d51915015e1fe8cc9198a32bc0a880570b9d00fe21083e505020eec29483fd09260dd413c81a1084239b4292843f083a0dd401f83bb07ca100466785430c12151c7c78089019e0a1415b86310cd506860d08beb11fa0e145f741a189261084214803f0a5228f47bb8121034236b46ba82cf00ae00d413b82d284f3330411d88d504f2051417c42c782fe2cc2146c151225d0a1e09084fd02a236e47bb82610cc219cc7da426187fa054437f8db884b71c7c3938725156e1a4482790050131092e114824307fa43a432b864f0e4a380c2bc91390e92157c29690b5157502ae2aa80aa83ef100446b41a1884210a47bb8d1b0a760fdc6d6417f807205fc64e81a100720ff405382430e720c040da417f8342029c1438ff303ee018c663803900de03bc0d0803307fa039c80c8149050e0e1c645812f02fd07de01c806f01de068402591530c922adc1fe80e70066411c90c8186834300e40d08ca10a5207dc0d0803919360b1c173922083ef00e464e81a184c23d54331868f0486096c0d081f70496338c66f90e11e1233420fbc26101ce0b1c12d81a1051a0ff46c381f71b0622ac211877a84c3330c0d0c52904b6010c073828d03ee06847aa82c70cba197c3308e5b1c7e19cc14580790a2e32ec65b84e91f35068666380430776347c14585bd087e10742918a3d06ea1d940d0425b851a09820fbc0a7092605320d0ccaf07fa039c27e81a1191613f40218a3d01ce0ff40528cc102463eac0fb814705a6096c6db84010ed90a3601c828d07923282146c323005e0ff40738f990efa40643248243028e052455b83bf1a2a3a0c1468ce2877f01bc01c83bb1f410c8e01c83fd077e0f241918d408793024c1e1c0a703ad0efe1fe80e711d21df41218cc6853f0f9414f439186c60b5a1c6c50b104213dc28084fd1bd50c8e121830185ca027216bc0e709fa37d2169c3bb0516347c29185250b1a10fc20f91da8463047c118829d8bf639ba135c0571d2e40a2131ce05205103ce3008ca1193610c4079425b8c02048c27e80311f321924753877f04b6129a130c0a700c6092e27e80e700de00e4077818683ef3ea472b41a1822e23220c3c7a908261eba0abc51d23d104a620083c881e30de404785b28163045c0a48ea5094102ae30083bf0e521ddc1cb403981e202ac05880a702fa00e404981b5167a1ce466540f1815602c4053817d0072024c0da843106ee0ff4047855501e211d42778fd31f6e09ac80b81110d7a17e4761875716b503c601c8eb5015602c4053817d0072024c0da843101e204a439c802916ad04a60788cc8815702c4053817d0072024c0da83e901e200ec8488f370a9e04440558cf91212449437386c910ca33aa055d091022210c41bb83fd011e15547e98cd5102a055a01cc0b10156068401c81290e722cf2094c0ab199500e6055817d014e00e40df80b106ee023c0da8037199604a402581871eaa) (q (ReplayFast.packedGroup 6 0x5fc28f8054811f018c1ad806b029a029c0a78003003a05cc061916f011e13dc5be414d80c6053c001801d02d605e40c9835b029a37b416b8b80829b018c001814f02d605e40c9835b003a1f3c11280990caa19cc0a6815109fa19445bc41518f9e026432a86730cae1abc0cc916f01ce051c0ad8b78829b00740a6819922de039c0a88b7c832700746e388e916d105e6031814f000600746118c1916322ff427e860101ce3fcc3c4835b044e048c07486e9180e19c411d842907ca222428b82f282d7018c0a78003003a0f9c242816b044a05c408f817903ee10342a9817f0ca22e020bfc50307ce007404c86510cae193c38c91e10ad22dd42f983af23a22dc20bcc16b00c6000c0a78171023e0d6c112801d01321954339817909ee19445be4179823e00e40cc4171844a00743288b6882d7018c0a78003003a2c645fe80e706b6054c60f850302d61404613416b9026192c3d7415381ce13dc0a891211f4e065a0a7c0630006053c0358225003a1f4466c80990caa19cc0a985011a05054e00e869b192d053e0018063003a053c0a98bad044a33fc2eb80990cae1954357867319b205ac27e8cf482d70d6c2eb8ed319ea051c0adc60105824a120a9c01d19fe0074001814f175a00741f381f70aa6100424585031d16336452c815319ca00dc1188d02829f00740a7800300c6007403582250fa2026432a8cd919f619cc358414f89ee33ea012c7711001000e012801d029e000c67a81e5192e13f40a48479022e19a40c990110071000e031801d19ea079467f8bad192e08a4001414f814a0094031801d19ea33fc5d68f6b1a05053627b84fd1bd10096012813907ce029c0a7815b080211fc2818551095e05c43038605063e106c716814d2042005479f415b829e009409c909101de007401c80a702e6030c3cd414f814a00920a6c47f0a06100418f80b11f123932012c063003a00941ab814f14b2296c0f2814d19fd053e012875f029e04c4242926107ce100428181f70aa212bc745831f0c0e0c2420d8e4d01b214bc08683af0a2622ea0a7c75f014e0eac7414025803a33fc031801d004a0d8c6814025804a018c00e8a5914b607940a6cc97175a052408990651d3e193c32a8b3f0e8e19cc67d8191032a054c23386d719c9030e0a481511a55009600e8131090a49840538a5b1d060b3c822802501860314397817906a2323424e8f0121b63d442e0832a823305045d887ba811f01bc3e4864b011d042e30081230862229a079c7ed044e2c3a078cea70c021e3444440e986e21f8a06fc501030d03661f384af12e21542058c50308fe3b7486840afa02204fa056c96d088102ae00e8b3e811f039c3cd408b981a117460940879ce63f8a035c01d1759018e00e8ccc80ab00743288b4b0e0a2dd2029c01d19e900fe00e8cfa8073202459f401d814e007402981b5007e00e40498063194206143278e031c22015432b87250d1e090c172811900d605fc0df83fd1952021c0e6913921ca07d471990a080c700740538053036a024c0eb405380a6018c3958039003a014c0319011011632a401c801d0aaa03cc64f408b80c600e400e8c9d195210842498e6d0a4a10fc20e841f0852145c02990910072404409f90b1043a044415d83e9048600747cd87110e2e380c70b8f5d194641d40a3810f041606cc6534063807205fc00e8b2c80a70074053806b092600e41fe808f007e018c644813d106611e4029843d194210c40458c9f046622141728b9a81170ddc011919b0155018e01c817f003a00fc59680a700d6124c029843d194210c4031808b17a20ccc6ad408b80720074053806b02fe00fc596849300a610f4650843100c6022c64f8b9b007a471c043408b8862090c249801d00720b6401181450bae221c4428207011602ae7248bd08117090c0e5918f114611cc38881850216380c8158bca80c700f412181bb014e42d489583a300c6327c35480cf1141018e16c8023028a175c4428887040e43cc0b5928480a700741e1403f8072327400ec0a7003a024c0298493029a08d401f405380a602ac679405786e2204201fc05302fe2cf200ec05300ae00fc0bf8039014e022c24980630b462cf452a8c95090a02b465d803d0376007405790451d0604c475c80c506a21cbc0bc40af8486177466b40ad87ce05fc59e824307fa08847ca83430cae33ac39290b5128214b42a985748117014c679805301162eaa029c0a700a6024c0568493029a43840dc803f00ae014c05380ad092602bc0bf80931cf60532057c55504860ff41ad82270ee63c24057868b0d1205440a78e5b1c061b6c2b491f91f36384489c87410a3201547b08ea30a6102b60298057007202b405882bb02b502c6056817f167102b6029803f00ae15540bf83fd09fa10c445580b1005202b48088eb5196102b61f48787165d014e01f80570aaa090c1fe80a700a6124c03180370b0e021c11481cd0bba39e41a1825b0cae146c89c87410d1e428c2ec91470df9014e01f8057048605fc1fe80a70156018c01b82290686096c02985e6815700fc1c3843d09fa10c441684131039014e02991390a5a42d202bcccb00ae024c05380ab0926053411a82c68157331c02b803f070e1d6c0bf8b3121620874078855509fa180473a924a80af332c05583e7007e0e1c02b84010a0611fc1cd80ad0222) (ReplayFast.packedGroup 6 0x457424282cf1d063b5c24e80b5008903ee1f79024802300441e380fa85bb14043fc400380060b7207bc00301ed0d760018a1086af000c50f435180062e1a1a6c003164d0d0e0018b288667000c6414323800628920aac00302a90c7e0018c58861b000c6354301800630fa17cc00318710bce0018c2885cf000c61542e1800630c216ac00318890b4e0018c40859b000c62442c7800630d2160c00316450aee0018c5e854f000c62e429f800630b2146c00314310a1e0018c4e8503000c629427d8006321213cc003186509de0018c3c84e3000c638426b800631d2134c00318e5098e0018c5084c3000c62a425b800631fa125c00318cd09160018c568487000c6344235800631e2118c003190d08b60018b1c8437000c626420780063192101c00318c107f60018c6283eb000c50941e5800628b20efc0031435075e0018a14839b0ae42e540aba03e195433980aa83970fcc22484ef08ea193c32a86d92232385c1a484d10aae15647ae8ebd09460d04215861682b708a40ad41c7800630ea036c09700da01f60018c2e80db333c757823d081a443c03e803b007a332c6648b9f198632bc2aa8173045e14740364097812e331a0e2c6f50e3e493439e8172835b104c4be4097967233cc0d6809712c206ca04bc1c7039601742018eaf0782177c11e8247039a2a6454a81c517be00dc04b86570d1e094c12a81eb0112380469b83631b2d073602e840310fe3abc2ef8555039a00a48bc871b0cb2161c91f41cd847a0f046008ac71586387c7ca81eb0cae02243478e0104aa35441b18dd28397000c2aa8c6117223e5432b87191f3645e428b8e6d18f5071e00181c718c20f04808909118ee073430681cb1e1a022440c81a706e10736001835d1909072e0018c770c1a151c7868875108a147463d41c780760f0403e41c5a21e360a0dfc205005506e60fe82708367000c61b41ad80062ce461b821d21623d2475786a50bc606b4112822915da09a20d6c21d21621a942f18eaf1e92305c4ff822704d22fe20c9c193073506a60be81b483431c8426b419989be0d3c764419385be05fc270406382fa124c306837106be3ca403140af815e42420c4c591091205fc2d784e082ff12242f4839a82f31b9c38891e9038a11720b9c5551e7905c61bb869f045a475a0b5c12720be1e420adc0991bfe16720a9ce4109fd05261ff83af074a0faa09ac90519a903ae23e8444815713f4772409d84aa43fc153407f861a3c7c09e406b844646047f140639e2a336a02bd0610309014e1bb8f4e8097089c449403f953e2a8c3a2401d8a4e207a001c03f0096000c0ae803f0096010c001801d00ae252c029804320423dd42928fd50865015e01f804b00863a4c001405399f633b464b807f19e9012e01f852900d60074029804b199a3e0465e40538156000c01f8913119e108488883bd003a33ec00e870f19d900fe00e8ce5003a33fc031803f00ae007475a8b3f00a6333202bc003007641a4088854f003a3ad467a8cbd00ae3362031c03f003a33fc0018f39026a3b0c00e80ab00c6014e7098cbc807f007467280eb00d6054c035805302b602740a4801d01d605ac01f8e3919d905262f9803707ce018c07582291cf2154c71a801d0292101467d415b813a007467f806b000643b40b5808f007d014e04e801d00a633fa075c01d19fd014e029806b01d6054e00e815281d70f9c001815b08fe196c07591d082b7056c00e8cfb02d7007403185870c9e1b244328cec82b70f9c0ad865b09ca3eca0adc00321da0f9c8a5801d19f6052600e80630b0e193c7018b3f20fe325a075c1370fd9027600e8ce480a7000c00e80530a12141c209809d02b605aa04ec01d1832301c6118c1f184e30442fc820280a7000c283801d0006142427680530292056c6d48dd119c6375c6ed8b710452393c3b483fb0bf2012c017809d0c9e370c73c8189047a380c2a98d231fb6086a029c003003a1424209912b216a0ee429e85390a8206a404480ed01d6068c0d689a3091a16143ff827d19ca10f40298891086221f444e889f113624f4446416b9ba2338c77e8dda82b7007467f8153999a205c67a41499832301c58c8c23183e309c21880330291054601780371669053e1f491d2829b11e408e91ba829317e4278411f8b0a47ba078c3bd1d95030e01792771c9e3452053c5f91d99000e00e80031955015e218839280ab473c6504045890a0e6a012c6870735000e02b8025008a000c031801d027e424401c80ef00aa0d6c1c08371109d015e02b80a7004a0114031801d19ea33fc59f84fd0246089c7f9878919ca03c4338405780c6029c1ad8025008a0fa4001801d018607dc08f843d19ea33942188056823f42c484888b31cda10842df8375069a082c1b882e08187007467f802500c6007467a883d19f5009600180c300aa00741c08063004a030c001805506b6007401c80ab192e07940a483cf1f85030e02283e9000604bc19a802500c60074053835b19f6054c59f40a7803a000c66c4025804a023e1e0840c804b018c0018045215a007405381730186009202ac01d19b101160018063029e0534035804503260d6c1b88118808b018c001806b044a05340a7801d02e20d6c08f80551a5e2e040a480e70089015603580630006053c0b8811f07ce08940a680990caa19cc047847f081a))) (q (q (ReplayFast.packedGroup 6 0x56400f90d6800b004c1138b35166210a40b5800516f63d743788659111614a45ac4005966208a459f80130852001404d86551c2e3d7411485551cde17e40b58b7e800b2cfc009808d02d6001459d855508520fe47e94227870e10f210fc47507f215540468377006e014c8cf83cd0cb21af404d8563071d06660b58b3a82e305ac5b28b7b101a2e0a0b5c087167a05ac1148b3082d708b459e80b1165a05ac1f383e5166a05440b88ccf16c2048404d86551c2e087a0b8c16b07ca2cd41f383d501622cb459e85870caa385c32b8719002604847b58b8502b63ef417481991f7e482a0b5cb41166202c45968015167a10047b580130a0611fc3c0819302d6154c0b886570caa1c6434786730ad217cc7d9865b1c9a044403482dc82e302c45968b3d20ca05c4595421f88623f8a0cccb3d01622cb45ad8f6b16a905c60588b2d21d2026400981110a0608b47568199068d05ae1448291052a18c4273410b88060e6a043cb0500c32cc475a8b2f167a0914085808702c20184596410b82160eec59a410ba32a2cfa043c013167a021c3b18b35010e05ac5968b3f1f7a1c5c5a080a51c2e3c4459540878216021c59a873b16d1021e085822d044605ac59683e91c4a04440438123877640e2043cb690826408c214808719b5042e0858b35044605ac59684fd0776180409182268217088c0b5810b165905ae0b5814f166505ae0098b3d016208b44688b47043e180459d8b2b01222cfc2aa83f91cce05c41bc8b35084a2cda0b2c757181105761818756829302c490e82e68163059403e8165059a05741a880b1029105761f4816a816305740b28279102e02c2166c16505e605940e382cd02ba059413c80b108f210c43ab86c31c2e029c18042cd82ba02c40b2822d04f20f044b7827706020d442aa85f9023608a41c1415d82ca0b340ae8350859b05240b28277059a059403e80b1045215540178e790bf2059418042cd919e059411642c184ee003c0e341a988fe100474584af0836160a094c22923f639e2058c2c1059a04a400a8149059a141c1f3840108fe064c0b280b101b209e41f3850708fe04dc0888165006e1fb404d86570e324744295807c829305940e3412982ca06a2058c50707ce100423f819302523a2c33d813702920aec22a80b105221872166c16504ed0b060b281b285771a5440342b180663dca13dc44704f50aae13d8f328553186c2f583e50b1d0a9e0738cac850f13bc82c426b8eae1b1c66786591c9d08ae115835084b7100c1804061848a018477f8b2a80c30f9c1229039081a100c2f5817d01f205d44218b3b16822cfc59b861500c109161a6800f068508e620183e10fb605fc275417580d21cd484585df01ba05d2113c77907961b720fbc37907e63f4a08acb2b03c6045c08a8b390bb62cca0f1c577160906d61ba8f2e82af13d40ab41a1966e102c59f416188063b2a0abc6150239053627a895e826b06840b9412787d2100c0b48f1f03ee084405d4007800e3d32021c61d02de010a08ec841082620a203dc47511a501d66d78d1d16ca237c6dd404386a602ea020ccd10862334a009c09716f1003e007817d00ea04d40ab400f8026003c021894b05cd003e17383e90026049c051821d129601040b58075026a01f4116829f04f20be40f7846b0a3a0ddc1fc8475001d004e03a813505e6004c173807b0c0208b40a6827880f7053c170401380260bcc143807b1fca330203dc0750c021554439821d0ad201d408e8601008611e404887110e2e234c70b84a508523dd4121401380ea3ad416a807b02c2088c009860105e611e408e81b504f1004e1118135058209a40f7804307760a2c28b8013055506d61dd86dc82c30b4c15d82a7023a11e41dd876a80f73ad403a873b053d01d609a822d012606d40d9807500f6039c0be813501de061c280820680eb14a413c80e721c205f409a8075076a0dc41af80ef10ad01d603e90e100ea089c17040758066438403a826b03b63d5c324816119a901d603a82c682c3396c35f919902c20e2a03ac0330aaa3d9428b870300e901ee0f18135012606d4116807d03de088c0be813500f603bc07383bb0f5101ee12d836300f5078e8ca807c826b078c1669011077a21d428b90230852424408890b1043a0fa40498f9b0e2e385c09a824504c5078e858821d00de1554154809703c609e411c82e10c0203dc8d18388847342c411c807d232a0a7a0f1c1e30e560a7a154d0b1043a4244484803b1d2604bc1e0840d06b6145c067829f03c7147413c40cf878207fc1548e0703c6033c1588fac86b715547cd8711058e0be42ae82f2859b05f48488909216201bc1de902310ea0b3404b84b3086e258c09c845100da150c875877112ad0b36858821d077a408c21490910222021c1804245836a18042538f5d09da421c1224135a1220444858821d07d2024c7f2896f1e6e06d409a86010dba11e423a82cc8683151c3ea42d5829e0b9a155c555054e098c111894b12de3e6c16a88c319a9055e07784fd0007000c0c3407580a200cc1ad8ee100e9016e1f1900080b337dc0ab400f801e225a003c44907e610c427784750d7a1b0c36486d90dc6385c3ac839f069213442368903093e001c004805900b60d042ec859f0556446420c86a30a2215fa000c4750002415a1c0c22900f9021e04391f4816b) (ReplayFast.packedGroup 6 0xa8c11482530482155433e825d016a39e42fc8e7706ca1adc0728676801b00bc14d800d00a61902006c29b06ca1adc34b85ac8013071c13b82c106a208a42aa80051c9e195c38c85670c9e199c392802f1cf217e473b800d005a00e4004837d0a1e143428c820700260b9c05882f880270d440028e4f0cae08a434780b50aaa194c392802f1cf217e42fa8e77011a124c0be8121002608f487282550ae60d6430c87550cee013431e80cb0155004e009852904d100e61a884930b8e17241ab8323051a15cc058823d03ea0484009ceb9046648ea004c277058200341a88005038e08a42aa8e771c9e195c3278667005a1a3c38c85670ca61b040178e790bfe0234009837b0012096412a81f1047a090416b807b010e00e403c8639009e1c040304079800a0b041a881c704ee00bc11485551cf2393c32986570e32159c34780b50d8217fc0db870700c31d5c290403981820272004c2c106a2071c0028e4f0c9e09dc2aa801308ee00341148e770cae199c016868f016a194c71f802f1cf201e4090835906c200e412780610c76014c33b866d017e002407186a7067603f40aa40e3824202aa05fc47706f600bc04680710c72063c20b9092807308a472786570d1e155438c85670e4a00bc73c85ff00721c04290842f0dad00e63848751007101e61608351011a071c0028e4f0c9e09dc009847711a608a432b868f016a155438c85670ca61b04392802f1cf217fc03c8337067215cc3ab86f2816b08fc0f6825280f3071c13b800505820d4401782290aaa39e400980e3001a39dc72786570c9e199c01687190ace194c71f87250d1e18ec03c86b70d661c343a88039049e02d400480bf00e20a8c33b40b584ee071c00682c106a20014114802f0aaa39e472786570d1e1c9438c856700f21acc3a886b70e1a00e41278e770c9e0dec0468667005a194c71f863d016a013a03cc277038e15541608351000a39dc72782290ca638fc0178e790bf20d9415181f100f1038e0068277038e15541608351000a39dc72782290cae1c642b386531c7e1c94347802f1cf217e43a9870b0d6a00e41b2824f016b0a8c03c409d9d720bca009c27705820d4400281c70452155473b8e4f0cae193c333802d0e32159c32986c1005e39e42fa85ff0eae004a030c24f00c1021e0fe80b1043501ee66a80b104c501861b0867500a7038c86a40398aaa027412a825307ea4712016c35104be3de40eb81df06ba08cc16787e0802719143808520801b071c13b807d05820d442aa80051c9e02341fc865900a609e40e3827700fa0b041a882290aaa001472786570e32159c28b808d0c9e3edc1bd800d06fa0fe439291cd0ca638fc33e868f005e39e42fc85f50bfe39dc29483bb067e10a43fa829f005e097486c81ef0c8a01c412986b3054609041b24005845a0184582802d010e004c0028b35167a2cfc218816b043e2cea016c087044d0016043801307ca2cf400283bb072e00b41138095205e195c38c864f000a0eec19f851707ca023403d82291f3600e44f189df03962dd203dc16b16c62d9c03d8b5e813311d4143408781322cd405a8087069603cc3e98b3f01322cd405a8087069603cc0a88b3d069603cc1f3840302d615540d888430bd603d466a8cfd22c60a7207ac509034103ce0b58061162e2c545868b0f160e024423e80f30bf62c6a043c0b5165a021c1b8835f1dd5021e07a83e7000a12ec2f984bd0222021c59f8b3102b62cf2079c37700c22c5c58c80f3236903d659684851656120c05a8099166a100c0b5835f06e2186c0b885970a920ed44218113165a2cac002816b0296045407a85ca822b22bc45884c91159044e0b58061162a2d8c66a8cfd16fa044c2fd815a816b06642848b2d01322cd41f3800502d602d4899811516562cfc0f08b3a816b2cfc0b58b3b0c0e066425b850901322cd41f381bd1656411406280b4837b2cb407c811503c1066604c8b3507ce100c0028061136e091426184bf1a5212f430380450902066459f81bd165a2cac0f181e0837b058400a8545037a166a122c16b167604c4595811101322cd459f81e180c22c143088377237225520b8c06102e22c5a04ccb3d010e02640b58b3116762cac0f08b2d20ca1954339917d168107861dd816081330f9c2018061090a3b6459e81e1048a0264582424587ce00149309133208a26dc1f8409986962cb41f38403008a154c00282450e3619649088098848b0f9c2b385690a2e17cc1ca8413093507861f38005002a091411487ed13860782122c3e7000a01844d68b0d01e6078689983f1208900e6002816b16fa3e6c28b83bb072900160438b31085200141228b34800b2cf48cb83bb02d62cec01c816b03c20e740029111069a058422480ef06d61eb201cc16b03c20e740029111052a0d0c0b0844901de00e43d64295800a0b3414a8b2c859b021c598822903c20fcc002843708720f9c1bc808d02fa0b3428b88970ace11f438d8b2b0cb202640889233045a02d64db80b4859b2cc4043822902d607841ce800522220f9c030900d073200640168fef0c9e157459582cd047611243f342cda08a00120f0c1e1166d0a560b0822c83c3001414a8b3507fe0ebc21b843902d608b4845928f03c10a560438b31085209167298b3c800b01845828005044f004c0908b2d0fba044411687f10b4e)) (q (ReplayFast.packedGroup 6 0xc6a5802f00a6145c1f28403077614a46988d490a7208bc2aa9275199e159c6a187110e36396c02883f50d9219640e283a10136351c223840d009e1cb207ac00300a602c407a8dbb077605846db8ccf0a7236cc93a847503a236ba07acccd000602c4029851707ca100c1dd852502c2333c2f58539042a49d442180f51b56021c6d840f5816202348f48711199203ce2fc919f0c2a1e5a06ac21d22aa2fea02dcf170005014e1dd887500b61034029405b8006100c1f280d507760cfc02d828b002e37ec00a801910ea14a4079850b096612a41cd80af04220a5c08682a081e7000c6fd8403016e14242d381a5033e06d41cd821104120cb45fd86b90f6d03c62248cfc81cb0dc43b8811881c7000c71284b310e602c4468819f036a201405d40d580060f9409140cf89560352065c32d22860cba008c6670022457a060c09101d502fe1448fae816b000c2aa8069080e18540a640af88720cf2055c7990f5e06343d340a98006059c8bd409d87e64454224880b0d9d023e2fe85f919ad021e30a8449035a268203ec00300ca059c05b407b824a00bc0ec407980060fa41da8ee280c301b402980b100c202ba039c41300e60b6c22c883080e7116c22f882c80db000c0298061081202c403680b7002e41a44b98dfc80db000c002805307d20184058806d01ce01cc81c88ed087a01546508079108e326c9108545028501e60588055087a329409f8c9f11821efa039c00500da039c0588ca500c2014c0588005054e13b40738c8908f2104c0398ca11c4a21cc9108111043a22f2039c479000a00cc2c985f906d501b6001840900a60fa40369069002e02e4051807309b2082408540738006014c204806d20d2005c05c8e25087a0fa405180b101de40e400185490b96082426e810a80db02c40298061027e1d8c03680b101de104c3d4406d800610f40298061016204fc0b780ef07d2102426390390a8a01b443388690a9a214c1da8549031221ac30e886f0c52168439b875121fa2154132830710da0f4442c406d816203bc03687af08ca1ec2036c00300a60fa42a4903880a702c4030813d1066014c03c806d090e01cc002407981de01ce03887f280db02c44668061809a017e093800280a70184029805f016201b40028071194101b60588053194a02c40298c891c6e01b40588c9c80db02c41728bb50caa385c6568edf1951014e058809300c204f4036805280e3443c001406d824213f46ce87bc80c3024c02640538126013400180b100be337c88780ef00a6001202fc003012602c41c3843d00be00148388e37027a0184035c09719e9018621887be80bf017c01b80b1239e0e2c3638659030a327202fc0b100de03bc073921d01be33da029c0e7012638dc465404f8006122c0858169081213ac11c834f1ded013600180b11e3e494435d4035805a00d201cc233037100d60478005016200cc28183e708fe32a46558c9d001a2e6a016c5db000605b4206850307ce102423f83b503260aec22a40138006140c1f3840908fe03640c9400f84520702005c3b7000900260f7815c8007003c0048005001609e416083510292000a005c00301620b9c29484211cda0a7c18084290a2e071c03e800b045601aa004c0130007000c16083508007002400782f904ee023400180f706ee3a1c35e919f038d003e00181b28013000c0d982f904f2071c13b84ef08ea002421080031cda16f421f841f083a14ec0078351011a00b4088811b058e0bcc25c81090dea051c1a4402d801e0d44046855500121084214853b03ee0b1a005cf6b05cd000e001800b005a14ec01c80ef006a001407383af0f5100d601c82e6805b00e4173802d007203bc002800307760b1c073800300160be4224897506a2217c8889022805b000c7368517077a09dc2498529053e00b40e38223001e15541a880351cd23fba01cc003099a0b1c00183bb00160be413b817d00be000c2248039000a0aac03e81ef0a520a7a01cc27702fa017c1ce80030016108488885090b2e03c4249802d0892024c01c82250a5208ec039825a8073142409b817b1342096a001c27900fa000c0268039038e0b9c0278277078214242cb83e7082a00dc2aa80530be64664737871502221b042f640538a120f9c8e8404f8016001413b82f90a120f9c01b85551c9e193c046837707f21a74239800c8073000c1a8803900be08c2026c21d00fa01341a89073063e008c111826321c2086a026c07d0452071a001c27900160be40be84f7009a03bc001404d838e0b041a8817d070218fc14f8f21007a033a01cc00f04ed00b6037806d04e1002e281840107ce2174005401380de002e00580b1001209dc0028013061a0984294833304fa080c0078363044607bc1a888f71d21004e226800a801b1554094400b8802002413b8005038e003c1a8800b04960c341f3850308fe10340c991d5076a111c36590490485002e0028277038e003c1a8802f0162155472782290ca639e471f85f300160f9c281847f081a0ed48e8828103b608d2005c1b30013002466781c705820d441c08277038e17e42aa8005058202a41a8400984ee071c2aa82c106a200140178e4f045239dc73c86570ca617e438c868f0cfa38fc2b380b50012097486c81ef04a609040f2800d0392002c03880e71c9e195c34790d903de194c71f802f00e2) (ReplayFast.packedGroup 6 0x226044800481db03b400241cf83f600120e5c201000907260fc8004838f07fc00241a98782001201dc03b000900f601e800480bb017400240e582fa0392039c41300e5004e0078012828b140c0d4407f80fe051206cc00f01b107161f383348387240465441c181624a12021c0430bd5062604d8188837b216c0ba41b98c5e05d20dbcbf702e906d61f3855080cb01940f341b381361382041c05d0105021602e808481030174040417f813605fa0d7c09b1d15056e0ad8ae4835b056c5484169801e056c55f4135801e2b52069c15b155103365e28bd104462f0a04ec2b506e5000e0368003076a05aa001c09d07aa000c0368143047a04640a3805f00d20ed41d38df902d2333c22384ed019a35e46bb8d750c2a0fe409a40cd813a01b42b0814301a6333c1ea83b502d208242a0853d0a72154c0ba8033035a05d4066851d1b6e185448881c311cd03360ba8989019a18546db41ad813a01b42b0814301a6333c1da853d0a72154c0ba80331b761474066409d80da0464001805f00d202741da83a7199e0f144a083e70822418c6b9409d80da046404e853d0a72017c03483b5074e333c71083c512820f9c20881ad20c636ca0d6c1750a3a26244bf8629130d027602f8069035d000e03683b502d614f403683b502ba046404e84db035a01b408c83b502ba136c3428591204e01a4036800302ba046434284db199e142c038869506e219aa04ec06d00be01a40b381430212005408c83b502ba455c75a816b029214f41f38ccf013a388406e80b102f6114c08f82e306d2067435c83b2835b01b402f817b0a12049c76181ac835f05ac1d6840f078a25020d6ccc7221205d40198099199102760378175070e10f445f80ef0eb61eaa03ac0690bd5010e0bf804280db33140368cc7199e01d45cf8ccd013a00b4664409d998a01b46638075173e18540e884f5013a11f40a38213191501de034807680db01bc0ba849323ee01b4664407582ea33140d68cc900ea47dc6634075835a33246628069033225d464e81610a1205bc645853f0a9a1514667818300e906b6662805102ea02c464e81ad198e0f9c281847f23aa3c120d6c0b1193a3314391817481d71854091407580a205d4046803300de0fcc22484f5010e01d40758f73133a23ac4cd8aaf0ab216ac21681ce830723fc31080ba82eb003c66140778bd6021a038c8db02b9014e1fc8896806300cc748898f0c9e194c3648e3f224d00760be80310306204c00e87ae80631f243cd801d831e0adc1b9400f80ee014c294801d00e2001428b803101ce13e465d8071000a014c28b8031001e01da001c1750005010e021800283431e2c001410b8216000a0b0c1610005067e3c080028333210c001407f80fe000a05ec0bd0005064e1508002831f0d14001417b8b4e000a0bccbcd000505c63e0800282df0d2c001416d9286000a068c0d1000505ae93a800282d33b8c00141678bbe000a0b1c2170005057e8de800282bb422c001415ba2d2000a0accf7d000505568b3800282a33a24001414d9d42000a0a5c8d10005052681c8002828740ec00141378592000a094d0c30005049e85380028247257c00141198e6a000a08ac6bb0005044e7358002817302e4001406780ce000a032c065000504261238002816702cc00140fd8492000a02ec05d000502ee05d8002816f02dc00140f79bf6000a07ac169000503ce0ac800281e3057c00140e382ce000a057c1630005026e204800280d3100c001405f80d2000a018c00300a60eec4a1809b092601c4036800307ca014c29284030136124c10a801d09fa01dc0388005015e07bc018805f0a5205f4285820d0a86151c154866e815f017c2948b9c8137017c294801d02fa01c4002809b015e039c07780df17cd02be071809b00be2e9c00e8071000a039c03b82230006100c1dd80530a2e01c4002807703de03c4018805f0a4a148c00e83e504b20d8c5068a0b184e3cb41cd80af1dae0e5c81780191826109c13d81da81e300c4345868d0cf2446a071c09b00be2eaa04dc09b00e200740be836b01de14a407180df1b3d038e0388053003a05f41b58005005e01dc28b81ef04423a4432b917f0ca5026e03b8071000a014c28b800f801e14a400e817d101213e465e4077999a332c02f8b9f0aaa014c28b852900ee195c38c91c90acd01de8148cae80bf000c00e817d1c4a0eec1f29039204612cc02f404f81ce1e9a00ec00307ca100c027801d077640e40719022803b000c20183e5009e02c41dd85eb00a6150c0b08071000a007429485250a8e14e410a9275108603c403b809b181d03c607880f303de2fbc667808717e503ce5f28be1010e2f9a078ceb717d5026e03b8c11181a302c60985f902f21e0c079407791c6239c47288e10c4603c2027c00307ca0eec81c804f035e017e285805f11d9013e00183bb00a614e493a85430a5201c42a38005003a2f0c5e28bcb17a600c40f7805111c6013c38887150d9238fc824846300ed013e0388005003a14a45e18bc500a62f441118f2517a50076001805307ca100c027809b01620eec2948525207205842a185eb042a13b429c9275108600741a0881f104a0bc40f7845b19fa1d2c6c7407380e620dc41584651071026e029809b009e14a469d8517244213e204dc04f00a6145c00785291a7a202427c404f81ea)))) (q (q (ReplayFast.packedGroup 6 0x64c06b8005007606fc6fe40058a0601a402e801903261d7c05b81672472002c1f38043009a104c044854b000a0824136866a800b017403481670a0602dc00c92390016064c05f875f0826001401e83e70112152c01b8043009a19ac13684b71c8e08441938bfb06be03a200cc00b07ce01a402680450412084420980fb00d201f4242805d02ce02dc1f38043018201bc00c400b806e013428183e700d213b40428045041203ec053800b017201c404d40a780d2066467e8d0119de333c2248baf04521f9a042ccfd00ba01a405b800f0326037405c8ce7010a34042aa8d02810b33bc1bb899f193100de656805d00d2059c05b83e70086013403781a9014e154c1f082090422083c01b80fb0152030400cc0c7096e043400c8085000a072c85240c7818e2fec1b884aa818f04c406540c18a960afc044403780d2017405b850309da32240c980db007600dc23e80eb1955029e1f381a900d2017405b81670086140c1368045032648e43af80890a9619aa04ec00f174500de0078d53179e00d601a80071aca001c6a382e5013a0f9c01b808d1ace465469c806f1d220034327847311a635641da8148813b001c2818ca681330f9c00381850cae1c6417291990be615544c784290c9e0ddc8dc8c8922660d9a035c6c900b744546514041800e007c172806a807f063c1b94039831e0272003c00102c206a40038003000205840b783e7016201a401c8e9320e63ad400b80f70412042c239803f0aaa46541da80411972155430a84f50245010667e8d130182363a01fc00107ce00e475a91d3000e32f468183b119b100e6003817d000600e400f4007800202c401f8007000202c403481b1033100fe1f38074800f000405881b119f233ac67f80871a01000600080b1000e0fa40a591d306fe00fc6798033013233e201fc14b07d201a402e804d007602dc6fe80f1040a082401580c70215001e0008bab000233cc00080b1002a01a401f805d009a02dc07880070352044c02d8088800f001c57b403f886205f408b806a800300fc21880410006029c06780011fea1b0c70b845d199d016e076805a819f02c466440a780d20104001805d016e03c40a3804d007e02c400a80cf014e016c06988f31555029e0208003019e3ad4034805d016e03c4026801513ea016a020c03f086205f40208eb5014e01ba07ac06900ba02dc078817b007a033c02680150376016c8d3802a808300fc218817d008203d40878001014f007c114806a800300fc087843100020174026823d02f611d417a80a70dde1c940b987fe800301a402e80b7007e13bc2188015001e00040d681a9087a044c04481a30595044e0e581c90225043e034810f00ba00ec05b9069033602042a68004821f0fa48e9847509de00cc2c98601196103d601f804108621bb401480f507d2474c66c40f5807e01042188ff50d86385c892822301ea00a43ff4041886202c4020802919f503d60be814b02f60174035c98f003d01060588cb8807f05f40358003007e007c75a8330807f01ac00180398452263c21481f30162003c0348039030600fc0b0860d104e03d402085fb19ed00fe0588069076a15240cc807280730b6470c8517002a01a4087803f00ce022c01c823302b21f942e985cd0826218201fc0031c32146403480b1030641e43298e3f0cae1a3c02481ef0c9e1b2438c898f085a10d40f9808d00660ddc09d9115025604a408e847b0b3a13d401f413b8162366c6c88e270362362a095c6c9011a000c88a812908f6185401f859c825336540d88d8c821f01a4058810e822f000c05880690452043e0c180f4821348bc36b40f5816233fc680815719f101261298e85047a012407b40d9878a05e200fcb9b0006036400f40ef982e303c8fb8c1c811703f405780ba803f00cc00f80ef01ea11d427785930116308c2fc8c268117007c07780f50eae1b0c70b86bd0db213bc23a843107f2022c1da81288117022c60740f581ea11f4084810f174a06c405a8c1a821f30440d88c188213303c0d88c1681eb03d402f81b102f62eea07acc0b02de2ee2077c01f181a017c0d8817b182a30745de8cfd08f217e401984fb0b25007e5d680ef02de2ea403483e70bd60e7400f8c2502562f02077c3f500a203bc224923f056103be60a8c1d232a2f843ab85a50d8a2ef438c918f02be335200fc0690332021a009c013003d038e7b3818481b300d4030403185ca00c2033c067021203da067c03d01da073c04040078b8626a4003815a817b01a423c86eb022e051c777805d016d02e6005815c813712141f3810b00d2017405b80e301e6059c026845708a6002c2c2859100de05ac30f8bfb047609fc1b8860b0a7a0844067401f8136122c07a80bd0172043c86883e7003e05fc0a8861c817b018404d80f5069e434204dc0610162026c05e828f089e04ec397409b80c202c404d80ef08fe140c35581b28137018428180d907ce026c2e58443016203be09d81b4817b018407783e708fe140c0d782bb08aa017c05e83b51106005429a40ef80c211fc1f3819f0162026c1418ed90276051206cc0b100c2020c1f38503081a002c0c483e7033e140c058813b01b20b7a05cc0f5038101be01e81c703520212026c06900ba02e2009c04d0262004a023c06f008d020e03780ee800b020c0024085810a0012040c0810009) (q (ReplayFast.packedGroup 6 0x14030800507d208dc034850b0bd600b402d4019808600a40358019005a00f40254019800a00640a080548033006408a406b808601ac0144073800a16042c4860880d701ac03480730032060a039c06b00d2060c02ac005022a20cc02a4071a1560d5405d4055800a003c21e87bb0f7e1d6c1b1805480d70014025832500d60184285406b800a003c035875b00aa0d8c17f87bb102639640c587a680d70014007843d106a2044316882c80970014025850b00b7016c40d88190c4a204a02dc05b109a18cc420405b8c4e18b441f404b800a006408a883300931f1c3dd86270f89010e014806921d60dc401f831b0572010c0228005001e10f42858fa3092e14046524045800a0182021c00500c20014034803f056e0ae43af800f0a163d4c2c8843b110100f60348182806f0dc43af812d1e8d00b6002860c805300dc3f7802d0fc618b401487e8805b00dc3f7802d00d200fc15c87e50fd618a420987e8806f00cc20787e4806701a4021402d80d202c401681830fdd00b600280010162003c01487e909f6373430a8dd08053104c3f2401d81e6041c0aa80f307b202da00cc005016201fa006c31d06e1001600c8005010600a407380df003a00dc09c8baf000a00b400e8037026200a401e803302220f9c82386551a0232643398ee719fa11fc281800d1a0500f60028019117e020c66780df005100b6016801d001e00dc09c8ba2806f00a400280e7005200640028083007900d60078ce2805b003c6718175000a393c32a867300520074088800f08c2339a014c019001e328400c8ca90052017c022801500d2006401a8b9b00ce04640b3802d017e455c1da815c806b00640028037000500a600c8ca9003232ac0028003003200d45cd8eb5005100d600c8005006600740888095006a01ac3274045800a000c00e8019025e2e6c6548037806e32aa020c2a720f633ba017c00f1941007600c80050106007400280e7005e00645cd801d000a000c0078019000a48844048ca1006f026401a402f803a0014001800f00323ad49108809194200a68ca8c9a803b00bc1f38069006e0f8c00e87a3064216ec305401d806e1e640178019003a0bbc39987a6803b00dc00e802f0052071466d8cd509ea061a014c31b0f4e1ea401485490f6100a60028003001e00640c3863508ca35ac6ab8d69005205da01bc799005e1ecc0da80410f460bf41f38069003200142f587b5008a1e9c01b8370808b1764249829b0c4e16a2020c1b50f6600743cc802f07ce01a400c849300820b6417b83710f4d01062f58f830f6a1ec431185d90b3e336c30183130e9a1e9c32182a5206d0076017800500060f9c0348019092600f416c801d0f5e140c2f587b5006e1e9c1b180410f661764022830b1f061e943d8859f118901161f38069003a1ebc28185eb0f6a01043d985d9000a000c00c802f007a00dc3d3836106c60b6424985a90f450106020800500060064034802f007a0f9c00e87af0a0617ac3da80370f4e0d8c16c83211c1a1e8c17687b080831e64002801900d200bc01e83e7003a1ebc28185eb0f6a00dc3d381810f36000c1b082d9017e03e4020830f064212c43d287a30f560b14349826e808301a41f3801d0f5e140c3cc8005003200bc01e85eb0f6a00dc3d381810f3602fc022800f226601041858273015901061f38069003a1ebc28185eb0f6a001400c802f007a00dc105832a806f0b640018039007e0ae4189831b0f3a1ec43d187b303de480200ec019007a1e6401783e700d213b40c680ab003a1ccc01f865b239602fa017c00500060f9c0078019014600bc01b879f036e089400f803d86e20d7c3d34037805e001400c800307ce028c24382250f6e00f401b87df06e21f8c1778c9e806f001400c800307ce028c2438225007a003c0348371038a3e0c3f185eb0fd61fbc3158d5708d20102017c3e7014600bc01b80050032121c001803d0fca4884727864f0d920014007801919420ed402d8034807b039c002402f805e1e7a01bc019000a121c00280030032039c172402f85b20f9c0518005000601a400c802f04a209343d387a1007a0b9401f800304a21e9c0f78036807b001400181ef05b200645cd8f6f006f0ae415687b10f46037c0bb402f8f320f9c0518005000600643ce802f04522e6c03480390f4e06340c3402f8f3a1e641f380a317560064654923d07ce00540348019090a41141678ed90072031452b88c6803300bc0078019000e001400180b100d20f9c0b08eb50216338c06c81b10a9200dc1148e4f0cae1a3c034800719c6022c1f3810b08e605842848005000602c40398861095a08cc77d8105007a3a0411e804b19cd00be0d8802f07aa0f6c0078019000e02c4284816101ee151405d8017004215342a480af1db6075403a860f05fe339a017c00f0032001c67182091d6a058428483e107aa154c0028003006e00bc1148e790be612ec05891110a92218200cc007001e338c00c80b107de01a48398e93002e03dc104810b01b201d40d88ce119ca33740438ce6807b336c66a8dc303a236f200cc1bd003200de60380b118060f9c03481b103322ffc2f580871811006600280030162393c32b864f0ca61a3c3648e3f009207bc6c281b1222a3602002c00503520582002c00507ce06a40a4400b85ca0332002c05d00d2140c02680b70032) (ReplayFast.packedGroup 6 0x8460b8c05003e307427980e701de1d5c08c86c3028e19cc0cb4013800a003c75a8c05003e305c00980bd177d005600e80148047002c5d74021800a002c010801b06ee0004667835f175e33dc0308237108e33f465f8d0108ea088c28e8d030ec2014a010c00500160084002800b003600047158cf68043018467e401b8016003c6734001800a002c006800f0002339a006c005193a0034007801b1736211c03080a519123284653809108fa32a464d8fed1955006e017801b193a002c00280e31ac5006e0078ca10042006c0648c9c804300345cd801d87d200ec24c400d801a327200cc00b1ad5003600c800d000a002c6b5800f1aae358c3ab86c50e32463c6b440198032024c00e806f04750076002800d0032006c0928093004644b200dc005012e358200ccb9b002b00141f4803b013e04fc02e8069016e01341f4803b0142027c10481030735003666d800b800a00640068015003a0874034800b1bfa454400b803b016e000c0308037003604b408081c30f1e0d7c40c808f05d635f200dc0050032003400a801d043a002c8a880691bfa005c05b8061006e03dc1f4813f017e006c133832904220b4408591410921006e00280150016006410e8dfd00c201a400b80b7001a00748a8803707d200cc335400b800a006400a800b003a04f441980450032003400a801d00d2060c3e180250091002e01480670032087400a806917f6058c16781a101fa060c005821907c2006c77a80b68037001400c801517f60b3c10e80670052058c07e80690342060c006801d0196002c10c800f016603fc01580470352142c6fc400b800a006400a800d003a01a4010801b016e051c01c8027007e009415b80810006002c352802d0d421d0a013c019001a005406a8267004d00e603e803901aa0abc47a85ee8053006400a8028803b0014007800107ba0014007800102ea053c0dc878f1b0d005602a801d0032087400a806900ce022c01e85cd0096056415e81d2807b006410e81bb00860034335801d0032087401e9041060a3afc0028019043a007401e90411d5206ec02180550002388c006800f00ca46a44fc831502be07743e1403d803208740dd804300aa388c01e4055803a006410e800d00d2015402c801b008619ac01f80390fb1016602a801d0032087400680690376010c0ea80390cd5015600e8019043a152c906401d8032087400681bb0086007417d404b8b9a0acc0ac401d800a019c00c821d1c4600540078069031e00740258039056a00040ac817513f208a4568404b800a01a40c78019043a06ec0338015001e3aec1568305007e0864058800102b20f545678169026a174c03b401d803208740dd80431c46003400b801d05721514178404380660d3c85e403d800a01a405b800d001e00040bd81a5033a0f5c1d9401d800a01a405b800d001e00fc000817b034a067400e83d70a860eca013c66b001b00f400c821d001a009c0218e231735010e00a8019043a019c00681bb009600f47118043173d012e002829105260a1409b860c80870014021860d000a01a403e806700320874006801503d201cc30482750531010e0028019043a0d8c0068e23004e01a407281e9027a20cc3dd8039062e1a040e9403d804e006401e800305ca08a402180052461010e002860d000a00f40018043004e411c32b868f003208741728363001a07a40258ebf0c1208f42db85bb240a095a021c005003200f40018229001e010c6e7404b86220c243dd4043803200f4001802707220b9201ec06f001900b60908153208d0036002802700320874034802d1bfa454400b803b001a183405b8167000601840529239007a32a41118c9a807b000c1b1804e805b0014016803d00862fcc5eb8bed08622fc402c8ff4808700f45ce801904462eaa01ec019005a012c01385f3007a000c431804280970014007811f06de009c2f980190096002c2ca86a48097001408880030e5a010c08a843109f6142c4164043800a025c6da403d800a088417290470b2a19546ca867308c2025a016c0190053003c1ee4027800a00640078001004e0f740028019005a07a403380690116087400a80730c1209d40ac4027843a4544099802c804b0ae401f401d8162060a00cc0050052003c0348019016200740c7843d004a0c640ce81a703560db40bc81cc804b007400c8029004a0014034818f000205d4058800f046e0fa4755814d013e0db434185eb034a00ec15c802d196607bc6e288ee804b0064012800500020272012c005001e00640008cdf000a003c00c800101623384002800f00320004671800508ea13ec00780190002292c00e80290bf2427c012836919a208ec03d80f4804b0014034818f000202c400a800f02b205c40c18ce5034a269a00ec0250822006400e80b100d2060c02d4025803a006405880690bd619ac00c801d016201a42f58549104e20a4313880e803b0064014801d000a16c403480272206104410a401d800a01a400c80b100e20004014800f004e183408f8237061e007401e805d009a02dc0788453004a104420783d70586255a012c005023e0824012403d800a006401480270c1a0c3c00e800f046e0004671811f00d202c403885f302ea00f401285530ad21c4438d86c90cb2393c6008bb71806445423c8bff016a301a01ec41105fd006601480430032))) (q (q (ReplayFast.packedGroup 4 0xbc00c808d1c9e0ddc41d400f8012007c3388ab71c9e1afc0be801d001e00961da83e900f201640a4401f803a13f4073803b028e046200ec01f003a0024032802d00a6393c11486570d1e00d411e8142803f00fc00e80091d6a000c0168025076a07bc28e816d02d615043eb401d807e002400e839d00da007c709803100a2011402392091c9d00c675a8024803f001c024401d873a01b4004803f000e007c75a8041003a465402a401f807e001c1ce806d07e60104018801e80833a6401f400b80160102027c06901b10086010804e80e7002c65f4071801633f2007c00b001e0592037c00b04d50016002809680d7003c061406780d2064a032c00b199d018603480d080b700840ca4059800a142a02ac0051ac1014e002800b1835012e00580051be1012600580051ac5011e0028c148087002c0078dca807f003c002800b1ba500f60108190807700840cb4039801e002c6ed40378016003c692403580420952019c00b182500b600580051bc100ae0058d3e8053002c5f34027801e002c6c44025800a002c6cb401d800a34da009c069016d00260028013006a04240044013806a001c0048005246232a2004c00f19c6001400580070026000c75a8def1b3e00246b44013800a003c6028c1717e2007c00e801300122f8a00ec00f000a) (ReplayFast.packedGroup 3 0x2600480128017000c026400980ba000e004800300da002c0078e4f0ca638fc00880430daa009a008c009001e01bc00e400f8016000c0368009001e00a404e8e0f0065003e007817d000601b400e800900c608dc05280451bfa005c03380610ebe0082007c01b0016000c0368009000e00ac8ca80188017000c0368009001e393c329801b000e38fc005400f9d6a008a001c003003a0024007801f00222e6c037802e8023007c0588010803f0ed40ae83e900f200940a1804f0292042c093820922a10046007805f00120074038801f000e05ec08c8039013a01ac01b81470aaa0fe4327811b0021007e00e80091736)) (q (ReplayFast.packedGroup 2 0x1c03280010242015c32a8673001d000e00180231d6a01ca001c01b000e004400a8023000600140328221001a038404481eb0016019470e8012800b000c002804a801b0194110801b000e003400480130242390401e401580060052009d0790035004600181a8801f13f402d4009828e0022005c23d0015) (ReplayFast.packedGroup 0 0x2400180050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24474 : (runProg 6 (evenMask 217) (s24474,get4 s24474 0) p24474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h72 h74 h85 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4823 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1035 116),Z6082,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6995,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z3178⟩,⟨⟨(R Z188 u72 72),Z5090,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1377 27),(R Z6342 u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z7139,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3508⟩,⟨⟨Z647,Z5452,Z647,Z647⟩,⟨Z1521,(R (R Z6710 u119 119) u128 128),Z1521,Z1521⟩,⟨(R u44 Z2454 44),(R (R (R (R Z7291 u10 10) u74 74) u118 118) u128 128),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3775⟩,⟨⟨Z780,(R Z5771 u36 36),Z780,Z780⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6881 u118 118) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2930 121),Z7522,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,Z6130,Z1107,Z1107⟩,⟨(R u121 Z2102 121),(R Z7030 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5175,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u27 Z1399 27),(R Z6398 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),(R (R Z7192 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3577⟩,⟨⟨Z686,Z5510,Z686,Z686⟩,⟨Z1544,(R Z6736 u88 88),Z1544,Z1544⟩,⟨(R Z2565 u52 52),Z7357,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3822⟩,⟨⟨Z809,Z5822,Z809,Z809⟩,⟨(R Z1787 u36 36),(R (R Z6906 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2948 57),(R (R Z7640 u88 88) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4888 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1157,(R (R (R Z6188 u10 10) u74 74) u88 88),Z1157,Z1157⟩,⟨(R (R Z2167 u74 74) u108 108),Z7054,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3331⟩,⟨⟨(R u1 Z424 1),Z5337,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,Z6545,Z1447,Z1447⟩,⟨Z2379,(R (R (R Z7227 u10 10) u74 74) u88 88),Z2379,Z2379⟩,Z3635⟩,⟨⟨Z721,Z5596,Z721,Z721⟩,⟨(R u27 Z1572 27),(R (R (R Z6763 u10 10) u74 74) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z7424 u88 88),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3866⟩,⟨⟨Z885,(R Z5982 u88 88),Z885,Z885⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6931 u128 128),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2982 121),(R Z7694 u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5014 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6240,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2230 44),Z7089,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3386⟩,⟨⟨Z565,(R Z5374 u36 36),Z565,Z565⟩,⟨Z1504,(R Z6589 u118 118),Z1504,Z1504⟩,⟨Z2429,(R (R Z7252 u10 10) u74 74),Z2429,Z2429⟩,Z3719⟩,⟨⟨Z757,Z5736,Z757,Z757⟩,⟨Z1623,(R Z6823 u88 88),Z1623,Z1623⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7477 u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,(R (R Z3989 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R Z6022 u119 119),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z6954,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z3132 121),(R Z7786 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R (R Z4801 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4836 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1072 85),(R Z6094 u119 119),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1999 101),(R Z7000 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R Z192 u72 72),Z5115,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1381 91),(R Z6355 u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R (R Z7173 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3545⟩,⟨⟨(R Z666 u69 69),(R Z5464 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1530,Z6716,Z1530,Z1530⟩,⟨(R u104 Z2476 104),(R Z7308 u88 88),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3784⟩,⟨⟨Z787,(R Z5778 u36 36),Z787,Z787⟩,⟨(R (R Z1733 u36 36) u38 38),Z6887,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2935 121),(R Z7530 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1111,(R Z6162 u119 119),Z1111,Z1111⟩,⟨Z2117,(R (R Z7037 u10 10) u74 74),Z2117,Z2117⟩,Z3270⟩,⟨⟨(R Z321 u8 8),Z5191,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1403 27),(R Z6460 u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2356,(R (R (R Z7199 u10 10) u74 74) u118 118),Z2356,Z2356⟩,Z3593⟩,⟨⟨Z700,Z5529,Z700,Z700⟩,⟨Z1548,(R Z6746 u119 119),Z1548,Z1548⟩,⟨(R u116 Z2583 116),(R Z7389 u118 118),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3830⟩,⟨⟨Z816,(R Z5942 u118 118),Z816,Z816⟩,⟨Z1814,(R (R Z6912 u10 10) u74 74),Z1814,Z1814⟩,⟨(R u57 Z2953 57),(R (R Z7650 u88 88) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4901 u8 8) u72 72),Z88,Z88⟩,⟨(R u85 Z1188 85),(R (R Z6195 u10 10) u74 74),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2175 44),Z7063,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3352⟩,⟨⟨(R u27 Z518 27),Z5349,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1475 85),Z6549,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2388,(R (R (R Z7233 u10 10) u74 74) u88 88),Z2388,Z2388⟩,Z3642⟩,⟨⟨Z726,Z5607,Z726,Z726⟩,⟨(R u91 Z1586 91),(R Z6776 u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 (R u116 Z2690 116) 120),(R (R Z7431 u88 88) u118 118),(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩,Z3875⟩,⟨⟨Z904,Z5990,Z904,Z904⟩,⟨(R u37 Z1883 37),Z6936,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7736,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5023,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6293,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2239 44),(R Z7109 u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3443⟩,⟨⟨(R u44 Z584 44),Z5382,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1508,(R Z6598 u128 128),Z1508,Z1508⟩,⟨Z2433,(R (R Z7259 u10 10) u74 74),Z2433,Z2433⟩,Z3743⟩,⟨⟨Z765,Z5751,Z765,Z765⟩,⟨Z1644,(R Z6837 u119 119),Z1644,Z1644⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7487 u118 118) u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z6034 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6972 u88 88),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z3142 121),(R Z7835 u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩,(R (R Z4806 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4850 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1083 85),Z6105,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z7007 u119 119),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5138 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1388 91),Z6368,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R (R Z7182 u10 10) u74 74),Z2325,Z2325⟩,Z3551⟩,⟨⟨Z671,(R Z5472 u36 36),Z671,Z671⟩,⟨Z1536,Z6721,Z1536,Z1536⟩,⟨(R u57 Z2499 57),(R Z7317 u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3810⟩,⟨⟨(R Z798 u8 8),Z5794,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1752,Z6895,Z1752,Z1752⟩,⟨(R u121 Z2940 121),Z7552,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4596⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4873 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,(R (R Z6174 u10 10) u74 74),Z1115,Z1115⟩,⟨(R u44 Z2128 44),(R (R Z7042 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3277⟩,⟨⟨Z326,Z5267,Z326,Z326⟩,⟨(R u91 Z1423 91),(R (R Z6486 u88 88) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,(R (R Z7204 u10 10) u74 74),Z2367,Z2367⟩,Z3613⟩,⟨⟨Z707,(R Z5542 u36 36),Z707,Z707⟩,⟨Z1552,(R (R (R Z6752 u10 10) u74 74) u88 88),Z1552,Z1552⟩,⟨(R Z2618 u52 52),(R Z7399 u88 88),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3839⟩,⟨⟨(R Z827 u72 72),(R (R Z5961 u10 10) u74 74),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u116 Z1847 116),Z6917,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2973 121),(R Z7673 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4914,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1212,(R (R Z6199 u10 10) u74 74),Z1212,Z1212⟩,⟨(R Z2217 u108 108),Z7071,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3373⟩,⟨⟨(R u91 Z544 91),Z5361,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1482 85),(R Z6560 u118 118),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2403,(R (R Z7238 u10 10) u74 74),Z2403,Z2403⟩,Z3651⟩,⟨⟨Z733,Z5661,Z733,Z733⟩,⟨(R u91 Z1596 91),(R Z6792 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2697 116),Z7447,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3881⟩,⟨⟨Z930,Z6005,Z930,Z930⟩,⟨(R u101 Z1890 101),(R Z6943 u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7757 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5029,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1344,Z6309,Z1344,Z1344⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z7116 u88 88) u119 119),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3470⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5402,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1513,(R Z6670 u128 128),Z1513,Z1513⟩,⟨Z2438,(R (R Z7278 u10 10) u74 74),Z2438,Z2438⟩,Z3749⟩,⟨⟨Z771,(R Z5755 u36 36),Z771,Z771⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6846 u119 119),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2827 u56 56),(R Z7503 u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z1006,Z6048,Z1006,Z1006⟩,⟨Z1958,(R (R Z6979 u88 88) u118 118),Z1958,Z1958⟩,⟨Z3155,(R (R Z7842 u119 119) u128 128),Z3155,Z3155⟩,(R (R Z4813 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4857 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6115,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2086,(R Z7025 u119 119),Z2086,Z2086⟩,Z3234⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5158,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1393 91),Z6380,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,(R (R (R Z7187 u10 10) u74 74) u128 128),Z2342,Z2342⟩,Z3568⟩,⟨⟨Z679,Z5506,Z679,Z679⟩,⟨Z1540,(R Z6729 u119 119),Z1540,Z1540⟩,⟨Z2547,(R Z7337 u88 88),Z2547,Z2547⟩,Z3816⟩,⟨⟨(R Z803 u8 8),Z5805,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1761,(R (R Z6901 u10 10) u74 74),Z1761,Z1761⟩,⟨(R u121 Z2944 121),(R Z7558 u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4880 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,(R (R Z6179 u10 10) u74 74),Z1138,Z1138⟩,⟨Z2160,(R (R Z7048 u10 10) u74 74),Z2160,Z2160⟩,Z3317⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R Z5274 u36 36),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1427 91),(R Z6526 u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R (R Z7210 u10 10) u74 74),Z2374,Z2374⟩,Z3619⟩,⟨⟨Z717,Z5579,Z717,Z717⟩,⟨(R u27 Z1560 27),(R (R Z6758 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u120 (R u116 Z2674 116) 120),Z7406,(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3859⟩,⟨⟨(R u65 Z859 65),Z5970,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u116 Z1854 116),Z6923,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2978 121),(R (R Z7681 u88 88) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5003,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z6226 u10 10) u74 74) u119 119),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2224 44),(R Z7079 u118 118),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3380⟩,⟨⟨(R u91 Z554 91),Z5370,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z6577,Z1500,Z1500⟩,⟨Z2412,(R (R (R Z7246 u10 10) u74 74) u119 119),Z2412,Z2412⟩,Z3666⟩,⟨⟨Z752,(R Z5710 u36 36),Z752,Z752⟩,⟨Z1614,(R Z6803 u118 118),Z1614,Z1614⟩,⟨(R u37 Z2708 37),Z7456,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3891⟩,⟨⟨Z934,Z6010,Z934,Z934⟩,⟨(R u101 Z1895 101),Z6948,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z3106 57),(R Z7762 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5076,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1354 u74 74),Z6326,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2285 37),Z7128,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3489⟩,⟨⟨Z618,Z5431,Z618,Z618⟩,⟨Z1517,(R Z6682 u119 119),Z1517,Z1517⟩,⟨Z2445,(R (R (R Z7284 u10 10) u74 74) u118 118),Z2445,Z2445⟩,Z3754⟩,⟨⟨Z775,(R Z5761 u36 36),Z775,Z775⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6872 u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2831 u56 56),(R (R Z7510 u88 88) u119 119),(R Z2831 u56 56),(R Z2831 u56 56)⟩,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u116 Z1025 116),Z6064,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1972 37),Z6986,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3172,(R (R Z4818 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4825 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1036 u88 88),Z6084,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6996,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z3181⟩,⟨⟨(R Z189 u72 72),Z5091,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1378 91),(R Z6346 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R Z7160 u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3510⟩,⟨⟨Z648,Z5461,Z648,Z648⟩,⟨Z1524,Z6713,Z1524,Z1524⟩,⟨(R u104 Z2463 104),(R (R (R (R Z7292 u10 10) u74 74) u119 119) u128 128),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3776⟩,⟨⟨Z781,(R Z5772 u36 36),Z781,Z781⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6882 u118 118) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2931 121),Z7525,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4305⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z6146,Z1108,Z1108⟩,⟨(R u121 Z2106 121),(R (R Z7034 u118 118) u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3265⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5176,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u27 Z1400 27),(R Z6399 u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2353 u38 38),(R (R Z7193 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3579⟩,⟨⟨Z687,Z5518,Z687,Z687⟩,⟨Z1545,Z6737,Z1545,Z1545⟩,⟨(R u116 Z2570 116),(R Z7360 u119 119),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3823⟩,⟨⟨Z810,Z5829,Z810,Z810⟩,⟨Z1811,(R (R Z6907 u10 10) u74 74),Z1811,Z1811⟩,⟨(R u57 Z2949 57),(R Z7643 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4889 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1158,(R (R Z6190 u10 10) u74 74),Z1158,Z1158⟩,⟨(R Z2168 u74 74),(R Z7056 u88 88),(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3339⟩,⟨⟨(R u65 Z443 65),Z5338,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1469 u21 21),Z6546,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,(R (R (R Z7228 u10 10) u74 74) u88 88),Z2380,Z2380⟩,Z3637⟩,⟨⟨(R Z722 u74 74),(R Z5598 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1580 91),(R Z6767 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z7425 u88 88),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3868⟩,⟨⟨Z896,(R Z5984 u88 88),Z896,Z896⟩,⟨(R u37 Z1879 37),Z6932,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2999,(R Z7695 u119 119),Z2999,Z2999⟩,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5018 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6247 u88 88),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2233 44),Z7090,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3388⟩,⟨⟨Z570,(R Z5379 u36 36),Z570,Z570⟩,⟨Z1505,(R Z6590 u118 118),Z1505,Z1505⟩,⟨Z2430,(R (R (R Z7254 u10 10) u74 74) u118 118),Z2430,Z2430⟩,Z3727⟩,⟨⟨Z758,Z5737,Z758,Z758⟩,⟨Z1626,(R Z6824 u88 88),Z1626,Z1626⟩,⟨Z2771,(R Z7478 u128 128),Z2771,Z2771⟩,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R Z6023 u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6956 u118 118),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z3136 121),(R Z7788 u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩,(R (R Z4802 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4838 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1077 85),(R Z6098 u128 128),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z7003,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R Z193 u72 72),Z5116,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1383 91),Z6358,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R (R (R Z7176 u10 10) u74 74) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3546⟩,⟨⟨(R Z668 u69 69),(R Z5465 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1531,Z6717,Z1531,Z1531⟩,⟨(R (R Z2484 u108 108) u128 128),Z7309,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3786⟩,⟨⟨Z790,Z5789,Z790,Z790⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6889 u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2936 121),Z7534,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4552⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4868 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1112,(R Z6166 u128 128),Z1112,Z1112⟩,⟨(R u44 Z2118 44),(R (R Z7038 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3271⟩,⟨⟨(R Z322 u8 8),Z5192,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1404 27),(R Z6476 u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2358,(R (R (R Z7200 u10 10) u74 74) u119 119),Z2358,Z2358⟩,Z3596⟩,⟨⟨Z701,Z5530,Z701,Z701⟩,⟨Z1549,(R (R Z6748 u10 10) u74 74),Z1549,Z1549⟩,⟨(R Z2592 u118 118),(R Z7390 u119 119),(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3833⟩,⟨⟨Z819,Z5954,Z819,Z819⟩,⟨Z1815,(R (R (R Z6914 u10 10) u74 74) u118 118),Z1815,Z1815⟩,⟨(R u57 Z2954 57),(R Z7654 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4902 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1199 u88 88) u119 119),(R (R Z6196 u10 10) u74 74),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2196,(R Z7065 u118 118),Z2196,Z2196⟩,Z3353⟩,⟨⟨(R u27 Z524 27),Z5350,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1476,Z6550,Z1476,Z1476⟩,⟨Z2389,(R (R (R (R Z7235 u10 10) u74 74) u88 88) u118 118),Z2389,Z2389⟩,Z3644⟩,⟨⟨Z728,(R Z5608 u36 36),Z728,Z728⟩,⟨(R u91 Z1590 91),(R Z6777 u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R (R Z7432 u88 88) u119 119),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,Z3876⟩,⟨⟨Z906,Z5991,Z906,Z906⟩,⟨(R u37 Z1885 37),Z6937,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7740 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5026,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6294,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2242 44),(R Z7112 u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3446⟩,⟨⟨Z596,Z5390,Z596,Z596⟩,⟨Z1509,Z6654,Z1509,Z1509⟩,⟨Z2434,(R (R (R Z7262 u10 10) u74 74) u118 118),Z2434,Z2434⟩,Z3745⟩,⟨⟨Z766,Z5752,Z766,Z766⟩,⟨(R Z1653 u88 88),Z6839,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2778 u38 38),(R (R Z7488 u119 119) u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z989,Z6042,Z989,Z989⟩,⟨(R u101 Z1936 101),(R Z6973 u88 88),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z3143 121),(R Z7836 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R (R Z4810 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4852 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6111,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z7008 u128 128),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,Z3211⟩,⟨⟨Z247,Z5141,Z247,Z247⟩,⟨(R u91 Z1389 91),Z6377,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,(R (R Z7183 u10 10) u74 74),Z2329,Z2329⟩,Z3563⟩,⟨⟨Z673,Z5475,Z673,Z673⟩,⟨Z1537,Z6722,Z1537,Z1537⟩,⟨(R u121 Z2519 121),(R Z7319 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3811⟩,⟨⟨(R Z799 u8 8),Z5795,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1755,Z6896,Z1755,Z1755⟩,⟨(R u121 Z2941 121),(R Z7554 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4612⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4874 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1126 85),(R (R Z6175 u10 10) u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2129 44),(R (R Z7043 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3280⟩,⟨⟨Z343,(R Z5268 u36 36),Z343,Z343⟩,⟨(R u91 Z1424 91),Z6494,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,(R (R Z7205 u10 10) u74 74),Z2368,Z2368⟩,Z3614⟩,⟨⟨Z711,(R Z5543 u36 36),Z711,Z711⟩,⟨Z1553,(R (R Z6753 u10 10) u74 74),Z1553,Z1553⟩,⟨(R u116 Z2623 116),Z7400,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3841⟩,⟨⟨(R Z828 u72 72),(R (R Z5962 u10 10) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1848,Z6918,Z1848,Z1848⟩,⟨(R u121 Z2974 121),(R (R Z7675 u88 88) u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4943,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6210 u10 10) u74 74),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),Z7072,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3375⟩,⟨⟨(R u91 Z546 91),Z5364,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1487 85),(R Z6562 u119 119),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2404,(R (R Z7242 u10 10) u74 74),Z2404,Z2404⟩,Z3661⟩,⟨⟨Z739,Z5662,Z739,Z739⟩,⟨(R u91 Z1597 91),(R Z6794 u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,Z7448,Z2700,Z2700⟩,Z3882⟩,⟨⟨Z931,Z6006,Z931,Z931⟩,⟨(R u101 Z1891 101),(R Z6944 u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7758 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5033,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1346,Z6310,Z1346,Z1346⟩,⟨Z2276,Z7118,Z2276,Z2276⟩,Z3472⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5415,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1514,(R Z6677 u118 118),Z1514,Z1514⟩,⟨Z2439,(R (R (R Z7280 u10 10) u74 74) u118 118),Z2439,Z2439⟩,Z3750⟩,⟨⟨Z772,(R Z5758 u36 36),Z772,Z772⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6853 u118 118),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2828 u56 56),(R Z7506 u88 88),(R Z2828 u56 56),(R Z2828 u56 56)⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R Z1011 u52 52),(R Z6054 u88 88),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1969 37),(R (R Z6980 u88 88) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3158,(R (R Z4814 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4858 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6125,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z7026 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R Z272 u38 38),Z5159,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1395 27),(R Z6390 u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,(R (R Z7188 u10 10) u74 74),Z2345,Z2345⟩,Z3572⟩,⟨⟨Z680,Z5507,Z680,Z680⟩,⟨Z1541,(R Z6730 u128 128),Z1541,Z1541⟩,⟨Z2558,(R Z7338 u88 88),Z2558,Z2558⟩,Z3817⟩,⟨⟨Z804,Z5817,Z804,Z804⟩,⟨Z1763,(R (R Z6902 u10 10) u74 74),Z1763,Z1763⟩,⟨(R u121 Z2945 121),(R Z7559 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4884 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R (R Z6185 u10 10) u74 74) u88 88),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z2164 u108 108),(R (R (R Z7050 u10 10) u74 74) u118 118),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3319⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5321,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1428 91),Z6533,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,(R (R (R Z7212 u10 10) u74 74) u118 118),Z2376,Z2376⟩,Z3620⟩,⟨⟨(R Z718 u74 74),Z5584,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1565 27),(R (R Z6759 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2677 116),(R Z7408 u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3860⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5973,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6926,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2979 121),(R (R (R Z7685 u88 88) u118 118) u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5005,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,(R (R (R Z6228 u10 10) u74 74) u119 119),Z1254,Z1254⟩,⟨(R u44 Z2226 44),(R Z7083 u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3382⟩,⟨⟨(R u91 Z555 91),Z5371,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z6578,Z1501,Z1501⟩,⟨Z2415,(R (R (R Z7247 u10 10) u74 74) u128 128),Z2415,Z2415⟩,Z3668⟩,⟨⟨Z753,(R Z5711 u36 36),Z753,Z753⟩,⟨Z1620,(R Z6805 u128 128),Z1620,Z1620⟩,⟨(R u37 Z2712 37),(R Z7458 u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z935,Z6011,Z935,Z935⟩,⟨(R u101 Z1896 101),Z6949,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z3112 57),(R (R Z7768 u119 119) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5077,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1356 u74 74),Z6327,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2290 37),Z7131,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3491⟩,⟨⟨Z640,Z5432,Z640,Z640⟩,⟨Z1518,(R (R Z6702 u118 118) u119 119),Z1518,Z1518⟩,⟨(R u44 Z2447 44),(R (R (R Z7285 u10 10) u74 74) u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3755⟩,⟨⟨Z776,(R Z5765 u36 36),Z776,Z776⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6875 u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2926 57),Z7512,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1029,Z6066,Z1029,Z1029⟩,⟨(R u37 Z1973 37),(R Z6989 u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3173,(R (R Z4819 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4826 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1069 85),(R Z6090 u118 118),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1995 101),(R Z6998 u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3194⟩,⟨⟨(R Z190 u72 72),Z5093,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1379 91),(R Z6353 u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),(R Z7162 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3512⟩,⟨⟨Z660,Z5462,Z660,Z660⟩,⟨Z1527,(R (R Z6714 u10 10) u74 74),Z1527,Z1527⟩,⟨Z2465,Z7296,Z2465,Z2465⟩,Z3780⟩,⟨⟨Z783,(R Z5773 u36 36),Z783,Z783⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6883 u119 119) u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2933 121),Z7526,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z6151,Z1109,Z1109⟩,⟨(R u121 Z2109 121),(R (R Z7035 u118 118) u128 128),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3267⟩,⟨⟨(R Z298 u69 69),Z5177,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1401 27),(R Z6450 u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),(R (R Z7196 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3589⟩,⟨⟨Z691,Z5519,Z691,Z691⟩,⟨Z1546,Z6738,Z1546,Z1546⟩,⟨(R u116 Z2581 116),(R Z7361 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3824⟩,⟨⟨Z813,Z5841,Z813,Z813⟩,⟨Z1812,(R (R Z6908 u10 10) u74 74),Z1812,Z1812⟩,⟨(R u57 Z2950 57),(R Z7646 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4892 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R (R Z6192 u10 10) u74 74),Z1167,Z1167⟩,⟨(R (R Z2169 u74 74) u108 108),Z7057,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3341⟩,⟨⟨(R u65 Z450 65),Z5340,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z6547,Z1470,Z1470⟩,⟨Z2381,(R (R (R Z7229 u10 10) u74 74) u88 88),Z2381,Z2381⟩,Z3639⟩,⟨⟨(R Z723 u74 74),Z5605,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1584 91),Z6769,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u120 (R u116 Z2685 116) 120),(R Z7428 u88 88),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩,Z3873⟩,⟨⟨Z897,Z5986,Z897,Z897⟩,⟨(R u37 Z1880 37),(R Z6934 u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7696 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5021,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6274,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2235 44),(R Z7094 u128 128),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3390⟩,⟨⟨(R u44 Z574 44),(R Z5380 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1506,(R Z6592 u118 118),Z1506,Z1506⟩,⟨Z2431,(R (R (R Z7255 u10 10) u74 74) u119 119),Z2431,Z2431⟩,Z3729⟩,⟨⟨Z759,Z5746,Z759,Z759⟩,⟨Z1629,(R (R Z6826 u88 88) u118 118),Z1629,Z1629⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7480 u118 118),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,(R (R Z3995 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z6026 u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z6957 u119 119),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 Z3137 121),(R (R Z7795 u118 118) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4847 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1079 85),(R Z6100 u128 128),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 Z2048 104),Z7004,(R u104 Z2048 104),(R u104 Z2048 104)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5118,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1384 91),Z6362,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3547⟩,⟨⟨(R Z669 u69 69),(R Z5466 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1534,(R Z6719 u88 88),Z1534,Z1534⟩,⟨(R u57 Z2490 57),Z7310,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3787⟩,⟨⟨Z793,Z5790,Z793,Z793⟩,⟨(R (R Z1735 u36 36) u38 38),Z6891,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2937 121),(R Z7537 u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4556 u36 36)⟩⟩,⟨⟨⟨Z35,(R (R Z4869 u8 8) u72 72),Z35,Z35⟩,⟨Z1113,(R Z6167 u128 128),Z1113,Z1113⟩,⟨(R u44 Z2119 44),(R (R Z7039 u10 10) u74 74),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3274⟩,⟨⟨(R Z323 u8 8),Z5260,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1421 91),(R (R Z6482 u88 88) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,(R (R (R Z7201 u10 10) u74 74) u128 128),Z2362,Z2362⟩,Z3599⟩,⟨⟨Z705,Z5537,Z705,Z705⟩,⟨Z1550,(R (R Z6749 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2594,(R Z7391 u128 128),Z2594,Z2594⟩,Z3835⟩,⟨⟨Z822,Z5956,Z822,Z822⟩,⟨Z1817,(R (R (R Z6915 u10 10) u74 74) u119 119),Z1817,Z1817⟩,⟨(R u57 Z2955 57),(R Z7655 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4903 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1202,(R (R Z6197 u10 10) u74 74),Z1202,Z1202⟩,⟨Z2207,Z7068,Z2207,Z2207⟩,Z3359⟩,⟨⟨(R u27 Z528 27),Z5352,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1477,Z6551,Z1477,Z1477⟩,⟨Z2392,(R (R (R (R Z7236 u10 10) u74 74) u88 88) u119 119),Z2392,Z2392⟩,Z3645⟩,⟨⟨Z729,Z5617,Z729,Z729⟩,⟨(R u91 Z1591 91),Z6779,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u120 (R u116 Z2692 116) 120),Z7438,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩,Z3879⟩,⟨⟨Z910,Z5993,Z910,Z910⟩,⟨(R (R u37 Z1888 37) u38 38),Z6940,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7754,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5027,Z139,Z139⟩,⟨Z1329,Z6295,Z1329,Z1329⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7113 u88 88),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3463⟩,⟨⟨Z608,Z5400,Z608,Z608⟩,⟨Z1511,(R Z6664 u118 118),Z1511,Z1511⟩,⟨Z2435,(R (R (R Z7263 u10 10) u74 74) u119 119),Z2435,Z2435⟩,Z3746⟩,⟨⟨Z768,(R Z5753 u36 36),Z768,Z768⟩,⟨(R (R Z1654 u88 88) u128 128),Z6843,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7501 u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z995,Z6044,Z995,Z995⟩,⟨(R u101 Z1938 101),(R Z6976 u88 88),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z3144 121),(R (R Z7840 u118 118) u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R (R Z4811 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4854 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6113,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z7022,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,Z3219⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5146,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1390 91),Z6378,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2339,(R (R (R Z7185 u10 10) u74 74) u118 118),Z2339,Z2339⟩,Z3564⟩,⟨⟨Z674,Z5481,Z674,Z674⟩,⟨Z1538,Z6726,Z1538,Z1538⟩,⟨Z2537,(R Z7333 u88 88),Z2537,Z2537⟩,Z3813⟩,⟨⟨(R Z801 u8 8),Z5796,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1759,(R Z6898 u118 118),Z1759,Z1759⟩,⟨(R u121 Z2942 121),(R Z7555 u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4875 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1127 85),(R (R Z6177 u10 10) u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2131 44),(R (R Z7044 u10 10) u74 74),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3283⟩,⟨⟨Z346,(R Z5269 u36 36),Z346,Z346⟩,⟨(R u91 Z1425 91),Z6510,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2369,(R (R Z7206 u10 10) u74 74),Z2369,Z2369⟩,Z3615⟩,⟨⟨Z712,(R Z5544 u36 36),Z712,Z712⟩,⟨(R u27 Z1554 27),(R (R Z6754 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2630 116),Z7401,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3854⟩,⟨⟨(R Z829 u72 72),(R (R Z5963 u10 10) u74 74),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6921,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z2976 121),(R (R Z7676 u88 88) u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4993,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z6222 u10 10) u74 74) u118 118),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2220 u108 108),Z7076,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3376⟩,⟨⟨(R u91 Z548 91),Z5366,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1493 85),(R Z6564 u119 119),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2406,(R (R Z7243 u10 10) u74 74),Z2406,Z2406⟩,Z3663⟩,⟨⟨Z750,(R Z5708 u36 36),Z750,Z750⟩,⟨(R u91 Z1598 91),Z6800,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),(R Z7450 u118 118),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3883⟩,⟨⟨Z932,Z6007,Z932,Z932⟩,⟨(R u101 Z1892 101),(R Z6945 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z3074 u52 52),(R Z7760 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5039,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1348,Z6311,Z1348,Z1348⟩,⟨(R u37 Z2278 37),Z7119,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3479⟩,⟨⟨(R Z616 u108 108),Z5416,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1515,(R Z6678 u118 118),Z1515,Z1515⟩,⟨(R u44 Z2441 44),(R (R (R Z7281 u10 10) u74 74) u119 119),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3752⟩,⟨⟨Z773,(R Z5759 u36 36),Z773,Z773⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6854 u119 119),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R Z2829 u56 56),(R Z7507 u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R Z1013 u52 52),(R Z6056 u88 88),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1970 37),(R (R Z6981 u88 88) u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3166,(R (R Z4815 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z6126,Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R Z7028 u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z290,Z5162,Z290,Z290⟩,⟨(R u27 Z1396 27),(R Z6394 u119 119),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,(R (R (R Z7190 u10 10) u74 74) u88 88),Z2348,Z2348⟩,Z3574⟩,⟨⟨Z681,Z5508,Z681,Z681⟩,⟨Z1542,(R (R Z6731 u10 10) u74 74),Z1542,Z1542⟩,⟨Z2560,(R (R Z7340 u88 88) u118 118),Z2560,Z2560⟩,Z3818⟩,⟨⟨Z806,Z5818,Z806,Z806⟩,⟨Z1765,(R (R Z6903 u10 10) u74 74),Z1765,Z1765⟩,⟨Z2946,(R Z7560 u128 128),Z2946,Z2946⟩,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4886 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R (R Z6186 u10 10) u74 74) u88 88),Z1148,Z1148⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R (R Z7051 u10 10) u74 74) u119 119),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3321⟩,⟨⟨(R Z352 u69 69),Z5327,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1429 91),Z6534,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,(R (R (R Z7213 u10 10) u74 74) u119 119),Z2377,Z2377⟩,Z3632⟩,⟨⟨(R Z719 u74 74),Z5587,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1566 27),(R (R (R Z6761 u10 10) u74 74) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z7409 u119 119),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3861⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5974,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u104 Z1857 104),Z6927,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2980 121),Z7688,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5012 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6230 u10 10) u74 74) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2227 44),Z7084,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3384⟩,⟨⟨(R u91 Z557 91),Z5372,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,Z6579,Z1502,Z1502⟩,⟨Z2421,(R (R Z7248 u10 10) u74 74),Z2421,Z2421⟩,Z3670⟩,⟨⟨Z754,(R Z5714 u36 36),Z754,Z754⟩,⟨Z1621,(R Z6819 u88 88),Z1621,Z1621⟩,⟨(R u37 Z2714 37),(R Z7460 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z936,(R Z6018 u118 118),Z936,Z936⟩,⟨(R u101 Z1898 101),Z6950,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z3117 57),(R Z7784 u118 118),(R u57 Z3117 57),(R u57 Z3117 57)⟩,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5079,Z175,Z175⟩,⟨(R Z1357 u74 74),(R Z6338 u118 118),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),Z7132,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3495⟩,⟨⟨Z643,Z5441,Z643,Z643⟩,⟨Z1519,(R (R Z6704 u118 118) u119 119),Z1519,Z1519⟩,⟨(R u44 Z2448 44),(R (R (R Z7286 u10 10) u74 74) u128 128),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3756⟩,⟨⟨Z777,(R Z5767 u36 36),Z777,Z777⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6876 u119 119),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2927 57),Z7516,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4088⟩,⟨⟨(R u116 Z1030 116),Z6078,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1974 37),(R Z6990 u119 119),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3174,(R (R Z4820 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4827 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1070 85),(R Z6092 u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1997 101),(R Z6999 u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3203⟩,⟨⟨Z191,Z5106,Z191,Z191⟩,⟨(R u91 Z1380 91),(R Z6354 u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R (R Z7170 u118 118) u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3515⟩,⟨⟨(R Z665 u69 69),Z5463,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1529,Z6715,Z1529,Z1529⟩,⟨(R u104 Z2470 104),Z7301,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3783⟩,⟨⟨Z784,(R Z5776 u36 36),Z784,Z784⟩,⟨Z1712,(R (R Z6884 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u121 Z2934 121),(R Z7528 u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4544⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R Z6158 u118 118),Z1110,Z1110⟩,⟨Z2112,(R (R Z7036 u119 119) u128 128),Z2112,Z2112⟩,Z3268⟩,⟨⟨Z300,Z5190,Z300,Z300⟩,⟨(R u27 Z1402 27),(R Z6454 u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2355 u38 38),(R (R Z7197 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3591⟩,⟨⟨Z699,Z5521,Z699,Z699⟩,⟨Z1547,(R Z6745 u118 118),Z1547,Z1547⟩,⟨(R u116 Z2582 116),(R Z7367 u118 118),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3825⟩,⟨⟨Z815,Z5852,Z815,Z815⟩,⟨Z1813,(R (R Z6911 u10 10) u74 74),Z1813,Z1813⟩,⟨(R u57 Z2952 57),(R Z7647 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4893 u8 8) u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1186 85),(R (R Z6193 u10 10) u74 74),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2170,Z7058,Z2170,Z2170⟩,Z3351⟩,⟨⟨(R Z455 u74 74),Z5341,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1473 u21 21),Z6548,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2382,(R (R (R Z7232 u10 10) u74 74) u88 88),Z2382,Z2382⟩,Z3641⟩,⟨⟨Z724,Z5606,Z724,Z724⟩,⟨(R u91 Z1585 91),Z6774,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z7429 u88 88),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3874⟩,⟨⟨Z898,Z5989,Z898,Z898⟩,⟨(R u37 Z1882 37),Z6935,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7721 u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5022,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6282 u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2236 44),(R Z7108 u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3441⟩,⟨⟨(R u44 Z583 44),(R Z5381 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1507,(R Z6594 u119 119),Z1507,Z1507⟩,⟨Z2432,(R (R (R Z7256 u10 10) u74 74) u128 128),Z2432,Z2432⟩,Z3742⟩,⟨⟨Z761,Z5750,Z761,Z761⟩,⟨Z1635,(R (R Z6827 u88 88) u119 119),Z1635,Z1635⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7481 u119 119),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z6030,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z6958 u128 128),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 Z3138 121),(R Z7834 u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R (R Z4805 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1081 85),(R (R Z6102 u10 10) u74 74),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),(R Z7006 u118 118),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5127,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1385 91),Z6366,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3550⟩,⟨⟨(R Z670 u69 69),(R Z5470 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1535,Z6720,Z1535,Z1535⟩,⟨(R u57 Z2497 57),Z7311,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3789⟩,⟨⟨Z796,Z5793,Z796,Z796⟩,⟨(R Z1737 u38 38),Z6892,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2939 121),(R Z7538 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4592⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4870 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z6173 u10 10) u74 74),Z1114,Z1114⟩,⟨Z2122,(R (R (R Z7041 u10 10) u74 74) u88 88),Z2122,Z2122⟩,Z3276⟩,⟨⟨(R Z324 u8 8),Z5261,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1422 91),(R (R Z6485 u88 88) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,(R (R (R Z7203 u10 10) u74 74) u88 88),Z2365,Z2365⟩,Z3603⟩,⟨⟨Z706,Z5540,Z706,Z706⟩,⟨Z1551,(R (R Z6750 u10 10) u74 74),Z1551,Z1551⟩,⟨(R Z2616 u52 52),(R (R Z7395 u118 118) u119 119),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3837⟩,⟨⟨(R Z825 u72 72),Z5958,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u104 Z1845 104),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2956 57),(R (R Z7657 u88 88) u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4910,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1206,(R (R Z6198 u10 10) u74 74),Z1206,Z1206⟩,⟨Z2209,(R Z7070 u88 88),Z2209,Z2209⟩,Z3372⟩,⟨⟨(R u91 Z541 91),Z5360,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1481 85),Z6552,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2398,(R (R (R (R Z7237 u10 10) u74 74) u88 88) u128 128),Z2398,Z2398⟩,Z3647⟩,⟨⟨Z732,Z5660,Z732,Z732⟩,⟨(R u91 Z1592 91),Z6782,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2693 116),(R Z7442 u119 119),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3880⟩,⟨⟨Z921,Z5995,Z921,Z921⟩,⟨(R u101 Z1889 101),Z6941,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7756 u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5028,Z141,Z141⟩,⟨(R Z1330 u10 10),Z6306,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7115 u88 88) u118 118),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3469⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5401,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1512,(R Z6666 u119 119),Z1512,Z1512⟩,⟨(R u44 Z2436 44),(R (R (R Z7264 u10 10) u74 74) u128 128),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3747⟩,⟨⟨Z770,(R Z5754 u36 36),Z770,Z770⟩,⟨(R Z1655 u128 128),(R Z6845 u118 118),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2824,(R Z7502 u88 88),Z2824,Z2824⟩,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z1001,Z6046,Z1001,Z1001⟩,⟨(R u101 Z1940 101),(R Z6977 u88 88),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z3150 121),(R (R Z7841 u118 118) u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4856 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6114,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u57 Z2074 57),(R Z7024 u118 118),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3233⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5148 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1392 91),Z6379,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,(R (R (R Z7186 u10 10) u74 74) u119 119),Z2341,Z2341⟩,Z3566⟩,⟨⟨Z675,Z5487,Z675,Z675⟩,⟨Z1539,(R Z6728 u118 118),Z1539,Z1539⟩,⟨Z2541,(R Z7334 u88 88),Z2541,Z2541⟩,Z3814⟩,⟨⟨(R Z802 u8 8),Z5799,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1760,(R Z6900 u128 128),Z1760,Z1760⟩,⟨(R u121 Z2943 121),(R Z7556 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4731⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4876 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1129 85),(R (R Z6178 u10 10) u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2148,(R (R Z7047 u10 10) u74 74),Z2148,Z2148⟩,(R Z3288 u56 56)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R Z5270 u36 36),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1426 91),Z6512,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R (R Z7209 u10 10) u74 74),Z2371,Z2371⟩,Z3616⟩,⟨⟨Z713,Z5578,Z713,Z713⟩,⟨(R u27 Z1558 27),(R (R Z6755 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2646 u119 119),Z7405,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3858⟩,⟨⟨(R Z852 u21 21),(R (R Z5964 u10 10) u74 74),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u104 Z1851 104),Z6922,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2977 121),(R (R Z7679 u88 88) u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5002 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z6224 u10 10) u74 74) u118 118),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2221 u108 108),Z7077,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3378⟩,⟨⟨(R u91 Z550 91),Z5368,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,(R Z6566 u128 128),Z1496,Z1496⟩,⟨Z2407,(R (R (R Z7245 u10 10) u74 74) u118 118),Z2407,Z2407⟩,Z3665⟩,⟨⟨Z751,(R Z5709 u36 36),Z751,Z751⟩,⟨Z1606,Z6801,Z1606,Z1606⟩,⟨(R u37 Z2706 37),(R Z7452 u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3886⟩,⟨⟨Z933,Z6009,Z933,Z933⟩,⟨(R u101 Z1894 101),(R Z6947 u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7761 u119 119),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5075,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1351,Z6325,Z1351,Z1351⟩,⟨(R u37 Z2281 37),Z7122,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3486⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5417,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1516,(R Z6680 u118 118),Z1516,Z1516⟩,⟨(R u44 Z2442 44),(R (R (R Z7282 u10 10) u74 74) u128 128),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3753⟩,⟨⟨Z774,(R Z5760 u36 36),Z774,Z774⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6871 u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2830 u56 56),(R (R Z7509 u88 88) u118 118),(R Z2830 u56 56),(R Z2830 u56 56)⟩,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z1018,Z6062,Z1018,Z1018⟩,⟨(R u37 Z1971 37),Z6982,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3167,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,Z6127,Z1106,Z1106⟩,⟨(R u121 Z2100 121),(R Z7029 u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5163,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u27 Z1398 27),(R Z6397 u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),(R (R Z7191 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3575⟩,⟨⟨Z685,Z5509,Z685,Z685⟩,⟨Z1543,Z6734,Z1543,Z1543⟩,⟨(R Z2563 u52 52),Z7347,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3820⟩,⟨⟨Z807,Z5820,Z807,Z807⟩,⟨(R Z1786 u36 36),(R (R (R Z6905 u10 10) u74 74) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u57 Z2947 57),(R (R Z7565 u118 118) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4887 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R (R (R Z6187 u10 10) u74 74) u88 88),Z1155,Z1155⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R (R Z7052 u10 10) u74 74) u128 128),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3322⟩,⟨⟨(R u1 Z421 1),Z5329,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1430 91),Z6536,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,(R (R (R Z7214 u10 10) u74 74) u128 128),Z2378,Z2378⟩,Z3633⟩,⟨⟨(R Z720 u74 74),Z5589,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1570 27),(R (R (R Z6762 u10 10) u74 74) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u120 (R u116 Z2679 116) 120),(R Z7410 u128 128),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩,Z3864⟩,⟨⟨Z883,Z5975,Z883,Z883⟩,⟨(R u116 Z1860 116),(R Z6929 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2981 121),Z7691,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5013 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6238,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2229 44),Z7085,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3385⟩,⟨⟨(R u91 Z558 91),(R Z5373 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,Z6582,Z1503,Z1503⟩,⟨Z2427,(R (R Z7251 u10 10) u74 74),Z2427,Z2427⟩,Z3697⟩,⟨⟨Z755,Z5735,Z755,Z755⟩,⟨Z1622,(R Z6820 u88 88),Z1622,Z1622⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7476 u118 118),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,(R (R Z3987 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R Z6021 u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z6953,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z3118 57),(R Z7785 u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5089,Z181,Z181⟩,⟨(R Z1358 u74 74),(R Z6340 u118 118),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2304 101),(R Z7136 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3496⟩,⟨⟨Z645,Z5443,Z645,Z645⟩,⟨Z1520,(R (R Z6706 u118 118) u128 128),Z1520,Z1520⟩,⟨Z2451,(R (R (R (R Z7290 u10 10) u74 74) u118 118) u119 119),Z2451,Z2451⟩,Z3757⟩,⟨⟨Z778,(R Z5768 u36 36),Z778,Z778⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6877 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2929 57),(R Z7519 u118 118),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4156⟩,⟨⟨(R u116 Z1031 116),Z6080,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6992,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z3175,(R (R Z4821 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24474 ok24474)
