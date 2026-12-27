import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358985919) (lf 10335322138) (lf 57349)) (node (lf 34636831121423) (lf 1116999920173121560) (lf 34636831121423) (lf 34636831121423)) (node (lf 1368215) (lf 9297915704756752678942) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 630578719991365640) (lf 14967087323) (lf 14967087323))) (node (node (lf 84122371432583) (lf 3326221) (lf 9445525689442251440164) (lf 84122371432583)) (node (lf 7084274890716363292816) (lf 954870335466537012) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1564735) (lf 9150620983040286703660) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 8781641045777941495816) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10403094675) (lf 3522881) (lf 1071965570347958342) (lf 10403094675)) (node (lf 10920688686960707141640) (lf 756690508969213980) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 98531217821732469624815622) (lf 806234502648332300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389484645) (lf 8781641047976964751372) (lf 8389484645) (lf 8389484645))) (node (node (lf 88520954912905) (lf 3441009) (lf 88520954912905) (lf 88520954912905)) (node (lf 131404458745999) (lf 1135043455203901560) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 11006828580) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 8117288049742616723476) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335431) (lf 70927023808577) (lf 122056126218266) (lf 1335431)) (node (lf 105014166282383) (lf 1116999920441557020) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622761) (lf 9150359772062875484200) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 81372987424776) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 122891) (lf 3162395) (lf 130852890460196) (lf 122891)) (node (lf 1351717) (lf 963877535526600768) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9298113878533520130106) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 6493920523659648335884) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 83418980840616371454885892) (lf 3539273) (lf 15972810832) (lf 83418980840616371454885892)) (node (lf 828759099802157192) (lf 954849992085504030) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490503816) (lf 12013649934) (lf 13490503816) (lf 13490503816)) (node (lf 69826438291503) (lf 693632413309550606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957988797898440714) (lf 3187075) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97318524493969) (lf 6420223628153316507676) (lf 97318524493969) (lf 97318524493969)) (node (lf 1761367) (lf 16576544836) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 9445525680646158417940) (lf 974935) (lf 974935)))) (node (node (node (lf 4630814725) (lf 141304358969569) (lf 8117360113933724549152) (lf 4630814725)) (node (lf 1318945) (lf 878307491728326696) (lf 1318945) (lf 1318945)) (node (lf 1532059) (lf 9298194933431208296488) (lf 1532059) (lf 1532059)) (node (lf 9298154428528259072156) (lf 7305649318299359805448) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9961593097067773902854) (lf 3227941) (lf 999895880608383024) (lf 9961593097067773902854)) (node (lf 125906229469349) (lf 1144024269602144328) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575585) (lf 9372081006510169096264) (lf 12953575585) (lf 12953575585)) (node (lf 6778560549) (lf 6493974566855176880140) (lf 6778560549) (lf 6778560549))) (node (node (lf 1677910035) (lf 3359063) (lf 1677910035) (lf 1677910035)) (node (lf 1450157) (lf 1026915282704957484) (lf 1450157) (lf 1450157)) (node (lf 14832738445) (lf 1071955127537877012) (lf 14832738445) (lf 14832738445)) (node (lf 1056817) (lf 8191147080333092323342) (lf 1056817) (lf 1056817))) (node (node (lf 51129237069845) (lf 107212853870620) (lf 51129237069845) (lf 51129237069845)) (node (lf 1532083) (lf 9297933718055750565916) (lf 1532083) (lf 1532083)) (node (lf 14430150809) (lf 135804450734160) (lf 14430150809) (lf 14430150809)) (node (lf 8389615723) (lf 120956211920916) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 1153009474127659040) (lf 9597689991)) (node (lf 88521357631633) (lf 1116999921515298860) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953493677) (lf 8265096202707324796972) (lf 12953493677) (lf 12953493677)) (node (lf 140202699612319) (lf 9127362568) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 97317584773263) (lf 3522869) (lf 120952453726276) (lf 97317584773263)) (node (lf 11342766215) (lf 1117015865977405536) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 1112497968739041288) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 76971183210508) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 18143619768329) (lf 3342687) (lf 18143619768329) (lf 18143619768329)) (node (lf 11142328850567662002214) (lf 1144024266179592264) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040845519) (lf 1112511164489383968) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 8781641049076476379150) (lf 2023651) (lf 2023651))) (node (node (lf 14832345243) (lf 136352529252472) (lf 14832345243) (lf 14832345243)) (node (lf 516153) (lf 9298113862040845713436) (lf 516153) (lf 516153)) (node (lf 16711753881) (lf 14899634270) (lf 16711753881) (lf 16711753881)) (node (lf 14020102025499227619420) (lf 8117306067439661121562) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 155655) (lf 140203773386943) (lf 108861986488346) (lf 155655)) (node (lf 34636696870927) (lf 878294296783290396) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515577) (lf 8412490003615593103390) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 6493893499862860808200) (lf 14967070931) (lf 14967070931))) (node (node (lf 110511187370117) (lf 3260687) (lf 11006410788) (lf 110511187370117)) (node (lf 8265006124671624741008) (lf 1116999922052169780) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523358271) (lf 9372080991117006307372) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695200) (lf 9445732839631948070920) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 122059079008326) (lf 7748434236364146507923)) (node (lf 97318121824421) (lf 900805697045331996) (lf 97318121824421) (lf 97318121824421)) (node (lf 7896134315035445444742) (lf 891811141905858572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1024045) (lf 9445732841830971326476) (lf 1024045) (lf 1024045))) (node (node (lf 10268876937) (lf 3391859) (lf 10268876937) (lf 10268876937)) (node (lf 3288719405) (lf 9150395792063801491480) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509879364) (lf 135801497747504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114389) (lf 9445453623052120358932) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597603) (lf 70926889590881) (lf 9445804907121590779930) (lf 1597603)) (node (lf 122606218076311) (lf 878300893987373086) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953526425) (lf 9297942731852075089960) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 693629113969360904) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 1206988890263601156) (lf 3326235) (lf 96762392510512) (lf 1206988890263601156)) (node (lf 55528357437477) (lf 1116999922857476160) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 8412616123096857378880) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 81373255860236) (lf 7181492323) (lf 7181492323))) (node (node (lf 117110136283283) (lf 3260747) (lf 8781650099156684619868) (lf 117110136283283)) (node (lf 15772115117) (lf 1116979578671136798) (lf 15772115117) (lf 15772115117)) (node (lf 12175328519692063621130) (lf 806232304161914900) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712696983758) (lf 87970459942926) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751733905) (lf 9150341751067296202780) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104419007622332438) (lf 1466436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023639) (lf 1071938082557165588) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10000375941) (lf 141304224751809) (lf 87966299488288) (lf 10000375941)) (node (lf 35736342749209) (lf 1116999921246863400) (lf 35736342749209) (lf 35736342749209)) (node (lf 16845889723) (lf 7822203208151649861676) (lf 16845889723) (lf 16845889723)) (node (lf 53332690034719) (lf 8781388844198808289288) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 87420906365063) (lf 3424553) (lf 120958090969136) (lf 87420906365063)) (node (lf 6641602578041397330052) (lf 1035944475614822484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953526449) (lf 9298276022413756923988) (lf 12953526449) (lf 12953526449)) (node (lf 134155788370084) (lf 87970325725196) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10268893331) (lf 3490135) (lf 10268893331) (lf 10268893331)) (node (lf 1417357) (lf 900822189719748666) (lf 1417357) (lf 1417357)) (node (lf 6376005711) (lf 98416626008090) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 9530015758) (lf 958547) (lf 958547))) (node (node (lf 51129505521677) (lf 107213927612460) (lf 51129505521677) (lf 51129505521677)) (node (lf 11363716797751741530148) (lf 7895990175650529263644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711868617) (lf 974928) (lf 16711868617) (lf 16711868617)) (node (lf 8523833403) (lf 8781650059574266019860) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 9445723845626832846880) (lf 10134610055)) (node (lf 123705863954585) (lf 878307492130979886) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980123821) (lf 9298113870836938735660) (lf 16980123821) (lf 16980123821)) (node (lf 9371954918371161194654) (lf 8117459179931387346952) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 97317584773257) (lf 3473719) (lf 140746078945348) (lf 97317584773257)) (node (lf 11745419399) (lf 1117018065000661092) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 999897532694511624) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 891789697402585100) (lf 1925227) (lf 1925227))) (node (node (lf 31338296188937) (lf 3514795) (lf 31338296188937) (lf 31338296188937)) (node (lf 11879702671) (lf 1008923973939626070) (lf 11879702671) (lf 11879702671)) (node (lf 1513262256791076936) (lf 98417297096740) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 140747018862606) (lf 1859795) (lf 1859795))) (node (node (lf 10805813389) (lf 878288798956634136) (lf 10805813389) (lf 10805813389)) (node (lf 93696104730989123072213014) (lf 8412724189696705167388) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 15973376110) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224719069) (lf 9445471640749164757018) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 286739) (lf 9445881518900173848766) (lf 999883785980477466) (lf 286739)) (node (lf 86441664369572614550798358) (lf 878307490923020316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639541) (lf 9371846796239801221150) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 8190993954647226564616) (lf 16846119067) (lf 16846119067))) (node (node (lf 110512261243017) (lf 3227925) (lf 990882084149657636) (lf 110512261243017)) (node (lf 6644080675) (lf 900827140340645946) (lf 6644080675) (lf 6644080675)) (node (lf 4228243487) (lf 9298194936729743179822) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212065) (lf 6051171644292049518604) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 29139004497941) (lf 3162439) (lf 140750776959046) (lf 29139004497941)) (node (lf 97318121808009) (lf 1026906486611935260) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 999897532962947084) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 666610814739972110) (lf 7449960551) (lf 7449960551))) (node (node (lf 12416458905) (lf 3252619) (lf 12416458905) (lf 12416458905)) (node (lf 35737416605737) (lf 9298185917435860516888) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 990888683031461936) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 90169885884436) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1409359877) (lf 70926889394241) (lf 738678305187987488) (lf 1409359877)) (node (lf 122606218043535) (lf 954870333990141982) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622809) (lf 8412616109902717845544) (lf 16711622809) (lf 16711622809)) (node (lf 123709890863261) (lf 8781343808202534502408) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 95118293082253) (lf 3522847) (lf 1071953475719954480) (lf 95118293082253)) (node (lf 88255274378863047984037892) (lf 963880284506996808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862469153) (lf 9371900862525073948744) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369789603) (lf 6493947545257412608012) (lf 15369789603) (lf 15369789603))) (node (node (lf 117110136283269) (lf 3244369) (lf 9445804943405474496604) (lf 117110136283269)) (node (lf 128655344107682) (lf 963862688898400296) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925325) (lf 891811142442729492) (lf 1925325) (lf 1925325)) (node (lf 1144045712428351662) (lf 738668409583337486) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 981886983952629915) (lf 3359103) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864788446912544912) (lf 6862963500321660567580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038151) (lf 140749501890628) (lf 14967038151) (lf 14967038151)) (node (lf 1693419988264583224) (lf 8781541973183208931348) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1105927) (lf 1157564759124410560) (lf 1153009474127560736) (lf 1105927)) (node (lf 53328528777241) (lf 878300894926897196) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953542813) (lf 7822257251347178405932) (lf 12953542813) (lf 12953542813)) (node (lf 52232909938719) (lf 8117360100739585015816) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 927837190414786694) (lf 3440943) (lf 8781650074967428808752) (lf 927837190414786694)) (node (lf 8412526040113556504708) (lf 1008923977362178134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559281) (lf 9298276032309361573990) (lf 17248559281) (lf 17248559281)) (node (lf 61029808365639) (lf 8117306059743079727116) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10671546515) (lf 3195229) (lf 10671546515) (lf 10671546515)) (node (lf 11611185293) (lf 1116994971833925690) (lf 11611185293) (lf 11611185293)) (node (lf 7449731143) (lf 990890334647713818) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 8191246159524894654478) (lf 1007667) (lf 1007667))) (node (node (lf 88521223397517) (lf 107215269789760) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622741) (lf 9371729701549977747484) (lf 12416622741) (lf 12416622741)) (node (lf 16711950549) (lf 140749501890640) (lf 16711950549) (lf 16711950549)) (node (lf 16980598971) (lf 9445804903823055896596) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 140748226822176) (lf 13356032135)) (node (lf 88521223381137) (lf 1026927929101942830) (lf 88521223381137) (lf 88521223381137)) (node (lf 16980025501) (lf 9150548925446248644652) (lf 16980025501) (lf 16980025501)) (node (lf 1843297) (lf 9445624753240890982408) (lf 1843297) (lf 1843297))) (node (node (lf 792721505079378060) (lf 3391803) (lf 14898937924) (lf 792721505079378060)) (node (lf 1384489) (lf 1135033563021803622) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 1112519958971924488) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943843) (lf 8781541968785162420236) (lf 16040943843) (lf 16040943843))) (node (node (lf 10330428900450345598984) (lf 3408231) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015240155279) (lf 1144031962760986710) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 98417297195044) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 8117261028144852451348) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572181645) (lf 878304192119652376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515671) (lf 9371972895929856196636) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 1153052358504087662) (lf 6376104027) (lf 6376104027)) (node (lf 1153060609606975708) (lf 8117360110635189665818) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1204357) (lf 8658083965) (lf 8191345245313766752282) (lf 1204357)) (node (lf 105014166282395) (lf 1008892084880637963) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825541145) (lf 9372080983420424912926) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 6493920521460625080328) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 7379454317793297612932) (lf 3408153) (lf 1153011673150914596) (lf 7379454317793297612932)) (node (lf 15235063971) (lf 1116999922454822970) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 9371846808334429126708) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 78074720927756) (lf 17248821469) (lf 17248821469))) (node (node (lf 83417800140907063963435012) (lf 3408201) (lf 1153042459476590672) (lf 83417800140907063963435012)) (node (lf 828759099802173604) (lf 756691608480841758) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120437257) (lf 1153057303689166860) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 8781316789903305113614) (lf 7449927727) (lf 7449927727))) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318524526761) (lf 8412426952121298173980) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832803989) (lf 108863664209988) (lf 14832803989) (lf 14832803989)) (node (lf 9298276040562678857908) (lf 8117360107336654782484) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2483134469) (lf 8657838145) (lf 8781388857392947822624) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 1135014319085289502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11585104751532957909018) (lf 9150539916047970631720) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811344076) (lf 720650712538939400) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 918828892453732493) (lf 3326241) (lf 108863462883376) (lf 918828892453732493)) (node (lf 125905424130211) (lf 1117002671837872200) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806492703664705503264) (lf 9150611991234194735176) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069))) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 140753461313646) (lf 7822230218758660702340)) (node (lf 3288703013) (lf 900814493138354220) (lf 3288703013) (lf 3288703013)) (node (lf 1794243) (lf 135799618797588) (lf 1794243) (lf 1794243)) (node (lf 909361) (lf 792711604306575374) (lf 909361) (lf 909361))) (node (node (lf 18143888236565) (lf 3473791) (lf 18143888236565) (lf 18143888236565)) (node (lf 483379) (lf 8264916049926136627228) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 13289021510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 9932767252) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 4764803079) (lf 1157563659344150720) (lf 990879885126402080) (lf 4764803079)) (node (lf 10625756950164884652056) (lf 954870334929666092) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980074677) (lf 9297996777246626889772) (lf 16980074677) (lf 16980074677)) (node (lf 105785658228184424664121374) (lf 891787497708224520) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 88520417992845) (lf 3391797) (lf 999907975236206660) (lf 88520417992845)) (node (lf 6912548903) (lf 1135024766928781398) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 806225706286743560) (lf 141300197695649) (lf 141300197695649)) (node (lf 13208400242012120989734) (lf 792710504794947596) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 14429642887) (lf 3162463) (lf 14429642887) (lf 14429642887)) (node (lf 61026184060943) (lf 963880281084444744) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 1071955127940530202) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 9530114062) (lf 2056437) (lf 2056437))) (node (node (lf 10537361557) (lf 123154966773771) (lf 10537361557) (lf 10537361557)) (node (lf 16443154597) (lf 9371846795140289593372) (lf 16443154597) (lf 16443154597)) (node (lf 16711852185) (lf 14765416540) (lf 16711852185) (lf 16711852185)) (node (lf 9372081034554964132026) (lf 8117288053041151606810) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 9740205143286557491204) (lf 3195149) (lf 792723699739787300) (lf 9740205143286557491204)) (node (lf 106113677861009) (lf 1144021519413788718) (lf 106113677861009) (lf 106113677861009)) (node (lf 1135012671697354908) (lf 9298167914032467279916) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 70925010329681) (lf 1071931485487497224) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1812111379) (lf 3375425) (lf 1153052355081388100) (lf 1812111379)) (node (lf 31338833158153) (lf 1144052856904466556) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 1112470481216372748) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056427) (lf 1071933684510752780) (lf 2056427) (lf 2056427))) (node (node (lf 10268893333) (lf 3244397) (lf 10268893333) (lf 10268893333)) (node (lf 12819226767) (lf 1144037460319125600) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 1112510065246175268) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 6051252713483388846100) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 963877532842246168) (lf 1302559) (lf 1302559)) (node (lf 1466519) (lf 9372062967922403770396) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 5682227753418909384712) (lf 6376087579) (lf 6376087579)) (node (lf 115457138711704186634616894) (lf 891797393312874522) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 90117) (lf 141304358887647) (lf 1071941381092048922) (lf 90117)) (node (lf 52229017165839) (lf 1135014318682636312) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023591) (lf 7822194193255813709854) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 8117197971152999383048) (lf 14832853203) (lf 14832853203))) (node (node (lf 84122371432581) (lf 3162383) (lf 90165322743844) (lf 84122371432581)) (node (lf 8264866511433774596240) (lf 1008913530995081268) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592315) (lf 9298194935630231552044) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 9445723832432693313544) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 14161191059) (lf 3547567) (lf 1153030364848586822) (lf 14161191059)) (node (lf 10920724715757726105608) (lf 774704907478728732) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821735768159698950) (lf 1112479277309526028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475885) (lf 9445723834631716569100) (lf 7181475885) (lf 7181475885))) (node (node (lf 101715631349909) (lf 3457393) (lf 101715631349909) (lf 101715631349909)) (node (lf 8781505959783715618958) (lf 7379400274593406222360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045637) (lf 16577232932) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 8191075026037589147668) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597575) (lf 8658083937) (lf 8781650062872800903194) (lf 1597575)) (node (lf 122606352326799) (lf 1135014318951071772) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416622745) (lf 9297933724652820332584) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 8781316786604770230280) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 221195) (lf 3195163) (lf 140748495257636) (lf 221195)) (node (lf 29139809902627) (lf 1008913531800387648) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325179) (lf 9298194943326812946490) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 666609715228344332) (lf 1859683) (lf 1859683))) (node (node (lf 83418980840616371656237060) (lf 3162443) (lf 17180917840) (lf 83418980840616371656237060)) (node (lf 11745468579) (lf 963857191340261406) (lf 11745468579) (lf 11745468579)) (node (lf 745551) (lf 16577052686) (lf 745551) (lf 745551)) (node (lf 110621361574202983892762670) (lf 84671925010446) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590957989897410068490) (lf 3219847) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751783057) (lf 7822176177757792567324) (lf 106114751783057) (lf 106114751783057)) (node (lf 52232641470535) (lf 120958292295748) (lf 52232641470535) (lf 52232641470535)) (node (lf 2040055) (lf 81369229721620) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9463472261) (lf 141304358969537) (lf 8191147090228696973344) (lf 9463472261)) (node (lf 18144022470681) (lf 900827139132686376) (lf 18144022470681) (lf 18144022470681)) (node (lf 2056379) (lf 9298275998224501112872) (lf 2056379) (lf 2056379)) (node (lf 9298167940976408625308) (lf 738665111048454152) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 9961593105863866925062) (lf 3309861) (lf 11811815472) (lf 9961593105863866925062)) (node (lf 125905424130181) (lf 963886881576763476) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559295) (lf 8412724220483030745172) (lf 17248559295) (lf 17248559295)) (node (lf 16376439010) (lf 720652910756888588) (lf 16376439010) (lf 16376439010))) (node (node (lf 2080579607) (lf 3408215) (lf 2080579607) (lf 2080579607)) (node (lf 11879686285) (lf 1116987275252531244) (lf 11879686285) (lf 11879686285)) (node (lf 14765629580) (lf 1153019920830693396) (lf 14765629580) (lf 14765629580)) (node (lf 663601) (lf 96766553096206) (lf 663601) (lf 663601))) (node (node (lf 51129237069837) (lf 86871082819614) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466531) (lf 9371720694350722990108) (lf 1466531) (lf 1466531)) (node (lf 15101255881) (lf 135804584968272) (lf 15101255881) (lf 15101255881)) (node (lf 8389615707) (lf 8781641052375011262484) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 8191345248612301635616) (lf 10134560903)) (node (lf 106113677910173) (lf 1135014320024813612) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953493661) (lf 8412670155297269645356) (lf 12953493661) (lf 12953493661)) (node (lf 140202699579551) (lf 1071931485487398920) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 88520417976457) (lf 3359031) (lf 122052099571780) (lf 88520417976457)) (node (lf 15503532199) (lf 1135030264486920288) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 98415418146824) (lf 581699) (lf 581699)) (node (lf 1108012517094375590) (lf 990868890010025996) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 18143619751945) (lf 3408225) (lf 18143619751945) (lf 18143619751945)) (node (lf 91277957943850287122137102) (lf 1008922874427998292) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972559) (lf 12013797408) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 122055320911886) (lf 2023635) (lf 2023635))) (node (node (lf 88521223348365) (lf 138551552508028) (lf 88521223348365) (lf 88521223348365)) (node (lf 466967) (lf 8265105201110486532124) (lf 466967) (lf 466967)) (node (lf 1117015867253227720) (lf 16577708126) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304224768221) (lf 8191093043734633545754) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 286727) (lf 9445881521099734106334) (lf 8781541976481743814682) (lf 286727)) (node (lf 52228882915343) (lf 878297595318222876) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543157) (lf 9150359766565317345310) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 639585918440816648) (lf 16846151899) (lf 16846151899))) (node (node (lf 92919001391241) (lf 3293455) (lf 891802891542118436) (lf 92919001391241)) (node (lf 8265006124671490523280) (lf 1135014320561684532) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4228341807) (lf 9297996778346138517550) (lf 4228341807) (lf 4228341807)) (node (lf 12987084341976450596896) (lf 130851011411976) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 1220629) (lf 3260741) (lf 8781650087062056714310) (lf 1220629)) (node (lf 92919941079177) (lf 954848892573876252) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 98415686582284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389435437) (lf 130851279847436) (lf 8389435437) (lf 8389435437))) (node (node (lf 12416393365) (lf 3424627) (lf 12416393365) (lf 12416393365)) (node (lf 35737416622121) (lf 8265042148516679974936) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 96762392371248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114357) (lf 6493992585651732906004) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 873787397950718084) (lf 70926889590849) (lf 6493992592248802672672) (lf 873787397950718084)) (node (lf 105014032031887) (lf 878304192522305566) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711688377) (lf 7084360464600666636328) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 7305604282303086018568) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 1206988891270258698) (lf 3522845) (lf 990888681219326000) (lf 1206988891270258698)) (node (lf 55528894308389) (lf 1135014321366990912) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 9371846814931498893376) (lf 1581121) (lf 1581121)) (node (lf 106993846205060452603936802) (lf 9445399575458545303564) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 99516071190661) (lf 3342667) (lf 9445732885811436437596) (lf 99516071190661)) (node (lf 102266259734690) (lf 1134993977180651550) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695949) (lf 1112477078823108628) (lf 1695949) (lf 1695949)) (node (lf 1144045712696983726) (lf 9445453619753585475598) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (node (lf 7084346957107568115856) (lf 9297915703657241051164) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248573974) (lf 2023492) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 891794095449096212) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 141304224555201) (lf 990879885126303776) (lf 11074117765)) (node (lf 53328528793625) (lf 1135014319756378152) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845856923) (lf 8264925065921484406828) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701911) (lf 792708305771692040) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 96217938927759) (lf 3457321) (lf 8781641067768174051376) (lf 96217938927759)) (node (lf 8412526040113757855906) (lf 1117009268907638868) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526433) (lf 9372081013107238862932) (lf 12953526433) (lf 12953526433)) (node (lf 134155788370084) (lf 9445453618654073847820) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10671562903) (lf 3539287) (lf 10671562903) (lf 10671562903)) (node (lf 11879686309) (lf 963872584503050298) (lf 11879686309) (lf 11879686309)) (node (lf 7449747535) (lf 891811142845382682) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 1071934784022282254) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 107214061830190) (lf 51129237020685) (lf 51129237020685)) (node (lf 11363716797751741530132) (lf 8486285986010308657180) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430052505) (lf 2023504) (lf 14430052505) (lf 14430052505)) (node (lf 8255266875) (lf 9445732846229017837588) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 122056528871456) (lf 11208351879)) (node (lf 106113677910161) (lf 900827139535339566) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980123805) (lf 9371900847131911159852) (lf 16980123805) (lf 16980123805)) (node (lf 9371954918371161129118) (lf 8191246156226359771144) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 6493974569610265067656) (lf 3506487) (lf 14764703812) (lf 6493974569610265067656)) (node (lf 15503581351) (lf 1135032463510175844) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 12013600776) (lf 1859779) (lf 1859779)) (node (lf 909419) (lf 8117459182130410602508) (lf 909419) (lf 909419))) (node (node (lf 10330320810210796666888) (lf 3539297) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040468655) (lf 1026938372449140822) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 135800692441124) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 5903651739295679725588) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682637) (lf 878294296514854936) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515699) (lf 9298167905236374257692) (lf 1515699) (lf 1515699)) (node (lf 1117015867253129368) (lf 15972884590) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249050869) (lf 792718201376342042) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 10335420442) (lf 548883)) (node (lf 86441664369572614550765582) (lf 900827138327379996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362543145) (lf 9298113863140357341214) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 78074452492296) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 3277077) (lf 999889283538616356) (lf 6198790635083801870468)) (node (lf 10699552943005363372067) (lf 954870335869190202) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341871) (lf 9298276001523035996206) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 6493893502061884063756) (lf 17248821471) (lf 17248821471))) (node (node (lf 46731190542357) (lf 3211591) (lf 999920069864292432) (lf 46731190542357)) (node (lf 101716168319113) (lf 1035913685866692636) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 12013633548) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735147) (lf 666610815545278478) (lf 8523735147) (lf 8523735147))) (node (node (lf 12416393353) (lf 3375481) (lf 12416393353) (lf 12416393353)) (node (lf 3288703017) (lf 6346391615862070296604) (lf 3288703017) (lf 3288703017)) (node (lf 14295916693) (lf 1112510066051481648) (lf 14295916693) (lf 14295916693)) (node (lf 16443547861) (lf 792714902841458708) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 8658034785) (lf 8117306070738196004896) (lf 2483101701)) (node (lf 122608365592719) (lf 963877533244899358) (lf 122608365592719) (lf 122608365592719)) (node (lf 1531963) (lf 9371846801737359360040) (lf 1531963) (lf 1531963)) (node (lf 139103053717709) (lf 6051252706886319079432) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 774704907479523460) (lf 3178785) (lf 891809488611885104) (lf 774704907479523460)) (node (lf 88255274414894044026257412) (lf 1008916280780783688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238511067168) (lf 9371909869724328706120) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15772475619) (lf 693631312992616460) (lf 15772475619) (lf 15772475619))) (node (node (lf 6641530511650192507012) (lf 3260753) (lf 130856782774366) (lf 6641530511650192507012)) (node (lf 128655344124066) (lf 1008898685172187176) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695939) (lf 81369229582356) (lf 1695939) (lf 1695939)) (node (lf 9372022478413690945710) (lf 8117306060842591354894) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983818403986) (lf 3383707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864788446912512144) (lf 7379472334386467536924) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14967038103) (lf 108863664291910) (lf 14967038103) (lf 14967038103)) (node (lf 1693423836756623416) (lf 9445624759837960749076) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1006706695) (lf 9482770506747171569856) (lf 891800692518862880) (lf 1006706695)) (node (lf 53330676293661) (lf 864785690951942188) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980123835) (lf 7896044227642150830124) (lf 16980123835) (lf 16980123835)) (node (lf 69825364418591) (lf 8191147077034557440008) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 927837191354318991) (lf 3457327) (lf 130853695766576) (lf 927837191354318991)) (node (lf 8412526040113757855876) (lf 1026938375871692886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248559265) (lf 9372081023002843512934) (lf 17248559265) (lf 17248559265)) (node (lf 61029808136231) (lf 8191093036038052151308) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14429642899) (lf 3244381) (lf 14429642899) (lf 14429642899)) (node (lf 1433647) (lf 1135009370343440442) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 1112511164086730778) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 108861181181966) (lf 811091) (lf 811091))) (node (node (lf 10805813403) (lf 109964250185800) (lf 10805813403) (lf 10805813403)) (node (lf 101716973625493) (lf 9297996768450533867548) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239449) (lf 140754065293392) (lf 15101239449) (lf 15101239449)) (node (lf 17114816747) (lf 6051252716781923729434) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122313) (lf 3260681) (lf 9445804910420125663264) (lf 1122313)) (node (lf 106113677893777) (lf 1035935128356700206) (lf 106113677893777) (lf 106113677893777)) (node (lf 16979959965) (lf 9298122878036193493036) (lf 16979959965) (lf 16979959965)) (node (lf 53332690051153) (lf 990866690986868744) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 792721505079378056) (lf 3440955) (lf 1071978764487606340) (lf 792721505079378056)) (node (lf 22542605918217) (lf 1144040762276560998) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 1153019920025387016) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846282987) (lf 990868890010124300) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330428900450345582600) (lf 3424615) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131403519221903) (lf 1026943870007279712) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 90167940087844) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 84672327663636) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345237) (lf 878307490654584856) (lf 14832345237) (lf 14832345237)) (node (lf 2023609) (lf 9150620974244193681436) (lf 2023609) (lf 2023609)) (node (lf 6241869907) (lf 1153057310265835630) (lf 6241869907) (lf 6241869907)) (node (lf 2089087) (lf 8191147086930162090010) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 70927023841377) (lf 120956614574106) (lf 1335429)) (node (lf 122606352326811) (lf 1008892084880957468) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639529) (lf 6862963506918730334248) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 666607516205088776) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 7379454317793767399558) (lf 3424537) (lf 120957285662756) (lf 7379454317793767399558)) (node (lf 1368227) (lf 1135014320964337722) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 8265105214304626065460) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 9445372553860781031436) (lf 15101304993) (lf 15101304993))) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 14898937936) (lf 83418980732527781374738436)) (node (lf 792726454291169416) (lf 774706006990356510) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1477224663142154248) (lf 135799216046094) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8523735087) (lf 9445399576558056931342) (lf 8523735087) (lf 8523735087))) (node (node (lf 85231410240267290920763402) (lf 3473785) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751783085) (lf 9297870667660967264284) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416725) (lf 5369266227) (lf 16443416725) (lf 16443416725)) (node (lf 991351) (lf 8191147083631627206676) (lf 991351) (lf 991351)))) (node (node (node (lf 4630618117) (lf 141304359002361) (lf 792721499911225376) (lf 4630618117)) (node (lf 8191210140627843104910) (lf 878296496611885096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1414197357163462682) (lf 9298113868637915480104) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 8265136760400524181660) (lf 87970057289736) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 918828892453707908) (lf 3391779) (lf 8781541988576371720240) (lf 918828892453707908)) (node (lf 125906229436579) (lf 1135017070347386952) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268019740704) (lf 9298185943824139583560) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778806341) (lf 8781343810401557757964) (lf 6778806341) (lf 6778806341))) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288702989) (lf 954857688666898476) (lf 3288702989) (lf 3288702989)) (node (lf 1925315) (lf 990890334245060628) (lf 1925315) (lf 1925315)) (node (lf 8657952817) (lf 7305703364793423233038) (lf 8657952817) (lf 8657952817))) (node (node (lf 18143888236557) (lf 3506559) (lf 18143888236557) (lf 18143888236557)) (node (lf 417827) (lf 8412490002516081475612) (lf 417827) (lf 417827)) (node (lf 15101255893) (lf 16577511494) (lf 15101255893) (lf 15101255893)) (node (lf 1153058410315284664) (lf 1071938082557263892) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1543626759) (lf 3162371) (lf 999887084515360800) (lf 1543626759)) (node (lf 10625756967207516225564) (lf 1008913530458210348) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12550774941) (lf 9371783753541599313964) (lf 12550774941) (lf 12550774941)) (node (lf 105785658228184424395685918) (lf 74772159954952) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 97316511015053) (lf 3424565) (lf 13288128580) (lf 97316511015053)) (node (lf 6912598055) (lf 1144031966183538774) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 806229004821676040) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 7305703363693911605260) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7895918115861830975622) (lf 3211615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 61026049777679) (lf 1008916277358231624) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972615) (lf 98417028759584) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 1071934784022380558) (lf 2007267) (lf 2007267))) (node (node (lf 121506572230805) (lf 123158389719136) (lf 121506572230805) (lf 121506572230805)) (node (lf 16443154581) (lf 8265096193911231774748) (lf 16443154581) (lf 16443154581)) (node (lf 16711950537) (lf 16577691740) (lf 16711950537) (lf 16711950537)) (node (lf 2072701) (lf 87971265249306) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152082650513412) (lf 3244301) (lf 8117360116132747804708) (lf 9740205152082650513412)) (node (lf 123705863905425) (lf 878304193998700596) (lf 123705863905425) (lf 123705863905425)) (node (lf 1135012671697289372) (lf 9371954890327439704108) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 53332689952801) (lf 1152996279988125704) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1812127763) (lf 3408193) (lf 990900775847329862) (lf 1812127763)) (node (lf 31339370061833) (lf 711652313672171544) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821735768226848834) (lf 806229005090111500) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876645) (lf 1152998479011381260) (lf 876645) (lf 876645))) (node (node (lf 88520954929289) (lf 3309933) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040583343) (lf 1117018061578109028) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 999897534573559844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 6493974571253223391252) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022454287) (lf 1008913529116033048) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564839) (lf 9372080982320913285148) (lf 1564839) (lf 1564839)) (node (lf 6107586587) (lf 5903588682303826657288) (lf 6107586587) (lf 6107586587)) (node (lf 115457138711701987074490430) (lf 84667764604954) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 1153006175592677402) (lf 155653)) (node (lf 52231030448159) (lf 1144021517937393688) (lf 52231030448159) (lf 52231030448159)) (node (lf 2023575) (lf 7895981169550786134046) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 76974940848136) (lf 16846135515) (lf 16846135515))) (node (node (lf 110510650499205) (lf 3211535) (lf 990882084149559332) (lf 110510650499205)) (node (lf 8265006124671624773784) (lf 1026927929504596020) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 9298276000423524368428) (lf 4362592303) (lf 4362592303)) (node (lf 70925010214945) (lf 122054918258696) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 10403111059) (lf 3178821) (lf 120959567364166) (lf 10403111059)) (node (lf 10920724719606218145800) (lf 783712106733486108) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127008023060679) (lf 98415686483980) (lf 127008023060679) (lf 127008023060679)) (node (lf 1024101) (lf 122055186694156) (lf 1024101) (lf 1024101))) (node (node (lf 10805780629) (lf 3482023) (lf 10805780629) (lf 10805780629)) (node (lf 1450033) (lf 7379409281792660979736) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 1071955128611618852) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 87970862596116) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1335443) (lf 8658083905) (lf 130852219371546) (lf 1335443)) (node (lf 122608365609119) (lf 1144021518205829148) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622837) (lf 9371720700947792756776) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 9445399573259522048008) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 1155085) (lf 3244315) (lf 9445804912619148918820) (lf 1155085)) (node (lf 55528088969251) (lf 1026927930309902400) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819226783) (lf 9298276008120105762874) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 666609716033650700) (lf 6913040483) (lf 6913040483))) (node (node (lf 99516071190675) (lf 3195211) (lf 1153052355081388112) (lf 99516071190675)) (node (lf 12550791341) (lf 1008893187614048286) (lf 12550791341) (lf 12550791341)) (node (lf 876623) (lf 806229005626982420) (lf 876623) (lf 876623)) (node (lf 140203773485287) (lf 6493974567954688507918) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 87421711769747) (lf 3375485) (lf 87421711769747) (lf 87421711769747)) (node (lf 97318390276241) (lf 8264898035527627112476) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 122057803939908) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089207) (lf 990873288056537108) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10000343173) (lf 141304358772929) (lf 96767761055776) (lf 10000343173)) (node (lf 35736342749213) (lf 954870334661230632) (lf 35736342749213) (lf 35736342749213)) (node (lf 16845856923) (lf 9372062974519473537064) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 8117306057544056471560) (lf 1826911) (lf 1826911))) (node (node (lf 9961593105864873598986) (lf 3375401) (lf 1071953475720052784) (lf 9961593105864873598986)) (node (lf 125906229502117) (lf 1008922877850550356) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 9298185950421209350228) (lf 106115691323553) (lf 106115691323553)) (node (lf 134155788370084) (lf 720652911562194956) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5838675991) (lf 3424599) (lf 5838675991) (lf 5838675991)) (node (lf 1417381) (lf 1135001673762045996) (lf 1417381) (lf 1417381)) (node (lf 1695823) (lf 1153057304226037780) (lf 1695823) (lf 1695823)) (node (lf 8657707057) (lf 8781442890692871716878) (lf 8657707057) (lf 8657707057))) (node (node (lf 18143888187405) (lf 107212988088350) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466515) (lf 6862972507520915324956) (lf 1466515) (lf 1466515)) (node (lf 16711950551) (lf 655411) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 9445723839029763080212) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 120957017227296) (lf 11208302727)) (node (lf 88521357598865) (lf 878300895061114926) (lf 88521357598865) (lf 88521357598865)) (node (lf 16980123829) (lf 8486457131592242069548) (lf 16980123829) (lf 16980123829)) (node (lf 9371954918371161194702) (lf 1152996279988027400) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 97316510998665) (lf 3408183) (lf 655428) (lf 97316510998665)) (node (lf 11745419427) (lf 1144037463741677664) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 135798813491208) (lf 811075) (lf 811075)) (node (lf 1108016365720617126) (lf 9395798028) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 31338296188949) (lf 3440993) (lf 31338296188949) (lf 31338296188949)) (node (lf 11879702695) (lf 1026937272937513044) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 16577200160) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 8781650056275731136526) (lf 2056419) (lf 2056419))) (node (node (lf 10805813397) (lf 139651064135806) (lf 10805813397) (lf 10805813397)) (node (lf 516135) (lf 9298122869240100470812) (lf 516135) (lf 516135)) (node (lf 1008923978503880856) (lf 1153057309192093790) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249050875) (lf 90170288537626) (lf 17249050875) (lf 17249050875))))) (node (node (node (node (lf 548871) (lf 9445881521099734106302) (lf 9445624763136495632410) (lf 548871)) (node (lf 52228882882575) (lf 878300893853155356) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825639465) (lf 9371720695450234617886) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 7305550239107557474312) (lf 14967070875) (lf 14967070875))) (node (node (lf 110511187435657) (lf 3326223) (lf 108862657576996) (lf 110511187435657)) (node (lf 1335331) (lf 1144021519816441908) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 8412616113201252728878) (lf 4228341791) (lf 4228341791)) (node (lf 15101321437) (lf 140746616209416) (lf 15101321437) (lf 15101321437))) (node (node (lf 46730922074131) (lf 3293509) (lf 9445732873716808532038) (lf 46730922074131)) (node (lf 97318121824393) (lf 963856091828633628) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 990890333708189708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441198141484) (lf 140746884644876) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 101715631349897) (lf 3506547) (lf 101715631349897) (lf 101715631349897)) (node (lf 3288719401) (lf 8412616101106624823320) (lf 3288719401) (lf 3288719401)) (node (lf 12544308434414017740820) (lf 96765009854512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 738671708118220820) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1089541) (lf 8658067553) (lf 738678304382681120) (lf 1089541)) (node (lf 122606218076303) (lf 878307491057238046) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 693629114774667272) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 9887652997285959254020) (lf 3408159) (lf 999895880608284720) (lf 9887652997285959254020)) (node (lf 55528894341157) (lf 1144021520621748288) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356162593) (lf 9298185939426093072448) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 5903651734897633214476) (lf 15504023779) (lf 15504023779))) (node (node (lf 117110136316053) (lf 3178833) (lf 130856648556636) (lf 117110136316053)) (node (lf 128654538801314) (lf 1144001176435408926) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679555) (lf 806234503185203220) (lf 1679555) (lf 1679555)) (node (lf 1076488969238724782) (lf 6493992582353198022670) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 837756402579759250) (lf 3506557) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864788446912544936) (lf 9371702679952213475356) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967038163) (lf 130853897093188) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623476) (lf 8117459186528457113620) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 11074183301) (lf 141303956119745) (lf 10737975328) (lf 11074183301)) (node (lf 53330676293663) (lf 1144021519011135528) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953542837) (lf 9150368781461153497132) (lf 12953542837) (lf 12953542837)) (node (lf 53332690001951) (lf 7305703361494888349704) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 783713206245908614) (lf 3506473) (lf 9445723854422925869104) (lf 783713206245908614)) (node (lf 8412490009117514285188) (lf 1135023667417153620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 9298185957018279116896) (lf 17248559289) (lf 17248559289)) (node (lf 16376438948) (lf 7305649320498383061004) (lf 16376438948) (lf 16376438948))) (node (node (lf 10268893319) (lf 3359067) (lf 10268893319) (lf 10268893319)) (node (lf 97318390243469) (lf 1008908580776837178) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 98416626106394) (lf 5436465167) (lf 5436465167)) (node (lf 1007715) (lf 1152999578522910734) (lf 1007715) (lf 1007715))) (node (node (lf 10478164982626875818004) (lf 107214464483380) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 93091568007182266614972436) (lf 9150368772665060474908) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868569) (lf 130853897093200) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 130851816718356) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355835527) (lf 3178761) (lf 8781650066171335786528) (lf 13355835527)) (node (lf 123705863954577) (lf 954870335063883822) (lf 123705863954577) (lf 123705863954577)) (node (lf 12148121757) (lf 8265105209906579554348) (lf 12148121757) (lf 12148121757)) (node (lf 9371954918370892693662) (lf 108860778528776) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 720655664502898824) (lf 3522871) (lf 1071977664975962180) (lf 720655664502898824)) (node (lf 15503515783) (lf 1144039662764933220) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 16577003528) (lf 55531042054213) (lf 55531042054213)) (node (lf 876643) (lf 8191246158425383026700) (lf 876643) (lf 876643))) (node (node (lf 10330428900450345598996) (lf 3342691) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524477583) (lf 1117010364996714582) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 891811143516471332) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 693635711039127572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378013) (lf 878296495538143256) (lf 14832378013) (lf 14832378013)) (node (lf 1564857) (lf 9371954881531346681884) (lf 1564857) (lf 1564857)) (node (lf 1117015867118911640) (lf 17181335680) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249050845) (lf 7305703371390492999706) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105473) (lf 1071941381092147226) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 954870333855924252) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543129) (lf 8412724190796216795166) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 8781289765007005958152) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 7379382255801213173892) (lf 3326229) (lf 11006509092) (lf 7379382255801213173892)) (node (lf 11208532131) (lf 1008913531397734458) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9372080992216517935150) (lf 8523341855) (lf 8523341855)) (node (lf 15101321377) (lf 8117206980551277395980) (lf 15101321377) (lf 15101321377))) (node (node (lf 46732801155093) (lf 3227975) (lf 14764703824) (lf 46732801155093)) (node (lf 101716705222793) (lf 1116978479159509020) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 16577036300) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 8191020979543525720078) (lf 7449960495) (lf 7449960495))) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362477613) (lf 7895918118056491204636) (lf 4362477613) (lf 4362477613)) (node (lf 121510330785941) (lf 12013928496) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547829) (lf 7305703368091958116372) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630585349) (lf 8658034753) (lf 8191093047033168429088) (lf 4630585349)) (node (lf 7010483411371519295630) (lf 1026927928028200990) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1414164371814629402) (lf 8265096200508301541416) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 139103053717661) (lf 6493974564656153624584) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 918820095555379332) (lf 3211553) (lf 8117459201921619902512) (lf 918820095555379332)) (node (lf 88255274414894044227608580) (lf 1026930679290298440) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806492703664705568816) (lf 9371954905720602493000) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15504007331) (lf 693631313797922828) (lf 15504007331) (lf 15504007331))) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 140752387571806) (lf 7822122132367603810436)) (node (lf 1417261) (lf 1026913083681701928) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 98416223453204) (lf 1794255) (lf 1794255)) (node (lf 1056879) (lf 90169483231246) (lf 1056879) (lf 1056879))) (node (node (lf 981886983952621714) (lf 3408255) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864788446778294416) (lf 7822194192156302082076) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430036119) (lf 135802974240838) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 990873288056635412) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1543577607) (lf 1157564759124213952) (lf 108862389141536) (lf 1543577607)) (node (lf 53330676293657) (lf 878307491996762156) (lf 53330676293657) (lf 53330676293657)) (node (lf 12550840493) (lf 8412553061706957799468) (lf 12550840493) (lf 12550840493)) (node (lf 105785658228184424664186958) (lf 96766150443016) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 927837191354310790) (lf 3522863) (lf 140749300564016) (lf 927837191354310790)) (node (lf 1368103) (lf 1035945575126450262) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 9372081032898448162936) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 90169349013516) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10671546503) (lf 3277149) (lf 10671546503) (lf 10671546503)) (node (lf 26941189316623) (lf 1116998270368809024) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 12013748250) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 8781541969884674048014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682651) (lf 116561319952468) (lf 121506840682651) (lf 121506840682651)) (node (lf 134702591025301) (lf 8412616103305648078876) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711852233) (lf 999920075568562268) (lf 16711852233) (lf 16711852233)) (node (lf 17114816731) (lf 720660607338283034) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 40134926082057) (lf 3326217) (lf 792723698934480932) (lf 40134926082057)) (node (lf 123705863938193) (lf 1116999921649516590) (lf 123705863938193) (lf 123705863938193)) (node (lf 864793395117523100) (lf 9371909854331165917228) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 70925010329693) (lf 999873890375827464) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 792721505079361672) (lf 3522875) (lf 15972810820) (lf 792721505079361672)) (node (lf 26940786663433) (lf 1135043458626453624) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 1153057303420731400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958123) (lf 999876089399083020) (lf 1958123) (lf 1958123))) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (node (lf 11745419407) (lf 1117015862554853472) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 135800692539428) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 8781343814799604269076) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832345229) (lf 900827138058944536) (lf 14832345229) (lf 14832345229)) (node (lf 1564851) (lf 9298194926834138529820) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 5239505895649074839560) (lf 6241869851) (lf 6241869851)) (node (lf 70927023726687) (lf 96767358402586) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1597573) (lf 8658083961) (lf 8781641055673546145818) (lf 1597573)) (node (lf 88521357582479) (lf 1008913529384468508) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639513) (lf 7822194198753371848744) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 7305577260705321746440) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 7379454317793767399556) (lf 3490073) (lf 8781641061171104284708) (lf 7379454317793767399556)) (node (lf 15235080355) (lf 900827140743299136) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 9298059835337991585850) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 5682263784414951669772) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 83418980840616371656237074) (lf 3457353) (lf 1071978764487606352) (lf 83418980840616371656237074)) (node (lf 828755251310133384) (lf 837756401773658142) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1477224663142137864) (lf 98415820800014) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076833839) (lf 6493947546356924235790) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590831888008332066826) (lf 3506553) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97318524526737) (lf 9371657643955939688476) (lf 97318524526737) (lf 97318524526737)) (node (lf 134705007206549) (lf 12013142084) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 96766955749396) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2483200005) (lf 141304359002337) (lf 7305703374689027883040) (lf 2483200005)) (node (lf 8191210140627843072142) (lf 878300894658461736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564859) (lf 9371900844932887904296) (lf 1564859) (lf 1564859)) (node (lf 9298167940976811344028) (lf 8781370829800298774536) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1171471) (lf 3457315) (lf 9445624775231123537968) (lf 1171471)) (node (lf 99517413531813) (lf 1144024264971190283) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664302850080) (lf 9371972920119112007752) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 6778806309) (lf 9445426597056309575692) (lf 6778806309) (lf 6778806309))) (node (node (lf 7822230220957885309060) (lf 3490133) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3020201997) (lf 963864887921655852) (lf 3020201997) (lf 3020201997)) (node (lf 1925339) (lf 12013699092) (lf 1925339) (lf 1925339)) (node (lf 7449747505) (lf 792711605111881742) (lf 7449747505) (lf 7449747505))) (node (node (lf 51129505521691) (lf 3539327) (lf 51129505521691) (lf 51129505521691)) (node (lf 417811) (lf 8486276978811053899804) (lf 417811) (lf 417811)) (node (lf 14430150857) (lf 1153030368271532102) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 1153002877057892372) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 10738073632) (lf 2617368583)) (node (lf 10625756967207516209176) (lf 1026927928967725100) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16980074669) (lf 9298059827641410191404) (lf 16980074669) (lf 16980074669)) (node (lf 140202833862871) (lf 990866690986770440) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 88520417992841) (lf 3473717) (lf 1071965570347876420) (lf 88520417992841)) (node (lf 11342766243) (lf 1026943873429831776) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 98415418048520) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 8117360102938608271372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (node (lf 61027123585039) (lf 1026930675867746376) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714439) (lf 135800424103968) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 1152999578523009038) (lf 2007251) (lf 2007251))) (node (node (lf 10537361549) (lf 125357412974692) (lf 10537361549) (lf 10537361549)) (node (lf 134702322458773) (lf 8412670146501176623132) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101141145) (lf 1071977669606621276) (lf 15101141145) (lf 15101141145)) (node (lf 8389615709) (lf 738675005847797786) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 9740205152083657170950) (lf 3260685) (lf 96768029491236) (lf 9740205152083657170950)) (node (lf 123708011454617) (lf 878307492533633076) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135009372759752860) (lf 9150611975841031946284) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 70925010329633) (lf 8191345235418162102280) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 5570256915) (lf 3440961) (lf 999907975236288582) (lf 5570256915)) (node (lf 89462576903014139050622984) (lf 1026904287588679704) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98530627489893313900199942) (lf 1112473779751305228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1024107) (lf 8191345237617185357836) (lf 1024107) (lf 1024107))) (node (node (lf 10805780631) (lf 3285391) (lf 10805780631) (lf 10805780631)) (node (lf 16040452239) (lf 1135032460087623780) (lf 16040452239) (lf 16040452239)) (node (lf 1744981) (lf 11006271524) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 720657308803399700) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165851) (lf 1026927927625547800) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564823) (lf 6346436652957855711262) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 6051162634893771505672) (lf 8255135771) (lf 8255135771)) (node (lf 141304358985967) (lf 990876586591420442) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 286725) (lf 141304358756543) (lf 891797393983979546) (lf 286725)) (node (lf 17044242358287) (lf 878288799225069596) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653869361316282518) (lf 8264916051025648255006) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 8781280757807751200776) (lf 14832853147) (lf 14832853147))) (node (node (lf 92919001325701) (lf 3244303) (lf 999889283538518052) (lf 92919001325701)) (node (lf 8265006124671624773776) (lf 1035935128759353396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592287) (lf 9372062976718496792620) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 8781650052977196253192) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 14161240211) (lf 3195205) (lf 9445723866517553774662) (lf 14161240211)) (node (lf 10920724719606218129416) (lf 837755302262030364) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8486466157489772093634) (lf 135799081828364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 827437) (lf 8781650055176219508748) (lf 827437) (lf 827437))) (node (node (lf 101715094446217) (lf 3359091) (lf 101715094446217) (lf 101715094446217)) (node (lf 26941189365801) (lf 8412490000317058220056) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 98418102403120) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 8781370836397368541204) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597587) (lf 8658067577) (lf 140747824168986) (lf 1597587)) (node (lf 87421577519247) (lf 878296495940796446) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526441) (lf 7822203205952626606120) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 6051225685288554807304) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 1206980094170578948) (lf 3277083) (lf 891809487940780080) (lf 1206980094170578948)) (node (lf 29140078370853) (lf 1035935129564659776) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 9372080998813587701818) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 8117234002149041668108) (lf 7181475939) (lf 7181475939))) (node (node (lf 99516339626131) (lf 3244363) (lf 122060555403356) (lf 99516339626131)) (node (lf 12550774947) (lf 1026907586123563038) (lf 12550774947) (lf 12550774947)) (node (lf 647179) (lf 1112473780288176148) (lf 647179) (lf 647179)) (node (lf 140203773452463) (lf 720654011073822734) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766673) (lf 8486258964412544385052) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 557107) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023655) (lf 9932668948) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074084997) (lf 141304224751841) (lf 9445525687243228184608) (lf 11074084997)) (node (lf 53328528793629) (lf 1026927928699289640) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325083) (lf 9372080988917983051816) (lf 12819325083) (lf 12819325083)) (node (lf 53332690034775) (lf 90169080578056) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81605370723245044522893318) (lf 3408169) (lf 8191345257408394657840) (lf 81605370723245044522893318)) (node (lf 125906229436549) (lf 1026937276360065108) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 9298194957620464107604) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369781412) (lf 8117288045344570212364) (lf 15369781412) (lf 15369781412))) (node (node (lf 5838725143) (lf 3473751) (lf 5838725143) (lf 5838725143)) (node (lf 11611185293) (lf 1144008873016803372) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 1112477079225761818) (lf 5436465223) (lf 5436465223)) (node (lf 1657395038999150640) (lf 78070694838286) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 51129505521685) (lf 107213659177000) (lf 51129505521685) (lf 51129505521685)) (node (lf 1482805) (lf 7822203199355556839452) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 1466448) (lf 15101255833) (lf 15101255833)) (node (lf 8523833435) (lf 122055723565076) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8781641058972081029152) (lf 13355786375)) (node (lf 106113677910169) (lf 878304193596047406) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953428125) (lf 9150539918246993887276) (lf 12953428125) (lf 12953428125)) (node (lf 8265145767599913156766) (lf 891787498379329544) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 97317584773261) (lf 3424567) (lf 130849266335812) (lf 97317584773261)) (node (lf 15503515811) (lf 1035953271707844708) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 990890333439754248) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 1152998479011282956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 31337759285257) (lf 3490145) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819243183) (lf 1135023663994601556) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 1153057305031344160) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 130851414065166) (lf 2056371) (lf 2056371))) (node (node (lf 121506840682645) (lf 878287699444989976) (lf 121506840682645) (lf 121506840682645)) (node (lf 516119) (lf 9371909845535072895004) (lf 516119) (lf 516119)) (node (lf 1117015867253227672) (lf 15972810803) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599005) (lf 8781388854094412939290) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 155659) (lf 9445881521099733975230) (lf 990876586591518746) (lf 155659)) (node (lf 52231030431759) (lf 878304192388087836) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825639449) (lf 9297942726354516951070) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 639585919246123016) (lf 14698569883) (lf 14698569883))) (node (node (lf 110512261177481) (lf 3178773) (lf 8781541981979301953572) (lf 110512261177481)) (node (lf 2617548835) (lf 878307492936286266) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 9371846805035894243374) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 9445804897225986129928) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 46732801122323) (lf 3342661) (lf 130855172161606) (lf 46732801122323)) (node (lf 101716705222821) (lf 1008892088102420508) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489704943750) (lf 1112510063635562508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 6493920524759159963662) (lf 1957999) (lf 1957999))) (node (node (lf 10805780617) (lf 3539315) (lf 10805780617) (lf 10805780617)) (node (lf 4362477615) (lf 9371846792941266337816) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509764628) (lf 990888681219186736) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549845) (lf 8191093040436098662420) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 872488965) (lf 8658067521) (lf 7305649331493499338784) (lf 872488965)) (node (lf 122608365592731) (lf 900827138461597726) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622825) (lf 9297996775047603634216) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 84671522357256) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 95117487743109) (lf 3440927) (lf 11811717168) (lf 95117487743109)) (node (lf 88255274414894044227608610) (lf 954873085252239432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953509409) (lf 8412670170690432434248) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772459235) (lf 6051225687487578062860) (lf 15772459235) (lf 15772459235))) (node (node (lf 117110136348821) (lf 3211601) (lf 140752253354076) (lf 117110136348821)) (node (lf 128655344124076) (lf 900812294115098664) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794253) (lf 98416223354900) (lf 1794253) (lf 1794253)) (node (lf 1144045712696787118) (lf 738668408778031118) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 981871590655615122) (lf 3539325) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 797232803100295312) (lf 6420241642551826022428) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134471) (lf 135805658841156) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 108861583835156) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 738671712145571973) (lf 1157564759124410592) (lf 1071944679626932256) (lf 738671712145571973)) (node (lf 35736342732825) (lf 878297596391964716) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953542829) (lf 9297942734051098345516) (lf 12953542829) (lf 12953542829)) (node (lf 69825498701855) (lf 792708306576998408) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 927828394321764486) (lf 3359023) (lf 122057602613296) (lf 927828394321764486)) (node (lf 8412526037914533249156) (lf 1144030866671910996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953460897) (lf 9372081019704308629600) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 738667310071709708) (lf 1892455) (lf 1892455))) (node (node (lf 14429659287) (lf 3178845) (lf 14429659287) (lf 14429659287)) (node (lf 11879686285) (lf 1026922979286351930) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 135800021450778) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 891790796914212878) (lf 1007699) (lf 1007699))) (node (node (lf 88521223397525) (lf 107214867136570) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622757) (lf 9297942725255005323292) (lf 12416622757) (lf 12416622757)) (node (lf 15101239497) (lf 135805658841168) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 140747421515796) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355901063) (lf 3211529) (lf 130852622024736) (lf 13355901063)) (node (lf 123708011454623) (lf 963877534318641198) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980025517) (lf 8412679162496524402732) (lf 16980025517) (lf 16980025517)) (node (lf 9371950412022486253726) (lf 8781541966586139164680) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 792713258540826760) (lf 3359035) (lf 1153042459476590660) (lf 792713258540826760)) (node (lf 8486285992611741450374) (lf 1117019164512288870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910847266882) (lf 1071955126732570632) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8255299691) (lf 108861046964236) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330428896601853558792) (lf 3359079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131403519221927) (lf 1135024763506229334) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933395) (lf 90165322604580) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 693635711844433940) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 878300893584719896) (lf 10537312397) (lf 10537312397)) (node (lf 1515687) (lf 9298185919634883772444) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 17181892736) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 792718202181648410) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1106053) (lf 70927023841401) (lf 1153006175592775706) (lf 1106053)) (node (lf 88521357615247) (lf 963877533110681628) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120705081) (lf 9298194927933650157598) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 6051198663690790535176) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7379454313395251101828) (lf 3375385) (lf 1071946878650286116) (lf 7379454313395251101828)) (node (lf 1351843) (lf 1026927929907249210) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 8412616116499787612212) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 8190993956846249820172) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 46732801187861) (lf 3375433) (lf 1071977664975962192) (lf 46732801187861)) (node (lf 6789194545579406164104) (lf 1134992877669023772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453641) (lf 1071955127001006092) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735143) (lf 81373390077966) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 4362477609) (lf 8264852999531353325596) (lf 4362477609) (lf 4362477609)) (node (lf 16443482325) (lf 16577331248) (lf 16443482325) (lf 16443482325)) (node (lf 16443416757) (lf 792714903646765076) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409392645) (lf 70926620958785) (lf 90170691190816) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 1116999920575774750) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1414197357364863026) (lf 8486457129393218813992) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 139103053652125) (lf 720650711733633032) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 918828891648401540) (lf 3277089) (lf 8191246178216592326704) (lf 918828891648401540)) (node (lf 99517145063587) (lf 1035937878545055816) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664705568800) (lf 8486529204579442917448) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8634112179769926238370) (lf 8117261023746805940236) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7822230220957885309074) (lf 3375445) (lf 9445804944504986124382) (lf 7822230220957885309074)) (node (lf 26941055082509) (lf 837764098355052588) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 81371847065620) (lf 1925327) (lf 1925327)) (node (lf 909393) (lf 8781388847497343172622) (lf 909393) (lf 909393))) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 434227) (lf 7895981168451274506268) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 990900781685899334) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114361) (lf 999880487445594132) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2617319431) (lf 1157564758855778496) (lf 9445624766435030515744) (lf 2617319431)) (node (lf 10625612834976808796184) (lf 900827139401121836) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12550840477) (lf 9150422824656682041388) (lf 12550840477) (lf 12550840477)) (node (lf 105784551419033653416149022) (lf 8781442887394336833544) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 79724190736521) (lf 3375413) (lf 108857020432452) (lf 79724190736521)) (node (lf 3154452519) (lf 1117010368419266646) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 806221308240166920) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400238163494748198) (lf 8781388846397831544844) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14429708439) (lf 3342685) (lf 14429708439) (lf 14429708439)) (node (lf 34637904994319) (lf 1135012668878323776) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 16577151002) (lf 6375989263) (lf 6375989263)) (node (lf 2023669) (lf 990869989521752078) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 117660831580246) (lf 86322065875085) (lf 86322065875085)) (node (lf 12148056213) (lf 9298059818845317169180) (lf 12148056213) (lf 12148056213)) (node (lf 14295834777) (lf 1112511168515915868) (lf 14295834777) (lf 14295834777)) (node (lf 17114816699) (lf 720660608143589402) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740061028098481635332) (lf 3178765) (lf 7305703376888051138596) (lf 9740061028098481635332)) (node (lf 123708011454621) (lf 1135014320159031342) (lf 123708011454621) (lf 123708011454621)) (node (lf 1135012671697354924) (lf 8412724198492798189612) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 53332690051105) (lf 9127460872) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1204243) (lf 3350935) (lf 17180917828) (lf 1204243)) (node (lf 26940786647049) (lf 1144050657881211000) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 806225706555179020) (lf 1630279) (lf 1630279)) (node (lf 1925347) (lf 9395896332) (lf 1925347) (lf 1925347))) (node (node (lf 84122774184073) (lf 3539303) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452263) (lf 1135030261064368224) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 990890335318802468) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 9445426601454356086804) (lf 8121131061) (lf 8121131061))) (node (node (lf 8117288054694580748428) (lf 954870333587488792) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1466535) (lf 9298275991627431346204) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 5460866824533992112136) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634747966) (lf 8781442897289941483546) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1204359) (lf 70927023808609) (lf 9445723842328297963546) (lf 1204359)) (node (lf 122606352326807) (lf 1026927927893983260) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526453) (lf 8412490009113151242280) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 666607517010395144) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 106507) (lf 3522841) (lf 122056797306916) (lf 106507)) (node (lf 1859747) (lf 954870336271843392) (lf 1859747) (lf 1859747)) (node (lf 12819325103) (lf 9371846811632964010042) (lf 12819325103) (lf 12819325103)) (node (lf 17248821409) (lf 5903624713299868942348) (lf 17248821409) (lf 17248821409))) (node (node (lf 83418980840614172431630340) (lf 3490121) (lf 1153043558988234832) (lf 83418980840614172431630340)) (node (lf 828759099802173576) (lf 900806796556959774) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 135799216144398) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324271) (lf 693632412504244238) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85232590957989897477251082) (lf 3539321) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751783081) (lf 6346436651858344083484) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364884) (lf 7986610244) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974951) (lf 8781442893991406600212) (lf 974951) (lf 974951)))) (node (node (node (lf 4630683653) (lf 141304359002305) (lf 792721500716531744) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 878304193193394216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325083) (lf 9298167911833444024360) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811278492) (lf 6493992579054663139336) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 25840603750407) (lf 3195173) (lf 990888681219424304) (lf 25840603750407)) (node (lf 125905692598437) (lf 1144024264971190339) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575601) (lf 9371981927318366765128) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 6051252709085342334988) (lf 7852564549) (lf 7852564549))) (node (node (lf 1237015) (lf 3539285) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 1008900884195442732) (lf 11879686309) (lf 11879686309)) (node (lf 1053962173398220994) (lf 16577101844) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1056849) (lf 8117360104038119899150) (lf 1056849) (lf 1056849))) (node (node (lf 15944730714125) (lf 107212585435160) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482931) (lf 9150359765465805717532) (lf 1482931) (lf 1482931)) (node (lf 16711868629) (lf 1153057307581481030) (lf 16711868629) (lf 16711868629)) (node (lf 8523849851) (lf 8191345242015231868948) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4764852231) (lf 3227907) (lf 1071944679627030560) (lf 4764852231)) (node (lf 88521357631641) (lf 1035935128222482476) (lf 88521357631641) (lf 88521357631641)) (node (lf 16980074653) (lf 9371846803936382615596) (lf 16980074653) (lf 16980074653)) (node (lf 140202833862815) (lf 999873890375729160) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 97316511015049) (lf 3506485) (lf 1153030364848504900) (lf 97316511015049)) (node (lf 11745435815) (lf 1035951072684589152) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 891811141637423112) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 96766418878476) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (node (lf 11142112670088899641358) (lf 1135017066924834888) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893165199) (lf 1112510064977739808) (lf 13893165199) (lf 13893165199)) (node (lf 2007219) (lf 120955809267726) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230797) (lf 126456924602470) (lf 121506572230797) (lf 121506572230797)) (node (lf 9002839869819446395028) (lf 9150539909450900865052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950489) (lf 1153057309057876060) (lf 16711950489) (lf 16711950489)) (node (lf 8658067549) (lf 738675006653104154) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 9740205152083657170948) (lf 3293453) (lf 8781442902787499622436) (lf 9740205152083657170948)) (node (lf 123708011454609) (lf 900827139937992756) (lf 123708011454609) (lf 123708011454609)) (node (lf 1135012671294636188) (lf 9298185928430976794668) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 70925010313297) (lf 120955406614536) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 10134659219) (lf 3473729) (lf 13288210502) (lf 10134659219)) (node (lf 10920724719606218145828) (lf 711654512695427100) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217785703672605851654) (lf 1112477078286237708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876589) (lf 120955675049996) (lf 876589) (lf 876589))) (node (node (lf 10268893321) (lf 3309935) (lf 10268893321) (lf 10268893321)) (node (lf 131403384938639) (lf 1135033559599251558) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 12013830180) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 720657309608706068) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022421519) (lf 1035935126880305176) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023615) (lf 9150341752166807830558) (lf 2023615) (lf 2023615)) (node (lf 104576584825608357357961242) (lf 7305541231908302716936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358985951) (lf 999883785980379162) (lf 141304358985951) (lf 141304358985951)))))))
set_option maxRecDepth 524288 in
private def p37278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e647b88b8a5bb14fc96dc6f30de21db296cc22324c54b5e199802101a94b562198332a5a70f4c20352d1930e44042aa90fc930f152c2a4910a9273261c49c528784364a1a967c6b9078e0b42966c0270a7d4b2e0ae8134a59310cc19852c78c1a06c2962c29f0665498e34b9262a587200c39752ad80964ab2960c4eb0ed94afe37a92bd868e469295dc29706554ae614b82c8a44f074491380b4a56f0f1c15a52278a5e06ba293c5270a46489a95ac18101294ace00c81b2a543012c14b92a0a56318340da488191ee2202957c02101a14ab61a380ba916f25f445b52ab93462542954c6f50e5d4a9e2cc863aa54b0df406952a38dea14fa950c34705914a7e349866aa53b034c06a929b80c203d294cc60110061a3c335529786fa4a5637a91a4a527018406b80cea5230404615528f80c20374067528d88664a2e37a8332a5130404943c60d035d4a160f580b4a50700bc05452818f521e94337527f8a5e14ac93ec7a90f4a199293dc53106ea0a6c1965279852e00aa93bc1ed051549d6070927386e60342938c02f00f549be22081b0a4db04d42318138a4d706ec92480f92441229e4be88a6a4d316640f9863ca4cf0a5c19952658b621992931c8030cd549863f287eb0ed9497e1a2925d852e0b3292dc52d24b30f141e1802aa4af134c42c444988921f6292ac37d01a9494e2a490f0a4a30df4068524f85be0352926c2230ccd492e49a89570ad2148c312521d80764872924c09f006e0714053497b843a088420346a585b21a92336c95f12f519a633685350cd1491e29b853d0ccd470e3d284a32385203e3d2880ea48b1efc3ce88190e361fda921c0791107220c4d0886c9d833b040e19040a4830fc41f6823e925724ac294523f920e24ba91ec03b247702a491cc56923e7220447b893490e3264443849b1a3e626c291bd1c7079548d60e48ff088730ee40cc8438a4670ee421c523187e20fb411a522f91f248b64d989b08f771e8c21787baa45717e4105819ca4530ff426e522781f20672912d21b0151488e44289079346241a910c19d243f454c43b521d814e13c490dc88111ee243a90cc9151322221a90bc79f0d4948560c4809491b7266446d5213822a0f2a477c9b311dd48460e18f6ca41f430c85c8513215d4836210831ea4170b8c37152099efa3a8c0dd8f6c91b306ec7ba486590ca23641e55207828e15ac2d45205a3be0f2a901c7a30f7548060c78094a37b1e8c8de51ff8b62199a8fec18f050947ee2c8876ca3c31e6c20891e0a3f3061409944a7894e1cb24a0c79b0eea45343d891f31281458617f83e922c223128c5c21107d2462c45748e185ae4792434c86911c10f2e1db83caa3ef26a449c4fd583823f528fad1e702dd47ce4d98992a3e321944788436a3cb106c3cd91e4a3df478c18248cb930a232a8f6c1170c3a06647b851eb91fa265e4cc8996a3d305c48f3c8671339479618287b123c7232c4c2899aa3c31ec41e491dfa38a265211dc4a9046908de11b83fd04753ab60e08eaca3bb09648edc87923b3268c45a490190d224028ebc49d09b9475680d8eff037641928e9c6ad0d8546fe8df81709137266444d51d1928e25d64c28974a393186c87543ef8f461e1c8e483ef0f75473e3d1878b084a1eea4c3c9a9113121ae43589870ea947368d58896a397471444c51c98d5a1b8a8e3c8fb238b26a446c51c38fae203a471c86b11c60fa2464c999119125be4d9896ea38305b41f49161112d46fe44d899911f946f63c287ba930726144c14f6b83923daa8ddc79507bd20463d284a7101e20443b3836f080d46e62898cdea36f056c2034f81838606ec7c0489d8f421c6427c86d890cf219c44e51b587821e943eb876c87bf0efc1ef51b3831202628d8c48b235f1f1421b51ad92de26cc46251ab936625028d4c69b030a469e0f3828aa34b0a5c19651a3a33e046a8d0c29505dd467e485889392fa224a615c607035d1b3620b841118551b1e363875b0d99456e29480ad22b6248a8cec3ed07f60c728cdc21b233304040d751978f261b0a8cac845093a203a8c9c42d063d464602480b489af135c2638406a31f16c4284497992f224264c889088b571e842d5518d8a8201240f880b4a3172664473450b89ce142a469c34d016d1b964c288d286430b8c372431b86360fbc1905189819e034404b809502ae12942169148a30f0dac3964861815221ec430890909e5461643e918392fa25528c0c4e10d8213ca8bfc4e10d820104279517d830204ca8bdc90d1187257c46151798c121db221fc43f043206b28bbc35922dd45d6306853e918300e446080a9813e02a28b9c04105ee14548b8c05900f545be05080c2a2db0da4068516b812e02548b4c42d0631459e21484dca2cb26a44c44911934224428b1c3e911ae45864d988e2a2bf0c4404b515d82c609628adc9a110ed456602f80c2a29712a43e6914aa2af21dc8aac9a1110505ee0bd8406a2a7268445051519146268c44248c1856221ec4c888c0a29f186c3bd87e092cf25a44b34437877210da8a6c56b0b4d452e3d2865f107a203a8a4c7a705c6101a161c56501a90ae615c82c300551c9e3d28727228f0bac37351458e320b6c1b0514385c61b828a0c5b9029e17b289fc40b227b0edc15683c8a277102c25a46a58d4a1b523d6c79b0f592e2620584151711) (ReplayFast.packedGroup 6 0x6c05952d18d764b429d0c7010c514e7e9779362a73b007c04a539b86864c6a9ccc9050bea239a8bac56122e94e5e033802aa72b170428453938b62141a9c8c32d065e0a34219885f114a06829c7d33f09e54e3629580b4a717063c04d538580964e129c4c94f0c494e1e9928092a70b0d1c0595383868602ca9c0c4db050d4dfe29e8728a6fb03a426d8280a6f7136c0748288a6f3073c8cc53778e6619a49bac6cf26e716842815371852a00aa9b7c5f5033d4db626d83b2a6d723d44de5369839600dc05652d9839e4b629b3c01b06594d963068990a6c7161427a5361900621529a0c04d26814d768a985f526ba06729afd1530bea06849aec01311cd4d6e2fa80f903414d66023831101254d5e47a8436a65f13149975355805e029a92ac06d24a94d4e2fc89a8a6a3014c060534f86764a0a9a6c37301a5060e0ba8183080d4d2e2ae8508a65b03841b9856501a54c8e029916ea61b14dc19653078abe01b492852e18abe01b406a52d9820204d2968c29311c94a661ac9158a4f3082c4c5926b80120302931c025026547fe0fc91fea4570c3418a8406a443157c03680cea43b014c43b915522dd46262ad9188a40f019c2739278a3c324a43f0518f8aca4b5a8c4c60123fd45360179322a28301848c4513b813e48727c0c0a324d5218601d886093671ea48a049a9806e48824d3c77723c1268e19f934a9343138499649998aca4c1a4c8c56124c5263e2b292d8931b1e84903498b814648aa352c79f0d4926260df8f80930f156c8c746d78f3e1b5a36cc79f0db11b563cf86d489e3138427844f589c213d2277c4e109dd13ce27084f2886b0ee421a45a78f42169a4c2c7a122991ece3cd87b28f5f1e6c3d747b18f361ec22d4c7a10b511fe63ce87f88ff71e743fd47f78f3a1fda281c4e30a0510ee1dc843a8347028c0d1419b8146066a0d0c0a30341067e051819e89f7138c27d450189c6140227fc4e309fd0676051819c818b028406243c9876e0f221e6c3b70799031e05080c68183028406044fd89c613f24b6c4832275029e04f80a68157027c05540ad813e02b249dc93b25a125a62b292e092b3158c986493b8a8e261a481c561253123d648188f491ab240c46a48b1920622c2455c9031155227e481889e9247266449148bd933222f247bc9991275218e47b8862915323dc454489591ee2252446c8f7111923a64d188e8802b268c00a48bf934622fa4a4c969129124f64b4893c923f25a448f4293930a0a4a48ec985123925364d4898890bb26a442e49299352269a478c9a911e117fe4d985fe919f26cc467485f9322217a48ac9911229239e4d088e690b7268442d4927934225623aac98f0ea924964c687549247262c3aa46ab92da1aaa2ffc94d0bfd14a6494852891d7249c29448e9924a14a2473c9230a510fa647583e891cb23a41f448bd91ce0fa245dc8e507d10a4e45e829290bb22ec149401590ba0052431c8630029217e42f801490b7216c00a51598aa602848ac524589264912905c7a7241546563d291948d9b106c36643218f4e0c82287c4e70a1d141e273850690171e944054b89882e2e22409c7a5102520363d2880c8af713a42bd4109878a0422371c7a70dc5451e3d391468dcf1e9c37346df8f4e1b7a89fc781227d450e3d391428dc31e9c370450d89ce1432284c4e70a111ade27586b68b731ea42dc53198aca4c629a5c0e106d2085c0698537234945b6070897d80da157c8b6495d92fa2572910c09f037e03e491080aca693009419381b2a68f0cfc8d2534581d24d0e0338181008a147c04a5341880e060c1e98132a67f241c437533d867e0b3298ac55d0a7d18163029314a4f3011c93c533b862a0c3410c8215080d4ce62ad91fea34314ac29a863a92ff0db48d0495f92be25fa926c5630c021a4492653378546046299ac56526670dcc39652738aca49ca998c0e70a824c9a997c4d52649030e02f80a109c621bc442891300f201ec06080c309fa051424882d726454cb601d833d0d822182995c0a110de221403c80c102ba07e4141532580c64c92994c0e70a8207ac993c34301714c76071931ca64b0194203528581ce15049425323a4e201e420c9160a6430fa4473899911a20d8298fc5610c021a4433351ada35a0bfa98ec54103d621d602180b4813b23dc43a409b8136005c04e531b8dea0dac196516580b249c2169c3e90eaa459447242cb85a6006c165531980d60dfc0685317844e101a98ac6030ed94b46968854f0aa24472476c3e9120623b2451c9a311454b161a39296a3b31bdc9624951a3b22542989c0cb0e5d4c36306822d26194c464378879934621e2987c57d0bd925564aa897d12154c360d7801f019d1f563ea880ea6170644203437986f2101a984c061008a024a983c80507021cba982c37d05854c0e3418626a6030df437a832ca5ff0f1c09c48a19142046c4d0888ea5fb0d1c97dc297066125ce4cc8972a5f31bd419752a78d1a4a9a97bc37d0dea499a4c4c9890ea94bd601082cca5af0df437a92d680ff08b4944407d80fe000403e52f38f321db2978c87d116e097248dc999123522464c88890a5df22844d08904928b26644a252ed8df24ba2975c29f00554ba637b876ca5cf095c972c8a1134222ca971c06101ae0342970c37d25514a7e401929ea5bf018402180d7012d)) (q (ReplayFast.packedGroup 6 0x552e0a2840f02da225c44c91ab238a169c3a483ca85cb00ac92c82e5080d05c60a1824b02e1099613280cb0479552624987f6aa8f0e0411080d2aa8b144c2b455438a8207ac31d554189c21464430553f8dea4d1aa9ec7c9246554ee3bd86210fc154e6036855f01a154de3df87f6aa6b1dec20a9212aa67019c28485c7012954c63ba816d23ce1ebaa97c487096d54b608a816caa5720ac20b87af2a5347ac25b552789de138438088e6aa4b1f3440754c58142082c2fc94c50181514607380b8a30321ec43c89092302514427955238c02158429f55218072547e19e80a8aa3b0df4079551b869a02eaa6dc1c929b6538a469c04b11a554664b989450daa1d4c2d352478a6e491c33284a91019514602c886f122601e403d84ff08325142a8bc8712959237646588dca91352248cc551581c2088c144551383aa5446303863aaa1f0d4c8ac550d8f5e542e8f584b4aa131a3c9dc5507809207c405d542b806250aaa82c60d2a07075c8cc5501a9fe47cca7154ff805e53f60e480a6a9f753842b454f9832205f420353b98ac24ee2a7bd3b110d9466e0e7919a90bf217c43d54f58ac6088c06754f384460a1aa78c21b050d53be4978568a9db136c1da54eba76224b2a74c88d1269539e496915526a14ea607c93a8a9cb07ec06054e38d0215a2a70c09d1269537e4018668a9bb01649f5c02f27d5536e8f980a6a9b317d447453c781f24f1aa6bc0e1265a0dcc4bd84d5061e0eaaa6ac0370151534ea09876ca9a31a3c31f54cf8aae080c06252dd89ce4b72a66c01f0131532e306823ca99303949dd54c7920e13c2a62c88d1255488e91184f2a7fb1bd49fe54c381fe101aa60c00b00f545ce28a803522e552fe9fd8656a97b45ec15854b981b652e2a5dc2f1075d52e61a18369016e03442988021065945ce8b986c1271d52063059480a96f010436084f4a96b1c0447454b380be154c06054b18b6a1422a56c03509e252b403c54af8cee063412c94ad8afa4b2aa30c4f50afa5182953c60103e24a9a949d293094a4b8aa55c6570b42142296ec55d25b952a61ac80c4a283147c8a054a3a94613c28a0c55f00ce142c8a08508a94f019c273851f130d51d60219474a2ef15648bb54a58b0a4f74a51c955031952863ef86830c55527e20887aea93b1acc287549b8b621b8428754999216243c449809d292f525c08d47cf8c7e18ec3c787cf0ed9525e0048078a92b18042d8868d0a1e1c9433254938afa13c2a48c0f928b5128e3eb84a3101924964b38924a91f14444c3548d83f24d42a45c053007e50ac99f93dca91312840d953dd807e4f72a43c9270cad521603886e10a0d4d3606d934ca9070634a1e888d12ad520637c853ea8ff035c8a0547d80a65102a3dc03100a650ac437886d11464554a20547983f64d42a3bc3430175043e08782b2a8eb0394a39c343016d4ea605184e300be07ec00a93a8a8e31a3431c546f832605fc203546d8aaa239aa35c4ed154951a60fc83798866066a1bac37506f1519e1188233080d457e023806101be457a0c6c677031951960ed81010365518e437887926a9518607b801102760f1c159545f857600aaa2ec8d70791516e0fe85f90339516634c8638a66f4cdc42d53eb838a4faca15450189fe14042a785a6a8af0e0494e545580d201ac203531784564c5aa29c5fb0bfa162c49e8924a8a30b648d686a4a89f15ac2d3858b23ee250aa26c8ed1296169c4c285f30c494b969728258a89717d40fd93af0339512601082cea2eb4b6c8ba5447831605e420351b3808a46caa22c047012a026418880f0a88701c4203543d8aae50f2a20c1fb0a4f149c060543f81f2046aa1ec203018150ee0809439808a50de2cc8189026950d62d6857aa867017c2a981fb037650c60609157014d4cf614b933ca85f014c03c542da812029aa15c16300f150a6196833105be127c1c15427865a006c05d54258086038c05a5423a4364d8aa10c89310f9507e19b80a88d6f0a7c35b541d841626a2a0dd40722b150662138318a82f0d9419654158aae082c06242b7820204cc15b802aa82704cc3cb8134a823088c2b1928ea81f037403092518aca4942a06c599026d502e2b29274a6b3063c9ac5409a43613caa03c88510f202a2a02c0f9037e262aa01c29f0d91500627f83530d9e1cb295bc57d09da4adc09b53ff910224aa9fec37d06654fee474895a8897184422581b2a7f3176414553e58aae4f92597c0ef06362cba9fbc025059904f627f921922b104de09e8019026d4fd6941931124e14fce00588c0a7e3064414553ef8c1e1db29f6c1bf27594fae98880a6a7d30cdc8b9931125054f9e0e5858522754f9610580c0a7c7161408d53e1a2ae45629efd22b01254f762c284f0a7b7221443c80aaa7b321dc05653d7a2ae02b29eac0d104c20352409c4a30fae204a9e9c97511c94f460678069080d4f3e14f8330a79b229c29453cb89c2016428a8863121e13c29e4c18f01254f1e2fc892b115206720c6c5f10c4905ee0c6817aa78b16dc0ad53c39102029a9e0c51124014efe4888904a77b21e4053539fa73e4eda9ddc04b069a02ca9dcc8030cc94ede07c81c103394ed620393b382a2055401553b1a2aa03029d7c8a7111203029d6c0f903394eae17883b2a753221406053a78d3e2dca9d2c7930b3d4e8e07383432736) (q (ReplayFast.packedGroup 6 0x18c476a91ff1f01263e0018f91131e427c8b085f52136150476a924910f224bc2b495450a32567a8b0c0031f2206e4051803f09c2458484d85850c4a253c4a988e712121bec9b1516181f206e4051852b0a823b549248f8110ee07e40fd915311ce3cd40d086eb143310cc96b90a0931f000c7c8947f0bf207f484d8f810a823b52001c52b0006144428c85131c8e4234a538067213e14242a485a1131e426c2a0863303ce076c76a81b7206e3f94ab0867b0bf207f4a438876931f000c289908d0a32391ca53909f0a920624022851100ce02542f88673131e21e4abc903701c6569c76a8a190386549a4c7c0030a26423428c8e47294e427c33985f10a22019c29585090b4215244ad8657131e40dc49a81fd03b23f924c7c1f90a5e14ac94793791e6a082c7f24643931e40da001c0030a8e42342a590a10a92427c297873f21461a4c321498f8a8e42342a68f3500da152c8508549213e14bc295898f24ea428c3a2907c8007000c84f9583036e458449788792ac252ba8b0c003213e560cad081f32135000e001909b0a8218cc76a81e70c6e40dcad2867b29dd000ead091610be224bc49688792af240dcad38a1900063b54ab19527aaf63f92001c8792b4e286448392ab09c214c46c18d7f0092000c311857d030a04d409b802501fe04047f280a311d21bac1e890a1069252d6198832d093e0ddc20340038c4213c4001952694334aac27086270d8e1f7c851869f17d22864a5a55a7836e078cab08ed4aaf324d4ace94af83de3b5249ad583213e51fc7c895791fca52bc49a95a0a95f560c84f947f1f2255e47f281fd0be21a04ab8852b0a2214642898e47211a011403385090b42195c4ad89612556228c45c945b01ee52baa3fc5f10d0255c42958d7f0b0a529431285110a32144c4a789571c8e4234493888100ce5674284850b1daa1684021865728fe080c79a55718a5e06dc0e381bd2ae1560eac195898a32144cacf52cb8be215244744935925e241c9ee8f91126a22e445192ab10f219dc0de956303fa0634a2d8ed504b215f407b95892595560e319909b2b4224bc955916109c21b1c4c890372b063f9405185f5037a23a431387df0e02428c3498be8ab0718cc84d8991206e5684497890727ba3e4449691550a5e01fc8cc8f3503f24d44ac18e4700be529c8464991ab4224b48aa9161132207e41118f350182017c029959fa11a529c7234633a12a18ccab45577899e03a48d44633a12a14bc31985490a96151c84f90a1211a1a3c321c5b1277118ce36390890a823b5484a852f0a56190c28885190a26391c846869900ce529c284909f0fda49a431e8f910b2e567cabb892f0c661d0c0e295a720fa133c81b46438fda190aad1c4db031e568a321c6c70c85569e28885190a26391c846869900ce18f442c8beb8b7e1422321d0950e6e428439f90a30e8641f484485411daa00ec298852b17d602a4383870919760dac321872f1006427a5f5c87b10f2242449784f10ad215f4338863c97b7017c27f46338ad22fa438284ed17d618cc5ed55778cf619e481b95772145568e074828aab3f138443c959f0c7e150476a94d52ac20cd40df95a2ab3f360c6bf85350bde181c302850b1fca1b6c051959f2141190e2a485112b4a24bc2b4873f0ce219ec851903703da1d0c31e907d0baa136c42c463d8c7a14bc32155a58076027c2708879120e558405484f309e206dc19a87030afa23a42f785f90c82568eaba8fe4ab4345842b4547b837251eaacfc6eb11d1567601d94fca2d3025404b82df22d1566e04a809705be51baaccd1830c55565e3fa8658a64f07d49935595803202d2ac9c05f09f94ede2fa93b6ab232554314558f8d3e134c145558d9152255aac5c4f112aa18929efc2152afe4c949ef558980923e449ee9088ab0f00bc0299323018249c403c849102860e1cac2c2d72299560e060943d03f24a2484f55818a26538aabfc1872afb0f44099557b836e55e62979558a7bf03a49ef488b90fe222c0548001018155de3f684d30c7a16fc42c55758a6214bc22081b32ae7009419855719f2255647f249919322426c2a086912112425476a8569007624bc498887910e2029c05481b7067641f42678285050e057407480e11c8e50bc79a499193224222ab7c0370396029a4c8c52f13223f949bc8f9127ba2424498956e93232644497956f8ad24252ab5c7010c4d26462fa80a309c214bc47490950dd642844c895698e7e428a8b0c67f21461a0481b8673213e19c4270852f2ad63f9405185f522c2391ca539411031e423479a805f2ad207e40608885110e23a448a84fd09fe168438893b9214155a64c8937b21421cf483e5161814614bc29580352ad245844898f350446199c2d085b1211a55b602c84fcaad719fc8518681206e19cc84f821b26ca55728b0c053014200d46c08d7d2ad221bc442807900f645bc060841905ae0e34103820922c155a62fa84e12acf241c47486fb09e5559691f84f0aac7070cab0c03b014d557e270803b0b0a072c053887710f621f4473890923064e8427a547d82c606e407c811b111e45548a9947c8653005c00f860703be14fc0d9832901754e36021938d25c5557639b90a0aab71d0c83e55598202555e22081b2aaab159497155539e6a035c0538ed4aaa31dcc3d6554f8cba4652aa6c89f12d5) (ReplayFast.packedGroup 6 0xc2c14a82c8ac47070c0ce5621862203a41da561f8d720b2ab0ec563019d586e20883ccac330da40698537065d585e1009350ac1f159403686db0a1552e6220832ea59b184422292cca803154cb07536780be4554488940122dd4c3606d836926ce02dc00b801b261a03429b3c3690a5614c49b394b8ac2b17d40de819cac2700d428c84f0ab37018406b92e3a5c64a4e949959aac2300ec27854ab8be2249c8aa8677287a080c02894aaac1f24448aa805f2b260304b06c5a11321582e14b8441066113fe02c84feac130cec0545607a9f20a22b02c1c92787189c9e18956a41b0b3416882e32419580e90f80a6aa5b487c0cf46318c6202aa2c7c40f2a590f8e0a3898482e7186c3bd858e82d705cc1f1816aac0356e411e544380de510aa88c1df2a2157fe045842d2bfb57ec200831eabf7022c2168194abf3055443b55f78a824ab2afac6010ab61992af9c0530a9a53eea7d8078abe3016428a8078abdf015c47155ed804a006c09c55eb85fe478c3d855e9852e0b42af3c56b0b1548e691c80a6abcb1bd498ac4e72629578e029854d26a2220c97555e183765582aefc06d0abe1422966d2cd0365577628c8568a893005ca2455dba3be0f32aecc1fb0335575e0268139004a0b3aaeac5532b25574e2a68568aba3082c9a855cf80960d1c05b55cd96b62d8c2768b72ab9715040f580b88293052408455c983e604daae3c7750f5d5716316878f0fe1570e79a86c11e9156ee2a081f501750c8e07c803706460682ad7c1ed08f5513e326944e809f1fb402755ab831e03baa3fcdcb11ff144c6dd46e58dca23faa16c035271e4baa057c12d015d013e027925691ab23544bb414d829a052401552eb8a3200d403c5279807602a2921c54d22dd4906029924322dd26a667585191b51013e02785d90c050dde1bb837b080d180e0f6859d8fda18f2193c3bf078207b426987ed08f105568a991550aae49e2027c1ed009d04c601d942c810b054c015404f810a04c430186070a72134c3f6834506920a2c142863d01ba032410e81550f2e167423c8109009e0c9c01541558fda18f41a4834506fa0554a3f83270c06181c29c85990212013c01546438f72101a191c8a710fa02b20aac53d0a6a1e9c3d2873282630df4301853d0a6a0cb4197802107860a7c06882c304d61fb423f863d0f2e18148da87a310a502be3cb83de810b190c30386010a720214057813109420c9c9d9823e826302bc04286432b76181c30085392b5e08fc202815502a251fc191802a815f021432186070c0214e426987ed08fe11ec31e83bf0f2e128411f840502aa05449758604810b180430386432482006c042931b09a61fb423f828b0c7a04c43cb80af07be011c077408586820d2419a86430c02181c00d95b9047e055c00b81f90a6a134c3f68345051618f407789a9010a14224d4c57d0c0e18042f795ab2b12570c4d48edf0e863bda4d4d58313523ee42898faeab87404c8048fe51d72570628989a0ab7f1b0476a55bd8c0a56ee3f485970c7956e625284a1251556de916879d092655243a888e2ab6b1efca9b87e12b6724a44da55b18b2e1812ad7c3ff094a51faad6c54d018902be29792ad015e0f7c23f55ab808a012407755a980be154c06355a7a1c6082c7a355a5807e13c2ad0ce211f4e14647dc549f8eee527a4c0c9971301567e47789a4ab1340047a48ee521e250747d3558380764894278557b8a7a14d4abcc7a70f4a1ca2ab8c05300f5554e29e852f0176006c1985527809a04caa77c0ff026521862708860a95f45548ac548fa82a521e8a8898aa8ff4a2c8ec83c30c094ec60268137026a0efca6152d7a64a0262947c019002e056a282c5b90a0a17b2001c00321114956375854b11cd286e50d8a198dfa239a4ecc053276221da001c003212926460fc8666926b01b44c3464389a60a121b7c1c30bea0672001c935206e190c1b7909b0006427cac489908007000c7c8836f213616143218935206e17c433986331daa1b1c4ec8a190c4547fe02180e3012928663a187050e1241f4073834f168127662c286331daa00fc270894f12a624249ee93630a321cfc37d8e472146239c071869f13b118ce0e5956f0c634614312436f8c8624d481b80031f22138429585410c66075476a81b71fca027cab080f910ee454c1b7909f0bf2501447393ed03423cd437581f914310dbe31986310e7e0dba321c9350c8545861119254926b24d433886810cf61a1484d909f06df428c31986370a6214bc2958d831afe1cdc3a190a120fa240c40193b902ae2154397836f09ad24d60018f9122c247fc84d8935211a49d6ac08513131f24bc48393dc926b45840018f9123fe426ca3f909f126a263c7f2927500da019c79a8e470a32522a93ac0031f2214b493a81dd1da949d6270948f27cd47fe8b080031f2214ac6c18d7f0a8218cc31886371daa492443c892f0ad2551428885190e7e1cdc3a1908d1c8e428c850907d00ce142428585b50dba135c42c88550f7220142035161931e3f948b0909b03c218ca8b0c52b0a9a3cd42a3908d00da152484f898f1fca08b4067852300063e4401f85852ae218944a98957121222049ee95530a32391a4c7c0031f2214b40dc898f0a4615342a485471e6a427c846806d22c2426c2c2862512a62424a4793dca2c314bc29585410c66)))) (q (q (ReplayFast.packedGroup 6 0x4042b9dc5f903fa067ab9cc3c5078206cab9bd03303863f4ab9ac69f05095cce3039558ae6304040ec804d2e5f0f5c09d572d81ba4ad2b95c02503595ca62888986abd301341eb95e8ae4f16bc3b657258ac6088c0695723803a00a41645721879e0b2ab8fc10103694f464bd93d0ae3b1ea40ab8406ae3711dc0d3847eae331464a80561fac3e13cab5ac4f3247e5b4ab51c3d7059552f602094bcac670374b1954c58aae53129d4c553275151060dc9440a79700d49e5544b837a512a9cfc03f273d4d7e051935ea6bb028c9ae56878f065ad28dfc249237d588e0e196228653150419455818a8e5602a16c519285950762fc941c864706fc1915531883a54c2a99c51f2a65526e2ad949aa92b156ca4a55938aa6564a8efc41123bd44f63bc913cac6f06f4b1b48078d2e201aabfc8272d4551f6018947ca7cf0114abf404f8d3a013a132c4a504c94f1603793c48d5713849f344e589ca1aaa149c3bb052521761dd885ca6c700fc9b149a7876e269a44ec2db113958960239624a44f0364913563181ce58c25edc55317b5586e2479686ac171ddcb0d5547868a582a301c69d0c054c9e2a09326aa7b123ca9e54358aca551a304c60928694d362b2934ca54f1504953536584364d929adc1c126b5541e2a09506acdf1504b3746b78dee1ada057c423015d5056a0a9717a2a2068ab8ad23f09e550ee0ed943aae2712641c157118be2195ab87c60d2ab11c7e38f8658ae1b1c6c32c42b780ce147c8d984e7008a040401582dd056d5c2e080843f099e073caac8441068214f4b5e833108ea0cbc10a802100360f4417257098cea565ab7ec04d2df95c1e2be92d8aafb062cabe57058f2a1b0a4c3c4e7130d0ade0228101256a06040e780e9013204cc21082b706315c0e1b594b8a5b301140c092d890bf0ef41dd803b10be5582253c4a70e51450e3569142ae03060cabe56ff8a3e46cab14c04d2c51508e01d94232add5bf61eb93710306549ab7dc5f12abd5be6270913aa523076c94856f780b24baa4c7c98f29c55bd62a3851709fd51c63009470ade7181c0f08640a94b071ca52443f83a610fab77c21b2ddd5bc61a0843d06ce0caab77c60d03a606bab76c43d065d5bae33b96e98be218ca95ac0452569031e1a980c6a6e71b3c9b98666adcf486c9b456e5a8de0262a1bc189286d480603080dd24014e3637d88e6a527018402180b5271a14ac94956e3932e23cab70c55b0a7d5b7e289917eadbb010c1a180e501655b6e0d78535019d5b668ab95d0a657014c99556d780f2124416b814322995b56092802aada715243398568ad831524b6052d3a6e24b4ab68c053287952b62f88626a92f21ac4d287e0a58313a4960549183725242939c1d7020252b2925c0db24e522563408519006a16140b181c72496027444a949680ff075c03f543f837250faa5dc35329755b3e27185f10a9e239ab66c65f101d466e306919aad971b3c27f56c98be218a2b63c5572955539e2a694e729c55b16482890f22aa02748b7838d00f554462a09510a97b52f427956c3a7ba05b2b60c67b0ad1564e28a9592ac7f080c2ab86770be258fab5fc54d29c55a6e2ab80c0a8db17c4a36536b80c2037c9394731891e1f2421b936b0fed1cae39885370e55477eb4d91df293d5af608081aca6e3139c0389370aa7f0daca9f56bb8f8a1f82b5cc78107955ade32683e2ad6b045c30e95e6ad670b6c38c9216ad631dccb57c41b0f5d5ab620e95c6ad57106c3d956a9a35626928dfc143082a46fca9756a7828a05b2b52c8ef235d5a8e3b887aead430b5c17f569f8efa0f22b4ec77d07955a6e3bb83c8ad33052c11a5697a45a54dab4ac7bf0ff15a4e4338170ad2315344ecc9d926a948be917952ead1f47141e4568d92522652a8fc03b2a3e486ca5b552b8ee254aab11c5f52c46487c055568b8afa13d2b44c7ed0c7d5a1e3e487f88e931d242d35463805e014ca31807aad0b10843ca82c107bd5a0eb41819ca6cf154c9b356838a460302b40c87100ed23ae48488eaacff276c0155227842e074491380b5003e14ac0675215808a4852403c807044a19aab3ec7870f7558feb1f8656acf722344b0567985c60c62a1bc045299a50dab3bc1c9015555561be9554aceb07ec0dd80c5110a21e445180a7000a066ab39c047079e0c4c1645671869256eab37c1f5255959b60ef80baa83f00e4a0f55578c0e555ab2cc7e92cb159ae3f7876ca4df181c0f0926eacd3101c1ba843d065557be07d8143033955660ec955880ab0154af7566780da00aab32c5b50dba101a8c8c1d7232157462ab95d0acc70d2405c56618eda4b6c2759522acbf07d42a080492cbb0d2405d515d838e4572b2dc42d062d59663f1876cacaf157c03692210a1207e42d08656acab100418b47338dea1cca9c9c55b2725594e2d895f4aca303a49c5564f86e6036ca9c564d8a620cc2b25c43325f9592614085dd050d591e29d802aa61b0d0c986493589ce24d202dc05b03fe0302a7bd4f700f14bd600b92f4ac8b154427f5643808e4cf2b20c0670a1558fe4b0888d018158f6195963b804a06cab1cc15d0ce20a22b1bc5f503f6067ab1ac1b5004a0caab19c061062a0c344bd80cca4ef133c93b563183d24e0ab17c54103be21d2b16c3492c5707a4059562987ae0b22b13c34523494a7e2b0929eac4b) (ReplayFast.packedGroup 6 0x23a2bf2d19f22295306a5e92a72cde5f947c654bd806a45fc360833905ee243ca5e809d29815f960b197e5121e027403e82f721295f968bf90948d5b158c3565499806a058c9ee8585038e5262b65c3d703de012c09b813b02ba009403e82f12f1d598627984f10d7215f4bf2519fa7ba467c9f1549585e25eba9dfc07900f6057417895d68b27164cbf852d38b324b4a47fc04d11fd4dfe77b8fa1af9a06947d09776a6271cdc8684fa18e863e84bb751ad8e6e432a7d0c743208a1d0cbbe8fa1258a00d4be5974d219d42f601a892f120e13cc4988871125a244402c84ff2dee01ec823c6a505b205a48d64fa1aefa1d0c9628fa1208e4112840c3530e55411e03685650b625254be586c719c2200c3498669277214f4864868126262dca7d0c5651f4240f4815854722fe24144848911126255b427f85a10d9e151caee873f0ce2411c401937e9f431cfc7d096610b4242042a389692179420684094e320f642d48bf93bf2ad95986b3085472171598639f85652102538caee907b216a4334338917f10064ee4482853d12225b2c3945081925e241c8bf907c9f431cfc2a092a71f421a3430093b90b5a1ea440197f71b2a1fa63f187e92cc13e8684090bd1f421b0402c816328594dfe9bf93b8ab334f742c281c72b32242abfcc1fd0bf21962bfbc6392feb16fc42757f38dba143abf8c1030c1149ee024834903de02ec09b813524f60f4401280ff2cd152562a09494afdf14c495e57ed8a620cb2a4ac4e729295fae2f7866aaf93012cbe4525581464952a68c60129a1509e1be86f5284d1ab603686ad0b62143a92ec6b900960d1c92e57e7afce0b3abf4c54103e21902bf2c04b06a25f92bf3c02502755256a4a9522afcb07bc1eb97e38276009416857e1821a216a4bac97513355f760519748afaf0f5caeb47338aca1e943d3837d0e655f36be690c32f9a5f74beb57df8e72417abeed5552f455e8601280f72f415f6e14a82ceafb311b416757d7af9a3bda92ac5f524a95f36be69776afab4f747bc53c781464f1abe9c6c1206d5f46082802aa3c7478c3d757cf8bba175c31c57cd8e865554bb757cb8d8241f2be4c3512f7d5f1e34090c6af8b0014b0a57c38d02449a43ac1f510e95f060de8258af7f07bc05957bd91465852bddc3bf07861d7c3b586c3059d05de022817701fe04d20c3c18707a25722bdcc0ff2a4d5ede189830b080d5ed60ec81b2af67052c20357af852e5ebabd8c17701fe056a0d5c15103555ebe1a29628af5b0d1494b523fa47e45fabb7c73721a5338639f90d490a7157c030851f0a161b7428485b509ce5dbc023945701320c4c8a4931719c1198e3318852af570d14af452d387ae5722670c38125c123fe0ed9291020204ec113822b25a506960d288ff2ec6338467285151b69338628c851319c15d8e2af976291ff06946e587a90f4e1444030850d11fd25a64018968af535e9428a873922014f8e0de803502c603e49f157a78be219dc311520d8d8e0c6c90657a58e7239e2bd1c7392241450e19c9142a75b06e49d657a1a51a068abcec5131ddd06960d28dc70a2626a46dc806109ce49640218d128c5709744a8862aa84f15040fa8349284d540e1a883d703de11f2064c1d70202012c1a883d7255a02cc099852f0316540c064979c801f253c4a9946d1122003c08d579f8a82077c956579d8202012c296852f0056540c14a9316acdb1504b36579b896219f412d579980364a2abcbc1012f2b076409a579383c21a642ce578d852e5e329c4c5f10cee071c2c29388af231a342a0860103ea18eabc7c3512c515e3622083450655515e0c9946f262e515abc5c163292206e407c88a0af1307f42fc8656aaa7028c2fc93cd29214ace1a4844103ba55d4aa992b301755e060e39780af0f04040eb8134af0b04040ec9526af0316140c657738c0e06c2a5fc5f10cee52faba3c6992b615c7e0519746a5271834b8f5169888211ea0d2c5112ee614ac299855f0ac65de477b977501ae010c96f929300c2025405b842d068e45a418c80cd08020fec14d8239034a00aabbcc743241d5dce288977300da142cbbc97811dee1ab418d86c72186483673b909506721b0417b91438692307a356c34700960a5c94b920d0d5a450cbc1c6c30f2a0b22bc0d7790a224b8c77b577f888208e2bbcc5110a325de4bbec7431ca95dee0fc92e0aef34b8cbbbc7431dbd06ae25081ab04715dce28897731dee4b8cbbad0ff0a2a39dabb9c5110a32144c7368eef25c7018406b804325c55dc6ad8863b0fde1812ad8c63f2b6218f2a32c60728c95dbe030804724b15db68899059201e52447da4fd986e2034c24d83b09ed726247b581c503963f627b5c9891ed63dc2a2fc2c728bd4fde00c93f69897312c38d8c7aa30b00ec0e1976b230a02b2bb5c5f50386189abb4c3d703ca5d92bb3c4e70a42274abb2c4cf08fd5d8e3d387a900da143abb0c0ad243613c2bafc0e106e20884066575da7ba4bbc9db575b8ce619fc7445759a13616147c8530983024c22b73d6e727b95d5e32f86630bcd5d5683281cb1f095d4e3d3850eaea3261c742574f83920632ba6d7152d815d2e70f8e2d292239d2ba4c5492e8f17e4473574585e201f2ba1c5111cee145449a90feae830f1c1eb8fb50233058ca15800902315c861879720ae7f189cb9ec5f50be2)) (q (ReplayFast.packedGroup 6 0x21dc8a98061038a446c1169013275a17ec2fa80f90bfa44540cd868d086612b4288809b0132032cbcc44ada22a37146e4911b038a1c3c01d960910fa22dc270913b0262161c35d894d10d626d44b189a50dde12b425887fb22461f8434387ed1006333a377c25b0e821a1a2fbc6ef0bee239a452c6070369214e0dd945a8b0716cc9474213842614643a18e550e865dbc03087430426144402a92db0b062294a5390cf0a9236542b280610a161b7428485a12ec600ec05284e1208a19ec054887710f621f4493890923065e247fa8ce1254a214ca2b922721925f2c34c930f09e9229619a833d11494b6e3a182130a2642e2952c09f039217c494bca190c4d4a363c686ca936326c43fb527b8a261464736525d83124b4a92dc1bf1fe9489e2d785b50abe01b42e487b90f6a142c96d86dd1332101a8c0c54723013f5e0f6863c9aeb228c0d1496b842e47c245dc41f080d22c6483917e842701543a182132edd229694b907c8d5b1ae4430421393425eb483e4055914a430c35680551fae151445288bb0d5a015410985111fae35d406c88a512d622c402580492f5248840fc8739212e445c7dd86c11adf17d49cf4979809625e2356c8a5042601542888fd71aea03641be95392ee915166b79226895f1554b8f4213914a01547eb80d90d5a084c25780171ade033c7f78565117512be10980551fae22949138fef24f622ea109c0551fae03643569221114a090427080bd24b6005c016804300960124a7a80cd019e15142b284af254a4a3492e82132eba370c9ee864d120a2444b8f97a50dd655b488052a581b21a6c0f582830e7206440be8dcd1b9e0dd2946d1170e7242fa93dc0551fae0364356856525491ab602a8fd701b2229410b86ad1fde22c400b873924a2405245dc73920291ab602a81f91fae0364452925b002e0124356975d1f2e494492e46ad9fae496c02580550446036445286ad095e22ec39c9116895f138425750c1920a524a356c01700aa1ab47eb44afa18241e48628555095d497639c8fbaa4b701544588fd6a49f078c09952018ac6088c06a51f1aa8e11040e9853d03613f5e4528ef69f6f166c1ee8138914b0154bbb88a50a2214643a18fb7008639527dbd2011ca93e865c5958d276d35d60219200914b01544529776895f028c2fc86eb095d229606c88a50e8622c400b804b009235bca7a93131f4219cc39b8ff720fe3e7c6ba917e9f433e8437588bb21953e8698985490e6e13847fb907f2e3e24148bf4dc3a7ba35d64aa8b8a9ae716840fc97109adf005c00c80d9042e0744b6d4b8b8bea16140e08624970b0f4c09b497986a258aa4b5c0d911770d24ae548b181b258b2452c0d924a2005cb1648738f521e9433446ad81b24942345c0d906fa5c922c1c0dd24a112be475917e88ff252c44f96c28357079c09a41a5830a07941eb813682d30a5c946416188fe0c9423c40c98f4617aa02ac1a52f9a3e849bf8055218501fe27989790e19015602a905c80af1baca3640559cee01fc02a8057297a424c6ba8d71006a597c8488677019221bc4398907116e13c42be92b324f63f7c0ae81fd2f81032633b94bd1aea35c401a92b31fbe07f40de8fb7294605742be927a80af015473b807f009200d40f7966111624ab4482890b121e014400480590a62454c8c1809d24b6015c0b0816901925d8c6da4169ad9615f40f792ad0092496c295835107ae59bc6a7900f2f4e1f6c3ef950308fe405c24b84cd02d20574a93978f01fe06ac927840682d3525403e416183fa17e4b2581a280af07bc956804924b659bc6e19113019240440de8b8480ab39dc03f94bd00ae35bc6b990931f1a01549598fde80ab058c01a978b292206e42c388a50d1621c444884af095a50ac08c805528b9015eb37805725662e2a02bd66f0d5a00d40cb81fd00ae21bc43992ab1146241c45b976d2922585427884f30cee06f4b9f8d331a6e03f42c186bb2e76096c3ee8755095a4d5a02bd66f0d5a07f40cb8351006a25aca528677037a34cc69b94a30b0615fc7db816902c222ec03d800900ae3f5cb0a48bb806a1ab40de94a30afe160ca528d371a6619dc0fe819705e20bd47eb973b24ba13cc48588b72306096cb9f84ad0fba47c445d4fd7914a454c48488b3129e13cc12d973f0d7612b43ee82d29f6f06f403c825900125ef445a496b832e00d47da976d02c606e4452807d1122242417897412c3d1ab688994991f6d1a2e0fe92e7292101fe03f8e770d1652f4818468b80fe39dc3458f7f0d5a414c02c88b1806a6002345c645006a02f4a13905904264acc7eb4213a7ba242c8c18893120a454c2c281c101f217d4bae935b0236189431495ef091a1f7c109868b116225aaa13d4272fbd2e2e7b79499201d2e162fa980297074974279407f9cee52f42b194c12fca3f7c116860d00fe3e340b1949921221a340ef95110cce16f42e08b851716091c5c157e5a98239dcbf2807f0d5a00d4803805930036004487809d00f201ec0ae82f12f1d5f9673b966f222a52647dc54c19cee5304bf257ff88861db2bf2d4bd2129530673b94c12fca5ffcc008905121e02748a985f5037a00d4c01c1ef2f5e4ab4178853100f64bf400484330341600601a9660afff39dca609114af1f07bc1eb978f2ffb0094a9357e5afca3ee2bfdc6eb0aa2239abf8c6eb0aa2) (q (ReplayFast.packedGroup 6 0x3ee4b7891210ab24d4c88a94232abe1ae42f897212626446a9a9c69f0fda56bc42c88550f72204c989d443130d44ee625833509b644ec88a86ab1f720794af483d70d7211d409884410386404a89dc4db09c2180c3f6857d2ed256bc89d8fb9088247ee0df90129897136c04f84e123f61444bba8e772506014c34f887722aa54fc89086eb0ab2239c99180c106a60a5c19f9347075a0cac37b83090dc24e4c88d88130c92312a8fdc4db007639dc941805310ee21ec8aa887100f60bc4a9f91210ab247ec8b752f786d64a72973c3cf1eb1190e2ec8858879f136c97383cf0c860cf47238519244d190e1e792e7070a190c97b803b1342379a321c03b015221ec48493130a22146428989a919da391c73694b70d3e15742be836b0dea1cb439786dd100a53e42f285ed0b6a190a989c03b015221e443b854d070a13844d08861251e36046be8e47000617bc06195e521190f3e973854d09b654fc989833526a6144428c8513135233b473682972de21a7c9bf95a126ae39fc3f6860303da56bcbb285970b22110c22083cf0eda38bca2186f7037e03e4ba8934706a6523a9abd3570d72508a9bfc2972de25ebc0c281e52dfa0c3c184828502a2101a9abc2972de233b4288809f2e4257a4a2195a12df65d429a9c4db244e37aa989d2e72a7e0a8401d83851bce4bde28c8deb8e6e3a2a6f3c0a910f621c443b91550a9a1cdc6f38e8b1bd6014c99180c12dae01ea973d2f725ce4c3e4d08f34a60f13c4981c57d0c054bdea9f92daa5cf146470952db8e6e3d9a8d3c181234d05ee0bd9386a54b0cfcb10529d86820ec2947c09f0a9a4e32913c053066a00ec9118353075a0bc403d8707271d488e01d854d26461c1c91152018afa531a8a6c1f905090d6e0a1849106b645328fdc35323f5460601d9180a3f70cfc1d651618b2e47ea84bc7df2605333e01d86390c7e15f40db9760936b181c0f0863e92e30f5cbc24947837e029a2fdc1bf095e4f622ced1152e66404a280c6772959088607f813a84270bc41e382ca82d307cc2ce40578bea514a02ac21321861ce402a821302d2015c28085fb1cee44847dc837d0076582443d89090abe44848b0911b030a371c43b915310fe230c19d806d25c24f540fc8217202617e44a39095009a0884bd09370928f52f4a5b82f7256d088610e822103f20614bb1897b26820f4c07b81372c46166488a45fb8e72084c89080550426015c280810b06760df42fd485d83aa5dca429c4d303a60a122fdc06d25c248044294551a5c251a419542d389060b4a280c7390426448402a816900ae029407a930685eb1a6c2cc863c80af084c87f89b50bf6090402a803b2c1221ec43888770426333c19d809f09c214548b9805912c62184ac1807905f60bd435c86bf0d76140408580570aa25eac84b4057922213fcab6856b028a05b444b889912de46ac8fb86d5130a015c2c5450180aa0cec4da851510c21aec01d960910f621c44b182f522e621dc667873900aa1454ac1803b00b201e44888213013e13847dd894d0b02057c149885d128e25c436a8500895b12b47dc4ccfaf5a015419d816904261fea4dac169042639da0d5c1850b3206aa4b1c51522c9214e0fc821710a52536bf0807890a73ee488d9353202517ee02a821302d20cec2fd87fbaeea1bbe18988608bf7084c0b480550076582443d887106765dd4430958321fe39dc25686b90afa01647dc83d7277d12b687f905d29ba39da0b4c2132f46503c0b4437fa62e4b821b7c1bb2c06214a0b4c21302d24172118c3bf027105a61188055042602940b4836f03f207f48098dcb1b8e5e8c030856505860dfca2b436f846205a40c480550076582443e9183116e21ec484887722a6084c256831306dd12b6bd181890076582443e9183116e21ec484887722a612b41b7c4f50afa0dbc7dc44ad8aca011c0c4815d0076582443d889110ee454c05286b91b96371c7dc81c5292212b4809812328ae0f1c18597da82d3084cbd1805500c2084c2fd8169260917ee02a803b2c1221ec484887722a60cec0308213062613cc288909506fa1bbc17888c100220a3442985fb25151bbe04c91b300363ee494594910bf7110480943138d8242520b4c03b2c1221ec484887722a6018402385fb09e6144404a809901960c2c18986ef037605a4b9d46ef9b8e372c98b90128bf707e401d960910ee454c0308dcb1b8e17ec1858313262e404c0dd973b08664bda2fdc6b9008e00ecb04887b1212026428896110afa12b4beb8fb8895b15f401d960910fa460c45b887722a60dbe0e294912f02404c88a979b2f26448a118c05504260294118911b0ac64a7439c837d224108ce34994de8463015401d960910ee454c10981f9046205740c4911b1f7208b480993b72f46445401d960910fa22dc0e282570962448c3f684ab04b219c49b0911a8463084cbd181f900aa00ecb04887b121221dc8a9887f11860cec10984ad05e217ec6e5911b1b8e37246e28231045a08cc80997b70376425436094b711820ad400882910f0606741b794528bf70bc40fc803b2c1221dc8a9833b038a372c88d8dc7046208b411990132f6e03e484a819b0d8210cc460828d27f912b602a803b2c1221ec484806104261384256911b1f7208b48d990130a2206ec8bf913b026242542be86b92fad12b60fc803b2c12) (ReplayFast.packedGroup 6 0x12ec3bb8111246d0c863fd939f00ae03849bf913909b64f5402b80e126fe54e4290939f0ff602f412083850d8e33ac6258c8d09b632a424286e518620c8465b82db06c6233c47c84b88dcb121416b841306c61b9425d44d589b613546f68def12f54e7e02b80e126fe54e43fd93ad09b64e7c9eac34b07614e7e290803b0d8e4e7c64684f30e6e241473b90ff0e322444b2253cd87820f0c19953ad8e6e448a9cfc73706254e6639b8e6ca71f1cdc84a4b87839e2e1a9bfc36900ad42961a0832c8ff71cfc02b87fb26d642923fdc73f26fe4e2c02b837301c254e4a9f87faa7171cfc852537f899e0cd402b80e106d20ec29bec34b2e41338e6d9851519c54d4e070972506e21a54111887329ea01ac2b19352a6af106caf55353a9f24f4426a9514a6871ba41b49346a68303841b49724a6070384981533b866a502c010931aa607133c1b483aaa5ef3a3428a9110a5cf1b0485152a5a6d2486c9b152778dd64ffa920c21b26714686360800299d71b04850419b8aae239a02bcceb2a7e46841788057062633ac0cd909511820a3415846b78db61ada8d0cceb099e2bf61b5834107590ac61a0931a80af015c158851315fa1cfc8884afd833600ec054887b121221fc46186c700ae146428882b12ad21b04a5b914d01d2063c9a1809b15fa0bc415a873f022a3f3a8a6c73f1d1933ae1588ceb248139b639a912299d71cfc39b91388c0b0c3c18494c283370cf419a80570336181428884430a2654fc723908d2636063c074806700360252302c519088754fc84a419b8886133c19e833500ae1444158803b09c24534b1095a124ee3a2c73b8e1319da33ac37585590a2639b49ab8e7f0c0a1bdcaa38e2f2342066c742527780ae0ac428c9240a29b55a484a419b8d3607b414b96f1099e06fc07c80a710ee45548a9819b06a60d9406294f92299066e14b91a5065614dc0cd51a1813e17e49e694049bcf019c28646058d3607b426786052eca3f5c23d87970b225ffa302c7e70fde18143b685910b5e46842bd801f0a11110e02b8335067a079426785110562379c1eb97692c4211d41e087d124ee144c28c8e6d19da5eac221878d0fe149de1eb81e5099e5dd46e5818526fe571409b4de78a2242542898519211a391c03380e92569110e0c281e505ea166422195c90c870a7c37b84590661110e0c281e50d360bd42cc87ef0fce5c9c2f243cf8622590a02bc64300ae00eca9f92a50696133c15083852c42379c73b8dc91b8a0f3c89041838d36063c074927680af4a940c186430562110ca9f84cf066a09041c2962100ad3a3e9cc93dc86b70d6c05345b799da33ac2034057854200ec8908fb91b92371473b855906b6029c02b81bf06a65e348094443899e3a3a0d0d4430b6e143a0cdc4330886066c0d0880d03f25faa952c64305623da4a9f87351ecd4a7618483650755060e32181830d5a0d2caf4528faa7e3d9a0c1c6432a7e0ac43218183099e3a3c920d123214b1cd48904e8f866a489cb108e8e8307060c3214d3783ce0bd20c1cd211a460a5cbd781e507ae5bc4187830903065ee42034d3380a653da321c2b10c8522ae3d2872a8c8722ac4308643062522ae321833d21291c0eaac85392e15190e4d095688c330f44203456d87ae190a0e6d53f26a5015e01d809f09c24904991888510f2241c05384f309e21afc35d8703022623a46998d370ada186402b858b039a22ac49f4e8f8e6e1cfca9f8e8e9faf1a6c7eb4c4b934242925c3c1012681190ebfe96288a070cfc198443fa5064c44a1743cf86b64a0a1ccc34b2d450ac61e7843f05620cf428880e909b600ec34f818f01360a2c9bd8311036e07e4053927703ca074c43b909b1f223f948a993b6856310fc1e78399031e136c28892a50d8e03a401d809b05e20c3418a869f0c2a0a2c9bd81b703f202b443f887710f6230c8aa891112120ac4a5393430682190c36094b7056a312c5c381151f710ac60fc85110076469c27a857d0bca168494790951b8e43fc158971d0aa6017cad48503051a56e438c9120a51f144c625908ca34f1b041898d1f8a264232625c54d27e60302321cd7f1f22427ca0e933b1fc90e661e7843f0c86570c3638c4b0a2203a40c7809b07322d02625c0e9124b136c94e46438a2203a4188938a8c2b1e8c3d288568bfb1d84361443f879e03a426d8c4b087e17f419a833d0762425419e836b2ab917f607484db102a1bbc120803b09c202a42a6887713422184ac1923d000636046be86bf0d7615f4338928f0bde15b430a909b234e18ec7c881d51fca50742fe89250d1110fe625843f067a3cd221fc03b1896570c279890f11020f3c07484db015a06dc9738d1d1a3e190c34e8f572dce070c7898f2103020114080843f27be4df2321c1b70516060478996e71eae1fb432152e7879e1cdc07484db25ee3d9a625c3cf09b64a921e7c3cf25ce312c9c784db1cee1a7cbba83130a2200ec0299095067a4a0c43b887b22aa242427a857d260644549b195a1030a17942d8911b0aae03040fc820b050a073c809538f934242529c6c21b03a6110496353538ab25ebc7e6435b8ab2014c43b887b22aa21c4060916f06b601e2625d2e7079e312a89dc55d10b221543dc880528861424b32850a8c87190c31e4c4b89b6027c6258335227614446e597751b8e1a7c9bf82972a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x11c6f653999146256c32c5387921213d29bfd79d1ded4dee0e49736a54b063c34f937aa34f136c34e828aa2bf07cca1c4c97837607248074563992e560206fc1490a22018406f921522be4dac1b480d12a7214ac2b19359007613847dc911b212a44848d3833d0dd64a942fd91151cda404c34c87ed13694d662898737221d4cee3f3966aa61f07247da45958b2a040c09a522387ae0134911530980ce5bfa974c05328554aa6a6581b2a4f711b409c457b8b2215ea935c30f0612101a913c1fb24d65852911c4f309e21ae42be97e282d316640b451f3a7ba242c8c188930b0a5d7407c8b8b03f258e408d51c1851a216a8d0c5472a89461e08381b2a3031104b1e47ef8c0e07b422095af03661f9c3f78025020e4ba419851398386055289bc0670a3e02643dd85eca0731064029932301820b5c81c4e7daeb639f433c8e82a17b133c1454f2183fa3c8284ec53d0c81420601d80a910f624242798879125e21dc48891552b063dd4ae95039828612448e050298b1624e40b64fe98202073c0994fe7853e052ca694fd383f658527bac8bb0d5937ce12382511a6533ae8aa8cea9be355c4a5d93229bdf014cab8854d297645ba667c86d22c932362ac85f90416565a5c6c20329651bbe36790808d5b2f6caea94b322b20b6c90b91d12d6d08c6250823c839b0f14118414980fa1ab40a486ef00fa07349b589a12ab907360e6807d0d5b052435683ce839b05240e6803b09c2027c4d080a910c2560c79a8003212a21dcbac873f0a9a1bec85188e70d321fb42f78cce839b05245c6803b134202a4ac18f35212a21e42be873f0a9a24bc851923d29c619c40b4909a829301f419a81cd029232326f6c3bf07860b220a4c0df06225ebc0a44dc583f252ca1ecc6f5230d05261888047079e0a5cb78967305920efc1ec86c30ec21da427586af270e4c940159547029132e6b99909a839b323465c8ded1bde01f41888335007654fc1e786b909e604c448281c5037607248aa8df1039a3dbc6e28fb49be300ec09881c9037607140db974d0e7e1cdc7e88f751f923f0c3f6957529a137be03e953f079e1ae409881c51e261cdc78c4ded991a015c625905c9b8b5e3493781f919d70d4c0624cb980fa323465bc3112f5d323619e8c8d19723e440e28cb699730cf419a805720623de43558cb7206606dc0df8fd30c0e11040d9802526361cdc81c4c8d867a015c81b8cb703763234b998fe4996f1c1c0984ca9ad7e325e8f9959c991b042c19e8335037607241108fe111b20dac39b909c8b3b13cc27886b90b3930c60f095569177456438c8bda8b3b15f4026834b07ae07ccbf1455186822362221c44129720cac29e963a86b70efc45d411986d64a2a03ec11900fa39da110d0911f1a5ccc7ef407d8232015c01d905d13424254110886101521ae443d887111220cfcbd58fb9038a058c03e42218232015c82e89a1212a371c1c2803b066a110c890829706b63d641b493472f1a1bdc8098221037612b47dc80a701f215421adcdc51b92014c1ad93eb037607242ce8fb88233046461881191342391a618d53f1bd525fe03683090dba25fa10ec6932771046610e8c312a821ae439b80572a7e0cfc83781192f563f32618c03b015221e449783850e6e4604aa089a100ae4284be9908d0e7e5b042ae90a3213e1b96401829889ab02a443c892f10ee45542a6843f07334d4412595d285330dac954421d843a30c2109c04d07ae0e64b1480250532465c09d4119807607140b19249026221ec35c8871112201f603e82130231087610e8c97066a0a5c19583c1268e1bdca9f8c8d070a1cdcbc68221066a3f3426a86e5204a071407c910f0aa321dc8a9855084430a5c02697ab07ae5ebc35c91970d860c2418781310eae59a40db8220992f54fc96d92270e6e1cfc2689138991b015c625d53f0e6e41ba10ec353043a54fc1b492da986330c46258b8d066a32a465b8c97191a52e422081310a7a06dc0d84ca9866a32a4a5c84410a7a1bd41958c8d004a04c40db81b2996f4c6c01082c29953312c5c68335134200ec0fc8c970aca1bd498d8733279a0cbc014829b086632a4098974d037607247f18fe10e7e519c7f484c90fda1a3c9b04ca9a3423f9495181bb0bde54b49aa4c979342323409881bb0e6e3f9a646c73719d5312e5c689a118963cd402993eb1f21312e4d0803b261e153419095010ad21cfc84d86710b3205a48514c3193420d4c10e83691e692e364d08057206d2496488887691b3556429e94b88ff70da497047638d724bd2372d3552492236226ac9a10a8e016485e91812bba4d54383825128590c862a6892f125a24c443c915510e24d549a88243285d087601d854d24464874054405780ae0384190851126fe54e426a80612e5a5d7c066821d06c6063cb28922b0f521d5c3b187a30bd217ac34d859e89ab015c070937f2a720c8425dd27b2ee90d8e6e385131b710c8602b80e1064201849ac805701c24dfc492805701c20c84030937f019a085c0fc936b28221fec01d92e706c64e642798df1226e40a448296330bf2454c98493ed1fa10d8e6e987371be50c8602b832101c20dcc49283212a7e015c3fd8321267603841b995390a424c649968241070a00ec36392e709e632344878881015a13541d98ca9063a10b4210842f090a10245c68c971972) (ReplayFast.packedGroup 6 0x37c6d489a91a1a335c44a8cf693532bec6d448b581be01b44d488b50c02336c66e8d051a5e340492481c502c648e443e854b116e36b412c83732ef5336e0a48d12916b22d46d249a981be26a227ec7cb01fa365406f83c119b651946778cdd1b4a34146a4860103764d5443b8879122224bc27e8d9900da5ca46d2860100da34041e180df19ba0f04a328d4903764d5443c892f0ad2152ca618dac9a031dac1fb86710d0a36c42d893b9293513f606f8cdd095a151c02c851709fa36b42b485a10ce21a149dc8db099f711148dc814899df2bec1e183c1001e534266dc0df001e336c6d18ce7088a343266dc0df07821a0466d8cdd1b4a34146d694ff2526072443e8d49230617d4bb590970fb636c426888030d26215266dc3c30782534457dc0df1352052245acce9088a34423e5d30d1b2903f66ca83f507f21914a6f8239116a03f406d934d24422bec8c687cb03fa35642568d4a95f737742568db68f9748846a080df07d60fe40ca8afb02c634c207ec3f507f2191411c80df07860f146aa80fd0f96350467784e700da00b401547cb87860f04a6140fd87860f0407d94d325c20dcc0078d1681f717e40fe867b0a9200bca13836f0376004c07e80fb26aa21dc43e887922a6249cb8f88b7125e5cecbc486590f96096cb608483104a1fdc28b89b7128a16a245ac3f507f2191411c854901be22d49868db91a124b841b98d0119f6336cb8c8d489a03139c1e183c500da00ac01680df037a07f467793bd1a0a146468053bd89ce19ec2a495010a224ef2677c67b19de509c66b4db9a61a037c1e183c1095a531c256854907860f0428b950129a134262a48cdf1a12540428c8d989a83037c67784ad19bd22d606f94b907f20fd43228239116a036ca60934d24425b4c4978931114621c46dc8d319a8212b46984db9a856524402c8d4a916b037c33d8549297622d4497895b2d82144428b94ad03fa36e467d54bb87ee0fd41f583f910f2228ca5d8cfd292233daa6fcd95078651a2a69cd09095a5346a618d169a035b4c497890707860f14273806d005601340248d0122fe3412a63ccef29870dcc94554c181b6144433d85490a2e14646cc85f12cae48844b081f91172457469754bba49253fc66c53bd87860f14aef806d0b4200acb88802d277a256a6dcc0df1b7252e61fb83f507d60fe42db4db98392144433d854926aa145c43b887d124e22dc8c185010fb652b40fc8db907820efc91092e1073a0e8c23b54adae2245742d095df1a6148e601b9238a72f0f0c1e284e7272d52960ef88a0a8b7139c1e183c5008a4e5aa1cc40b246e25b2a07c77d2d7539b61f0843691f31df43e288fd11f2236c47783cb2466042c0cb81f6992f03e4a2548a18c0e5ce2007c737001d12be33d90f0888b14640a4400fa7e643fc007940e8627040422297b4801f003c77b4221a8da21da007c06d01be003c4508986801f00bc04f800f0dd608841898c97014e21dc257911a862700bc18980a9066a50e2189c221062621da257d15328b612bca36900e895f454ca2d84ae8627027c375911522364394270946c84431664309802f02160c4c05380a903760cf4110973120250c4e18986991cd9516e270801328b63fea450c51100fa4392189c87f0cda21dc37583132026446c87284e1095d0c4e2cc976303b65194303863d078218ec3ed88ff21ca000c189833d0e191b8645093b68d671acc37054a38f2a1db2a4ac1f90ff5003e39b800ea927071c771400f81be39dc77b949321ca00bc37580df00fa5d0c7dc91152236058c0075493a1ca1bac06f84e100fa5d0c7dc911b0aaa554c809947186d246061a09180801f16140e384e1001e5e022bdc5af0af54fce39b905d095b1cdc256526383e61902256c4ad281d486e03e8e04a2cb0da42a844ad8e6e12b487246178a6a19022cec02f07ae013402c916500f20bc40ae92632c5112b69868737095a185c1a5851500b2037c2ce93f324363bda9dfc04927b1486ea7f921b07ae00d427984f124461ae42be81b7277e4c44ab053f380fa3bca2cec0350a2a1674487809d006a145402c807902ba4b4a256d30d0e6e12b477b457b820e15ea256c73709ee037c9f9977509594e1e9c3887aa8d30da41a0844106554e660fe94910bf24e62957c44129720cac29b92ae8c1351c4304933aa8cf145ca6e54578a2a5372a07c0df1ced4a4e11692928c2f439430b9456a67f0404bda4617a1ca4cfc98680df281e185a934c5f5037a425a30bc6c100821bac27184f71c02027c19e807d015221fc43b887b0cda5fec484870d0bde52dc39a87db0c2e4bdc739869924d1503e28a81491ded139614884e4a67f439499f80df1c7214540a4940ea8af4c34a2b851502923b52a2bc0df1c8d4cfe06f933f1c8614540a4930d1d9d4cfe98684f701be519ca2b851500b245fc99f942aa8cf3a9470f851500f951761a094b8a8af3804bba807ca8a7106c17f540fa61a3b128c0c60703c24602981c33f26054ffe288965692fb25f486e536ba81e524206fd3ff01be4dac87a543986d22362a13c5f903fa06ec04f855506de029c0098877124e5d243898658a81f5e244548960a7ff037c9f9c73721c94f7e52882ab14b94f661a797bea7ab347c84a40dfa61a037a9d6c513221d037e9b580df1e16037c39b8ef699fb33f467d8406a73f)) (q (ReplayFast.packedGroup 6 0x51e46ee8ed48c87110c81b8d7d125e21e46dc924929fe32e47c844439afa24b48aa892f10f235b43218fe51bd23cd4029916f06a636e401780a926aa0cd40db84429bd3151410b8ed5005e02a4b04833520fa110407096188c8735f449691550dca427c3218ed52ba2377679a90891b034c3402a46439afa24bc43c80031b0635fc01780a926aa35a44a38335036e426c7c8869b0b32344417a86432ee12536018894c9afb35f428c90889afb1b9484f8d6d2da65b042b4909b206e19c433c90a31afa3b540f587370e86428483e80e709b64a148d38287002e00b40ae81f9249634cc79a4d7d8dca427c6b685690cf2428cb6090371afa4d540db86e5213e5b4c84d80030e6e42840278d2c9afb1b9484f8d6d0ad219e485196c1206e1cdc3a18d7d214241f4028805328163cd26bec02f10f621c403d82f110ee4554372909f1ada35f46c087370e86428483e8dd51e6a3494991820f041a56126eac0e106e64db26dcd2b31da936de02a80ee9b6315843964dada12a423443c892f10f6242443b891122aa35b401f93d52a8a56947ba84f29b4b183427396e09b47228c8aa92268dcb1b949c790a08d8b1bdc362495983ba25623f4c1f52cc51a3ebac90888b5b1a3c30093b9100616b43f497f68dcb1b9484a4d7b8d6a0f62372cd7b20fa158439f86e5214536662b086e49b0b1a5c9b04d7b8e8642526b6cd6d1e6a153484a4d6d9ada01b484a854b214236647238d7b1daa492c6c24d9999d242226bdd0951af6361602a90889af711148444d6d9ada42326bbc1d9026d35b62a390949ad3070c9aa4d638e7a428235ac2e70d6a1b8a6acc1fb296520ae41591de9aab0924a9743038792237418143cd881e04541e64d51809a0f5c1684beb8baa2faa6a5cd4b2eaa3b226a5cd4b1dfe07147e04d4b838e07247544d498f9210da6a0c1e3284913560e180a6864300bc28b8321066a135269dc5170a8e54020a9c57902a60422698c04b2a3534be1a194509a5b1a64b444d2580a65a6a690c0fd1b390f0e1e183c1067e0caa689c737023237a2688c1e7030a5032686c8a3033934261df83c523f134162a693229a0301148be4cfb8ac24b0a67bc3bf078a01249274ceb87860f142739666914307544504ce981be0152673c3c1077e0d3c6734cdd87820f1466e4ce7899e11d266fc383279933760e981ac99b319ccb744cd787860f049fe40fd8e8603f24c7c56505864a6c06945238d0200fc4c785850a46562a459c54724e90736021876b0ebe0f0c1df83510399225605b853125f9222e1fb83f507860f0419583310dea0e0a3e5c517285513f63b5875f07860efc1a6804b039b1b0c16840fd9b2a03f46b18d210a9a07343e581fb03765a4444584fd112a558466e44fd866a0f0c1e084fd11660cac1a98d69018a455cab048b3866a0f0c1e08039014e21dc675832a91170fd41fc87cb032e08d40e681bb03f61534055887710f245548a98155125e0304a598009033a17bc4458569029219c46cc93391b49222e0e687cb037602ac44a854d03f621dc8aa80c10002014400594b310fa22dc43d890902aa222c46183f507f2065c11a88b3008e01142888cd919be36a466b8d3c99bf35b44c38d7a99af1b04a5b8115056522ce28888b319ae0e9404c815d19b3159c12c4cd7938a4962459ca2724b122563e581fb039a06ec43b91530a9a45540608009033a17bc02894b310f224bc0aa969119be33a4b94854d0ad2052468047cb839a22cc3e5805f09c622546aa49c38a26052244ac54d01420f041e289a9036e02ac43b887d22aa460c060943d03f2339c0da8cd911291f2e45984f7039a0cd41908335067a1f2c27e81190e6e36123e5ccfb19b90c86052854d00e600bc28b80ed06421f2c2b48df326a922ce6aa88b3039a26a40db89c310ee455466b94b899b317bc340929699af0f041e280532d2250f40fc81b50c1a37824e1c1b724924d540ec8cd8916722cc4e18cd71aaa339e1e083c51149335e1fa83f9294e08f24e1c8b31a9607844d448b3839a22cc0e68da90a9a02844e186c128b64e5c0238d771a5a557ca5385f11af5270e1fa83c307f20f041e2945b1386529c11e81b50a7a0d0419849c39aa2508c69248b39b320d8c0a441cd9a26073445989a91aa922ce0ee8d548a531504a3a41cd99ae344c1fa83f9032e08d40fd854d014207340dc80f913861a042fa944b2c2a003445391530a52253c45949c383f615344e1915528f252cc6738db719df010c9cb49c390da24144e18ce700864e5c6db834f09fa368cb6f8d769387014c0b192eb1b4507360fd854d07860f140e680e5008627144e1802b00a203044428afb27b234ea57dd2ab0a9a028434081bd0bea23a4459c6fd0c4d07360e68d3b19b633620e6c1fb0a9a01246778ce70d0206f42fa8afb1166253c12c862502ba15f40e64cef9bb2336e2a681fb26a22214955805301421a040de85f52896189c00986fd11d1335e66b83c307820efc99381f5069e11d41d1832a82330f0c1e0811899af0f0c1a0931b0e6e345a57dd15522a6489a4d4c3f507f20f041e281ad29965ce244ac3c1078a35449588dd48f9700bc2a6887710f645544388df089fb0c449cf40fd9ac61f2c07e8d9501be13f444a89a919b626a466e8d051a5e53746cc49a9916a337428b8d98916b14648dc4895916a) (q (ReplayFast.packedGroup 6 0x32c4995489885a57ec0459654a907082c850539583864e52311c5f10ce616149ee890512165b3c8c186fd0c4547fe0c780670a3e47faa2dc8792a41509e10185f10a9a1a04442895b2e1a031245cd781038e255c45c8258a84b1bf4280540780a658fa4c8c0a122aa239c06085ef13213b568ab943c8e2300eca03943c8aff1c4427f447f8a8e00d428a805923423b54497892d1262241c488887109e255b403d857f028a106423f85a6a81300d4a049282a5e353fc0e492f0a80b006c9cd4afb8a9a07eca2580c100262bec44253fd8406391a997c54d120a24248aa8911126252ccaea864d0ad147068e08332a5f30dac97c42dd85ba00aa98dc7730f5d22561a388949bd301c43599392898b1b0498d430d8b0a18ca15ac2df07050abe3cb82d0851307046f4423b8d1a18042d88987267257d4037823a8193063cb288315061a0a24112821f2e3a03249154289aca2063c074887305124cbc26280950b0648aa003c2b5000e0aba9f8c00321920bdc73f53ed8d8243aa607cc0f0e3630629ecc14b233b197c11c43b3a33a0eca9e6c20303f640824c0c9810f5d4ef63e487f693731c5c3fb8747130626e29cfc2ab00050fb61fd83ed062d368e2a68da32d7d4e5601d84d5240b5be40988879240a4e529ced4b329d246829cac92f234130ae483951681af035c6754231a52251940ed8c2b04614e460dd815510ee57828eec1fd03764774af0538f80be4bea9c3d40522a257429bbc60d2671490634a860d24814db602c8ed4a6c350049aec53d26cd4cde04f85f10aae557a98dc33d0d1d481643b891122aa3dd21c0c09b012e0194a37410f8022043a161c381058515d62bb8575036531ee26a81c32bf131d63c9859f0ed2465a4c0c9810e8d31b697390f6897b126c137823c897312348d743e1897a0f8425c4c0d8eee4814a4f4c07896a47aca4f4c05980a31b4603865318f5301663a8c050c96303263ac64d0c9e31d297dd6c129d250f2975c3432a0d45c601982f722e14b9617b8002a2831b04001509583fa425226cc69f09b1355620a8d54928f00dc4a34ceb99d64502256c24109594a7619f929ca5bb1d0cbd14fb7809a3eda961c7432edd462e018978a8653008c19446918d22462a673c1e919cd4ade0809488879b1e0c1e652b1891e35222bdc60f0af5140e14b8502a537018cbd84df18dea37c294bc41b2afd09960a582649ab703f46ad40c38aa6030a949c0a3272149d601e9336a4b315849bb524f83ca5bf291cc041256d1f3e29e87cea4431f4c29f521f81f20704a4751f385ee00bca0f88c110f6002cb4051dba3b655828dcc7fd0e5146a6306822d253d462e30095428d5b455448886aca2fb00eca1951378202075c30681f9035d428e28f9214a143153402994eb2bb9427e07381e300924e0a09ec05f10061584397872906a61b3c09e509b8aae02848aa88e7001a50f284ad4910cf606e40b192e489b313649f8508d924e595a844c4e32ff542060e1855903f64d7443b94fd00020014a25507d8a26420281cc52b2729368e4978da3125940de45193b682bf124420c82d702be462a7f2c54103d64ab27c8c0db00a92e0e178890717053cd60f193ba9dab151c28b94fa894f1ca425387d49c8f1564a544c2b80de04142848157185537c61a097029bd300fc8f94ddd80324e726dcc34525f536b62768b3a9b07072c8754d7fa43257526bec52f0a5656a4b0695d49adb119c22883309ac75f641664d1f8032007c04b4cb98042006c04b4933894a0e0a372c91f13391a3e01d93870159190e10593b722a252ca001c0032129165e03d9039285d165603886b288875d3c0e4948312ae000444094fc8627184418942f5806e4fb490f8946835707148ee92488007110c72381ab1fca0bd40018ed52c5e0394aad40038886391c0d58fe505ea50ec7c886e5213e165481b867b2112181c6b680031b0635fc6748f3504060714924923910fa36b42888737116e019c2bd873f2142096c85192dd0aba4c5425586990f6a142c39288568b2b110c72382f5211206ac7f286070006360c6bf931d0d36075476a863b0afa165c2cc85911f22165443d89092b4a347c96e90a100ae1ce483e4595a1124c7476a803b0306582483e42f583563f942218e470dca427c6b6909b0ce60bd484486431daa00ec2ca903725b20adc2be908d27aa5594aa245958886391c17a90890c863b5401d81ab1fca04040c480450dca427c84d86730be253f40e4887d230618942be979485eb1b9484f909b0ce617c40d58fe50886391c6b680031b0635fc7c882f51daa010c34785950c4a253c8c189330e6e428465c96d3206e14448448d1f0aba566ca558f3499730744a124595800606dc0e39425206d0bd67c886e5213e426c3478cd883571b9484f81ab2136190c76a81c30886391c844956310ee05546748f348357190c76a84431c8e1b9465c9037031e1a6c17a81b7037e3e4402281ab0b323444301859501fe0f6c8e791370b72179a17accb9206e110c72390890c863b54372909f0bf2558443b915302aa3cd406f806101ba41f40f38f9127da07e406785651ac5079e8d481e71a22119417a4cb98c863b542218e47211200ec372909f0bf207f41b78f8101ee457c7c846438886391c00194752ab5110e372909f1ada35f44969155088640dc3218fe501f6) (ReplayFast.packedGroup 6 0x113423294dd07f6126c24c84c3180a3bf46f34c058cd230143a0912a87f7537442784dc8123172c2ee83ed08c611945b183fb29ba024413384c10cd22c8c6eb835a8123119422684610bba172c2318b6307f653745a38c6107da108c04480b31bce0f5c0ca809127ee30d41ad849b098619a459181ad2bd6406261ac33b1a1d2d1e59e8b45166e2cfc9bf8d23168e269432594c087f7119423185dd16c631841f68461089a108c1fd8c3501121374059881518de379c5a08c7d968a2d0c691877918f326ac4cb87ac98df0224230842307ae0a540488194986b0fec23284630bba2d8c63085cb07da1184226842304ce134c0c28c3518de0cec77f4c6f967a2d1459b8b4316062cec59f8b1b0f8a20a4a9d96a92d6d30d64bc80b907be14ac29787590cce203c5918c3498ab31fc6318c5518fa31dc63787c50eea579c41487e1127a26b2626cc4d29a63202630cc79011211942ee83ed08c2118c22684231986000c6308073032a04948648c3f174a0aa41708b68998731e4044842307ae0654048925e98c331846614089884604ac044819498c3177402a8c611ca203cc5b14c618bba02346304cc38bba392c855808d16c531e62ee83ed08c6119413c8c6196c643225f4c33d24be41ea5d2ccc317d10ba65d2829b05d20caa170c31705c22e9261fd4ab187e355c63c4c3f8c42187c6304b69987e2da430f861b174530fe61d8c3f0c3a2eaa9bfc8291036321a6f3c33b06723b426b2d33f06264fba5d2c29b2c8e0cc25b4cb691749355e30e8c689a472d1459b8b430ee25aea5b3c53900552d7e5b38b7d09da2d7a65cc32f173b126417243ed88c258342e9846508c64274226957307d916de24d84bd01be13721f6d60d0b8e11841f68cb908c6583422685b71aae14bc0d98b9d0846583413e83ff1a45355e21184652c1a09f42e983ed08c232e42db83ff2de62e74691c69909b92e763d3827d01be17746f38d651b5634546ab8dbb22fa348a2dbc4612c1a09f42e9846508c6427422684230d322e742db84dc9973010cadd4b9d8846583423284630ba60fb42ee909d08c211341df84bf06b64c949158b9d01060d925ceccb90661185e9bf8ee48b6f1264197429d89d60efc1ad9325053a00aa1f6c46508c6583413e85d30c2e19c4230844d084605741df81950bba04ac09283d728ca541c2e386990d1a55741f685b701ea137424c80d3290516de232846308c2583413e85d30c2e108c2ee8195089a5194a83868d2aba0efc095812507ae171c34c83ed097e2e74338815d0b6e531ca41c0032b52520c7028ef71dca3a640199614a90700e4b0c81bb1e52413471d906b29064172b0cce2f2026400479196158a3257ca2dbc35b0b6e378c6b28dcb1a2a03ec6ab4b9d81da0e8c06a92e100d62fb41ad8b9d1aca34540dd8d5687db0fb425f91490a0e0c745f682dd0752274a1f6c3ed09b9583623184650c7a02bc2318465089a56cc31f96038a6236e2ad9c53d1b710c2e1858294ab3721cc6a947f9ab661fe28ead1d52b363ae40e48fdaabdf082c7d0559bab36475297ac153021215dc2f14de5808e4bd404b4d538f461ea45918d531bca572eaf295caa61f4c3c7bf48b98cee22e2acdc1bd03863b22a61c06b2b352d8e5b194c2abd7572caf295e916162c3c58b861b225d57a6af481c303823aaaaf4cf03037e3f12af2d5cd2bc206645878829162d57865a988291699573659288291655572e58a8b5103322ca2ad7cb0f10522c52ad4cb0116220aa4581559b87f6100cacd55a19d86071c751559b85ca0342a10c1cb2ade508409155978362054a5f4cbef17ba186c5f44439891a10e2ac6c9ab132e1ebaac5c64f092a5a52ac2ca1f005555fe509802aaaeb023413c80f4aad32c2c3ba8b14819b018406655658e365522a8bc7750ef62fdaa60d22d2c354d5e1c39356a95b106cae34be597ee2e6c5d58be5295a2f82666c6770ce640fa662c189062d185e29586169987330c30e861f1989330e661862119993bf6a8b80ba986b1d0c8894b719dfa3c0c7718ef3164619e42e595cc912b012c44a4b63836e2d8ca604b69986a188461f4b2d8a5614bc3354b2396d22dc4596864b16452dc6326864f16e1557e2878520aabb099c24d8238aab71264174835aaaaf099ca6f436586ca0a6cb238332aa8b01c42ae97f2aa8343dc0a48f0caa73209ca75552f9e9a052474d538faa5a54bc0a4904d21ca43c49c790daaa5f3b2477b8f05271e3bbaa96c0df1d32546e0a48f48aa2f14c41974295852a0b32a8ac52d0a7218ea9abc2d726ad540e3858b16a13b14c484e54fb8ca60f8aa7bd5bf1dc953d63828bc096d32de45b48653164953ae5fb881d17f52fb625d8bed21b6145c87254df89365342a6ec7a5093a0d6a17ec41b23c60bf2a69c4990f4e0bac1ad54d1846a4aa695481ac85db0b9c17654cb8c42187c56242ed85da526a5f6c4bb1cc110fe017843e97cf186c8964b638c42187c5b14be3a22a3bfc88289c321d52f5e39b912c973b2f5c3848bb2972f378c5cacb95172e2f8c3298bec972f193c3268be6972b2e5c5ca864b1739531e035836d0199530ea608b0f0c362c2aa60cb1716ce18745bb54bba97642c439b90a8a9771d0c39c90e6a95b051c20d8940a9572ee45e0861b176952a62e5850b0b71526e09596d485bb0b8416e493385be)))) (q (q (ReplayFast.packedGroup 6 0x2dc65ee82950256118423180b301d602241eb808708ca3b0c5b88ec5031237ec28c8bd597aa32bc3108cba97bb118c075846504fa2d8a5b8cec30d823afa335cd030d82341a075c089052a04ac04383ed08c2118c33580eb01662dc47714bb3ad7a4cfcaab93170a6a14e4a614b719de60624701851916b903ae14a818916e219ac14a83d7010e0fb423080eb1f2230147688e0317663b746f382f7183d2ece2688f030e7e3bca075c279052a0494095808707da11842268bb31a1e31840754bb384f20a54095846108c6113405d853101e60e8c1974b7187da43aa335c29502560f5c092808707da1184231844d084619ac05d852f267e2dc49f6908496e302ec298852d01663e4413c815d0d8240cc8488fe11e6615340fd8b711c8a00d428c8d3296e335e40408cb88cd73b8c3608ed0852b021c1f6846108c6108c14a866b032a1d745b88efe973b317463484ed18fd2dc614a846308c2119459d8089084619ac14a819508c611843ae808708ca1c245af95a1162d2ce625f90d4926f24dc7568e9e926f071c0de8e9c8cd70a54231846504fa2d8c26984c104ce133c13e8295010e0fb42308463089a108c1df8937173a3b746878de7257636e41bb85370a7a1be4406866b16e124de1338295010e02241f6846108c6113449b8ee3167236b45a04937816602e400c852f036624da5cec0b3190202e23aec04301650a562118279032a020404195fb010e1d7414a84bf24be000c19c8b9d1dbd0a562118279032a020404195fb010e0fb414a42e78f4e534c1ad82e706550a562308463173a345477f8ea91dca352c1ad8585052a53dc5ee4b9d88c2118c05d85310a5a113492f832f06620f7c012875717391d762118279032a020cafd808707da1184231844d24be0f7c3ab875d18b612641ad82e917664acc0844c5b865e14c405d8bb39dfe3aa47728d4b0b0a2ed23fcd68d2d75172e24787f8853b5aeca9d87bf18b5021e04483ed08c2118c23284ab02ba021c13c85cb053a02946a58bb298df31bc7d281c5209531be0e481cb1ef92ece5d98bbb17822ed405584ed10fa413487588b70c360972602c08b16d70ea418d429d8b96021c13c80a507da11842318465053a0e8c46c91d516d50a761eb85cb010e09e41f6846108c611945b58c0507b60f5c092812b014a118c226842302ba0efc6ed8003219247549f691f32d7a359473f849b053930160e48279209a00ec054887b1212000cbe994b70c4231fa5bdc0f519d203c25b5d4f51775172e2e583d7169f0cf400145cb810e09e421185ca91ef00dca1045cbabf60654041833d24be000a043c08907da1184231844d08ca108c602827d11ee2cec04381950b8e04941eb8b6b03922d3cb5e95572bbe0cec19e902b205a38cc4c4902e810f1194231846111ee2cec602827d0b960224043818916d607240e5833b1ef52dae58b870b16212d3e19e937a96772d1458186211675021e13e818908c2330c06f84bf070a01cc1f68463089a108c1ef8b4f0eae1dbc00c808706b64aa416a8f6b162a479458040cd893612640664b4f88c20efc25f8cc307be1d5c9158380931314540a448f7980a09f42e580a507da1184231844d08ca108c63e8dd716222dec5b28b4f16fa1dc43e2833b067a31bc2e3819513122dac21d88f311ee579c0e29041079e40ca637c3ed02560f5c6378d569baf119422684610b961c1c63ecb4316822d144138c7c980b172c2308463089a11946028c3f16862d045a28d23967e20a46eb8d22980b118c2328b631809375eb4695509ad736e495d8d6b24bd2fa66c98be91b724aec6b5c6f509320b7c1ba83829aaf379c83d4cc386223792640c01b2c9930162e5844d08ca1c1c5b98b7b16ca2d3c5be882917c71dc43e296bb135626944cb88ef1cda571a59ec12b18092cde226870b16f62d3c59388290ee21af63e284392b3e5aea2e5c4230b961af40ca8b2389a6473a49bcb3916822cdc5818b3b163613b40cc8ffc8d7b119423180890bbe2f8c5b185cd0f460fb4230844d02160f5c5918b39167a2d045a28b3716762cfc3d0856b0ef20ee43e284ed02e6421449b86bd10d52c8e1eb8125025602941f68461089a379c17494dd06b6126c25f86691646431a5f1c5cb0f461184226842304f20654095812517c6318625f83fa97c7172c13c80a501e9172e3c58089084606241ef80470b96022c92f45cb88461e2c0c483df0f4611841df8de5239e130cbdb40898bc20222048c48f0e2e56d2044c46308ca17746308b630122133c044846108c6318405985cb0bba0fb4640851f17c5320664084cf08460654092846108c602cc25f83ed089a119417494dd06b62d1c19e8d0e9903133c211819518df0f5c0928461097e0fb42268d7907f5318604884cf011217740468c6108c2133c2118195024a113425f83ed1bb60fea630c4cf084606541eb83a908c2118c2328c3f174a2da462ac2a900050fee174835a812317742308463089a1194211809104f20234044819507ae0fec61f8ba5180a0c5c5b482a918aa137424c8efd2ae9315613c8423011a06541eb84c306b655d40798f911ad5301609282e887f7024413c8423011a06541eb810b011231842e585dd07da1184231844d08ca0fec6028de718aa0c6c9f887051845301604680bb0a5614b417680f300d6557a1fdc46108c6) (q (ReplayFast.packedGroup 6 0x47c232871b0e2e12f4a568c9329a6334225ec08308ca108c25e8c9118820b0416f831701162dfa25ec3bf29a64524614449391de48b45be42e188ca11342318461023e205442282e109262efc5e08bc30ee21f1424784bd132648b43fb92450e2e2ebca698bbc897b1eb45df449388ca11342318461023e174c40a884505c21c245fb8be117f6545c1af89930f590d7e3e4848f11de48b421a87f7179e1c5ca698bf485cf2efc94b8bc085c30b845d8409188c6113423284bd06be0244170c70917a502462618461089a0b9c1af82e1108a20542e9811f08c611942498ba9174e2e8c5d68bab0eea0242249c35f108a20542e9811f08c61194249951717be2d045f0449389265abc4c98995245a24a4b5d8bf517f61c5c24793bc89272fcc5fb809117f110d6245843686bf2d7c5b488f5097a211440a811f089a11941af8ca5194e0fee1c9841b295a264c4cd896f119e232c4c183fb1916534c65182d90e2e1b6418287470a2e177464e43fb87261c6c16b849306c10d7e5b488f5097a2114261881504fa047c23283fb11de48b44678b7d19aa52b41c9899b11962e5464a82d709160d7c21a80bd032e066411a8c18972b047c232884519aa12f41c98af909a2020c21194d319a60b64a2982a1237604ac09286991b260b925bec465091e1f2421c953d2c361fdc0cb86452aba303ca698717182d0fee47a84bd0986134413e8083084623141c983fb2376065415080730d32364c1ad82d506010fee23084c309a2113409581250d32364c1fd4b6991ea211440a85d3023e11342328b5f1942332c6648b2313265aaa591c7c911de48b421c953d2c362c8c6094b5f8e1212f25a0c81508362cfe3b8958d2d7523d61708845102a174c08f844d08ca23d461c8c3d185a30ec24787712b6a1c5c38d8c3729a6309a170c4bd09861344041846108c6113421182c12d0a04ac092869905c2022c59f48f5897a047c226846511e92cfe3ae82e906b635e46c983371a1d2cdea9e961b1647065c322955c91eb211440a8693164623d40cb81992aba2ffc5f18c0096471c2461748f591ea3114623877516231f1463c953a91eb54f43e488f311ea265c4d7953b188622b63ba87ac897b205413e85d3023e020c2308463089a11941f696850d3212f46a588ac853b1dec14e48ad977e2ed45e08bb1173e1dd43fc96ae897b108c13e83ed0d26177423080832d0a46ec16381950f2a118c22680b301764b7c040852d0a5e12f4a2f81b102121da436143ed81060f5c363411f87da020c08f83d7111f1e5422691d90d95172e24e880e87db020c3ca87a3023e04941eb830b0256108c172c4992ab60b92185c4eb0d95047e041846108c6113421191bb058e047cb0180ba823f108c59180832d0a17642ef85cd07da19ac23184650c7a1184226811f239e205418585cb111e22b22e5cbb517722f045db8bb117861efc8a7864b0b9522b645689378e122eaa456c3932191223eb428c3f16d20e4c857466b893a210c26e45738c7a352a08fc083084646ec2f08b23032a047c5bd83ed89a2473a185cc6f1d86524c75142959ed624dc75b8ea703723b1a08fc2c72d0a1e8c230844d012e556c95d40879d663b8c0e08ea28107021c2ec8087025a02bc1f6846108c611342118083099e12fc2e081950ba6037c14a8311299253741ad93f72552555c3348de323aa2e52041c087025a1184231844d08ca108c041811f0ae606542e985c10482099c1854575828e1934335430b861615d45bb8b5316562dbc385c64d033212340a3866b842222bc456894511e2169c3a784388aeb187c5b9870b167d15ce2318461010e02bc0418b3b025a0fb4232818f1a960c2e588950316050a56023830a823f118c2308087015e020c59d83ed089a108c1df811f052a15cc5f48c351ad515ce14a811f08c6021c0578083025a1e5c1f6844d08ca108c02381950b3e174c13384d30aea15cc19d90cd2bca3fc22b9c46308ca2c545c08b3716e90a560418294823f19ac2318461010e02bc0418b3b07da3b741f68d0f010e1e5c057857d08c2118c226842302ba0f1c1df92bb1b721264a69955b06ea0ddc29b86f70df20d6c74a8f010eda0b7c2ba857324be3adc287802d01f23bac08f929922aa223a59dc04b016519ae0418087025a02bc1f684631f320a5419d93851d4d0a562308b43168211945a28087089a174c69140eb90522cfa041c087025a02bc21182792bf60654041925e811302247ea8f7c811306f40e38f6c810f0224226829508c2118c0958087017614bc99f866b04f203ac1eb812508ca2d7c26880db2aae570c63680030d821f7c8268b3b200207ec5cd4b5f810e19ac13c8b5f01e63e448728b718e8642ba5afc18905292cee82681bd20010226043846108c60a5409580bb0a5619ac075808908ca108c1df8ba517aa062413c85c717da141caef85090f4e03cc25f944291b314bc295849b093a19ba043c66b01d6022414a83d7010e0fb4230846308ca2cec5af827916e20e8c46c8f0d23aa1f7c5f74b719e1a3b7c00187df067231fa5afc4d11dbe000c7728339173a318c3108bba96770a541eb808729ed19ae0758089052a04ac1eb8125010e1184231844d08ca108c1df80b316e22df43358bb317ba2cec3858b5e97bb3acc0de950316752df623180eb08ca2c445b2862116f9) (ReplayFast.packedGroup 6 0x20c15d82c7010200ac08380cd089a047c17382c10bae18f4046881516c6352c0d8cb0b16022c5cab48b15160e5aecb4694ac820f0334226846308c2020c08f809105ce0b841eb8081058e0aec1608795077e041c3578330820f4bd4083809709a203c43b686110362032c95d429da0863334820408188460b841eb8083058e0b0417380cd09860244231844d08ca0efc00f80650102018499294dd2aae4aa43d48873053a2e5a173c0830f2a118423184230eba010c05d80810a5a0b9c8dd82ed0d950b9e2308463008602ec298844d1b7103361af80cc835b00ec91284f4819b0b84230844d0902108c066846308c20b8459d81ad07ae020c16384bd0122113423283bf053a4aa468f85d70ae50a7614a863d0bae025c1c08065053a0b9a0d6c42305c2020c16384bd01221184231844d08ca0efc17e85c10bae0d7c06680971a3e555c03281ad29ba19a424584bf1aa60e02245c4dd0903126495d435f88460d7c170443796ce517c21ac4e90a5a18fc2cf43fb943a517a1afc44d08c20d7a17ec42305c20f5c04182c70122047c2308463089a0bf43ae80bb29920234040852d0a5e13742f1945f0936565a17ec42305c21184226835f08460b8404182c7097a024408f8463077e0bf424c84dd07f61444aa08b1510662c3a1fdc5e30f520e0217ec2e1054212f40398091023e1184231846505f9033606f80cd09b90bf65828b01162e55a458a8b0f16060e1c16b882905f90cbe362832e862f1e94acd42e18846020c0c491ba8123020c04882c10d8d0a7614e81bb037e34aa14ecd27038a351a048c3170846113404183ed237656cc211846308c209f404883ed0b8e020c8dd82c7032a0b8414e8295089a17740d98d1f06bf0c0495d4317889a118c21183ed010646ec2e98465213a36e2176c6b129350b96092842301061e541eb812b06160b941eb888f01050b9e67e8cff037233e2170c75d01ca56ec05d84dd11b21a8214ec2e1053a118c08f842304fa02441808b14853b118c14e8465126e1194231811f0ba60bb4211809105c20a74226870917a60b9ca9c8bfb2d5e0d7c4c942e784fa126426e85c7062e20443228be485c3118c1738ba108ca118c5e7844d178a1f1408f8bcd0ee209f4048842305c2264c47783fb070a1374240843687f7174c2318bc7023e2f342328bcf0ee20b844cd88cb1326106c3cd844d178a1f141dc809101061e541fd82ff0542171c5e4856b10d61a8c36443fb88ca118c5e782d505b253745e58bd10f4e205c59c835a85cf0a7404885d3023e118c226846508460b9a176d5170ee22f82173c27d05ce137424e82ec86c35b8c8d842ed87124354a9c94eb10322fe2173c385097e1c245fb8bd317c22eaca8b82d705ce264c17042e7891623bc467843525620d843de8bfb0e1e203214ec09104fa047c2308463089a1194211829d177e2f045d88b9f0f36106c5818301175e0b9c1768992860312641d184dc85db48b41dc924509160b5c5e188e30b8e0c5c5db814717250b8620d87b0853b02442e9811f08c2113417682e1053a30746338c51252e1dc441387f8853b108c2268461023e09f42e9809105da0b84041877b053a1274a6e85c709ba0b541c283170602209c1fd92970836266c4ca88cb23ee24a417f96bb0542314c8dd810b2bcd0fee60d86bd17f90c0614e94dd05aa1dec08f808308c211342118c2118ae31c41dc87c50f4215ac605843911e6232449186a307f646ec0ca82a100e60c021fdc7950db10c5e24e827d0cbe16dc407955d0626065214ec77b023e1184226829d18ae321c40c848f2b6a1c6c38b8c4c853b209c14e89ab134a265c477922d252e309460d87bf166e10e45fe42ed8ba6047c230844d08ca308c6428c6918b2106c3ba82ed1912207424989930f5d0bb6232827d0ba61184634811f190a1dd420d8a630122108c3d2849d29ba171c26e82d518e60e148f287b100e6264c0ca85dd12de04ac09282ed18ba0b94641889d189d0b86309827d0c4230746338c51252e209c3e2899311de48b421c8c03166e31ac32f86a08123174c08f8461089a2054422809105c20fec31083170e561e9c3848c1d18d6319c6288c65252e123c38b969713251cae18b809105c20fec3108845098620542e9811f08c211341ad82d50e5601cc38488f496474a5c20d91ee91eb30746358c6718a24a5c20d87bf091e264c4cd922d11961fdc39c83048e57130c1ad8461108a134418b809105c20fec310827d0ba6020c3ca8423032a04ac09283d706160b94176872b0e1230746248c6b071a1c6c869431789a2020c3ca842305825a140958125097a0c5c18582dc897b020c0c4968487f7211426188150ba611342328423077e0fec6508ccb097a30ec8a48cc70e2e1cc225ec4650ba6205417083fb089a32844228ccb1646264c08f96ab19910fee4228815023e11842268465097a31646528ca711ea0fec61748f588ca113425e8a9b09a2020c21182c12d0a04ac09282dd198912f642284c3102a09f408f80830f2a119425e8cd50eea23d41ad87a70ec2334c36c811f08ca33542308c890106108c8dd9685032a0a84623807307260b6417e48f5823e119466a84611912020c21182d511ea5a140ca8c4700e60e4c8f248f588c2113459e44bd85c2211426184d1102a124c4c984bd0e611b661eb86ca897b))) (q (ReplayFast.packedGroup 6 0x32641cd81f9090e09242408cb10f1217442df87bb196a32cc3348c330c9a124c66088312269124e207954b02222f642398c5f054e0e4425988fd11b625143a483c88903473c64c840f0f06124c2c7439b8286051c5c785cd19650b2e8e78c990f461264215848b237a1d7c3c4878719620b2c619839f05be1374203831929f2090409f82a1079a2e3a165ccbd1962330424c8c9905e20aac00182cb0736137423384811fae2f6431081171f812db621885df237a32d44188cc096d35a944c94b2b9656503a25fc621097d2d9e30f96ba96c7120c8d74b5f8d3e473a5acd1b1193d2d4640a884d109232d46608b5116a71c2462f4b518efa119c2278bd9193e187cb5d89ab11b65a7457f8111171e17646584b4d890a12d25a5c2a723bd205e214881709b92d2616c8304929330cc1d48b60870f0e1cb5048979666225c0b8450fa886143a2d5c78909150fa63d083e9129216aa5a3cf71037e3ada5a2d45501a92d0e207969c968318847b84b3f822e044c4f74b3d8332091c7ed4b3b941228341558a1e967348240df8b391d85022614a8f9101123e9482581b91ff91e063c082ab06052ce60dc8eb296671e7c5994b378eb2122a599c2db012125d64ba86d4966309e48b34b2b9356265ca4f42eb8e520bac39747158d6a1b8c275802a8e2717c42a680a10d02509c96587150e260314b3d86589653052caae4b25aa7e015211dc93504750fee16f83fa962f00ecb04486b84460a120dfc86b037e2c5c7174b1d8d3a5a2258bc1bf1626404a58ac51f0db65902589cb0d038a06fc7ed818316092c363a1925a90d721ac8fd4591ab625dc42c8933a96170d4c584c3452529141e3d487a70a0d2c1eb04915722ed2c160e581bf203521ae0df886b0396406a580c74305c121ae0df8b01038a06fc7ed869b160a01cc05281bf006e07147ed8b0701de06dc435833b1fd63c742a6932b120e1c1c279486b80e6029458380ef015221e44358f22960f01543a18fea960b06fc580814920012c0ea9f8fdc960314648004aff822e0f2a414c8290c36503a216c42d085e17aa4ddd27b026926960f792ac926f107c21382ce9247115c19848f58822303246cc3470d8d233e8bd8006913b151c28b94e28f8319f46464755829e52a2197d1f712520cbc2c446a78ef21f043538754911f243c04e890522aa37ba435c54d2655205e40a91de9023039c79a40c98d2a03223fcc561120a4d74357479b80a6153401a85192d891cae08081d7009230aa385c7c508711b1610595d10bf25c5a35ed4872ba11ac6ae8820b0bf203e468688848d5f144c4828909280224c433891a08d474d6c97793628ca75ebc07f97b68c23054c90345b780e21b742854575867a4a0a2b9c0d100d20ebc7ec926a833702840cd416d822205b48f3949e897f045c19b44bd849e54aa249d1cb242510de41b8436891710ac901448187ae0134bf34437882e094ca9495c6884712949da43fb894a5eca1e6c3cd2396163a1f6c60b0cc90f16329849529f65a544a489ba834f069c1e1c0cb046d05663c5842507bd02160ac80848703050c125858e86bf05140b7435b828a15ac08a85a9239a05ba19bc77b0796237c434893d135e162c197c74f0fc10c7e1eb8138862f145427f42ed8dd6156449541199b8e365407e80570e6e0bb408c42fd80a65312176c0fd19ce3652174cd0b19de36ca173c5f10ce64f0a172d1571a490b866ca8d131b8d0b1e8aa95d085771a4c93241b1837607ec57f412d8baa173c42c41198232345a095c369078504961fb83eb063e5eea08fd21d2505041e01780a92622258a075c3bf078a3402066c61f0fc102be8b98002812312440a188e28107014ca16408181060204211827907da0652041c0af0102024408f846308ca108c0668195025a020c2688b6301d61e946af8ddf1b821a145ba8b77102e2de2075c423019a02041728194810711842318081084603340ca812b01660f5c092812d015e024408f8083089a11945b180eb0f2a118422682e906b6126419740eb8f521e946c98d0f1af20cdc5a340cd810611842318423019a25e4059812b2375033613380af0122047c0418423030a46ec06685c12d0a134c231844d08ca041c0d895cb08ca11842268463099e134cb428107036203ac5b182bb23e23ada15dcb63067647c47f840eb968a03ac5a141b196c657a48f8901e820f06c4ad78b16819b020c211818523760a84b4284d304ce09040578091023e1184231844d08ca033458b8b15160e2c045868aff16061dc43cd841b0772051c24687b126ae264c58288e329a60b6458940cd819a2d345a88b5316962c74af0861f0c9a57a480f92c7225503360668b2516322ca459595cd0836187c59f40cd833212340838575019a2dda083cb6f019b1f1408340af8102024408f80830f2a118c2268465084618f4057812d05760b1c0ca85d70b8209e413384c109a6217497a843710ba09041df831728862fb40664107833210e44798997020e2dd45bb92971665041e246857516622db45b7841b10521eca066cb4916b22d6c58f870b161102060c78091023e020c231844d08ca033417382e10102041c16083d7102a1e54013852d0a7234b421a81b3052a0fec50a8a211446283c5049517295a186c3fc410781061e542fe810683632d8c0d8410788c6119404882e107ae) (q (ReplayFast.packedGroup 6 0x7e406a8b9525020624679817903160dd25cac1891d112dfe87b801d004e139c5bf8b95220e2e6c2be85851f6626ec0c492f697372c142738b95220e072487b8b8f066a49e443e91832e9e44345cb900d0bea18c43409102972f08b44034b9589ce2e545cb85991f652e5e5ca84eb09d2139c6de8dbf26762c1419a90f724f221dc8a9853b0a7214b42998b970c7e1a348869491201a4b348b04b97960a2e542be84e7171e0cd487b927910f6224401d81e1201a50fc0b18ce91ce12e5627584e909ce36f46df933b160a0cd487b927910ee454c29c852d004e5bcc320900d03e63ecca48860922192dfe2739103171e2c142738b7f220e07245b0894896ff139c19a90f7160a560c2be927910f224bcb60910d1b7e36f45bf4b8f89ce44447b48b05066a43dc93c887722aa00eca1994b303f2409c403c539100d2dfe29684eb004e18225bed155122222ea5bbc05f0e212dd6905872c85c70b8c3734b6f93be1c5c4f24b6d8f220b3a5b0c335015621dc488853b0a66139c06f8b6121be399425696f521f21b3c9994b6189ce0e425accf0d131b26348914b5388be0cc25a8c8851856221a057c4e721aa3a340579110961b51ac54f4b0584da41c24c6c74321aa2c34582852d00520074273898d01ca0d3cadd80bb036e07bc0ee8b5125ee4e6c5a985230e6e3f425a9c73722612d467328f4d21de336c80248318a7620c24c6c74313192c36296801d01b651ca582c26d0e864354014939b0e6e41ca4d7c52d003a02dc23380b4927b14b400e965c8f0309b427390570a264142136d123129209b449e80e71e1909b687b893d09ce09b40748391a5ee0522136d123160a009c49e90f7135e2afc58981b7003a4354599857d026a029405e80ef0a260e446a18d450a5a13ac1368f772bd21a6c2c8426da1ee24f429c852d004e06bcb7781f904da3f2c9ce95130ce61e021c8c1b721aa14e40138b0d022e044c0d989ef13ea113422a808f13e627b41c889ea9667144c01d84f12b0624141c494ae9627144c9029560960b02944d780bd2b5624f255fc4e722212af629d852d0a664b3458949afa24643dc052893d09ce252407480e125ee54ba4a4c74321a924f649e90d50a5a0074a399123129224f4aa090d4935b106c183498da1aa14b400e94728d471b04351494989ce252497b90df0a2e39924a4c01d00464f024a2c4e712872fb4bb3493d8e86448a49cc78d0d851ec6008800b22a645543d848f1828a10748fa87ae91bf0fc491448dd9d6a3a940e08ef290d31a24aa6816a906300a41984807804e06bc22d81b48f6f086c96343ed8ffe1a54305880707da16cc2e497b725ad1ec60fd96828f033f1433c8fbe8eb72c149088fa48e93343c67f959919f11a9e77b91151f72508c872463dab224d8a2e6c7a30bc5163ea8d8f428b130dec37a843d066512ce76a924889271dc43df80cc890304545a143fba3d62d321f3c41d022230321e4c297068a59ca1cdc7870d850e2e3b8952b0f5e0f9c8f44307a3c60c1a031c0632fa10e1e20e91f505950e0691b83e085971dd43d841958ad60d7c49c858c812302440ca848a84bf1df415383c911ba0e1a0cac8491982065464c846116a5091e0cb9232832b06545c7840f16a1065616585df196a065464c846301022f640a5814f182219a4659864d048e176465884650c3a18f48314195832a0244245419584be2124660877d102a177c65a85cd0bb232cc658856b0c36162c49e89ad281e1c240ca8c9e84bf1764048825f1092122a12fc10b0856330412f840d18662d8404583a92bf9097e658811717b2042c1c08b6105420e2ca448c33054e097a1c5c3a9074e30cc1538c5e8703177c65a882d1962186c3c183c910d226bca078451193d0b2e13c8b6084cf20bc1cb84b4832b113c62f40918f1232c43c287b5032a099c0488caa84cf1e2c64c8195171e103c3c48cb1022a1ed41db8787197a1e1466084812a6a235c46f8869235624f41c085c5196a186c4188336832b1ed43c58c990f1232c42ef85cd196a32cc0ca8c112d6e252c48082671956102c2438b6d049a12da133c78919621e2c64c819518221e1466087b50bbe32d430d85cd19661dbc1cd944f022e2f64b5b894311e20b2c2498c8e84bf119c62f41958f6a1edc3c38cbd0f1632643c48cb10f0a33043b7819504be32ac24d826709ba0e2c2068948871744f457f8c5f08ce2f6212fc789196206540a5878519821e2c64c8787197a1dbc205969f2d722bfc155810b17b230cc12f95fb16c106560a585cd196615ac3c28cc10f6a177c65a861b0f6e1e1c65e878b19321dbc3af87a311ae237c8e2886911de24f447d89af2d0e579c2c48bd90216097c0ca8073096651bc16a838b191e0b2c1fd8cab1866102c3c0438b89661e2c64c87851982124c1c5840b195512ce3da878b19321e14660849b094232ac64f8b6d281d0e2e0a587b50f0e32f43c28cc10ebe1e8c2498cab16da2d34973838b2f6e30ca249c45116b102461658c8f0f1632641db8787197a33043bd8b8f022a103c1e588d711be21a48d58867127a02441c085c5196a186c416833687032e3c3bd857d157a2afc65985e50f4215ac0a289850b52579c33886a70a9e17c49fd8658812346ac3c58c99081e0edc3ad8b33070232fc65a85c519661e844c6809109ee0b543714481a39e) (ReplayFast.packedGroup 6 0x2a8a0b5c98d04de3034137898d1806174454f877b0b8a2a841208bad0a7214b450886410c422f345088a9f0ad6007401384e713e604d40898fad0b1624fc2ed889f153a14540b5426f980614e42968c130ba209dc13f8641090209bc3b38695232912065e289e484df130413b80270ba209f413f826f08561e8c01185c502b6101c16a848d139e473c240448d8a7600a422794b509451206013801d026a14e40d78481145227bc5068a810332044c5a044818772009c00e81350a5a02d429c81af09022cfc50b862113ee28c4561840f02862d0c2468c18942f2d1c0cc89c489030ee450a8a0713ce285c246840f0286120460cc7a122c5305e27487890b3d304e60180af09161e1c416870515b930464168ae4981b09d44e84c039806209c0574c03815e26345548c0d16092f160578bc51805303613f89e0980b09fc26e4c03903a206457a4bc58fe602bc5e28c030ba230145fb8c0d1516303e5d684e70b8a176c2ef8ad91576280c276840f15d659f41f78a4b18162bc25fbc3bf17ed303640c80ae981701d427c835a980b20645664c039032208c5714bf78f4614ec29c878b258211343ec4bc5931a02bc40c8aaa931b02bc5e287f313192f5656684ed15d52f165fb8bc515f202bc27584e909ce300cb3e878707de292c8da8af117aa104c1cb82d915361e7c2e285df0772120c56c8a03028a238c46283050bb61e02601cbc5175a02bc5758bd50bb62aec27685d115993006167939e97ff2b0457684ed159d2ff62738bec97f729c42768a6c97f328d42768a3097ef0e440574269895209a49ec4bf589525b325f9c5df01312fbe2768adc97d313a45f2c7970b3d2f8e541811715892cfe59f8a81022227da5f0cbc710462ab25efc78516b32d645cd4bdd8a7214b431f85d10c812f6601381b70a7206cc54d8ae3167a28e25eac82f10722b8a5e9d2ad02b12f464a480ae97572eac2cf4bcf8c1202ba5d7c539004e06cc5d781ae979b09ec4e84bcb9452045c5184bc989d65c121cdc4eb07352f1e41c882515c92d86014801d16c20b421bac83906e92f1641780ae96a711cc0148b5297875e0c1664b8f89d62e3a5e0c47306612efe27586c2977b14e43c48434977320b450e4b6d805200743c68b6c974314ec0148ba0976f1c1452e4bb58a5a007405a83a701752ece531882714c12ec600e8023012e09e404c4baf8cbe470a5d6cba9015d2eae00e80270266174c09d4ba98e7e43925d3ca4b15d64e7c545475b89d600a400e97830d8d021e3ad8086974b14ec0148d6c9287007401184e72792250a154d3df054e0aa45424ba3955602bc273860907de20b45538aa309f2171455047818f022aea5d0c45308d20cc25cfca4b104e29225cec4eb09ce2b9c9058a4697371e943e692c0832b2a1456389fd15a6103c08a8194972f186c50e4b9589ce023c2904b8f8f0e1b225bfc5e101252d86b3e82c894ef29d44138a7696b30fac3af9202960b2afc570882715c52afe416883315e92af6559882d157525264a48825106a2bda4c6c825105e2be24a4caad103a2aa23c0c075140518261c88aab104e2aa21c8c835105e2bd21bac83515c109b64f0882713c502be1ba84e7015e2d641c890f68317080ca1840af931a3c3487b837509ce4bdc86a833b04da218435c9071157e0dd40c580291d1a02bca2b8d511f9d0dd655f826d131a448c07e85390a5a13ac274802706ea3b2c6b390510f0241a48af933b1f1218240db8abd22c21902304cb130c111e06891898d04da0dd4765878120a2359c07e86ab1f122c147ed93950c1333a47954375a246151c136898d01fa25247738d190c123c0c1ba95811d5624bc4968b051146455475e922719d23a6a304d123131a252477385131a3209b407e852d09d613a4013915f26763aac3048885125e468433889b51d7a33a46ac8e9a8c132634773803f1a3209b407e852d09d6009c451890709e215f43048b611e12524475e4949a1ee448c289814912912c1600e8027031207641899413258126ae3c989d486eb3b2c4598efa8317263478690f7031633a45c7418ba1ee139c97b8b8f03162e5c4d58e8919e633d440381f9160a0cd487b927910fa22dc43d8909003a009cac1857d16c23a0c0e493dd0cee38941ba825896c314b427584e926765bca4d5cb7f160a0cd487b927910f621c401d801d004e1454a2b95f12b0605742be89bb1f9d062e0c5902686eb05744dd418b831643dc5c78ce921ee0cd493c887b121215f4b0884e725ed062e58281bb171e0cd487b927910fa22dc4c6826d03160dd45ca8b9d135603d45b08b9a935714e429680230a66033c4e089d503f211cc236846708b618e44f189cd13a2273c338877b0816503c12c89ab11b6484a5cecb8f19d243da5cdc18b160a0cd487b927910ee454c29684eb004e374c6e88fbd2922182488f4b9596fe2e3c58290f71f8a515c6748e8286eb2634136861303ee28542c28fce831743dc01d833524f221ec4388b7f003a009c4dd815d2be214e429684eb09d2062c5ca8cf51d0633cc1ba4b95803a009c0c489ba86eb4cec931418b831243dc19a927910fa22dc5828b8f16fe00ec43d887102ba57c45cd86710a6614e40dd8677172a49f443b91530a7600a4011817903160dd406a81f925aa4dba1baccf306e92e6e0dd815d0a72008c299825923ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac4ee4b1d8c9e27124f1c70515cd1c5629d801d004614cc01384e705d61c543944973938e0e5c4e840d193c603444b98aff963a278a55fc091102a1c244e9ca5123be29824b9c2bf15fd03464b980d105be2b14a0c497393c625cc1cd8afe92e7274c4f18abf12e5274e06889e3064a2c724d8c029003a008c01387052b090b062758b3705821e5436549ab89d613a41df94a291e327cc53e8aa9154223c454f4973812220545b489d090571e8c3d2885090330a8459b82bd0e0a20aa409c055297512164d8949e81a314cc29d80d10e5e0b8c4f189e51396277c40c9245136e25cc4cb96b313ba0e6c4f0949f139a0d86160830b8f2a0c2a068cac513c6024406888451086024440a87a5004600a400e8027139659fc4f08771090a0b8c1b089df0c8a1ffc38c87ad132626744b789672d6627749618091102a13ac2748dcd0d0e1db430d89aa890b14ec275853309ce2dd21b0c7710122205440989cf06c21eb2171c4eb09ce0b8a068c9e301222b1429d8029003a008c299802713a2272c1c780d113a6121412f88410e5a277cb3f8719218a19ec868448593960e3c24289e1082e1dc404888152a19274e56289d1071e17ec04887a509d613a44e940d1958a272c4e8838f0bf6278c04887a509d613a406889d390061ffc3b6869313a20e3c0488ac50a7214b4014801d0046009c42c967f04be1e244ef863913aa1c6430d90ca81a3272c4e8838f012214cc01180d1158a14ec29c852d0052007401389d3179e59fc12f872d13be1c6486290d10ce6235c8654bcf8d3e02424e9cf29158a410c81d84e7207a14e42968029003a008c013903f0a26274c5e788592cfe175431c829c979f139c81e903b0a26274c99788150ce2210434c85cf0bba4e744f0904113aa26fc10693dd2a612f36b498a3891e304544784bc58822576ca4f4bb989d2139c0ab85b8976f13ac3b787710ef21b0c5744bb5883a1eba5d9c41d082a2aa25d1c77d0ee22a22390c7212a912e7e16f971296ff00a400e8023004e2744b3f8255137d2da64f089cf082e1ebc2418b6896c32bd498d8aea8cc72d1c27484e702ae16e4349866290572bac5528ae910562a125a3c98d01222aaa57cc091178a2be25a1c4e709752d0648084b4966f2c545db8a62962b1c243838aea901b1d644064ac5928a2b141888b1513c52c7638489c8962b1b1c57fc70513b92b1656289e1128a2bce00e802315fd2b164f18af30122271c1c287ab0ee22144562894500e6479257fcb7f012d2bce2688090958b13ac27382d705b2272c39389de957f13ac3b787790ee21b2c5744abd8122205455c88f514fd29ce38c8af294db1c5c5394a4d953250e45444a418826120c1334a17890612d2190c241064126be29e924683430fe40d0493f8ce22f823d8c1bb0f6124ce01a95f091af07b458e48c78f062bfa0d3c261034d22862079212913f1074b53485f807613ca40dc81b2b1520b62ae8b148fd315043f442cb883a0b2a335c42b0cd51fbe34691888f9f0124bc34767874224ca2dbc55d0b6d17ee08c8d8681231f6c04840c3805e030a2fbc615227504f62a9813c8b5700dc2fd45238d325fda190c0bd064110e645087ee83430fc40d0442989c2217a1f7c5310f9d0c0e0e38522801f090400742a98aaa17da137d3ad224109b627197f082d702444c68aab02d60e8c4f1416b815e0244571898d15562afc29d8029003a14cc273872d07de2bac12f8a4b02d60e9c53182cd18a9097e27584e7241505ae4f18091815e209c04840cb848606647ed4091815e02440658a7704de097c048816b175a09b4057426f81222784065826f054f14ec014835a8197024413780cb07462782065c091015e05ac5d680cb04db01cc136811181ea3e4407940cb812209bc0578bc5055212740b584dd083e2a243be84e709d61c9c5778427173e0b642148a010812237c0138303054e2ecc233844f14422a6408887c51686235c4778439146e09b406594de855b02645f6425f812209bc0578bc5055212740b584dd083e2a242148a01084e2e7c204838d05ae097c1828bb3118e119c8e282ad14410d6e1d3832c855b04445a142a9904e2bda048c35b0bb6024213bc2a9148e28f41568a3a81230d6c2e8826f178a2eb4273827717ee02445ff8acf151a59f41f785c50bbe29345798adb140a1034605427786b61744137842b02d62eb433587670b562ed44d780b108c60c045b08b8f04ed16ae0b5826f06b610ac3358bad0ece24fc2e8882d073616aa416c16b04de10ac1ad80230a660c0407680d5166e2fd213bc82d113e13b452b8a6b148609dc53f493f803a008c5f9489f94e2291c52e8277150920b65228a6d14b209dc54047678ba22eb4b3e83a90b5727744e984ed13a90d6e13785ab015e0d6c55e816b04de10ac5e28c110cd614e429680290c721d9c5c7834b2cfa58a45b087870a7213ac2748027236a118c0d98bb5052a2ee23b3cbad015e20b4246cbef15890d6e2f085d5015e0d6c8e7882d15050d6e1e380af0a7214b400e80270c7204e44168ac513f604543ef8fc084ef103412f426f931a02bc13b8bcf131a09bc53e835b0bb62a721adc98d0b8a2a842e88a9f175a13b4552967d174629042ef840d13e601d41ad448184163f6a137d1cf179d04be274812f0c5e2f920b5c98d015e09bc0b58277905a) (ReplayFast.packedGroup 6 0x14b424e8ab30a72139c0ae85c1029e0f8455786390102290c30d8a7f071a0b5c85a90bf102e0aac591805928590a9e1538092887700a400e8023004e11842338a7f07ce55fa1f0c0930752022c13c8110819b2aec04883c510860d845598ab107c219340668a2e87c32aec04883c510860d84299853907c2199c066c5eb157602441e2884315721dc440a87ad132a24a44c988ef0296020406687c515221c242278a56819b07e455d8091078a210c55c8771102a0d845598029003a008c013843b08a20334abf443b94fe024440a8a91157a503cbae843a87c32aec048884315721dc440a8ab30f5a265449487a5012613ac6f0911b0bc617ac13c906b0d02449c8b087bd0fc10f161b085390a660f143328ab1128a2adc5608ab30c9614ec29987290e2e44ca1e2c3c5128a2ada1e2cac115760244559853b0a7214b429986cf078a16fc2918729155e1c5c5f343c595762b040488815156600a400e8023004e2ae43b887ad132626549168929103628bc5dc86452c36124c54884512afd0d862428ab906c22b0440e80af0742105c20e8411153a27d453f884b0ba6020455d8aaf029e052c55883c5145d0e8655c8ac1103a02bc014801d0046009c1d08a9d10962aec3b887bf0f5e264c4ca88ef12521f843848a5708c2113c2338a91157a55fc24781c124650e8655c8ac1103a1ecc4c9899f11de2404244881d096a0e3c1ca8a6b14ae0c946a48a9086c30f842428ab90bf6205441e884515762a743b884170f5e267c480836101260e141d08b4d14d50d861f08485157217ec4228a9d012614ec275853309ce0d84045920b23262adc16f872d14d60e3c38c90d286c3121455c83e10bf6211441e8361155e2aec2758705232e2ad21b0c9f5153a2aec40a8ab92d5a26548e2953514fe0d8422f45fb812602bc41a8a9d075209fc21391d6890b0f84217842b1576211c8de442b8736117a1f0c67109ce290c1f08ab908562aec0488815109a210454e8ac108260e5c3df8489128a1c5455b871705b226e4a9b910f234226dc49788c9120e5b7c17f442b87c22ae4049853b0052211c0578bdf1582209454e827f08560c04229833287c3290c014801d07c22ad422f8abb090a02bc41a8a9d08ca300453f4485902a20f4b588ac1128a264c3528ab688bf1c1455a43e187c2024c0578091106a207455d8a9d15821e3413f849d17360fac20dc119070a13721f0ca4307c22a74425884515762b0494b8993245a4914535809307462aec13f870916f6236452b43e1902a290c20d839707c22aec41e8ac10912542c3d943e18956205420d87ab09d600a400e84e90046009c3ed9297105621444ca899f238a24045208a910fae46d44d5879314fe2abc5a588c714ae116cabf425395962ae42768ae8812f27d427689fc8127094c05780971286024c00e802708be27444e683e1106a452c4f089c50ba21e142ef89d5173626fc09c83f5022a0924a9286951a51117e04983bf0f222e6c1f0c253015e250c4e8882513c9094e04b8093102a20f42fd89c1082e094c4f28489096a23f44cb85fb07c22702129c2530bf6117c0494253812e024c41e89e51382094c36785fb012e024c41e88150912273c4e489cb0f9227345b78484939f17ec24489c1102a273420b8c069383025c049884713c120de1df87910ed9117e23789c887c3105c40a87b284a7025c049883d128a277a04bc029003a008c013967f179e02bc04987ed012d02d657693bd152d025e049801d0a5a025c05b84730169025e04984eb09d2025c1c282530f46276c05782e124c1094e0148027003a008cb3f894313a20e1404989e1106e02bc12989cd077e1e445cd885684a7250c4e889e1106e024ca4f899f120225b44e7845f1382094c1f049cb939e0c941c789ca86eb0dd455188331551276e5e789da927f24fc5e38aa293930e544e44097812e024c46ec53b16a510de22f8bc0812f024c46e87eb11ba250c21b8b7f0516356c04985390a662e6c4ed89e5178a025c93e8d60978b13ac5d0c4e924c123764ed8bcf015d17ee4a189d0886f250c29c8029003a008c01389d1138259fc12984370bf65ce46ad8d090e8623740df8d34886f00a4013801d004659fc5e28bcf015e250c4e889c104a6024c29c84eb09d214cc9308b9b0f4649f44f289e10912025c21b8d6113aa06145f48ba0979f250c41c89d0978b250c4e880930fd61e14057883713c12e8600e84e9004e47e42cf4b758266167a58ec823103a2b82579c78f17352b9628a8e7494e72f8c50e49d7903a20cc572494589d6139c38a86de812f025c58e49439742024a38dc71b14e5126e24d814b29a1034696197a32185025e322864b1772275a049c94512862d1c068801d0046025c0498af316e91a964b787170d492bfe3828acc86170b141854ac59362288a4a1c94308c22bfa4e3c0551e8909f613e916692e71ddc5e2494381a2250c014801d059e271c0014943958a250c06889731687119c3ad494381a2007401189450126025c4a185390a5a02d4be781891a962702562c6b901a22b14296801d09ce1d6c19a8b43016a2f3c857920f10c12f3e5628ede968703443ad81b7066a1ae4562852d0d8e573c76f90af003a008c01d80ad10f6242442f8511012e2d0a5bac5dd10b12da64ee82ab0e0a2a2a4eec7051495271e06889c7139a)) (q (ReplayFast.packedGroup 6 0x2bd4575849d04fe1dcc1c58c0506020e141d48a771496174c3c088e087172d1c0488029003a109c20f8937174d09ee13d81a704ce024c00e80230ba60e0404c83a5166d0e065fe80cc84f7211440a81a704ce024c13d85d30b761a7c02a80f300e60cde19b870515ea2aac5118ad91406554420b8145049e47a219bcaeb154a2ba44fe8a1f082e093c1c5427b812609d40d3826716f602c459b426989d21a645d542678f9a09a441e95c504d220f40578267034e20d4129426984ce12ac3d284eb09d20dd4057826924c1099e3d287cd06c2069c066826704f62a1453e84ed15020e0441f8337015d0e063c787a50f9a0d84274862d08d62eaa1b0c4eb09d220da19bc8331505099e0d382531552099c579427b8f9a069c066826915e62c3424e883f015e20cc246954f04f509f614a83c484f7024c1e385e904fa11a41d48277134d09a613480cc834f03340d3824d04d3139c1b14267907e02bc132c7410231069e049853909d613a413383c7090a13745a38609034e09945548af51596102c3c991b5153211dc23c8483016209d42e9862f14021a4c47c859f1aaa148c99f8a37078629d2132c267090a137430491df05421b1a0d3c267090a1374304878304d2069c554949f11ea26542c2811712525aec5088a8f0e120d820d3c2670816121426e82690c120f1c13d81a7180e0fec47a84870906045408b87090bf60cdc132845b02c2282a132c09314ce099451543378126293c1328a26834f102c3c181a714020cdc47e88fb11b624a41e588c70b0a2884b5d8a9908b6162a19bc0930a4612d453a8487146e099632f8264834f102c3c183c7012654d408a91c5066e0e0452688fb0c4209242918a21146e29d432f81a684f7099c24284dd04d218240498385071e0e5c1ca827b14c229d452482df057e197450085cb238e54d232ec08b2cb5172e2be8a011aaa28dc33185e884f71e0c049949f11ea26540858585022a045c49496bb0b9609ec2fdc9ed13ce116c4f8427b84f657fa2e5ca3b1412116c51f42698c12024c57a8aab115a23d44cf810b022a045c4808a03144609ec1348385072e57fc525426988222aac1e38c0712da121c54d8a3908b65c6c1344523871e2d3226ec84501222bd442280910a46172c5fa84dd1471148e27587590d85137620884eb0c8a197456c8147134e25041508acd0f261b2a065c8450122024c13f849d074e119c2278b3111be288c5d78a9b1406032c8ce8a38890b099c04985390a5a009c58280af10b2121457a87770822527c4ca91c509a60f2c085852308ce113c511863f09ba06cc5ec80890935148e57a8777160a527c4ca91c508220f2c057885909a613442968093003a298c5bd8b4b0176292c22883e10a45121658280af10b2099c2428ae1293e26548e284110efa0f1c1e585fb08ce1c2452d45fb82160f945394485819a12142b38b05015e216429c852d004e139c269858b08ce113c31f81b31442187c87d9059201e145412881b91ce628040c48fb48b171c245304485960a02bc42c852d0126007426884d30b16113c22884848b17099c3be8b05293e26548e284110796042c49480af10b2148c1f0875b08ce0f942c58a93142a187ca07458b8822231c4148a0e8a472c1405788590a7600a426e84670661137608583c707ca2cfc50a88a113cd0f9629c84dc84cf17ec048881504ce21141f28ba315062a243d689951252024440a852308ce113c5068b6714f5148e3848a5087cb14b42fd809104ce024c00e852284cf17ec0488859102a033404984e717922e8c53e8a89082e1ebc4cf89010b1628f43ad839704ce0fec1f28a6516460e7428a90b88b17024440a84170f5e265449491f7132623bc27584e90d4a1f1453d91b50f261c242c582bf14a1162e54087c514f61d3c04987090fba29442c583a508b6042c5068b3f04f65222352c091102a13ac3848a51057e1b2c3c98a812a76283422d8b6314f50fee3b8841707f61eba2fdcbc91515148e26884d308c2118c24244dd8f2610d2215ca9309da2a5a1e2ca1509da287a1b0c45b14a90bbe04c82ef28dd09363c68b9a833328bc5dc8ab0819b033454e83611566024c29d8533107202bc0cc8855158212241e28397071e0e545218a6b14ae097c21d832508de1ca45488a7f0ece1f242058a2f0fee093491743c586c22acc0668a9d107202bc0cc88550c2a13ac274811924c10a9e22f8aba83330664066836115662a7441c80af10b210ac55d4199854e04641c28198854f033454e8361156620e40578615178906661b08ab3019a2a7441c80af10762ae41df83eb07ee046453f83971486477c1508318819b0d845598093005200740118027019a0a9c291849d107e02bc1e283c107d6046454884dd0e8a09ac1398cdd1a9a28bc0cc957e8a472b0415380cd06c22acc41180af0927024c296801d08d611a4269848581762dea21dc4eb09ce1c3c38b9147156d0a9e153809286b70e8c1ad43c5907e2e6c057878510662ae2066c093019a0a9e1d182a6819b033455d8091078a210c55c853306c21e9440a8ab309d600a400e84e90046139c2428a6b0e4e134c06888030ffa26cc2dc8bb90eaa0fe451789f50eda10ec12587930f2e0b44be98ab4890b2aec04883c510862ae440a84d3090a27d421d870914ad12160668abb01220f144218ab906c2) (q (ReplayFast.packedGroup 6 0x374074853b005246d425487fd056a0cca1e2c5390a661ffc33242ef84de0e040c7826b168e0e04039881504de090404487a3019a13ac00e84e9004614cc01384e702662f7460b8099085e0d8c3da869f0bca1db41428bb90c8a0fb45c783c517aa025c2468b3f299621a2135c26f09a614e4013826f012609cc13581af04fe09e4044809115f228e48e78ae3144614e4296863f011213ac00e84e9004e04cc5458bbd07f62b348da91ed153509be044826f01220bbc2058a6307362c52177c0890f0a0bbc137801d00461eec04c83808817024c57c8b47074e19aa1fdc08907f603321f3c3e70a26146473543e795ca43f2177c26f01120f9c2058b470f0a0bba205c0890bb202443d180cd09d613a41c8876d07f70e6c3c28bd487cf1d64177c089086209bc901427d87360222137c0890f46139c066836309d613a43da876d097609f40498029003a008c36183e704de1ff44008b370dbe02c45bd83a5073a0bba137c3e709d6022406684e70f6a1b0c25d827d012600740118715128a2cdc13780b10e362dec1d383a5073a215404c85d317f50f9e27380cd09d602243d18363174109f604487a3019a13ac27484e707f609f41b1926084fb02bc132808907f61e141f387a30a7213ac27480270eda2e6c3e881b30fce0e6c057808904fa24fc2e8841e84fb02243c280cd0a5a007401384690176102c09d827c883f0334586882517fd0fee1f380890f46033429684eb003a13a401384e707f60d8c3da97470eda1b0c205813b078a24f420dc53b0a5a14cc96682948817007427480270bb22dd21fdc089019a024c27584e901222be45a3866b074e0e6c23e8bd50f1246d21f3c0cd09ce2fb404487a3077e13ac274842507ce49848de43e781121e8c1df84eb09d21e2c3b6853b0a6614b496683e707f6102c0c48bdd0529102e0498b7b003a008c04c83a505810fee044878b09d6288c36189b087cf007429680bb066a02245e983c7019a008c01384e707ce026409a82f1057a15f49ea9141000e45eca5b43e78a5a02240c48bd284f7113c13d43e195122b2c57a84bf1441069e5248a4b147a291450486cd097d02d65048397142102261f08815016a069c049853909d6009c1f38851109e09fc04483fb057e119c230844f0366102c36443fb977e1b1c3ca82a1102a274c13491df07d71c2454542698b162bd2044c3e1034e0f9c4278851016a13ac00e841b07d61d7c0448ded0d9502261df809304fe205429c84672e7209a41fd80890ee21dd456642698ebe0efc134441b89d61d5c36143eb87c2069c1f38851109e024c13f8815016a14ec29c84eb09d2009c1f5846708c2113c0d987d90eda102e3b7879301120fee00e8027027614e42968641144224f414a4089889e119c0448a81151629ec5888a0c8113119c00e8027027614e42968641089e06cc04988f5293e10444c9899511de471449483fb118e2cfc0448a93159a126c3858bca87f7283c50a8a230b0a5aea1f5c75b01690f9e1e580b487c3069c05a8af907971e345df439187d60fd420d438f8076506a1bac27700050c0658e89d715ed0b561ba8857015d099e4ce814510ce05ba05ac0b504ce1e3c06681a709d613a401184e709760d8c039947f0eda1ef43e882d5152e2bb4574848f0602167c08591b303120bc44fe8b9d103a107404987b31326267491688670fee1c840b7870f14e2050c3b38a34860318b43f18add103e02ba16ac0b504ce139c066947f09ce0d8c25d878f09d600a400e84e9004e4cec2cf818922820f5c16884732a4d099e0d3826715f109ee22880ba84a74154289905c816b069c5ff8253019a14ec299881d04f60c04586841709120b5438795790e5e02d4276931b1326265491691c50fee1ef43e4836108562a04192913f14b102d62448417103a2b1c4568993245a1fdc05a87bd064a0d8452e8a85072a301a16ac1a7128a03345ff84e705aa09bc27683908603069c5ff80cd09ce0c04276838f128a09bc1c8c71715910e3e0d387148603094c13d81a717fe20740578533012614ec16a872f0746124a16ac1a7019a139c4a2826f0e2e2b9a13dc1a717fe094c40e80af04cf024c29d853310a2099c3948b37074e0342133c945034f03340d3826704f6094c1808bd50122209c4228b0d0722105c4c684eb09ce1c9c16a838f17f50e46273853b166e024c29983910e864d64907839d0e590e4629d898d0e0a2edc59b8391082e0f844cf89011336260c25587a5012613ac274853307961c3c39687fd13020e741cb8a4710320b7c18c83eb08424bca1e5d121166e1c1439c8a17079610ac1928a7087c32d845db87ae87971d1c38c89e315e10b5608c87a509d613a4273920b0dc61b7c16a870f0ffa1db43b789810a3247941e1c9dd148d025e04b89f6871722d4671427b84f60c061338b05015e21641c583e10602069c06684e7097617ac039920f07862bd45758ae314064b74aa8841d100626745dc8bcc8787069c1338b37160a02bc42c838b07c20c04269809316f611841a880b1228226c457489fd07ce2a121c5c1a704ce0c0402a8b05015e216406680930a720074011802709ce12ec04c8bb1166e05fc5bd8467089e11841a881b329be2e9c8a089b115ba28d459e8a968603099c58280af10b2069c04983a7166d09ee13381a7012609ec0578091168e) (ReplayFast.packedGroup 6 0x14b400e8027015e21140658091159a09ac545844d08c606cc32080bb052a288a135c845012201fc607807f09ce022457a85c30bba2b642908a03028a01cc08a8386815f2e94057411784d62b34511861d15c502be0ac824d015e210c40a807f0a7214b431c826f159a288c57a827117921b1c54582a1022e25ca138c07f144614b45758d4b255a4502137c159049a02bc421881504de28844d88bc90d8e283415091de84df093403f85390a5a18e449e8d4a84d7532c5cb8a1482d7432439c912c815f127403f80af160a19ac245816b1019093603f80930a7214b400e802704fe09e41398639026a134c0488acd1406288c57181130c3a3f020acc07f01262be4126827f109a02240ac813189ce024c29080e50261093603f80970126139c126808d0a41093603f824d109e2be2126c07f15f209343da807f04be024c0478bf704d6009c00e81390f4614ec29c8029177e2dec167826f0fb24b0407e8b3704ee35c42338b3f167509be296801d04f509ae03f8093074e09861cd8b36849b134c57c4157803a009c93640b587821f44135407f91ba01fc12680930a7600a405a82d506b601fc12680b505aa124c13840b584e2098403f8157012614e40138849056a0f041fc83f502325ce46ad80fd1a9a0e140888055011a023c68e94d104de02d40fd825113d10ad613882ab8f462f12138c26100fe09340ab85390a5a007401380af060224fc3d1878508d20e4496085d50bc202ec31d8135083628944118a1c84df28744fd824f154509860ab82610126139c074852084c309340acc71501a104c628884e70a421a4c9c7407f80fe055c2ed846f00fe009c13781570bba00742e7813508ca09344a480af02b214b405d83bf0ce214443ed853909d613a422c87ed24c206cc13086b90d3e0a54098874884c3024c014801d04e105662328791077e13ac274815907be25241f9826084fb2e540494271972a0b32137c47100ff055c273852102ae024c047807300fe177412685db0b9e170c235826f14fa2a345408a89147a27bc5c488210eea2ed44cd894511960e5c5a48a8684df0edc1378993132a26748e2886704e209f43c18115140a28044f989eb104210441e589fd072e0aac183427d959e27dc54f8a4515861e742448bb3028a238c16c8945159109c613e8bb302de09c40a28ac284fb28044f5960b05560f2c4fe42718f062282137c26f0f0609c45d9811504fa219444c4271940a280413889f284df2b2c137949e84fb09f455489f3154210441af427d971209f41af8a0504e2280213ecadb15ae09c6410949e84bf139c290407f80fe09f40ab825f049a09c213ec7e5015d09c62ed894880ff055c00e802700fe04642ee81330b9e09f459f827084fb009c00e8133142a28344f38743022a34d213bc11904e31d0c69a407f84be0934135807f17a109be5678acb10422a7a03fc24d0e2a09ac1378093003a008c013827108064b043c6807f0d3e0d94088407f849a055c049808d011e251403f427189d6139c373815704e2170c0ab80230a66557a138c4eb09ce1b9c13581570126023404783cb00ff00740ab85110fb600a416785cf000609dc19a807e84df14ec014826f015e09c413e845d065909f61e0853b09d613a4299849f24c201542019579070509c613780af0782055c288852d09d60074274947724c2052468a426f878209ac12f824d129109ae3d187852581097e29c802704be114c0d9425f88d2024c13f867102ae1444296801d09ce02ec5bd83a92e46097c13b826b01be1482135c09316f6139c0a48ecf1d9a3a447578ebf03f64e72130d261015d097e275928c849b009c3d287cd06c2055c04984e70a42023400e8511172a097c1308af302724b045b6824d0fb6000c13b833519d245048bf807f158e27f454289050d9e04544888faf17b63c5a03fc0030082450403f8ac715d2291c4fe8ae70dd61aa416582d912e9098608c87431b8d097e3c2883b16b1055e27380cd01121e140ab83631735055e06684e70976055c044801d0046097c04c842f01121e143d192c10fca480a12fc18f04dd055e13780cd0126139c08c838b01ba063c1c283f707ea14ec00e80230a66026412f872919bd025e044826b168e0e0400e802304de024c0ab8271013209d43d180cd09d613a427383630f6a1db404b826104fa5edc400885484fb07940ac42618126055c137826b168e0e04044801d004609c404c842f04be09d413080e900e6205413e8b8f06320b7c15a82ef237e450451a42efa28227f215ac9f314fa29a45538aa3145a0edc207889684fb025c137809304d62d1c1c084e7019a02243d187b509d613a41b1876d003a008c0ab8271013214ec29c97b71002112204bc08904d62d1c1c0802304de024c0ab827104c201cc40a802702b616fc13e80cd17f22c348df809682af09ac1c0826f01121e8c29d85390a5a13ac00e84e900460bbc1df878b0eda2d7c31f91fd031e026415a87d909420fb40ac8be92f6e055c2f243ed84d62d1c1c0826f01120bbc5af91fd0f461e2c27584e9077e1db429d8539056a1f64250801d0046063c04c809301ba03a401381350b7e0f141eb87a30f1613ac27483bf0eda109429d852d0a660c649668401047d0ad61358b4707020074011826f031e026404482ef16be47f43d1878b09d613a41df876d0126)))) (q (q (ReplayFast.packedGroup 6 0x2eb406685390a5a516455d89950ede2abc40a832f0c362acc34f812e82af1e5422f412f9576033455786211426264c47787dd01261c2452b84670162116c54e81f71522120c12340cd819a04bc3c78793054d04be066808902ae13a496081590c26167c08581990ba2174c55c89f504d6107403f8bad102a13ac27487cd108a46d455d8a9d15221dc424187af097a265450991c5025e5a7453f426b819a06642e989f50ba22ae420e83a08333055c0668089258201fc559826b15e61f445608a9104de09c4871864b0c9e0662138c07f175a205432283c52c3616fc2e089b7157227d44cb827084df03340ab8089258209ac3e88a9115e62b0403f8bad1566056440a86732c3626dc4cb826f078a16fc2e08ab913ea09c620e87b284df01fc878426b819a2acc0ab80892582056403f826b04de19cc878426f82ae033404492c104d613a40ac86130b3e2acc55d861f142601fc871867703ca4122135c07f175a0f143ff97f482b301fc5d681590d3243aa0acc15904ab01fc8754159819a2acc0ac807f175a205427584e909ce16643f1816b04d617642df86df13ea2ac41e28ab70f4205141378ac1108646d454e8a91082a09541dc8483096e23f445e86d321e909be03f864b0e2e43ca135c0cd157614e421a807f175a205427584e9157221644278463236a29fc5958a9082b301fc27390da819b01fc27390db02ae01fc5d6853909d2009c27380cd0bb2174c2e08bed031e0624690816d10b2213c3f981590eb20f140b587d70b3e24ec13581b521ca41347d390f12002159c9cc415982ae01fc06685d309ce2fb40c78d21031205b427592c122c21e4c8268fa702b243aa135c52d136a2ca2066c4e717da03340ab801d0046026412f807f175a024c273826b0f1e1ed442c83a92ef109ae03f8da9258201fc0b582678e6e43d212fc07f21c905ae03f816b175905b603f8bad09d21e3c2cf87e32581056659b807f175a184c0e38c1710b2119c56240cd8afa01fc5d68815012613a433885d10d261a7c34c8d2102b2167c3c7879317fa01cc0b68fa321c24124871851d038e17c40668b37123e18cc0b2899d1dc21ecc0588a2082db01fc826801d00460264274859f0f261e3c03f8093166e0e940b681a78e863e4a0b6c01d0046026404984e90b3e1e3c3c98b37074a01fc87581570afa01fc0b68743215905b603f8533038e33640c68743129e3b648aa92e3171a3ce20acc07f175a1a7c69081570b364b040ac816b8ffa1c520acc07f175a1a4c0ac90e3021616ec2e8881500462ff403991b305c605ac56b89f9083a1ecc372851c82d701fc5d6881509f2169457781a713fd056603f8bad0d3e34840ab859b25821a64349851702b2397472f8e3702d6398c0b68e0b095a1cf472541a7883a47d43d9416d89be080c389416b80fe2eb429987fd053214ec299807f175a1ff4397951d0125056603f8bad0d3e34840ab859b2582042c2dd85d109d6008c27391b32416145c03f8bad102a14ec299815915ae27e456a841d0f662674433816f028628cc8dc807f01261d9c537871921e9056628b807f175a205427c8aef13fe107413387b282af01fc6d540cd82ae280a04bc07f0a7614cc3d387a52af22adc56087171b5d022603f8b011b3901fe049807f011203340478096819b097c0b640918ce64e72044c09100fe02245a388150126139c13580cd02b2177434f85c30bb614840398ce9026203c459b80b1066d0566137807f01122d1c42c87b510aa14e4296826b019a04b4a2c882b02d605643fe92c10232376469e8585034d05ae03f809107850566137826b019a01fc0448b4710b2178429c852d025a5164048809302b205ac59b80b104e22f4c59f4271812201fc562416b812201fc0498fc1166e02c408b415984de022403f8b4704d6033429c852d025a51640488029003a05647e08ea91342045c6b1800282b305ac048807f1dfe16140ac416b8d5605240b5426f89d6022403f8b4710aa13a442c87b5236a09ac06685e1025a009c00e853b005226ec198426b80fe144404b41a7872e2a7a057cacd0e122962048c6c7015e05b403f8089168e024404984eb09ce216434f85dd0b862e5429080730eb61b0c16282a100fe02245a3881501261dbc4788b89034e02c41a58b7a834f01fc0448b47102a069c1cb89ad07c1094602f963e849b44748948f6520da368c81140af80fe02245a387b5177d024603f8089168e04b404b408982da0224231809108ce007401482d10126032c0478b6a812302bc2759196811302bc126816d0bae01fc00e802701121e4c1f2813309d61b62044c0890122134c03f8b37011226c4057824d02da175c29685390c7e0074013846102660d246a54089815e01fc0448af50baa05b603f809681131eac044824d015e01fc29c852d160a175c501841d0f6605b431f846304d62a2a0b6c07f015e1eac04485d7140616f456c824d15c62674433816d1516118c5f48a230216094444f416d80fe1eac04480af0b7a2b642eb8a03028a09345828ae3078e05b4511826b84d6119c065426b81261eac044808f0752269c150831a82db1074128816c849b02bc2e885cf011105e650a8b3f13ce0454506415995fe2b1a0abc70513f9032eb9186c706e902be29d8029003a009c057815702f202046b6813a815f09340ac807f0a72) (q (ReplayFast.packedGroup 6 0x160918005023902d623795c88163017c2a9944b000a50ca057c2d907260bfa04bc01d0faa488440740938a2e45c2047c7411d1902060dd93db1ab101fe03f81bb246901fe7608fda8053019c2ae851f0a11009e22081d32e560cca011c32d234a500a00ec08f003a01fc0148715128a024c87a81570e72042a00ec01d0ede008c0408bbf0baa009a047c01d0ede008c0408bbf00fe2eb4421883b025a009e00e802715d61dfc5664027803a1dec3bc8ac6803b020403f8bad004e007441d8849155a251438a8199154d0076040802300fe2eb40478097109a210c2ea8bf7003a119c1304097804e2aac040802300fe14e429685d50bb618e454f91c91545023e04085e10045009e0138413082a020401180b10bc227aa013c07f1b52009c03f8bad05560202014c081016a20c2013c027077e02043d1878b25821ef4255802300fe2eb429c852d09d613a427385d50bb6172431c8855078a05ac8da86df00521e8486d8da721ea43ac87885a30b4a023c56f8a950da61b44169408f80fe19cc87240298a7214b431c807f15b22b0c8e48ad0804f009c040839b0046024c5ca8081004600a42e48ad2804f008c273808f00e6148200ec027003a04e429c852d0c7201fc04b408f8b4202bc01180810eb22efc03f80930baa17840ca8029011e3982014c029003a0b3c5b48002815f02043d1807f175a1ed46d492c0812f02bc08b8fa48103020403f8bad09d6139c058875b012e36ac0658b370dbe25143fe8360816309f40114097812e02040668a5e8103139c01180810a410236b7a89252505020612f8335012602040db80b100fe139c86d8ee50046144403f853b0a6602ac3a1873710ee43d485793672a590206098825f022a009c00e802301260234099808f00fe13ac014813f015e465c2e782cf000636a46d58ee5167602046c1413f80fe3e9a098c25f004601fc5d6809302b20e9c098813e82b301fc5b8413f877e01fc5d6813f10b1045603f809301ca2dc2057cb3f02f1025e0578097022a0f2c3638bc905420afc55f8a62822b02bc1e5811500fe2eb4049853b005205641ad885882b30454011807f175a04c634f8130822b02bc367875b00fe14ec299830b29760454396413f8f222e6c16a4115804601fc0498b9521ca032c3a1810b873a42ba057c07f175a13ac274810b022a02bc03f853b0a6655e46d7411580fe2eb427584e90e6e02bc03f8da0821701fc5d685390a5a009c59b810b022a216423384d3036618fc826900121d606f45624115804601fc5d690e50d3e04c45b8410b804601fc5d684eb09d2113c22a885910a246d42e78798812f025c066cb1500fe2eb427584e91b5602be6d49260812f0cd40118093172a1d6a044c1f51a59020629c852d0c7e05b4a8a4023812e139c011807317d9008e0668097010202242e38173015e266c48e807f00461472057c07f175a205445687b3083a27da011c0cd00fe2eb4040869f0112171c349817302b22ee434c8815004627dc4f488ad1326267c9168901015e27cc20b824513ce042c013801d027214ec01489bb1245042e4f4824513ce024c085839513da02c440381f68217121c03f8bad102a12d2057c07f175a20544258845140628143df84950e6e1fda011c0cd00fe2eb4040869f011213a427386930b7204fc0b981591772205420e87b3133a219c0b780231462090c1248a15153e119c42580ae8047042c03f8bad0102022434980231772044c08a818b140e28a4b42846d146a1c1c513418b810201fc5d6869f004605640c58249142229f4b42846d154a1c1c52a418b80fe2eb4425818b141a1184160418b88ce118c1f58a508047139c04080970112171c00e8023055905ce03f8bad01021a4c0c580891772171c34f8a37140201fc5d68159048609245108aa91096119c134415980fe4132044c07f175a02040ac87f3031603342f4869f0d2619c404b809309ce2fb4872904d21b643c404581890a8e3e9c9cc9001011214e401381af036a201c22b80ca811301fc0c580cd0bd2139c04b8bed03123e9c0bf8bad01021a7c82681590f4a057404486930ce214cc0fc84a9047a06ac971861682b301fc6d58173011205620b9c18b00fe2eb4428809700fe024c27389450e2a05cc872815707461cf4907418b8112020404b807f175a024c29d8539003a008c01384e70f461ed43dc85df0b8a210442392c117da251438a87d9013205cc0ab82df0ece127c8db414f8392062a097c0392861020604480cd048e01fc5d680810f6a4b040b5812e8103139c296809717da01fc5d680cd0a72091c044815928b2024c27485e30bda216442789b3029e022c04087ff21d64b0408b8b430f31091e3d485cc82e701fc87a41578e3629b453c412f80fe099c8724097819a2abc0ab8ab90eea04bc04b807f175a20543d6808913264b0491687bd02e62e6c3e88ac1152255942478a6b08761fda0b9cabb08be04bc5df4157825e13ac12381730d86055a123c08900fe04bc5cd8ac10e2a251455b81998e2e43d20b9cab3019a2abc03f8bad0a7214b455d94590c3609520abc07f175a211c153412f80fe2eb43da8ab90ede01fc5d688150f5a26548fb876f012e0334557807f003a009c097810b0b1a15ac5588199157605cc55985c702ae04e2097c097025e06663af815980fe2f145d6412f80fe) (ReplayFast.packedGroup 6 0x1d0c1d4d2b31fe90e9ea9f8743258a3d0a1cdc6f52a8d09de046827707350e863a190c884ef54fc875851300be4bec3a1873f218e09dc86a439ba58a3d7a1cbc60d04390e2e1c582d5011a4b6c02f8bd715f61cdc340805f21ea0e5c812851311664e7497d8fcd03f24a248994397a1ea3d9c28988b31b463f340eb902487170e2c16a4395806a5d321c5d30d00aa099a1adc0df1d010cbe20283ff046a4a02091c565057103360468123019a0d6c1978ee4870f4254754432f81fa0cbc33886850cf63c34782800304f21d0c74c8edf02e60dcc2988cfa865f144c38791a1125e24b448389112dbe0cbc748805f25f64e74aea8ed303f2168430085610d1a199a197d1a1126221c44968911125e241c67480551bfa0e14197435b85aa03360918387011a03341ad838b011a017c2a090f125f61d0c5f69475241d0d6e04680cd0e860d6a1c8d30d1e2d08062a0860105710336100851301fa597c00180410d821d0cb6f974d121224c48d08671072203341ca8529261a38421cac7430a260104360974d019a5b7c487809d00b21f2c9868f148723150415a83370de21bcc8b097908717150437a82b4870f099c091808d070e08061008002870f1cdc2898541070e010436087432e9a271c1c5839128ea360470a4391adbe243c04e851300b250ac6c08f18871746349538f911ec90e1e6c08f3681131504044424385b626148e886d4831707c4a1b4123811a062c1218123070e0e446f8805f07150e46091977687172bec75c438782460b52199c35306030d0422096348317048c046824300063a640c58e0501be5dda16ac7371e15062e74c889d05aa24b476f891127e65bd478586cf0315090e77f81238666090c04680030602048c1c1d2b32001048e39b90f52aaa048c7a443818b664a6a1b2c0e506c90dd679780df20e90d961a781dd0eb90cce0468333000643ac100c7430e6e017c2a385132dbe4bec4829155122252cc8ac805b17b6575410082db228a5464468433384863d7c67490ea84870234001833306ca090c1808e6086cb000c1b28e13261a5df2180d14106010d96046889d05aa24bc48396df06b742bc9868f488667000c2a3808d1cfe145c02c83651ebe0ccc97d87370ad21cfc893912d0ce244bc09e853d27720d6c94f43658e864c348644363a2821b1c2908b5c84872274496915522b22444b7a82db0f3e145c2a3956d126221c449792ab29ce07fc100805f25f6028434084e3006655c4a17812d05f2090ca26425586e609521b0d30d1c290d7e3cf87a109f50d6e2d081f92ada4864a5943378ac255ec93e43338a2e017c97d80330142151c271892d12624554488812d10e2456402d96172dea55b4ab8879f05b60be447689771296169c3a9857121121b52197c51300b200d49b696f500f6411c2794093ac2613cc04986ad10d90c2e02a87431e7d0c1e00c94cc8603144cac080412e290bbe5be886c85c71584abc917904fd0b76959902485ab2274a70809284e70f8c16d827285a7028ca6c42ad8ac20ab2046c08d20a90b466f88fda82db05b467d42cb8ac2151c054923b10ee19c49b042c58ac20ae2031c1f906a6496200ec01d00c50b0600e8422810b007404242bf803a0b720a6c01d02990ae600e92a2856b0074a9142ad803a5202155c01d22e90a9e00e82b884ff007429f402b803a00aa138c1c31fb5025e3308096811b0234138808d209a09fc14ac33b208909fe02a907d0e863c92138c9c3209909a6483885e811b0234764424d869e1d74188889508ae4a820bcd59109dd0566a4393e4811b05642a0827f10ea02320acd05502f209fc046804302b209a4271805f069e4efc3ae80b7036e0774295852f0a623f6c83285f5049a3df407c953f06d609c4949424d81420244a9f92f9049a10cc14a86a31f050a562898f790c4640d2126c51304f21abcbea417984fe02340ac826902f241540218295069e4efc3ae80b703ba14ac297904d1fb6144c0488737049a3e1c35793dc852b1cdc833427f82b20394046427dae8e56f43f191610c7509ee021967084f3144c3fc96de84ef1bd409e4273a3a2485a138c03d205909be2c2862484d753a4b69426982f23ca2130c13d21a902461058090848b4ebc9b74179a61a05e20cac5f10ce6189a0bcc055209902360468e3a82d70084158408da0aa151c28b8159032a00cc39b906f02d63b2419e9521011a48ec43b86cf0e7e455448890712ada098479481792966200c1224261a0de062e2b283d882d741540ca873720de145c0c58f29209a05acb6f425f869e5014add419980660164271892d025a24b40cc89110f3e5bd212ac7a7115509261a795ba848b193483541f78ac218043469400836b01240f8947683671934ab6413f827e41ba0ccc0a1006601642a3851709c624bc496893122aa2444438915929665bd4ab6807b05b612440a382f9117a23b445789770daa1aa447492cb0bea08420cac003189605620c5d30d02b105e602c91551222490c37796f482e718042d6856124f905be1a6837301b615942b9416d8a7a4a7a0b5c7f9265e41aa0acc7432089055e3009508827f4fcc82a4131839e5af2096c3bb077a216a091c05f15f504761058557038650c208bc5f51f0104560f895070c0e032a085c03509e9033602a8f40819700740808049035e4adc11e93492765))) (q (ReplayFast.packedGroup 6 0x37c9f98bed21ea00e419e923b0d0a19ec1d090f687170ef41e2803900ca0cf4a90873710ee43d45d49155122243dc1658f492a5a502c6ea8e6100a20e2a165c547247652cc16595d50c9a43c21e2c3bd0a2e060c73042f380be00e404f84e3015210fc9fa887716fa0be41799155122204b48ac94b317b612440a1879f26410ef60328743077a3b7a1dac4e307690ef600195c116e1024677f809127ba3ae496c8ea882b303e40ac43bb8c8e239a1dac8e7122215fa1d7c53511ad0e864b490f08723449ca48901a87170bc49fa4389a6e636c2191c8770ac2017c8aa891122de52cc1a981f90e5a4dd498f430990061bd403142c98bea0c8c07c84332381018e02f9155122245bc03194b282e70e349f0413d89ee34ec046802f0a2e017c2a3813d02de15a4338932b10f21354941828f0726333a0b7c92f126221e44389283072649c209ed6d30ce624b491d9155071245ba069d77700cb13dc0b7854100ca04f4025834d11a659b40728bed01a504f605284f702e604f2148c54104ef5014a3b417382de029427b81eb019904f60668065266205ba032c16f014a13dc032931d0279019603285130a2e3982032c0d309ee0194046817305210196032874301a615147a1406582de150406981df255a01920b9d79f02dd019603287432ede1c3c27b80a5019a09040b780d3294a077c30381970a821a6c31d873f0afa43540b98277215a0a3c48295a484ef15f499795a5215d019603287431f161cdc164416f814a13dc13b83b709ee2fb40b742c99f260f9499796de851f4554488821082df4acc069c4f70592012c069828f250a05ba164c4f707160a3c99480d2851f1d0c1478ff4852309041e2428f8522034c2a084f7011a07ac697828f0e860e441648737138d0b264098f38851f0e44a5d839105920c2401880f901a613dc04681eb0e86150439b828f255a41fa1c8c0d309ee02343a185410e7e435402788d686171bc42c8430981a613dc04681eb263a1d0c2a083df1c950b2606984f7011a07ac2a08d2f07d50a4612080d32cde0f120b7c0d3014a04f6b3780cc81a704f487580a509ee09dc09e900101a604f40b7826181ce25e20b7c26101be3d240b78003007a0d0c02f829084c305bc0e080f90bea138c730805900620d0c986826105221cdc7a5429189c617d40b780f9038258c40f4801b28a214c4949833106a610cc8ac915126b509861b586f5252505be0328fa681b31a0404640d387d604f405284f704ee1d0c7f58737216205bc79c80d90aca1a2c1be90ad01a65b4c0fc9037125d05be39b90b10dea190c13090ac827b029427b827705920a44184813d0e6e039c46985310a5613f47af912d2af205ba09ec2910612039c469853127760b240328737027a54fc80e413d836e0c2c07c81590e7e44bc896813d224d0c2ea9f8fc286130b241d042918592406c16482910612039c27b830b06c73d7c06f8e7e85231cdc148430b80e60d8a148c06505920c247e0803f01f20e14001828f80be028c27196df120a4554488885b296645645ed8291051e08241f643098e6e0c2c3a1907b077a432a164c54709c60e4402582c927ba242449887370e860f8cb69963107e50b260328f7307220904032873705921d0c17083bb01ce0d341da83090e7e0eba184c3091e2e34fca6b8fcc875f53b41d78f1b06e63f421dac547006a138c048888f08fe584c27983e10df60b4a164c7370722012c03283eb01ce0d349dd83f706224f2401082c908c60ed21fbd53f1c450fae03283bb8e863e721c8c54709c613dc1c8807307d64f7448489310e6e1d0c1f196d307760fca1f5c39100ca3dcc039806509ee1cdc3a183bb07d602441f243918482151c27184f707224f74482890922aa244449887370e865b4c1f183f301ce084479180df06c50846a59915917b6575424882db028e0844a8c88ae87e7015478e8ff70ff23fca1f1c585014617d474781c10dfa1bec31e439180ca0f8c7b983f300ca0e421f9c7370bea0e1403283f31c2e0fd6021963087e7028c2a384e32dbe24148aa891111ce52cc8ac8bdb0dda082416d83eda28a235436a43e380ca0f8c1dbc043076d0fae02a87431e1d0f967c58f9f04f23e6a1f1c7431c310f8644289131ee9056602f815880cb597c03243df87be4ab471f43df8e6e5b7c72b932f04f2394a1e5cd1108de34da1e2c4f70717029406640e383a24a1a049c7f9265e394a032c0a509ee0124049851104ee078c1c580e303024ad404d8ddd00ca55f44bc93bf06310e2e27b8bec8127029427b827703c601241c5809316e1022e0f797c907ae022c09b4093878a024c67480a509ee09dc0f187432dba3d0a1e2c093014a13dc13b81e301c60f149c28002878b3504298852b01c606040f183c5079619c485e43cb83024e740fc84cf05010f163a187372dbe434c9b389048127029427b827709ee024c40883bb81ce0d8a049c093074106665c293b08127427c02a80930e863d0a049d77d2586078c12080930776000a049c70f014206648d096d3012609e48674093806a1e6c04943c383c64e8a130c73f04c10efe70480551c950ef6b6f8279265e431a1ddc6f5006a0d1c956852b26ce241491143b98a26145c72e43b781c658b21d3d7ef25590e2e073938284ef03341c582772a7e5dda13bd53f04ee02341d3805f15f6) (q (ReplayFast.packedGroup 6 0x19405e813d0a8e1cfc01793550ad237cc04690af0ce21cdc267801510da06cc1844015821a007428b809301a61d0c0a2928300ca04f42a3873f005e4d542b48df3215e1bfc19a80590c26027c00a82a109c649c403c82f108320eb41a99159110a221c4748915019a13fc057868912ce23320a2c0d3003a1d0c01780590a2e027c00a82a10a8e138c43b887b10f22444438892f2ada13fc93880790e6e15a420c82d9028a0bfc462896f23561b543a986ed0776169a032c0d3003a1d0c0498517021a027c00a854709c613dc9aa928300ca21bc4368871122224c4ab687370ad2168437f88e90c8e05bc0b9808d2a7e3d2c92690f282e706eca9f8f4b28e2400a0b7cf392f5a52ea032c065002a034c00e809326aa4a0c28b805924e20bc4017807902ba05bc19a81b7021a133c2ce93031a363c4421c81be80cb019400a80d3003a024c9aa92830a2e016493882f1005e01e40ae816f066a06dc27b808d28ce167427b82cb27e63c420b7c1b70e86016428b84f707be3ce40d393eb066504f60699283005e016428b809f002a0a842a384e3125a24c48aa8911025a21c41af95868127034c00e802f00b2145c04f80150542151c271874307da41f4383885f120a241c190407d899e0a5c1b496f126064a74852830f0a6e4f4200ec3e1003a034c4e1807d0e6e1d0c72b407d81a601f44e18513003a41f43a187070126217a03ec0d30a26007403e83be821b05f41dc810d21d605bc39e813c82df034c4e18517002a0a846c88d8f20fa030c3838268827b145c02f80d30f362ccc0b7907d10be46841c986ad10da258a086c3b90a2e05f406980150a8e54040b981b7038604f41a5828f0b3a21b4438810d22aa244449896d304210a3e16080d302fa0ee40b9828f0e6e0e2a160c0152a7e04f60be83b902e606dc14784f70a2e151c0699501011a02f400e801500ca03bc177813d05810bbe069817d077205cc0e5828f034d04f639e813c82e7145c0699355076a05cca31428f8a2e151c069950116264e541f183eb0e6e1c1c177828e8773007406983f31cba0ee40a4801d0e8639421f9c17d07c2034c58983eb22aa52cc0fc801d0a264e5471784f70ac602348f8801487d7144c0698905125a584430e91a082fb0fb487580d307e6145c1f683eb070a00542a384f72a0202341da81c3039605f478f83e51e2105f606983eb070a0fcc1da84f70a2e151ca80808d07da0fdc07081c3036e15a4b698671099e05f414382171ffd0fde1f584f707e6145c2a380d32a02023402c8015126221c493882f126050ed6069802f00b2145c04f80150542151c9aa887710f621e44888871125e55b427f927100f25b4c16c8419028a0bfc462896f2356169c3a985f3076a1b521f9c3e107db0fac4e180d2877f1d0c1df42c1830a0b021f5c74307890f960c2897087c7560c30e923c87c3007473042138696084a00ec0d3003a270c00a953f04cd0b060e182c087bf0cd42b6401d8e86365c6ca801d002a053496143c5a15e0ef602a8f4286b70f5c0f2952686133d2487b90f1061243d2165c08d167207141cd8fa8803b0b2c00a80d30e8636540238d971f3a06fc14b978d079200741bb92c28597034c00a84f7077a2c4c165920f1f4e1cf419d90f506b653521dec3c501a62dc402a87430b1d0b2e0698b13077a42bc87a8fa706760b2a1e2c51316e10ef638792c2871743b40e58fa886b721dc8aa8b0b22b10cce0df896b01190be63558f0e8597034c01b94d510ee455448882ca85df4cbc42f42db836e5582160c9711fd509e60238101052e00aa0adc73f1e1905361eb804d052e1bd41a28db90792589cb12843d06ee0b049928653029a02140ad40cd819a574c4969155122252cc32895d4819b192432380cc81a7034c00a953f04f10a963dc885684f3019416a40cd9afe52ca054c69f2b4502461ad8f60802b13dc05480cd002a000c1de838505c201949a98e9904f23b9200ac0910006145c05480651e0a3b9400a8eff247e5b4a00ac09100e613dc2908517015203341de80650482000c7828ee5002a3a640708d15070a0b8434d8b5b0cf23c3426d87371e164cb4a1a93191baa25eca7c842f09b2216431a85ec841f1cdc785820d82d6502a0bec0e129e505060be821f0b05043628b82ee802b028401980590a2e151c271932f09e600548aa8911025a06cc8ac94b309fe55b48d0820f041a1e7c16d8651125e24c447488710e3a01ec90b82f927a5005628b8033265e13ccb09877f01420164271886d125a5bdc03d91a12da60be415283e1002a0504086856f205106ce8aa8911036652ca048c00301520ef403283330a263814a9680911e0a09e6032873704f23c2a048c3bd00ca144ca96804109ee02a4066932f09e215f40c18090866702a40328ee481530ef44e180a900050c86488812d09fe1e7c06140a9864202a41de42f39b323da2054d0eb0072151c05481c929fa34ec43b8e6122aa037c7a4805f286650c45c69159200207e4878860d066502a619e84f7011a00e41c280a910ee21e48aa892f07163d24a5981f9078a2fb41798e60878b4a941d0c73f21ed0e2e1c282e101be4d4c5f696d321e10c861de84f7071602341d08039286640041908e6100be151ca1d8fa7038a12cca1881f921e21cfc39b90f7120643d21d0c38b077a13dc04685471e92) (ReplayFast.packedGroup 6 0x2842f896d1040622144748349256608dc37f8b1a8633044402c831b0d8e126a04cc09904f301547ac4099855e007413c804b0116049404c8e771b9607a495992ad074e404c2988353243e4bf47dc8433087a493c07b86c481332fb42f88e770aae138401a805321fe026489092bf06a645bc1f18b83110909e6045920d003909d691c94b684a3450c001408ba1ca022c88a41458372523a045c14500aa007415791ff04a23d642f88043272e138413c86770406022c094c4e104e9022e02193970792147c18c92b3240e40546e78fa10252022c7dd4319a57e0dec20d42798be209e417692b3111a10ac723425184a23d6213ac46927f909468ff81b2828b44540a290fe839b2694bd7814d0a6250a20a2c2af00aa00740a282751eb2153c2f884e10142017c04c81cd04f219dc1018251287a16844428889255623a44ae97810dd21964398806525660f2495e82371ede40546a7929b06ed09e682f8d5d029a4afc9598f7f06a6487c7ed42759eb206ce3639141000641741a492b30672080c11b8c08828b0edc00ec743003a3bda04cc4692531007688a833b21ca49e443e9183110221dc04f805509c2107404c82af0be209d4292849f0366007418c867720b900765bd803b00aa00748458f4f1f5610ec4d0814f0a22014490a401d8676015400e927910ee455402f81448367439415785f1067649e443e91830132138402a809f10ee220413a849f0dd221ec484841d04f206cc19d927900aa21dc8aa8f59071e44e4a59835303f2009c80941b3a1163d3c7d594b7227206ca13cd1230dd21a7c2698db9079218541e0843d264a09e218cc33b0df61bf40d68463230a15f42308f7e84eb17c4b6781a71255040e0238cea81331d0c77b82af083a1284872914100aa11cc93c886110ee144404c92dd222a3d6482e855d2d8d026688a914108e649e439c81ad0afa2184288887709c2019c2f884a7008a060495a92d90132040c22e8476820715742db934b0a160c641f88421085e04e409b810304ea1412253d1410d4d128620e82af21ca015477b8067222a09e619d927910ee12847ac913904f2404a250c5f1067649e443e918310ee13847ac819b1f72127e0e594230b0a4e8224ec05906361b1c8728db70937450459a447f9e4e5e04789441d855e107423f44958aae0e0223fd0e51dee015419d847e883b0abc20e81852246439477b8e77222a1a7c02a8db7006a0cecb048f5910ee44e4172901303f2073c141441da1ca1a9c77b91151f72138402a841d0b0a072cb0485f11eb221dc43e819b23061c04b64449380ce4d2c41685af09090e060178380891f17c4a7f950110ee1444846448d802a4412245c0151ddd1226aef8d7325c1121e34e81ed09a612049fc8602890b49842fb448388664d7a240c69d0fda495a23fd05d222a39dc7ac96d122ae59da110c6eb044111f62f881c90cee18c21bec6f524a20df44cc802100d2263cbbf928a80c3018406e809488ef027c7988f5b283e155493b4085804a0212239c33906763b3a157c2af219d022e045930888e34acc810446d8a3e1fb421a84cd0986106a235d7c320d50abe3a1911a82530a5c1a3804b0aee0abc2cd812925da50a495042afa74a0abc2cf41698d3205a2027c55d009e0ae2234c88d05d911962ac947888c700ecb024461ae623f6a22fc5192479117689c901485cb0b94941445583a6461a229c0ff06b50dfebb1837e812f14d404b44518a6a129a032c1bd00c90e5628c839480ff029403f40858032021215dc55b05750936072824c8343156c0d04429813e10a21cfc39f173d0c7e026831e88935d8c47f42ed81420bb20d3c1a721fa155c7a7443b811a414a108d0b31db6084485a40858af202142dc44399dde052486d44358a3e0b62218c611269510ae09e8f211e4d109e2ae806707ee147c2db96e488470fcc404866e883f107c41788351701107e5aa882716ad107601a803f007637da20dc55d0b6e105e2838412882b173c28444038806448a14ec29d0cf65f1a209d4432962101a208ce55208a058c7ce43eb8b6e0faa205d0e924f23bea201d0f70a323a321fdc59b026d0fe6026810126e22e1a161c22b05850fde3d49752848b432476f90af048a3d0a1f9c4a9094a1cba1f6c8030d2e215a187cf0d1d1a111487b42a7861e510c15343ebae3a510c9a543e380a6155cab8888322dd0f860e3826e87bf2fb46e18e5887ab014c97d43bf844a202433443bb83ca5c021dcc06d28150ed67fa95d11e850eb626d97348583153416043939be240021c5c2f100ed0e06029814e86671444b694321a7fe5b4a184cef720264e4488d42ff8a9a080c33d865685df152433d96c12f1214442d0934a85b31a642fb42cb80ce428a015c04500550b06a7e94db10ee1444b6341ab840606aa15fc68103f63e82147c0390d1e0acc2be92fe84df4d8c4aa826e84d3161431e425b843e4f12122cff5219e070cafc9562842342dc66c8f9483675c1c80341a78a9215347a84175809a0f5c0f2817529dd05f610593b682e7087c1c0416f857e0c620a2d05d287a446a032c55300be019209ec203090104362cd83d50271034e258868304b5033601c9432815f00dc0e293d72879024e26a94fd1fb501960fd82448057040401540599cee4b94861401d9eb2005627b801d0a2e024c0698743028a))))) (q (q (q (ReplayFast.packedGroup 6 0x4aec374848320050786800972901f643c20e6c68102c64bc4255956f10f621c443b9155006e014c682807706a64eaa08bd56f10fa22dc08b915d1c5106ce14b888b039901060209460835703e401f85f5037a09bc9b18d6f0496468a0a9d207088e054a0cec1f90465066eab9844a814703e40518121033a0a8c05f886283275004482418f802a3d4a075c54d0a923a5a031c0eb0e7e018a075d0c30e82018e075806282e317d407c93b726b618a408d81210972103c479889b02e1018e0278063002a529c85c41818996130420341738e6e3bc2075c74300c502aea53848a80c70edc03140978436074c1434063a1865e8c055804f0d2a529ca0886f502e6200c07581811de642fc87d8f57012e154c7da806310ee08fa0c0c903056a098c31b8d8482e702ac02794a72822435488c91031df63d7419d85530646102a081c55300c502ae055804f0ac2529ca0886f5271a040c86a91031df63d7480b833b09c6027c01b936900be21dc8aa950f0591040e40184d301d61ca46c286b5086d03ae37a8695066e1584a53880319f6134c39482eb23fa0fb4371821f0f721dac1bb40ab809e1a54a53941101d63a947cb8fbd1f563c4c19d880326ca154c7b781c30dea02ac031887681d7184c04bc04f0a86158415c82ad0dea05cc34a8337031e0794075817705c6025c14f832d06ee132c1e891fd020605820bbc3db07f5025e0f280eb0ac20ae415686f502e61a5419b82e3053e162404b832506ee132c1e891fd08f2040e33082a50fe1025e2b082b90dea1a548ec8cfb0e5e113c04b91fc81bb0054778406183b605da027c01d215e0abc00e804f2186411433d8181055e0074030804f01ba040c8619045219243540b4867b0a923e740828ff526d64b0c2d08028820b150408240d78086035a07ac0670a3e02540c9855d005220b420d95330b5e130c24240dd855e0074030804f01ba430c822976f0ce603d48578181878a080c8508e5481eb00a42d083c50a9217c417f895b12c2228c44692270751037606e804f00c20074157903f215242cc02a8f3d040602842a786770be252cc442888904da257432c8731256601947f7404f803a435403080f50206430c8648541009e4b0a07ac2af003a435403080f5215e430c02a818109c2134c2f8869f2da624bc496890722aa45fc9ee819b006a584cb5a857d22820adc1da419b83d2382471f8e1903364acc1a497af052e061422986e9285206cc14241818a323952081c319218503d600e8061218647fc18c4061803a3b7c03082af05fa007486a81e101ea06040818169208a19ec10884110355040e14e854902060c3402a8e4b091e42aa186c549219239541c08f428207152481d90411c6a00ec28c810308bd060600a80f5011a393433d80fb1fda0c340c090b4861b0054726808d01ea15241c08f3b0e6e0df485d41e180c20bf4157801d03c2435215bd7311f3907860f0821180aa42ba0d5cf9d208a06ac7a141e181e20c6416582e103c211b496141e1853a43242f88210830305a434c81e11f2a071458741038e0e5ad2030c10300c2007486a82b703023b7a15bc60309020c9c5f5848700da03ba0c0c01d21aa1a7c03084d3055e0bf40c090c90be219cc108c30d215d060604f854903ca06141a382851b6e03bc10b8e4b21563fac01785f10ce635a40e182e7143621da081c2fd01bb007418c4061855e0bf400e90d51dbe018419384810c060c640338bea80c30054108804503020adc030805501ba144485590a72da6040c497945b20e9084600a84d305c208441c68d8929761a7c28f8492871b43242f88673061b0c347ce4211a14e42d410885851f290ade18c82b704890d1e0c281e505150c9e29583ae8633005485c43098f4e143217ec01d218509e634e827884fb5b649a742798c0612042ec8852847f0ceca6a41edaf6e109a0d9d5b9047d00763a1801d21c905660ae867b0355030609e80c0820b181c0ef8d2c803b1d0c13c81ed02b2044400e82af020a418473d96d1110a21e49a787e91df504160f681590222007418c81050a82573a082c2af03da056418c8055022213840828237085606cc19d86ff1c020bf475a41b3868a2c6a082c01d03da056418c805503660cd461884412f1a1fb40f0926f020a11ec24c823c83670abc0f6815920ba080c77b82e51ced0566157801d03da448c0ac827882ef466495b8177047905660d9827d02b2019c28f95f703e2077c21880d082b357dc0db81f103be3ee487f8159202509f60d9805504fa019c28f94450612078428f80670c0e5e4c81c8d2c84fb0c9c82e827d1ded0c26184905c864f0cec77b41b380aa06cc23980d120ba371c77b846d04fb2ddc87f41ed83da0074891832704fa3f9477b427d8d3a1274363854103d6034473b8dcb1b8e000c8b9827d0d6e43fa193c0a51b6e121a0f6d12303da007439c832708da44820f6c0551eb2007434e931d1dee00ecb04887722aa07b426991fd1b8a43fa05bc38d071d026600a90da81173c8c5c58f16803b1d0c872911500aa022c00e82af0132044405b8e0f0632012c79386770be20d1c14b9385036e07bc23f8f1312a616140b1826f11224b3c00240b7811602640888055055e007418c84e1016e0e9c82e40b780960d1c05b8531257a0d4c2ab8e390406031495997c9110a228cba543a78aae) (ReplayFast.packedGroup 6 0x6a41a180530a324beca838083009659b40e7947b2041073e029851925f63f1a041c0530a324bec01a81cf02c64ba4a3d95f310de19c448384f10afa54440418fe2839f014c28c92fb01063e3a0d4c26b06860674135818f0a82541c0ef8f850352012c698966d036e0b247ed41a9810e0674135950703be3e140c781df011a541c2a085190e6e06a401a84e11fb603e40e7886d120a50bc278917f022607820e7c0530142455442d81cf051a4e6c83641df8a8207aca28418f83be0b840ce826b265218042a0818f002a0a9c15c82671ea90a9e2b0855b1ea9063e994870f04ce063a0efc26b0686021c0ce826b0e6e0b8430085412a0e0b1400a93290a821464133808d1f62020ca3d908f03be402a135c0870a32052474c826b010e14641928015010e146421c8087033a09ac07587371e160b847828329006a014c28c82a703f24d444428907260d0a9e68a855d2a7e0f6414c91410dba201427994f9120a0eb48aa81d527ca3ae2135c08704d6111474c426b8e6e021c222826b04f354fc785426b810e00d42a68737088a067428c8f0b228213cc39f8905061e4554a468902833b09e4986819c849753b426c82a7076106760ce824b04d61c3c04382f306664a3cae14333806a1464b5a8f6285e71cfc179419d810e092c135819d010e0ccc13c419daa7e153401a85192282000c27996b50106241439f808d20d6455483885b1033a4d42125c26b04f2021c7af833320ca020c12543338666092a1a6c54d006a1464a8281f92bc64d440ae888524021f3a041c54d0a321b048bf8083120a24248aa8931073109ae13592da86970744a78426b97ae09e4043851900a60d2c1a6873706ee41b413596d31fb624bc498890710e24f741b68f8686ef014c28c83031b465afc97d9023125e24c43958fc886db0124939434d810e09e45eb834b0a321cdc837830319b6539c7e6913720490d2e07380350a321cdc1998003069a204444793dd1f990cce07380350a3245fc1a1888e84f3021c222827884db1b04136427984f2021c1978eff006a146478296b52a7e4502197c2791b320ca639f830e864f07e40ae95e285ab45b47644173802a05ca13cc087088a0b52043c087215d077e0ef8d3084cf09e41334087810e398203ec0e100f90c8e00a8e6885d71cdc70a41cd9bea0bac70341b58a820ad4156868d0de24584a884087810e07340da825f21d506d60e6930d036a005439b90dc836b073404382e121d64ca439b873f21f2041482785412006099c8799095036a3ea213cc1df0c0e15ec2a0855b0b621a346d2832924fa52741f742678a82156c2d88601065e1fbc190827f246212a4287823508021aca0f0cf790d6240d20e6c2671dca0054043827921b60ccc1dc806d209a37c40f084af064e0c8c19e854903990cce2d890eb02ae0e82193c02f24a648ea191c02f0ad248ec497833d10f24d540dd8b0284f33b9400a8267010e436c7a4827921d64134191969103760e4a13cc01504f22fb421c42799e9243ac193854d250621dc8aa935103f21fbc878873f2ba20c3c13c9000864f0cf412543259d323c141ea8ec8864707e410187ef21e10c863469652863b4cf4b8292b8861b007c6184151a4de30c41b3815086131ea418442819d923ae41c38f0482a3054411e41cf827a3492043c087215d04c60e7818526f204c414182810a6a11347f48137002e16ec20a42ff89a6498423d426b84d6574217ec73f009d0bbe43c88a32f8a53f20b5c16b1d090bae0078dfa85c7509411f419b83a6133c1a08441054a11d43c887f10df2066a164c0f90d7a41aa153c2df06390a960e99168840b577c2d08879125e21dc49381c90e7e1a0404f855f2ec60b842a485f105920b9c15282a70caa1c241b6837107460e7437e82052a6e104c47389bd08122d04529416b86e60b24a90824a81ab15941b9816b01a90b26339854910ee21e4493892f0666122215bc0e106d20d0495742a78a9219cc2f88320854b1524339971085470bc42b6429d8b621a4c2f1426daa7e3b32131d57d04d906a683783430dea4be413b81a92629021e39b80871cc108fe2f8909a810f43d4043823f04c643d2136d2b70825098e8268087261a3d241368053002a436c878940725f616842888263269509b666d9001002a436c2d883970741098e010939a849754fc001423f83d24e8a0e6d53f210d03ee0e086b0804f0c0429e8026810f3b94730873701f6021c87a80032a4221dc8aa873f1be23d2487b90011b32574487840fb81f6003c00a904d22da436a07dd0f5039a005411f873f21be36646f890d901f63fe211fc1cd00da53fc43c892f10ee249c39f90f71b3237c487882ef200107368268015039a0ee486d41cd802a03844be4087810e0b840e6421f8b620e5a0e6c015052e5eacbd796f103990796aa3853d2ab1073686d8dab0c0a0a9a08bd35f10ed021e7728087048254fc08b80ed0e6e398c7d481cd1e95045e0438681002a0a5ca9f94690e6e3ea486e9495022d021e7728e61010e07947d3854b0696072cab7887722aa3d246828353268e5e3495d86e909064002043c1e50a96005414b834b0c2651a41b48087268e4aec3748433043e4d7c43b8d69128e386a10fcff922da3f6a0f2c0152a7e0d2c8278e631f5243740e5956f22da21dc7a591550a9a34141a993472f1a)) (q (ReplayFast.packedGroup 6 0x43d46d590db01ea43da0a0cb2706ca08da06ec5290059022e016808b294e1d0c18c40aba7ce05ba045c0ab01160366126802c8117050401680ab01ca037ca5380dd02ae023406c80030116144c7a98365277e402415f8fae811700b407280df22fe242c484918312625afc1b293bf011505ae2c281aa81bb00b4a5380dd0919055e1fa802c829748fca7140dd8c0203742b081cf0155037606e827b0059050601694a7013103760a0802d294e037400a873d1db502ae055802c828707cc1094141810600b4294817281b7096c20340b38b6a48ac2134097868210f497c4091899e0d04152408785fa020ea53802c80d34acc804402d805a1d0c043404b83d20d24bf680ba805b1d0c016804b0106024404b84bb002a01a204bc091010600b412f809680d3052412f8dfe805b012c73f87430282036c288802d01fa02cc034804b0e6e020c1a78bed1d163a1471d8ced0aba16dcb63894f2f02388402481ef017614bc0a1810104c5050e05980db00960504742802d1c7601a42888bed0e6e3a2c2ae96c7129e5e0471081ef0406020c1a780bd046e38bc0de81950e122e4a0a0c0db005a01a4025873717da3a2cb948e3b0b62014457d8e2f072e063a06dc74301b6020c0168069009637c471d953f2d7e368c49788b11c4d036e0598083069e00b407e806900961cdc6788e3d2d7e368c181892f1c62388c48381dd009204048bf80bb1c9214bc1098971256e06bc0a5926a805b1d0c01640b38e8601a40598015009605040468dff064612ec65440b38e86050a048c04b1bd501a6025816b0122012c041802d0352055c709834f01b61594925934d002e01a405981dd1fb208e20abc1a90106012c39b83608123020c0d4804b0e6e005404885610402012c04181a9002a00b40ab8e0d1cd2036c4ac80d9277e38ac1ef8e1c82af1cdc025808303520054048964f1c2502467378e1502ae01b406d89592c3a4efc9938e3103f2388cbae809083c300ec04f84e1039253f42f882e7143221da0d4c0150096020c04b81a8839f150415c404b8e86012a0b5c38500aa384a04bc02d0106012c04382e1012e05040b58e04839b0d4c8c0416b82d638ec6f58e851c264e446f88e2e82d75d8c71d81490a22577c2d781cf2c1e4cec8a684d105b105060258e05010e012c041802d012e050471d8e7f029214440e4959d10ee21f439b918302d6157474296c71c2505ae74382e31c290506025802d1c7639fc04b80830096003c0b580870096020c01d959d029214441028e86812f00b4041804b010e050404b418f8e7e100a0a0ce050292144411d830d130d025e01680830096021c90d85431cfe14444c380210562144449a898700a2025c0c78da4812f025c6fd81cd15f637e204bc4e10076024c43b9155012e0bac2a694e50e6e38c204bce3d24aa3f6a016c0830096021c170802d0286039c1a793292c6207a49df897928a2025c0a0851307ce39a470e8e410ce617c4360826f03824acc715414183d24e8c95980e7277e4ca4267873703c1025e298801b099e1a54145828724fe0894a0b94f8805b020c025808705c2050c9599631002e00b428880e7277e4ca44c3930d012d00b6b18834f03d2039c4bc93bf2652133c959801728a214ac1fb802d01ce1cdc0f083b90496450436384f316ba2424b248931028239f4ae985690a9238420a0c6950b620504112828b2a8a4c2a0f0ce311d020a2471141438106012c0a18086812f39fc7098e851c5e025c71041df90060c820e7c00f1d1506a66ff819d897605220c7c5111bd25ca20abc511126a39ba0a1c0571c09025e33995ee81073954025c04b19c2012c40a804f0106025c0ab804b0b620c6204bc04b2edd020e04b80830096021c864814305f9032e02481d7232202cc29780ca828714640a1904506063e720a1d04502860d341e24143828615341e24143806a146427094e3125e241c2798ff525561a042fa81bd2ad60b4a04bc0970096432204bc09700960bf204bc04b010e5dbc18c8695002a191412080350a32138417085b12a8a0efc1de80a10a9a014c04b90d50cfe0cdcaee95f3214224bc49689310286241c8aa812d10e213c427992432ae215f436082d7092210641e683e929f2179c8e78c9a812f153405080350a321384119821d03f217bc9a895671109020e0258083010e3b7c04b90c880ff01fcab0409780aa14648228ca91e85020e0258ce10096021c6db80150106025c85c408389a6015428c869f068e063c0e980831e7e0be4749418f80aa091204bc087009636dc28c869709a6025c1a3818f0b6214640ce8233043a07e42f78f9d0d560bd47f8419d8a32067435591ac833b1cdc7cf418f9dba3ac41448ea081070a1c193828a8097012c986804b010e0cbc041818f002a11140078eed1de209b41ca418f810e0674025832f010609041708445001e06a40c783951e161ae48a0828106e625fc9be837e835306a40c78395164a45020d4c00f088a00d428c84e11e0e0e54b6086c1125e24b476b8907268613c4bee857d08923aea041c083011a1114107418f888a3c12041c44505a9012e1358343010e0674135818f010606a4a8381cf1e2e058c0258519052e3d8c1ca96c10d7224c416688712e89073e0d481cf2b860e520e7c5410e6e3d940fa827683530d0c0ef8f288107063c135819d010e) (q (ReplayFast.packedGroup 6 0xf561a084412ab2076429e89a90662006c1ea415182a246021eac341020255642a8831303b2110429e860f06ce4aa4b5e8331080a3f9a1e7d43304890f3676a95208793094c9c881dc810305ec040825280c34d1c19f806085a70b4c44294e4874300bc99542a3a566083a126d2b3073100763a0801c836b0e841a3417182ba0a8a051c1c102e100f601e80a2836709340d940c18aae0302095d4a5036901f6095807c803b0e1400e43c58a7a114214dc29b282d0ef6307845483430ff40d043b98ac2108a1dbc73904ed045e0e1811709a90c06a2e853d06010ea6270855901421bac1d443b58e721cd486a43b1910a244c6be43af8e72052a1d4c8eb296d0e9e0058b2e87470524164413d827a0bd21d0c05705d50e7607480dc852f015c16440618dee0a5c5e140598c0e0182005c00b00b10e66005973c85d3002c174439580164c3a1c9c00b2b4d0e360059120870f002c6e3437d801637221bbc00b19c90dd60058d4e86db002c77c4363801636ca1b0c00b20bd0d360058dd0868f002c700433780163b12199c00b1d690cbe0058fb88653002c6e943278016373a192c00b0d0d0c8e005851a863b002c854431980164312187c00b217d0c360058d8c8613002c6c5430580163bca181c00b22290bf6005911285f3002c77a42f58016416a179c00b1ce90bae0058e5a85cf002c6cd42e38016367a16cc00b21ad0b5600590e085a3002c87142cd801643a2164c00b21c90b1600590488583002c7a342bf80163e8a15cc00b1b410a9e0058fba854b002c7da42998016387a144c00b1f790a060058d3884f3002c7bf427780163e5a137c00b21cd09b6005911c84d7002c73c42638016445a12ec00b2249096e005903e84a7002c809424f80164182125c00b20b109160058ffa847b002c7b7423980163f7a10ec00b2021084e005900e8423002c80b420f801638b2102c00b200d08060058fee83eb002c86141e1801639da0eec00b2235073e005905c835f002c89141ab8016372a0d4c00b2201065600590fc831f002c7d541838016399a0bfc00b211505ee00590fe82e7002c774416f801643ea0adc00b1b6905660058e7282af002c71c414b8016393a0a0c00b21050426005909281fb002c83c40f580164262075c00b1c850376005903081b3002c84840a980163e3204cc00b1dc102560058ef6811b002c789408b80163d62043c00b1e9d00b62ad860104fd008e0058063207d00560ec821280171d0c04580a90046023407e802d19d2002c0528073002a019c04394a70a3e0c24a22815d03123c5c92481c510fa22dc8c183c51ec619ecbc0873f0e6e09741b18f691ece12ac04c4087805a0054033808b0152008c04680fd19d2002c03980950a220c241e294a70e6e3d8c7b38549005216dc2da873f03c23da40438362812b022c011800b0292268404a4015802a008c0168ce900163d4a054c02d0116008c0468ce900163ca2046c02d0107015c03140238e8600b401180df0421008e7a4800b8e86022c05e80a5005a008c033800b0106018c0789045294e147c16590cf288a05647ce408789ae0262041c02d00160c440238023067e481c18e851f26120c1c3b486f702fe551c084400b8046021c011808b011a0524288854d00ae00ec01682e1002a01cc8a080030e6e0cf4a90887f10ee230c8aa89270152016c39f808301b21c44101867b00160174ad688c10566103418288c5235656dc32d86590ae216a206cc02d00ce05242888309226a44cc2ae80290b6e0a642da880509ae48ac57e40a9aa4221dc39b802d00ce0c2483780290b6e529c2da906b0e7e41c426b809920ca44e41684099805216bc4169659086902360468023005a0b840458099000600e439f90f121ee1cdc87a846d0aba0b04875409981320234016802300ce022c28f904d017a029401680e903064ad487890eb0e7e17c487b958903a602a204ccb4f0115023601694a700470c6404c82e1005a0c44023808b002a153419f83cf25720c743ca86f70046140c1a9843301b20234b3a95472011036601683cf067e011c18892b90f2a0c7437b802306ce0a5ca0b876101d20f240bd40998116005404c9077214e483c4d0409981161b1c00a854d01b2037404c814900ae123412981e12211037600a80a50e7e436c21c8003222245042b3833d0d320d0463b40d98e6e005439f910f1b32444204ac02d06ea33a4796408b811603d407582fd01b2055c01680e519d21b1c8a0809501ba052c9df802d01ca056c0a08f1682b74efc7c2414b829619ec0ad85f107c1056e01680e500e60d8c0a0c2030281052e01690651e5219ccaf783651fb5025600191410d8e055c01680e5008633a48358f630a9a0054884806701ba449c235814b16e6144404a92150ba63f1c2c28b6481d71d0c76f80eb0e6e09e2075c7431dbe05bc01682e101ea56fc3638ce9011603ac27087371e0a056c7858d151d323bfc050817309163b2428f855d105a00a410185b72d8e16842da85af129e52fc26b9261090a1bf465685c70a02093c5c8417381163c14339815b01ea56fc363802d01d24e9a0b7c02d01ea56fc3638ce9011605bc39b82fd02b63c2c74c869902e6122c764855d005219ec10185b5182a08f437a83f282e7060c016416f81163c1207ac7431dca0b848578015005a010c07287370e7e) (ReplayFast.packedGroup 6 0x6605e80050b32006404a918d03e20a44088804f0312205401a85110a3e094c0e7804f102a541c2a081f102f63564443891517b61b3c1e280b50c8100d60f881890b3204dca83818b057a108423797e92cf20f1200cc11500b20d1a002c2c9065e006400280670ac2010c12080570d2a027401a817b0d5616c4aa283bf00d100d634a8057048200d4029809d03ea0c0c0bd960924821fbc43b81bf04a607e48aa91530a4d010e322803500a61c3c0e780af00864fac0b1924902f61614a11851111ee21ec35c9141130e0f1c438838b2891010e322870f0606073c05786010d1a058c0e2924902f64ce443e81df03f222dc0d782591072095a01ed53f0d8d001603385610032010c01e85b12a8a001434a9241077e01a49ee890b2306161412985f503825d7431481f90fbe08cc0d74069a4821a542d886130a22141c4c3838704a653e4a2185f5038217942f5842d18ea1ee421281af28921f7c8a08268800b028c2d88585006a014c2888987012a073c0b181c728fa094c1cb81af00d252840fa895310e222444848077000a4d8c1a782f10ec64e7a01ec01900ce010c0398bed01461a540bd948b0ac200f2051d48b039d010e05180c30606158434a860124fa02541c3804281870c0c05e80950ac21a34300927d0b620ad409581a0814701cc5f680a30186041c0b940c386061a542b0803502060252051c07317da158402980a322aa454c18186010d1a030c93e843b02e651040958204818701cc5f681f6814721b497481ce813b1454051803d13420c34184830f0186180443c890728025584b08886d022624ca01ec51527ba241448895930b42154c1af890f013a242c449803500a60284270812d22a645542c28645280252cc8ac89332ae203ec4c885ef0412081c16b816701f20704376803d11ca0a4c9e5410782b60d8c021816e820718043489401218103eea599159285e057cab840af8a2a154c01a816325d234cc437886d03fe241c8aa891109e613c48ac9593062e1aec12140698d060fa2033c32f00d2019c0ee9337060501a619781dd00ce006404a8303256603ec1294067865e019c0528019006a014c0398069070a582419d8db710f2028c0bd8387015e07740e78557270e0b9434d825303f2075442e83a105060a1c24b85110322106a051c0352c1221ec43888771222455419d80530142154c1c794b32b260d5c1aa8147006a13840968911067614549f481072812560c1af894d05f64b42034c069039e015c0fa406980a601a2033c01d03ea097c04a401980320782021c6950a8207ac18582b480330b2419780430032019c08180630146073a081c0570146092c0e58585098a0a7a051c17b249221f48c1887722aa07148ac94b306a607e418180a30b0a05b41f14067808600640818063039e05ec92488770076017ca1984b304a6077430385610d1a1bd403341038086006402b81cf02f6492443b9155007650cc8ac81cd04a5028e02f806989660772033c05f0aa6455448894b322b207e41a983888087019c04a8153065e018c00c803f03da010c06e824b0d8216149b189051216454c449918325663f6c0518b8a808707b4021816f02fe1b040b58068808707b402f8553007e1bd41a492b3043a06e42c281c7192e08e436094b7008624144018693020506e602f8553042603e40dc81fb29ca4ea4442828d11460de4198421d80be154c9e694b3110a4aac4518391192e5e0410e41ed80c6073c0bd86f5257e4bf41a9843322b2221445181ed01f206e4aec41ed8736094a0a9c27b012902ce1fd81f480cf07b4a9f8095065e45041b283f50606094c0b581ce80874d8c48591830b0a05aca50821080531b1c005831b166900660f082c902a61b1c0338043014a147ca5380290b6e16d4059806316f645ac00c801b065e4504a11830300c6450405e82f900460bd419d941d1fb61104b0088a485f302940318b7b017a580461893cd164d02ce1c282e101650ba62db869909ae59642fb404382a6078416486c705d200a42da851f0b6e529c03382f9065e010c8a080632ce20dec17e82f502d611c21bdc063039e15741bd8302827b4f3409e42f9a282018c05e82f916f60cdc8b582030036580459342e989ee0ba405941ed8a520252059c0290aba019c1fb82b1012e006c0594153aa7e07b40f094a707f600a403180bd00ce029428f94450b6e15741fb8d9502a651ba0f6c1ed03c10deeb63938883db157403383f709ee0ba402380290b6a07b40a9c6f506f6054c93342c7858e241215ac54105690fee3a0804e82e3078c01a83512446243c04e942f02e255c21f9d14105910eee00b801f0776510a1f7c06302950f7e03182f285b70cf4a9f810880f70b6c487803500a601eca31886f036e21e41f7928285b7220416d83de87df0cd491143df806a220404e92832ae250bc19a8170834318042b0927d2bea199c4048725034208d214fd53f01b900ae08081d927ce26a422083df2d7a1d8414f91d9094a00aa1e0c1b11c5d053637a8db907820532069c1bd24d2254406943ed86722eea057c09503ba0cec05743e989621f7c31541438622050a1b5c36b0dea35ec85243e7817a0f5218fc0f7063d0f8ea5081ae87c303ccbe480ea80574c9401543df8202076422089a91aca10141ff92a887b706f40e4833287b3096c1ac833b023d)))) (q (q (ReplayFast.packedGroup 6 0x9434a85b1077e5514a53919b030a029402b8db70052013409281e7060607d458b825310f606ac0e18909007a144442f96f928c61ae42be82f12bae066409383d301b500f6a53804d024a0eec4c34025a94e078200fc1dd0016007c0128017000a01cc0528db703ce006401e804300a600ec08e825280870bf4187827d042500f603980a51b6e04c40fc803d05ca0aba01ec33b067a0f9407e402580160a5c00b401f802e006400580a5000a007c1f783df00c636dca5c837703ce2c5c0ac88772272083c0988219042a0fe4014401fa68a06d200bc2c90016019405e8019000a01a400b85110292012c0268067003e0094181887703ea454c19d81e104a610fc0ae81cf03925be42be831f1fa5007e2d885990d1a077c19087ef10125a6411a85e701fe473c09c401780d2019405e800b014a03b401d80190aba001428385b7007a150c03785932726261c36d801f002e008402882ad00fe0094014887b024a21c43b6859b1f6e0f7403d815d232604ec0218079059e58a4233840312721e1c20f407f8b2600ec1c2814906060464049876d10fa166c8c1807b0806094c93481ce80f71ed414e406f80d2002c033c3c9039d00f603480650032002c11d813d007a01bc0ab82f500ce096a037c00b003208ec1e4403d8016019405e8069003208ec11b80a501da04f458f80050b322c84276803d164d01a60058065003201a4288814903ea2c5c43b81cf03c245543a096d1035e087c0ee40698016029405e80050032019403485430aba141c2db807b0c1a16c46d29393130e0e5c392801700de19bc117807f04ca0d3203fc59302020aac2039447021901ee0e7800b017a001400c806500d21574181959d10ee5b1c0ee4069814a03b42cc80690a220524b98802880d3076c30392b713524a442cc855d0a0e16dc11883eb288e0c84bab84252819019616480050016006403282cb017a029407840658032147c00293090596529c0058385062a0c441d282e108361b1c8a08065088e4be2032c0bd046e04f4604833d05b60e749c882388087023c0a5401985920064021806480cf0cec1724065801600142908bed02f6029405e83a703c207d403d833b016d010e00c806300ca001400c800b02f61c3c02f81890086012c4b8802510ee21ec8aa8911121252cc8ac80c12baa2f6cb08827310bd010e05e80a501e2062402285110086026c6ee81d912e202aa032c005001605ec027d43b0085012e4d080028033002c14b80190ac20daa021c03b039e50cc12940198016010c0258bed0032052416282d105aa0e04175404b800a062402280430016012c16282d905a20b540588443048a15f4bcb404b803202f4025843b032a4e441ea8204809700ec02f81dd039e053c1814043801600140b4804317da05245d482cc808705a40f985990312050ca1d915f030e05dc04292030bd214440a482c505b2050406682448083072413840258076582403f4019817a154c0d3400b8032010c020809505920094031800b0d8e0c6c8a0825103e90096002818503c605dc67b92a700c61a548cd8561255a0f5c0ba83512f1e06941ad852f0a6249fc2be802501ee354435c919723a61d946d8835305be060497e828502c210cc0fc87f110060aec5f6804b048a0b5416c85f51aea0ec2025c1e3255a14bc0b884ef0326060a021c0190082025416480052566597c0c28043060607740278053000a01241a486f503c6155c032802501ee012c1988353086645bc3628885040208e445f8907297a0ce417b827480cb001409a81330afa0f1c03280030d8252dc19c82f7119d019607e8201058e52da027c399000a01241a486f503c6018c032802501ee012c19883530866013a032c0eb0d82052c19c8135026615f41e394b7121a230c00580068087001437a92b32cbe018c0c28b092f5606941ad92fd06a61ae42be80f70866010c1cc804f00a6042c482915522de155c0ee404f85e6083c105941480870bf410986c502b1010600280190786025201ac2c505a2080c18e80bd03de00d40a083392566091411b965f05aa06f41a48b92806b0ae405e97c906a206cc07940198592006401a809500860104039804e8087010403981112f920012020c043009e010c36392b3000a529c95381cf03de450402481f506060d24020820502fe06f41f64041a282094c0fd80d3037a1c3c020806510061cc45f84043800a02f415083e100860012027c11100534504014404180be154c0fd8d592896034c44280f5117e241c3608339008100d600c8095006a073c00292a700ce0c0c0278049070a046405e81ef069e02ec297853104a607ec2fa81bd02f654fc363914117762e6491885b1077208d4b4c841b0e1203fc28881350afa05e2027c00503de013c0fd8252809f012402780252735019e0029505045208bc0fc810103ae01241c28119009e05ec2d89545020255f40d58406809f014c28a8b51296500d604a803503c100660e780950032013c0398005017a03cc065813d046e5f2402cc31b00162c62027c0050e1e012412492b303ba5b44444895d110a228c95585570606094c33b96372ff249a4398402b831207640bb802a80870534bd587570bf9006600c80950166001405e803502ae0bcc0ac82030cee17c41f38237041e06f40f7834f172605544a787090c4d00d600280e5277d) (q (ReplayFast.packedGroup 6 0xbc583800b03e9005e005804b000e0eba005c3030016001c0f0400b80ca005c02b80070002466c120804b0dd600bc2ac870f0142091417382e30bea135408b887710f210cc8aa908900164c8c16c851106a6156c2d891d900c1005e02586eb0ab200dc00b8279072a53fc84089d910ee016c11e4017809600bc00b809310ee45541298465039d005e003970f0001001e02580290606005c01c80650056001c16580e90076011c0e7401780ca00ac165803b004e00a400380d90282005c1ce402b804e000c0bd805f007201bc01d802900be00ac1e6824a805700e401d8065014202f42f8833d211221dc056802b008100ee01d8027000500ee01d8007070a0b84022851101920772022c3a3000d00ee01d94a703b900ee19e8065017a073c01580808053019492e82c900ca50ec01d8029294e0f2201dc00700ca55dc0e74029800e0194abb8029058a00ec21d402980ca00a40bd803b800e55dc027402980ca50ec014803b00720f3c16c403b800e0e740a0817f22fa08e2014c065000e00a401e81891bba457a014c02700ca0b2c00395772876156416c8245058a050402f81bb03f604ba013c065196e001a00bc03b008d001e03f800500e600a4003833b000a434a003c00520de009c1648007002e00ec002910f000650cc0f29024804f0b2400b80a516f60b2a003c2c90d82005c0c4804505920014013804d24f206b4460887f10ee15f43d888c3000e0f1c09c8101204901360028360804f0014178906f002e4c240c480450592001493c81ad10fe21dc43d857d11864554484885f0a2246cc183802100a204d409c8711036e0a3c3d8802722b20d4c4dd84570655009e885970f2015005e0028037076e0a9a005c02f00a600dc43788850b2d00060008037014a02f40ee804d00ee57444428879002e03bc03d800b03ce507c13b400b80ee077405280bd002e03bc1058027001608dc02c407b814a02f400b80ef00ee0134013800b006e02a40f3823701ba07cc0d8401783ba000403b804d004e012c03d803701525744444895d005e014c0b480f50f8203740c28057002d01ee0ee800100ee574444288790ae90136005825303ba00040178c7b0605009e0ee800b000200bc0258559004e013403b95d1041631ec44289d905aa241c0dd97ab04961ae4b4581a4809b00bc01b823d18f60a92013c1dd00160004025870f017a009c2cc80772ba22214451804d08660f5c1a297af03e611d41cf92ba80ef002c129404d809a082c2fc86c5033e03dc0db972e804f00dc11e82bf2ba217e42708468801707740139733004e002c0258037017a05441db400b806e002c1974065806e0cba013c303000212540258559004e0f640258065014a02f407781d3030a563c1da4065806e0eda013c001092a012c3878037014a02f403281f9004e01dc3fa8675033603b413c86a10626202c5bc4027870a0b8401b80bd004e0f5413c40278002012c2ac803703a60eb40c2807b023e0d4c013407b8502074c19a808280cb000402585591a4a22244ae806500ee021434f807a810b15644ec8037017a0f541ca407b809600042ac8d25111225740328077110a21e4941833513b206dc1c282e1006e01ec1408083812211043f583bd05fe4bb49e7407b809600042ac8d2511122574032807709a218543814077892a00dc127828906521c0a032c5f12e110006179807702ae080c05280bd01da01940a5803705320f541078237078206ec0aa81f310ee0564a7e82ef00022214a1e407785d6019402b814a80cb0e141d7804a808f53f4023887680c35214284405b83f2455403d9322808f249c8aa85590105010e39c804a806f012c39c8005071a00dc02181ce806f0b24032924910fe19b443d890900c2017c270888105da01dc0048891038a00dc02386bf00b601760a481f480b713b4191811b024224640b2968e808f1cd4032924910f6242442f806100be0c8c48d8965122e25bc490887f0cda138444082ed284600dc27a858100ee1bac43e88b710ee45544af81c5008e017c02e855922aa016c050874d0e961d443e382a90dae0c94391835d017e23b40b28258808f156402380c5299e07ec2ff40778dd60cf4a8f86c122fe0c8c2c285870e1a246439a87c323c101862ac924910ee45548b781c5085221fc336888109c20194176804706fa01da023c35303c207d400180470622018203bc6eb067a547c36085850b02161c38687190e6a1f0c272949680cb01dc0fa8053010a21dc8aa800500c9021603b80432506492414a4077859213840298043006e0284042833d0aea547c360887f10ee21ec46188711122073c0e2816300ee043c93a40858086073c002838d02c6014c01b924910f621c403b82f110ee45548a99441038a02f40a485150a220e141708043014a01cc076855913b24c8c1a98003067e4aec1d584972f1a13241ba820526264f32041c6770be2080c11f871f299d01fe39c81f480f70d4c180407986ce5bb2021c04300a600dc037c005052e0e3458381f480d300141374067a726261c2ca802c80cb45dc1c6404380860b22025c0050719010e04181e0807b14440a4402980c609aa012c337001e0db200fc0df02ae00bc049401986824be2002c0050591005e08e93e505aa221496988792a420502005cd111a6e1164a3240058016001400c8017003e) (ReplayFast.packedGroup 6 0x37c40098009001600946f8800080170adc004400180120adc052938b00120004127800f04b900168ed825880030024000869900260014070821703aa4e02002c2c9039e0254002800900020e1417080df001605242b283730a222fb400a960f0af60ba200ac00907e20ff41138b44800300240098017134600241c282e1000a0064113822b24d600240e78303002a000200cc0090592037c00c81cf0292003c5f6838d06e64b8200cc0092a7e009200bc0090026037c00c82c9002e08b434991a926ee0674012401980120e1417080e1042e136c34f94c700361854b03401780120e1417080df002e0c0c04a800303ba0b2402b81cf067a0524000800f08fa14445f6838d0afa01b42db837305860dfca238018803b004c005c00b00110016004800527e60954193401b8012037c1b884c7076500661e88d76802f002406f81e12ec636ac6dd89891a29004e9868008801b0024006934101a10036111869510e64c148c78cd7004201ac9808589089e116ca7c886a800f138c01986eb012a027c8ad4005aec6056a000c2c90002003c02a40018c260b240028007000100161648005001233a40f084bb293100161648585000a003400d801303c2035ca53836d2dd609b2009c01b00da157c2c281c702c65264009818d12ae2204a7f836d117207e47c880ce801b065c164800919d201540f0837302c64b840fc88b90019001e674800680271444009400584a60b24002801703c10016164801f000a00748c593e3233e224c288887d29fe008c00c8d8102e5008e004893503b9007616480730c260072002c2c900e6184c2c280070009007e03986130a2a467c00ec00700030004046401b80023d9a00cc001010d005e6748008802724d4136400d83ba08b412940098002022a003c055065e0024003887d2ac24c3404a4009a61a002419b916507b500268b28040800f460c0f0800922ca001a004d30d0a86078400481231b3217bc0d79097039d002601281490a22145449a813f001e06a2003d30d09c2001c012809f001200341b08221003d0036986800b801e0e32004c2f5001e09b2003c1dd0e660da498680090016001c0fc80d480170cdc4c4843a80131ccc1b487fb03f2073c003c6f5230622dc1c282e10cee063412c857d02ba0d048528019012e0a6c00d95ed08ae00aa002c001011a161416040018086001400081dc800b07d400b800b2cde001c02580050e6a03d2002c007001200140058017254e012cbc893290afa0034009832f05d651f41c1401389ee52dc482915512221cd497b88ba801b1cd41274009801614a400b4007801618040448016800b07d40bd800b0c021a3400b8541000a02f42ad85b1064200b400489af05c2099c073801d00cd00060138001070a00340398013000a001c05e802304c64634a8383cb01e5009e01480238e7200060008095001607d49758012801b001c1818013002e012400685570c8a001405080bd03e246340188115004e0394011831904020c7437585f909c223a44ad87c102d24352013c54128ee052a006c027070a004c002800700020db41828347013250ec0318333001a0cda013c005004e1ce41354027870a004c3228063006a4acc0138037000a001c131800d042500deb2f8012804f0e14031800704f6092a00ec1eb234e175caa14013800e0c0c00b827b0026138400b801d065e155c002802704d6055c37595530545009e1978017003a001401383612da22214451949105b9009e013801d039d009e375832f0026138400b855701425b44aa9888511d217bc044873525660842009c027003a005c1978069058a0c741ac873b00260b340828244804f005c013852905d5009e1978017003a0b14b688885114652441c1401d802e0074013932903e900c698e93290295009e00e8017000e0c3c01383f502b1009e00382d5065e00c40298027000e084c07c85f90416001413186eb002e00741878557014213849e382ed068606dc454886328a2068c146853125910076322801c804f4acc00b401381f20512006c5f90251002e00383028013182c3e9827e800f000404a80270012039c02580a10dd6002c0068013277e001c01b8109015251b448283f326c500de003824d0026009c00480e7277e0d3c0f494510a6214ac1fa800b00961bac1c282e10ab2028447383a9120a161439a917f05320a24288851500f20a6c26c8417031d001e00380088027009c004909f0016002402582bf000e0b442f882ed256622a40be8244801b009c1308008801713840258559004e002400382d10026003407380bd069e4efc0f4963128a20afc00d8531256609140e083931316229c44480c7065900260e7804b0012002a015c135026e03fc30c4009801200342ac802b001317d4375855905a60bb400488a91fa500ae009944a80174acc1294007808607d400582c9008604640028695000e0dd407381e9099e0d3c05c8287051614c4112829b29f1002e84f832f05921a542c2803f038203e407381e9099e0a1c14581f902ba1b82003c0e70436074400587b7000e128c596402980020014785402780fe012a00bc0010129002e07384db0695001e0e8959501c5000616480070002002c02182e100ca005c01384bb00b9009e3468599048e18042d8898726720c842f280710952511a00bc51100b9002e025801700a6))) (q (ReplayFast.packedGroup 2 0x7400980030012002c0dd80df03c200bc053887722a6003cb9d836f002207f4a4880050591003e00781dc802754fc00e40058012002c0a480df03c200bc053887d116e21fc4618385067a1b0426282b311821e0c03a800504ae19f4a1c400f8dea0ac4004933500161ad449a803d0591002e00980948003) (q (ReplayFast.packedGroup 1 0x38400580a50002037c0f0838d04a607740bd86eb067a17e427180070b56070c19781e70605000e0018009000a06ac03e4005839e00140008252800b) (ReplayFast.packedGroup 0 0x2c9001201540048005041a0024002916d0012000c002800d1276)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37278 : (runProg 6 (evenMask 217) (s37278,get4 s37278 0) p37278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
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
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h56 h85 h94 h98 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3241,(R (R (R Z7358 u52 52) u98 98) u116 116),(R u1 Z3 1)⟩,⟨Z732,Z4112,Z732,Z732⟩,⟨(R u91 Z1390 91),Z5206,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),(R Z6723 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z172,Z3380,Z7511,Z172⟩,⟨Z824,Z4436,Z824,Z824⟩,⟨Z1553,Z5500,Z1553,Z1553⟩,⟨Z2450,Z6872,Z2450,Z2450⟩⟩,⟨⟨(R u65 Z437 65),Z3619,(R Z7774 u104 104),(R u65 Z437 65)⟩,⟨(R Z1012 u52 52),(R Z4752 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1789,Z6046,Z1789,Z1789⟩,⟨(R u54 Z2758 54),Z7025,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z602,Z3828,Z602,Z602⟩,⟨Z1194,(R Z4901 u8 8),Z1194,Z1194⟩,⟨Z2126,(R (R Z6387 u52 52) u116 116),Z2126,Z2126⟩,⟨(R u57 Z2955 57),Z7196,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3271,(R (R Z7388 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z758,Z4180,Z758,Z758⟩,⟨(R u91 Z1422 91),Z5324,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,(R (R Z6760 u52 52) u116 116),Z2348,Z2348⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3441,(R (R Z7562 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨Z883,Z4524,Z883,Z883⟩,⟨(R u91 Z1591 91),Z5678,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),Z6905,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z484,Z3660,(R (R (R Z7813 u52 52) u104 104) u116 116),Z484⟩,⟨(R Z1041 u116 116),(R Z4775 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z6154 u52 52) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2824,(R Z7060 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z643,Z3866,Z643,Z643⟩,⟨Z1233,Z5074,Z1233,Z1233⟩,⟨Z2170,(R (R Z6540 u98 98) u104 104),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7237,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3296,Z7428,(R u1 Z45 1)⟩,⟨Z777,Z4272,Z777,Z777⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5410,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2380,Z6797,Z2380,Z2380⟩⟩,⟨⟨(R Z322 u8 8),Z3491,(R Z7662 u104 104),(R Z322 u8 8)⟩,⟨Z924,Z4588,Z924,Z924⟩,⟨(R u94 Z1635 94),Z5788,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u54 Z2560 54),Z6934,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u27 Z515 27),Z3716,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4807 u8 8),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1940 101),Z6226,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u54 Z2874 54) 56),Z7113,(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z678,(R Z3980 u8 8),Z678,Z678⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5100,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2253 108),(R Z6608 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3110 57),(R (R Z7279 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3322,(R Z7467 u104 104),(R u65 Z115 65)⟩,⟨Z805,Z4360,Z805,Z805⟩,⟨(R u94 Z1537 94),Z5474,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2424,(R (R (R Z6844 u52 52) u98 98) u116 116),Z2424,Z2424⟩⟩,⟨⟨Z387,Z3570,(R (R Z7742 u98 98) u104 104),Z387⟩,⟨(R u91 Z970 91),Z4664,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5996,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2642 u116 116),(R (R Z6993 u98 98) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z570,Z3757,Z570,Z570⟩,⟨(R Z1170 u21 21),(R Z4867 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1998 101),Z6332,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),Z7161,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4040 u8 8),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1363 27),Z5163,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2269 108),(R (R Z6674 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3181 u30 30),Z7314,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3257,(R (R Z7366 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z738,Z4128,Z738,Z738⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z6736,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z182,Z3386,(R (R (R Z7527 u52 52) u98 98) u116 116),Z182⟩,⟨Z828,Z4460,Z828,Z828⟩,⟨(R u27 Z1560 27),Z5508,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2458 u44 44),Z6877,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z455,Z3635,(R (R Z7787 u52 52) u116 116),Z455⟩,⟨Z1016,(R Z4758 u8 8),Z1016,Z1016⟩,⟨Z1813,Z6066,Z1813,Z1813⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7030,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨(R u108 Z606 108),Z3835,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u56 Z1205 56),Z4988,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2138 u44 44),(R Z6456 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2975 121),Z7201,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3276,Z7397,(R u65 Z33 65)⟩,⟨Z763,Z4204,Z763,Z763⟩,⟨(R u91 Z1426 91),Z5338,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),(R Z6769 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3449,(R (R Z7644 u98 98) u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z896,Z4544,Z896,Z896⟩,⟨(R u91 Z1598 91),Z5711,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2499 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z495,Z3666,Z7835,Z495⟩,⟨(R u85 Z1077 85),(R Z4781 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6174,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2853 u120 120),(R (R Z7078 u52 52) u116 116),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z654,Z3875,Z654,Z654⟩,⟨Z1244,Z5085,Z1244,Z1244⟩,⟨(R Z2194 u44 44),(R (R (R Z6554 u52 52) u98 98) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7255 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3303,(R (R Z7445 u98 98) u104 104),(R u65 Z66 65)⟩,⟨Z783,Z4304,Z783,Z783⟩,⟨(R u85 Z1488 85),Z5422,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2386,Z6804,Z2386,Z2386⟩⟩,⟨⟨Z331,Z3510,(R (R Z7674 u52 52) u116 116),Z331⟩,⟨Z930,Z4604,Z930,Z930⟩,⟨(R u94 Z1643 94),Z5814,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6942 u52 52) u116 116),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3722,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4839 u8 8),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u37 Z1960 37),(R Z6254 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2917 57),(R (R (R Z7133 u52 52) u98 98) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z686,(R Z3992 u8 8),Z686,Z686⟩,⟨(R Z1329 u30 30),Z5107,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2257 108),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3118 57),Z7285,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,Z7478,(R u65 Z125 65)⟩,⟨Z810,Z4380,Z810,Z810⟩,⟨(R u94 Z1541 94),Z5479,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2431,Z6850,Z2431,Z2431⟩⟩,⟨⟨Z396,Z3577,(R (R Z7747 u98 98) u104 104),Z396⟩,⟨(R u91 Z979 91),Z4684,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6010,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R Z7001 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z582,Z3763,Z582,Z582⟩,⟨(R u85 Z1177 85),(R Z4876 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6362 u98 98),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7169 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 Z711 94),Z4056,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1377 27),Z5172,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),(R (R Z6694 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3196,Z7319,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3262,(R Z7372 u104 104),(R u1 Z15 1)⟩,⟨Z747,Z4148,Z747,Z747⟩,⟨(R u27 Z1398 27),Z5276,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z6743,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z187,Z3415,(R Z7540 u104 104),Z187⟩,⟨(R u1 Z840 1),Z4476,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1570 27),Z5579,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2465,Z6887,Z2465,Z2465⟩⟩,⟨⟨Z471,Z3642,(R (R Z7793 u52 52) u116 116),Z471⟩,⟨Z1027,(R Z4762 u8 8),Z1027,Z1027⟩,⟨Z1818,Z6082,Z1818,Z1818⟩,⟨(R u56 Z2807 56),(R Z7043 u98 98),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3854,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨(R u108 Z2144 108),Z6471,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2979 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3280,(R Z7403 u104 104),(R u1 Z37 1)⟩,⟨Z768,Z4220,Z768,Z768⟩,⟨(R u91 Z1430 91),Z5376,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2370,Z6777,Z2370,Z2370⟩⟩,⟨⟨Z287,Z3467,(R Z7650 u98 98),Z287⟩,⟨Z906,Z4560,Z906,Z906⟩,⟨Z1626,Z5760,Z1626,Z1626⟩,⟨(R u121 Z2523 121),Z6920,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z505,Z3691,Z7842,Z505⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4791 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z6198,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2857 u120 120),(R Z7087 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3880,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1251 u120 120),Z5090,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2201 108),(R Z6566 u98 98),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7263,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z88,(R Z3312 u120 120),(R Z7452 u98 98),Z88⟩,⟨Z790,Z4320,Z790,Z790⟩,⟨(R u94 Z1529 94),Z5445,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2395,Z6823,Z2395,Z2395⟩⟩,⟨⟨(R Z349 u69 69),Z3539,Z7680,(R Z349 u69 69)⟩,⟨Z934,Z4624,Z934,Z934⟩,⟨(R u94 Z1647 94),Z5866,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2606,Z6953,Z2606,Z2606⟩⟩,⟨⟨(R u91 Z550 91),Z3743,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1138 94),(R Z4846 u8 8),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1970 37),Z6270,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2925 57),Z7140,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z699,(R Z4008 u8 8),Z699,Z699⟩,⟨(R u94 Z1345 94),Z5114,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2261 108),(R Z6626 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3138 121),Z7292,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,(R (R Z7485 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z814,Z4400,Z814,Z814⟩,⟨(R u94 Z1545 94),Z5485,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2435,Z6855,Z2435,Z2435⟩⟩,⟨⟨(R Z403 u104 104),Z3591,(R (R (R Z7759 u52 52) u98 98) u116 116),(R Z403 u104 104)⟩,⟨Z989,Z4704,Z989,Z989⟩,⟨(R Z1734 u38 38),Z6024,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2738 101),Z7007,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z590 u44 44),Z3786,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1182,(R Z4882 u8 8),Z1182,Z1182⟩,⟨(R u57 Z2076 57),(R Z6370 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2947 57),Z7182,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z715,Z4076,Z715,Z715⟩,⟨(R u91 Z1381 91),Z5182,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),Z6710,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3205 u118 118),Z7337,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3266 56),Z7383,(R u65 Z21 65)⟩,⟨Z753,Z4161,Z753,Z753⟩,⟨(R u27 Z1402 27),Z5312,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2336,Z6752,Z2336,Z2336⟩⟩,⟨⟨Z191,Z3433,(R Z7545 u104 104),Z191⟩,⟨(R u65 Z866 65),Z4504,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5616,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2473 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z480,Z3653,(R Z7807 u104 104),Z480⟩,⟨(R Z1037 u116 116),(R Z4768 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1831,Z6100,Z1831,Z1831⟩,⟨(R u56 Z2813 56),Z7051,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z621,Z3861,Z621,Z621⟩,⟨Z1228,Z5067,Z1228,Z1228⟩,⟨(R u108 Z2156 108),(R Z6534 u98 98),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2998,Z7232,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z3284 56),Z7409,(R u1 Z41 1)⟩,⟨Z773,Z4248,Z773,Z773⟩,⟨(R Z1470 u30 30),Z5387,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2376,(R Z6785 u104 104),Z2376,Z2376⟩⟩,⟨⟨(R Z297 u69 69),Z3475,(R (R Z7656 u52 52) u116 116),(R Z297 u69 69)⟩,⟨Z913,Z4580,Z913,Z913⟩,⟨(R Z1630 u30 30),Z5776,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2541,(R (R Z6928 u52 52) u116 116),Z2541,Z2541⟩⟩,⟨⟨Z509,Z3708,(R (R Z7851 u52 52) u116 116),Z509⟩,⟨(R u54 Z1108 54),(R Z4803 u8 8),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1898 101),(R Z6204 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u54 Z2863 54) 56),(R Z7108 u98 98),(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨Z672,Z3884,Z672,Z672⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5095,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,(R (R Z6586 u52 52) u116 116),Z2222,Z2222⟩,⟨(R u108 Z3097 108),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3316 u120 120),(R Z7462 u104 104),(R u1 Z92 1)⟩,⟨(R Z799 u8 8),Z4336,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1533 94),Z5452,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2406,(R Z6839 u98 98),Z2406,Z2406⟩⟩,⟨⟨Z381,Z3564,(R Z7736 u98 98),Z381⟩,⟨(R u27 Z945 27),Z4644,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,Z5962,Z1651,Z1651⟩,⟨(R Z2619 u52 52),(R Z6972 u98 98),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3750,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1158,(R Z4860 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z6286,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4021 u8 8),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1351 94),Z5156,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2265 108),(R (R Z6658 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3155,Z7301,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3373,(R Z7504 u104 104),(R Z163 u8 8)⟩,⟨Z820,Z4420,Z820,Z820⟩,⟨(R u94 Z1549 94),Z5492,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2443,(R Z6861 u104 104),Z2443,Z2443⟩⟩,⟨⟨(R u1 Z411 1),Z3614,(R Z7768 u98 98),(R u1 Z411 1)⟩,⟨Z1003,Z4732,Z1003,Z1003⟩,⟨Z1773,Z6036,Z1773,Z1773⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7014 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u108 Z595 108),Z3813,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u85 Z1188 85),(R Z4888 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2106 121),Z6380,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),Z7188,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,Z4092,Z724,Z724⟩,⟨(R u91 Z1385 91),Z5191,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),Z6715,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3234,(R Z7353 u98 98),Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3245,(R Z7360 u98 98),(R u1 Z4 1)⟩,⟨Z733,Z4116,Z733,Z733⟩,⟨(R u91 Z1391 91),Z5213,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),Z6725,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z178,Z3382,(R (R Z7523 u98 98) u104 104),Z178⟩,⟨Z825,Z4444,Z825,Z825⟩,⟨(R u27 Z1554 27),Z5501,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,Z6873,Z2451,Z2451⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R Z7775 u104 104),(R u65 Z441 65)⟩,⟨(R Z1013 u52 52),(R Z4753 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1791,Z6048,Z1791,Z1791⟩,⟨(R u54 Z2760 54),Z7026,(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z603,Z3829,Z603,Z603⟩,⟨Z1199,Z4911,Z1199,Z1199⟩,⟨Z2134,(R (R Z6388 u52 52) u116 116),Z2134,Z2134⟩,⟨(R u57 Z2956 57),Z7197,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z3272 56),Z7390,(R u65 Z27 65)⟩,⟨Z759,Z4184,Z759,Z759⟩,⟨(R u91 Z1423 91),Z5325,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),Z6762,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3443,(R (R Z7563 u52 52) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z885,Z4528,Z885,Z885⟩,⟨(R u91 Z1592 91),Z5700,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2488,(R Z6907 u98 98),Z2488,Z2488⟩⟩,⟨⟨Z485,Z3661,(R (R (R Z7814 u52 52) u104 104) u116 116),Z485⟩,⟨(R u85 Z1069 85),(R Z4776 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1879 37),(R (R Z6156 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2832,(R (R Z7064 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z644,Z3868,Z644,Z644⟩,⟨Z1235,Z5079,Z1235,Z1235⟩,⟨Z2181,(R Z6546 u98 98),Z2181,Z2181⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7249 u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3297,Z7429,(R u65 Z62 65)⟩,⟨Z778,Z4276,Z778,Z778⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5415,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2381,(R Z6798 u104 104),Z2381,Z2381⟩⟩,⟨⟨(R Z323 u8 8),Z3495,(R (R (R Z7663 u52 52) u104 104) u116 116),(R Z323 u8 8)⟩,⟨Z925,Z4592,Z925,Z925⟩,⟨(R u94 Z1636 94),Z5796,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R Z6936 u98 98),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z518 27),Z3718,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1124 85),(R Z4810 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z1957 u98 98) u104 104) u118 118),Z6230,(R (R (R Z1957 u98 98) u104 104) u118 118),(R (R (R Z1957 u98 98) u104 104) u118 118)⟩,⟨(R u56 (R u54 Z2875 54) 56),(R (R Z7114 u52 52) u116 116),(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z680,(R Z3983 u8 8),Z680,Z680⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5101,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2254 108),(R Z6612 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3111 57),Z7281,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,Z7474,(R u65 Z116 65)⟩,⟨Z806,Z4364,Z806,Z806⟩,⟨(R u94 Z1538 94),Z5475,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2427,(R Z6846 u98 98),Z2427,Z2427⟩⟩,⟨⟨Z390,Z3572,(R (R Z7743 u98 98) u104 104),Z390⟩,⟨(R u91 Z971 91),Z4668,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5998 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2644 u116 116),(R Z6995 u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z576,Z3759,Z576,Z576⟩,⟨Z1173,(R Z4869 u8 8),Z1173,Z1173⟩,⟨(R u101 Z1999 101),(R (R Z6334 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),(R (R Z7163 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z708,(R Z4044 u8 8),Z708,Z708⟩,⟨(R u27 Z1365 27),Z5165,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2270 108),(R (R Z6676 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3187,Z7315,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3258,Z7368,(R u1 Z10 1)⟩,⟨Z739,Z4136,Z739,Z739⟩,⟨(R u27 Z1395 27),Z5219,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),(R Z6738 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z184,Z3388,(R Z7531 u104 104),Z184⟩,⟨Z829,Z4464,Z829,Z829⟩,⟨(R u27 Z1564 27),Z5530,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2460 u44 44),(R (R Z6879 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z459,Z3637,Z7789,Z459⟩,⟨Z1018,(R Z4759 u8 8),Z1018,Z1018⟩,⟨Z1814,(R Z6070 u104 104),Z1814,Z1814⟩,⟨(R u54 Z2771 54),(R (R Z7032 u52 52) u116 116),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u108 Z607 108),Z3837,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1206,Z5014,Z1206,Z1206⟩,⟨(R Z2140 u44 44),(R Z6461 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2976 121),Z7203,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3277,Z7399,(R (R u65 Z34 65) u69 69)⟩,⟨Z764,Z4208,Z764,Z764⟩,⟨(R u91 Z1427 91),Z5341,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),Z6770,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3458,(R Z7646 u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z898,Z4548,Z898,Z898⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨Z2511,Z6916,Z2511,Z2511⟩⟩,⟨⟨Z499,Z3670,Z7836,Z499⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4782 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6176,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2854 u120 120),Z7081,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z656,Z3876,Z656,Z656⟩,⟨Z1248,Z5086,Z1248,Z1248⟩,⟨(R Z2195 u44 44),(R (R (R Z6556 u52 52) u98 98) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3052,(R Z7257 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3306,(R Z7447 u98 98),(R u65 Z67 65)⟩,⟨Z784,Z4308,Z784,Z784⟩,⟨(R u85 Z1493 85),Z5424,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2388,(R Z6819 u98 98),Z2388,Z2388⟩⟩,⟨⟨Z334,Z3512,Z7676,Z334⟩,⟨Z931,Z4612,Z931,Z931⟩,⟨(R u94 Z1644 94),Z5816,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2592 u98 98) u118 118),Z6945,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨(R u91 Z544 91),Z3724,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1132 94),(R Z4841 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1961 37),Z6258,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2919 57),(R Z7135 u98 98),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z689,(R Z3996 u8 8),Z689,Z689⟩,⟨(R Z1330 u30 30),Z5110,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2258 108),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3123 57),Z7286,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3341,(R (R Z7479 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z811,Z4384,Z811,Z811⟩,⟨(R u94 Z1542 94),Z5480,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2432,Z6851,Z2432,Z2432⟩⟩,⟨⟨Z400,Z3578,(R (R (R Z7755 u52 52) u98 98) u116 116),Z400⟩,⟨(R u91 Z980 91),Z4688,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6014 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7003,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R Z587 u44 44),Z3764,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1178 85),(R Z4877 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2067 57),(R Z6364 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z7173,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z712,Z4060,Z712,Z712⟩,⟨(R u91 Z1378 91),Z5176,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2274 108),(R (R Z6695 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u94 Z3197 94),(R Z7333 u98 98),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3263,(R (R (R Z7373 u52 52) u104 104) u116 116),(R u1 Z16 1)⟩,⟨Z749,Z4152,Z749,Z749⟩,⟨(R u27 Z1399 27),Z5283,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,(R (R Z6744 u52 52) u116 116),Z2329,Z2329⟩⟩,⟨⟨Z188,Z3417,(R Z7541 u104 104),Z188⟩,⟨(R Z852 u21 21),Z4480,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1571 27),Z5584,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2467 108),Z6889,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z472,Z3644,(R Z7803 u104 104),Z472⟩,⟨Z1029,(R Z4763 u8 8),Z1029,Z1029⟩,⟨Z1819,(R (R Z6086 u52 52) u116 116),Z1819,Z1819⟩,⟨(R u56 Z2808 56),(R Z7045 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3858,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u56 Z1214 56),Z5058,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2147 108),Z6472,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2980 121),(R Z7228 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z3281 56),Z7405,(R u1 Z38 1)⟩,⟨Z770,Z4224,Z770,Z770⟩,⟨Z1447,Z5381,Z1447,Z1447⟩,⟨Z2372,Z6779,Z2372,Z2372⟩⟩,⟨⟨(R Z294 u69 69),Z3469,(R Z7652 u104 104),(R Z294 u69 69)⟩,⟨Z908,Z4564,Z908,Z908⟩,⟨(R Z1627 u30 30),Z5767,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2525 121),(R Z6922 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z506,Z3692,(R (R Z7844 u52 52) u116 116),Z506⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4792 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z6201 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2858,Z7089,Z2858,Z2858⟩⟩,⟨⟨(R Z669 u69 69),Z3881,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1252 u120 120),Z5092,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2203 108),(R Z6570 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7264,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3313,(R Z7453 u104 104),(R u1 Z89 1)⟩,⟨Z793,Z4327,Z793,Z793⟩,⟨(R u94 Z1530 94),Z5446,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2401,Z6824,Z2401,Z2401⟩⟩,⟨⟨(R Z350 u69 69),Z3540,(R (R Z7683 u52 52) u116 116),(R Z350 u69 69)⟩,⟨Z935,Z4628,Z935,Z935⟩,⟨(R u94 Z1648 94),Z5868,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2613,Z6954,Z2613,Z2613⟩⟩,⟨⟨(R u91 Z554 91),Z3745,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1148,(R Z4847 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z6276,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2926 57),(R (R Z7141 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u94 Z700 94),(R Z4012 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1347,Z5136,Z1347,Z1347⟩,⟨(R u108 Z2262 108),(R Z6628 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3142 121),Z7293,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z141,Z3355,Z7488,Z141⟩,⟨Z817,Z4404,Z817,Z817⟩,⟨(R u94 Z1546 94),Z5486,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2437,(R Z6857 u104 104),Z2437,Z2437⟩⟩,⟨⟨(R Z404 u104 104),Z3593,(R Z7761 u98 98),(R Z404 u104 104)⟩,⟨Z992,Z4708,Z992,Z992⟩,⟨(R Z1735 u38 38),Z6026,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2740 101),(R Z7010 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z591 u44 44),Z3787,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1184,(R Z4883 u8 8),Z1184,Z1184⟩,⟨(R u121 Z2093 121),(R Z6371 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4080,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1382 91),Z5184,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2281 37),Z6712,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3211,Z7338,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3267,(R (R Z7384 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z754,Z4163,Z754,Z754⟩,⟨(R u27 Z1403 27),Z5315,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,(R Z6754 u98 98),Z2341,Z2341⟩⟩,⟨⟨Z192,Z3434,(R (R Z7553 u52 52) u116 116),Z192⟩,⟨(R u85 (R u65 Z868 65) 85),Z4508,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),Z5625,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2474 108),Z6900,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z481,Z3654,(R (R (R Z7808 u52 52) u104 104) u116 116),Z481⟩,⟨(R Z1038 u116 116),(R Z4769 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6132 u98 98),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u56 Z2815 56),Z7052,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z639,Z3862,Z639,Z639⟩,⟨Z1229,Z5071,Z1229,Z1229⟩,⟨(R u108 Z2159 108),(R (R Z6537 u98 98) u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7233,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3291,(R Z7424 u98 98),(R u1 Z42 1)⟩,⟨Z774,Z4256,Z774,Z774⟩,⟨(R (R Z1472 u21 21) u30 30),Z5388,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2377,(R (R Z6789 u52 52) u116 116),Z2377,Z2377⟩⟩,⟨⟨(R Z298 u69 69),Z3479,Z7658,(R Z298 u69 69)⟩,⟨Z918,Z4584,Z918,Z918⟩,⟨Z1631,Z5777,Z1631,Z1631⟩,⟨(R u54 Z2547 54),Z6930,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨Z510,Z3710,Z510,Z510⟩,⟨(R u54 Z1111 54),(R Z4804 u8 8),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1899 101),Z6210,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2868 56),Z7109,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z673,Z3885,Z673,Z673⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5096,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2250 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3100 u116 116),(R Z7270 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,(R Z7463 u104 104),(R u1 Z99 1)⟩,⟨(R Z801 u8 8),Z4344,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1534 94),Z5453,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2407,(R (R Z6840 u98 98) u104 104),Z2407,Z2407⟩⟩,⟨⟨Z382,Z3566,(R (R (R Z7737 u52 52) u98 98) u116 116),Z382⟩,⟨(R u27 Z954 27),Z4648,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z5966,Z1652,Z1652⟩,⟨Z2632,Z6973,Z2632,Z2632⟩⟩,⟨⟨Z560,Z3752,Z560,Z560⟩,⟨Z1167,(R Z4861 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1995 101),(R Z6318 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2932 121),(R Z7150 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z704,(R Z4024 u8 8),Z704,Z704⟩,⟨(R u94 Z1352 94),Z5158,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2266 108),(R (R Z6660 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3158,(R (R Z7303 u52 52) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3375,Z7506,(R Z164 u8 8)⟩,⟨Z821,Z4424,Z821,Z821⟩,⟨(R u94 Z1550 94),Z5493,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2444,(R Z6862 u104 104),Z2444,Z2444⟩⟩,⟨⟨(R u1 Z417 1),Z3615,(R Z7770 u104 104),(R u1 Z417 1)⟩,⟨Z1006,(R Z4734 u8 8),Z1006,Z1006⟩,⟨Z1786,Z6038,Z1786,Z1786⟩,⟨(R u56 (R u54 Z2754 54) 56),(R Z7015 u104 104),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z596,Z3816,Z596,Z596⟩,⟨(R u85 Z1189 85),(R Z4891 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2112,Z6382,Z2112,Z2112⟩,⟨(R u57 Z2952 57),Z7190,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z726,Z4096,Z726,Z726⟩,⟨(R u91 Z1387 91),Z5192,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2294 37),Z6716,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3236,(R (R Z7354 u98 98) u104 104),Z3236,Z3236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,(R Z7361 u98 98),(R u1 Z5 1)⟩,⟨Z734,Z4120,Z734,Z734⟩,⟨(R u91 Z1392 91),Z5214,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),(R (R Z6727 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z180,Z3384,(R Z7525 u98 98),Z180⟩,⟨Z826,Z4448,Z826,Z826⟩,⟨(R u27 Z1558 27),Z5506,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2455,(R (R Z6874 u52 52) u116 116),Z2455,Z2455⟩⟩,⟨⟨(R u65 Z443 65),Z3632,(R (R Z7783 u52 52) u116 116),(R u65 Z443 65)⟩,⟨(R Z1014 u52 52),(R Z4754 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1799,(R Z6062 u98 98),Z1799,Z1799⟩,⟨(R u56 (R u54 Z2764 54) 56),(R (R Z7027 u52 52) u116 116),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨(R u108 Z604 108),Z3830,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1201,Z4927,Z1201,Z1201⟩,⟨Z2135,Z6394,Z2135,Z2135⟩,⟨(R u121 Z2973 121),(R (R Z7198 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z3273 56),(R (R Z7393 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z760,Z4188,Z760,Z760⟩,⟨(R u91 Z1424 91),Z5326,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),Z6763,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z247,Z3445,Z7566,Z247⟩,⟨Z887,Z4532,Z887,Z887⟩,⟨(R u91 Z1596 91),Z5705,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),(R Z6909 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z488,Z3663,(R Z7817 u104 104),Z488⟩,⟨(R u85 Z1070 85),(R Z4777 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1880 37),Z6170,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2843,Z7070,Z2843,Z2843⟩⟩,⟨⟨Z645,Z3873,Z645,Z645⟩,⟨Z1239,Z5081,Z1239,Z1239⟩,⟨Z2188,(R Z6550 u98 98),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7251 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3300,(R (R Z7430 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z780,Z4280,Z780,Z780⟩,⟨(R u94 Z1483 94),Z5416,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2382,Z6800,Z2382,Z2382⟩⟩,⟨⟨(R Z324 u8 8),Z3508,(R Z7665 u104 104),(R Z324 u8 8)⟩,⟨Z927,Z4596,Z927,Z927⟩,⟨Z1640,Z5805,Z1640,Z1640⟩,⟨(R (R Z2589 u116 116) u118 118),(R Z6938 u104 104),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z522 27),Z3719,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4811 u8 8),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨Z1958,Z6232,Z1958,Z1958⟩,⟨(R u56 Z2879 56),Z7116,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z682,(R Z3984 u8 8),Z682,Z682⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5103,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2255 108),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3112 57),Z7282,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3331,(R (R Z7475 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z808,Z4372,Z808,Z808⟩,⟨(R u94 Z1539 94),Z5476,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2429,(R Z6847 u98 98),Z2429,Z2429⟩⟩,⟨⟨Z391,Z3574,(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116),Z391⟩,⟨(R u91 Z973 91),Z4672,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6000 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2645 u116 116),(R (R (R Z6997 u52 52) u98 98) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z577,Z3760,Z577,Z577⟩,⟨(R u85 Z1175 85),(R Z4870 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),(R (R Z6336 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),Z7165,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4048 u8 8),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1371 27),Z5170,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2271 108),Z6688,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u94 Z3188 94),(R (R Z7316 u52 52) u116 116),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3259,Z7369,(R u1 Z11 1)⟩,⟨Z742,Z4140,Z742,Z742⟩,⟨(R u27 Z1396 27),Z5221,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z6739,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z185,Z3390,(R (R Z7535 u52 52) u116 116),Z185⟩,⟨Z830,Z4468,Z830,Z830⟩,⟨(R u27 Z1565 27),Z5545,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2462 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z463,Z3639,Z7790,Z463⟩,⟨Z1021,(R Z4760 u8 8),Z1021,Z1021⟩,⟨Z1815,Z6078,Z1815,Z1815⟩,⟨(R u54 (R Z2778 u38 38) 54),(R (R Z7033 u52 52) u116 116),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z608,Z3840,Z608,Z608⟩,⟨(R u56 Z1208 56),Z5015,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2141 u44 44),(R Z6463 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2977 121),(R Z7207 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3278 56),(R Z7401 u98 98),Z35⟩,⟨Z765,Z4212,Z765,Z765⟩,⟨(R u91 Z1428 91),Z5354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R Z6771 u104 104),Z2367,Z2367⟩⟩,⟨⟨(R Z272 u38 38),Z3462,(R Z7647 u98 98),(R Z272 u38 38)⟩,⟨Z901,Z4552,Z901,Z901⟩,⟨Z1614,Z5741,Z1614,Z1614⟩,⟨(R u121 Z2516 121),Z6917,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z501,Z3689,(R (R Z7838 u52 52) u116 116),Z501⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4783 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6178,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2855 u120 120),Z7083,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3878,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1249 u120 120),Z5087,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2197 108),(R Z6562 u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7259,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3309,(R (R (R Z7449 u52 52) u98 98) u116 116),(R u65 Z69 65)⟩,⟨Z787,Z4312,Z787,Z787⟩,⟨(R u94 Z1527 94),Z5428,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2389,Z6820,Z2389,Z2389⟩⟩,⟨⟨(R Z347 u69 69),Z3514,Z7677,(R Z347 u69 69)⟩,⟨Z932,Z4616,Z932,Z932⟩,⟨(R u94 Z1645 94),Z5841,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),Z6950,(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u91 Z546 91),Z3733,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1133,(R Z4842 u8 8),Z1133,Z1133⟩,⟨(R u37 Z1962 37),(R Z6262 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2923 57),(R Z7136 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4000 u8 8),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1331,Z5112,Z1331,Z1331⟩,⟨(R u108 Z2259 108),(R Z6622 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),(R (R Z7288 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3351,Z7481,(R u65 Z127 65)⟩,⟨Z812,Z4388,Z812,Z812⟩,⟨(R u94 Z1543 94),Z5481,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2433,(R (R Z6852 u52 52) u116 116),Z2433,Z2433⟩⟩,⟨⟨(R Z401 u104 104),Z3579,(R Z7757 u98 98),(R Z401 u104 104)⟩,⟨(R u91 Z982 91),Z4692,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,(R (R Z6016 u52 52) u116 116),Z1726,Z1726⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7004,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R Z588 u44 44),Z3774,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1180,(R Z4880 u8 8),Z1180,Z1180⟩,⟨(R u57 Z2070 57),Z6366,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2945 121),(R Z7178 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4064,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1379 91),Z5177,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2275 108),(R (R Z6698 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u94 Z3200 94),Z7334,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3264,(R Z7375 u104 104),(R u1 Z18 1)⟩,⟨Z751,Z4156,Z751,Z751⟩,⟨(R u27 Z1400 27),Z5292,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6746,Z2330,Z2330⟩⟩,⟨⟨Z189,Z3420,(R (R (R Z7542 u52 52) u104 104) u116 116),Z189⟩,⟨(R u65 Z859 65),Z4488,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5586,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2468 108),Z6895,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z475,Z3645,(R (R (R Z7804 u52 52) u104 104) u116 116),Z475⟩,⟨Z1032,(R Z4765 u8 8),Z1032,Z1032⟩,⟨Z1822,(R (R Z6088 u52 52) u116 116),Z1822,Z1822⟩,⟨(R u56 Z2810 56),Z7048,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,⟨(R u56 Z1216 56),Z5065,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2150,(R (R Z6478 u52 52) u116 116),Z2150,Z2150⟩,⟨(R u121 Z2981 121),Z7229,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z3282 56),Z7406,(R u1 Z39 1)⟩,⟨Z771,Z4232,Z771,Z771⟩,⟨(R (R Z1468 u21 21) u30 30),Z5383,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2374,Z6781,Z2374,Z2374⟩⟩,⟨⟨(R Z295 u69 69),Z3470,Z7654,(R Z295 u69 69)⟩,⟨Z909,Z4568,Z909,Z909⟩,⟨(R Z1628 u30 30),Z5773,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u121 Z2529 121),(R Z6924 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z507,Z3696,(R (R Z7845 u52 52) u116 116),Z507⟩,⟨Z1095,(R Z4793 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1895 101),(R Z6202 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R (R Z7091 u52 52) u116 116),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3882,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1253 u120 120),Z5093,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2205 108),(R Z6572 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u108 Z3090 108),(R Z7266 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3314 u120 120),(R (R Z7457 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z796,Z4328,Z796,Z796⟩,⟨(R u94 Z1531 94),Z5448,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2403,(R (R Z6825 u52 52) u116 116),Z2403,Z2403⟩⟩,⟨⟨(R Z352 u69 69),Z3543,(R (R Z7684 u52 52) u116 116),(R Z352 u69 69)⟩,⟨Z936,Z4632,Z936,Z936⟩,⟨Z1649,Z5872,Z1649,Z1649⟩,⟨(R Z2616 u52 52),(R (R Z6955 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3746,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1154,(R Z4856 u8 8),Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R (R Z6278 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2929 57),Z7143,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z701,(R Z4016 u8 8),Z701,Z701⟩,⟨Z1349,Z5151,Z1349,Z1349⟩,⟨(R u108 Z2263 108),Z6654,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3143 121),(R Z7297 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z161,Z3359,(R Z7502 u98 98),Z161⟩,⟨Z818,Z4412,Z818,Z818⟩,⟨(R u94 Z1547 94),Z5487,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2438,(R Z6858 u104 104),Z2438,Z2438⟩⟩,⟨⟨(R Z405 u104 104),Z3596,(R (R (R Z7764 u52 52) u98 98) u116 116),(R Z405 u104 104)⟩,⟨Z995,Z4724,Z995,Z995⟩,⟨(R Z1737 u38 38),Z6028,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7011 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z592,Z3789,Z592,Z592⟩,⟨(R u85 Z1186 85),(R Z4886 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2096 121),(R Z6372 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),Z7186,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 Z717 94),Z4084,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1383 91),Z5185,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6713,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3219,(R (R Z7339 u52 52) u116 116),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3269 56),Z7386,(R u65 Z23 65)⟩,⟨Z755,Z4164,Z755,Z755⟩,⟨(R u27 Z1404 27),Z5318,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2342,Z6755,Z2342,Z2342⟩⟩,⟨⟨Z193,Z3437,Z7555,Z193⟩,⟨(R u65 Z872 65),Z4516,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1586 91),Z5670,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,Z6901,Z2477,Z2477⟩⟩,⟨⟨Z482,Z3656,(R Z7810 u104 104),Z482⟩,⟨(R Z1039 u116 116),(R Z4772 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6138 u104 104),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2819,Z7056,Z2819,Z2819⟩⟩,⟨⟨Z640,Z3863,Z640,Z640⟩,⟨Z1230,Z5072,Z1230,Z1230⟩,⟨Z2162,(R (R Z6538 u98 98) u104 104),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7234 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3293,Z7425,(R u1 Z43 1)⟩,⟨Z775,Z4264,Z775,Z775⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5389,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2378,Z6791,Z2378,Z2378⟩⟩,⟨⟨Z300,Z3483,Z7659,Z300⟩,⟨Z920,Z4585,Z920,Z920⟩,⟨(R Z1632 u30 30),Z5778,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u54 Z2548 54),Z6931,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨Z511,Z3713,Z511,Z511⟩,⟨(R u54 Z1114 54),(R Z4805 u8 8),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u101 Z1901 101),(R (R Z6218 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2869 56),(R Z7110 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z675,Z3886,Z675,Z675⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5097,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2251 108),Z6598,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3105,(R Z7271 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,(R (R (R Z7464 u52 52) u104 104) u116 116),(R u1 Z100 1)⟩,⟨(R Z803 u8 8),Z4348,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1535 94),Z5471,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2414,(R Z6842 u98 98),Z2414,Z2414⟩⟩,⟨⟨Z384,Z3568,(R Z7739 u98 98),Z384⟩,⟨(R u91 Z964 91),Z4652,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,(R Z5990 u98 98),Z1657,Z1657⟩,⟨Z2639,Z6976,Z2639,Z2639⟩⟩,⟨⟨Z565,Z3754,Z565,Z565⟩,⟨Z1168,(R Z4862 u8 8),Z1168,Z1168⟩,⟨(R u101 Z1996 101),(R Z6320 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2933 121),(R Z7151 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4028 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1353,Z5159,Z1353,Z1353⟩,⟨(R u108 Z2267 108),Z6666,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u54 Z3166 54),(R Z7310 u98 98),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3376,(R (R Z7508 u52 52) u116 116),(R Z166 u8 8)⟩,⟨Z822,Z4428,Z822,Z822⟩,⟨(R u94 Z1551 94),Z5496,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2445,Z6869,Z2445,Z2445⟩⟩,⟨⟨(R u1 Z424 1),Z3616,(R Z7771 u104 104),(R u1 Z424 1)⟩,⟨Z1010,(R Z4745 u8 8),Z1010,Z1010⟩,⟨Z1787,Z6040,Z1787,Z1787⟩,⟨(R u56 (R u54 Z2755 54) 56),Z7022,(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3823,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u85 Z1190 85),(R Z4892 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2117,(R (R Z6385 u52 52) u116 116),Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R Z7192 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z728,Z4100,Z728,Z728⟩,⟨(R u91 Z1388 91),Z5193,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),Z6717,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3239,(R Z7356 u98 98),Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3247,(R Z7362 u104 104),(R u1 Z6 1)⟩,⟨Z735,Z4124,Z735,Z735⟩,⟨(R u91 Z1393 91),Z5215,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z6729,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z181,Z3385,(R Z7526 u98 98),Z181⟩,⟨Z827,Z4452,Z827,Z827⟩,⟨(R u27 Z1559 27),Z5507,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2456 u44 44),Z6876,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z3633,Z7786,(R u65 Z450 65)⟩,⟨(R Z1015 u52 52),(R Z4756 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1812,(R Z6064 u98 98),Z1812,Z1812⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7029,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z605,Z3833,Z605,Z605⟩,⟨Z1202,Z4960,Z1202,Z1202⟩,⟨Z2137,(R Z6454 u98 98),Z2137,Z2137⟩,⟨(R u121 Z2974 121),Z7200,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z3275 56),(R (R Z7394 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z761,Z4196,Z761,Z761⟩,⟨(R u91 Z1425 91),Z5331,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),Z6765,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3446,(R Z7643 u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z894,Z4536,Z894,Z894⟩,⟨(R u91 Z1597 91),Z5707,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2493 57),Z6911,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z491,Z3665,(R (R Z7833 u52 52) u116 116),Z491⟩,⟨(R u85 Z1073 85),(R Z4778 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1881 37),Z6172,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2850,(R Z7074 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z647,Z3874,Z647,Z647⟩,⟨Z1241,Z5083,Z1241,Z1241⟩,⟨(R Z2193 u44 44),(R (R (R Z6553 u52 52) u98 98) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7253 u52 52) u98 98) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3302,Z7433,(R u65 Z64 65)⟩,⟨Z781,Z4292,Z781,Z781⟩,⟨(R u85 Z1487 85),Z5417,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2383,(R (R Z6802 u52 52) u116 116),Z2383,Z2383⟩⟩,⟨⟨Z326,Z3509,Z7673,Z326⟩,⟨Z929,Z4600,Z929,Z929⟩,⟨Z1641,Z5809,Z1641,Z1641⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),Z6940,(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩⟩,⟨⟨(R u27 Z531 27),Z3721,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1127 85),(R Z4812 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1959 37),Z6236,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 (R Z2884 u52 52) 56),(R (R Z7129 u98 98) u104 104),(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨Z684,(R Z3988 u8 8),Z684,Z684⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u108 Z2256 108),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3117 57),(R (R Z7283 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,Z7477,(R u65 Z118 65)⟩,⟨Z809,Z4376,Z809,Z809⟩,⟨(R u94 Z1540 94),Z5478,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2430,(R Z6848 u104 104),Z2430,Z2430⟩⟩,⟨⟨Z393,Z3575,(R (R Z7746 u98 98) u104 104),Z393⟩,⟨(R u91 Z977 91),Z4676,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6006,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,(R Z7000 u98 98),Z2646,Z2646⟩⟩,⟨⟨Z579,Z3762,Z579,Z579⟩,⟨(R u85 Z1176 85),(R Z4874 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u56 Z2028 56),Z6348,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2941 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z710,Z4052,Z710,Z710⟩,⟨(R u27 Z1372 27),Z5171,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2272 108),(R (R Z6693 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u94 Z3194 94),Z7318,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3260,(R Z7371 u104 104),(R u1 Z12 1)⟩,⟨Z744,Z4144,Z744,Z744⟩,⟨(R u27 Z1397 27),Z5233,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R Z6740 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z186,Z3412,Z7537,Z186⟩,⟨(R u1 Z833 1),Z4472,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1566 27),Z5550,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,Z6883,Z2464,Z2464⟩⟩,⟨⟨Z469,Z3641,(R (R Z7792 u52 52) u116 116),Z469⟩,⟨Z1026,(R Z4761 u8 8),Z1026,Z1026⟩,⟨Z1817,Z6080,Z1817,Z1817⟩,⟨Z2806,Z7041,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z609 108),Z3841,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u56 Z1210 56),Z5020,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2143 u44 44),Z6469,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2978 121),Z7210,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3279 56),Z7402,(R u1 Z36 1)⟩,⟨Z766,Z4216,Z766,Z766⟩,⟨(R u91 Z1429 91),Z5361,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,(R (R Z6775 u52 52) u116 116),Z2368,Z2368⟩⟩,⟨⟨Z285,Z3463,(R (R (R Z7648 u52 52) u98 98) u116 116),Z285⟩,⟨Z905,Z4556,Z905,Z905⟩,⟨Z1623,Z5755,Z1623,Z1623⟩,⟨(R u121 Z2519 121),Z6918,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z504,Z3690,(R (R Z7839 u52 52) u116 116),Z504⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4789 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R Z6194 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2856 u120 120),(R Z7085 u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3879,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1250 u120 120),Z5088,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2198 108),(R Z6564 u98 98),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3074 u52 52),(R (R Z7261 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z3311 u120 120),(R Z7451 u98 98),(R Z87 u98 98)⟩,⟨Z789,Z4316,Z789,Z789⟩,⟨(R u94 Z1528 94),Z5429,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2392,(R Z6821 u104 104),Z2392,Z2392⟩⟩,⟨⟨(R Z348 u69 69),Z3536,(R (R Z7678 u52 52) u116 116),(R Z348 u69 69)⟩,⟨Z933,Z4620,Z933,Z933⟩,⟨(R u94 Z1646 94),Z5852,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2594,(R Z6951 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z548 91),Z3742,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1135 94),(R Z4843 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1969 37),(R Z6264 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2924 57),(R Z7137 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z698,(R Z4004 u8 8),Z698,Z698⟩,⟨(R u94 Z1344 94),Z5113,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2260 108),(R Z6624 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),(R (R Z7289 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3352,(R (R Z7484 u52 52) u116 116),(R u65 Z129 65)⟩,⟨Z813,Z4392,Z813,Z813⟩,⟨(R u94 Z1544 94),Z5482,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2434,Z6854,Z2434,Z2434⟩⟩,⟨⟨(R Z402 u104 104),Z3589,(R Z7758 u98 98),(R Z402 u104 104)⟩,⟨Z985,Z4700,Z985,Z985⟩,⟨(R Z1733 u38 38),Z6022,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z7005 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z589 u44 44),Z3784,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1181,(R Z4881 u8 8),Z1181,Z1181⟩,⟨(R u57 Z2074 57),(R Z6369 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2946,(R Z7180 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u94 Z714 94),Z4072,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1380 91),Z5181,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R Z6700 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u94 Z3203 94),(R Z7335 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3265,(R Z7376 u104 104),(R u65 Z19 65)⟩,⟨Z752,Z4160,Z752,Z752⟩,⟨(R u27 Z1401 27),Z5305,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,Z6750,Z2335,Z2335⟩⟩,⟨⟨Z190,Z3432,(R Z7544 u104 104),Z190⟩,⟨(R u85 (R u65 Z862 65) 85),Z4492,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),Z5611,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,Z6896,Z2471,Z2471⟩⟩,⟨⟨Z478,Z3652,(R Z7806 u104 104),Z478⟩,⟨Z1036,(R Z4766 u8 8),Z1036,Z1036⟩,⟨Z1825,Z6094,Z1825,Z1825⟩,⟨(R u56 Z2811 56),(R (R Z7049 u52 52) u116 116),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,⟨(R u56 Z1219 56),Z5066,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2155 108),(R (R Z6480 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2982 121),(R Z7230 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3283,(R (R Z7407 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z772,Z4244,Z772,Z772⟩,⟨(R (R Z1469 u21 21) u30 30),Z5385,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2375,(R Z6783 u98 98),Z2375,Z2375⟩⟩,⟨⟨(R Z296 u69 69),Z3472,Z7655,(R Z296 u69 69)⟩,⟨Z911,Z4572,Z911,Z911⟩,⟨(R Z1629 u30 30),Z5774,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2537,Z6926,Z2537,Z2537⟩⟩,⟨⟨Z508,Z3707,Z7848,Z508⟩,⟨Z1107,(R Z4801 u8 8),Z1107,Z1107⟩,⟨(R u101 Z1896 101),(R Z6203 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7093,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5094,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z6578,Z2214,Z2214⟩,⟨(R u108 Z3094 108),(R Z7267 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3315 u120 120),Z7460,(R u1 Z91 1)⟩,⟨(R Z798 u8 8),Z4332,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1532 94),Z5451,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2404,Z6827,Z2404,Z2404⟩⟩,⟨⟨Z380,Z3563,(R (R Z7733 u98 98) u104 104),Z380⟩,⟨(R u27 Z941 27),Z4640,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,Z5954,Z1650,Z1650⟩,⟨(R Z2618 u52 52),Z6957,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3749,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1156,(R Z4857 u8 8),Z1156,Z1156⟩,⟨(R u37 Z1973 37),(R (R Z6280 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2930 121),(R Z7146 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z702,(R Z4020 u8 8),Z702,Z702⟩,⟨(R u94 Z1350 94),Z5155,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2264 108),Z6656,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3144 121),(R Z7299 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3372,Z7503,(R Z162 u8 8)⟩,⟨Z819,Z4416,Z819,Z819⟩,⟨(R u94 Z1548 94),Z5488,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2439,(R (R (R Z6859 u52 52) u104 104) u116 116),Z2439,Z2439⟩⟩,⟨⟨Z406,Z3613,(R (R (R Z7765 u52 52) u98 98) u116 116),Z406⟩,⟨Z1001,Z4728,Z1001,Z1001⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z593,Z3792,Z593,Z593⟩,⟨(R u85 Z1187 85),(R Z4887 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2100 121),Z6378,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),Z7187,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z719,Z4088,Z719,Z719⟩,⟨(R u91 Z1384 91),Z5190,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),Z6714,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3233,Z7341,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3270,Z7387,(R u65 Z25 65)⟩,⟨Z757,Z4168,Z757,Z757⟩,⟨(R u91 Z1421 91),Z5321,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,(R Z6756 u104 104),Z2345,Z2345⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3439,(R (R Z7557 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4520,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1590 91),Z5671,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2480 108),Z6902,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z483,Z3658,(R Z7811 u104 104),Z483⟩,⟨(R Z1040 u116 116),(R Z4774 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1853 108),(R Z6140 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2821,(R Z7058 u98 98),Z2821,Z2821⟩⟩,⟨⟨Z642,Z3864,Z642,Z642⟩,⟨Z1232,Z5073,Z1232,Z1232⟩,⟨(R Z2168 u98 98),(R (R Z6539 u98 98) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7236,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3294,(R Z7426 u104 104),(R u1 Z44 1)⟩,⟨Z776,Z4268,Z776,Z776⟩,⟨(R u94 Z1476 94),Z5401,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2379,Z6794,Z2379,Z2379⟩⟩,⟨⟨Z317,Z3489,(R Z7661 u104 104),Z317⟩,⟨Z922,Z4587,Z922,Z922⟩,⟨(R u94 Z1634 94),Z5782,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u54 Z2558 54),Z6932,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z512,Z3715,Z512,Z512⟩,⟨(R u85 Z1122 85),(R Z4806 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6220 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7112,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z676,(R Z3976 u8 8),Z676,Z676⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5099,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2252 108),Z6600,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3106 57),Z7278,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3321,(R Z7466 u104 104),(R u1 Z101 1)⟩,⟨Z804,Z4352,Z804,Z804⟩,⟨(R u94 Z1536 94),Z5472,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2418,(R Z6843 u98 98),Z2418,Z2418⟩⟩,⟨⟨Z385,Z3569,(R Z7740 u98 98),Z385⟩,⟨(R u91 Z967 91),Z4656,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨(R Z2641 u116 116),(R (R Z6978 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z567,Z3756,Z567,Z567⟩,⟨(R Z1169 u21 21),(R Z4866 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1997 101),Z6328,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2934 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z706,(R Z4032 u8 8),Z706,Z706⟩,⟨Z1357,Z5162,Z1357,Z1357⟩,⟨(R u108 Z2268 108),Z6672,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u54 Z3172 54),(R Z7312 u104 104),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3378,Z7510,(R Z167 u8 8)⟩,⟨Z823,Z4432,Z823,Z823⟩,⟨(R u94 Z1552 94),Z5497,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2449,(R (R Z6870 u52 52) u116 116),Z2449,Z2449⟩⟩,⟨⟨(R u65 Z434 65),Z3617,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u65 Z434 65)⟩,⟨(R Z1011 u52 52),(R Z4751 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1788,Z6044,Z1788,Z1788⟩,⟨(R u56 (R u54 Z2757 54) 56),(R (R Z7023 u52 52) u116 116),(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨(R u108 Z600 108),Z3824,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1193,(R Z4896 u8 8),Z1193,Z1193⟩,⟨Z2122,(R (R Z6386 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R Z7194 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z729,Z4104,Z729,Z729⟩,⟨(R u91 Z1389 91),Z5205,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2299,Z6722,Z2299,Z2299⟩,⟨Z3240,(R Z7357 u98 98),Z3240,Z3240⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37278 ok37278)
