import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s29039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 17047175342) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 1044959919126413348) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 8191291202118238208026) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 100067101958188) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 8855464075059188760628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382927) (lf 7969786150348663422988) (lf 14027382927) (lf 14027382927)) (node (lf 16980484301) (lf 7231970443788607258660) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 12483231749) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 12483231828) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 1153040261392826382) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 1153024871048380472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684845197) (lf 95669055029292) (lf 12684845197) (lf 12684845197)) (node (lf 9224218816401005428890) (lf 1144040763551432790) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587351) (lf 8191075027137100775446) (lf 17114587351) (lf 17114587351)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 1026940573485662298) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012101) (lf 1044959920468590648) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 7231916398394055458848) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652990688889487364) (lf 139649519812615) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 138550948839548) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 8191345237617185357836) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1153018272770555942) (lf 1974385) (lf 1974385))) (node (node (lf 10256777027746147745798) (lf 117653516222469) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025196665124454420) (lf 17047175288) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 6051252713483388846100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1153042463234687032) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853200012) (lf 981884785868357676) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1135011022429913260) (lf 139653278531684) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248788697) (lf 8117396137233185439766) (lf 17248788697) (lf 17248788697)) (lf 3326221))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 17047076984) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 140752723837016) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 8560136014899087638560) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 918833289090400308) (lf 1187857) (lf 1187857)) (node (lf 1071953480082866342) (lf 1035945574254035030) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16174948553) (lf 5903651735997144842254) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314385) (lf 7969822198936891752496) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5972893717) (lf 119854821228549) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 1144040762880344140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608357357895706) (lf 8117360107336654782484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496542763149099064) (lf 1153035866970128452) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 221199) (lf 94566053740588) (lf 221199) (lf 221199)) (node (lf 14161584323) (lf 140752723214348) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1153040261929697302) (lf 843875) (lf 843875)) (lf 3260711))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 1135009372759359540) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 8191029985643268849676) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 8191345248612301635616) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 12214902868) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 1135033562149388390) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972254741) (lf 1153012773601722382) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 8117504237917893689392) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6107127819) (lf 139653412601863) (lf 6107127819) (lf 6107127819)) (node (lf 66524279119913) (lf 1135032458745249876) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853197) (lf 5903651740395191353366) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131228) (lf 8560289170271767347292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476967587) (lf 112162401271884) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1044959918455324698) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 8191102050933888303130) (lf 130307497435301) (lf 130307497435301)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 139651668361292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 1022418282294476848) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1153043560733065242) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 918828887084204039) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 9298239976024551850036) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624729743) (lf 6936804511016068513804) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 8191201135623248773156) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 17047175301) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1035945574522470486) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1153043559927758862) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 1153029269094957112) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684894357) (lf 1080959579624177708) (lf 12684894357) (lf 12684894357)) (node (lf 8389107765) (lf 9298185953719744233562) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 6936723451720333836310) (lf 17114587351) (lf 17114587351)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 139652607885402) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1022431477239513148) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 8191147090228696973344) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797121270329483268) (lf 12483674119) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 981896881167351884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884082704) (lf 8191020979543525720078) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 13577312605488510992432) (lf 8560136018197622521894) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 819738705199775878) (lf 131950321729620) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916265447589) (lf 1080976068271833164) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865689) (lf 7674566191972782178324) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783975) (lf 1153029269363392572) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813711) (lf 100067101835308) (lf 2214813711) (lf 2214813711)) (node (lf 466993) (lf 1135033558257041510) (lf 466993) (lf 466993)) (node (lf 17248788641) (lf 8191201127926667378710) (lf 17248788641) (lf 17248788641)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3441009) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 100067638411316) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 140753059471464) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 8191237162221244547104) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 1035926879402246196) (lf 5435957263) (lf 5435957263)) (node (lf 1071952929991475342) (lf 1035947773277290586) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6107603027) (lf 1153006176531857422) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014928) (lf 1153022671488221232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893333) (lf 1080989262411497479) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669479) (lf 1144052857508429900) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 7969822183543728963604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 1153049061109858372) (lf 2089211) (lf 2089211))) (node (node (lf 6375530511) (lf 1144034163662995500) (lf 6375530511) (lf 6375530511)) (node (lf 55531042021443) (lf 1022405086275698708) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859747) (lf 1153043560464629782) (lf 1859747) (lf 1859747)) (lf 3457325))) (node (node (node (lf 1646727) (lf 3416479) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 963869282075836468) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 6789122472035066576908) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1153043561135718432) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 17047142533) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328744) (lf 139654084345968) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762974708232082422267924) (lf 8117396132835138928654) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 8191327243009885143088) (lf 2007251) (lf 2007251))) (node (node (lf 14698111115) (lf 138546787581957) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974297) (lf 139653412601940) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 7674539171474529533974) (lf 14832853197) (lf 14832853197)) (lf 9335178535360133824700)) (node (node (lf 1351717) (lf 125356540805220) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 1022420480244023328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8707908163813707907236) (lf 1153018271965249562) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 11677925460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 1044959919931719728) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 7674584212968361459744) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403045515) (lf 1035922479140667399) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 112162669772876) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845455) (lf 1153022669072302092) (lf 16040845455) (lf 16040845455)) (node (lf 1974511) (lf 1153029267752779812) (lf 1974511) (lf 1974511))) (node (node (lf 10182981044251920580612) (lf 1035940071326973957) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538930286629) (lf 1035947773545726042) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 6789077440436839301140) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8117504242315940200504) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832607393) (lf 819754099771080748) (lf 14832607393) (lf 14832607393)) (node (lf 12685107381) (lf 1144046261378089050) (lf 12685107381) (lf 12685107381)) (node (lf 14967087265) (lf 7969786155846221561878) (lf 14967087265) (lf 14967087265)) (lf 3227913))) (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 139653278974052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 1044959921273897028) (lf 1679563) (lf 1679563)) (node (lf 1080992019110232232) (lf 7674674284960909033504) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11611021453) (lf 126455515226214) (lf 11611021453) (lf 11611021453)) (node (lf 97318524510375) (lf 139651668426828) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948557) (lf 6493929531958414721038) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 8191246172719034187814) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870385950048390) (lf 138547525812308) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134702591025317) (lf 8043744298613848326220) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900403601361141784) (lf 8560009907512451268628) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16577781943) (lf 8117540273311982485564) (lf 16577781943) (lf 16577781943))) (node (node (lf 270359) (lf 102266124795948) (lf 270359) (lf 270359)) (node (lf 4094107681) (lf 139654083838064) (lf 4094107681) (lf 4094107681)) (node (lf 17248690337) (lf 8191237156723686408214) (lf 17248690337) (lf 17248690337)) (lf 3277079))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 1135007173736103988) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 6493920523659648335884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 8560181050895361425440) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 139650057412660) (lf 3288604689) (lf 3288604689)) (node (lf 7583703085) (lf 139652607950938) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 7969714093854136991758) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464106941382832) (lf 8560136023695180660784) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805780629) (lf 139653278638180) (lf 10805780629) (lf 10805780629)) (node (lf 828762948696850582) (lf 117655797940308) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956382669815962) (lf 7674692292762348781588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 8191345275000580702288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319065) (lf 139649520435244) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 140754333892628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 6936696432321592819738) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277107))) (node (node (node (lf 1646725) (lf 3539325) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 8412679166894570913844) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 8191075021639542636556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 8117360116132747804708) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127763) (lf 112162669387852) (lf 1812127763) (lf 1812127763)) (node (lf 1080961228892078224) (lf 112162668970060) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 8191201123528620867598) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 1153042462697816112) (lf 2023635) (lf 2023635))) (node (node (lf 981886983751221386) (lf 17046757496) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 833265998702641304) (lf 17046634580) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2072797) (lf 1153006177068728342) (lf 2072797) (lf 2072797)) (lf 1153061709118619870)) (node (node (lf 55528894341157) (lf 138550680338556) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503794375) (lf 1022438072430329888) (lf 15503794375) (lf 15503794375)) (node (lf 57731273252903) (lf 8191183115727181119514) (lf 57731273252903) (lf 57731273252903)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1138823) (lf 1138823)) (node (lf 1324114368224616454) (lf 1080981569990950998) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14564270279) (lf 972878681226281016) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 8191102054232423186464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 94566053412871) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511117) (lf 125356809306212) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065159822) (lf 8191237151226128269324) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040911023) (lf 8560280132286187012132) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 139651667558405) (lf 12147957909) (lf 12147957909)) (node (lf 93089501971846011145191444) (lf 139653279072356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 1153003977911222292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 8560262128882793775160) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607373) (lf 102266796605484) (lf 14832607373) (lf 14832607373)) (node (lf 12685058221) (lf 1144040764490956900) (lf 12685058221) (lf 12685058221)) (node (lf 17248805073) (lf 6936804516513626652694) (lf 17248805073) (lf 17248805073)) (lf 3195149))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 139653413191782) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 1130524466708447312) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 8560118000500578123808) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 138550143148156) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 131953610063956) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712273) (lf 8117243010447808053262) (lf 1712273) (lf 1712273)) (node (lf 132507057856721) (lf 1153042462026727462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 1035945568885194757) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 1144034165810479180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 8117306064141126238228) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 1153043563014766652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 778273) (lf 8043699245025388494892) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 1022413881831981068) (lf 1597507) (lf 1597507)) (node (lf 1153043565163184288) (lf 8117504223624242528278) (lf 1153043565163184288) (lf 1153043565163184288)) (lf 3260709))) (node (node (node (lf 204817) (lf 3408249) (lf 204817) (lf 204817)) (node (lf 15637815465) (lf 981886985428484148) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 6789077436038792790028) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 1153035864554209312) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 12483739655) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526761) (lf 1135032462637760612) (lf 97318524526761) (lf 97318524526761)) (node (lf 981902380672499858) (lf 1153009475066789902) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958515) (lf 1153029268558086192) (lf 958515) (lf 958515))) (node (node (lf 14563942553) (lf 1135033558256893957) (lf 14563942553) (lf 14563942553)) (node (lf 1107986675685179542) (lf 1135026961187029076) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605901) (lf 1153024868632461332) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 1153049061915164752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3422855203) (lf 1080962878293278772) (lf 3422855203) (lf 3422855203)) (node (lf 125907840344261) (lf 140752723296278) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132901) (lf 8191075029336124031002) (lf 130307766132901) (lf 130307766132901)) (lf 3350935))) (node (node (node (lf 1384601) (lf 17046740999) (lf 1384601) (lf 1384601)) (node (lf 26941055082509) (lf 8855419039062914973748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989003) (lf 1153011673955860492) (lf 14966989003) (lf 14966989003)) (node (lf 16175177901) (lf 7231952429390097743908) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 117660227510358) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 117660227125332) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1153030365788028942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 7674692312553558081592) (lf 2056371) (lf 2056371))) (node (node (lf 14832378011) (lf 139654889267324) (lf 14832378011) (lf 14832378011)) (node (lf 103916399583387) (lf 9298140915524447191126) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 7231844335302459260950) (lf 14967070935) (lf 14967070935)) (lf 17249067261)) (node (node (lf 88255274414894044227608580) (lf 119859251101786) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 140752723378208) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1153024869035114522) (lf 131407277777063) (lf 131407277777063)) (lf 3211601))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 981896880630480972) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 140752723410980) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 8191345245313766752282) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 102266125197356) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1144039661758087220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966988943) (lf 8117360102938608271372) (lf 14966988943) (lf 14966988943)) (node (lf 16980484269) (lf 7674692301558441803812) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013756563) (lf 138550948364295) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 138550948364372) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 8191345238716696985614) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 7674728341350577111096) (lf 2007157) (lf 2007157))) (node (node (lf 14832328845) (lf 963865989312331820) (lf 14832328845) (lf 14832328845)) (node (lf 1126002723126591642) (lf 1144046261109653590) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2089183) (lf 8560009908611962896406) (lf 2089183) (lf 2089183)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 1035947772740419674) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564335817) (lf 140752723574840) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404841) (lf 7674638256163890004000) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797105876965343236) (lf 139649520558124) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884109) (lf 17047175350) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271052884082760) (lf 1153042460281896972) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856913489) (lf 8191183122324250886182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 117656670355540) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593222676) (lf 139654889685116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 6493974571253223391252) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1153043562746331192) (lf 8121147495) (lf 8121147495))) (node (node (lf 990895282450497676) (lf 1026920782142144556) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 499769) (lf 1144052859119042660) (lf 499769) (lf 499769)) (node (lf 14832836769) (lf 8191183113528157863958) (lf 14832836769) (lf 14832836769)) (lf 3178773))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 139654889586812) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1044959922884509788) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1153024869437767712) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 98961684070407) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 1080981570527821910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 6789095451536813932558) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 8117396151526836600880) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825475609) (lf 139652607549530) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 9298239989218691383372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584816600607743361050) (lf 1153018271562596372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 8191345268403510935620) (lf 1024123) (lf 1024123))) (node (node (lf 6375563279) (lf 139649520140332) (lf 6375563279) (lf 6375563279)) (node (lf 14161600707) (lf 1130524462279262222) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 8191345243114743496726) (lf 1876195) (lf 1876195)) (lf 3309863))) (node (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 139650460450868) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 6789095450437302304780) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 8560280130087163756576) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 119858982330458) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 139653413257318) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132995510293) (lf 6789194530728616263694) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 8191291214212866113584) (lf 2023669) (lf 2023669))) (node (node (lf 12550627475) (lf 139653412872294) (lf 12550627475) (lf 12550627475)) (node (lf 8120639529) (lf 139653278367828) (lf 8120639529) (lf 8120639529)) (node (lf 16980353243) (lf 6493947550754970746902) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 1153043565162250332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013838499) (lf 12215238740) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 1022407286104293408) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705543946405) (lf 6789194537325686030362) (lf 134705543946405) (lf 134705543946405)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3539285) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 119858445107284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 1022420481317765168) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 6789140497428692369440) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 918828891043889196) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511147) (lf 1144046258827952180) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966939791) (lf 7231952416195958210572) (lf 14966939791) (lf 14966939791)) (node (lf 7584211047) (lf 1153024869706203172) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801122323) (lf 17047175175) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638579221) (lf 117660227403862) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 1153049057485979662) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131061) (lf 7969885253729721565240) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832378005) (lf 95669055324204) (lf 14832378005) (lf 14832378005)) (node (lf 8389107757) (lf 1144039664308224090) (lf 8389107757) (lf 8389107757)) (node (lf 14967087321) (lf 8191102048734865047574) (lf 14967087321) (lf 14967087321)) (lf 3383707))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 1035953270298558564) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107537483) (lf 1044959920737026108) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110461608) (lf 8560081971703559094304) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731940491) (lf 11678048340) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488486540) (lf 1035940076695896140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513271052884049936) (lf 1153002877996924942) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 13577312605488510795824) (lf 1153024869840420902) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963853893275631750) (lf 8053751813) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447573) (lf 112158239785036) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691760790363645214744) (lf 7969714097152671875092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783959) (lf 1153030368875036732) (lf 17114783959) (lf 17114783959))) (node (node (lf 270363) (lf 1135007173199233068) (lf 270363) (lf 270363)) (node (lf 466977) (lf 139653412749414) (lf 466977) (lf 466977)) (node (lf 17248755921) (lf 1153024868766679062) (lf 17248755921) (lf 17248755921)) (lf 3326229))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 981884786405228596) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 6789041407241773760524) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 8560172043696106668064) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 98964099989511) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1080983769551077466) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 6493974567954688507918) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 7969840213335401267248) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805780631) (lf 125352379449349) (lf 10805780631) (lf 10805780631)) (node (lf 135802102669463) (lf 1026938369496236116) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 8117396136133673811988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 1153042464174211142) (lf 2056411) (lf 2056411))) (node (node (lf 778263) (lf 1144039661221216300) (lf 778263) (lf 778263)) (node (lf 55531042054213) (lf 1130524462681915412) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1153049058022850582) (lf 1876069) (lf 1876069)) (lf 3522861))) (node (node (node (lf 1187973) (lf 3441021) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 1026919677798547508) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 7231844329804901122060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 1153012775078117412) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 17047142407) (lf 1204243) (lf 1204243)) (node (lf 8855234388183685070992) (lf 138550679928952) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726246480931749908) (lf 8191183109130111352846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 1153040263674527792) (lf 2007219) (lf 2007219))) (node (node (lf 14698373275) (lf 17046634501) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 131949449314388) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353243) (lf 8117261029244364079126) (lf 16980353243) (lf 16980353243)) (lf 141304358953199)) (node (node (lf 29140078370853) (lf 126456052432998) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1022424878290599968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 6936804518712649908250) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 138550143058004) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 140752723509296) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 8117306070738196004896) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 1080958476085460999) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 12483739732) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065159878) (lf 8117414146134136815628) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194287) (lf 1153030367264423972) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840614172431630340) (lf 1080976068271767559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 1080983769819512922) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 6936651393026784149524) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 1153035866164822072) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684796045) (lf 837768498280562732) (lf 12684796045) (lf 12684796045)) (node (lf 139100906021045) (lf 139652607443034) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967054545) (lf 8117360108436166410262) (lf 14967054545) (lf 14967054545)) (lf 3260681))) (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 1080990366083973222) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 140752723673156) (lf 13758980291) (lf 13758980291)) (node (lf 1080992018976014504) (lf 7969822190140798730272) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13758505101) (lf 131953073365104) (lf 13758505101) (lf 13758505101)) (node (lf 97318524510351) (lf 117659958689876) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712329) (lf 6789077437138304417806) (lf 1712329) (lf 1712329)) (node (lf 141303419363505) (lf 8191291208715307974694) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 17046741076) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 1144031966787190860) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384969) (lf 1153009475469443092) (lf 14564384969) (lf 14564384969)) (node (lf 16577650871) (lf 1153040264479834172) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375612439) (lf 981886984891613228) (lf 6375612439) (lf 6375612439)) (node (lf 4094042145) (lf 1144052859924349040) (lf 4094042145) (lf 4094042145)) (node (lf 1153043565163249872) (lf 1153029266813255702) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3178789))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 139650192015412) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 6789068428839538032652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 8117504229121800667168) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 139650056749063) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 1035953270835429476) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 8117288046444081840142) (lf 14430134419) (lf 14430134419)) (node (lf 9445818463007429755056) (lf 1153024870511509552) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416393365) (lf 139653278654564) (lf 12416393365) (lf 12416393365)) (node (lf 1107986675685277862) (lf 1135024762163740756) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810525) (lf 7969840197942238478356) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 8560280156475442823248) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319057) (lf 1144052855360946220) (lf 1319057) (lf 1319057)) (node (lf 97926681115941660810297348) (lf 1022439171270885398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 7231844337501482516506) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3383707) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 8855401024664405458996) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 8560009903114404757516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 8560081973902582349860) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422773267) (lf 12482936837) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 981896881435787340) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1153024868229808142) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 8560289146082511536176) (lf 2023603) (lf 2023603))) (node (node (lf 10805797013) (lf 139654889177093) (lf 10805797013) (lf 10805797013)) (node (lf 101717040758936) (lf 139654889177172) (lf 101717040758936) (lf 101717040758936)) (node (lf 16980353229) (lf 6493974572352735019030) (lf 16980353229) (lf 16980353229)) (lf 1153061709118554334)) (node (node (lf 88253503491431971867082756) (lf 17047142574) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1130524463487221792) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 1153022670011826202) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 117659422097494) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638012103) (lf 972878682836893752) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 8560036935707285307424) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7453250302387237781643) (lf 1135001673158066220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 126456320933990) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978771065127054) (lf 1153029266142167052) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2089199) (lf 1153042461892509732) (lf 2089199) (lf 2089199))) (node (node (lf 810731505810817156) (lf 139651668025420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 139653413290086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 6493947549655459119124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 1153040264211398712) (lf 16980549813) (lf 16980549813))) (node (node (lf 846764701211852940) (lf 918834391085056044) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139100905971885) (lf 9298240002412830916708) (lf 139100905971885) (lf 139100905971885)) (node (lf 14966988961) (lf 7305739397988488773654) (lf 14966988961) (lf 14966988961)) (lf 3244301))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 7046766631) (lf 1135039059170656368) (lf 7046766631) (lf 7046766631)) (node (lf 1794251) (lf 140752723771472) (lf 1794251) (lf 1794251)) (node (lf 909355) (lf 1153022670414479392) (lf 909355) (lf 909355))) (node (node (lf 11745239183) (lf 17047076997) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 12214796372) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 8191029986742780477454) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856689) (lf 6936804530807277813808) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 139652338728967) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 8855464088253328293964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52233044189211) (lf 8191102047635353419796) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466164280) (lf 1153049060572987452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127759) (lf 1144026467081486380) (lf 1812127759) (lf 1812127759)) (node (lf 4765294659) (lf 1022418279878557708) (lf 4765294659) (lf 4765294659)) (node (lf 1153043564894748832) (lf 8191291199919214952470) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3309861))) (node (node (node (lf 335889) (lf 3424633) (lf 335889) (lf 335889)) (node (lf 15637881001) (lf 1026922981702271028) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 7231799293808627335180) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 8117540257918819696672) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 12483739783) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 139653279039588) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972369477) (lf 8191093037137563779086) (lf 48933972369477) (lf 48933972369477)) (node (lf 974931) (lf 7969885249331675054128) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 1135033558995271782) (lf 14564139161) (lf 14564139161)) (node (lf 1107986125593821334) (lf 139652607197268) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556749) (lf 8117504222524730900500) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719037) (lf 8560280160873489334360) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2886000675) (lf 98967724425268) (lf 2886000675) (lf 2886000675)) (node (lf 918844288368394372) (lf 1130491477735243802) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644037) (lf 8560009910810986151962) (lf 134705812644037) (lf 134705812644037)) (lf 3522881))) (node (node (node (lf 1646745) (lf 95669055430700) (lf 1646745) (lf 1646745)) (node (lf 33538393350157) (lf 9298140896832749518900) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415695) (lf 8191102043237306908684) (lf 14027415695) (lf 14027415695)) (node (lf 16980484325) (lf 7674674287159932289060) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 117660227526742) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 119859250413652) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 8191291195521168441358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 8117414170323392626744) (lf 1859795) (lf 1859795))) (node (node (lf 10403094669) (lf 100067236479020) (lf 10403094669) (lf 10403094669)) (node (lf 1126003273486450858) (lf 1144034166481567830) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827035) (lf 7674566193072293806102) (lf 1827035) (lf 1827035)) (lf 17249067249)) (node (node (lf 99517145063587) (lf 125356809240676) (lf 99517145063587) (lf 99517145063587)) (node (lf 15503909063) (lf 1022418281489170468) (lf 15503909063) (lf 15503909063)) (node (lf 128108608413863) (lf 8117450182627737239578) (lf 128108608413863) (lf 128108608413863)) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 1035940076159025228) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 1044959919260631078) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 1153042461221421082) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2885787659) (lf 102266125213740) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 8855473082258443518004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730767) (lf 8191147079233580695564) (lf 16040730767) (lf 16040730767)) (node (lf 15906480301) (lf 7969840206738331500580) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 138550948454524) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 17047175252) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1153042460416114702) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 7969876246530466807864) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832607387) (lf 981880387821846572) (lf 14832607387) (lf 14832607387)) (node (lf 1548349) (lf 139652339007574) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 1153009475603660822) (lf 14967070935) (lf 14967070935)) (lf 3416479))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1080983769014206554) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 140754334187576) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 7969786161343779700768) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 98967724531764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 112162400534604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010118275088) (lf 5534689832924518449166) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 62129454063665) (lf 1153022670817132582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782161559) (lf 125351037140999) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 963882476215369804) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 6789122476433113088020) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 1153049060304551992) (lf 8121147479) (lf 8121147479))) (node (node (lf 990895282853150860) (lf 1035927981396901932) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 499761) (lf 9298240003512342544486) (lf 499761) (lf 499761)) (node (lf 17248788689) (lf 1153022669743390742) (lf 17248788689) (lf 17248788689)) (lf 3195157))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 102266796671028) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140421) (lf 1130531064583618652) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 7674728328156437577760) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 98965106884660) (lf 2214731791) (lf 2214731791)) (node (lf 1071953480082866318) (lf 1135024766056366166) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728595) (lf 8117261024846317568014) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 8191183127821809025072) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972959257) (lf 139652607565914) (lf 5972959257) (lf 5972959257)) (node (lf 101717107957911) (lf 1144046260438564940) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 7231952420594004721684) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007707) (lf 1153042464039993412) (lf 1007707) (lf 1007707))) (node (node (lf 778267) (lf 1144031964639707180) (lf 778267) (lf 778267)) (node (lf 8338874188302428700867) (lf 140752723230734) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1153042460952985622) (lf 1892579) (lf 1892579)) (lf 3326247))) (node (node (node (lf 1253511) (lf 3375485) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 8043699249423435006004) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 8117261023746805940236) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 1153042461624074272) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 119858982346842) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 131953610129520) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632900) (lf 8191147080333092323342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056437) (lf 1153035865627951152) (lf 2056437) (lf 2056437))) (node (node (lf 14698111123) (lf 139654083772423) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 126451891093588) (lf 8120639513) (lf 8120639513)) (node (lf 1810651) (lf 6789095455934860443670) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345000124) (lf 1153049062720471132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013854883) (lf 117659959410774) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1022413883174158368) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 7969786158045244817434) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 126455514972244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1022431476434206768) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 6936714450018637217824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 1026915279751708679) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 139650057306164) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966907023) (lf 7674674273965792755724) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 8117450188125295378468) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801155093) (lf 17047175303) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 139652339548246) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631447) (lf 5903633724897170210836) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 8191246182614638837816) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894349) (lf 1135002775152721964) (lf 12684894349) (lf 12684894349)) (node (lf 68723570810925) (lf 9298194960918998990938) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967087313) (lf 6789194535126662774806) (lf 14967087313) (lf 14967087313)) (lf 3178761))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1080989266572345444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521091) (lf 140752723607612) (lf 6107521091) (lf 6107521091)) (node (lf 8855486620552901755048) (lf 1153018272367902752) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11610988683) (lf 125356003598436) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 1080976072969683020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226405969936) (lf 5682272792713718054926) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312604388730732592) (lf 8191237165519779430438) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7896026202252887867526) (lf 8053751815) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702859493557) (lf 1135019264605585484) (lf 134702859493557) (lf 134702859493557)) (node (lf 103972048106303450790821912) (lf 8117288049742616723476) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783927) (lf 8117504244514963456060) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375612443) (lf 139650191949868) (lf 6375612443) (lf 6375612443)) (node (lf 401441) (lf 1144052859253260390) (lf 401441) (lf 401441)) (node (lf 14564335777) (lf 7674728322658879438870) (lf 14564335777) (lf 14564335777)) (lf 3162391))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 1080963978207559732) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 1152999579327774732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 7674737335355692335136) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 1135006071204577332) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 119858982223962) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586579) (lf 6789122473134578204686) (lf 6107586579) (lf 6107586579)) (node (lf 8892402629997261095088) (lf 8117414165925346115632) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393367) (lf 125352379449351) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 1035945568885194836) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 8560117993903508357140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056379) (lf 1153043563685855302) (lf 2056379) (lf 2056379))) (node (node (lf 778255) (lf 1144040760732860460) (lf 778255) (lf 778255)) (node (lf 55531042086981) (lf 1044959918052671508) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 6493974574551758274586) (lf 59930430971973) (lf 59930430971973)) (lf 3211569))) (node (node (node (lf 1253509) (lf 3473789) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 98964100251700) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 7674566187574735667212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 6936768495413189017636) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 17047142535) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328720) (lf 17047142520) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400518164) (lf 1153022669206519822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056439) (lf 8191345257408394657840) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868947) (lf 17046741112) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717040857256) (lf 139654083772500) (lf 101717040857256) (lf 101717040857256)) (node (lf 16980353229) (lf 8191048005539336503318) (lf 16980353229) (lf 16980353229)) (lf 9445881521099734106334)) (node (node (lf 55528357437477) (lf 131953610571888) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512067) (lf 1022431475360464928) (lf 13490512067) (lf 13490512067)) (node (lf 9003074083391570215076) (lf 7674674281662374150170) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 1324080283297005574) (lf 17047076948) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13490512069) (lf 140754334122032) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 8191093047033168429088) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 1080958477629521964) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 117660227911766) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480043151502) (lf 1153024868095590412) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718439) (lf 8117504231320823922724) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645284720644) (lf 112158239719429) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 119859250659418) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 8117243013746342936596) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 8117540271112959230008) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832279693) (lf 8855247897879028072492) (lf 14832279693) (lf 14832279693)) (node (lf 12685107373) (lf 1144052858447954010) (lf 12685107373) (lf 12685107373)) (node (lf 17248805081) (lf 8191147084731138834454) (lf 17248805081) (lf 17248805081)) (lf 3293449))) (node (node (node (lf 565253) (lf 3506533) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 126455515119718) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 140754334285892) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 8117396142730743578656) (lf 893003) (lf 893003))) (node (node (lf 13758734477) (lf 11678031992) (lf 13758734477) (lf 13758734477)) (node (lf 97318524477583) (lf 119858981978196) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 6936651389728249266190) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 8191327237512327004198) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 17046757460) (lf 1677910037) (lf 1677910037)) (node (lf 134702859460773) (lf 8855419052257054507084) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564384921) (lf 6493992585651732906004) (lf 14564384921) (lf 14564384921)) (node (lf 66528440295513) (lf 8560280145480326545468) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 270351) (lf 1135009372222488620) (lf 270351) (lf 270351)) (node (lf 3825606689) (lf 139654889177208) (lf 3825606689) (lf 3825606689)) (node (lf 999920078052524192) (lf 8191246163922941165590) (lf 999920078052524192) (lf 999920078052524192)) (lf 3195173))) (node (node (node (lf 335879) (lf 3252619) (lf 335879) (lf 335879)) (node (lf 15637749925) (lf 918836590645182516) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 6936642381429482881036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859755) (lf 8191291205416773091360) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 139650057429044) (lf 5436219409) (lf 5436219409)) (node (lf 7583703057) (lf 1080989267109216356) (lf 7583703057) (lf 7583703057)) (node (lf 14698569923) (lf 8191075022739054264334) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 8117450194722365145136) (lf 974965) (lf 974965))) (node (node (lf 14563877013) (lf 1080990361923141637) (lf 14563877013) (lf 14563877013)) (node (lf 1107986675685277846) (lf 139652338729044) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398294605) (lf 8117414150532183326740) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020088513050675216444) (lf 1153042464845299792) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2617548835) (lf 102266662404148) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 1130525562327777302) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076771388835266596) (lf 7674566195271317061658) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473717))) (node (node (node (lf 1384593) (lf 126452897726469) (lf 1384593) (lf 1384593)) (node (lf 24741897609229) (lf 1144031965176578100) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1153009474932572172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 1153018272636338212) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 12483338324) (lf 10134659219) (lf 10134659219)) (node (lf 1378130076700524562) (lf 1035940076964331596) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 48934106488855) (lf 1153029266276384782) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 1153043562209460272) (lf 2056419) (lf 2056419))) (node (node (lf 10805797005) (lf 139654889250940) (lf 10805797005) (lf 10805797005)) (node (lf 101716906541208) (lf 8486484176279750525014) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 6789122477532624715798) (lf 1826911) (lf 1826911)) (lf 1148555360443678942)) (node (node (lf 88255274378863047984037892) (lf 112162669707340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036163) (lf 1130525562998865952) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 8117414153830718210074) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 1135024765519495254) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 1022438074040942648) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 6789194540624220913696) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 139649519812613) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 131953879072880) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 8191291194421656813580) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 1153049058962374692) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 139651667558407) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 139654084378736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 8191048004439824875540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 8191345261806441168952) (lf 16443547829) (lf 16443547829))) (node (node (lf 990879889287708812) (lf 100067101540396) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091061) (lf 1144046262049177700) (lf 16980091061) (lf 16980091061)) (node (lf 17248805025) (lf 7674674279463350894614) (lf 17248805025) (lf 17248805025)) (lf 3260685))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 139654084280432) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 1130524467245318232) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 8117414157129253093408) (lf 614443) (lf 614443))) (node (node (lf 11745222795) (lf 17047076999) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 138550679928916) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 8559964868217642598414) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347121) (lf 7231952435987167510576) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214797333) (lf 139652339130454) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 9298185946023162839116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357961290) (lf 1153012774004375572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466033208) (lf 1153030369411907652) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 221207) (lf 1026915279752036396) (lf 221207) (lf 221207)) (node (lf 13356277955) (lf 1022420478901846028) (lf 13356277955) (lf 13356277955)) (node (lf 1153042465383121056) (lf 1153035863883120662) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3162407))) (node (node (node (lf 598033) (lf 3449251) (lf 598033) (lf 598033)) (node (lf 1400875) (lf 1080966177230815284) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 7674521151578461880332) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 8191327234213792120864) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 112162400936012) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 1080990366620844134) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076869) (lf 1153011674090078222) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 8191246178216592326704) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 139653412601861) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1035953265466703956) (lf 1515577) (lf 1515577)) (node (lf 1567303803656110156) (lf 1153042460818767892) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 141304224653501) (lf 1153042465382170712) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3422871587) (lf 139650057748532) (lf 3422871587) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 1130524463084568602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1153009475872096282) (lf 134705812644005) (lf 134705812644005)) (lf 3547567))) (node (node (node (lf 1646761) (lf 95669055447084) (lf 1646761) (lf 1646761)) (node (lf 33538124849165) (lf 1144034164199866420) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966988999) (lf 7231916387398939181068) (lf 14966988999) (lf 14966988999)) (node (lf 15906676941) (lf 8117396144929766834212) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 119859250413575) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 126456320278612) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1153035863346249742) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 8191201146618365050936) (lf 1859763) (lf 1859763))) (node (node (lf 12684845205) (lf 102266259734572) (lf 12684845205) (lf 12684845205)) (node (lf 1126003273486450842) (lf 9298185951520720978006) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114587355) (lf 7969714098252183502870) (lf 17114587355) (lf 17114587355)) (lf 17249050865)) (node (node (lf 99517413499043) (lf 126456320868454) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 1022420480512458788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 1153029267081691162) (lf 135805189808295) (lf 135805189808295)) (lf 3260753))))) (node (node (node (node (node (lf 548871) (lf 3473749) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 1080976072432812108) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 140752723427366) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 8560289133987883630618) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 918828890909671468) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307602444) (lf 1144040761269731380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966939847) (lf 1153018271025725452) (lf 14966939847) (lf 14966939847)) (node (lf 9298240007367613317292) (lf 8117414159328276348964) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7748434236364146507923) (lf 17047175173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 981902378993926230) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 8560289127390813863950) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131109) (lf 8117450199120411656248) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805747853) (lf 1026916384095633452) (lf 10805747853) (lf 10805747853)) (node (lf 4094074925) (lf 1144052858179518550) (lf 4094074925) (lf 4094074925)) (node (lf 17114587355) (lf 8191093041535610290198) (lf 17114587355) (lf 17114587355)) (lf 3514795))) (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1135026964542750810) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143177) (lf 1022424880169648188) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 8117360113933724549152) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270128132100) (lf 12483674245) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486564) (lf 963882482657837132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226405969936) (lf 5903624714399380570126) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 8191201136722760400934) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145171) (lf 126450682986501) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740181) (lf 981896874993287244) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865737) (lf 6936696429023057936404) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798679) (lf 8117450201319434911804) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 1080963977670688812) (lf 2214813719) (lf 2214813719)) (node (lf 499745) (lf 1144046262183395430) (lf 499745) (lf 499745)) (node (lf 14832771233) (lf 8117414151631694954518) (lf 14832771233) (lf 14832771233)) (lf 3227925))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 918834391621926964) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 140754334482524) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 8117450185926272122912) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 1035926877187244037) (lf 3288473615) (lf 3288473615)) (node (lf 1071953480082833550) (lf 139652339515478) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 8191048001141289992206) (lf 5839167571) (lf 5839167571)) (node (lf 141303419117745) (lf 8560118009296671146032) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5973155865) (lf 1035953265466703877) (lf 5973155865) (lf 5973155865)) (node (lf 101717107859607) (lf 139651667918924) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 7674674278363839266836) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 1153043563551637572) (lf 2072827) (lf 2072827))) (node (node (lf 188431) (lf 8855419034664868462636) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 140754333843470) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 8560289131788860375062) (lf 1859779) (lf 1859779)) (lf 3440941))) (node (node (node (lf 1384583) (lf 3391869) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 1144026467618357300) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 6493974566855176880140) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 8560289137286418513952) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 138550680002684) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 1135039059707527280) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632852) (lf 1153018271159943182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007267) (lf 8117540266714912718896) (lf 2007267) (lf 2007267))) (node (node (lf 12550627467) (lf 139654083960944) (lf 12550627467) (lf 12550627467)) (node (lf 101717107974313) (lf 1135033558256894036) (lf 101717107974313) (lf 101717107974313)) (node (lf 139103053766861) (lf 6936669408524805292054) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513899808129212) (lf 1153049062854688862) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8338730055520019054755) (lf 119858982666330) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664485213765386246) (lf 1022418281220735008) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041039229092) (lf 8191147086930162090010) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 131953073193044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 1022438073504071728) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 7231862355198526914592) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 1035922479140667397) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 1144052855897817140) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 8117396131735627300876) (lf 16040648847) (lf 16040648847)) (node (lf 17114734831) (lf 8560172045895129923620) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836929063844724740) (lf 1026932871938015239) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 1026940574290968666) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 6493929535256949604372) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 1153030368606601272) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832377997) (lf 139649655078956) (lf 14832377997) (lf 14832377997)) (node (lf 103916399665325) (lf 1144040763819868250) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248805085) (lf 7231916392896497319958) (lf 17248805085) (lf 17248805085)) (lf 3211529))) (node (node (node (lf 106501) (lf 3391845) (lf 106501) (lf 106501)) (node (lf 8486322021408760414342) (lf 125356003491940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521035) (lf 140754334220348) (lf 6107521035) (lf 6107521035)) (node (lf 1049465172316979368) (lf 6936804522011184791584) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758472331) (lf 126455514972165) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 112162400829516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712333) (lf 5903633721598635327502) (lf 1712333) (lf 1712333)) (node (lf 141303419363561) (lf 1153029267886997542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386017198214) (lf 9060679764) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101716973625493) (lf 139651667624012) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 8191075026037589147668) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781975) (lf 1153035866433257532) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780943) (lf 918836590108311596) (lf 2214780943) (lf 2214780943)) (node (lf 4094107697) (lf 1135039055815180400) (lf 4094107697) (lf 4094107697)) (node (lf 17248755873) (lf 8117450180428713984022) (lf 17248755873) (lf 17248755873)) (lf 3211543))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 100067638706228) (lf 15637749927) (lf 15637749927)) (node (lf 100344237589254090412032012) (lf 6051198665889813790732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 8191246169420499304480) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 139650056749061) (lf 5435957261) (lf 5435957261)) (node (lf 3288702993) (lf 1135026965079621722) (lf 3288702993) (lf 3288702993)) (node (lf 14698602707) (lf 6936696425724523053070) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 8191201142220318539824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14563877015) (lf 1135032459483644004) (lf 14563877015) (lf 14563877015)) (node (lf 135801968320663) (lf 1080981565829988436) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 1153022669609173012) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 1153040265822011472) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1144046258291081260) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 140752723279892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 6789122479731647971354) (lf 57731139018789) (lf 57731139018789)) (lf 3195187))) (node (node (node (lf 1384581) (lf 3506557) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 139650057011252) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 8117288045344570212364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 7231916400593078714404) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 112162669371468) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026295952) (lf 139654889652348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 8117414147233648443406) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8560280138883256778800) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868939) (lf 17046634503) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717040857240) (lf 138546787582036) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810637) (lf 8559982887014198624278) (lf 1810637) (lf 1810637)) (lf 1153061709118619886)) (node (node (lf 55528894308389) (lf 12215238776) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430052551) (lf 1022435873407041568) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 8117396139432208695322) (lf 1892455) (lf 1892455)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1035945573717164118) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1022420481854636088) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 6789149504627947126816) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476885643) (lf 94566053412869) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 119859251167322) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074081079438) (lf 8117450174931155845132) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958119) (lf 8191345250811324891172) (lf 1958119) (lf 1958119))) (node (node (lf 12147925139) (lf 1135019265344110668) (lf 12147925139) (lf 12147925139)) (node (lf 33538661720085) (lf 139652607983706) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 8191029990041315360788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 8191327247407931654200) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832607381) (lf 1144013272941756460) (lf 14832607381) (lf 14832607381)) (node (lf 16980091067) (lf 9298194966416557129828) (lf 16980091067) (lf 16980091067)) (node (lf 14967054497) (lf 1153018271696814102) (lf 14967054497) (lf 14967054497)) (lf 3326217))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 1135033561612517478) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 140752723689542) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 8191183119025716002848) (lf 892971) (lf 892971))) (node (node (lf 7527046280383705464964) (lf 138550143131772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 125356540198996) (lf 131403519221927) (lf 131403519221927)) (node (lf 1974481) (lf 7969669057857863204878) (lf 1974481) (lf 1974481)) (node (lf 141303419347177) (lf 8191345251910836518950) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214797335) (lf 1026938369496236039) (lf 2214797335) (lf 2214797335)) (node (lf 134702322458773) (lf 9298140910026889052236) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374549144) (lf 7674584206371291693076) (lf 119311374549144) (lf 119311374549144)) (node (lf 66527500640313) (lf 1153042463503122492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612431) (lf 139650460385324) (lf 6375612431) (lf 6375612431)) (node (lf 1441184869865881632) (lf 1022405085738827788) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1153043565163249824) (lf 1153030366324899862) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3227941))) (node (node (node (lf 598023) (lf 3375481) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 102266661666868) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 8117234002149041668108) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056363) (lf 8560226086891635212320) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 12483739781) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 125356540362852) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 8560009904213916385294) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 8191237171017337569328) (lf 958547) (lf 958547))) (node (node (lf 12416458905) (lf 126451891093509) (lf 12416458905) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 1026940568519524436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605909) (lf 8191201126827155750932) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050138345532) (lf 1153043564356943952) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2885984291) (lf 981883686490947636) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1044959918186889238) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 8117288053041151606810) (lf 130307766132933) (lf 130307766132933)) (lf 3522869))) (node (node (node (lf 1646737) (lf 9060679685) (lf 1646737) (lf 1646737)) (node (lf 33538393350181) (lf 8486484157588052852788) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415751) (lf 6936714439023520940044) (lf 14027415751) (lf 14027415751)) (node (lf 16175177933) (lf 6936804524210208047140) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 12483354708) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 139651668459596) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 8117459183229922230286) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 1153049059767681072) (lf 2056403) (lf 2056403))) (node (node (lf 12684894363) (lf 139654889177095) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648939) (lf 8855419057754612645974) (lf 103916399648939) (lf 103916399648939)) (node (lf 6376087639) (lf 6936696430122569564182) (lf 6376087639) (lf 6376087639)) (lf 141304359002353)) (node (node (lf 88255274414891845003001860) (lf 12483674196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777987) (lf 1044959918857977888) (lf 15503777987) (lf 15503777987)) (node (lf 108203214755541699262988326) (lf 8191201130125690634266) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 139652339449942) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 1130524465097834552) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 6936768493214165762080) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217707533) (lf 139649520541740) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 12483739768) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1153035863212032012) (lf 1712209) (lf 1712209)) (node (lf 1958063) (lf 8191147093527231856678) (lf 1958063) (lf 1958063))) (node (node (lf 5838675991) (lf 139651668041804) (lf 5838675991) (lf 5838675991)) (node (lf 93091568007182266614972436) (lf 138550948364408) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 1153006176934510612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908639412) (lf 8560280143281303289912) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 990895282853200020) (lf 963870387358842924) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16980091053) (lf 1135032458745413732) (lf 16980091053) (lf 16980091053)) (node (lf 14832836817) (lf 7969822184643240591382) (lf 14832836817) (lf 14832836817)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 138550143058040) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1044959922616074328) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 8191201133424225517600) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 102266662084660) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 792729753094504590) (lf 17047142484) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027432081) (lf 1153003977508569102) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 7674674293757002055728) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410069) (lf 1035947767908483077) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 1144039663368699980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357961242) (lf 6789194534027151147028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543862660726840) (lf 8191291225207982391364) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375563287) (lf 1080958476085788716) (lf 6375563287) (lf 6375563287)) (node (lf 13624713411) (lf 1044959917515800588) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 8191327228716233981974) (lf 827491) (lf 827491)) (lf 3211559))) (node (node (node (lf 598057) (lf 3473785) (lf 598057) (lf 598057)) (node (lf 3020251171) (lf 102266661961780) (lf 3020251171) (lf 3020251171)) (node (lf 130306155323589) (lf 8117243009348296425484) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 1153040262600785952) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 112162400952396) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 126456051990630) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076821) (lf 8191102044336818536462) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 1153030368069730352) (lf 679987) (lf 679987))) (node (node (lf 6107127827) (lf 139653412855910) (lf 6107127827) (lf 6107127827)) (node (lf 8120639541) (lf 125352379449428) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846287716436) (lf 1153043560330412052) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224522429) (lf 1153043564893814872) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11208532131) (lf 12483739822) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 1130525562596212762) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 8191093043734633545754) (lf 128108474179749) (lf 128108474179749)) (lf 3195205))) (node (node (node (lf 7379454317793767374980) (lf 100067101941804) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90671650296583557193433100) (lf 8486529193584326639668) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040730823) (lf 7674638245168773726220) (lf 16040730823) (lf 16040730823)) (node (lf 15906676909) (lf 1153022670682914852) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 125356808921188) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 131953878499412) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 8191327224318187470862) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 8560136028093227171896) (lf 1728691) (lf 1728691))) (node (node (lf 14832328853) (lf 918829993038544940) (lf 14832328853) (lf 14832328853)) (node (lf 1126003273486385306) (lf 1144039664039788630) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827031) (lf 8117288050842128351254) (lf 1827031) (lf 1827031)) (lf 141304291885296)) (node (node (lf 125905692565667) (lf 138550948774012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1022438072698765348) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 8117504225823265783834) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p29039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18022ffc5c50bfd082601d8208842300ec108420d80760832107c03b041d0f7601e83dc87b700f41ed43e1807a0f821efc03d07bd0f8e01e83e286fb1d341be437f8e9a0dfa1c0c74d07013df63a18f7c8bd3170c2f445ed8b8617b23b4c7470ed11d9e3a387668ec71d1c3b147618e8e1d827b0c7431ec1424e01d9092a10719e484150358e9640d2420c04d108131e613d827718f11e063c0800e812b02fc04980950cb5429e030810f0f4a1e3a4c6ca3b05a22632852c3fd0b8e0f0c38041078e02041c84f50a38caa09c4137870121431344269802ca13f1954329809b1fe142767218f01076a3b4a84dc1a5033e022c05b42c3809201341614f618e8a2e527a4c04f0a313a5e7b08e970b9e3d0a419c8331e91426634890978862126284ace151a5e0c5471b509380ce00741065091809601341ad508f9bae35fc0dd8cd2a11b1a44845c4b10d9d23be477855b11e9422638686670ea71d0c3a948838716220a843c55917fd1f2642687c8a10b00dc01e84bd08e93cf634884b709351d563a187549d5f1a4425b86ce89ff13fc38048339d5e17c479e47d5863620cc42687d4a10700dc01d82dd04c20aa23e3c83110ba1f1a840c6510d9d41960309065015141fe34884b70d9141f6349826b059141ee347876ea0f31a3430050779e4a39fc2e78f08a0eb0bfc1a95073872a0ab2838c84d10651e4642a879100c141be2559053a0a6018282bc06120ae07ca836c83110ba21aa835c14d00fd1eb643087aca0b7055c82d485190d2214437047938f2601823d2c8630f4941a62058530a0cf018405090658f321e3a831c4c300fd214e42e88530dc141862aa8b48a0bf1fe43ccc8630f3141760ac905b81ca01fa82cc0e700fd296e1c48a5aa0af1ed43c747938f26044442287a8a0ab14c47e6c0611f9a2052829d0530f21204e409905390aa1fea3dbc8550f6d41464a8895300fd413e06e807ea09b15545b0504b82b601fa824c6930589411e7ba870f0c6a1d42822c35b06a603f40a6812aa0871d2c34d843b0eea1bc42a45041a06a153c32d84d709aa099c81fc26300590dbe1ca836ea07b0c1c1828ff6a0771d2434e876ea0731d2439486950edd0dee1bd876e901f2174407483d909a20f281bc07d05e1147e28f8583151940d632986fb0a9d40ce34f865aa06318ac817c25706e940b62588496a05710c42355029884201fa7fdc74d1ede0e047b88305060e3fea7c6c74d0eca1d9c3758f8ca04f3f340304f6f8e9a196413782711edd40963a68772a04717ec31748438cee1b221bdc6f306f518fe421863ea0431a3c3b6501f8cf210ec803501d8d260b027fcc74d0dfe0c141838ff90aa1219e3a6856502d615342a586590dfe0e0a3c2c78510cd406e33c9019897a11c280bc26b0cb5276e3a6826b0d3a1dd437983828a3f2a343a689db0d3a147a80ac74d04d61a741bd86f30ee940463429010a02709941ca9011816a0aaa40dc8731035403e1fd8f6aa01b1d341bd4f878e9a3e1a805c68f0ee54026802865a949f1a447da451f9ed2293a176c0fd02610ba6176807505d1146628f86f10a31401e348865aa00b10f421c802ca007171434b83fb0e5e181a800c4311fcd29b63878a6c9fff1ddc3b74ffd849e09242f348418b8a1724116478b8f16210431f48238cf23eec15382dd04591e1e3c38822903b21a440e4ffb88823fe621f802c9fef10dc219802c9feb0b443544ff38c1617d27f8c5c70b9200b27f7c86d0fe321343f84fed8ada1a043b34feb8d523fa64338869108d3f9e3428fb49fcb13242aa853c9fc70b443554fe18b861c6433d85e69fbf079417f82309fbb170c33f8fb49077217441d4fdb893e1aaa7ecc0e105dd3f5e05a82ac9fab053c0944fd382b60dd27e8c81b10e621927e7c0f502353f3642287929f970c0c380810106a917e602685f9056e08b21a1c03b0492077c106433986721bac1a14fc9899e152a07dc0fb01f21c027e3c2f906f53f16094873302553dae3988f6a8a071bcc37f851689fb13f428187009f873f0c70e82471c553f0e12182451c713f0601c815300fd3efe2fd841b1f513ef60ef820a9f77092c12482a69f733ee472584091cad3ee6208840d1c893ede20a841708d53ed63a682650cb53ece34b8fb18862196a000c00b0002138c1e74faf806e0a8423280b69f5301347d44fad809a093403f4fab886a196a7d4c22f00560ff27d3c04f083601fa7d2c29905e13e8e0b9817706813e860c3818d06811ed643187b4802b013400a4f9f849201340ef822e9f3b3e6c6f5817519113e6e0c6817718c50056117801500fd1f9e43087e69f3316dc2d981d103a63e5e25d807e9f2b0994156818307013e4e3a3867b0e321d8a7c8c42500fd3e063a5857b1f013e3e34f849c9edb3db42a84f7b8b7e1c543358f7a9f1b19241bd4f8b85f20d027c4c81b09920f343c5880109c917962e185e49f0f0df41bf86eb0c921da23edc7330e011e263c487da9f0b0f5c0164f838e96133c2c28f81887615227bfc74b099e161421d85509efb1c44337838d0ea53dee0f885d49ef31084318436f84ca0dfa1b6c36f00f20db27bbc7050cda1d4a7bac7450992155c29e4f738cde0e2c3ab4f718a9e1bfc1c04f6f8a9e3db626a84d700593dae2e286990452181a7b4c72d0ee918ae039807905e118a6314807d0c55) (ReplayFast.packedGroup 6 0x14fa8aac69d0ee9454e1e685d4a2a3081c1a0514f840e216a8a6c3911f8d44d61c89134a29709ac81d837b0de645260c28382a19f1c748675147a1460e028a2c4af0862446634b9118a2871c742f251378e2219bc89b51418cde1d4289fc52509c944f633690caa27705240945139840e179a89bc38d0eb144d617c837ca26709c41bf4b6b8e0a1c3c5b551318dc22192890c659055543560a7812e86f71a74135837a93db435489089eca25f055c1b950df840e20da866c2f906792b0e5268ac29b7f0e5486f49ed93da43348218ae899ff36fc0d78cfea25b16c42d58e5ca1df052c09450cd8aca27b285ac4c721dd2b2e3d2878c955b081c33f85ec93db2ae457390cd21aa2b2c3bf89ed0aee2b0c34d8a4d8e561dd24f6c5570e1e27b4556866d216a20ba4f6c55709921c3c5268865103614fc0ae8a9d13b627b27fdc16b1ff544ae21a9112a24b05ac8924f8782d63e1a894c4c709c9449e132900ca24b10d42b4854ea2470be438051218ef22ba2185c7ff100a214c273830b0e79414e208824720a6129a88fc7850ea14476333870d0ea13e1e1cb8f86a23709947e350ad886a42b288cc3fb0925445e1e083daa22b1ca434a876ca2271a1405a8470a22319bc1c58752a21f1c5c429510d8fba1fea885c3cd0cd21c4c26384e5100e2004838880d0ba213e4884c60907ca17fa883cf0f09ea369287fc5ff0c0a190434c8ffd21fe08aa882c6090a461ce2881c1e304114406404886ea1ff077c2f350fd8e0e132c2929040a18715b486150fb8d2a1ca420c84270bfd43e61278632a1ef093c11550f581fa3f12879c5710b6543c61e787e500c143be29284f8a1db19ec38c8760a1d7025424b50e9904e215a820c3cd2081439e04880bea1cb1e1442c50e3829a04a2870c7070c1a1cea86fc2650701437612d863095ab0e441c04a4d907e269c34287550ea20e141c48667153a293456a80b504ca081c15650db84ae0daa3c7c78f0f86085286cc26b2019435e8658540a1ab433457490d38d361dca868ce69036237227d2c6691f4941062aa9041105d433e103833aa19b160c57450cb9fa21d62864c66f0eb1431e2b785bc909f15a4235481d903a1e1442750c582421eb43c150c38d021d82860c4af0862124a85fc5d1217b13944048834a17719b43a850658876419285cc705216f19b42ac90b1216b3f443a850b38876158c2a450b189961564857c42b0a7942b62b08548a1571a6c3b750658aca152282dc72b0b121dc2823ccd9036232fa822c2510421410627287ff103d3ffe07e81289fcb15e47ebc4cf0a913e961e685d09f33170c2f285e90dca1c74128865b051208227cac2590c61125632784949ee73c8c39b8f5e9ee30ef41fe4f6d8c1a1ce2439c5250e7120be215882e90d300bc83248638e964102430c56f1f312176129837090b71d347ca40958092025242ad0912089213e3a1904690470134411484d8e963db21bdc74906f5212e3a68f70908b095c82d483f8e863dca41bc6851fad20c63a48ffe905f1d147f2482b81c23e922fbc5c10bed17462df85d0821f00c408745f38b8217ca0fac03303e907de01981f683e700cc0f943d1806a0f421e7c035079d0f4e01a83d2814b00bc05240a7805e029a050c02f0141028e01780a2815300bc054412180860482089c0310225085e0228216842b011410a4115806204521eac03507a907e601981f88433011410c4111806204421f4c04707d10fae02383ea87cf011c1f345f58b8217d2401c869100520a6434882e8dc321cc370482790e620da406c8731019003e422800e8fc721143f147c1908a1f023dcc8450f711e76422879c8ffb211441f47e9908a1ff23f0c8550fc11e9e42a87a68fbb21543f447d78fba1f5a3e5c7dd0f95202641588088fe720ac3f9463f909a18fa40cc84d1095201642e885a8fa721743e947ff90ba20123f5c85d10611f663ec88268fcb1f643f247df8fb220623e8c7d90ffd1f3e3ec87ea8f8720a43e147bb90521eea3cac8630f291ef643187de8f0321843c0479790c21ef2370c84f0dc10bd63e882f48f2b1f3c17a40618f2e01823c7c79500c11e363c780608f071e34030400f8f06003a854c3cd0cd21c4c229809d055a07a42ea4ff38d1617047f947518e861d423acc7430eb11d5e3a187569eef1d0c7bb45418e8a150229ec7450a7914fe3a2853e8a871d142a145d38b7e174a2eac5bf0ba93f560258fd4a0f71d2483d50798b8a41e284cc4b12131423633b908ca0271a1480950858cee42121b7c74d06dd402e3a4900aa0431d2481050438b0e410a812c69d20493f160258fc49fbf01347ef45f9849617e27fec5c31ff93f3e01c8fce85db012c1764fed8e8e3fb27e4c74b1f913f1e3a68fc69f7b09247de4fbf849e3efa7d7c0e31f5d08ae026822a845b0134116422f809a08ba118c04d04610ff602783fc8ee31d243b8476f8e921dba3b9c7490ee51db63a4876c8eeb1d243ba4f698e923da2105c03b041515363a5854c8a971d2c2a543838e9a0e0a2a8c74b0aa115263a585488a9f1d2c2a747658e8e1d920f3c5c903cd0f162e383c48c0f1714303412b809604aa096c04b025904c60258130825f012c09740bf809202fa05bc037016d046e01c811a8253012c09445e78b86179a2f5c5c30bd518162e286048c07171430146018b8a)) (q (ReplayFast.packedGroup 6 0x1f7c2954fa987e6011c67c83310a1234041a6804519c23f3c19b83330e3a3374676892519ea25346858bc7849e408a4a6c7370b9e2532492c3bd07bd0fce0238cf906621424680851109de011467083f30836105c20a8f9f1a1633d466e85cf1196138426e8cab1a0a062c2dd48cb800e014c02b852b07a61f8c40a4331808a33840238cf91f7e342c5e38d01066201ec03e8415025a33d407a8cab09c224b439b837319d90cc65e38d01008e33e40228ce11f7e342c098834d005203d465585e30e3a0f7c67a84e1125a249439b85cf19da0cc466e45e3869a0114670837119da1cdc49688cb09c20c5467a8cdd0bc60f7a5e3c04719f2053c2fe434d808e33e41a68937829e14242fec4190a6d145621d8498869b145466c814b008a33840238cf9178e2f141a689370bfa48ac0944937808a33840238cf9178e2f148778029004e03fc117850f00fa0ff21a6c51519b2052c0228ce1008e33e45e38bc5069e0d341a38fcb0a1e04aa3ddc2b705dd14560228ce1008e33e45e38bc5126e143c3dd8515068e0eac6764515808e33e45e28937178e011467085fd245604c4287c50f0a2a1c0249bc04519c224dc1a683ab235233b249bc24b049a339c1da8cec8f7734040228ce1008e33e45e38bc51ee233d43dd8f9f1f7e33742f58d0b0b9e249449b852512991eee3dd834f068e3f2c09547bb80f601e41fe8fa907860d3c3dd52959f8a1eec0944fcf82923f3a949c1df04114a46182826f201943de30390f70bfd4a3e2f682550bc94a3633e83d70bd94a2e34282aca46b1c1c91a528981c203a4237528781b2439a942c6bf0d6a196a941c4350ac215327fcc6ff1ff14a0632c826f04e22132925c3cd249549fe12d815706e944f612982108da742c42ac913c8da31b4c32086d0a4fb19dc25e86c8a4f740d432d5279829604aa93bcfd10a8549d63a890e50e7149ce1fd916724ce14843038fd5049e009c11552719c460ea4718526f87ca127c249526d829a04ba413c82710c949ae43688190d4d3fe62a884411ff149a62678516a4cf0fec3978516a4cb19fc15552638af23f2291bc66b06be07c491b52618c161a2c7fa525f84a20b9a92ec57921591f3605082d785ae1e643e6525ba4661ce292cc73921d217ca92bc73b24ab2014424525385fe40327fac6651fe9494630f868d0d91493e88b83db077a145a926d0711041492e2e8844d24931fcc41a52478afa1db2922c2550421490e21083e2a4830bdc380523f83be08aa815c4af205548f6379833aa477081c33f82a6908f20a442352398c2248de2e992330e7548d630885d0a46720a442c523185fa045c19e522f8c16174286fc26521bd3d962f88f64a27319fc89c4123804e008409191a2a45b0c540f94fb39f660ff2915c10101fe1c02914c4310d3e4562913c69905814896013802301b2052c05f8223025147860a791e0a44713840768112a4431904327846e88eb11d4323846ca43f0bec180836aa43b0c141378380a43710041dd811123f20f3a90cc5f1042d485e00180a286e30534126834706e13ec61ef83db0cfa3ec290ac02f019e1e0a909c0cb005e010c0768792a423192432c8470a41f109c31785ed0c624836339862ea41716842cf86cea4131c742f6449b89c20eec1e74495892a126a6dac047008636d2903c6950ee948161e787e58fca1e82901c07d233945e603c9178a40347e408851ff84ae0bba895c72d0ee115a62b4912aa12f1a6c84b51fd8c82193c23851598d0a45628fdc13910d147e63f287aa9ecf1a947b34feb8cc23faa8fbc07d05dd47d6330871107121d4a8f9c7310d3208a430051f18c8e196415351ef8d06116638d876886b31164232865a86a30d643798350a3db096c8b251eb886211c28dfc0d7237d47a6139820a8207040c38051e781da04428f2c5dd0419478e2ef8632a3c3142409551df86960d1438051dd8bf618c23ddc34d0e011e7e3dd879ea3b71edc3cd80a0a3b345ec08851d78bbe0f7a8eac0ef0221474e0fb91d1842e473e3cb87b2a39b19fc32d828f0bcd472e1de83daa3931bf43778356a38f09441064feb9fd61d428e2c253041540a601e9028a387177c1f151c18e9a264c3a6874714c21d343a389b5870e26d28dfc089016d46f621891bb8ade444a8dcc80310b146de3928ac4a36b1b8442b51b3a0da1742254c15306560dd2251c4a300ba12a28d8c153068146be26f8110a35b01d40398374a357132c2638b5aa35305341b951a78cde1c3c3a951a5a34a2a3438b8b70a34b1c243858a6ea347428428d51a18ade11aa8cfc089017d467603d83729ee310547b8519b83aa07ca8ccc2950415465e5e683171801264e1c5838913251f6e3a682ff0fb54656132837ea3270bfc8bb5191829604ba8c7c697044e181a3d7c10f0f4a1eba8c6c6970cb5462e3e9831ca3130e0c1838130a30f0bfc1aa518584d6453281dc26b20761bcc1c151838e0a1d528c0c69b22d1432638790c8a2ff0bfc1be517d8cd2454a8bdc79d0f5145e603982eea2ef09ac1c151758856114a8a4c2ff229145ce82f80a4a2e319b43ab516f81fa04aa8a4c26b229243628b6c265072a40328b5c651070545a6396876ea2cf1a5c39783fb0bfd45962138632a2c707c438a85d2a2c31c3c3aa515f8e5a40ea8aec72310a5456e38e8700a2b3098432d51578992) (ReplayFast.packedGroup 6 0x3849c0420d84aa083299ec42526b111661ce845887270e4c99e51e584aa4792978c25325e14e360a492fea3c709548f152ed88424bb28f7c72b23dd466e11a919aa46b197c91a492d8cf624b2960c643258149463399250a31f1cc48c7519984a24662859c57b216520c634788309057095c415519f81ae467a91fc249247d0cc60208330924b105449252078e52481a556c71d15593ef601d8fbca71702640b85357835e06cc67542fd85fa4d5a9c4cff7207a058c1c05159a2b2116c154503f8ae624b2811c1412045218e05a85c3086a218c239865b02ca05a41eb903ea70f0e7c3b342678e3a081c41b928d04ce098c01682fd022e0d029c2c7310c0d412e12b904aa7070f7401280b6a703094414a82f0a6ff0944104537d884a1b1412c8632a6f7103c06a8782a6f3108c29b53778d021da29bac07d00ee0a548cc8023016d4dce104914304154dc603e807705ce1a4c178536f8476173c0fac1d503e94db634882ee8fcb017c02d80a90fca0f429b5c6910d9a4da63238498a6cf1a7c24b51c38842470a106c5df041946be0778141235d4d9633c86cc879f051c39b8530800f00d43f08791000e0f3a9b1c0db21cd4d8618a8114a64f1e64993535f803e0f6a9aec03d01c6118403f801f07b94cae071932a9f2309647c8535b8132025c32d53598d8a3e529abc2fb00594d56015820aa6a71a4421886770cb505b6426816d00594d46336842b0ab2113282cc14b20b14d3e395907aa2471d34891534d87120d7c84490e521c111662b98458a69736fc7da934982ce058c7f853478cee10c484c9345a3ba4d0e06d8094a253156c894533b85a244447f486aa858f4cec1ed42bf858e194415f5341954628047b58b1a919719ec465533fa2da1a0c3758768a67b3f1c38d86490ed14cee9088fb088db11b4238867d12494ce617f90d8a45f197c91753378cee0964362902908d54cd634685fe9cdb07c473651e7826a479a97cc51102550f9e1f392f8a667409c40a852ea6630f6c98383bf09254cbe1de8fb0a65b19cc2f3532b88c202da082c08f07f9040e0828102a6531124993c0810186028a992c28f0cb54c8e0ea8214a643108c03f531f883201fa98ec34706e54c6e041931981461e8498bc7d109494c5622180a2a627110c1ed42af884a19fc35c8632854b0a9432482aea623056c1b9530f88420f7a986c209066e0832985c15b084e14da984c23306e9456e17b915aa60f0ef420a83daa5f7033c22380a28fbb020c05145898e56162497143e78ff61fe43ee879925f6100c1f3530584b601fa981c24d06d54c06915812aa5ff03d409552fd84b60dd297dc00b01450046008801900fd4be620184a4a5ef112c05152f5877e0f72979c62b04c245e2978c32504190cce12d862e864f046c19383330e01023e34b8600811b0234047865aa5df141497352ed8bbe0f728ebc42123ad4a4e12492928f2700c43c952eb806205042078792a5d30eec2f883e8a5cf053c8b75173806e037c03f44a788120324223808122e6129a972c47b090a196a971c69b0ee9467e34f919ea5c31c143a951ef8b1245521cdc39b23dd41868308b94a5bf19cc83f52dd8912123c32d51dd85660ae432d479f81de138c90d40a7814e1e7c8cd428780f201ec8ee427f84fe18dc14351e38842478a2eec5dd06854b6e0ea878f808a1e3a96cc02b004e0f7c03d811aa5af00ac10652d581de4b4e0a084df2047408c08852d18a1a040409552cf81fa3f52966c22d004602fa965c23503aa07da964c25b04a6179a7c8c0e91f214b1e01a840b204d3eee7dd8355045d4b169628c0b076a305a962c3b107663022960c65525814b0e025804d23914b0615692a905554afe34186e7073e4af62b8876896bb183c5ae52bb888e033c05452b98846124a95bc313027e043a95ac31723354ace3618628a563035c8cf52af807600dc15652ad81964aae04180a0a553170c2e491c6a3630db48d88372a0af075482b52a78f1a1e9408a52a580f601f41ba52a396be182c5b2434d89e20d32542ca810c1a2a12950c5c30b8a096c317807b06e93f362e185c91f994a7e0a686ef0df6147423e851aa53b3124620cc410e6e308a94dc5c30b92095410650bf8cd20f3485f5299986613846204bef97d613845f752978b86171c1ef51a9883a0f724a6c0391299303e61083b518212fc65f88c1d076a303a89cc15b00fe095c12982a8a21b08b41ab4fcd84a608327d4cbf918460ed46094bc785ba1b2a4a6c0f701163fc2496c39f11971c643b448c382d2059401645e38e3a44e22edc41b178d0cc60218331197d0fce7e6852a869b103c1f3910d09490cde33f85e486630114670804719f20d34198834719da0fcc38e89371a02176c20d84151a160cdc67a45db8e3a0114670804719f2249467a8bc71a160cde39b894d125a3374270833719550fce0238cf907e624dc68043f39f9e32ac0228ce106620d1c676834d008e33e42ed84e119ea10541f945db808a3384461831519ba0d0c2ee8d0b0e6e24b21f9cfcf19560d340238cf9077a176c4924331869a011c67c83310a1234041f98fa91956232c67a83bd124a1c742edc5db0bc6342a465cfa91956011c67c83310a123404277804519c213848d488c31196172c1a18cdd062a0dc467651a989c213bc002805300ae0c2408990238f56))) (q (q (ReplayFast.packedGroup 6 0x1dec3be8a42a81314945c3540784ae0b9a6bec17b065e0a92668cd7d03923342a02ce6109be3972a01cccf1aee072471f4f05843e137c2718f04a8030bfc8b653ff99a635fc0e48e60996b4ffc6d481b719694ffe0d981af19e14d5e9ab93fe9a8b351426e8d48a7ff38dc6ba81c919994d5e9ab8da3036e32ca9fec56f016a06929fdcdcf1c6e06fc6ba4ca79a1a34bc0e48ca6a7f30e3c88d4ed79dda3ba426e8ed6a7e304a403990e6a7d71cb49f4c58325c54f6e03a807306e54f2630786a8a5034f245754ff99bc63b1429d8ec2975f12bc24c4ba984d60dfa5d2d2811ff20e025cdcbaf173618345d244698c222ea222dc45b08d2196a92ac713079a49549e0c4c927814f3e41093cba0e21fc485452398cbe48e29e0c42b0a853b067618ec109be34fa423c65f0c22211c91a4ef38aaa3bca423c8470d514c5e370882ca4ab49342ea51b7877e196a8d2c64121f3193c2354f85877e0f8278cc25706e53c5e340902a9de71c4c32f861109920f3421585d1249a150a736c4dd1d8135360d280e12135306e33e85e51f0a179a60cd3c127b60f6a570c3bf07b529ee33e85430852196a528d31700c128ee5a3835f14cd28de53e835f1725287639285250e791c8678b898e87f34fa4576407b8e4201ec3bc8a1c80f71c8403d8265201a1bac9ec8683257901ee3908a51143a0e4c51b933904d60db41bf8ae915da4fa41fc816b00f50fe63148a3b27d629ec2d781731e32137c6a6407b872628dc99c88e921b21bac9bb826b06fe0c1c37f86f305e64a4434c8ae102ce0fe403d85ff0c0e14cc87c4ae195da4fa41b691a5158e30642d785a118360b148df81a515b3055408d4a7ba7d616a478f4a3b8c2240da1fcc04f07f200b251bd2910726083c17489dd147a263c51882d1070e39b2428c07d0a6d1c86528839727e20e54390872d10a2160c8aa48518e420bfc4c682e9147e28ec2c192071ed218a451b86510c1e0e0c7798177037238aa390c39106da27c41358aeb13562b9c56c87090b7e1844390859d0b2a16042be93cf236e0e0c91b93cb05e6214453d472193560b44903915515c21c843959254a7ef3ef416082c927eb09449e353f38c162eb29f8c3970efd4fbe32f860b24c2211c8b153ed8d3e0b02875c6510caa196487553a3829e04aa913c229244d306e3158c1b0a6d46ae12c82f09e2f0b4451e4f0ba74615226cfcf171b3e13dc78550378c1e2e6260dc077206d087e78a8d4b09c23c1a03dc6990c0e17fc28e821f0c6601ec0944c19a3561c94292873d183630648da4a51a7c629429f5ceff074e38e29f4c35f14a54f9e2648542a37346e439c53e581d20bc29f1c39727c315c446553df8a063f54290528f87b64a3c31885e4a7bb14dc0a7815b06a14f6e9e0807d084208242f34a5194a228769ec8a1d04ca446c9cb837f15d60db44f890150b3a16542c093cea7b3290c9e9d33915dd28763bf8a1d202a27c4765d2530ca23da250ec77f0b3a16542c08a1d267209ac9db8aeb06da4f3c1bf4a1d931a0ba451f8a1d0a4a3b2c1d38e2494a30e5452850e98e461a2c30785f521d21cea528ca5127a627c29ebc57d10cd4f4e3bf858327a54f563328282a7a71dfc9e8c72d25c54f1622483e694a31dfc9e68aeb0e1209ac9e2859d0b2a16041c8836d279e0e0c183813114a121464288858a79f0bb4528ca51158a0d7c2928d9f036238ca9e2cae71356481c8aa872107222b84345860f278a4f2a9e6c69d0b063da2428c745099221429e5c73b27930d7c5284ffd84ca19fc903869d22aa1b8c9e482c11f3e3ff42f38f790bd94f2633f82930bce17b42108f94a4ab1a2c57589ab158a1c2430786650a4a1aa492a8738a78f036c17853c5a4aa3fd29e1d2811ff20e0a7c2c2011f094f062f6928f04114dde2b69376872715c41c953bf84b6106c31953bd8cf21b3a91ec6e324794eee17b81fd27694ee60a6812aa76f09ac7e353b584d2088c0f353b38cce1c342e953b18aca11029d7c6790ade12f405a883708e207f47fb444189aa230c2a5854d09ae110401653ad844e079a26ac4d5087e15229d5c435016a1a1423953a784ca0be441b81fd274d4ea601d806f007201b41b98338a74f099480988370d0a0944177803b00c64e249a551b1a3620cea9d2c1fd03cd4e8e37d865aa7430be46df4f97897e3e5a9cfd39f0dfe15229cfc54d0a921ba426a833b03fa230a9cec6910af612629cdc67904ca0a9a5b7c7070e1a2dba418c67510621b8c3b15169a2d2194492953998d26098416e867905820d0c153539784ca494a9cac2610cf2196a8dec4af237949762b28ffa949f19e421d8a4e899f133c92e539385fe0e028e3c6852516471c15550d78856156486b5257a4ae1aa29c8c7cb10e1418e260906296bb18445ae51478e9a451a1f3c0cf07cd4cbe20a932e814f08d4053432782a60c9a91bc715246d47362e191cca1471d3485150a5809e4292133c39904cd44a63879128a677198499d412380da048a909c1372425483e12d920ea0831c4c82043cf88260f3a9b0c13f26c14d7620e935ca0b3012c82c533f873e4cfa974c40d25d1456e2e1915aa56b08d495a538f827a044224dc4050935488e09d9222a43308ec90c522d847e48b286fc39121bd44b62cc912c903b155c40e50e18e4643829c0c41f0a6d40fe33e903ea6b3) (ReplayFast.packedGroup 6 0x16fc21585550cc641c43f8863f1f4a1a8c2264c818ae21dfa63ec0b52226484423a82a90866475a628c10909cd28761d58e26925b19ac83887c911960a0c1e3809d08e9232e33585d090e70e6405a921120211f569248802821b01ec4ff810d0fa9200e2aa91748fab2c8c3be8b1c83d71c240f5475f8d3e10ec2bd844104d23c2a302c7310c091d763848a1c8eb70f3491a474784520d4a0fdd209078e07ea28ec73104520d5a274c57b0a9911668f993bf1ed50f663408458863b0ebc1da8e40858f1a7c24941fb8e12179c19f8609021213a20f5c72510e50436a1989ff0d421dfc3a3870900f6242c4838909121a24b44db82d103f60e143ad875d0ebe1f54531835f06162c6418e851d021a3b0c174862b18a207ac8f18f1f23e6183c58d41eb8d42242448689b705a23b0c3158c5107b20f5c17485c30bce3e4412c8f9520521a6405982c6821b1a8495291ad20624b247e08d4106ea043408581d1029a056c7138d931dce149429384e102423b543d88803204e186c0f58eef0bbe39c2401c0d301963b842308c828a3b2bdc28e8ec305d23634128935926fe0bc4647802b00ee03a41ed8f11088e3c1a28ec90d254a46b481892c91f8235041ba814d02b63b9c29284e1161a3b543999307222e147218ec9ff00f61c2449689b70faa298c0fd838506be0c2c58c86a10efe1d7c3ae875b05a2243448494330e8e31f440188cb0c560c74128935926fe3e5c1788023004e11c40e9811b086a05c40ce431d8e1226dc1858b190cca1a842f3831d04b202cc1784c518bda17949ac8f9108e9232e38489b714c60e141858b190cca1a84465831d18a2478c763860f163647cc5004c5188ea3af42d58e6c863b179c2f684210639232e0c981811d8216549418ff9162d200e3509433125a27fc03d89b705a207ec3ea8a6306be1c241c2830b163231f42e1877f0ebe1d743ad8665121a1d1c95291ad20624b247e0837503a205340ad8c51013a067418e82090056008c01381e102e210d4267880308e22c347d984df0b323b6c6c884f71dd10c762e18709251a179c2f68609119621243e988050e821cec26f86dd063931466878c8109be3142687c1811a7e137c6918d0f034e346a69fcd911c4a069c6f24c7d80f627fc3bf875f0eba1d6c3a38af70aaa2c5c63e8d3f05d218ac6c6929304a20824178802b004e0c0403b928f02360f6c3988f6b043e24dc1ab4c8d991a11146454d8d8bce17b412c93071ed63de269fcd3f031205f47e78e1d1bc6069c6c64d3f9a7e3b0427185951d7a1354a154c7d95ee155458b85c3121a4a948d6903125923f041ba81d1029a056c77982090056008c18083db251e02dc398819d18fa1c042a3844b1dae38840d98d8e98fb31f426e8c809de7179c2f690dd260e17bc9a048cb8d5a1aa424f8689058d1f564ff86a10efe0e740fd44e9a37213a20fdc9ff00f624b44db86a10efe1c240fd8a6306be0e1ca1a830b8cca07c430892390ba61b743ea41fb93fe01ec49689b705a250cc350877f0e364ddc57b81fb0e1215c44658b19079a3bcc91a8b17106a42cc7c18809098a44fc58641fb8e364ddc57b82f7121a242435085530aaa232c3b48b1716321924185868b0af62c6c9a08a01088247cc20d93ad03f618ca496c9ff0d421dfc1cf892c90071c242678b0d098e1c94292873d10b2200c27483c7205524b64ff86a10efe1a0c03d892d162e158c3b486e9216524b603d89ff0d421dfca1e8571125a2c64a1d8ef38cbe1324384842b079a3bcc91a815d106a1fcc404845309d6027408481a2a87b1554a1dd1bd15ed433e17b8aad0bc6456c86792c90e623de29e9d3d308e150e68df819ca86f18ac78c5435a7c22c62a19c07b13fe2a8aa18c93709294a2e109835d06a535162b780b51a8a4a2a9d2c2fb274950be34a87290c0150b634d8baea857107c1ed54298aca3e0a9e0c55527814ff61cc86850ade02d441b92af0342068c10381fd0b62045c8dd847508663fdc782c06907bd35161cc81d102324ff210fcf051a8a087aa13c72927d14a2e342865123fa4a2c95782031f2d50967338cd70392360a9d2c2632749508e323865905592ebe2188baea2b30984550868504c2170c556820722b12a862e1867f155a46dc9ec49ff93fe01ec5505421844a079a550c779279a2a82a0fc03b006e0a92a0ec17101ee0692a0dc69d1ed1505605980af017d454690491510bcd27fe03d89fea2b72ab42f1915b078245424ffc77913fd502e25d83dea7b32ab42f1915188420f6a59ec6630cbe2cf2423c4af23d5209601481708cbb1c748a8430b879a211a03dd40b00f61dec3be8bb50cba0b2c16e86c30d8e5054a0b8a8f02ba274c1c3835f04d61c243a6816302ce05ac7b08b950992506c5a485552782207c4128789076e073c9ec818515de47cc5d685c10e460c2c29185250b6a15fc5c3541b92f225d47f89352a8333c442238c8ea827191c3664fab8cee3eaa9e9c4290a85197603d877b0efa502c32e8b9502d6505a32ec07b0efa1deca059415151e505c9e989d30cba1a4c135897912ea1d340b181671fe2196c1608aef0446401232ec65d0ce62e8c0f8941302ba505e8c98aeea7a70e549e9541580f61dec3be839127b1504e33b867316922e8c92ac55524a9504603c807305cd503e07080b6a81b05ec156540b80f6)) (q (ReplayFast.packedGroup 6 0x2c603d86610e1e07741a6835d06be02c40ff81fb10da4b843a89111070a154c10d857d099e42b494184d50dd21bfc37886fb09ae043421689931106221419d833d0882046497f81df06ad04362be90ad0dfe1314374810c83f720f410d857d099e42b494186e90dfe1bc437d84d703f610b4a0d920706a6084c25f89fc885b1d2438788db11ae29144cc8a95222221ac40281eb0c1218443078a99153619f460d85e50d2a43fc04b932e83f715f485686ff098a1ba42b084d5021b1a1421a8561275646ec43f803d09761c94292810d07be22fc10381fa83ff19840ff886d07464b820ffc0b1085a07fa29ec1df045907fe1af81ff0f8112fe345860f0e4617d20ffc1ff085b15f444341ffa7f2500452540b186be0d74330870f03fe02c430c886d10d620f440c8805097e15f4370842c897f07fc10dc583152e506c4fc40b18cc21c3c29e857d097e21b49708751070a154c2ad88ef11e22a4452a8441273e506c9d281fd0436508c8f880b105dd12fe3a49071097e1cb4a0d89f513aa1d6c4fd44bf952229143ad84be8a7b19843a4870f15e6296454b855b0e5a1d448ad886d161e41c43ad41ff8cc214f40ff886d27ae1f02370c68b0c1e1c8c2f98ff50e7207ac1f285230dc2267ca0d898291030e4492e47c18b0620643e092071592506c51147c18d16183c7fa89852836268229ed3d70a791b8639592688a7b198413287c110da206441e835f0a7a160c9fc920714ed14f613286610d16183c39185f50d52084c165853d0d3a0b0229ed3f913ad0d360ee807b0e1e14f41a691bd110215f426786e110d620143ae89ff240e2c22370c57d0e1e444437048818e1e26cc888886b100a1d744ff8b0715422c4243fc4cf11f623e4086434d8b061984387888110fe21ac402875d13fe219c903834c90ff4b84888887e910319843a4870f0d0a099490388a90ac210d426788811e160e1434e875310d620143ae89ff142d22a6903870f115221ac402875d13fe0d32454c2650cc24b848fa8385202a494c4728a4b1a8a4e9a1a6ca23069a2dd2443c16b2505220613290ad0dfe403229ec1dd00f622042c186610e1e14f430c886b100a221a29ec70f0a7a221e4ff842c9103160c330870f110e07fc43588050eba27fc560487f870a3b2c4d0887f110249720ffc70f0ea2156c0ff48878cc21c3c13287c110d620144ff88871152506c9038a0491532aac6a089e0910f1c3c33082650f8221ac40289ff10da41c43ad92072802221a445c67f0bd1221e4f58ad31ffa40523e0c70f25c21d441c2855b24a62aa446e88df24b9186638787512222156c4d7453d8cc21c3c42c87850ea247d42a9855b11de2bcc4788a5508824e9410990e915ea08944fa434d8e5645520ffd2e122220e14443888b24ba26e20eec07b03fe110c647834d0a7a160c1b283630e1e155c26486610ea221ac3ff8a4710ca206c402886d103220f43e488a90dc218642a181dd08591866168838b0c7a18e49ea933b1fea033c30c8a508dc32664a0d897c8a7b0d3403d870f0cc2155c3a8886b100a27fc2c1842da40e1f021a6cc8f03fe110c03d870f0cc2155c3a88865103621ac402886d107a132468d834d03ba10b42ba858f0b3a165429e863907523fac39b83ab1cb510b60ae8d3e869b1c3c33085570ea2219440d886b0ffe21b440c87c90992150c29f863d0c7210b42ba834d0d363da44d2838b05a24f5499d8ff5019e184430c8737094a1b8427249a592f626946a0c72922a9346e03d870f0cc2155c3a88865103621ac40284c90eba27fc68d815d0b0634fe4ed8c83240e27aa68dc53f0aea2b0634d8f69240e1dd43958ac09a1f47bc4bd4c8fa37a07fa46cc0ef021d22a646c941b1151291e018803509d51f0654d941b13f91b863fd87e107a107763a185c10d16183c39185f513fe1b840ee835f06c603cc10a87c105e90d36330875110d620144368819107a183c39185f31fd61a9c39c82d5069927fe30787230e7527ee8ad89fa897f1d2454c89df0b864f64556867f0d3a09848db41ff80f607fc523807b13fe4fac38786610aae12fc3a84c8385fe45ac7b449ff93fe01ea523c70f0cc2155c3a8886510364f049f584bf90d62014523835f0eba162455341ff83fe12fc5268c83279a1c3c33085570ea2219440d886d10322a444cc882f0aea481c54d868b0c1e3fd2641d3eb13bd29360ae9134897f1c3c33085570ea2219440d84c9278214fc2ba84bf27a22a4225fc391202a3b2c4f041ff8e1e19842ab875110ca206c435880503fe12fc3dd8c83279a1a745488a45105e0d7c2ba875d149a2a52641c9ff13e92a862c0920693ff1c3c33085570ea2219440d8863838a20ba3ddc15d06dd12fe38786610aae1d44432881b09924f0429f8575097e506c54885e7872a405225fc9f504ca0e5492989e083ff1c3c33085570ea2219440d886d20e21d241cc81ff0d3a098455084bf02ba4e849e68a910eb62a6225fc4c9278214fc2ba901528362a420ffc70f0cc2155c3a8886d20e21d240ff815d274227d43ad89fb0e3a19fc86789de83ff1c3c33085570ea2219440d93c127f227d2086c4350e9615bc34280b52756444c2cc84bf097642b422084d507be1ba437f826303fe218c15485e703ce09643dd407b80f627fc0868b208d470c049da44e9887613a2331c3cd0e26) (ReplayFast.packedGroup 6 0x27644fe8a6306be3e0c3ae8b0c93fb20142b2816b2326498c1fc875d158d276638788db14b221ac2b2899515ee27647c18b0c93b320143ff852503d62764894499582d609ac47742c38162263c34982670aca1dec03d870f0cf2420c13082dd096e0b0c3668a230c1228dc2ad866d0ea221b443590710fa620147d281eb132a27f451d835f0e761b7418d81e9054e0aa41ca818124c62c324fec26105861d2c1cc915924ba2c624cac3850712497415389951475263e133856501621dec03d870f148a280445e88bb131e05ac92e911124c60e444358a1f13fa29e6402875c94ef1594539c16b09d129668888f771375236e1c2838b136e227c46d4a4584ce02c43bd8a01117a22ec0ff4a3b94c6234446a81fe946f2bdc48d891f03fd288e349867705ba31f436649ef8e7213742e849e18c3e47ca431c5c122b9214e3068b408f831ffc38787430b7e3e941e688530e6a1392133c0b10ef61f041338b1715a215bc33b8a292672464c0c0884684cf1f0443182668eab1bdc37d935284cf02c43bd890d12122c84264807b0aae19dc25e870f0e9e15bc1338a6307120d7c3aa886b13de1ffc402875d161a46f41d08efb254a15bc33b84bd0d2215fc43f927f108a1b32133c0b10ef62c84264807b0aae19dc25e870f04ce26dc888886b0ffe2a8c17b856f121a19dc25e86910862211c81583c709ca13ac291852502122c342bf84930b6a24947db81d1031a1c748b983670679099e2b7890d1212155c05a826724222c649fe89ef2239218e43187c091bb1ccc851486380f6155c0588677097a1dec387886305fe278446e875513de464c8bf84bd0cee1c3c2ab875513de36fc43687c90ade263c1c1866f04ba09c4908809d031a02cc14180bf075a28166eb81c119a527f64ee835f148123768de88dc93c3218c2b784c900f6155c0588677097a110c350870f06120e4499c89e10eaa3cb443587ff13de23bc6fa865904e2484423580b3078e02fc27284eb19de103c0a080ef019212b408789f98f4e1fea4f7c865103621ac3ff856f0992155c387815d0a8625f4214857508e211ac0ba83c70b6a148c27249e190c60e4499c82ff00f602c43bd837d071615bc842874d0cee12f40b1816713c2228c7f89353108e40ac13780b3005a0ef487549e1872215bc84284bd04ca02d48dd90df275e11d42198f0490c702c42b790850e9a132403d85570cee12f43bd870f10c60db41fc8c1d13c21d5477d8865103627bc4fc869304d60e0c32d88ed207927e6058877b13e527be0ae818127a527862b79085097a0e2446e88d5237640f48b6486381621dec1c893b713e51f06058877b00f6271c3e0886313c22bdc59c8a3b13de464c50449ef94ce0e24387875510e21e2417f8865103627bc4dd84c902ba150c4be84290aea06e425b8691093228241db91bf267209ac8a4817713f127be6df815d13dd278643187c100f602c43bd89c70e1e19b43a8886b10e21e244f08b1714fa0e244fe9193145127f617f916d139220145c98a370eba2dec5148693267209ac8a4818102ee27e41db81b9036215fc78e8eed1b8627ee0a6902e93f30b2c1d682c118de4a4c13c8e1293c301ec058877b138e01ec387866d13c21d42431c7c101621dec4318af7072227d699c8a0893df19e4264891f1236150c21486912695218e3e0807b01621dec4e3870f0cda1d44432881b10c62c5c1c893391451276630489d893d701d431747c181621dec558807b01621dec4e387c1110627ac56847c180f602c43bd89c70f822b4455889eb80f61c3c3aa89e190ca206c43149d9878e0f3458c867322851f0603d80b10ef6271c387838507161f044db8b1715ee19e4215866d14021d4416e826110da48ec83887f121522c62441c38914a51f0603d80b10ef6220c03d839105f202c43bd89c70e1e19b43a8886510360df40ae93c10f81271e2ad8557167126e6238940b08e526ce2099332935f12bc2da49a58d2e17fa4cac207163123e620888f893132874761497d8aae455a47dc55727cd23e6067931890c7218c9e048ef85f22b52472c6e90a9d23761c4838b132d236e451925c915315dc58648879396182c4e644e7827e139a441c3890716299c9fc89ba90ff16d40cf852318a102c603d874f01621dfa3e0c38507120e2c53e911b13911b860dd8d028c33013402786068bcf196415441fb8d164f22058c0b103f6086e9f58ae483f702c40fd821a885b21ac3aa421ba7d62a720fdc0b100f6086c9eb842d0c32179c432881b10d6201437091ef0f82155c26481fb06be29cc4f6857710fe464a0fdc4c90d3a20143ae89ed03f6464c2ba887f82ba14fa3e0ca7916ee1eee1af875c8dc3179c43588050dc20d7c4ec46e18eba162450c46198bce219440d82f9226a0e4486c815d144a155c264853f0aea3b2c4f645e78e1e44443aa8557138d10b61c2838b085a4edc4c4442d87120e2c4ca41fb9ed22b0a058c07b016207ea1a6c565208507ee0fd93eb153d086e8b686f327d107ee9eb81fa83ff0e5492e41fb83f64fac56641fb8cc21c3c2ab84c90ea221b4432881903f607fc2c1881b240e4fac3a489a915be27bc930869d04d645544ed8ad70dde057453d41ff8e1e19842ab875110ca206c2c193eb155e4f040ae89db13dd07ee2c194010bce27ba0eec7bb278104369e081ad105d)))) (q (q (q (ReplayFast.packedGroup 6 0x155427547af81da04d43d750b18dce1b949a947d5879a1f548b14a3b8dd24192343d00f0d2e1c7437486e30afe499c1fd8533231e28ea0b6d26502d905be2bb90b082db1c6c5b88bb5164205b45c9816f168e2934951416f96e21c6c5da8b2102da2e4c2ab877f12e225b41c887470ade3cdc1c589d082db2c84374912516e21dbc5a3871b176a2c845d8897112da1c7437486e70dca1b8c628886d20e23e94304860b175610ec34b85ff07ee15ec2a8816f02da09bc32d93f90d0d4bfe2ad8fa520da1d62978c56f1e6d4b6e2c38b0e8edf1dbc38e926516c54a2e435880510da20f439187030dd61b8c2fa928b0e7534fe38186e91a7d28ee30385ff21ee088431947478d0a28ea196d339065a1d1a964c41b04aa18ca939c69724e54a8e9e08fd19fa231423a3c6eb0dc61d1a6a2c6bb0cb528ee6a28a3aa51f19443ba528d8ade02d4342915a8edf1c743b78a3124eb01ec37190aa8edf1dbc93a807b22bd4a0e33b8ac28edf1c7456d86e30d3a01ec3b750658af6419293dc57b215949d693a871d15922c6293ac71d15b5209e39186610c1e49d225fc661097e209c3a8526981b202fa86fc07b21553fe686f8ff896bb2d7495152658dc64fa25cfc60f0c162e7a13ac27508a544ae417924d22c52bf634d849295372bf458d858322562a6a931c07b20b5498620c83fca4b70394178524981fa48ee0488170a47315fc9c65235884a4c12919cd09035e3722904c35f0e161cea1f7c3ef09292bf603d8afc9dab1c2433085571daa07aa82bc23520ad47de06d936d268547ae7758d4309c23b628f1c307070540f60a080ef2079444e7d283cd0fa9430e03d90c2952f148c270911288d710c4258846a9097212c2b58a96a3a715dc85b51bb8b76062c2d9484389621a44421503384d640ca8dcd3b320da4472845c677211546de0768792a36b10ac31f5017846a405a72dc5c31cb52b0e3a68ac29f571d2c7d5517d896e4e72091c06502452a563398a94a2c71c4c8be4c518e1e31427d2c7131f492cf63308b3c96df1c4c5b7511f8cd6458a418c77710613b6e3bc8eda83c7078c978484b8ad60e5c0b583810dd6447c425518b80664b6a8bac6090c1a17fc5d350a98c1a42a4870516ba466438276dc57d0ac645ac3b08edb0dc6193c923516b8afa190432392470de2152259ac5570ab62cd28aec683270d276639489d8a2b712f4238847523fa10cc987927ca2b319dc36493370d9d454e2588492a2a3095419c4f95897a15bc7ca85b3219e41728a2c57d21592a06307860d150119ee1ce867aa2871de489fc57121d919ee2b8876489a319ec26851318c3e17a288fc6470ed1446e3bd934ea227113424f85ba935f15fc4d7445182ba1142290c72f0a41442633a877d0ecf15c43b350a9a46642a2882d06d0ea143fe16e9364a1f30ef41ee4bc78cf21a4c5e350e98d22125a54ac68d1529402634890088ecb1c6c3b250df83a2159421d857b0d2212dc6f284930bfa16ca867c677097a109c20f90f924f942ce8df940f087a12627fcc4b71ff142a638386690ba542162bf85b2a083098434982dd058140f656581129ff315947fc501783aa474a290c3fb0a413ff60aa819c9ff315ec2dc4fe38b6e4de42dc4fb785120a5c32d4fb381ee2b627cac56f097a16e243fc57f2289114643f81a1093e114221bc0af086e11c27b7c67d1fee3dbc0164f7984ca49927b7c3d708d5159e34085670ecd3c7613282e69db73b6c3b04eed80363bb2785c0ff02613c1633c86ca9de71c241e68ebc93d701dc4f54eef8cc21d42776c06502353ba612b8fc09dcf16fc898911c9dc3462c4354451813a114276dc6e90a913b5e91581309dab447c42c4ec39f3e0b02760c26124753af6308925b246939b630785f2932b1c2426389949cb717143148c48934b1cc44d24e41824e00b2712c71b073a1d8a6f2cf8302f23dfa6c8c6510555363e33985e49b1b19e41544d4184460d4a69fd167220a499a68dc6790555203e3928525098e203c40284f9221207aa647c19f034a022c0b84c7d84960baa628c55b217530767998f3b0e6e3c0260dc0dd21cd13b633484ec96ef10742494b758a9206142a8454f8cb2153a588c03b00720d02587c43b0aa113b61ae83cd0e121fac3ff91531f4a07a439b8339021213b2584c3fb0e5e1a5c87b4b07a79e4f0257ac38315e71bcc3ba4ae5a4860f8c20e86c895bf1a4425886cc95af19947f14ad38e6241e2564c39126712b0e349901695833ccc79484e11ab12abe34993949557092c1734aa1a68e423252cc677007a00dc52c4a9f80ee47da54ec6810ae60e5c3b34a9782d63dba54ac61f0d9929ee0b5913494f319dc25891ea94b312c4218846e948b12c4218911294770e6417c8265269620dc0fe9388946f040c9ad817094470e5c99c430b86be0c2a4fec2f702320da419e49d98d2a17fa4cac725236a07aa4c7c41f07c5134601e803b0bd90c2e1c3830a8403170c89182f909a2451c8a8816704024282133c0d9012902c6264904080f701ec058877b164229dc13348db80c600b2161c60903d501ee13380b10ef601ec3878565131e1a4c16188db0cee10d42679085132a27644db8a63161a44441af8a7910d527663a5816b04d649ea4cac5650e962654486875e91b701ec058877b04ce0b0c4c7870f11b6296443588050aca) (ReplayFast.packedGroup 6 0x136c773863b02c20d742708523012e4ecc0f481eb05ea2b1c43f8ae285eb13e438d86eb05ea2e0450f851d04524e343bf8d3c85eb1a2437486e30d0e10c42bf84af12c6257c51c84930932146c35183f5017a3902141cb83174e1a1c57441618ede03cc9d981d902da4e541ae80330cce0c2437586e3008a084c10b87bf0f2e1ed43c1919b07160b3c14186ad06a62ba2007c0970ede199c079870310da41c42e883c9276600cc0b6886b100a07ac432881b0e8613e4184872313de1ce426d8ee703b2158431c868b12ca2e0c2678b910a8605840af800f05e91586381876f02da21ac40280f310da41c4333872313de174439c85290a460f2c0f58819107a13e437486e30be60f942b086a71a7e2e0a2b0c16d0e4603cc436883d0bea21ac40287030ede41c487093952766462c06a8feb25162ba204bc76f0cce03cc381886d20e217441e593b310d6201440c883d0c2e13e40b68b45012e2d04391868b1fe61ce435486a7046a14a406a918a89f303cc3b785610c2e05b427c85810ede158407986e90d3250a4599469983d621643c285f7a74e3e022c0c5610e8613e4079816d0ede0c2438186e90dc6271c88e886d10d62194838883d100a206c7d293b303d6025c59c8b331682132439190e110c61ce49ca81d90a4615fc28b83e50be617dc31c82150a861efc0af87948ac313e4079876f0e361bac5a48fa5105a206c2b08581172a4f040ae8ad5164516063748fb50e362c8a2b0c71b02da1dbc07984f916923e94838885f03d62e1c32c8561164a2e522b0c64909f2194438e871b0ede03cc5a4807b15ca3e94416881b079a1b9c37293c1105e070c5918eaf19ea09ac9a144f9896213e42b083c72162196434c456189f242c432c86510cee03cc0b6876f0e361c0c25e84cf0ac211c42c0807b170e422c0f5828d10be274c83888ca8b03133c079816d0ede1c0c37486670ba241c442f81eb224a2c3227cd0b10cb2194433b80f302da1dbc38d870309f22e544a286670f8217443f5907110d6217c88e81eb0aa601ec5bd84bd0b0211c484580b3266e14d40e88b1e8f8342c432c8677078e12f48d044f989f215d49ce44f9896242c432c867701e61dbc38184f90cce1f049d744f98962132485886590ca219dc079816d0e361b9c372807b24fa1b3c55082590afe2e1c292872503d6215c40684f907ca125c15991f68f8321b4838932f0ba11a6633b884e8c2f4eac7d2454f96464ebc58b43358e8e44444e440f38ede153c381816d066a1a643e08097061203cc30491670c2b474c5aa40f38ab2185c30a860909923144894886b0ffe291c079916712751f0630b860d0c2a0c245a0896112ba2da4079c3cd099215543338c51254621b443590710fe21ffc3e0935110064c1427280f3019e050485346998ede05b4306869914762e3a34cc6991476153c04b83350c1205b43b7916722522dea34cc6e920ca2d6a2c0c07b24f9153e2c0876f02da1844304871d0dc61a645b6807b0d2e45d4300854f124a3ef452682e90e423b642e78e748a9f1dbc0b683350c222db42a78b91275e219440d86e7163a4e849b68fe6949b47cc57446998b02182438e86e30cee1a3483c84bd0bfe49f4366824b124a01ec2b7847501c202d417391f3157d16063b7816d0c1a2da43088ba70c1201ec421454f82da1dbc30686e90a9e449454d454f82da1dbc30886e30c12153c2ff868d0d3228f22a7c16d0ede1844374854f224a2c722a7c71d124a10d433b84b1109d0cd6371871b0ede05b43088bb30c1218345d690790d1a2dcc374807b24fa153c5a483350d921b443238581101e2932592c5651fc929368b38499170e15d429287252215203e06d82b5155516062a985551f022e522a7c76f0e3605b430884b717650cd633c807b0d91025e19a809715ed0cd693a8af1012f1c6c37180971692437c59640978dd2025c9328553165e153c4e340978ede025c5979207223a219440d857514f62c9c526853f09961624592409782da1dbc3718a7b012e1a549038575223a21ac432880f103644d40ae897d0b022cc204bd14d0cb244d419a891b123e025c0b193b500590cd6375826f25220cd4a108a08a76b1a5c38e86e90dc60fdc1e292430bfd44a62929128a75f155c88e5129879a31448809128a4b3183492c53ad8eb64eae8368c50a74f154c88e539f8d22124a9cec71d12594e5630b823f27650a0e06a80cf05054e1e9c385ab0b5a39a29c3cf570b5e3952997c3c7234145f61fa84929f6b15942a7c16b0a9e23ba69fc57f0a2d2c1e2bf8d3e947f10ec8be492d88621a4425e8677092615bc492902a84eb18f413a48818a420fec88c918f024e40120b6d32f12da25c4590816d11022e4a0b6d32f164225c44b68b710ede28fc333816d0e06155c4968759070a0e2c4e8867904ca4e843a3815d168e10ac583492da65e2c8451f8b710aae132403d896f12d61dbc333816d0d421c0c373886d10d6219483887f10ffe206c3488fb513a20e2c4968b4708560f3497f9163260a113422984e50482050420880cf20dd24b699786e702da28fc5b886911f6a274425b876f0e061b94421908d26a61824165825d0ade24b27dac67927423ed49b6c15d085223ea9a7c6070c5d4d1e0b58550a65f05b437190c78ef642aa58fc4bd218d28fe38d8a3f230a2c7a982c4c9079a)) (q (ReplayFast.packedGroup 6 0x301c32f495f92be18344b6485390a62d1a603c6090c86192c60986ca9733182432f864b0c8617145cc86cb17ce1824321865f0c962e645e2c6cb0b862cc25ccc8eb1a7e2e642e2865f0c12190c32586c90caa170c5e28c2d0712217c8a68a9b17b318345904bc595aa300c2e78c33083a4a5a5ccc65f0c12190c3258d3f0d92095c2e185c50b922e647208c370be2301c1a3822d056a2f640e38bc49c83170c4a9895101d2095c37786fd0dea1714373841720a2412c94f90a49a7f170c6098b309a7b170c4a989510c96194c37e864326962c62609c5c517cf01ec5d6cb690c1a2dc257fd349070123ae2e185c517462eb43068bb49187203c1a948878caa190c15482dd05c6210241cd3f317451da62e485c71185174688285d08cbf23ac2e18aff00f62d8c5f388eb15fe1dfc95f807b110e1da41ae85c50cbe1c1c41c8b690d161c8c92b4be791d62bfc5d8c07b16e12c9e2e185c50c522c9c47547698b8617143148768963f170c2e2807700ea18b2586c07b16e51da6475876915ff396c443c5c5163d20e616889c28ed323ac57f8887161a15c403d864311d6221c57f8b0d0dce1da42e185c5073a20e2598c07b16c5230e4619034965b05e41c04b278b8a312458fcb1b0c22182c5d54b1b8b86171458d4b0d8b8617143bf8c4918062c3461985cf163740dc5d04b0da52e107403b807d18760bc43528c1295ff221c95f877f143e2934961803901ea3fc432a864315fe02b40c482ac95ff4afc3bf8c2307562fe2526c6ef0dfa0d5250fc6fd0dce0cfc2e185c51892300c6118bcf062a217a443c6ef0dfa170c443834306a5221e01d92c30dfa170c2e486e7110e0cf457f82512332082c95f8a1f01ea2c3484f81730efe2932586c0db161a0bba50fc6ef0caa1bf432185c50b92287a586c6ef0dfa0ad41a94aff8dfa1b9c443833d0caa170c32185c915fe082c583c2ab030e27ba57fc6fd0dde09241a949efa58a2fa45f383af17c9221e47585c30b8a27bc56a83991892304c168888695ab170c2e48293154309441054a4d985a308c1d88bf894770e4419d48eb932a170c2e2862911d5287e7dd91c893df0e743bf48eb8b862e742e288eb174d265603d8b6c92cb194c2e186430b8e107423883e092bb00249c7493b8aee1b4a475c21b0c1a3122459c69707f64e12431c313062a3a1a27cc42509f1217e5468a830c1a2a1a42bc0e5280d213e211904e9093384c713827918dd20ee33792e0907329bc5b489c316da4fbc5b148298c824da2413c2d11165203621093308f833b843ac479586560daa3c7c66d0e0a183c93590ba8f0b15646828dc5035e39923b7c705104d1d96348804f009210c4816473b8e463db238ec1f106be39fa38dc6950e52186236dc06500d214da23cc6910c8e11e4364469988324ae2343ce670be2393a31ac6350d321a1a356c6f327bd1a660b589ed232628f2343c635163918ee2b284e88c6b18d42ba92e308761bc49a346358aea1a6c3b9861780f62bfa303d1dd0129180627884f51b9117de23f84770cb517d607a913a8be7013c98f45d381c203a49084581829a45ba10dc21b176115862ac90ba8a9f02fc87391328a8f1bc42a3876c8a53089c9c24527873a1d9227dc4c9221d115606d82ee889f115431a844e89f317142e1862e89cf3144836916289b719843a943e58cd21c341e5c5590eb10f2612a820a866b0c141378382865b003c1a0833d04a644ba17acdab035e33ca169c279176d0a0e007803b00720cfa11ec00f2462045c8e28f8a83d7181c964860083b31dec810416d8862454a0b0cced1b4a06bc71d411f83aa47448cd40f3808a415a007d265001d025e99c8abe801f003c58291851429003e38d800f02da025c2928b870a52149c291876f09f22ecc32f897312ee03cc38186e90dc615fc9338517175a0f94391868b0be620e441d883d1052212442f875b0ba61aa435390e1047e03545284097801e1c6c51d8b9509923d843b784f91766197c4b980f302da16fc3818aef012e2e1c392857703d626547798ebd10be215c5a483c7079641c441e8819101a15bc21884af237a40ac2e984fb216a11d44e9864103b2047c1f281ed092e50547b58bad0d163fcc35482d30f1d025e38d84f9001e2ecc0b6876f0e0615fc3438bad0e461a2c92c8ef31d7a0f945a483c70ade10c4257902b0c82124a007c76f001e4ebc844911d070a1c6c3818097138e25144a183350a9d025e374876f0bee003e27c80f302da21ac40281eb001e0a0c0b681610db6003c04b80f310d620140f58865103613e411e84db0dd249ec17a832d0c72150c0ae887f15c628e48c98b1a865b2e045638a1f065a2c3217ac3c916f508f60b681610db6003c04b80f310d620140f587ff10da206483884f90ede1c0c26d84e705ea199c35486a701aa4ecc11e85d1079600cc30b8a5089cf14a4273874089b71ba42a9855707923e045bd43c9899e2e3c3438ad085eb258449d868711d5058600780970ede199c079870310da41c42e883cb276600cc0b6886b100a07ac40c861713de1ce439d8529272a0bd40b08feb0d4e035425283c90ff624ec3c843c9894a1fec43f89610f210bd60b6886b100a03cc00781eb09f22e0c5838ba682c313e443690710f9220643b7866701e61c0c2e883cb001e05b443588050e761ce4294874313de) (ReplayFast.packedGroup 6 0x1bd62e185c504b623aa237c46f0dea0e1442f828306ba19ac62446f585a600dc42f865f0c961bf42e186430b921b9c615838907161bd41a091990d961b3460885b107662fda37ac64b0ca61bf43218a6311aa4d2c4cb446f8506096c169835d0b86171423783850c5e13e4213866b031a06642de466b8b86171403d884088df0a0c169885f0cbe096c1ae864b0dfa170c32185c50b921b9c95084f9068207a48cc86cf00f62d8c5b48a3b16e10b4e37a85c90b860a0c169866b06ce11bc10581e906ba217c2e28d3d153628ec59046f585a62c8a237c28305a619ac1b3885f0b86171444386f50952227c31784f908422c8c329864308de170c2e2891b17fa2ef46138c29088e26ec13c8c0b12a34acc616491b871626da44fcbbf180230ac13e89b68deb0a0c169866b10be194c37d86fd0b86190c2e285c70dce0d0437a889f00f616842d5859508e22dd45ad83e1161a2cbc2ac920f1885227e2e286e7113e483c624489f8b86171420f833318911bd644f86f491d71084317489f8b86171c94b83e10ade259237ac38505060d742e185c50dea01ec586884196c62da45b888eb21111bd6169866b05060d9c42f86f509f2312237ac6530c8611bc61d8bc118661b0442041078dde1bec37e86f50dce041c15a835a910f0b4c33586550c860e6415646c1a5322f3a335c28310be197c37786550dfa190c7e692a10cd60aa4443902f029a0d6a335c3a11646264c61542d392360a0c1ae85c30b8a0b4c518866b148628e4520838b13710b4e32a864305a600ec839889e85a7195437e86c105a6073c141885f0caa170c3218951071e4e8415681e9065e27bc9a44a3ba2d64eca4f7c95312f206942a991b892a30e54960491b8cbe1bbc37e91932122246c9a49083113d246e37786fd2122464c141865f0caa170c8a4914d02d64d2452c8fcd11a225d44a88943123607c484349b9a5c223ae87290e085a70b4c8c9933902fa05dc141885f0ca6170c32185c517ee2edc5e4825b0c5e1084213842517d611bc5f78bed1083111c59742d3908209cc14186550dfa27bc1c0816302ce236c1699407176e2fa413d8be485a7058c0b388db04e60a0c32f86fd0dce215c4dc88eb05a63e8a46dc5c90b8e01ac46d49ef8caa1bf44f78177070526e613989b893df0a0c1c8885f13dd210632a86fd10820e54360c6c1070527be9508bf69373501c93f88ea9083210414186fd0caa0e0442f865f0ca6190c0b581790d820ab495782d32692310c80d8979128a156448f48418dfa19541c0828310be190c5fb82d30ed30ab4360c8a3113e4d22169c5c30b8a00ec9a4806906650a0e51d8283108227bc961885f0cbe1bf42e186e70d820cfc1698037033206043b48bf113722b54547899714fa02d42ac8a6695ab170c42f884114760a0c4f78fa90dfa1b9c32f92c30d820cfc169818113722b541ca8b0780f62c1256ac5c30b8a272c4e689d313a22936391934c937309cc1d0919313ba290c7be886d20e2447c51842d3908228ec1418fa90caa190c15488c313720b4c1d58be4918701ec4e146c193de194c32a86430072065c0c9876917e20aa436089d31392156480c89ba8d832fc47d486530c8626e41698c1117721b042388c0d08922d244e38b2e85a70ed41698be2845b093c11642839476217c32f828311862fdc3618bf891872b541d88c210d86308a141c65f186e210496186ef0dfa1b9c52683a105060cfc0be81170326230c84f4a4d949a195437e838325861bbc37e934906a601ac5554a4d870a4b0c42f865f0caa170c8c9914d269229644ba88d112a2246c388866725fe24ca51dc8410cbe17142e48a3b149a092c11682dd160e2e645d0c17723252e6637e86e70742062419f4b078cbe28ec52685c50b92092c11682dd1082217c32a86fd0dce0cec9298b2313262b5661586c3185928ee32f8ad51476293256ac6ef0dfa0d4c2ce86530b62197c475864b0b86176c2494a4d8dfa1bbc1a94a3b8c96170c32185c50d9e1b2c212824f0c5d26e66048bfb04f22eea420c85f0cbe2104954929b1371210632f86ef0dfa170c2e48a3b04a2082c16e884094771bf43738a3b067a217c32a85c30c8617245268b07079129366108c11075e30aa51dc85f0cbe170c2e48ad507320f244dccc0f12bf2fdc475c64b0c861b2c2d886cc840700ec32a86430556080c071807e90bf182432f88eb10be190c3258bc491d72e6442f85c3174218244758b31253923ae2e1885f0cbe18245cc8a4d0dde1bf40a788eb12be4144170884092bf170c325864308462cc436448eb8b86197c16f8a3090bf197c2e28c0710be23ac16f8a3891d7171442f8bab0cbe18245cc895f180e4b0c52688eb0c96190c60986c9143e31040748149264123ae2e2895f0c96194c37e85c30c861724128820b26962a6a42fcb99180e29342e2895f2586182432f864b0dfa190c373885f25522b54128833d0292418c5f386c890bf28ec2e288eb17321bf42e186e713720cec5fe838910bd26e651d88eb1732301c2e2895f2586197c32986fd0b86190c2e386e717b230dc1d0833f032e064c5d689b917fe1da44e34bd9973217144af92c30caa1bf49a4838294772e6430692c30dfa1b9c0f48bd9147617144af864b0ca61bf42e1864310be07c49a589d0986f1bbc37e82dd05c621064208352980f))) (q (q (ReplayFast.packedGroup 6 0x204c0208cbb007e318406b80890546224405b403f808a362c3b1821d2836010465d82b51b2a36d4001805100aa00fc1d683a91b02368c06c815710f201fc7d384171132371c6dd80a50ed20b5a44cc417082a36ec2238db08f9b01146c5804119760ad43e68d9491231d8ca0d88130d0a22823b1c041197601146c582b51b2a1d8c3e6c3a51b511d8e3b18041197601146c582b51b2a0e641d683a91b02368c0ab93028ec701146c5889f1f3e361c0208cbb056a36543e6827904ee31846d48763031a35b40d58d808f9b1f3444f80451b16204c3208db51122224c45087750e5622647df860f1b8d1f360228d8b113e3e7c6c3804119760ad46ca88130c8e000c028805517aa2f4c3508aaf0cee46fc63082790f99227e0228d8b008232ec15a8d951026191c6da8bd517a617ec6e3889f155e19dc3398fbd237e361c6308279111a173c475cdb111b7105487c489f9b6a01146c585fb1b8e010465d82b51b2a27b4352885f890236ea420c3ad1b01204e0208cbb102603646c080db075a3652409c041197636d45ea8bd31026123c04a47698ed21a946ca4813808232ec0228d8b1b6a2f545e982bb25b91e5615a82ee8ed31a840228d8b008232ec22ac2b5049611523b1c277030236a237ac19d033e0a8c05b46c18cd2492a335c0ed2045197e3cc87a512ba028a32ad17b0fb9190e20190268ba3101c81345c984b640a22e3c40f094a204c29540378dde4fa401b44f986123f3a263c25b1f81102e09a91b6873b131c275436b8e1a199c2e8432b829645ba169c08101410aa6076813502410a9e022823b0f190a0e14c82e8840712bc8df419784fa466a0cac2390429045e1d383ab182d041e306860b043502ae3548fe909b500de01b810700f62afa01bc107022e2bbc32586550156065c4f982c911da170c56d80370dfa1b9c59382dd135a13e41c58c23180630b41d581f117f2294c5cc833f032a0e0a08bc0ab006e4afc10181171846190c37387610ec60eac0c88bf884070a0c05592bf09f2041c4d685c315b600dc6108c01074607c41018c2a8507041c2e28ae30b860a0c56d40ab820e171457185c315b600dc055828318420ea460840ab820e192c32a80ab058227ca08bc6c3022d0a0e3068aec84070e7452941978b8a1724125822e832b00e42e485c7012203dc0164117963e46aa055c5c50b92093c1174037806e041c9019296806f00dc69f80ab006e0b4c0ca81070c96190c3658f1902a61b042e185c5175a2d8a055c2d3032a041c325864302b6045c0ad864b0c8602aa08bcf190d9500de1698195020e192c3218c49006e056c055cf190b561b3201bc1070156467401b40ab85a6065412b8c11015630ac1d9895e815706541268c05008a095c6088253180208cc6188c3f081600d42e180ab022e2f342708b63138607c41678279207a2efc0c08be0822f0934602804504ae30441298c010466102c1958fcf0312064c0cb8bd717ee2efc621813b01a209e422588688157065461f8c4918621954321825704a60aa41c281950156064c5e640aba57e0d74270866b16e500de0ca8c31187e102c01a82d3020e17142e4822f180a011401b8273022e02ac101836b0f2a0c241948bcd1802050427090571266030403f4203832a041c0a98bcd09c22afa055c107032a045c32a8643255e02ac0a98bcd09c20a0c58240ab81560daa08bc10711d902ae3218655255e192c03f82e526ca080c15340378cbe065408386f502a61e541b58c2b007217242e1820b015601fc01b8978815700e40318283022e236c055889e8deb06542e485c30416197c61f8c4918620d745e684e10dea2dcc1c2866a8cbf0654624877d05a717242e182d304a6082c95f81950cbe1dfc624465f8b92170c169825304163f34194803b0b8a197c69e860b12c60a0c54d465f8b8617145d38b9d0c1a086a169c65f0c861b9c95e877f05a51bd661586fd0dce0d048cb8bcd09c229ba32fc2d30efe041c1ce836c8987095c9f242d3832a170c6248c331806173c58d8b9c806f0e1432a864307160b4c486891b006e0ab2169c6550dfa190c1c0817b0ed10a0e32a86fd15fd06562e2810704b6170c8ce862e820f065432f877d020e065432186e70ec215cc2e385c307c2190c0ca86e70ec64afc2e28e25072e30cc1418b6316e22da44e182d314dd0a0e2e28283079a2d1c4dd8b4114ce0b4e39192368507170c58c4107832a197c083877d0c861b9c3b181990ec1041e0ca92bf098613e4141865f0c861b9c16986c70ec61d847128185032e1bd4817814d00ca01b408394068deb182450f42d3832a197c30486430c960b4a27cc5c30b922a82261c609032a197c32586430efa1b2a237c39715350a0e03b85c50b8601d431781950cbe192c321828301d20b4e3be86c8850701dc2e285c300ea18bc32f864b0c86130c366419588de2c340ca885f1891065623782d30506197c2e185c50b92096c950862f09f21bd4213884123324acc0ca86c116e5065637e86e7032a3e842de484184b613e43258643161a1b3a237c2d30506217c32f884108dd221e1c48a6290830d742e185c51082096c950862f09f212a4034803712a2192c321866b0d9d210632586431082095c25b86cc9083054c32a86fd09520dd46158037121a05ec1c04037806e195437e894d0702246c05681171fe1) (ReplayFast.packedGroup 6 0x4c2204bcf802649725e6c01320c52f260099058978b004c9c442fd80260bf25e0c01320952efe0098f90977b004c89c4bbb8026451a5dcc01323452ede00990a09733004c8514b758026426a422c01310892c9e0099004963f004c7fb484d8026213258dc0131f592c460098fa690c3004c430402d802600b203fc01300fd2bfe2238c5e95ab325413c8e8a94db004c37c8307060a09948044a5987220cea37dc6fb0de21bdc3748ed68d5b411c0e381b51b09190e023864289f71d1427d465f8196197a31bc6ff0d5903ce01980f284eb18dc13a423d804e08f23a1c70d0e8525b632b896c914b033c4524a3b8e9a40ca08fc235023d28e63899304946319a488947d58cd21f5225fc705097d288e3349254802b04d400a4a1f81de4ada036c43d00d920ee1c5883a8baf0ad42eb4a1d846a4c8a4fec56d1e2d27ce00789fc93df003c86649b9801e448a19dc00f06750d060078340867b003c19e471f801e1c7a01fc043007d1b9e00791e48dcb1b9437386e90dc60c9a4bac67722b51d0e3a18ee692db19248754965a52e3ec24b1c72f24e51c2e3838ebc86171c2c185495f873235f2331c7450cc525761d48a1c8147004c213825920b90056076810e8007111c003879b0146000c005801492a34b4494a45dd801e17724a6c34721c5190e06986429293252473481cd19b125260dc81b51a11250e72183ab1e0124ce1ad835302024ee2494c44718c9248e6e281bb1a09244e0d48cb8921f19043238496921b138c0768135243524266378e53088e391a47ac14502861cf2475cc5b089236b2471c1b5036232ea470cedd1c9e0ed478648bb895e430424a919f23f922de417924d1f4922d6421908d04b219dc348843114f2038401b900115860b9a458c0fd27e122b6248848b0cb50cfe007833e8253053496891df025204bc289922a914f004c91a43d3877610041e948a5889209f40544783805e030c3c1489982aa4e02413c07700ea18c238ec0131f221b1431544598e0a1c4453642eb84fa029a04dd1f3175901c61d683a91c7501be0bc8177029603f4094832b250e024499c8f8302e101b613680bd013501ae349826b058100f6009804b20d500ee3878557219623ea00bc6210d91005601a8447081243c2009c013002a229a009c2eb0e3a005c1658013002a209c47088a6807306d40e38d72802f116445b8017002a01ac037801305de01b41ba803904360d7c764807b125100e600b8711002a47d44358805116a0d7c4ff94271161004e0098017802a2292009c01511760054037806d06ea22d403780710026172c00b862f0ef640e200bc01306be00ec01e877b20ed004e01d803d0026226400a88ac80270d7c03780710ef6446c00990390c5d004e01c8d4f007a3c240368013002e01c4471853707fa3c6c270812b220e248a45bc015116d21ee7698c8704fa39d2413c015104e21ea38ec0151175116622c877900f624ca22cc57108b20054036803b00de19ec8ae8375115a22d4452871d10f523a618b83151911239e2718e7091c719cc01d803d226123861ca941e91af3f4441748d18aae1c3c33690cb105d227e1e6855b226e41b47bd440b8086102a44cc6730bd10bae1c882ea9127010c862485583e246e2114d19305fe403c114873110a922463308756911b19b486b4889838606ec6c0487999aa06fc65742eb85d64ea242fce0b062e38ba3b1ce111cae173c7224015802a1d8c48447cd828635223b4c35f043d1d8e00a876322be235a3b1c01500f623d200ac763002a1da447040158ec61da43e6839711ce1d8c3e6801500f640ea00ac395070a1da434e816b002a21062c18772802b0574037806d0d3a09ac035801700e2238c264855722c2219440d91570a8615d42149155240e1cac00a83fd27da124c36382f0902721ac8d347cd8ec601ec1bd47698e5a0bfc99c806d002601bc1c8837506aa47bc095476380da01bc499896d11d2464c99c914914460e440b5897500f623441ba89430aae1ae61af8f208c5b43943a045d98e2642fa268c3cd1ef5116638c84d085d7003c17b8b1085af013402486590c9e0b22052c2570d8618cc9598459233900fe02280411b6a362c65d8813007e0294630862d05d619dc33e8fbd05ae361c6e385d71b2a09e4449888d0ed2173c6dd845f1b61175e06d8c7c85d7204c6da82eb0ce623ac2eb8dbb008a362c316881305d619cc7de8d87014a31842238889121e09e42e78d950d76371a2ebc0451b1618b440982eb0ce63ef46c380a518c236d420b86bf0d7243e46ca8dc71b6209e42e7888c85d7010465d8db510be02946308db505d6371c3b4891311321f32175c7630c5a0294630803f1026010465d80451b16093c2eb85d91b62361c223888904f2365406d82ea8f9b02946308db51226111c8e58db08ec718b40528c61008a362c6da8fbd05ae361c6e387691292244c2e7889921f236c2316c0a518c2204c0228d8b1b6a1a1433c867f05ae371c3168417113236ec3b489128c5b204c33f8685008232ec6da90f91b62217c6da80451b16204c33c867f05ae371c34280a518c21da4223891285af093c20d85fb0c5902960208cbb256200fe01f80a518c100fe01f82730f9a010465d80451b160ad46ca82791b0e4a4c19483a91b4502963e68041197601146c582b51b2a0634420403f8f9a)) (q (ReplayFast.packedGroup 6 0x2b6616889849397038c4e54ad5a1121c348d9498b85a2262a569c2cb213a0ecc1d78e3a949f013c20a807e948f09ec0544a07809a281a506c1b7035e371a503c2fd005a077c1a049fd836e06bc68b487d85a221f24e5c0112655174602385d0825b03f409646f79a62102c6c1446b8cee11aa28bc6f70dda109c20d8516937b11143cf456988120eec2b449a39c6e38a41d78e3e930f0a54a0749819d4a08dc764496b8476091c70b49699c3608e471c435986b202da4acd1f907a5255e0a785f292ab0ad44a5c24b0455237617f88dc8c6f0c1c31b462d8e0a0e241af862d25c1222643c8889034e06b465d48799296222443c494b998235840e48dd8928f04fc3c949419282251c65184451935251e22384491e8925067a08c9f08963d5249fc23f048639d249ccdc509c636ca001c409000521ee43d8c7915a924ae2c190d2924f0b444c049158b6e16cc453c15701ce229a29fc4cb0aee14fa488c2610b87170c33f865a871f0e3c99c47e18826091c39b93328003111420480cf094a1fec3fc87e10f32000497b4901828205140a38d2491eb0a2c14d92dc9197008405f48c78bbe4d5497645f983be17e402684210bbe3ef47db8b1f25e922ce9159278915f20149044889835222220f2c1e5045d225e08e908f034e06bc662488f9c8a112c63648819be2347418a8dde90ef036c03f48758bbe4912425c04d049e01fa405c8db16ee0f8a25cc7131f124f02259c4b9096601fa38bc7130e2e2a0a3facd6d035e331a3f6c6910a291f7617d820a8faf272c3eb89a322be261a3ebc07b13791f2e25b85ba8f8f355c18a8e888eef0f3485e91628e7315ec5eb47098c3e363a381c32904111b5e12b825305491a5633a868f0eee1b22338c02f019a409a332c0cf0fb91616069873d0e7223d48294569a5f6111c902454385a2281a29ec2f706751486128833a861b16fc18b830d262e1752237c9fd124a22ea216c5750e5a1dc403d842d0aea506c506444fa1324ac453c4433885615842ac9276885b15d434a8f688493092429e43d9811a02da110c2210c462b4a009d1671166093c11383fb0e621a5c30c88810a2e1484093814f164e004c24e43c5871e4e8413282f90cba19fc103940c873b1d148da40af88c202bc5ec439b88660f1218fc56f11690a1674e8e930be239aa13fc70f0aae0c848808eee83ff09fc0ff889707160a144a0892b0e1e155c190910121910a1653b890083ff21dc142894103fe2402142c27f005e0a1418f8915016a24ac2ab807b19450c7e5f5892a85e70e243ac42858ade24ac5f5891484ff24ac142896904fe225c8de828512d20e6c4a0827f112e00bc01989150faa252c1cf93e084ff0e6c4a0802f006600d403d839d04360b44332827f122a1f54401894b0fea3e4c3e582f284ff00bc01980350ada3fb48768385129609fc3e3831e873b01ec4b5802f006600d4347839d122a15b48618fed24fa422c8768703070a1824165894b11961f1c13f439d805e00cc3ea914312950e6e76d896a863f1c4c91742f3870a09fa07dc0fb15b10a1643a82f3127e0a144ac884b15350bce142895908de0a144ac82f3124e1554488807b1fd90bce54d828512b20e5c2278683124e0bcc1ec839b085a24441ce8669128d0bce1428959089e09941cb802f006a00c446382f3122202d42b9903f18ae325c96c91c685e70a144ac844f124e132438b8a4710161f5c400881b04ca0e5c0198031278205741c082f312ae0d7c18f444f850a25641cb802f006a223c22788c7124e132438b8a47100e41c43f88f7b128e1c649bb8911085619c4229444f911e0a144ac83d9122219c4493842d850a2564017803507b2244421584530fde1ffc190870912ad0e7617c914e864313245234285805e00d436b842d122219b41428be9127d0a16493843b085a244433686d70a862554348802f006600d4018870f115e1d64436886b20e21fc43e487ff0fa61754227845309d60e744a3849f0c7a1b7c49c82850642161444788c709264c1c556442d8a862554258842d127e1fb43378569111d1fb6493870f149e150c4aa8691006e10b449f8fab04ba1b5c01780330eb221b43e482850fda223a527c42d127e22bc493442d924e1b5c38785570992291c3ff842c8daf150c4aa8691006e1b5c49f8927149e223c5f5891120022a6a5f5c70f0aae132452388070fe200bc01a866d1005293e493870f0dae24fc2ab84c9148e1ffc4359140915f154c3a5854312aa21d42ad89110cee29e451f875f25611b5e36b854312aa00dc3f6ca4f1535150e3f68911124e314443587ff0fda24442a1893f006a00c4387855b09d6131483247ed953600dc3a687ed10da2fac45792292222223a3f6cbeb20e210c43308035006e00cc2ea89470cfa28ec45746d78716223a2a1ca9b0cc200bc01a85590856114c3f687f1103621b45f68561070a1b5c3888543118e057417c838104d622ba5f6c75317d71c3c4934be98ab210ac3ab8fef08a529561c48a54909f4ad418b87b90f52005209dc13b02823452009c013109d17ce00985f297cf004c9e14be580263fea440c01311011d1e00987469097004c4254be380263e525f0c01320112f660098f6e974b004c5d248dd80262372100c013040107fe00981fe97af004c9d84bd5802635325e9c0131f2d1d7e009875e8883) (ReplayFast.packedGroup 6 0x8bc0c0802b066e2ffca1585eb08162d745f843e78b06481c20c43a98b5604b607d8583025a053c09590d52836232ca18412d8b061a84096800b01f61a8427b82f10b5e160c53883a8877f35fc0e38cd287530ea46bd81bd1ba90ea661683a90d4a06f46ed43a9837a373219bc475242210c420f8965077a124a18eca0d0bd232f217ec00f0741022e04580b685170ea470f4099867a1f7419c400b813202d4005411785fa0cf2005c0990016148c2d585af0b2a1de408b81550bfa05ec29b842721f60efc24a8c3105162cf45ae807b0ef21a849f4919507ce1bcc9c69359067630a49fd8b010bce4a02145c0990d4216ac08b81550d3605ec1df853721f6107c21385af00161d2419b828b0dd636fc03d8c3f16020c743078a9a822f1654350812d013216ac1df87790b2a002c2918117167a1a6c03d8779240e4fa47b48b5d0de6449c19e864a822f1a6c08b464b96022af42f3c62d14910f9e61f831d97e20c7471543bf8b2a056c61585fd18621252145d359051a222c33f85c2822f1d243ba86e3066e263c33f91cc81331a8400580fb09ee026436d85af0b5616842ca828b02aa17f429b842721f60efc07b92e70236178c5ae83e70bce30845fb90150e921dd408b923d03fa3edc220938a8bcf055407b811b1856257ca0d8bf6877f16bc2d081a08517002c2d785a10349026634e82ef12d5002e005864b0dde16543ba400b801606042d080990d0a211a04cc5950d420264096d20718f902662ca92070b421654005839501320a4c3508bf7283604b414d874905161a7432d867f173e222c2d785ab16ba498461b83e681330e5400585950b56168404c8b9f240e1a6c34c8c4881330efc0058399072a179c27b843b013205c4013926526191cfea0d910c88172fe43b1840b09c6392c71086a51c8919fe20f8ae08bd306cc68344f780fa31e21dfc00b0b2a168420f911707b62b842a483951049002e00586a118fa1654903400b801602d400582a305220a7c14c85950b5e16ac2d087490732064c1df898f27d21dac394872d0cb62d7461585e9029e2fc427b45e98bfa43542f444f78b2a16bc2d585a109ee2764244887889ef2d7427b84890f3d17a653884f78f222fe427b87630e7e392a1dfc5950b5617a420f930707b60efc57e40fb80ee01cc29b400b8b5e1684005842718fd002e3bc80fb0e3e19fc2d08595001e16bc2d58273033a05547e785370bfa0ffc20f92a50bd20a4c5388bff1f861d8c1f3800b188230b43528c23088a010c8fd8c6681f71a8407d872918fa31ca63fcffd0a6d31f6213863118f301e429b4c7381f616842ca87290b5e16ac1cc819d02aa3f3c29b85fd083e0cdc5ae8c2907cd2d7603d8b5c81f716bc2d0874901f530ae0ad885190a24c4207dc39901f60672605c8971ad52fde54f91790a6d2e7e26a8824825b053c0964989875a2622538cc0b18521a945fb81b3034e379a3b1cc2b1ca513de3b18e4d173e39546bd84f714e131be12c887698db35fc0de8dd683cb092c0f24c65851a0a7432d4c2198423bfc1d98ec698c3191c89043e79cce31cc72b8e6307ce39424b5c6411b211e463c8896a8f3f376c66b81c31ccd1d06903869d28363b0a39fc4451ca21e7c6ed46d58e7e1b543a04c5f87520eac7144a81964e125a150c2a12649179e32385e694ff1a84540861114fd316e7628de30386338a61fd27107560e9c77c4bfda4e20eb45fe485f90be348469283111a4d2e5e5cb8c3f1aa20c547414c57862a3c42627c19d0532067a5cfcc4f1a512e5e61f8313062234da26dc66124d6136a234cb9f08d22e5a627ce31062a384226dc71109b530fe73d8d47062e3be2619c02318650f9e6c1844907cd2ffe5ff8c3e92d725ac68681391a492fc61d68bf098930ff457e4c43964e124a1f3c4f707cd31066e98e49037e35e2003c44b000d2ffe0688bfe987f2ffc06a80cd18d930ee0188033005e313a61bc1b90362371a412c025104930a661481a7035a371a614cd6f0366381a20cc495083230a2609cc13047e091c74c4c33804e05c2618d41b2561302e60581a7035a36ea616cd730d4a360a615ce270d4a398a205c40b17f10c76352831d18451bde0db8cac88173ee47e186f7081530a634d84398932125421c83fc981738040d98d6897f32fe46944bf79ac606b46ca4bef9b4606b46b24791827a2fba01acc0b17ee06dc6ca400b9af64e1c0df8dd4800f001c61480350f221e6c22592f7001643c2614c79b242d309e9ad802c97f3348c3528d308def127c37b86a517f1308e70e86a51c71308618e83b11da1305e0b3802c88173ee42058d7a982739f41208f1e98230134125807e90bf217c18983151c19303e0d88cb2981b45bc6f44c0b836232c2604c64904d209849b94c07819e030c67e4c0580624a9a3e6c9010f992fb60698bec92d704fc09e81351ae925a64b5896885a7327c1698cfc98074aec050808119e921de02488768023004405b4c019c5a3b4c1d88ec897ff2ffc06580d318fd2ffe63380cf1c452ff61d58ebe8abb14ec2ae4bfb9bba33640dd8d8497f3388c7158d730822102a5fbc1af036633925f8c3ab1d8d27f665389fd194a06cc6544bef828604dc6884bed818a33f24e5c41d13952fae6658d73039238a25f4c1d103a601fa055c6610e0a02aa5ebcec9075638b25bbc1bf1de9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc40178c5295771c8c571413f828e04fc6a94a49827e04e4689429185220a8c32d498b9316086a480c519009e2ee2413ccad08223d6a283cabb149113fe28384fe850f0a1c2fd88268f9b1f344808d2a9a5b010c6c44d2b9c6604fc0a18d2a98232a7c8bc8c109a530f5c9104d2780f629ba630d2bf18c1349612a82089457183c3088a2a9a47103c1f94d219aa60c547424c6184ca1a0c4b58c610cb52a16542821a95770d7c55d47bb8f76299a25ccb6d168a12e45ce4c4380f62d6a566c02b07f9292e5668a4a8e4f1c9c3928baa8867057421943f780f62852113c4b31885023e39889a5011e0fdc1134acd86be2b3268ec07b165d345e07d85b48efb19d43be87609a2b3d8c6af84e31e8d26563be8994867f0bdc19f4b9ba3fa11d47b890c088d311a45cd480b8c124b7a310cf8510150fc631083f09a231c3c3828b009a1b1e3c54d4d078f0e21bc8b84cfb84964f9267bcf331b5613cc79c4ce5a1121d4c33787d68157183c05543f187e22692671c26b1e39132e38284cb0865329634982dd27791f1e3e38efc934732944d141e784de0c140f34c7798ee111c7404cdf8c8e193c3644cd78cb22bd223cc47921d1334e6e881bf1aed32966528efd076a3b3a565c1c50396358250fc0311596287a665c23904863a82663c729018633620f0c1e10dcd251e12180c7128d0a1e20d8287109532f671a8d2d062a384a62ac253041123a662a88e918ed153e5d4854e822f27bc412811699770cbc1ba46278c4e189403f4aa183c22a82639cc7319992b8620e8ae0810f020c0438c4c996b11ec35f86b52689041658d81049967191c32786cc9943022495882230059322e6508c8a984719dc6114cb18842212a656c413081e3d4a653c2f7067932961d983b11d89328e022804119bd32860d581b1037235b264fc96b26c9327632486510d99043e0a0810e993737740e08cd898e707046e7428b98e60a2c7174c4981c231941ec43bf98920efa64cc3e307c201f496b4c97852a0262646cf5d1b8a13d47a54c8b9bb206f46c043558dda1be41aa4c85883a4bd263fc7110e1e29ba63ec00f248129ae387870d0e2229aa63cd0f71fbd31d6128937298e70e941d18e1c98db12c49a98a790ca20a349de4c6b8e96407a633c0e307b1317e66a81c71b01315e33c90069313191c32786ce892f1a442588497211925764ae89891c69313e0ad902e8dc3370c3708e0286b3038c1ac4c279866209407e8c26988331046364c49836206d465c4c41836206ac6b5449d82da46fc348849c987f03440658c84986f109c21186d08f3f107c3cf4497a68a125a618c049009e1252113c22700590dde183837717c130b60e68cd298573d2c7b28eb885cb2c9c24c42e185be0b8403f42e385c60b9403f4c298d22504c2494c23a3fa1b3256fc67715bd2fee2e79016911306d44444bdf892a14244894bdb989e50e2444c1ab198d06be9ff8bfb1b8606bc681487990f206f40e08cbe90f333240e38d708feb2c9c16346f7911221e43fa81b30ded28365ef8bf5038a2f6a489c913141a48ca536cdc5038e341237ec6fd14d9000e067800292671bfc499474787321d1a610ccb528051d7e2b2875e92c7004c4b147cd827a1f32444c15d11112b563338ad48c6f0bfc31b44b98aaa12e23c1c0410f0508f61c8823c9817160ca164c018e5a461a463c255118d07d611a81f482db1a440b6470384a61c0a54bc4df152d08061c882008f831c443e0478f8d161e3a3afc74b0ebd2f1632c8bc497ff37a40e28ef497bf06e40d58bde807300e465881b119952fee0d981b719712fe6023804119ed2fde20f933097af01c45eb4655819e19525f8cf571ece3bd25f5c65903ce2c9a59ecb3d1ea232842238f42973f4bd446d8f8e96eb317c76283ad1c6d24262d7819c8f231e444844b5d991a11242258f02967b2cf464c844519392cf6224844b1e7d2bf632086490581223e949910306a51e463c8888e9307260c06980d11dc5260e71480d51ca90b6e168898285b30b6c16c807e95a7034c0628cfa8133094404c4a719aaa352c1888d38946f11142248c6b0756322a04cc09904211f763ee8ddd1b0a06fc73447dd8fba069c0d68dc8941b06dc0d98cbe93b30ebc7924965819203546734923a1ce067218ec31d2849244e6c28e6903923362005c00b1255225e06680cf1dc900d601a8bea911710ac01d47dd9ae206cc704479f884611d23c8c449088a31aa17ac2f51c851d8e0d88d968e8331d473284491cb11ca606280cb18991bbe09a813f1b491a9621893668bd717ac77b4653831e4692325c6850555181e6e58d970d4a36f22f5cea10be23b7a2f4c2391d51179e1d88f208833248c702440b95a630021f3c3e71bba06f46c243e7835606c46b843a98916181a19bcef11a86138c76c422f97f608bc66481af1ae10bf674a8c571ab508be0d481a7197d04b660588971226423a005c5ab01f6002c0aa869b025a03dc0be85830bfa1254249809121ce10ec80a8170801716ac2d080fb0ef20ea42c1800b0d4213dc2d782f1066e0bf404890e728362e7c34d9207208649840b88493004e196411793ec85fb1a6c3a485150932425c20c86470ca61ca45ba82fd146d0cde00580fb0d42160c1d484f705e216bc973869b0e923da461583e721ce455480a826b27da1d04371872918fa) (ReplayFast.packedGroup 6 0x285c61990e7092a20a4116907e887314746528693152e10e429b8303060205545938499237e48ec0cd451d830a299221cc69301f629745108a971782147450d8438952f109c66f869894431a4c27b8a2094cb248452ec14f126e14dc9cf842719bd28863688c371a624c2c28e4a1b856a4f7250bc9211112232c9d14a1381f624dc9d188cb09291f763488498822f1bf408b800b13da162c80541178dfa162c2b284f7262243543ee8913142205fc0c28091022e0fe2508cf231c7606cc6d24a03a5462dc24f3cd890fb9278e61b8d3e93af19b43338b3a9383061437b44398d2210e24c2c6eb06a524865658c8a91e7003c8d8483f8ce6189c36446fd885a1bf43bd84b71b151bf62b886fd15dd1e3e593917d00591bf655f86fd085a15bc03d8ab111ae15d43e546fd8aca2b42355c38914c9089626982250fe9185e37e916c8bdf280c5108985113e275a22cc1fd067510b62b28571152e10b422c8b5900f646042b88565159d11662168a9708b215948c0858f107e01ec57d445993da10b42b28d61085a2a5c2b2856f0aa62aa44f3914b0b0640e42dd849f1a1a2c52216ca97085a11642f7807b230211622f7c5712302163ca0d8a1288b31164931845900f615c45758ac50aee14942c18f5e88b315c455e442d952e15bc2a986ab0b1e16942168459107e185c03d8af109de23cc5808cb70a522a6a22cca970d5610b48f789e2885b163c2b7855308b220fc3c7807b15e22be421685770bde248241fcecb030a320a22cc4590f1f01ec3c7445980f61162386c39113dd1166650870d16a211642bb8af88e1b1c147778865103605bc559445996a215dc0b790b70f0e1c3422c886f16be20fc1e289c08d572a5c355918113d925f61c48a5c8f1f2dac5a791d316511aae2b785532302416c355897d1522235c2ba8577222a16ec5858a9b093e1e3a4becaf115f215d42bb911512411aae508870f142e3bbc43688651032206c3558577154d1aae3308f7512fa18e40ae903b0b0642ac2dd87dd0de6127c9368dbf0d561a9c7b9898a942f160c81c90250b76127c46b857714361e3c50b4a11954a160c81c9025124215dc508492192422d4465b8b4c942342e45084af9960242e457c4a978aca2a5c58b8a970aca2b448a48a288a531a5c88c926707f614a42698b26952f320454b4a258722289254bca970ade15c45918af7160a2b6646b81c525452a5e2b78a972292282454b82ff22922b642b88d3314864a8c0ae8dbf05d21c840d68e2c9a672a5c8a485711486235c56c4a978ade2a5c5584bbb872a26ea54bc57115de2eec56c866d0aea10ac9518c5102ba06b443687dd1cbe1fc42fa8a971a652eee56c857111ae2bba56ccabf22922852512c00f05f226e45dd84c5086524ee5b98b2f14de2d544e18711071a24ea4bfcad91449150e2a1897e9b17160c2dd4d89a1ce244a6c3c3c517151b3e387870d16bd00de01b86ce8d6300dc3584267806e099a27fc03709fd0a4601b8290989300dc6244cb5806e32d2636c03718d9125e01b849698cb00dc6324c67806e319a635c03718d5315e01b8c5698fb00dc63e4377806e0dda613c037184d0d6601b83589b0700dc98043a9806e0ea2150c037054122ce01b88b291eb00dc47a45f9806e17e21ecc03707b1254601b8950825300dc094445b806e116a456c037115928ee01b8a3a9aff00dc9414d7d806e4d122fbc0370bed35ee01b91f697c300dc5f04ac3806e2b0a6bcc037268535de01b9228955f00dc5574d73806e4d4a4dcc0371371023601b808c820700dc0814d71806e4b726b7c03725c90c9e01b83269adb00dc942450f806e143a6b4c03724551f6e01b87da812b00dc04a4d65806e3f2a27ec03709f9196e01b865a8e0300dc3804d638cde19b44dd4d6180f62ad2480c12712010fae1dd83ea9abf1c143878b709ab7192432886c885cb1a6c1724d57839635d26aac69321fd10fe012802b087e2132691cb910aee2e0a163c43b058d2cae8c1916122e22caa67fcb870aee2e52668d20321b932de3828eef10d6201443688190cc21dbc25f878f03f627fc02282370942051c691431d8d1639b20dbd357063a1cdc67f8cd1036e06cc65b4cff99fe3972669d1f31535278e03d89e292c3011425f8960998f01ec5aa4cc199a606b40d98d66994301ec5524ae18a4a2cca565c1b91595222644481c5037207346604889911237640e08cd495432ed4a048b72895b1024256447988f212524cac04919411fd661887f4904f127c41349338ef226523bbc09d198d1bf633c86fc8e7f1bc4499456d88ae2b82144c28915410806007820088cf1cb439f430d8e2a0c32057c467015d11be2b6846e8e271c4c3bb44ad888e033c97d905f0959354e22284ac9aa303a42118bc09a9b0b045004b35888a2ca459a8b4294c3095c36393e4936b14440974993932626d45304d4b8ade46fa6a4c4dd20d11c0e14f87029a8f0a5492f4d45849e0d5a69fc68f1a6134f69288d308937488c8fc849a9a73262487446cf89161a4424193450d9d332e12483508d631ac46a249819996260264dcc9b036a06ac6644d379a6e06f40d88dce9a6f35d40d58d6491cb23943b04d318da2483436745c58b8a1d2c21d918c9a571ccc1ab4d1384761742629cd5d1e420c5474d4bb98c9242022f4c2470bd108b62fd822c95c7)) (q (ReplayFast.packedGroup 6 0x4120f0c3371b2e032c0a6846d1de2137c0188c150b3604a4772840f091237a48d780ef25aa1e8c3d284ef0f2e49e40978027068e3a8402281e10f260a9c11a8ef70dce39d20f0cea1182a016c22b896515fa123450e8219115a39d40f085ea819711b477884df1d92032c8d78de90a02045418981771da5122619b8d970afe0caa065c5011d92032c643846d1de2137c3d587df079e3bdc3d487b9066e365c0a580df0912144c2128bc9109608cc12a8ea11cea011418a92cb258e466c2e58ed904e611849c1451389120cdc6cb814b1d92032c643846d1de2137c3d587df079e3bdc3d487e90062148c60a8ee50b66103c29584ef065649e40978de90052144c1989027130224fc2ee834f1ac9144e2368ef1091a063476f8ed3094a011c4de8a1f08863b64976893e89133b240658c8701be0cdc6cb814b08da3bc426f87ab0fbe0f3c77b87d90f521ee43d187970212148c02e852b09de0cac6f484891dca16cc4b2848d1dbe49e4097818d137a009c6538ed9041a32c473a8a1d1d41122606f83371b2e052c2368ef1084a166c5e4884b1dea0954750855d1cea110c50d81c319cd032e2368ef109be1eac3ef83cf0fb21ea43dc879d0912144c02e80cb018614ac7168ce70b36120477a84f11dbd144e77b842508da3bc404e83371b2e0514716814b0b36039c5e4851310963bd412a8de91d4214ec73a855d2556157c18a92cb089609f456a4513884a052c0738bc9109609547508e75062a466c0bb887a89131eac3ef87a90f3a148c2368ef1066e365c77285bd081e11240a5852b0cca13bc606446d828a38b42c8817917fd0cde28083371bd211b42c88b7688db144c19b8ef109123bac2368d431dca103c6f48187190e225c0418449263111b677883371bd214f426f846d1dd514f619b8de901e2144c77284891dd616cc207902309ea3b7c24681bb19cd122619b8de908db165c5bb4337866e05cc6a1433788da3bc42898ee5066e339c2e3813501da14f2236c33719ce16440e48ef4866f171c2898ee502ea321c0b988971a8604d407683371dbe100c20a81791de1105622484a513f2044219bc17509120cdc76c84150a2605e423693068b8f0cdc76c851302e6350c0bc8ef109be3bac2cb841f0b8e05d4943869f266210c423688ba8b8f05e40b98d431de2137c77585971dea07246734337878e05cc2e391eb0b460cda2e3c1731a8604d42898ee50dca05d4643889700023bc42c885a31dea171c775453d8a7a1c068ec93288dcb111c29ec175190d144e2cd8ef50a2607242408ce68a27166c77a85ad1dd6169c7788edf080a144c6a181bf02e637a2289c4f309be19aa286cc15028a38b40a881730a26365c07a85f51f8a3f3c63e850d17fd08161ef82050a79144e0a28e2d02e637a40df857f1de9140671681458ec605140dc8ef4828b0514775870109de143428985111dbe06ac6f48a2f1a8600c43728405008e012c0a181cf182a14041f984df1de2163421686fd0da206140928c7d25fa102a372c0d3018a3b942418ce68a031b942808c15029a04a44a6800f1d4208ec97e8ef6945f30542fa8c7d1f9d1c06280812b029a1b960e78bd68a0303f45174145835606e46f492ef1de9050e60a8145028604dc09e8eeb1d92365c6a185f501ea4e341a583450dca14043804a2f835637a2516ca2d16ae156c5c44a2d8ab24132515c3d90ce64e0a510d2b108f62abc8df45c789e6171a50dd1bf04e6075450d922d1a85286e8df819304e63b4c188919a85a7301c1698c071805045e08b8d9e906f032c0618cd48fc3051c3f043d7872a4a441eb4685860e058c6df43d786de02d41ca8265238e2f147ee883720260944342874d1aee058c0b383d7005a1ad469443d7978a45e4177811b01ca4a240cd83d7182d285e0bb9014942701a49af49e78aee161249dcc771d0524761c1817724a524663368a6b0eb122a625b908490b703846a3452b89be14aa001c4e10005216636382e8903b109c03f825b22a11f2e6b48fd48f771bf42db47538dfa16d2140c66f094e4e44140470b80963d22055c68b0155023e4d2804f011d161659985830d363da4553451d885a16d226dc60f09b5116617d8458894f19bc3a9445f878e1c2a22bc965019e4ac464344398872041c5198611146910e65178a2b14590d5e25786490ade211c81580b3124a25b20d4c45f08ae196a08bc4f509e63c3201bc1172302045c01b842d0b16167c2b7856501f60d5c0d491490a390d5e07d83571426279a1abd14911522c5a0d4ce6913ce4b9c9d18e09119606a46844037822e1a841ab856f0aca10e42ba858d0f96280417f803707120e2c6af84a70b0a2e1485b8b468b0b24ec46b881d1232247459988590e4a14947a785851cbd129e5ad8b7b17262ce453e89c92252361a01bc5650aea15bc2a987bb0e9a16342b786a104e619e41ca8dbf10b641fc01b8f2f0306470c6798c95094e3ca23ddcd5f165621ac4028a290f762e143698b468f771eec1c88f331276235c570493b96aa42e459747bb8e9e24ec46b87bb16651f2e21c8117229215942ba856f0a3b2c1458b88d715ed10e63e58357822e162c2cf843922920bfc27b80fb0d22284c54b853702b60d5c8b682e686af26243688691273e34f469885db0e620d5a21cc5650ade167c2c58117087203ec3488a9727ba) (ReplayFast.packedGroup 6 0x8248ae80a7232a2412053c00919b200540c3818f1a0a32ac0268ce1009632fc043884f19ba019c00e820922ba02d41c488cd1182156c46240878012336400a818719560e140748ced00ca018c00e806700d209cc62a801119ba3fb418b838b1199005600a8eed189a002466c8015031634140538cf5089605cc664808701d233b40268ce106120cbc1758cdc814f002466c801502e633240438c4d01d233b40268ce1003e01a40688309065e33741ed827d0886029a068ceed002b31341c280e919da013c67c804d19c2012c65f8065003a32ac0798cdd01a20054849820d1f26342c2f8885d0c0a23241c4895a802b007c03483df1956012c65f8309002a1ea43fe804d19c203cc66e80e919da0c9409a800919b20e140278cf900ce0cc42e5865d0bbe342c11d85f1080e19c430e80cb021f1a8492d40d1809632fc0268ce1189a03cc66e800919b2013c67c8063003a019c67a840107760344184800f002a043c3d4827304f61f8c10580cb0b960f4417884470e12363c99e8cfc81a3012c65f804d19c203cc66e80d12125043e0278cf919ea10040258cbf026a313407480150f461ea43d587e70f3a1f8c3ef82d30b5a340427a84e1093614b41f590a907a503ce13e884e81a333d40258cbf026a03b40048cd9009e33e42e580a909c6138468285a31a0102a64ac811080130e140278cf9009a33840258cbf003a019c0e781370152034466e8209212609cc2e580f3189a1ca47768cab034a043c67a83bb027208ec3f28d0b088e33f400481208273013c67c8cf5080209cc0258cbf026e0cc44349213088e138467e81218b3e3402087c04f19f2013467083310bbe342c11d840710d2110c50940f38152034466e8067003a082414a80f18766032a068c0a9009632fc09b804f19f20134670806500ce00cc11a80d119ea03c47768cab109e051413987a91396190c67e40f1809a3384054804b197e313413e884f027903460268ce1046a00cc0258cbf026e013c67c833108020344626872904fa21a43c6884f08961e646558d05255a05fc66440d181a232ac0548eec81a3013467082350066012c65f8137009e33e4032806300ce01a4427814504e61ea40088643088603cc67e40a9809e33e40268ce1009632fc032806300ce01a40548cab01e21ca40688bed0196048466e884f04e6272c087801081e7118c0794121809e33e40258cbf00ca00640338295130e272c087c44308c633d4079c90d1a0903c6184804b197e02a465580150f521f8c3ce87a5006204dc1c280e919da013c67c804d19c20194031801f00ce01a41988d131a1603c466e832501e61e348eb8cf50776043c2e5865d07a60f440f0844319fa00442238c4c821f0134670823701960074033820b233209cc626937d05a503ce0278cf9003e100411640f18612012c65f80a9195600543d487b9006204dc0278cf9009a33840328067066208d40ea819703ee190c8138c4d0b9633f4200935d19e902a6184804b197e04dc0748ced009e33e40268ce1003e01a41978cdd021e03c4626827d032e03cc3db84010f3633d498980a881e3012c0e780f0821f073c025872901e305ec11740e9809632fc0ca829f01e203a465540f1854e31340178195009e33e400f812119b21ddc07884070802342c67a91d7261e33742e5810e81e30654026804b19c232fc09c821901e20ec4664817d19e504866268195009a012c6708239197e04e41988173199206fc0788d0902421eb42cd859719fa34042079214854f061c0c9833719b10a7e00e806706120a9c66e820905520a7c14a8cf3075e032a154c067061200741538cdd04120654026804b19c208e465f8139009e33e41988c4d005e115c65582a906261ec467982930196033433885d10802342c1068cf488af0c247764337876233ca153c04b062a0c446558cf3031205f4117422da3ae33d20cac04b197e013c67c84f51a0213bc36d413d9dda32aa087c04d19c207540258cbf021e32ac776830925961ecc3cb8194821f0c54074c7af055100262128233080a002411b823519da032c66e80e9007a32fc27a810f09c2137c67a8d0508ba470a087c42501d200f43358cbe8013101466c813d0eee00bc1988239204e1e343d487990f6a08b42708cf5054e337418a92cb021e172c004931524850a9e12a85df2386475c221802b23d221a2116c3310eee336409e802f0f1a1ef43cc90270f524d843c98c050cbe33740048309088609540508273118e084467a85cb07a5086611c889283c313842718d010b3e34120a2c3170029050e66f939e820b1e8c3d682a881cf106c11685fb1599032e19b8d970196041477581411a8603d40a38ec901ce04cc60a811b001e04a45ff4105819604140a18e2c820b0414073c0cb066e365c07381451c5a05cc6a181411dd64bbc28485ad0431039e19b8d9701fa032c099812a819714040658eeb0b5a165c19b8d9701ce14240f08de9043301bc24a41e182ba032c77581058b2e2ffa073c0cb1dd6165c19b8d9706562ffa065c3371b2e032c6a1850d2719032e28080cb08da3bc426f8523066e365c02581e11dea16cc48a8ef70826039c27792d50a5637a440b881101fa1f0c3d2894d1d4208ec088800d801a0852073cef70826039c2368ef1066e365c1958de925aa13c476f8417029a49e409780290696))) (q (q (ReplayFast.packedGroup 6 0xe7c1c9849b0ef20e5c8a1837b08ba1f5a24dc39327c62d8a1c9c49b13860e4c537830b16e1126e3bc849b072e0dea24dc7790d42126a294c4311475147e138816706fd147638891d28a274f34495807b1525143607293e50b79142e2c8858b07b514064fb807b140246044ef445d8d420b4422e44f38bea066a273ca7f027110e63508438898f455c2a0842b09110e7e1cf8571267d1306a0e81a0873f0e7c34184c10ae21de48ae44c1960a01ec3b344bf80c612ca1a5c2f7001e4e346c1834b067912ce3998c7c8937249c22e4489965e4fac55240178d1a130400b446d95f6282c2369339156911b61cb8b5916b611b455a872d218d11b655a874f14162d6c8af93cd0efd118ea0d859d22bd08de11b83d6824b0fec2bf8013024a1462009c57f0025117617480ca80270fec0094457987e38a40668c7081bb194432480dd012906b62c785a50b5216842034009801206b2220c009103910fe0048752885b00243dd43d780120f5a203c0090a3910060048a2487d700243c743df801220fa1eec00908590f6e00486fc87a7002430b4037801200da1e8c009087d0b9600482e4877700246a843b38012229a1d8c00915010dde0048626866f0024774432580120dda18ec009184d0b8600482e085c7002417142d980120b62175c00917d50b5e0048be885a7002448a42a9801212ca057c009015d0a9e0048738853f00242e440a38012028a13dc0090e39098e00484c6849f00245f3423b80122f9211bc0090e8d08d60048be2845f00248ac422d80122f82113c00917b108360048ba48413002446e4201801208020fdc00917a5076e004875e83b3002422041b780122f3a0d3c009179903460048bc080ff00248b9406980122efa033c00917790196004902880c700245db404f80122e62026c0091089012e0048b268093002458f402d8012213200fc00910c10076004802c8037002403f40198e0a19843a8886b100a21b440c883d0b821a2c30784bf0ede1c8c0fd89ff00320344353814708524dec31f879703b6085200cc68b0c1e0c7493786a6801300240d3871b0012006403280490096019c034877b0b3216c42d58631003a506c1b9801a803b002403d88aa803701ec0db892e801324ac00c80650036007c0338069126a00242b8867b21da457446a811b07be254c84988a303e2013400e897106ea4de43b4404d9146018c033896705e20b4473788e71a6900762b88065009a012c033877d06ea1bac69588ec8013006402785930b1a25e400489350412247c2ad81d9003a24f2104c4af0031013e00480490096244a004c0190b5a166c385893d009e012c00486011b6e13cc7a640098092002400c804b0b3616b46e081c91ebd0766024804b0af21e144a2401d809e012c646401983b2006400e822d041a08240278049123e24d44a2822711ad0836106857112f108364b3820d22ba25e2116c01d0092013c35288bc841b018c03382f111460b4406542098af630c200ec583186100660ec801d041a08b480582090b0e006c00c81710092012c43c4209a0f61bcc033871b00d21a3c698916d041108b60278049009643a421d89450ab21ab443c817914d908361068765123d08360ec907b0e5a1d9446f401d83b2013c024820d045a007445e422d8092013c87482d711710826031806719c60824173401d8cea007403380690e3618bc34a42278aea125200ece25003a007c7c990ed0e320e7c2b98c1884334b2c8e78a1c841b0b5c8744209809a012434982c8840f15ac7c341d99862160c0d3c07b1269035e0d08fb3034902ee9fd8bef0366069c6f840138e5e1a5c8019167002618641278427218214d405d84b300fe076479e8493101a035c06c80db0c8e2624905931112ba2ff451b8d1c8177004c8b384272006093c39786970c32430429a9165096601fc2498495101a191c05d8963247e1ba42f64013a2ce400c127872f0d2e18648c7801309a614d41134125a2ce400c127870b024a12cc29441f785d21c8406540e381c602da0f0c4af173506b62d086fc832f15f42a6854b0c9e1bc4923413d827a15947c08b030de2437c591413d910e0e240cb813d14ae1a6c21d89930e9627546bb891114b629549d68138832f0e2445f899318d6098c39c4195910e2c8a0a2c5f5034504f64be8a888273147c52f4137872e1d9a090c16f0ab2341a079cdeb037e3662074ce3b1be606b479140d18486091c35440a79b52069c71f40878f96142c86a40158cda222a008c0fd21dd0026004804b0d5900260278cf9001233cc0bb8cc9009632fc0c48cab032234140df8d090b36165c67e8d01080613d496a4009814e021c0048cd9002a061c6558175009a33840258cbf0716213c66e8011040e4e8405a88ff11e2139c47b4011814e0e2c043800919b200540c78d05030e32ac0ba804f19f2012c65f806500c6019c0348011110a110c477890d19c609ac67a80cb10fa272c5dc8894814f002466c8015030e32ac0258cbf010e063c2938d0502ea013c67c806500c6019c03480a704e60044221890d19ea272c48288ef19c62ee4135898d0195029e0048cd9002a061c655804b197e021c0c78527009a338400f8069109e226c66e8207016a253c1ee891719ea0f3449840878012336400a8175030e32ac0c78385009a33840258cbf003a019c043884f19ba) (ReplayFast.packedGroup 6 0x21400c8b230aae2c748de89b710aa1844590409da3264ce40ae83850075006634f874d010a35dc04d808f013a0284114809f00320c2c4e940198c221d142ab827f12c23b5442a89cd138a15fc00c409f93a22ed4085809e81432bb430889ad15de027e2ab8854813b273c5d9821b0aae21543068ba704522ba204dc9dd14c6023c042809b15162a3430885cb086228ec3408a8f0aae3b548dc836b14ea07a41e3887f0afe15bc3148e9681372a344ee8a8b119e234c04785cb010a1d142ba857714ea11bc34f887f151e2a1c2ab8018811f2c145378085011e2afc04b809b16da02743058b690452285204ecb7313860e340f887150b96027204dc09716e6270c1c681f10e2a172c04d8609013b4ecc3f5886b19c9026e04b8b73071a07c43a6871515be35cc165825d0501023e1eb808580c21224582809716e602141c483e510ca206c050860902de2d548b38bac80c3018404f8685072a09941cf809b0aaa10ac26480a10c1202142e5810905fe36fc0ae81672782208404e93cb0cf2023c41c8bb28213021438a809b0aaa13241e680a100c2027c08684e509d60e54132839f0cd210ac3a281090c221cd418681d720e24f2c8b18679061e1d0c5d9410980c20e7c57780850e2a026c2aa80a100c2027c086832104e625bc08441d78b9621b448c8aee821b200440d81dc8217041c5d5409f81360214030839f1646028448382731216042204ec3cd0e2a172c410881f0f0e41c43ff886f22c613ac18b891881370184050808515ee026c04e85cd073e2d2434282650e9a18241c48ab105fe36fc0ae8167007610a40478c571682182c5a2409b8aae026a04ec0610142021438a809d0ffe21ac04f839f05e62d2204fc6670135027638a839f1692199c04e85d50fd621ac179409d873e2d2433384c90e2a13ac27285bf062e0c3c3ac886b09f61cd45a3409b873e2d22030c09b15ee026c58284c9014202142158669079a155404e81f1113e13448958713106a15d429187f3089a127c591809f1216018204fc61302190186268883510121c542968669085615541e687f3089a13240f8871308261f5404f802f225601843e884ab0c2215dc4d9409d936e026e04d80a10c12282455891f310a5026e0508609013a285404d8abe813b0284042809d113a228408489d3072e27443089109139d04262aa83cd0cd210ac38a83890eb20054436886b20e21fc43ff916308a64d4429681ef010610440679066813b021444f81f109a2288c3ea883502ba02744048a390212042ca0b8a4282170e5c2b881a28143042c59780a1010a2bdc5a381d715622d242ab885513760e544fa41d7873e0c2c4dd410b821622dc7d2882d103607149e0410b8142021408581d716d22dcc5268b7083af042c5b987150c2a042c5b9871503ae15647778865103642bc26281378afe04da0ebc10b16e6156442a89c30e2a15d45828137098a1bfc2198dbe826f004c93340a1810a1c5405084890cd204dc5b9855910aa0e243ac886d20e24ecc0f48b6d13862c141ca939b05ba285209bc0a10217025c58240a18142021438a810b1692155c333813707122d1c3ac835f10d61f0440286dd241104de0428b490aae199c09b84e106d504de3168b4682172d1433a8933026e2bda050c0851f4a20d44048a310aaa132438a852d0fd621ac45b85d908561b0424f840f0a4615d4067802f0142042c89b810d12ee41ba086c93321e5042e7d28a31105a206c9e0855509921c542ec842b0d82103c067810a814302147d28a31105a206c9e085550992176421587150d82103c06780a102174aac3d087d1095502863a285bf099210ac1e68669146222dc04287150aaa1b047d2882d106a1764207880910364f040418a390216028440a81ef046614b43f5886b0aea033c01785cb04e644dc10884ab0fee07b43c586890c4215547468571176a0d8408681d683db08cc139821100aa097c3c08577021a0ee429783e106c2075e7078e7924fe3a3a050c0cf0fd212aa042c5cb14ce234c4678a6f08560f342aa8717099214ac2ba808514623e942ec86c1019e20b441a8523081e127c40d8809278228e4296808311b21ea43f4879d204e0284119827303da0844255827304661a84166840724b639cc9218e6e810b299c2958a6f0992172c38b86690aaa0f342158085100e208451c84e50a5a4f0420988d90f561f7c0eb844d0fde1fac0f9875b0aee14ba0f9ca6714de0214436860915161a4425b849a83af29bc533808510424f044038a390b961c5c29688d90f521fa43d283cd099215542728413119e234c0eb878d0c2612aa0ebc49f14de299c042886d0c1212845458691093502163048a6f0cd215541e6842b20e21fc48b1844d10060904067841103e6021413a91db03ad07ce53783cd0cd21fc4401842b0aaa1134067849f20e2458c2e58717119e234c2df839d0cc61a2454584ab20de07cc3fc8a8f0f3214b440087ff103621ac47d875904fa4aaa296c4c90aaa0f3451c814109c914ae3348a6f0aaa0f3421588cf11a616fc41788b7016244ac410881f0f0e182412084130fe21ffc437844d100628e424f80cf02821e343da81d7073a198c3448a8b093707cc9d78a8e83e724cc33a86c883af075c13a81f287270c2c58e409787260e5c04b8a1507270e4c1cb8831072e283c99c8ab88727)) (q (ReplayFast.packedGroup 6 0x15bc2c7857516922e545b9882f103e20145da857f15422e1c0588ba305864b7a0a3c5910b1e15fc01b41418742264c006413f8d22025208ec2db1431000e0a08002822f047408b41358df20c92073c49101cd04a6383873a82131d3463040dd8cae0372004c5a90011041633089d682031a1411e40e781b60ea206fc167003903565d180191729030e6ae83131e4102a605180690b650206371898480ff01fc6d481bd1bed01fe0e281cb1acd017e35184be805f13fc2494029884e0342006c00d1b56017c0178e4304ba00a2017c0a91e6600346d5802f19ee13d4795830d01523ccc0068dab005e13d47958cf70102017a017c05f001a36ac0178cf3018606ec0808c94805f017c02e80a91e6600346d580f51ab203b4017817925a63cda017c05f00ba02a479980f51ab200346d58df9037e3ce4017818f25aa3cda017c05f192a033c017405f801a36ac06f80a91e6603d46ac805f00fe137c79b81ed01523ccc07a8d5900be01fc26f8f370b22035203fc00d1b5603d46ac80ed026a0414088405f81523ccc0068dab01ea3564076804319ee13d4795810900be4bac13f405f801a36ac07a8d5901da04d408481110f561f7c3d487e901523ccc27a8f2b19ee13bc617805f0a6204a4721807f1e02307412182391da63aac24380e7050e0ac4358407f80be08cc0ab807f1e76091430d8ed301ca293c2cd85911e523cbc6a98f3680ff055c0068dab01ea356407681350766106c797848d00fe33cc64a81bb0e0207ba094c1cf01523ccc0068dab09ea3cac67b848d05e904260548f33001a36ac27a8f2b01ea356456084df25e24c1a054c0a9001a36ac2cb81cb1e7103d60548109015203d4797800d1b5606fc2cd8f3881eb03d40548597001a04fa07ac0a9031603d4799840f192a033c79b844902524c6c6fc413f9e7202a40f98daa825305cc054410982e637e2080c1751bf103d60c380a881bf06c472140a99c8600340d88daa805306cc79c400d8052390c00681b91e7100a60068f39015200a400680df01d705e42d940df81be00a4799814b001a169c79b80eb1bf205cc87a8d5902ea137c64a84af0912112c794841d249d03ae00685a701be05747e48f371e7214ec0148f3301d6356407a846d0b4e3cdc0148f33185e1374794841d222e04a207ac00d1e7200a479980df0b4e3cdc0758d5902ba3f2429d814b185e07ec25d8fcf08da137409485f51e520f041b3820481d705747e484df0211037e1958df9001a03560e28f388053168c79b800d1e7200a41958df90a76052c93c938d020235642a5846d09c64e047944029801a3ce42d185ad1e5e13bc2848f2b005205d4054c1c51bf100a679b93c519290036179859705e600a40068c95019e0352006c0290152003479540a9891a33cc040c0c904fd00360548f2905e600347808081031e061c6fc8d591e663cdc0a389bd01ab166c79740a985e6003478080810052063c0c38df91ab203bc7998f3709be02a476991af0f561f7c0a5859b1e5e03241e78cf31e76108463740a99ab2014402e894701aa0842017c4831e5d00a679982f3005e32540c382f3031e3cdc6ac84df010237e46ac80ef001a3c040a380df1e56011c2028793048608fc0148ed31d163ca464b85cb0151037e0408df901de0bcc06f800d1e02051c0a5848d05020cc43c98233048e2c4479d402f801a3c047998147010237e4179814b01ea3cac288828125f24e340758d5908fa3cbc01781d7088e3ca412f80290f2500be0178f011e66051c560825f091a00a49838cf30f1a110c99340f5810237e4017800d1e023ccc0a382f302964b446178047080a03d481387a9025235648d785911e6d04a69c682cd0be903d60408df90106003478082f30296090c12380f500523b4c79d830f00d23cba040c00d05e60cac977817309de14447998d591e5605d464a806f02f233cc79b80810186137c7998405008e35640188f01027e166c1f98f2f00520c3a006c1a319e600340e08df8801b068c679833105e630bc094800f02960cac00892ef02e605e40ba8511068e3ccc6ac8f37192a3cac755814109be101498480c30f061e4c3cb800c83470bcc06c848b185e04a4007806f1bf215fc93c938d2322009c4658d59068e1a7c75585910b2e3cdc0d18f33235e1e8c3cb8a1d1d160a8462a430f9e522b042b4430d891a33ca179ce430afe250c2c081ab1bf10b7e139845c80533c0411f80291d150b362598fce81eb052407a8c2f0472091c11f8eab1e763a2c2ee89508503103c13fc47d1e5d09f61ee85b684eb0a3414e8d6e80533c0461782390486091c7558ed300523cea12fc04706621234795425d81a60314108cf2f090633ca0f9c173037e37e20f7cf3703db05e46fc41dda4020f520ebc65523a905be07e894c821b0434236855b171904362aa855916cd042e12a85df26aa475a014d1d7005217e2032c25900c9042629d846c81430ad49b1409f98e606ac0da8cc2811f023c5b1409b8d16495a042c389241243947bb40198b96021404780190cee12f42b7809b0862211c815892521d24ac403d84bd0cee10c487486911d5e210c24b880f05be1084376934e8137021400c85cb011e01ec94640198032023c042807b03ee0f5c28040198032026c042808f00f62a7204dc01901362c741cf89b706162c8200cc09b011e) (ReplayFast.packedGroup 6 0x397412b81070052399c02d80c103aa085c3df87c50f4a1f3c9748e4f082e0cdc01e8d2f1b0213848f341d580ba33540638e290296075470a82950985041e014868708fe041a0a9ce49029600a47338c751c2a173c0ee410780521a1c23b805d19aa031c714814b1cce2fd4632815304da35b4261810726b2077670a81130431054e02e8cd5018e38a4014868708ee052c5fa8c65082e399c06080e326560d642328e4904d23e648cc8e150b9e086408980d104ae298400f405d80ba00a4240868680bb052c958805d02a6052c0448bf503ba38a4159835904e60a5470a8113023d07761658b7500bb054c0a580c117ea01740fa86bf04260774a03421381120acc16e835883eb01740a58bf504ea130a0eec28d1add0176714814b042600a45fa81dd00ba38540448faf090235bc23d828f09390776714815302960224109802903ba120430182d5146507767148213029600a4160826104d24cac72482cf074a0afc71f87031c29054e8cf814b829631c441b80cf090a39520a5c02908ae31c441b80cf1caa054c0a58e69225a03040ee8e19285e07d410a84810d0e01ec5b242159cce1cdc3088e3709863da41b682038bc60a7a0face6704361cdc71b84c31ed20db42f1829f020e2b720d4c56d1c91052e734845718e220dc0fa85d71c32033c72a84c31c6e0ba402d93f51c2a075410a87c50fbe0acc15c93c700fa052c73080291cce01645fa912d0efe1cdc6a48fe11c9206a41f141f59cd20e7c3bf41dd84961e520a9c45718e2033c72a80ed8d8e39a2034c089057a0aec1ac402980d200a40768e2908ae031c1018cd48227385471b8311212a064c71f40ed80d209ec01440a59c2a405c0a98e3f1056064c84a406983ba33540638e2900d238dc41b8c7105320e8c71f406983ba20dc6388cd5018e38a414a8e15005201a414c8e3f02a609643628273084a016402d80c10776098c01e8d2f1b0203b4177814b280a0b4c08980a50f52172c3dc81f883bb077422b92b103ba115c0148bf503ea121423d8291134507d612d826117ea0abc6b741dd97ea00a4362806925e611ec24286c504b210942e18632805339544c180cf18e207d40ee82991c7e03bc4c182dd018200a4203427786de058c948804a83bb03244c1825903ba4f1a0face55019e31c44c182591fb2260c0eec6c31cd106666b991be82a70c5c1888d2f02a638da077c3a31c6d017670c81d5018e335416589831cce03bc72482b10596115c4c180c719aa0224995827308c201743df87c50f6a1f3c0fa85cb2352236c1dc8e4f0d0e0fa2077ce671c32031c66a82cb08ae016402e85cf057e09cc13b91bf1c7e064c0cc8181088634bc7308dd901de138c0ee42bf9cce07540638cd50596260c9b787b30f2e0ac690c84811c9d03265698e5501923352156c39905cd0aae92290450d950a963eb801913910a866758ca9062a336a14fcadb0b060a7c03d8ab6853f2b6c54c902513d10a261c181812019004e2bf812520060fec0098b09092a1464912843e84ff1abc35b865a84930cec12d88f282ab0a241248c3705f212dc5dc83810da22624007874d02aa0cf498584fd09fe4e7a0aac15502fe14dc27e85b88493092417c829f051212dc2dc82f904fe3f1c17c874d001e13f407d8ce2851312dc0f6424985f20d0419e827f096e003c9fc8fc7276e5044173828900ee49441b9824904124f740f6429f82fe0df2105c20b11e50a1e24184810a310a06138801c84ff095c290425f86ce0da400d425d8bc60a7c556425586da3c82123c38506f509162b7844e847f103c837423d86023502110cb9100322e720f5c1cd039632e20e4ccc5039235aa0f1c2bf233e0b020efc8631cfa0c5c77d4119a70e3d8c59a8f468213155c2ac8488800f042400340c381860032084c1752329040e07580df8ab61564236400783c6001c4f7826501be1bcc1c082211a3604243bf810281d7279c59c4007854a3de413280df0de60e041108d1b055604243bf800704aa18a48b282af0e6203ac2164007823208841328d1b02121dfc065800d01be1bcc1c081e30c963de4152823d075e3244791800726721ccc39884390c6a348a003c77f0196033400683af1a9e102c11e83431302004437781791a9e3c840038c991e11001e271840d000d046611082651a3604243bf81e301be1bcc1c0810382e6102a06fc1e304420a941328d1b021225ac7bc824501be040c1a181eb0c521dfc11e80f4820726e415281fd2742091411082651a36042408c40df84ca346c4b58f79054a1d34304823f03d617fc1a181df001e4e844dc81030786037a11fc2450442099468d81091ef20a94123823f274207f44dc8119823205fc0b9816700c61dfc7f14247844204241328d1b1ef2090c234424584ca346c7bc82a512d6078c4f7834303d618a41108109048a1dfc11e800c848b0a947bc896b04ca346c0f189ef068607ac110810908d208fc121c3890efe00320f1c2651ef20a940f1900c844325ac110423f89ce2a1211ec9d9019508e600885f5034903ce0798efc84432bcc893421186720d0417b9310840b11142e78f5883f70f742de41f38cf20ab20f7c2e31e0907b62de80b10b75075e01080270e6624020d6c3f104420b5a0d1c9c90aee27120abc77b0359052e2cf85a707b902c62c181470b22162c1ee85650ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae2109cd0f0052269c109903b12f5084e04b815d27ae268401489ab133e14fc3c3886f12f6091c44841dd812e077202ec09700b9050604b8140840f1a4401488408407025c57741f980322a0a071c28b0756038a0fac33505020e0a0f7c68d0036188c0f741dd8d4204520eac2230095031e0638d75038e333204dc723013506a61998d450c5d06667908f130892324204bc1990b0606642b8809703521d8432087728353025c0cc86e30ee1052e0a78505029506967918df30a763c820ccc1a5035214e40cc8097073e00641528a83070e07541cb800c83ab06a40d2819900322c620d4c1a9012e15c41cb8f8c835306a458b41c396ba506478341a983520e7c04b85630a4e081c0cc8b0503860f3422189b71642298c18581f1163a19d4280869305562b9474841c3840e066458c41a9840e066458c80970ac6149c1038199160a06a453385670d02133c21a813914ea23943928525030225d4239845f151506a60d4820715ee081c2b18199012e159c340843511ca06044ba8393164106a6103839f136d069604b867a8333025c89f409b8c1e026a04bc09702af01ec0148b04812f01ec04b415399a614020a5d16f271a06720a2d1bf0d224ef2041c0830959045e06581170b5216841ed807b160a45241fb411d86fe153c32886590931045e01480ca822b00a43bf4113885611449514107a5ce16da076c2390289032686881cb03723612057c011259e10b2044c6090c22080a043c5130a0100a603d93eb00522a4a02ecb03071626c201cc2fb274a07f419d824d11e500d627485b5250e1452014d3eb0072021c0148583124100a62c1802900ba021c01c877b02ae1de42c48035230a439c60d8d16806b1624821815d181646149fc82e9006a02bc4c54087820e160c07689db00721dec3a486510eea1b8c043840701ba222201cc59d0b62032408981148053022489a8029011200e4046c39102e6023201cc0890052167401c4089805216740448c8302ee3b2a044c0290b3a02248779191002203fc395928f07050226014836d0b3a16bc2d8877b0192276c1278113022e19443b583830dfe146c1b78088822f093c4ed877515ea1cac1328088822b1a6c66b84988227276c06c80bf0d36024c57a40c98192285c94340c982c605dc94882e4815f263408e897f0996150a014c0c90b0600a40579357020f16249f582ec819300a4057809e8053160c01481570192320c08385b50b124354490410781ba03b634d8af481931624057877b0052055c0648c01183616d400589ec81934fac4584029a3de03242c1941b05da1dec2c19207202a0e148f780af00521de403d80ed080e127c2408107169a2d3c5a98b5114d21a2c26d4107822e367c6d184f11b3503b6a0d91ef0ef6002c55c40e385160e9c1d68eba819347bc057919322ee3c2c69b40af80524fac1b64029815e44d417c802927d629649ed918521cd00a62c180af226a0be43bd81570ef200a452c80fd21c600e61c88eca80534fe49ab80c910ce4fe41748039131a06bc1c8897f0aae00a2064c26b0d3a0b14a0d9436818f06d460740afa84e1dec89a918502ae160c9fc914d0c9219441bc826f1ed21dd439582ed015e0cbc9ab80dd1a2e439a057c16305f21c340d293db19a2094c0459373015e082a060c0731ffd02d603d8488814b06fc0e18cb8811b0be4196408985d2316c4bf811d0aee37c467581bb1b45017603d850680530ba46108035124e26341c589be803f007c064814b130600a414a825117ea01a49e34029803e03244c1814b00522fd4958919f056a0acc70c805d053a0a646328d7104ee180c3438a9a80bb2fd40a5801f13060324034805d256101a695882b305ba066202ec01f0192260c15982b91c2a052c0148e6717ea46fc22d8e490b9e4f1c00f80c913060ad470c814b04ae077202dcc4f0b6900f614c9406803f052c00f8e29018e335401e8069015a030405f401f818200f402e801f1822386201ec06904c2052c5fa803d05320a8c71480c71ade335202cc37116e900f6034814b016a09cc00f8e190052399c02c805b17ea38fc044818302f63984697808d1c520a5414e82b71c2a312401e831703f21ee43d4811509c606a2046c3a51c7d022671f8089074a38a2044c01f1c320ad4444406980ba007c70c806919aa031c67d8e2880d3007c70c814b01822fd40448069017d01760a580ed1c52031c66a808900ba12c4071405d829603b471480c719aa2fd405a8a20807b172c2e78c851c91007e02e8cd5018e38a400f803d10b239a201ec05d19aa031c714814b003e00f41418e3f17ea00a442d8e15018247fc71b831104e60a74146811f0bee1a1a01ec05d19aa031c0768e28803f017466a80c71c52052c5fa801f007a1afc35a82dd011a0d64995826902a500f634f801f020e017466a80c71c52052c01e841d014900f602e8cd5018e38a40a5801f020e00f4052ce4926b2052c0148e671c2a044c5fd403d80ba33540638e2917ea052c00f8107018211845cf85cb007a0f642f08e150226405a01ec295014a0b6200fc10700ba33540638e29029603045fa825707761a7c00f8e4908c2107419b801b007a20ac1ee8b9f17aa172c14a80a4807b0b74515401f80ba33540638e2917ea052c34f83bb04ae00f436386bf05ba007c633403d80ba33540638e290776) (ReplayFast.packedGroup 6 0x13e2d7804d04a605641ba8329022a074c2208023001a0b5c20f85330be644bc2cb85a30b5a017403b809b02ea34540aa80f5188e0d2c02741559a3e2f440df834b1a3103d62718c351bfa0d2c0df8938813730dc20f879f1282055404d8bf10072093a04dc2c701d501de12981d302860bc2011c04d04a60b5c20f815903a60dd41948115088244bc2cb85af0b4616b423191150e5a215c4f1876d0c82026c9b98023016e0552026c5af0b5a01dc2998245009a074c16b825f04b61b4410580f4848b0db40fdc20b05aa2a8a03bc5970b5e16b403b80e501a2095c1789371152d01de105827d0b5e16b403b825b06ce1b4407ac14105fe247413581f680ef16bc03b8c3705ad01de105827d001605641ba82110b2e16bc2d185ad039e0b5c03b8427083e06343cf81fb0d4647cc0ec80f5048909f60ac8850848b2fc408c423798124fb210dcdf51b4e06ec677420d91d6112c2228c5c83f7097c1b382ad0732108c20f879f186e055606589410a85052e0a6824d263904561298cba81571cc42ff407195da0a4463f803905fe290413593390452464c8a48289072a2eac0bb80890cde129c43688190156045410d82d10d16032c99d9031093e01c40fd814b0d5a11541a840ab852229048c9816b015605745d8831f02a907a69528eaf096e0134092cc4f03d904260c88036820b00e4006409b8ca64882044c089069a29dc4db4089841605441058088811b0e440064089938601ec387803913a20ba4006886b100a26dc1c88997054a0d7c109875d138a04944e689ff0e46273c4059208809f37147b181bf1c0900e6105820d007202ac04d403980720e2c105804f011a02244e28733135903c616a8244811b00e41c5820b1185013e1c580390416230c01c83890716082c4cb809b1372274438282f9001e0e1404489c50802013c4e189bb0eaa155c2b781f7267203c2044c38b0072082c4e8870501360e1404481f72672084a044c31f23a626ea01cc09b070a4e5c04d8389070a082c0448a53022a19e434282650e9a00e41164089841a026c10580ab046e0e1444193a1078a04246af815d011a0914082875110d62194402881b098e15d413e8523097205540448adb156213b455f415594062d1a044c0890da903c61c29135011a055473281e9286e03c211dc4b507dd083604d816b05b236fc17f82f30712294c04d8385047605ac106854525b50b6616c82f394f6026a16cc09b070a08ec0b5820d0a8a0e241c592db132d044e336870f0992044a0f4c5e71cc9054e628856108d9026e68883a3074a0bd410582f3070a2804551826113e64eec590809b1d8240440659227026e045454d9041104607a48548b308137280455182dd05b22c74330809b02a6106c9a042f58416246a179c5010a2606520e4c1cd038a3312052c6e1014a0722177c4b719490ba62ab9160802712dc0094129a112439409441399efa04e2172c20b170900d62bd84b70d221fb401a80fb017d01c608a80711fb616e2171c11523010b6e71381b11b250b56046913485a736940d88e3a848b0e440aa420b805224aa0f0c6770afe14a4122419790321f24168863d0c7210bc9ea8ad711f23fd209bc19715ed004e09b8012832f4fa43968a9082a32c5c055cad114524ce41ca8229171e0e4453e815104ea27241c280ab0fa6204c236415184ea2e2c5268b9281574ce41c88a7d072a054413a8389172227241688b93022a02ac16f8b8f04522b420a8c67302a22b4451486731586464c3518163009505464e48275172620ec435880506be0e24388830903d24a4c18d86dd241218245148693158641f423d8c430d9103e66dc8aff1b5d03d60f0869f01d62fdc4a0400b830e06240b980f50b5e168c0cb8597001603e444c85ad08ea05440e784f70a6e17f4213820b128216140a18b130aee0462105c00f243a23bc17c93a122d219242f2820a81eb03e444c85af0b4616b40c4817308ea03d44a08281071626ec9d08af681f306240b985af0b2e0544169811b271a226401380f909ee14dc1ba842705b60b0416a81950016445423387710dc64c340f989ec85b70e0416ac6510cb21a62169c5af01e90b3e5ee81ab17e5029e66080a71bed090e0ec921f03fa47c41a0895f0a99025e04b82428233025c08c42cd812e418206ac09701a9043604b810c827b025c09e42cb812e28b2162c09719fd0b0e04b8b0c8583025c4c942bf812e4a0215ec09713e10aee04b8b6e8573025c4bb42b1812e2e8a157c09712e50aae04b8a268547025c481429d812e2de214cc09716e50a4604b8bb4851f025c521428d812e2e1a145c09716450a0e04b8ae68503025c5a4427b812e2eca13bc09713a509d604b8b9484db025c1d04263812e2a3a127c0971685092604b8b36848f025c5be4239812e2d82112c09716a5086604b871e842f0c1c00e4195812e065208ac0970229077e0ef8a70842b37fc4948dfa842726744bd80971356084c2ab89a10ab6266c2a989ad00f645140cb869d0a8d084e10989ac826f04dc80183fb0afe0892109c999012e00a44d582130432085410b8389132202340aa4219812e084c34780291356085490e8217071226440aa82f911de12dc0e881d31ab60f7c1e48248842f00a40064215812e00a49eb89a11a1e267c2bb89ab070a0e444c887110da6266c2b789a906da)) (q (ReplayFast.packedGroup 6 0x1a6034801484ff09fc00a41f383e600520d6c1ad0029025e3508096827f04fc00a430b9ab6005200bc01700290c166c6801480cf1a8403341f78d4207da180c44f00290bee45480148287050c00a42f9a03a005217ac3df00290bce9cf801485e31f7400a409b81360052174cd3d00290b8e5dc801485c34cd400a42dd99be005216cc37700290b568748014859b32d400a42c7993e0052161ccb300290afe6118014855b327400a42ab9312005202ec05d00290a96824801480db01b400a42a385c2005214dd3bd00290a5e6148014852b2b7c00a428388d6005213ec6a1278d09ee35093e484c30c7c00a416d82da005212fc8b5002909766bf801480d701ac00a425ba65a0052127cd8f0029093679e8014849324b400a4245978e0052121c843002908de8458014846b3fe400a4231846a0052117ca95002908b61178014845708b400a42219586005210bc9e10029083653c8014840f291400a41a7834e00520fdd399002907d66b9801483cf4dac00a41e3a6ca00520ecd2df0029073e83f801483773abc00a41a5a0fa00520cad08d002905be411801482c3187c00a415f8c4a00520aac6c30029052e35e8014828b1aec00a41398d6e005209ac6b3002904c63498014825f1a4400a411d8cf2005208cc67700290456339801482231a8431540f985ba005207ac6c7002903ae25b801481bb1b3400a40d18d920052032c6d1002900d601a84e9012228fa028c05105de081c1e98a0080a303441b680dd01f212dc7898f212382050408086a109461fe43cc805100ca3242028c3850046229406580511cfd01963fd87a7096e1a440758ced01ea074c0e88175030e01941ec81a51be6353c48789b502be06ec3778939022103d625b80f482030c7c522814081a30db47fc8a4b184a03e40688c6d063e050207ccc25096e3c4c79084430332111478480eb00ca03d601f80f480cb12dc0e881d30d220f7c03288db1a7103d62de90d502c1019634883df00ca236c23c40eb80d20512072c83b02710386182821681bb00e415f40d18d56092204dc691152d02360148cc680f300a4693407780520fda02ec43100b901d64e382cc80e700a4161406d860a04d201ec0e10079000e0018ca280cf143417840618bde0aaa02fc2ff1239017633b8496802b00545b682e313d9005610580151706017402f8d2317221c3c01c86d3168a0184110867d163a14a451e406180ba2c7401c807b0119017e53b8b1c802b50a44f6858900ba2e4401c857f163a1d3451e826b23261a7c0ae8015168a35dc2948baf0cfa02f411093f700bd017614182e304f5015e02b81b9036a33c202bcccf039a38fa02ac4bd0ade16f486780d080a700dc1624051a5224dfa024c0491841013e5aa8b7b00c22dfa024d357062627f2023c0491afd00fe25b857f0b7100b60f3801c800b36a40d88e3e800701140238003005a013c01f8eb11bc212047598045054623f40d58e19000a00e47534005800a01440298057008a06240c8818d1a763adc63d8557082900fe027803f00aa0d3c971890a80ab00fc02a926d232204c4013895516e9015602785891215013e016803f009e464c05e826b066a0e0c1838f0b003a0fd431b404f809e1d34016803f008a011c02c80551d6238641d683ab1d3e3a8c06d88f5280d016606c80bf004a008403381f480ab00b4027805500ba00fc89a805880bb1d3406d88f5155501560168335007e011c02a806d00ba393a036c0d9017e25b4010838300cf0bfc877405d807e011c1d683ab1dba3c341a3894a80ab00b419a805505fe03741c14055807e08ac1188079161204ba027c02d008a011c90e804f090212147588ba906fa45fc3798c78809f00b402780d90239013e0168ba9005a4ac48bf84f3007d00b6016803f000603f40379249009e123c8f08055030a16d202ac09101fa4a441f5916f05da01cc99c90e6809f00fc0378045008e3ac40b780a111c100b601f806f008a011c2408c1b1d620ad40b78b74800710ec0168fd71efe00fc02a8045008e133c0bf8183009e05bc7588d3b18f6120428493071d66000c75a404f805a3dfc6f2804516ea028470c83ab1d4500b601f804f007e01741a783470e964e3403383d1161e1ba426b88b31b06265403c8073033600b405f92cd012617145ba829b282100b621d822300da00b2033c03f068e0cac0508b7480bb01140238eb109023acc21d803f00aa4e3439f8d3b0aa2152485692e703064c1c75a8c7b0007000c756404f85da1bec587404d8d5a4bbc64d4023819a291a005c20d01f1001e0e9804d0416008c2cb85af0b4616b40ac800701a2095c299841f001640bc10881fd052a076423a894101d6345424440078b5e0134006800704160654003820b140216b401185a310e605640e9825d009a082c2cb85af039e32948f6805d0016019c03e841f0486084411b814b009e181c0e58bf080cf09840e982d71636078c36b405d83a614cc12f81fa809f348c08c4007809a008c2cb874d000e099407280d104ae14cc20f92a52406002c556838f0422040454f81fd052e08b2026c02302b201341cc902e809b008c0ac804d0416008c1ca804f04c22802027c023041609341ca8d4d00ea01f401186410ca20634033404d87320dd2011c04d04a616bc0ac8375225e0ca416b8023009e4ce442b8c3703ed) (ReplayFast.packedGroup 6 0x8601d80eb01f613dc0a792e712ae04ac9c685370042107c213802b049a050c50682970b4201a4484402b807602c42ca82830dea073a012c9210b2a0f9a007c00f0052107c29b814f09ee0b5c44c803b01d603ec097800700564cc433f898f28564c1c2ca82e9004a0b540fe80be805700ec07580070ade081c015859502da09247b8822f042e5042015c03b0ade081c121810b0201003e105800f00520a2c1059149051d00a61058202801f00d401d80eb01f604bc0038283012a00ec1058073052201d415782b91e423d547a2836306ca102483783cd01a60ac4732815905e9001e003815b005614dc20f803b006a1684141809501be01ca003c15b005614dc20f803b261613dc7e9800f049e4c442ca80350b4217f42d58029000e0d742918283134a025405a80730116054c056886b0e4e201439e8bb0816b0a0c04a8495052e00d4014807318a221b443587f10ffe0544951811302ba12a45ed40ad96960b945a680390251022e15d827d04710156322864d01a100ae01d815b000e4c2c04584f701f64de42fe853700ca0b7420f8c4f00aa0dcc0078095006a093c056894126ea02d401591bf26ce501a015c00f049e0c241858273023a005c068864d005605bc065810d059620cc102828481973a6c75c8c2b023d02d616e8065032600f45ed9366815b056c29b803b26f202d2045c03b02b6001c98584f701f64de429b8065083e313c02a8095016a250404580ad130e06040bd8210816b02c404d407d83222cb2033c3190db20c8a01dc20b00fa019c01d8399020900ee03e806701ae2c1403e80390cc2032c3ab8865103621b401d8443011200d40a880b5032e071447d40cb80fa2c142ab80ca807701f4033809501ae00d403e80390cc205442158b0511a2071401d40d78722041203ec29900f6080c14580671592025c0fb4067841601f40338b07160a05048de8035012a2b640a840cb806a054203ec08700cf025c03e803901120774033407d84160a64105807b012e09dc03e806780ce003205ac865103621b401c88d7032e3dd204ec0350589021e043828a812b02541058280812b082c09b809d02d602548c98ab0813b04dc01c809d019602d409b820b007200340338bba813b082c59c8b47012a035c1058137012e358c04e40d7826e00e4065c3910439027609b820b14ce027459f8ab1149a08a45a0409d841604c409b826b0e9a045432d842909120274558409584162822049c19b1a96067a03ec03904c60e1c13b402d803a01f487391ad26c60b0401680e280fb007495882c1005a47041bf819b034219243288659016235f404a8fcf022e46b41d780ba805b4a1c934809306fd007600082c1267201441b68ba902c600741ed80090a163f54508401d85824ce40008ba9003a4b3c17680ed135e46fa00ec2c104d600748064023841e349408a80dc803b0b0499c836d00a200045d481670dfe038412b8023003a38dc0d88da2803b0b048e0933906da0004135801d005a038c037c14b01cd00b624180d703d9008e0ee82d2803b467c8df848d08b60e6a00ac3db0a163f5405d400185822ea4160933900a20db40b3816302f205d40b9869f000207742ce85af0b6208340f7801500fa4cc200ac0d905ae4a4400e400185824ce4105836d02e601440ba8ae300de05e4160816302ce074409e80d9002a36947908d4f00861bbc011807d046600042d682870b3612bc0818f228003324479081991e2600040678f0914a210442018f251e1e21d442583bd0059008e64881d105ae0aa408783ff03323c4c44b80cb094a417c0114269a562027a11ace3503623682111c11908e1076e07582f0808b011469641b78b724bbc0f6410b82160cfa0d9c2ed231104f61c281b7027905a6044827682cb4dc417a41078f222cf40d9800a806b419437886ff0dd215ec2b284d50c7605a40b2843b164a29dc01a874b03ba041c064817302ee003409e832d140e1cfa083c8b3020d00d611a820b087629dc2b282a7164a00d40ed826902960be41118aa285a34d8c08842b79b4206f46f742a1827227ac04a421f8ba6338a0f7c21f03861222088c11103dd072e77e81cb1b3109f638286ce84f715dc0464059823a0c3409f401180b2464c135801084cb22040e082a0802300448f190ee84af06e46ab423d982641bc17e4097a7f209941ca8097023a1a143a692910455087605a800c812f0e54105821d012e082c101820b072a4ce4147421d8416098c1ca810583ba04120f7c8e318bd040e08182c483d733ac1898ca8802f047400b81ee838f07ac68181c71b8504460e581b9039a32ba072c26d0981019e139814105a20b7c06580e505fe464c8a4816302ee044412b827d129201340334111822207f487a8353047a087415b82b504f6252497c83b083fb0d4415a86ac81cb0e14028827305a2032c08890db0416080c07288710f120edc0d881ab1b4a3ffc6f9402b87320bdc015802708b207f49d2834106921364193401d803a0fb424a87f5017d0c4608c8528844f147c9488311060e089a188c67d086e4a441be8163044d0c3e33683ca80a3082c1fc401580a20052080c101002900fe01f801483d307a400a401380260052023c0470029015602a801483c3078400a423b8476005201ac03500290bbe177801481e303c400a430d9aaa00520f7c1ef0029))) (q (q (ReplayFast.packedGroup 6 0x147c01f8047002a110c028836d009646fc05b82690182031a025c05106da03b40638235005a11246444015808e110c089801d0a3e002404b801500520c24028836d03a6167405b8198808f044c04b8309003a4a440148009012a089c107801100a20db410982bd071a39dc0f8829e807f00740088113012e00a4184805106da3be4109838d05790076008830900a20db400e809500ee06040c68268803b0044004811314e60af43888097042619bc07d8385002a15d4014830900a20db40098559061e23443698f111e3e2194208881b215e1b7c26687c120463c542ca8f208023004401d811304d604c404b800900520c24028836d00260e141bf90d92522147c00e81630de6038415282c9008e503c0f2809503860ef417040118076044c1358009012e1d3400a8029061201441b681f5007e09ac04a804b009a013c00882350afe06ca008c06319d205dc00882b680c707040da8def02ee38d2027c44900c638c40d581b11bda013c6ce40638b3a3c4a026c04d1896018c634817700223e740de8c5880c706ac0d88c6318b2013e2bf82ec809b07040da8f9b18d1012e8df8181031a027a01fc03b04d60dfc948851f1df63be40b18047012a112464491bf281e0a92017c17303bd005601d8029002604bc00a802f001200a4184805106da004c089803b025e1d3404b81f5012a00fc0e190b3237e079a01fc03b0e9a07d40b1812f006e012c948817717ee16d201bc03b03ea04bc249865b022a236a017c03b025e0024014830900a20db4089874d012e0cd4017837f070607d4183806d012a012c08a88290926236c8df81c2805f00ec08980130052196413882ad04d6076c06d80be802b192432b8659055a35f40ed4009807600a40098009061600540c8817906fe044a00ac03b06120db402880b1002600a4004830b006e00540178140802b005405d80ff070500de01d8309001200a40098065016201441b6818502fe00dc04b80af00920b4400e81ca806f0c2400480290026050401d802f861a277a014c03b01d5006601d8077016610c42b780eb025e08b400381d103d9004e01d8019012a15bc8de80130c120c24080800f025204dc3928f7d115e21aa00cc035023e004c28e800e8027003c00c8013012a00a401d81e1022500a604a803b023227942948112802700643048309002601c406b401380760214081801301a5006601d80eb061200a40aa8259003215fc01781ed084e14d443b8495126e244a017c03b02aa05140f4857f04b203ac09781d103a60b5c05180a905ea2c4428b823b03ae46ec0c882f30a0635ec15a81fb01320baa00cc00f0076182401a8309003215bc04a82e5009e02140b0804c803300ec014815504b20c2401d803501d6047c00c809b000e057c16b85bc805300ec05680eb0c120c2405a802f006e08bc04681e1005100de01d82190612491401a82ff0e9a04bc01b8431087a00fc2bf80130fb6134c03182eb0d46176c150824c807f0c2402740378076086409c80350e9a088413f83570412013a017c03b05fe00d4075812f0c1209840dd82e30556025408a802f006e15fc00982190192124a01bc105019500be01d811504c20bfc01a80eb005e07b403e82fb009d00be01d811505fe03ac097802f0b2e06b424982190192001a017c03b0e9a00bc01f8006805f00ec075812f028e00dc10c802e816b02b418480b50281032e1128247116e0a72064c03b08361ccc08a86450a1e06a205ac03b015a03ac30483090272023400980290ade40ac21b8875007601dc059856f01d604bc2bf873304920c0416c86a30a6a048c1f540ad807603ac0978609053646f404680130053003c04a812900521c8c042409d81f21402033c05104a900ce018803300cd021e096859d014901ce039815680ef00ec2b7820c80e701cc564807680e701ec071404d8e460362014c07b0099003e01480d1006a021c01d800f016a01cc0f0809480e7032401d809d0e9a01cc08a826b23261a8c0b1822a813b00ec00780b50e6601cc08a84430402025c17f874d252602740649149044209ac8c981a500d605dc2458d6f00b60d4a04ed339019101ce00780b50432035404382092299003e277800f09de02b4065809d007601cc075812f03da07440e982f501ce43f404a856f086208b209ec03501bd0276105809c826f082c0b440538416014a094c20b176101c61058070809f082c027411f8416054208ec20b03f1044e1058aa2821f082c0d140d584160352047c20b011d00661058018821b082c529410b8416357a082c20b0589040e1058aba81f7082c56840e784160ac2071c20b157d03661058b8081af082c59040d384162b1a068c20b0531032e10582908193082c14740b584160a32056c20b04e9026e1058b7e8117082c537407584162c1202ec20b16a901361058b688057082c50a402586120502010c021138206ba010c17703220292003c4f7007603ac00385af0b2e026c16b4007807603ac07d84f7000e008401580b10b2a0134012848b091a024487382ef00ba025405b819907561d0202ec03b01d604bc01a823700ba088c12f824302020a0c0fe86f90302209498785df11e500ae01080c90042044407d892121ce00ec075812f0416001c2d0802b17ee10c412e8b068057044449090e7012200ec1418095020e060405b80f901c5) (ReplayFast.packedGroup 6 0xe007800900064ce408f80010aae00aa001c11f001e00042ab8074800300ec00080050026000c01480650aca15bc184812f03c6037408a801c800300ec00285650026000c01480650b1e0b0c00083091f9e00540049149061a09b40ed92490125001601d80eb0076000c005800100120d141a3801306120ab417c91ad00220afc01a8095000a017c9298383070a05748738017037230b200bc00f0e22223408f40058076002c0018309000205341ba825300260ab4008830500120d1c17c826d0009004601d800b00060004004834700260ab417c834505121402005c00106123f3c0148003001600ec00982ad00120c2418682f92526077c136801712b9002e01d801300060ab400480050a020bfc1c1817712b900169298500800700ec00181d30002001400580110612006c136874d0012005c0c482e704a2314c0a5813f0b3a05dc0e48264803700040018005001600440e880090612006c0ef825126fe009c7e2888e803713e4000401797424ce2008c03b0021002e01d80130b4e16a40c8817906160dfc04e803b032205e42d380130b520c2c1bf802480070004005801700420c247e780b1000a000c00d8889030a015c0dc81ea803702c42b2801b0e9a4924506401b8076036c1848fcf0aca002400982cd03da01640a581351af24524924826d0125000e01d800506123f3c3e680b10012004c01186ed0e660d3c00d800312d2007c7338e371cba34bc66a8737082600c4166905500f607b2011c03b06123f3c05880050012004c01181851112283406d82cd00b2203c83a826c804700ec00280090612217c1288011111d00860008005002e02c405c8889030a015c0da81cd01dd006e2b2801a802f005c0108a05002e00840da81ab1989008601a803b0002001400580170046008401481b7029604d40168149026603f40098309063a323c5e18c3917e62f2c1368293008203144138031047900b600080fd0012004c09592f909de00d45fc80ab063a307c5e18c3d17e63114062873703fe1f82011c03b0b6a03d42db40218012000404b8017007603f4075857f036e45bc0a59411044207540d240178076002c0008017012200a407e8035036e16d40b8874d00dd005e01d80010016005c07c80090612464c167826d00d2068200bc0db00524ac487385b524720672005c03b00020024184814f000e049c299811b0546002c00b80db2562248a00bc03b0002001c28485050499002e01d8509002614142cf85a10285001618489fa800300140058001061240bc0e883bf01620442002c03b00160014008c09701390016005800100520024184880f002209b416080170aca02c403f817924760014181835b0e66006e029827b023d005e6d381b11c7a074481740118076036ca0382b300120c243a6914900be016c0378124801700ec075803b0016004c0328011010e005405886f68023002c0098011002a02c40c2800f00723082008c03b0026019400583bf0b3a071a005c03b0002004c184802900ca0b0c15691ad254a002c873812f052a0c3406e8095237e191400880170b2a16bc01b8106802f00ec000802906124a9400591ad21ce00440098295012a00d40078711217621ac3e9830d025e037408a913d237e00241ae8017267205dc16d8089075a212200bc03b00260c2413682c124763a1c79880331d9a369c79a8c931e5a03dc1208cad0276010c066906e802300ec004801323e600d403280b12292168414b88252476075c1fe400b8076004c0148065061204bc01a829503c6037408a801d007600a4009812f01ba191414a81e3237e00d415682c300ca00241849193017a09b4160800b098200442ce803680170054005401180763c9c6498df501063cb2005c0b1014d000601d80130002002c0148064801700ec075803b0012004406d80010026015402c880f06a1000601d80170022002401480010036052c09a835118820d5415a8266800300ec00b801100260b0c1568001025e0a540f180dd012a46fc32280210b3a00dc0058b3d037e0852010c0171881000601d8013055a0b0c00b801100120c240978035052a078c06e8095237e1914010802d0b3a16bc0bb8173000200dc99c80231d9900b601d80110122005c004830901ca4ce4035817d252608d416d83b5197900860088091002e49a44ae4017807600440048013061215942b78095002e045c0588021030a05fc0c1802900ca0b1c2d0802d025e0a5c06e9307022a008c99c801c804700ec0098029058e00241848c332476008c0eb87c711d224ec13c810e8043004c0088017002a02c4490401d803a01ec047401d80c211b200bc03b0012004c18480b1003624842d385a30b5206440c7818b002e0c2c5cb8c3b03e600b440780f311d2292469085e9008a033c11f401b81420d42008c011003a006c2ce85a9038d007601d81d1003a166c2d381a700420294128802e803700ec00982dd03b600ec00e801700260c2c058801b02ee106200dc03b00120c240ef8173030e086c0f993930581005e01d801303a6074400483090036091400b8cca803700ec0e881d304a2006c0b29044803b00ec0098011003a166c2ce8064803b00ec0098011002a00840528173018616c40f340158076169c2d480648023004401081af0dee05fc024401181620efa004c3090012044c04b8011003a)) (q (ReplayFast.packedGroup 3 0xec0078003012a037c01c800d022603c4033805106da02c40c8818501d1000e0018009800201cc03c4005807615fc075812f000a04540ec82f50376057c63781d317be07b2003c11f001e00ec01c80090016025446b857500f6003408480eb000e16ca005c00900f6000a004c0010012025400180730115002601c812100b90016002803b03a20024000807903a200ec039800981d607b2002c535000d000e01d8119032a073c00c82590afe08c2000c003237a003c000813d0129000e01a80030002003c08f8559012a00ec184826d00120c4400085530e9a004c0fa829500ee09bc10f937f007a092c040825b06ad) (ReplayFast.packedGroup 1 0x3500160004003800f00060254399811f0216100456c8074800300040038009023e001408e400b8002002c039810c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29039 : (runProg 6 (evenMask 217) (s29039,get4 s29039 0) p29039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,(R (R (R Z5234 u23 23) u29 29) u63 63),Z899,Z899⟩,⟨(R u4 Z1822 4),Z6394,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z7385,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),(R Z4132 u27 27),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1098,Z5404,Z1098,Z1098⟩,⟨(R u103 Z2010 103),Z6824,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2787 117),Z7523,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4409 u29 29) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5548 u29 29) u106 106) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,(R Z7030 u64 64),Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R Z7696 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5063 u23 23) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1498,(R Z5810 u63 63),Z1498,Z1498⟩,⟨(R u112 Z2433 112),Z7199,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R Z5286 u23 23),Z952,Z952⟩,⟨(R u68 Z1860 68),Z6526,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z7426,Z2698,Z2698⟩⟩,⟨⟨(R Z249 u14 14),(R Z4187 u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1121,(R (R Z5429 u27 27) u29 29),Z1121,Z1121⟩,⟨Z2046,Z6878,Z2046,Z2046⟩,⟨Z2859,(R Z7577 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z517 u27 27),(R Z4553 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1313,(R (R (R Z5585 u29 29) u63 63) u124 124),Z1313,Z1313⟩,⟨Z2241,Z7068,Z2241,Z2241⟩,⟨Z2999,(R Z7729 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z702 78),(R Z5094 u27 27),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1548 u96 96),(R (R Z5861 u63 63) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2492 112),Z7244,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5311 u23 23) u63 63) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z6686 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z7451,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z4268,Z334,Z334⟩,⟨(R Z1177 u95 95),(R Z5476 u27 27),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u112 Z2073 112),Z6917,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2902,Z7638,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z561 4),(R Z4637 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,(R Z5701 u63 63),Z1339,Z1339⟩,⟨Z2319,Z7114,Z2319,Z2319⟩,⟨(R Z3078 u64 64),(R Z7807 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R (R Z5154 u106 106) u124 124),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u65 Z1694 65),(R Z6026 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R Z5338 u29 29),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z6761,Z1963,Z1963⟩,⟨(R u53 Z2755 53),Z7483,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4330 u27 27) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,(R Z5501 u27 27),Z1218,Z1218⟩,⟨Z2151,(R Z6970 u64 64),Z2151,Z2151⟩,⟨(R u57 Z2929 57),Z7674,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4707 u63 63),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1409,(R Z5777 u106 106),Z1409,Z1409⟩,⟨(R u112 Z2376 112),Z7173,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3205,Z7849,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5210 u23 23) u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),Z6286,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2605,Z7329,Z2605,Z2605⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,(R (R Z5257 u23 23) u63 63),Z911,Z911⟩,⟨(R u4 Z1831 4),Z6450,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z7396 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z4143,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,Z5413,Z1103,Z1103⟩,⟨(R u103 Z2016 103),Z6829,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2806,Z7528,Z2806,Z2806⟩⟩,⟨⟨Z440,(R (R Z4418 u29 29) u63 63),Z440,Z440⟩,⟨Z1288,(R Z5554 u29 29),Z1288,Z1288⟩,⟨Z2224,(R Z7035 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2949 57),(R Z7711 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5069 u23 23),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1513 32),Z5826,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u103 Z2444 103),Z7217,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5291 u23 23) u63 63),Z961,Z961⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R Z2713 u124 124),Z7431,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4199 u23 23) u29 29),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1125,(R Z5446 u27 27),Z1125,Z1125⟩,⟨(R (R Z2054 u39 39) u48 48),Z6898,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R Z2881 u64 64),Z7595,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4574 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1325,(R Z5668 u106 106),Z1325,Z1325⟩,⟨Z2258,Z7076,Z2258,Z2258⟩,⟨(R u121 Z3036 121),(R Z7747 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5099 u27 27) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z5866 u124 124),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨(R u112 Z2496 112),Z7254,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5317 u27 27) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,(R Z6710 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z7465,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4296,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1181 u95 95),(R Z5483 u27 27),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u57 Z2089 57),(R Z6931 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2906,(R Z7642 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z574 68),Z4679,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1376,(R Z5707 u63 63),Z1376,Z1376⟩,⟨Z2342,Z7123,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7817 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z5171 u63 63),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1720,Z6110,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7291 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z5373 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,Z6782,Z1969,Z1969⟩,⟨(R u53 Z2759 53),(R Z7487 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4366 u27 27) u63 63),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1230 u96 96),(R (R Z5505 u27 27) u63 63),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2160,Z6988,Z2160,Z2160⟩,⟨(R u121 Z2933 121),Z7679,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4721 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1423,(R (R Z5782 u63 63) u106 106),Z1423,Z1423⟩,⟨(R u78 Z2383 78),Z7182,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3209⟩,⟨⟨Z864,(R (R Z5216 u23 23) u27 27),Z864,Z864⟩,⟨(R Z1788 u39 39),Z6310,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2609,(R Z7342 u64 64),Z2609,Z2609⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z916,(R (R (R Z5274 u23 23) u106 106) u124 124),Z916,Z916⟩,⟨(R u4 Z1837 4),Z6486,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,Z7405,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z212 65),Z4171,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1110,(R (R Z5419 u27 27) u29 29),Z1110,Z1110⟩,⟨(R u103 Z2023 103),(R Z6838 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7545 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4493,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1299,(R Z5561 u29 29),Z1299,Z1299⟩,⟨Z2233,Z7042,Z2233,Z2233⟩,⟨(R u57 Z2953 57),Z7719,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z5073 u27 27),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1532 78),(R Z5834 u63 63),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2484 112),Z7233,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,(R (R Z5302 u23 23) u63 63),Z969,Z969⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6622,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2717 u124 124),Z7438,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4234 u23 23),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1156,(R (R Z5453 u27 27) u63 63),Z1156,Z1156⟩,⟨(R u103 Z2059 103),Z6905,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2892,Z7615,Z2892,Z2892⟩⟩,⟨⟨(R Z545 u79 79),(R Z4584 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1329,Z5672,Z1329,Z1329⟩,⟨(R Z2268 u48 48),Z7080,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3040 121),Z7759,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R (R Z5105 u29 29) u106 106),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u32 Z1618 32),(R (R Z5870 u63 63) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2500 112),Z7269,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R Z5325 u27 27),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z6736,Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z7472,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4310 u63 63),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1197 32),(R (R Z5487 u27 27) u63 63),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2123 121),Z6941,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z7650,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z583 68),(R Z4690 u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1388 u95 95),(R (R Z5758 u106 106) u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2347,Z7131,Z2347,Z2347⟩,⟨(R Z3179 u64 64),Z7837,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5191 u63 63) u124 124),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1735,(R Z6168 u64 64),Z1735,Z1735⟩,⟨Z2581,Z7297,Z2581,Z2581⟩,Z3559⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3879,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z5384,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z6790,Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z7508,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4376 u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1234 u96 96),(R (R Z5522 u29 29) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z6998,Z2194,Z2194⟩,⟨(R u121 Z2937 121),(R Z7684 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4728 u63 63) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1444 u124 124),(R (R (R Z5787 u63 63) u106 106) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7187 u64 64),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,(R Z3260 u95 95)⟩,⟨⟨Z882,(R (R Z5220 u23 23) u27 27),Z882,Z882⟩,⟨(R u103 Z1797 103),Z6334,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2623,Z7350,Z2623,Z2623⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z942 u23 23) u27 27),(R Z5281 u23 23),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u68 Z1853 68),Z6513,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2683,Z7420,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z219 65),(R Z4179 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1116,(R (R Z5425 u27 27) u29 29),Z1116,Z1116⟩,⟨(R u103 Z2027 103),Z6860,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2845 117),Z7562,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4509 u63 63),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1309,(R (R Z5576 u29 29) u63 63),Z1309,Z1309⟩,⟨Z2237,(R Z7052 u64 64),Z2237,Z2237⟩,⟨(R u121 Z2977 121),Z7725,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z5088 u27 27) u29 29),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1543 78),(R Z5856 u63 63),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2488 112),Z7238,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5306 u23 23) u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6660,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2728 53),Z7442,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,(R Z4248 u23 23),Z281,Z281⟩,⟨Z1165,(R (R Z5469 u27 27) u106 106),Z1165,Z1165⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6913,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2897,(R Z7629 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z554 4),Z4601,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,(R Z5686 u63 63),Z1335,Z1335⟩,⟨Z2295,Z7091,Z2295,Z2295⟩,⟨(R Z3073 u64 64),(R Z7767 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z5130,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨Z1659,Z5982,Z1659,Z1659⟩,⟨(R u112 Z2504 112),Z7279,(R u112 Z2504 112),(R u112 Z2504 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3859,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z5332 u29 29),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z6753,Z1954,Z1954⟩,⟨(R u117 Z2751 117),(R Z7478 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4315 u27 27) u29 29),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1209,(R Z5497 u27 27),Z1209,Z1209⟩,⟨(R Z2131 u106 106),(R Z6945 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2918 57),(R Z7666 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4701,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1392 u95 95),(R Z5766 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2356,(R Z7136 u64 64),Z2356,Z2356⟩,⟨Z3183,(R Z7842 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z819 1),(R Z5204 u23 23),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1750,(R Z6230 u64 64),Z1750,Z1750⟩,⟨Z2599,Z7304,Z2599,Z2599⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3971 u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1088,Z5393,Z1088,Z1088⟩,⟨(R u103 Z2005 103),(R Z6805 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2783 117),Z7514,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4386 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R Z5542 u29 29) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R Z7021 u64 64),Z2210,Z2210⟩,⟨(R u121 Z2941 121),Z7691,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4732 u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1481,Z5794,Z1481,Z1481⟩,⟨(R u112 Z2428 112),Z7194,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z890,(R (R Z5227 u23 23) u29 29),Z890,Z890⟩,⟨Z1805,(R Z6346 u64 64),Z1805,Z1805⟩,⟨Z2646,(R Z7361 u64 64),Z2646,Z2646⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,(R Z5250 u23 23),Z901,Z901⟩,⟨(R u4 Z1825 4),(R Z6398 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z7392,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),(R Z4134 u29 29),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1100,(R Z5407 u63 63),Z1100,Z1100⟩,⟨(R u103 Z2012 103),Z6825,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2788 117),Z7525,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4415 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5549 u29 29) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,Z7031,Z2221,Z2221⟩,⟨Z2946,Z7706,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z687 78),(R Z5064 u23 23),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1499 u95 95),(R Z5813 u63 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z7200,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R Z5287 u23 23),Z954,Z954⟩,⟨(R u68 Z1862 68),(R Z6530 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2699,Z7428,Z2699,Z2699⟩⟩,⟨⟨(R Z250 u14 14),(R Z4188 u63 63),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1122,(R (R (R Z5430 u27 27) u29 29) u63 63),Z1122,Z1122⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z6880 u64 64),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨Z2865,Z7585,Z2865,Z2865⟩⟩,⟨⟨Z523,(R Z4554 u106 106),Z523,Z523⟩,⟨Z1314,(R (R Z5586 u29 29) u63 63),Z1314,Z1314⟩,⟨Z2242,Z7070,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7731 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z5096 u27 27),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z5862 u63 63),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨(R u112 Z2493 112),Z7245,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5312 u23 23) u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z6694,Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z7452 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4275 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1178,(R Z5477 u27 27),Z1178,Z1178⟩,⟨(R u112 Z2076 112),Z6921,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2903,Z7639,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z563 4),(R Z4646 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,Z5703,Z1340,Z1340⟩,⟨Z2320,(R Z7117 u64 64),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7812,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5156 u63 63) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1700 65),Z6088,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7287,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5339 u29 29) u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,Z6768,Z1965,Z1965⟩,⟨(R u53 Z2756 53),Z7484,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4338 u27 27),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,(R (R Z5502 u27 27) u63 63),Z1221,Z1221⟩,⟨Z2154,Z6971,Z2154,Z2154⟩,⟨(R u121 Z2930 121),Z7675,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4708 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1412 32),(R (R Z5778 u63 63) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2377 112),Z7176,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3206,(R Z7850 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5212 u23 23) u27 27) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),Z6294,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2606,Z7332,Z2606,Z2606⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,(R (R Z5269 u23 23) u106 106),Z913,Z913⟩,⟨(R u4 Z1833 4),Z6454,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z7400,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z4144,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1104,(R Z5414 u63 63),Z1104,Z1104⟩,⟨(R u103 Z2018 103),Z6831,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2807 53),(R Z7530 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z450,(R (R Z4419 u29 29) u63 63),Z450,Z450⟩,⟨Z1291,(R (R Z5556 u29 29) u124 124),Z1291,Z1291⟩,⟨Z2225,(R Z7036 u64 64),Z2225,Z2225⟩,⟨(R u57 Z2950 57),Z7713,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5070 u23 23) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1515 32),(R Z5827 u63 63),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2481 112),Z7224,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,(R Z5298 u23 23),Z964,Z964⟩,⟨(R u53 Z1879 53),Z6562,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2714 u124 124),Z7432,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4216 u23 23) u106 106),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1126,(R Z5449 u27 27),Z1126,Z1126⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6900 u64 64),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R Z2883 u64 64),(R Z7596 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4577 u106 106) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1326,(R (R Z5669 u106 106) u124 124),Z1326,Z1326⟩,⟨(R Z2264 u48 48),Z7077,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3037 121),(R Z7753 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z5100 u27 27),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R (R Z5867 u63 63) u124 124),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R u112 Z2497 112),(R Z7256 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5319 u27 27),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,Z6720,Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z7466,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4303 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,(R Z5484 u27 27),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6934,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,Z7647,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z577 68),(R Z4681 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1377,(R Z5755 u106 106),Z1377,Z1377⟩,⟨Z2344,Z7124,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7829 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R Z5182 u63 63),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨Z1726,Z6156,Z1726,Z1726⟩,⟨Z2560,(R Z7292 u64 64),Z2560,Z2560⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R Z5376 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z6785,Z1971,Z1971⟩,⟨(R u53 Z2760 53),(R Z7500 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,(R (R Z4367 u27 27) u63 63),Z387,Z387⟩,⟨Z1231,(R (R Z5506 u27 27) u124 124),Z1231,Z1231⟩,⟨Z2161,Z6989,Z2161,Z2161⟩,⟨(R u121 Z2934 121),(R Z7681 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4725 u63 63) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1441 u96 96),(R (R Z5783 u106 106) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u78 Z2384 78),Z7184,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3242⟩,⟨⟨Z875,(R (R Z5217 u23 23) u27 27),Z875,Z875⟩,⟨Z1789,Z6318,Z1789,Z1789⟩,⟨Z2610,Z7343,Z2610,Z2610⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5275 u23 23) u106 106),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z6490 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,Z7407,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z213 65),Z4175,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,(R (R (R Z5421 u27 27) u29 29) u106 106),Z1113,Z1113⟩,⟨(R u103 Z2024 103),Z6844,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2836 117),(R Z7551 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z464,Z4499,Z464,Z464⟩,⟨Z1300,(R Z5562 u29 29),Z1300,Z1300⟩,⟨Z2234,Z7043,Z2234,Z2234⟩,⟨(R u57 Z2954 57),(R Z7722 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z5074 u29 29),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1533,(R (R Z5836 u63 63) u124 124),Z1533,Z1533⟩,⟨(R u112 Z2485 112),Z7234,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z5303 u23 23),Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z6626 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2718 u124 124),Z7439,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4238 u23 23),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1158,(R (R Z5464 u27 27) u106 106),Z1158,Z1158⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6906,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z2894,Z7620,Z2894,Z2894⟩⟩,⟨⟨Z546,(R (R Z4586 u63 63) u106 106),Z546,Z546⟩,⟨Z1330,(R Z5679 u63 63),Z1330,Z1330⟩,⟨(R u112 Z2273 112),(R Z7081 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3041 121),(R Z7762 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z5107 u29 29),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 Z1620 32),(R Z5871 u63 63),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2501 112),(R Z7271 u64 64),(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R Z5326 u27 27) u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z6737,Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z7475,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4311 u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1198,(R Z5494 u27 27),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z6942,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,(R Z7651 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z586 68),(R Z4692 u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1389 u95 95),(R Z5759 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2348,Z7132,Z2348,Z2348⟩,⟨(R Z3180 u64 64),Z7838,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5192 u63 63),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1736,Z6222,Z1736,Z1736⟩,⟨Z2582,Z7299,Z2582,Z2582⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3881,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,Z5386,Z1076,Z1076⟩,⟨Z1975,Z6791,Z1975,Z1975⟩,⟨(R u117 Z2780 117),Z7510,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4381 u29 29) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1235,(R Z5524 u29 29),Z1235,Z1235⟩,⟨Z2196,(R Z7000 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z7685,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4729 u63 63),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5788 u63 63) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u78 Z2394 78),Z7190,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R Z3261 u95 95)⟩,⟨⟨Z885,(R (R (R Z5221 u23 23) u27 27) u63 63),Z885,Z885⟩,⟨Z1799,Z6336,Z1799,Z1799⟩,⟨Z2634,(R Z7352 u64 64),Z2634,Z2634⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,(R (R Z5282 u23 23) u124 124),Z945,Z945⟩,⟨(R u68 Z1854 68),Z6515,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2684,Z7421,Z2684,Z2684⟩⟩,⟨⟨Z225,Z4184,Z225,Z225⟩,⟨Z1117,(R (R Z5426 u27 27) u29 29),Z1117,Z1117⟩,⟨(R u103 Z2028 103),(R Z6862 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7563 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4510 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1310,(R (R Z5580 u29 29) u63 63),Z1310,Z1310⟩,⟨Z2238,Z7056,Z2238,Z2238⟩,⟨(R u121 Z2979 121),(R Z7726 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z5090 u27 27),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1544,Z5858,Z1544,Z1544⟩,⟨(R u112 Z2489 112),Z7241,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z5308 u23 23),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6670 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2729 53),(R Z7443 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4250 u23 23) u63 63),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1167,(R (R (R Z5470 u27 27) u106 106) u124 124),Z1167,Z1167⟩,⟨(R u112 Z2067 112),Z6914,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2898,Z7633,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),(R Z4619 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,Z5694,Z1336,Z1336⟩,⟨Z2299,Z7104,Z2299,Z2299⟩,⟨(R Z3074 u64 64),(R Z7768 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5137 u63 63),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),Z5986,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2505 112),Z7280,(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3860,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z5334 u29 29),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z6756,Z1957,Z1957⟩,⟨(R u117 Z2752 117),Z7479,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4316 u27 27) u29 29),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R (R Z5498 u27 27) u63 63),Z1211,Z1211⟩,⟨Z2138,Z6956,Z2138,Z2138⟩,⟨(R u57 Z2921 57),Z7668,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4704,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1393 u95 95),(R (R Z5767 u63 63) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2365,Z7159,Z2365,Z2365⟩,⟨Z3197,Z7844,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5205 u23 23) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u106 106),Z6236,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2600,Z7305,Z2600,Z2600⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4122 u23 23),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1090,Z5395,Z1090,Z1090⟩,⟨(R u103 Z2007 103),Z6815,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2784 117),Z7516,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4388 u29 29),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z5543 u29 29) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z7024,Z2212,Z2212⟩,⟨(R u121 Z2942 121),Z7693,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5058 u23 23) u27 27),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1495 u95 95),(R Z5795 u63 63),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z7196,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,(R u112 Z3298 112)⟩,⟨⟨Z892,(R (R Z5229 u23 23) u29 29),Z892,Z892⟩,⟨(R u103 Z1808 103),Z6358,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,Z7373,Z2649,Z2649⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,(R Z5253 u23 23),Z905,Z905⟩,⟨(R u4 Z1827 4),Z6442,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z7394 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z181 1),(R Z4136 u29 29),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1101,Z5408,Z1101,Z1101⟩,⟨(R u103 Z2013 103),Z6826,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2789 117),Z7526,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u29 29),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z7033 u64 64),Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7707,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z5065 u23 23),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1500,(R (R Z5815 u63 63) u124 124),Z1500,Z1500⟩,⟨(R u103 Z2438 103),(R Z7201 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R Z5288 u23 23),Z956,Z956⟩,⟨(R u68 Z1863 68),(R Z6532 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,Z7429,Z2704,Z2704⟩⟩,⟨⟨Z251,(R Z4190 u23 23),Z251,Z251⟩,⟨Z1123,(R (R Z5444 u27 27) u106 106),Z1123,Z1123⟩,⟨(R (R Z2052 u39 39) u48 48),Z6884,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2878,(R Z7587 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z529,(R Z4567 u106 106),Z529,Z529⟩,⟨Z1316,(R Z5663 u106 106),Z1316,Z1316⟩,⟨Z2245,Z7071,Z2245,Z2245⟩,⟨(R u57 Z3002 57),(R Z7732 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z5097 u27 27),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 (R u31 Z1608 31) 32),Z5864,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨(R u112 Z2494 112),(R Z7247 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5313 u27 27) u29 29),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1935,Z6696,Z1935,Z1935⟩,⟨(R u117 Z2739 117),Z7462,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4276 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1179 u95 95),(R Z5479 u27 27),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2083,Z6928,Z2083,Z2083⟩,⟨Z2904,Z7640,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z564 4),(R Z4648 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1370,(R Z5704 u63 63),Z1370,Z1370⟩,⟨Z2322,Z7120,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7814 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R Z5164 u63 63),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨Z1706,(R Z6098 u64 64),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7289 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z5355,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z6775,Z1966,Z1966⟩,⟨(R u53 Z2757 53),(R Z7485 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4340 u27 27),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,(R (R Z5503 u27 27) u124 124),Z1224,Z1224⟩,⟨Z2157,Z6979,Z2157,Z2157⟩,⟨(R u121 Z2931 121),(R Z7677 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4719 u63 63),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1413 32),(R (R Z5780 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7177,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3207,(R Z7851 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5213 u23 23) u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨Z2607,Z7338,Z2607,Z2607⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R (R Z5272 u23 23) u106 106),Z914,Z914⟩,⟨(R u4 Z1834 4),Z6470,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z7401,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z4167,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1105,(R (R Z5416 u63 63) u124 124),Z1105,Z1105⟩,⟨(R u103 Z2021 103),Z6833,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2833 117),Z7542,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z456,(R (R Z4420 u29 29) u63 63),Z456,Z456⟩,⟨Z1294,(R (R Z5558 u29 29) u63 63),Z1294,Z1294⟩,⟨Z2228,Z7038,Z2228,Z2228⟩,⟨(R u57 Z2951 57),Z7715,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z5071 u23 23),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1518,Z5830,Z1518,Z1518⟩,⟨(R u112 Z2482 112),Z7227,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R Z5299 u23 23),Z966,Z966⟩,⟨(R u53 Z1888 53),(R Z6566 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2715,(R Z7433 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u78 Z262 78),(R Z4230 u23 23),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1127,(R Z5450 u27 27),Z1127,Z1127⟩,⟨(R Z2056 u48 48),Z6901,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2885 u64 64),Z7609,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z543,(R (R Z4579 u106 106) u124 124),Z543,Z543⟩,⟨Z1327,(R Z5670 u106 106),Z1327,Z1327⟩,⟨Z2266,Z7078,Z2266,Z2266⟩,⟨(R u121 Z3038 121),Z7755,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5101 u27 27) u63 63),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5868 u63 63),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨(R u112 Z2498 112),Z7266,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5323 u27 27),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,(R Z6730 u64 64),Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z7468,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4308,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1195,(R (R Z5485 u27 27) u124 124),Z1195,Z1195⟩,⟨(R u57 Z2102 57),Z6935,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2908,Z7648,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z580 68),(R Z4683 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1381,(R Z5756 u106 106),Z1381,Z1381⟩,⟨Z2345,Z7126,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7831 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R Z5186 u63 63),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨Z1729,Z6162,Z1729,Z1729⟩,⟨Z2572,Z7295,Z2572,Z2572⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z5379 u106 106) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z6787,Z1972,Z1972⟩,⟨(R u53 Z2761 53),Z7502,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4368 u27 27) u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R (R (R Z5507 u27 27) u63 63) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2162,(R Z6991 u64 64),Z2162,Z2162⟩,⟨(R u121 Z2935 121),Z7682,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z644,(R (R Z4726 u63 63) u124 124),Z644,Z644⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5785 u63 63) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2388 112),Z7185,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3258⟩,⟨⟨Z877,(R (R Z5218 u23 23) u27 27),Z877,Z877⟩,⟨(R u103 Z1792 103),Z6326,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2611,Z7347,Z2611,Z2611⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5276 u23 23) u63 63) u106 106),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u68 Z1848 68),(R Z6492 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z7408,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z214 65),Z4176,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1114,(R (R Z5422 u27 27) u29 29),Z1114,Z1114⟩,⟨(R u103 Z2025 103),(R Z6847 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2843 117),Z7553,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4501 u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1302,(R (R Z5563 u29 29) u124 124),Z1302,Z1302⟩,⟨Z2235,Z7049,Z2235,Z2235⟩,⟨(R u57 Z2955 57),Z7723,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z696 78),Z5084,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1534 78),(R Z5837 u63 63),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2486 112),Z7235,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5304 u23 23) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z6628 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),Z7440,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4242 u23 23) u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1161,(R (R Z5465 u27 27) u106 106),Z1161,Z1161⟩,⟨(R u103 Z2062 103),Z6907,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2895,Z7624,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4588 u63 63) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1332,Z5683,Z1332,Z1332⟩,⟨(R u112 Z2275 112),Z7083,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3060,Z7764,Z3060,Z3060⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z5113 u29 29),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u32 Z1623 32),(R (R Z5872 u63 63) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2502 112),Z7275,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3854,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R Z5328 u29 29),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1950,Z6738,Z1950,Z1950⟩,⟨(R u117 Z2748 117),Z7476,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4312 u63 63),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1202 32),(R Z5495 u27 27),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2126 121),Z6943,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),Z7663,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4693,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1390 u95 95),(R (R Z5760 u63 63) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2353,Z7133,Z2353,Z2353⟩,⟨(R Z3181 u64 64),(R Z7839 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5194 u23 23) u29 29),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,Z6224,Z1738,Z1738⟩,⟨Z2585,Z7301,Z2585,Z2585⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3954,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1082,(R Z5389 u63 63),Z1082,Z1082⟩,⟨Z1976,(R Z6792 u64 64),Z1976,Z1976⟩,⟨(R u117 Z2781 117),(R Z7511 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4382 u29 29) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1256 u27 27) u29 29),(R Z5527 u29 29),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z2198,(R Z7015 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R Z7686 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4730 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5791,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2401,Z7191,Z2401,Z2401⟩,(R Z3263 u95 95)⟩,⟨⟨Z887,(R (R Z5223 u23 23) u29 29),Z887,Z887⟩,⟨(R u103 Z1802 103),Z6340,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2635,Z7358,Z2635,Z2635⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z5283 u23 23),Z948,Z948⟩,⟨(R u68 Z1857 68),Z6518,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,Z7423,Z2689,Z2689⟩⟩,⟨⟨Z228,(R Z4185 u63 63),Z228,Z228⟩,⟨Z1118,(R (R Z5427 u27 27) u29 29),Z1118,Z1118⟩,⟨(R u103 Z2029 103),Z6871,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2847 117),(R Z7566 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,(R Z4511 u63 63),Z493,Z493⟩,⟨Z1311,(R (R Z5583 u29 29) u63 63),Z1311,Z1311⟩,⟨Z2239,Z7065,Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z7727,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5092 u27 27) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1545 78),(R Z5859 u63 63),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2490 112),Z7242,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5309 u23 23) u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6676,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2735 53),Z7449,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4252 u23 23) u63 63),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1174,(R (R Z5471 u27 27) u106 106),Z1174,Z1174⟩,⟨(R u112 Z2070 112),Z6915,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2900,Z7635,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z557 4),(R Z4620 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,Z5696,Z1337,Z1337⟩,⟨Z2316,(R Z7106 u64 64),Z2316,Z2316⟩,⟨(R Z3075 u64 64),(R Z7802 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z5151 u106 106),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R u65 Z1689 65),Z5990,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2506 112),(R Z7282 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1023,(R Z5336 u29 29),Z1023,Z1023⟩,⟨Z1961,Z6758,Z1961,Z1961⟩,⟨Z2753,Z7480,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),(R Z4322 u27 27),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,(R Z5499 u27 27),Z1212,Z1212⟩,⟨Z2147,(R Z6958 u64 64),Z2147,Z2147⟩,⟨(R u57 Z2922 57),Z7670,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,(R Z4705 u63 63),Z599,Z599⟩,⟨Z1394,(R Z5774 u106 106),Z1394,Z1394⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z7169 u64 64),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3199,(R Z7845 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5207 u23 23) u63 63),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1761,Z6280,Z1761,Z1761⟩,⟨Z2601,(R Z7306 u64 64),Z2601,Z2601⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4124 u23 23),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1093,(R Z5396 u63 63),Z1093,Z1093⟩,⟨(R u103 Z2008 103),Z6821,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2785 117),Z7518,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5546 u29 29) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z7026 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z7694,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5059 u23 23) u29 29),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1496 u95 95),Z5805,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u112 Z2430 112),Z7197,(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u112 Z3304 112)⟩,⟨⟨Z895,(R (R Z5230 u23 23) u29 29),Z895,Z895⟩,⟨Z1815,Z6362,Z1815,Z1815⟩,⟨Z2659,(R Z7376 u64 64),Z2659,Z2659⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R Z5254 u23 23),Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z6446 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,Z7395,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z4142,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1102,(R Z5411 u63 63),Z1102,Z1102⟩,⟨(R u103 Z2014 103),(R Z6828 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2805,Z7527,Z2805,Z2805⟩⟩,⟨⟨Z436,(R (R Z4417 u29 29) u63 63),Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5551 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z7034,Z2223,Z2223⟩,⟨(R u57 Z2948 57),Z7708,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5067 u23 23),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1511 32),(R Z5816 u63 63),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u103 Z2441 103),Z7212,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5290 u23 23),Z958,Z958⟩,⟨(R u68 Z1864 68),Z6538,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,Z7430,Z2705,Z2705⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4198 u23 23) u29 29),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1124,(R Z5445 u27 27),Z1124,Z1124⟩,⟨(R Z2053 u39 39),Z6886,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2880 u64 64),Z7594,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z535,(R Z4569 u106 106),Z535,Z535⟩,⟨Z1317,(R Z5664 u106 106),Z1317,Z1317⟩,⟨Z2256,Z7072,Z2256,Z2256⟩,⟨(R u57 Z3013 57),Z7744,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z5098 u27 27),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z5865 u63 63),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨(R u112 Z2495 112),Z7253,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3827,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z5315 u27 27),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R Z6700 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z7464,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4293,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1180 u95 95),(R (R Z5480 u27 27) u63 63),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2086 57),Z6929,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2905,Z7641,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z566 4),Z4673,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1375,(R (R Z5706 u63 63) u124 124),Z1375,Z1375⟩,⟨Z2334,Z7122,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7816 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z5168,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1712,(R Z6100 u64 64),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7290,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z5362 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z6781,Z1968,Z1968⟩,⟨(R u53 Z2758 53),Z7486,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4362 u27 27),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),(R Z5504 u27 27),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2159,(R Z6981 u64 64),Z2159,Z2159⟩,⟨(R u121 Z2932 121),Z7678,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4720 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1422,(R Z5781 u106 106),Z1422,Z1422⟩,⟨Z2382,Z7178,Z2382,Z2382⟩,⟨Z3208,(R Z7852 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z859,(R (R Z5214 u23 23) u27 27),Z859,Z859⟩,⟨(R Z1787 u39 39),Z6306,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2608,Z7340,Z2608,Z2608⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R Z5273 u23 23) u106 106),Z915,Z915⟩,⟨(R u4 Z1836 4),Z6478,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z7403,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z4169,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,(R Z5417 u63 63),Z1108,Z1108⟩,⟨(R u103 Z2022 103),Z6835,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2834 117),Z7544,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4491,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1296,(R Z5560 u29 29),Z1296,Z1296⟩,⟨Z2230,Z7041,Z2230,Z2230⟩,⟨(R u57 Z2952 57),(R Z7717 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5072 u23 23) u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1531,(R Z5831 u63 63),Z1531,Z1531⟩,⟨(R u112 Z2483 112),Z7230,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R (R Z5300 u23 23) u124 124),Z967,Z967⟩,⟨(R u53 Z1891 53),(R Z6568 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2716 u124 124),Z7434,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4233 u23 23),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1128,(R (R Z5451 u27 27) u124 124),Z1128,Z1128⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6902,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨Z2890,(R Z7611 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4580 u106 106) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1328,(R (R Z5671 u63 63) u106 106),Z1328,Z1328⟩,⟨(R Z2267 u48 48),Z7079,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3039 121),(R Z7758 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z5103 u29 29),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1617 32),(R Z5869 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u112 Z2499 112),Z7268,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5324 u27 27) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1946,Z6734,Z1946,Z1946⟩,⟨(R u117 Z2744 117),Z7471,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4309 u63 63),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1196 32),(R Z5486 u27 27),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2121 121),Z6936,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2909,Z7649,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z581 68),Z4688,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1387,(R Z5757 u106 106),Z1387,Z1387⟩,⟨Z2346,(R Z7127 u64 64),Z2346,Z2346⟩,⟨Z3158,(R Z7836 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z758,(R Z5189 u63 63),Z758,Z758⟩,⟨Z1734,(R Z6166 u64 64),Z1734,Z1734⟩,⟨Z2576,Z7296,Z2576,Z2576⟩,Z3555⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5381 u63 63) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6789,Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z7504,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4374 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u96 96),(R (R Z5508 u27 27) u63 63),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,Z6997,Z2189,Z2189⟩,⟨(R u121 Z2936 121),Z7683,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,(R (R Z4727 u63 63) u124 124),Z645,Z645⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5786 u106 106) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7186,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,(R Z3259 u95 95)⟩,⟨⟨Z879,(R (R (R Z5219 u23 23) u27 27) u124 124),Z879,Z879⟩,⟨(R u103 Z1796 103),Z6330,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2613,Z7349,Z2613,Z2613⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u27 27),(R Z5280 u23 23),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),Z6494,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,Z7412,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z218 65),(R Z4177 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1115,(R (R Z5423 u27 27) u29 29),Z1115,Z1115⟩,⟨(R u103 Z2026 103),Z6859,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7561,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4508,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1305,(R (R Z5565 u29 29) u63 63),Z1305,Z1305⟩,⟨Z2236,Z7050,Z2236,Z2236⟩,⟨(R u57 Z2956 57),Z7724,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z5087 u63 63),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1536 78),Z5855,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2487 112),(R Z7237 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z5305 u23 23),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z6650 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z7441,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z277,(R Z4246 u23 23),Z277,Z277⟩,⟨Z1162,(R (R Z5467 u27 27) u106 106),Z1162,Z1162⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6912,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z2896,Z7627,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z551 4),Z4599,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1334,Z5685,Z1334,Z1334⟩,⟨(R (R Z2292 u106 106) u124 124),Z7089,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3072,(R Z7765 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5114 u29 29) u63 63),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5970,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u112 Z2503 112),(R Z7277 u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R (R Z5330 u29 29) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z6744,Z1951,Z1951⟩,⟨(R u117 Z2750 117),Z7477,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4314 u27 27) u29 29),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u23 23),(R (R Z5496 u27 27) u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2128 121),Z6944,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z7664,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4697 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1391,(R Z5762 u106 106),Z1391,Z1391⟩,⟨Z2354,Z7134,Z2354,Z2354⟩,⟨(R Z3182 u64 64),(R Z7841 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5200 u23 23),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6226,Z1744,Z1744⟩,⟨Z2598,Z7303,Z2598,Z2598⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3962 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1087,Z5392,Z1087,Z1087⟩,⟨(R u103 Z2004 103),Z6796,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2782 117),Z7512,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4384 u29 29) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5531 u29 29) u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z7018,Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R Z7687 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4731 u63 63),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1478,Z5792,Z1478,Z1478⟩,⟨(R u15 Z2414 15),Z7192,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3292⟩,⟨⟨Z888,(R (R (R Z5225 u23 23) u29 29) u106 106),Z888,Z888⟩,⟨(R u103 Z1803 103),Z6342,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2637,Z7359,Z2637,Z2637⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R (R Z5284 u23 23) u63 63),Z950,Z950⟩,⟨(R u68 Z1859 68),Z6520,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z7424,Z2693,Z2693⟩⟩,⟨⟨Z244,(R Z4186 u63 63),Z244,Z244⟩,⟨Z1119,(R (R (R Z5428 u27 27) u29 29) u124 124),Z1119,Z1119⟩,⟨Z2030,(R Z6873 u64 64),Z2030,Z2030⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7575,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4512 u63 63),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1312,(R (R Z5584 u29 29) u124 124),Z1312,Z1312⟩,⟨Z2240,(R Z7067 u64 64),Z2240,Z2240⟩,⟨(R (R Z2998 u106 106) u124 124),Z7728,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z701 78),(R Z5093 u27 27),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1546 78),(R Z5860 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2491 112),Z7243,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R u4 Z984 4),(R (R Z5310 u23 23) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z6682,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),Z7450,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4260 u29 29),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1176 u95 95),(R (R (R Z5472 u27 27) u63 63) u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u112 Z2071 112),(R Z6916 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2901,Z7637,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z560 4),Z4629,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,(R Z5697 u63 63),Z1338,Z1338⟩,⟨Z2318,Z7107,Z2318,Z2318⟩,⟨(R Z3077 u64 64),Z7805,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5153 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7284,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1030 53),(R (R Z5337 u29 29) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1962,Z6760,Z1962,Z1962⟩,⟨(R u53 Z2754 53),(R Z7482 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4324 u27 27),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,(R (R Z5500 u27 27) u124 124),Z1215,Z1215⟩,⟨Z2149,Z6968,Z2149,Z2149⟩,⟨(R u57 Z2928 57),(R Z7672 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4706 u63 63),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1407 32),(R (R Z5776 u106 106) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z7171 u64 64),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3200,(R Z7847 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5208 u23 23) u27 27) u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z6284,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z7317,Z2602,Z2602⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4130 u27 27),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1097,Z5403,Z1097,Z1097⟩,⟨(R u103 Z2009 103),Z6823,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2786 117),(R Z7521 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4400 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5547 u29 29) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z7028,Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z7695,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z5061 u23 23),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1497 u95 95),(R Z5806 u63 63),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z7198,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z897,(R (R Z5233 u23 23) u29 29),Z897,Z897⟩,⟨Z1818,Z6386,Z1818,Z1818⟩,⟨Z2660,Z7384,Z2660,Z2660⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29039 ok29039)
