import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s34319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 8117423166527531106340) (lf 90117)) (node (lf 810742502000967812) (lf 1135019265344110668) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 8265123241897275113548) (lf 15503794375) (lf 15503794375)) (node (lf 1859747) (lf 107758783856700) (lf 1859747) (lf 1859747))) (node (node (lf 1253509) (lf 3195205) (lf 1153049062720471132) (lf 1253509)) (node (lf 130304007577765) (lf 1135033558861054054) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1035951066443448416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056431) (lf 7010501415318493364236) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 1116987273641754668) (lf 1466531) (lf 1466531)) (node (lf 14564237461) (lf 1022424877082640398) (lf 14564237461) (lf 14564237461)) (node (lf 8892402629997261095088) (lf 1153003977911222292) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797005) (lf 1144009971790233646) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078634) (lf 9371909858729212428340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057741) (lf 1022418281220735008) (lf 68725987057741) (lf 68725987057741)) (node (lf 13872496543863466033208) (lf 7010483408616565243930) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1138823) (lf 3293461) (lf 8560118009296671146032) (lf 1138823)) (node (lf 2751782949) (lf 1008926169741606917) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 8855473095452583051340) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 1022425979815510078) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3211601) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1144052852877934716) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855441318030) (lf 1117019159478976612) (lf 130855441318030) (lf 130855441318030)) (node (lf 7315693613) (lf 8560262104693537964044) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 7896044228741662457902) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441748119) (lf 124804502355988) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 1153012774004375572) (lf 2007267) (lf 2007267))) (node (node (lf 2214813711) (lf 1035926879268028468) (lf 2214813711) (lf 2214813711)) (node (lf 12819325103) (lf 1135006070466183220) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1022418281489170468) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 6789194540624220913696) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3211559) (lf 855785088431390776) (lf 1155205)) (node (lf 15637749925) (lf 123154362826848) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 9150593984532266614870) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642281) (lf 140752723689542) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988683) (lf 3318163) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 9371756731943835041836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 16845135932) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 693632411967373326) (lf 16175194343) (lf 16175194343))) (node (node (lf 963853893275631750) (lf 963864887183458348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577257623) (lf 8265123225404600696878) (lf 16577257623) (lf 16577257623)) (node (lf 12691900403601495359512) (lf 82470016352278) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121131109) (lf 1153042460818767892) (lf 8121131109) (lf 8121131109))) (node (node (lf 188431) (lf 981886982274367546) (lf 188431) (lf 188431)) (node (lf 17248493729) (lf 963872581550260282) (lf 17248493729) (lf 17248493729)) (node (lf 6510321745) (lf 1022421580158320678) (lf 6510321745) (lf 6510321745)) (node (lf 1153060609606975708) (lf 140748226265120) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 598023) (lf 3178809) (lf 140751984590908) (lf 598023)) (node (lf 12550758563) (lf 126452763508836) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621220008) (lf 6051171644292049518604) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 3288473615) (lf 3391851) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 9298122878036193493036) (lf 11879702673) (lf 11879702673)) (node (lf 1728707) (lf 1022438071088152588) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 1153018271159943182) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780629) (lf 1144008872412823596) (lf 10805780629) (lf 10805780629)) (node (lf 1515689) (lf 9372080992216517935150) (lf 1515689) (lf 1515689)) (node (lf 136904298930377) (lf 124804905009178) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476967587) (lf 963882479503720524) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 9298167921729048674362) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709622460577) (lf 1022438073504071728) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249050873) (lf 1153012775078117412) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 1153040262869221412) (lf 155655)) (node (lf 88859811084653856798556166) (lf 981902375571374166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 9298140910026889052236) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 114355853721660) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1384593) (lf 3342661) (lf 1384593) (lf 1384593)) (node (lf 1062946280693907620) (lf 1144040758250029158) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1144037459110953056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 792710504258076684) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 9150620983040286703660) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 1022438071222370318) (lf 16443285653) (lf 16443285653)) (node (lf 974965) (lf 6789122476433113088020) (lf 974965) (lf 974965))) (node (node (lf 14832328845) (lf 918833289090400308) (lf 14832328845) (lf 14832328845)) (node (lf 9224227823600260169882) (lf 9150566944242804670516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1130507970812559392) (lf 15101305051) (lf 15101305051)) (node (lf 141303956283609) (lf 1153022670011826202) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1204363) (lf 3326231) (lf 990888681219260464) (lf 1204363)) (node (lf 3288670245) (lf 1035947767908483077) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 9372026965513663807564) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 140752723623998) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624270987) (lf 3342673) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 9150368781461153497132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 1144046255204073572) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 5534689832924518449166) (lf 16980517101) (lf 16980517101))) (node (node (lf 1243022086067363844) (lf 9060515845) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098977826827436180) (lf 9150422825756193669166) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 1022431474555158548) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 7010591491709087449108) (lf 2023651) (lf 2023651))) (node (node (lf 4228128791) (lf 1116991672560844852) (lf 4228128791) (lf 4228128791)) (node (lf 17114325167) (lf 9371981916323250487348) (lf 17114325167) (lf 17114325167)) (node (lf 6510305367) (lf 1022424878559035428) (lf 6510305367) (lf 6510305367)) (node (lf 2089211) (lf 7969786161343779700768) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3375405) (lf 1153025970560024632) (lf 1105927)) (node (lf 8560118009301034123428) (lf 1080987064797626464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794251) (lf 1117010363385938006) (lf 1794251) (lf 1794251)) (node (lf 108807751488355205353373736) (lf 1130524466708447312) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13758505101) (lf 3424613) (lf 13758505101) (lf 13758505101)) (node (lf 62125695688745) (lf 9150422824656682041388) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556937) (lf 1022401787203895308) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 6789122473134578204686) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410071) (lf 1008900883457245228) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675349635222) (lf 9371927869829187059758) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384969) (lf 1022435872735952918) (lf 14564384969) (lf 14564384969)) (node (lf 7852564533) (lf 7010456384819777716246) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830169) (lf 1008908580172857402) (lf 6509830169) (lf 6509830169)) (node (lf 140750240546976) (lf 9371909862027747311674) (lf 140750240546976) (lf 140750240546976)) (node (lf 6510223393) (lf 1022435873809694758) (lf 6510223393) (lf 6510223393)) (node (lf 14093884496544902529086) (lf 7305793446681575456800) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335889) (lf 3309881) (lf 8560262132181328658494) (lf 335889)) (node (lf 33538393350181) (lf 136348368306276) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1135026961187111002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909387) (lf 6051198665889813790732) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3539307) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 8486484153190006341676) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1022398488803180558) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 1153025967741452302) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563942553) (lf 963865986695086126) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 837768493448773684) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 1022425977399590938) (lf 6241869851) (lf 6241869851)) (node (lf 16712130775) (lf 140747555176470) (lf 16712130775) (lf 16712130775))) (node (node (lf 1351717) (lf 1008918475643289676) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 9372026955618059157562) (lf 13490495683) (lf 13490495683)) (node (lf 1013430876934635680) (lf 101161714024504) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 17249018081) (lf 8560081973902582349860) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286731) (lf 3260685) (lf 8560081975002093977638) (lf 286731)) (node (lf 11745435815) (lf 1035945570965700694) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 8855446073854818779212) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 120952923586620) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646761) (lf 3260743) (lf 1646761) (lf 1646761)) (node (lf 1062946280693858444) (lf 1144046255204073479) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730767) (lf 9371981940512506298464) (lf 16040730767) (lf 16040730767)) (node (lf 9224444023323630321834) (lf 1153022669072302092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 9298276000423524368428) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070428668052) (lf 1022399588717477908) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974947) (lf 1153009475469443092) (lf 974947) (lf 974947))) (node (node (lf 14832279693) (lf 1008905279020367877) (lf 14832279693) (lf 14832279693)) (node (lf 68723570810925) (lf 8486511179185817124916) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 1022435873407041568) (lf 14832853197) (lf 14832853197)) (node (lf 136904835801273) (lf 1153042461221421082) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597587) (lf 3277089) (lf 1153025970023153712) (lf 1597587)) (node (lf 7046832169) (lf 1117012563281772634) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 981902373222563926) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 1022438074846249028) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 7527082324569524437036) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078755344) (lf 9298240003512342544486) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16980484269) (lf 5903633721598635327502) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 783720902088310828) (lf 12147925139) (lf 12147925139)) (node (lf 12819308695) (lf 8043699246124900122670) (lf 12819308695) (lf 12819308695)) (node (lf 9076770979996205891734) (lf 140752723279892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056403) (lf 855765297222090772) (lf 2056403) (lf 2056403))) (node (node (lf 516129) (lf 1135006071204577332) (lf 516129) (lf 516129)) (node (lf 12819308721) (lf 9372062981116543303732) (lf 12819308721) (lf 12819308721)) (node (lf 794711) (lf 1022438072698765348) (lf 794711) (lf 794711)) (node (lf 68727329235005) (lf 7010591498306157215776) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 581639) (lf 3457327) (lf 882809985133166652) (lf 581639)) (node (lf 3959808043) (lf 1117015861950873696) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 9298239994716249522262) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 140754334384208) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154255887) (lf 3359079) (lf 3154255887) (lf 3154255887)) (node (lf 11215841098488869093392) (lf 8265060173910305767468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 1022413881831981068) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718383) (lf 7969714093854136991758) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893717) (lf 1035922479140667397) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 9150593962542034059310) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930391) (lf 140754333909014) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072821) (lf 6493974572352735019030) (lf 2072821) (lf 2072821))) (node (node (lf 15100813465) (lf 1080966174210916410) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 8855419042361449857082) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 140754334040102) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153061709118554302) (lf 8560181050895361425440) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 598057) (lf 3440955) (lf 1153035866970128452) (lf 598057)) (node (lf 90673421238059478307651620) (lf 139646903238756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 9298194960918998990938) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 7231799293808627335180) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3441009) (lf 9731956877) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 9371927868729675431980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564352197) (lf 1022405085873045518) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347121) (lf 8117504219226196017166) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6107389979) (lf 95666437914670) (lf 6107389979) (lf 6107389979)) (node (lf 16711622809) (lf 8043699249423435006004) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820241050) (lf 1044959918455324698) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089207) (lf 8117450180428713984022) (lf 2089207) (lf 2089207))) (node (node (lf 88253503491431971867082756) (lf 112159112331340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 8043744298613848326220) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 1022431476971077688) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3195139) (lf 8117396144929766834212) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 140748628918310) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1117010363385823239) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1035940071327170636) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 17180680252) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3440973) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 1144050653854679160) (lf 34637904994343) (lf 34637904994343)) (node (lf 114362766901390) (lf 9298276029010826690656) (lf 114362766901390) (lf 114362766901390)) (node (lf 7584194637) (lf 8117423153333391573004) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 9150395804158429397038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401671) (lf 1022408384810631188) (lf 5973401671) (lf 5973401671)) (node (lf 679987) (lf 7674584206371291693076) (lf 679987) (lf 679987))) (node (node (lf 120957017735308) (lf 98962757812229) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823216705583) (lf 9371954894725486215220) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843421) (lf 140754333990944) (lf 1843421) (lf 1843421)) (node (lf 9187586568371679461560) (lf 738678303845810208) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 106501) (lf 3260709) (lf 1153035865627951152) (lf 106501)) (node (lf 12416524455) (lf 1144034160575987719) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 9298140915524447191126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 1022431477910601798) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 810742497637990444) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206733) (lf 9372081023002843512934) (lf 15101206733) (lf 15101206733)) (node (lf 7584210991) (lf 7010438366023221690382) (lf 7584210991) (lf 7584210991))) (node (node (lf 1482901) (lf 810742499986800684) (lf 1482901) (lf 1482901)) (node (lf 12013854871) (lf 8043744282121173909550) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769431) (lf 1022407285433204758) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 1153025968144105492) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 918836587625283642) (lf 4228079631) (lf 4228079631)) (node (lf 17248542897) (lf 8265060181606887161914) (lf 17248542897) (lf 17248542897)) (node (lf 1040475) (lf 1022413883576811558) (lf 1040475) (lf 1040475)) (node (lf 14020088513050138345532) (lf 855771894291857440) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1630343) (lf 3309873) (lf 140750642249788) (lf 1630343)) (node (lf 11611234443) (lf 1144037459580928096) (lf 11611234443) (lf 11611234443)) (node (lf 51132458688581) (lf 9372081014206750490710) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621465768) (lf 140754334449752) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 783705509597364358) (lf 3228009) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 9371864818334892130348) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 1022424876948422668) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 738668408241160206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893333) (lf 1135001673023848492) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 9371981913024715604014) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711950553) (lf 1022408385213284378) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 8117288050842128351254) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813457) (lf 1144016568389681157) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 1008908577824047162) (lf 14161600707) (lf 14161600707)) (node (lf 141302345474257) (lf 1022424879364341808) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358904033) (lf 1153040262600785952) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1253511) (lf 3244349) (lf 1153040265822011472) (lf 1253511)) (node (lf 97318390292645) (lf 1080990361923141639) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 9372026973210245202010) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 7674566187574735667212) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3424627) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 9298167914032467279916) (lf 12550840499) (lf 12550840499)) (node (lf 14832836805) (lf 1022413881966198798) (lf 14832836805) (lf 14832836805)) (node (lf 132506789224625) (lf 1153040261392826382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111115) (lf 1080959577006932014) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 9371864822732938641460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1022408385615937568) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8560262110191096102934) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 1080976069681348684) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504451858438) (lf 8855401037858544992332) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811075) (lf 140752723574840) (lf 811075) (lf 811075)) (node (lf 3416479) (lf 882795691481989156) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 8560145024297365651492) (lf 155653)) (node (lf 810742502202318980) (lf 1144026464464650316) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023060679) (lf 981896875664425036) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 124807723647036) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384581) (lf 3227973) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1135033558995271782) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1080987063388242016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 7674584201973245181964) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 1135001672419672108) (lf 1466515) (lf 1466515)) (node (lf 16443449493) (lf 1022425976594284558) (lf 16443449493) (lf 16443449493)) (node (lf 9445818464107209818288) (lf 1153006176934510612) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832378011) (lf 1144009971319816199) (lf 14832378011) (lf 14832378011)) (node (lf 1126004372998078618) (lf 8265123228703135580212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567305453124927564) (lf 87967574491168) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 141303956299993) (lf 1153009475872096282) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1204359) (lf 3326229) (lf 1153022671488221232) (lf 1204359)) (node (lf 3288670247) (lf 1008926172224684122) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 9150621000632472748108) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 1022431477373730878) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624254603) (lf 3244369) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585039) (lf 6641611587432091074604) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712209) (lf 1135033558256894052) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 1153040261258608652) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243006692703223812) (lf 3539327) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1098979476296319140) (lf 8043618181331607306286) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1022421578950361108) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 6789194534027151147028) (lf 2007251) (lf 2007251))) (node (node (lf 4228128795) (lf 1035926877187244039) (lf 4228128795) (lf 4228128795)) (node (lf 17114325179) (lf 1144013269855141940) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 90166597746724) (lf 1810637) (lf 1810637)) (node (lf 1007707) (lf 792721499374354464) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3227943) (lf 990893079265771576) (lf 1220741)) (node (lf 12416589993) (lf 1035951066443415557) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 9298167937122211463254) (lf 14698520779) (lf 14698520779)) (node (lf 108807456308923179341512744) (lf 140754334302278) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758472331) (lf 3514795) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 7896044227642150830124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 1022395190134030348) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 7010456380421731205134) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 981879285692973100) (lf 1253401) (lf 1253401)) (node (lf 855785096216887446) (lf 8855419035764380090414) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103972048137830297584074776) (lf 1022424877619511318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131061) (lf 1153049057888632852) (lf 8121131061) (lf 8121131061))) (node (node (lf 516119) (lf 981886979388424199) (lf 516119) (lf 516119)) (node (lf 17248428193) (lf 8855401027962940342330) (lf 17248428193) (lf 17248428193)) (node (lf 6510321697) (lf 1022424878693253158) (lf 6510321697) (lf 6510321697)) (node (lf 1153060609606910172) (lf 7969849211738563002400) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 204805) (lf 3211577) (lf 1044956066809086012) (lf 204805)) (node (lf 12550758539) (lf 126452897726564) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 9298167939321234718810) (lf 51132727140365) (lf 51132727140365)) (node (lf 909421) (lf 6493893502061884063756) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3441003) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 9371909854331165917228) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 1044959917515800588) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 1153022669206519822) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393365) (lf 810743599364210734) (lf 12416393365) (lf 12416393365)) (node (lf 1515673) (lf 7896044232040197341236) (lf 1515673) (lf 1515673)) (node (lf 136904298930329) (lf 1022421579353014298) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 1153022669743390742) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 981896877879017548) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 9371954898024021098554) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345441441) (lf 1044959919931719728) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050865) (lf 6789194542823244169252) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 286727) (lf 3178765) (lf 1153042461892509732) (lf 286727)) (node (lf 10847144904496058220550) (lf 1008923973201428566) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503909063) (lf 9371927886321861476428) (lf 15503909063) (lf 15503909063)) (node (lf 107598382910851810972958756) (lf 124808529051708) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1646737) (lf 3162439) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 1135039056419192944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415695) (lf 8855473106447699329120) (lf 14027415695) (lf 14027415695)) (node (lf 2056395) (lf 7010555458514021908492) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579237) (lf 9298194935630231552044) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854691524) (lf 1044959917650018318) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 958563) (lf 720657308266528788) (lf 958563) (lf 958563))) (node (node (lf 10805747853) (lf 963869285229969460) (lf 10805747853) (lf 10805747853)) (node (lf 33539064504365) (lf 9298140896832749518900) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 1022424878290599968) (lf 14832853197) (lf 14832853197)) (node (lf 141303956185305) (lf 855768595756974106) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1335435) (lf 3178785) (lf 1044931877553012784) (lf 1335435)) (node (lf 3825541157) (lf 1035947769988956250) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 9372062994310682837068) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 1022425980218163268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476885643) (lf 3178841) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 9297942734051098345516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078755400) (lf 1135043453861691492) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177933) (lf 5903624714399380570126) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268876947) (lf 126452897726469) (lf 10268876947) (lf 10268876947)) (node (lf 1098979476296204436) (lf 9297996778346138517550) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108004270019068102) (lf 1022435872601735188) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023635) (lf 8117396136133673811988) (lf 2023635) (lf 2023635))) (node (node (lf 270359) (lf 1116991671687872519) (lf 270359) (lf 270359)) (node (lf 17114325179) (lf 9150666023434607001652) (lf 17114325179) (lf 17114325179)) (node (lf 8523620443) (lf 1022425978070679588) (lf 8523620443) (lf 8523620443)) (node (lf 2056411) (lf 8560081971703559094304) (lf 2056411) (lf 2056411)))) (node (node (node (lf 122887) (lf 3440941) (lf 1153035866164822072) (lf 122887)) (node (lf 1400875) (lf 1080987063388209159) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1144031961552814166) (lf 1663115) (lf 1663115)) (node (lf 136905372803303) (lf 1044959922079203408) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758734477) (lf 3457381) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688721) (lf 9371783753541599313964) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353741) (lf 1022405085738827788) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958119) (lf 720654009731645454) (lf 1958119) (lf 1958119))) (node (node (lf 5972893719) (lf 1008900880973791239) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287171734) (lf 1008901980754280494) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711885015) (lf 1022438071759241238) (lf 16711885015) (lf 16711885015)) (node (lf 16980582645) (lf 1153006177068728342) (lf 16980582645) (lf 16980582645))) (node (node (lf 6509830161) (lf 102263507681338) (lf 6509830161) (lf 6509830161)) (node (lf 140750240481440) (lf 8265123232001670463546) (lf 140750240481440) (lf 140750240481440)) (node (lf 53332555800657) (lf 1022438072832983078) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153061709118619886) (lf 7674728328156437577760) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 598033) (lf 3326265) (lf 1153040264614051902) (lf 598033)) (node (lf 26941055082509) (lf 136347495727111) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1144034160576069722) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 6493920523659648335884) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 8855419034664868462636) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 1022399588314824718) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 1153029266276384782) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 9150422829054728552500) (lf 12416622745) (lf 12416622745)) (node (lf 6107586635) (lf 1022431474957811738) (lf 6107586635) (lf 6107586635)) (node (lf 2040055) (lf 8117423158830949711894) (lf 2040055) (lf 2040055))) (node (node (lf 29140078370853) (lf 1008918473160097799) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931139) (lf 9298276008120105762874) (lf 13758931139) (lf 13758931139)) (node (lf 1153045214430691488) (lf 124806918275128) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17248952545) (lf 1153018272636338212) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 548875) (lf 3293453) (lf 1153018272770555942) (lf 548875)) (node (lf 15503532199) (lf 1035945571099918422) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 9150593979034708475980) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 124809334456380) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7379454317793767374980) (lf 3293511) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1144046255808168048) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 9150666047623862812768) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 855760899175579660) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 9372062976718496792620) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269451923604) (lf 1022401787740766228) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974899) (lf 6493992585651732906004) (lf 974899) (lf 974899))) (node (node (lf 87971266199692) (lf 1008905281503756340) (lf 87971266199692) (lf 87971266199692)) (node (lf 1423171021246464044) (lf 8855446060660679245876) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16980353243) (lf 1022438072430329888) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360920) (lf 6125057710773940551712) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597603) (lf 3326241) (lf 7674728336952530599984) (lf 1597603)) (node (lf 7046897705) (lf 1135026961791287386) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 8486484176279750525014) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 1044959921273897028) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217707533) (lf 3293529) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155279) (lf 7896017206044386557996) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716473473078722576) (lf 9372026979807314968678) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906480301) (lf 6493929531958414721038) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147957909) (lf 810742494416699397) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 8265060175009817395246) (lf 12416508055) (lf 12416508055)) (node (lf 1108004270018969750) (lf 140754333892628) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056371) (lf 990873288056471572) (lf 2056371) (lf 2056371))) (node (node (lf 1812127759) (lf 1144013270325116980) (lf 1812127759) (lf 1812127759)) (node (lf 12819308705) (lf 9372080995515052818484) (lf 12819308705) (lf 12819308705)) (node (lf 1040481) (lf 1044959919126413348) (lf 1040481) (lf 1040481)) (node (lf 14020088513050675347548) (lf 7674674284960909033504) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1171591) (lf 3211569) (lf 990896377800671292) (lf 1171591)) (node (lf 11745468587) (lf 1135030259721961477) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 9372026971011221946454) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 1022438076188426328) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961448974183116652550) (lf 3424615) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124826914795126824) (lf 8855355984270085161004) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353681) (lf 1022418279878557708) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958063) (lf 8117288046444081840142) (lf 1958063) (lf 1958063))) (node (node (lf 3825475609) (lf 1080958477495304236) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 9298167915131978907694) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136903762043081) (lf 1022405086678351898) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549813) (lf 6789122477532624715798) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319057) (lf 1116994971229945914) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 9150566947541339553850) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1022418282294476848) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443678910) (lf 1153030366995988512) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 1153042464039993412) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 139646433263623) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323589) (lf 9371981937213971415130) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 7674521151578461880332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3457393) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 1008900881242652716) (lf 1466419) (lf 1466419)) (node (lf 14564352149) (lf 1130491476929937422) (lf 14564352149) (lf 14564352149)) (node (lf 132507057660081) (lf 1153035863346249742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627475) (lf 1035923578652311557) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8265060178308352278580) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 140752723329050) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16577781975) (lf 1153030366324899862) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 112159246549068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 8265105227498765598796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859683) (lf 1022435875017654328) (lf 1859683) (lf 1859683)) (node (lf 3227907) (lf 8560118002699601379364) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 1153042462026727462) (lf 1138821)) (node (lf 15503581351) (lf 1135024762768031830) (lf 15503581351) (lf 15503581351)) (node (lf 5973286981) (lf 1080976068271964236) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 17181728828) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812062219) (lf 3457357) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 1144052852273938437) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074081079438) (lf 9372063005305799114848) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584194605) (lf 1153025967607234572) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 9297969756748374245422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401623) (lf 1022413882368851988) (lf 5973401623) (lf 5973401623)) (node (lf 111830139851395718072385586) (lf 8117306064141126238228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120956615032972) (lf 98964972798004) (lf 120956615032972) (lf 120956615032972)) (node (lf 8523341883) (lf 1035926877187637300) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218701) (lf 1022408385884373028) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445854497302006923448) (lf 1153011675298037792) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 172037) (lf 3309861) (lf 1153040263674527792) (lf 172037)) (node (lf 15637749927) (lf 1144034161180262490) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9371927891819419615318) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 1022435875957178438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797121270128132100) (lf 3490139) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 8486313016404165951532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 9372063014101892137072) (lf 16174948557) (lf 16174948557)) (node (lf 8523735143) (lf 8117243010447808053262) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 837764097616855084) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 8265105211006091182126) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769417) (lf 1022408384944848918) (lf 66526963769417) (lf 66526963769417)) (node (lf 9224480056518695862450) (lf 1153029266679037972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221199) (lf 963872583764852794) (lf 221199) (lf 221199)) (node (lf 17248542881) (lf 9298077849736501100602) (lf 17248542881) (lf 17248542881)) (node (lf 1040471) (lf 1022418281623388198) (lf 1040471) (lf 1040471)) (node (lf 114852565098911132447113276) (lf 936836688792485920) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 57349) (lf 3375413) (lf 140750776483900) (lf 57349)) (node (lf 11745452195) (lf 1144037459110920199) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 1008926170010091610) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110232232) (lf 1044959922884509788) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8043744281021662281772) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 1022425976460066828) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 1153011674090078222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780631) (lf 1135001673158066220) (lf 10805780631) (lf 10805780631)) (node (lf 1515701) (lf 9372026949020989390894) (lf 1515701) (lf 1515701)) (node (lf 15101272217) (lf 1022413882771505178) (lf 15101272217) (lf 15101272217)) (node (lf 8121147495) (lf 1153009475603660822) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 1144016568860000314) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8486511182484352008250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1022425978875985968) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249067249) (lf 1153042461624074272) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1384583) (lf 3350935) (lf 1153042464845299792) (lf 1384583)) (node (lf 97318390292621) (lf 1117019159478976517) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 9298276025712291807322) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941707) (lf 8117288045344570212364) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 16443482329) (lf 1022418280012775438) (lf 16443482329) (lf 16443482329)) (node (lf 141303419117745) (lf 1153042460416114702) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14698373275) (lf 1116988374025961518) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 8043744285419708792884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 792721501991600160) (lf 53332555817037) (lf 53332555817037)) (node (lf 66527500640313) (lf 1153040261929697302) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6641602578041397330052) (lf 1117004866700378188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 9150548943038434689100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 811043) (lf 140754334187576) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 936838887815741476) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 1153025969217847332) (lf 548869)) (node (lf 1368103) (lf 1144026464598868044) (lf 1368103) (lf 1368103)) (node (lf 14430036163) (lf 8855419052257054507084) (lf 14430036163) (lf 14430036163)) (node (lf 59930162274341) (lf 108858295500860) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1646725) (lf 3260741) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 1144040757645852677) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1117015860944076896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 1153011673955860492) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1144008871808630828) (lf 12550824099) (lf 12550824099)) (node (lf 14832672917) (lf 1022431474152505358) (lf 14832672917) (lf 14832672917)) (node (lf 9445818464106941382832) (lf 6051252713483388846100) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403094669) (lf 837768495663366196) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998013082) (lf 8486484157588052852788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305051) (lf 124805307662368) (lf 15101305051) (lf 15101305051)) (node (lf 136905775456473) (lf 1153011674895384602) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335431) (lf 3162391) (lf 855780690384879664) (lf 1335431)) (node (lf 3825541159) (lf 1008926172358901850) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 9371981929517390020684) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 1022435875420307518) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403045515) (lf 3260753) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 8486285994806401679404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 1144040757645852772) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389500973) (lf 1153042460281896972) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836929063844724740) (lf 95666437472263) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319124) (lf 8264979110216524578862) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 1022424877485293588) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 792714902304587796) (lf 2007219) (lf 2007219))) (node (node (lf 270363) (lf 1035926879402246196) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 8855473082258443518004) (lf 1564847) (lf 1564847)) (node (lf 2072797) (lf 124805576097828) (lf 2072797) (lf 2072797)) (node (lf 1007675) (lf 7010555469509138186272) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3309863) (lf 1044936275599523896) (lf 1351813)) (node (lf 15637815465) (lf 1035951068658057312) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 9371954913417183887446) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1022435876628267088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835723) (lf 3375461) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 1022398488668962828) (lf 15101206673) (lf 15101206673)) (node (lf 1974511) (lf 1153006176531857422) (lf 1974511) (lf 1974511))) (node (node (lf 1677910037) (lf 981879282806915079) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 9150566940944269787182) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691900407449987383320) (lf 1022425977131155478) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389566565) (lf 5903651740395191353366) (lf 8389566565) (lf 8389566565))) (node (node (lf 516111) (lf 981886982408585274) (lf 516111) (lf 516111)) (node (lf 104465954111648) (lf 9150548933142830039098) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510288977) (lf 1022425978204897318) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703836) (lf 8117423164328507850784) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 335877) (lf 3227961) (lf 140752253059132) (lf 335877)) (node (lf 1417261) (lf 131950321729636) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 9371954915616207143002) (lf 51132458639373) (lf 51132458639373)) (node (lf 893003) (lf 639588116927201292) (lf 893003) (lf 893003))) (node (node (lf 2214731789) (lf 3457387) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 8265123224305089069100) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 140752723214348) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 140747018305550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 837765197128482862) (lf 14563877013) (lf 14563877013)) (node (lf 2039993) (lf 8043618184630142189620) (lf 2039993) (lf 2039993)) (node (lf 9150593986187843141784) (lf 1130507970409906202) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114800375) (lf 855766396733718550) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476983971) (lf 981896878013235276) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512599404548) (lf 1144016568390025274) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345375905) (lf 140752723509296) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249050849) (lf 792723698397610020) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 1153049058962374692) (lf 548871)) (node (lf 10847144907794660253702) (lf 1008923973335646294) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466154191170060422) (lf 1008918473428697164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 118753900298300) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384601) (lf 3211591) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907596) (lf 1144046255204073477) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730823) (lf 9150621011627589025888) (lf 16040730823) (lf 16040730823)) (node (lf 2056363) (lf 8560081960708442816524) (lf 2056363) (lf 2056363))) (node (node (lf 3422740499) (lf 3375485) (lf 3422740499) (lf 3422740499)) (node (lf 33538661834773) (lf 9371981911925203976236) (lf 33538661834773) (lf 33538661834773)) (node (lf 990910679371776148) (lf 140752723230734) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 958547) (lf 7674566191972782178324) (lf 958547) (lf 958547))) (node (node (lf 14832378005) (lf 963869285364187188) (lf 14832378005) (lf 14832378005)) (node (lf 68723570860085) (lf 9371927873127721943092) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 1022425977802244128) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185273) (lf 140747823611930) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597579) (lf 3211553) (lf 140749300006960) (lf 1597579)) (node (lf 7046766629) (lf 1035947770123173978) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 9372081008709192351820) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 1022431477776384068) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624369291) (lf 3211609) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 9371729710346070769708) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 1144050653250650212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177901) (lf 1153002877996924942) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925139) (lf 139647037456389) (lf 12147925139) (lf 12147925139)) (node (lf 12416606359) (lf 9371783754641110941742) (lf 12416606359) (lf 12416606359)) (node (lf 972895731106496662) (lf 1022438071625023508) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023603) (lf 8560117993903508357140) (lf 2023603) (lf 2023603))) (node (node (lf 4228128783) (lf 1135006071070359604) (lf 4228128783) (lf 4228128783)) (node (lf 140200551866543) (lf 9372026952319524274228) (lf 140200551866543) (lf 140200551866543)) (node (lf 794715) (lf 1022431475628900388) (lf 794715) (lf 794715)) (node (lf 2056379) (lf 1153018272367902752) (lf 2056379) (lf 2056379)))) (node (node (node (lf 188423) (lf 3457325) (lf 1153042463234687032) (lf 188423)) (node (lf 3154485291) (lf 1080987064931844192) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 9150621006130030886998) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404873) (lf 140751447810128) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3506533) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 7896125292435443646508) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 1022407284762116108) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 7010483402019495477262) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797333) (lf 1008900883591462956) (lf 2214797333) (lf 2214797333)) (node (lf 1107989973884518550) (lf 8486511175887282241582) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564384921) (lf 1044959918186889238) (lf 14564384921) (lf 14564384921)) (node (lf 2040053) (lf 6051252714582900473878) (lf 2040053) (lf 2040053))) (node (node (lf 1297089471455625232) (lf 1035930177937129530) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1153025970560958624) (lf 981886980059775034) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 53332555800609) (lf 1044959919260631078) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445881521099734106302) (lf 8117450185926272122912) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335897) (lf 3359035) (lf 1153042463637340222) (lf 335897)) (node (lf 33538393350157) (lf 138547391594596) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 8855473103149164445786) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 1153002877862707212) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3375473) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 9150566939844758159404) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1022401787338113038) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856721) (lf 1153030365788028942) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576596) (lf 981880385204600878) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 9371783757939645825076) (lf 16711622837) (lf 16711622837)) (node (lf 104576584816600607743361050) (lf 1022435873004388378) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 1153025968278323222) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894308389) (lf 1008918475777507404) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758963909) (lf 9372062984415078187066) (lf 13758963909) (lf 13758963909)) (node (lf 1153045214430625952) (lf 1022424879901212728) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9482770506747171700960) (lf 828752495416639524) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 8560118003799113007142) (lf 286739)) (node (lf 11745419427) (lf 1080981567239487574) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 9298167931624653324364) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 127550328954940) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 1135043454465704056) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040648847) (lf 9298240000213807661152) (lf 16040648847) (lf 16040648847)) (node (lf 7584194661) (lf 936825693676208140) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9372080991117006307372) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854576788) (lf 1022405086275698708) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 811091) (lf 7010501419716539875348) (lf 811091) (lf 811091))) (node (node (lf 990879889287708812) (lf 1008905279020367879) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564735) (lf 9150593965840568942644) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1044959918857977888) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812360888) (lf 6493992592248802672672) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 1153029268558086192) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1135026961925505114) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 8855419057754612645974) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 140752723673156) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887652990688889487364) (lf 3342681) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221903) (lf 8043591158634331406380) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 9298276032309361573990) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 6789077437138304417806) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253525) (lf 810742499852582956) (lf 1253525) (lf 1253525)) (node (lf 16577405079) (lf 9298077843139431333934) (lf 16577405079) (lf 16577405079)) (node (lf 1108003719927611542) (lf 1022401787874983958) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 1044916484390223892) (lf 1859795) (lf 1859795))) (node (node (lf 4228079639) (lf 1144013270459334708) (lf 4228079639) (lf 4228079639)) (node (lf 17248542905) (lf 7896125300132025040954) (lf 17248542905) (lf 17248542905)) (node (lf 8523571287) (lf 140752723410980) (lf 8523571287) (lf 8523571287)) (node (lf 14020088513050675347516) (lf 8560118000500578123808) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1237127) (lf 3244337) (lf 1044939574134423612) (lf 1237127)) (node (lf 11611234467) (lf 1135030260326170720) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140427) (lf 9298276023513268551766) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905372803241) (lf 1044959922616074328) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96216999387275) (lf 3457383) (lf 96216999387275) (lf 96216999387275)) (node (lf 91882494582086001678942224) (lf 9150503889449974857772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609772716176) (lf 76972458213388) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 1153009475066789902) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 1080958476085460999) (lf 5972959257) (lf 5972959257)) (node (lf 1405189058262892584) (lf 9371954891426951331886) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 136903762043033) (lf 1130491477735243802) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007221) (lf 720658407778156566) (lf 2007221) (lf 2007221))) (node (node (lf 15100813457) (lf 1135009369605242938) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 9298140900131284402234) (lf 13356277955) (lf 13356277955)) (node (lf 141302345474265) (lf 96763667513392) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249067261) (lf 8117504229121800667168) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1106053) (lf 3506491) (lf 1153049061109858372) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 139647037456484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 9150666044325327929434) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 8117243009348296425484) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3482023) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 8855446056262632734764) (lf 3959857203) (lf 3959857203)) (node (lf 14832787605) (lf 1022407284896333838) (lf 14832787605) (lf 14832787605)) (node (lf 141303419314385) (lf 8117540248023215046670) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698111123) (lf 1035923580733145134) (lf 14698111123) (lf 14698111123)) (node (lf 34638710399003) (lf 9150503893848021368884) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 140754333941786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023655) (lf 8117504223624242528278) (lf 2023655) (lf 2023655))) (node (node (lf 88255274414891845003001860) (lf 1035940071326973957) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 963882477154910284) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 827491) (lf 1022438074040942648) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 1153022670682914852) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1153049059096592422) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1144031962022789206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1117004865827799116) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 17181925436) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1144052852743716988) (lf 34637904994319) (lf 34637904994319)) (node (lf 130855844003982) (lf 9372081019704308629600) (lf 130855844003982) (lf 130855844003982)) (node (lf 8389501029) (lf 1153029266142167052) (lf 8389501029) (lf 8389501029))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9371756733043346669614) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1022418280415428628) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 8560027921910960783380) (lf 2023669) (lf 2023669))) (node (node (lf 120957017686156) (lf 98962757812231) (lf 120957017686156) (lf 120957017686156)) (node (lf 8523341871) (lf 1080962874132430900) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 792723701014855716) (lf 15101305037) (lf 15101305037)) (node (lf 9445854496202495295672) (lf 6494001599448057430048) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 303109) (lf 3326245) (lf 1153042462697816112) (lf 303109)) (node (lf 11879653541) (lf 123152013983749) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1008923970986836054) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738601) (lf 1022438074980466758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797121270329483268) (lf 3539291) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 9150395803058917769260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 9372081028500401651824) (lf 14027432081) (lf 14027432081)) (node (lf 7449927727) (lf 1153003977508569102) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429659287) (lf 837764092583575559) (lf 14429659287) (lf 14429659287)) (node (lf 16577454247) (lf 9150548926545760272430) (lf 16577454247) (lf 16577454247)) (node (lf 66526963769369) (lf 1022413882503069718) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007157) (lf 1153030366190682132) (lf 2007157) (lf 2007157))) (node (node (lf 516123) (lf 963872583899070522) (lf 516123) (lf 516123)) (node (lf 12416589985) (lf 9371864826031473524794) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 91266109374502) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 972865486348320800) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 139271) (lf 3424565) (lf 972891874627551292) (lf 139271)) (node (lf 12550791339) (lf 1144037459715145824) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688525) (lf 8486511200076538052698) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117020816129196200) (lf 140752723869788) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1140973581) (lf 3342697) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849709) (lf 963864884968865836) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761491) (lf 1022431474018287628) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992464) (lf 1153012773601722382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393367) (lf 1144008871808172037) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 9298276001523035996206) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 1022418280818081818) (lf 16711885001) (lf 16711885001)) (node (lf 8121147479) (lf 1153011674626949142) (lf 8121147479) (lf 8121147479))) (node (node (lf 2886000675) (lf 1144016568994218042) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 1022431476434206768) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067233) (lf 1153049058693939232) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1646727) (lf 3547567) (lf 1153049061915164752) (lf 1646727)) (node (lf 95119232770189) (lf 1117019160351539302) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 9372063002007264231514) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 1153009474932572172) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1035922479141126188) (lf 12148170899) (lf 12148170899)) (node (lf 14832836757) (lf 78071969841166) (lf 14832836757) (lf 14832836757)) (node (lf 9445818464107210014928) (lf 1153049057485979662) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981886983751221386) (lf 1135002772535476270) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178115550791936065562) (lf 8265105214304626065460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057755) (lf 1022413883174158368) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164312) (lf 1153049058022850582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 774711505958748292) (lf 1117004866834595916) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118210990497987) (lf 9298122895628379537484) (lf 118210990497987) (lf 118210990497987)) (node (lf 1892579) (lf 104460248924220) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 990882084149493796) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 1153035864822644772) (lf 90119)) (node (lf 10846892702916925472774) (lf 981902375437156438) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503777987) (lf 9150566957436944203852) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 124807857881148) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1253521) (lf 3293509) (lf 1253521) (lf 1253521)) (node (lf 792728653582860428) (lf 1144040758115811430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1135030259721994336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 1153012773467504652) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8855473077860397006892) (lf 12550824083) (lf 12550824083)) (node (lf 16443482261) (lf 1022435872199081998) (lf 16443482261) (lf 16443482261)) (node (lf 9445818463007429755056) (lf 6493974571253223391252) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832328853) (lf 918833288956182580) (lf 14832328853) (lf 14832328853)) (node (lf 1126002723126591642) (lf 8855419039062914973748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890977997) (lf 1022421579755667488) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905775325369) (lf 1153018271965249562) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597575) (lf 3211543) (lf 882802288551755824) (lf 1597575)) (node (lf 7046766631) (lf 119855693725786) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 9298239989218691383372) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1044959920871243838) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3293521) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 8855220876281263800364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 1135039055815114852) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 1153049057351761932) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243022085866012676) (lf 119855693643783) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002839869819446395028) (lf 8855274920576303972398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1022425976996937748) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 1153018271562596372) (lf 2056439) (lf 2056439))) (node (node (lf 2214780943) (lf 1080962875541815348) (lf 2214780943) (lf 2214780943)) (node (lf 2089151) (lf 9150620987438333214772) (lf 2089151) (lf 2089151)) (node (lf 16980353229) (lf 1022421580024102948) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 7231916398394055458848) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1613957) (lf 3326247) (lf 140749836877880) (lf 1613957)) (node (lf 15637881001) (lf 1080987063388209157) (lf 15637881001) (lf 15637881001)) (node (lf 1663171) (lf 1035945568885309526) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 1022438075651555408) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11611021453) (lf 3391845) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688749) (lf 8264979109117012951084) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 1022399588180606988) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 6493974567954688507918) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797335) (lf 1008900880973791237) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270038) (lf 9298140893534214635566) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101272279) (lf 1022431474689376278) (lf 15101272279) (lf 15101272279)) (node (lf 8389566517) (lf 693636810013884438) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 1008908577555300357) (lf 1318945) (lf 1318945)) (node (lf 140750240546992) (lf 9298122885732774887482) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510288929) (lf 1022431475763118118) (lf 6510288929) (lf 6510288929)) (node (lf 2089087) (lf 1153025968949411872) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3277113) (lf 140753058463804) (lf 204817)) (node (lf 33538124898341) (lf 131948912345095) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 1080983764853358682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 1152999579327774732) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3506539) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 981879283478380588) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 140754333827084) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 8117423154432903200782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 918829990421299246) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 8264979113515059462196) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1022424877887946778) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 990874387568099350) (lf 16712130791) (lf 16712130791))) (node (node (lf 8338730055520019054755) (lf 1008918473160097797) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755716) (lf 9371981919621785370682) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1153045214430691536) (lf 140754334122032) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 17249018097) (lf 7010555471708161441828) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 6789194543922755797030) (lf 155659)) (node (lf 10847144907794593103878) (lf 117656670470230) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 8486511192379956658252) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 124809065988156) (lf 1892455) (lf 1892455))) (node (node (lf 1646745) (lf 3227975) (lf 1646745) (lf 1646745)) (node (lf 1062944631225090188) (lf 1144046255673950320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027382927) (lf 9298194964217533874272) (lf 14027382927) (lf 14027382927)) (node (lf 1663147) (lf 1153018271025725452) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 9372026947921477763116) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854691476) (lf 140754333843470) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 958515) (lf 8560009907512451268628) (lf 958515) (lf 958515))) (node (node (lf 14832377997) (lf 981883683739484212) (lf 14832377997) (lf 14832377997)) (node (lf 68723570860077) (lf 1008905279289163828) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810651) (lf 1022431475360464928) (lf 1810651) (lf 1810651)) (node (lf 141303956054201) (lf 1153025968546758682) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335443) (lf 3244321) (lf 8117423173124600873008) (lf 1335443)) (node (lf 3825606697) (lf 1080983766262743130) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 8265123247394833252438) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 1022435875822960708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3227993) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 6862999537914772619308) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226405969936) (lf 1144052852273938532) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980484301) (lf 5682272792713718054926) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220755) (lf 139646903238663) (lf 1220755) (lf 1220755)) (node (lf 12819308711) (lf 7896125293534955274286) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270019068054) (lf 1044959918052671508) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056419) (lf 1153022669609173012) (lf 2056419) (lf 2056419))) (node (node (lf 270351) (lf 1135006070465789959) (lf 270351) (lf 270351)) (node (lf 17114325167) (lf 9298276004821570879540) (lf 17114325167) (lf 17114325167)) (node (lf 8523620439) (lf 1022435873675477028) (lf 8523620439) (lf 8523620439)) (node (lf 2072701) (lf 828750296393383968) (lf 2072701) (lf 2072701)))) (node (node (node (lf 319495) (lf 3522861) (lf 1153049060304551992) (lf 319495)) (node (lf 3959791659) (lf 1117015861816655968) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 9371981935014948159574) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915977) (lf 140752723771472) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3539301) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 8043699245025388494892) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 1022408384273760268) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089199) (lf 7674566188674247294990) (lf 2089199) (lf 2089199))) (node (node (lf 3825410069) (lf 94566926286892) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 8855446057362144362542) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 140752723296278) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114357) (lf 6125039690877872898070) (lf 16712114357) (lf 16712114357))) (node (node (lf 1319065) (lf 1080966174076698682) (lf 1319065) (lf 1319065)) (node (lf 140749837828256) (lf 8486484160886587736122) (lf 140749837828256) (lf 140749837828256)) (node (lf 53332555735073) (lf 140752723427366) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153061709118619838) (lf 8560172043696106668064) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 598041) (lf 3391803) (lf 1153049060707205182) (lf 598041)) (node (lf 33538124849165) (lf 139646433263621) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 9150621008329054142554) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 5903633720499123699724) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 9298140892434703007788) (lf 16174686353) (lf 16174686353)) (node (lf 14832836819) (lf 1130488178395004942) (lf 14832836819) (lf 14832836819)) (node (lf 132507057856689) (lf 7969930266636251168782) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 1008901982968873006) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 7896125296833490157620) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820241098) (lf 1022438072027676698) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114783959) (lf 7674728322658879438870) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894341157) (lf 112156897542149) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 9372080998813587701818) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214162190496) (lf 1022425979412856888) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162371) (lf 7010591500505180471332) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 1153022670817132582) (lf 548883)) (node (lf 127005338427555) (lf 1117010364258517078) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 9371954907919625748556) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 127558583386172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994347) (lf 1144050653720461432) (lf 34637904994347) (lf 34637904994347)) (node (lf 130855844004038) (lf 9372026976508780085344) (lf 130855844004038) (lf 130855844004038)) (node (lf 8389533805) (lf 140746884087820) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 810743597149618222) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1022407285298987028) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 7231862348601457147924) (lf 811059) (lf 811059))) (node (node (lf 120957017735316) (lf 1008905281637974068) (lf 120957017735316) (lf 120957017735316)) (node (lf 4228341807) (lf 9298167918430513791028) (lf 4228341807) (lf 4228341807)) (node (lf 16980386013) (lf 140752723378208) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812229816) (lf 6789140497428692369440) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1153030368069730352) (lf 1089541)) (node (lf 11879653543) (lf 1144034161046044762) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 9150566962934502342742) (lf 15638143177) (lf 15638143177)) (node (lf 66527500754985) (lf 140754334285892) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 8264952087519248678956) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 9372063008604333998182) (lf 14027432137) (lf 14027432137)) (node (lf 8523751535) (lf 675618013457858574) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 810742494416699399) (lf 12147957909) (lf 12147957909)) (node (lf 12819259543) (lf 9371864819434403758126) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 1022405086409916438) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 140747420958740) (lf 1859763) (lf 1859763))) (node (node (lf 221207) (lf 918836587491065914) (lf 221207) (lf 221207)) (node (lf 12819243169) (lf 8043699252721969889338) (lf 12819243169) (lf 12819243169)) (node (lf 745559) (lf 140754334023716) (lf 745559) (lf 745559)) (node (lf 14020088513050675216444) (lf 1153022670414479392) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1368199) (lf 3260721) (lf 140750239547452) (lf 1368199)) (node (lf 12550774955) (lf 1135030260460388448) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 9372062999808240975958) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465800) (lf 140752723837016) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 9298077842039919706156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 124803965485068) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 6493992582353198022670) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5973155865) (lf 1116987274514333740) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 1144009971320258606) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272265) (lf 1022407285701640218) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 7010483406417541988374) (lf 2023543) (lf 2023543))) (node (node (lf 1843361) (lf 1135009369739460666) (lf 1843361) (lf 1843361)) (node (lf 13624713411) (lf 9371927876426256826426) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 124806381404208) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249067257) (lf 1153035864554209312) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1187975) (lf 3522875) (lf 1153042464174211142) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1080990361923141637) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 9298239996915272777818) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 7231844329804901122060) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3359091) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 9150593961442522431532) (lf 1482931) (lf 1482931)) (node (lf 14161584277) (lf 1022408384407977998) (lf 14161584277) (lf 14161584277)) (node (lf 141303419314353) (lf 8560262105793049591822) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627467) (lf 1035923580867362862) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 9298077846437966217268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020317460381850) (lf 1022407286104293408) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023639) (lf 1153035863883120662) (lf 2023639) (lf 2023639))) (node (node (lf 99517413499043) (lf 1035940073541779532) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 8486466156383682871372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 1044959920468590648) (lf 843875) (lf 843875)) (node (lf 3293443) (lf 855774093315112996) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 828759092486406192) (lf 1335429)) (node (lf 1384489) (lf 1144031962157006934) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 1144026463994675276) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1022424880303865918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3539277) (lf 10403029131) (lf 10403029131)) (node (lf 61027123601455) (lf 1144052852273938439) (lf 61027123601455) (lf 61027123601455)) (node (lf 130855843971214) (lf 1080990361923141732) (lf 130855843971214) (lf 130855843971214)) (node (lf 7315693645) (lf 1153035863212032012) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 7527109347266800336942) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 81370504724500) (lf 5839052823) (lf 5839052823)) (node (lf 2056437) (lf 1153011674492731412) (lf 2056437) (lf 2056437))) (node (node (lf 2214813719) (lf 1035926877187244037) (lf 2214813719) (lf 2214813719)) (node (lf 1564859) (lf 1116991671688265780) (lf 1564859) (lf 1564859)) (node (lf 16980386013) (lf 1022413883442593828) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 1153012774809681952) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3162407) (lf 1153049059767681072) (lf 565253)) (node (lf 12416524453) (lf 123154228609120) (lf 12416524453) (lf 12416524453)) (node (lf 1679563) (lf 8855446079352376918102) (lf 1679563) (lf 1679563)) (node (lf 66528037642313) (lf 1044959921408114758) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743115) (lf 3342685) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651726) (lf 9297969755648862617644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206729) (lf 9372081032898448162936) (lf 15101206729) (lf 15101206729)) (node (lf 8523735087) (lf 5903651735997144842254) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642899) (lf 918828890909671468) (lf 14429642899) (lf 14429642899)) (node (lf 16577454231) (lf 9371909855430677545006) (lf 16577454231) (lf 16577454231)) (node (lf 12691792317210438467608) (lf 1022418280549646358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389599349) (lf 1153035863748902932) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228046863) (lf 981886979388424197) (lf 4228046863) (lf 4228046863)) (node (lf 17248493745) (lf 8043744288718243676218) (lf 17248493745) (lf 17248493745)) (node (lf 6510321753) (lf 124805710315558) (lf 6510321753) (lf 6510321753)) (node (lf 1153060609606975724) (lf 1044923081459990560) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 204807) (lf 3473717) (lf 140751447654460) (lf 204807)) (node (lf 11745452171) (lf 126450683117573) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 8855446081551400173658) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579047833768) (lf 140753059471464) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214731791) (lf 3359083) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 9150548925446248644652) (lf 11879702697) (lf 11879702697)) (node (lf 1794259) (lf 1022435872064864268) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992432) (lf 792711603769704462) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877015) (lf 1144008872278605868) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 9372062977818008420398) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 84669039607834) (lf 16711884953) (lf 16711884953)) (node (lf 8523800679) (lf 1153012774138593302) (lf 8523800679) (lf 8523800679))) (node (node (lf 11208532131) (lf 963882479369502796) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 9150593969139103825978) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441489) (lf 1022435874480783408) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224751857) (lf 747687702123823140) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1187973) (lf 3178821) (lf 1153042465382170712) (lf 1187973)) (node (lf 97318390243469) (lf 1135033558256893957) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 9372081016405773746266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958115) (lf 738667308729532428) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3375481) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 1080958476085919788) (lf 1532083) (lf 1532083)) (node (lf 16443449541) (lf 124804099702798) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107210014896) (lf 5903633724897170210836) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805797013) (lf 1144009971319816197) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 9150548929844295155764) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 1130500274231050272) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872496543863466164280) (lf 720660606801412122) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810740302977712260) (lf 1135019265209892940) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430052551) (lf 9371909871923351961676) (lf 14430052551) (lf 14430052551)) (node (lf 1859779) (lf 124807320944700) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 140748494700580) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p34319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c02b80591aa2343c6e882bd1c8614c414d851d12d546368c68123232b22b440dc90b103543562bf8c16901b203486a82d8a3270e3456351919582463e1c68acaa31b106c2a2518ba2ee20028c4c8af11fa461e41781cca307131c3c886550abe460c04951858afe15f44f6518380ae01543938733069146064328854a1df43bc406517f89a6024a8bec74911f3241447c871aa2f723f445748179212205a8bcc68b0d0245c28bbc90b101945d60b4917381fe024a8b8c05322df016424d516d871e0e3449a516b8e3e1c9c1b28794a2d31c9c340871f0ca61bf48b3c4330f2545860808092a297062c1464c318b5630c2895c55f0f2d448e51f8a410125446e03981f3222320dc4004805900a048c475881ea1e701cc87988b0a12342444015103883e05542e88545096a4406457909191fa228a5d7ca7114ea024a5bac0f701252dae0b5809292330bbc176809291bf093c1c7837a91ab1e9c2d2908a8a2b0d341a2811302ba0502286c50d0e461452389c307060a1102299c53322022daa33cc6730dba446c46f45338e262ebc299867921691f2608180928eaf21f443b4713a1222af43598b7522962ec48889103122a243447a891b11aa24643e487130ead1f263568bab0d6e2e7c2fa87a50cfa19d43e4839507322c6416d912b057544462bf912309be2e223abd091157a452c5d8839b22c22dfc8b3875f174e1d5c33b8675081645a48888624a2d31ab433d86770cea102c24b861d086a19828b3d091157a1ab45d5914b17621adc3d291670f9145868a59160a2cf424455e8b9f0e8a17d43598b750f4a246448f891b120a243447c91030e36135c891515f91ea2352891c67b0cf215e42bf856f17114246848891b121a0e3c3d2869322454246127838f0f4a19e4436914b17620e6c1bd816f2121452e29986790cea452a895c205043644ac5d345338a662ec48af85b91711196626f8658a2cb246443691638f421f243898376a2c316ec5d845338a662e248afc67b0cf2137c2c7856ea2bb42fc486515b8dbe0b1415d45338b5a14ca881c7a50d26440c3d9513b8faa44ea8acc6870e6a15d28abc6a90fc61efa8aac43f08fd44b62188092a113110c26f858b0ae9421e3d69087070e422418283072259454e8798072a10f1eb4347826104c6421a8a8c82f10cb23f443248b3916621a64608868a29f151c296514d8a8e17aa8a5c7710f954526363870291cb2394339513f8d861f2a487c6ad089244fa3fcc7f9121d1ff63fe890d0f69451e25c85e8a2871acc8a1514584ae450e065828c916f246c45b51418816421289dc7ad216b1d4485a4383873e1eb417f8382a1eb01cc87a835889c70d3c16283c489c313842718034a203440489d8449171144ee8a185b716fd44068a18b7f220216dc5c451018f5a4514880913b17621eb43959140a20344ec880514582f615da8a1d13b17621dbc3d686cf22830e8c3e945338fba2e52296c5330e5614b289fc6c50d2144f62258447006944ee2dc85b31712430c5ca51398f421ecc88991378f421d7c35d87c8a12316e42dd8b8921222dfa89ac5fd0d96102c3b98624a267151c2f45119887e4462898c5fd0c020872897c7fd11be19ca45dc673121a246c46f47fb8ff622ea896c44f089a00d2220c445088200d2895c6290c2944a6469891ea24f17fc3008034a247448c5cf5125922a226e47a889a8b37166c35787c2a2471d143da51218dbe447e487891111dd447684688eca237246c47651198d66437288bc6b7222b1e843e45113a1fa2462888c75f04262e9a884c2ff2211234e48288d2a21f0944152510d849a0b1c15243818d0a1a041c048e191c219ca885c4a30dc144263428681073e0e02883c2e905114416065828ea2071d145cf51018d9e2ec287fc8b721fb246c486485191ea214287dc85111ea248287cc76b06ca1e6287bc35700e643d643390f391d62012878c3030e76045c1a3432b808a08d40ef81fe86430c84392832aa1df242c41650ed89ca15c2032c06900ca026405a50eb85f20e02874c7770281439e17b8346a10b1dd484250e58e5a1ce429550e38086058c04950e183be07f286fc75506493f462ff83ee9f9f08dc11a82889f933f247e884111f9d3f2620b841d1f9143763d682570d21436e0b5843721b13e4e11182291f25436602b82390125435e117835280030044000822b03e143564858852a1a701642158092a1a30ed41d88faca19f0ed41df8fa4a19b10d43c686f50cbd432e1d983bd078240c241bc90b106d222e484888aa18f1ea43b290c6a193132404950c78da20ea43e6437186de0dc404950c5886a024a861c4df0b0a42ae3d590aaa1831b4c25050bf923621b284fc5f50e921a8484f50bd85f20ca285dc7770e7542e626f87ab088615d285bc36d064942d62d287c0a1671694858437f82e20dfa858c74b0f4e1f843e050af83f2024a856c7ab09ca42ae224856ea1531eac84850a78e8e1a941c887b4a14b2474437c91110dd428e17a8376a1431e9c2d287c4a13f07bc306509d86b60c9284dc25d21330bfc84bc7ad07014256218865ea127322c2d98cb2a1231124272857691c32444470508f8f4605c41bd508d92362462845c7510f8942262ba8739070d421e2ba84eb09da00d2842c5fd0d9a086c31250838ee21f4a32cc58d0add195e32b80910cb1) (ReplayFast.packedGroup 6 0x1e7c3d947bb8f3e1eea3dcc79f0f7115b63d1856c8c1317d4304460b8bea182a306c5f50c191b0e3d486c2a2d717f48b551578976468a8a2c6b32289431e35590c68f4f1e9c8ab513f8f5244fa874c05521d1422e3d3908aa16b1e9c85a459b8f4e166a876c7ab21d943ae3d690eaa1c308d487050cd848e433210ec0570439103602c840c8f9f1ea43e747cd8f521f323e8c7a90fa11f2e3d487ca8fa71ea43e950838f52420a0fec04503f915ce3d585728ae31eac2b843898f5a0e222bbc7ab0aed15be3d5856e8aeb1eac2ba46598f5619623e0c7a70f81079e30081e687b717fc1ed46258bfa18920a0c0550281036602980d8819b010406646238bfa188a310c5fd0c41187e2fe861e8c3b17f430e41fb808a07ea101c045040507fe02281fe8403011410043ef808e0fba1c2c7ad07090e1e3d68386a14f1e7c85347c58f4e1f123e1c7a70f851efe3d387be8f7b1e9c3de51bb8f3e46ea844c7ab2111248e0228922a2b31eac8ac513180ae44c27e8c0471fa1474613682691d091fbe3f78018a39f1d343ca51cd882625aa054c0d9014e02a4348412180e6048440d8800a39710342ff83d90e75472639d811d015d471e344826304c21cec274c4e709d200d2057c689015d46360a8803f231902be34380af224d47160ce8197013e03328e1c6bb0c29470639087290f2546fe35081ef04e146f62d985b918c546ee3d187a118fd14b602c852ca343180434481ff051544ae3a6912a9bf704f48d0479d8ed21d342a587968f371d346fd45638f361c743ce45618ac2158a8dbc15f02ba1e5a8d1c6c5087e12728d0c5550a59467e3a684df0e7545963b58877069a0d1428a813d06ce024a491c07b004a07fa43bc05500ae0d323fec74d0aba1e4a340c87710fa248a179c79f0ff901d603a82e306ca0e941e34075808601148d1868105e601d48db9165233e46844b1899b130a26cc34e8745236b09448dc51a18d0245948cf82f300ea46dc3a391a10d4a46d44b889cb14e209348dcc399237146d634082f300ea46dc8b291a103de467c8dd896513020e6c8da51bb8d02467c8dd8397073a276a8ddc04503de40128d0c041008a46f403a91a1072e46ea8b2c2f300ea46dc8b251bda36624c28ddc041008a46cc49d51b7808201148d9916d130a0e4449d5165872a01d48db86a522ca258c4cd8985049a1d141d389b323731afc7efc79f1fbd43f6021804721f945961b29164a36f010402291b7236624d28dbc395234301d4020804523661d1c3cf89311276253c848869d0ff901d603a8083003e46828dac045200946ae3a2869d0f6b1e7c3da51a985d2095c14551a18ed60bfc8bc821d0c961d34345519f8eca1b0a42fc85f109b23d44265165808601147ff8f370626411a87ec5590a19431e020804709961222851c6c50986127a3dbc79f0f6d424612890a2a0ab07bc7ff50518d8a130c3814fdf8f6a43f48b2486da0aa180c82847fd8ffa21b2179d0910c962a043138a6d0086011417986c72356256417190c7153a3f7c8d286bb0ebe1e8435085f50e921824462891b10da23441d28615040a0aec125825d13aa0bd41c5839b06ed3f7e021804503de4692179d1a905e646bc4d642f386ca1dac4be808300ea4244325801f043a46843138a6d0bea1d247ef834505e60bfc4ea87a504a2467c4ac86a107161824462891b10da0e5c1bb4fdf92fa01fc020801b00ea01141db839f13aa0a4406c895907163f7c7f2829b1db146ce17482909247248c89b51b189be144a8d4d1a905c60e941e551af808601148d150bd8086011485e51ad862e232e46588f510bd46ae020804505ba094c14551a9808601144be91a1234a29b4848862706ca0f3c3a485f5058a0ba44ac86a1049a18244648905109609c41c583c9073e27528d3c8c9120a212a8d0c043008a46848d2c9ad23470db419051a194da07bc4ac919f85d201140208290a33b107c8c5519b83de36928ccc2211b99462e8c58072a30701cc8c580bca2f30d941cf83448d871b0c3e650918e9a42428b5c6c10c3d42463409091153a1d9436187950dfe0ec43e651698b5e286a848c6c50dfa130c6734e5189be163c2894ce78b662952345c3650ed61e52340c681008201148b5868d0d161be414586f919cd390e2a5852a99cf010c02387ab0f521cc438f8dfb19ce257c4a185ab1291339e020804519cd374647a88ca99cf379c6db826b19cd1a2e34080430082011c3d587a90e621a2c38f84831bf637445018e3793c616ac4f44dd18082011c6e84dfb8ab214426e8ce511c6e11846734d518d76184a401c8fd100601ca4b5c4b3115f424403946818e3e1c9c8b4916b0caa1a044b5870322f2460c32587330daa1de47288d9901da22bc3c88dfb02a60bbc049855502be05946a88d33009a00ec6e88e4308260c9417482031b6e08ac87b511180e644440f84e59919224144894dd19a6600ec076840d00660f5471b841905c635440268dfb02a608746e8822521ed22be728871f0e4e460c6cc80ed0ef2396420f81550ba212cc45188fd115e15128cbc15d01250abe157821ca30745d48b98796904b242441245638ac6024a8b9c16722e525ae8b59169098e25aa4e6c38d071e24e24d2c9cd071a26924b5c7270e3e460c3cb86f912d60dc2402c80500e525ae72c8de70e621c9c346868100aa)) (q (ReplayFast.packedGroup 6 0x4b6623b84d4a39b110c8e652d78e3a1cac28752d58cea1a0c242524d8d664932969c8891045446e0b485648c6300f4318862922354b463c8865ea2431a5c89052cf882e200a966c7750d9a086c30f52cb8cf61a3c144434b8ea61f121a1c34b0e5a0d0a964c4f109fe1cea963c43f09094a5e0789296a58b09940fd52c382321cea3c2c1070245134e3c286610cba1dcc2b284cb09a60fbc013912c83c7078c0ff483b80de01ac03881f11076208440992c1824a003c05a52b580de01ac008801525694afe2918140a57b0cd4196873aa5770ce439d52b99076204a95bc80f01694ad605a92b3a4fa048a958c10902454abe40d8122a55b082c41f8834a55720ec41052a983b6082a953c09701a5458e84690bf22c54a9639b872906914a8e3d292a311ca21cc4909162a5471c4438b92a1a22a42968528376a53f08f40ff5121a2421eca94ec75502720c94194929b847e07f294cc76b068944b6023912c92d7107c2e880ed12d54a5e04e80cca52b10fc949c59d240d4176464877e9f7b41742e48fbc8963396430344ab895601ac2585291883e392a257c221095d4a3e71d8dc90c223952324c80111821922848c42521214a360ed81f0a51709fc0fe52899a5e0c546d951398e8a44e2943c5a30a1d42ee3d682ff21754a1636582190c494a0e092881b104d4a069368c6ca4ff06cc766527d9022207a93dcb93190607bc57a5279a38e425a93bc2ff24110d3610d834ca4eb044c0a051d786be475a847c251211d49ce17f873aa4e31d5439d526f85fe0e7c84b526d8d961dcc205861ca4d707bc3a48608a4d3495c5d6526786b6499617b90dea4c70e3447e51d785ee475a930c35b079149163b59244a4bf0d941e4525d8eb623e292dc7530f7d4966180821ca4af0d6c17b923aa4ab0e5c128837ea4a70d943ce525185ee0d7c191524f84a60a32926c2530d21492e07280bca4931dc46a8524782e20df21d5c1ef062d0e061d582ff0ee20e02922c74d06ca1e5a91dc13921bd1f4636787d0a4171b2c90547cf8e8e1a9491d47658fae1d943e75243813a00d290dc6d1243549063eb90cea4671d9c31243a1874248ca91fc3a1247b0b6c1e5523b87221eea91cc7550272144291bc263070948d6313861ea4670974875523181961acc12982db05192346468890ca45f1c54472522d8e7e46ca85bc74f216d48ae347828c87030e043e652298eaa04e4287522784c2425a912c4df2155488e36787d2a443021c26a521f85f20c9290ec3b90fa5486e1d487d2a433206c3ff5217849e485617a837ca4271ac43e248af84ae425a257c8af095d168635785a12115484634e87450f65483e130826309c148363b9840b09ba151c29545878886161a905c40b092d48261d091daa40f1acc0658484a40b137c2855113a2261ed2843c17b210d480e07b82bea4030bd41c691ff8f6a45741bc51fd8d921db421484370c3947ee09a819ca3f3137428540d584be035415f51f7822643a28fac3f1092d47ce1f0888900e523fe46188fea3e30d3c191471b8ff61c6a8f7c0a501b147b63a6855d0f2d47ae3fc8900a3d3091c32d51e78e8218ac3bf51e584ae0e1a8f1c859100147867ee8fd90ef63eda8efc80110b20b5a8eec59d0be1476e12e9096a3b3112426f858f0add475e3a78324a3ab04ec41287f4a3a70b8416f80928cb3112432c51cd8b16137c2b751c387521b443e851b38b0246a635187b2a347169c35787c28b0f161c2b7519f9daa06a475e51838ede35428bcc23d040545ce122865aa21b0b9c1728092a20b200442c82d8a20713942b750d18a721df2867c7651aa112663418498a1230f542064d518d9e1f2a48dc62b0ef9244602891cc921700e48c140a980a602a228ac8770a292426076910286ff1e941bf49058bee470a481c7ab233d23f63d2909091f717dc6a848f78d5a46ca47ac6ad23510abe02b82ae91e7090c8b948eb85fe45e246fc7a511bd23a635c910c91cf1acc88248e38782433a46cc3b321a10dee3d2837a8c0f17d430346138bee184a0f9c03d03e507d601e81f483e300f40f843e5807e0f921f0c03f07c10f8e01f83e2817300e405c40bb807202ea05ac039016902de01c80b6817b00e405e413b809a04ea092c03b0249034e02580d28413013c104420b809e082a103c04f040d083e027820e825300ec09443e7807e0f9a106c04f0419049e01d8126824700ec09143f580a20fd21fbc05107ed0fce02883f287f701441fd43f980a20fe230ac5f70c29231e48888c691a3246c47148c39236234200cc8eb003122164758884907323ac41c481191d6204242bc8eb10ad229647588a4912323ac44847f391fa1fca447c8fd11b1220e47e8882908723f4421481d91fa207243ec8fd111d213e43e884e913b230c44e48e591ea239246ec8f511e52326482890290bb241442e48bf920a232243dc87b117d222643d888891b721ec46e48b590f622d2454c87b1151225643d88949183230446d485991822162422c8c1108920ee460883a8fe3242c3f84881921622023f7c9090fdd20fe484883e8e3723ec38d48e391ee1c6a339c8e90ce520264738672900f238c3394073901201ca400c80700e51ffe40080728feb1ffc03940198fea00623fbc7f700311fce3f980188fe31fc400c43778f4a0dda1bcc7a506f10df63d2837c8f67) (ReplayFast.packedGroup 6 0x15402b92a4a7734ee46d08deb062a3472682c0df1a094f6e20793b7275d4f6614793bd05194f5e36d8d8ea7ab05446c850a18d621c8485053d388c203a405e53d18312063c6a953b38622053c0924c238c52308a5cfc5fd173b2e6c5cf862f17394ebe9d78e330832392a8ccd3b3233236ca9e7c31525194f360aa814d1a554f2e40f8122a79303c49e3c09d01b14f160228041051d4eee34487370c021c84146828911664eea9e1d1530ef6219c1ac53c181ca4efe04c80b4a77b180494f53bb864a07fa9c7c5fd0ef64e3a5d5cbab174d4ee69dc8d21061e345a9dcc311062636929dbc5d925b14ed670585d11c1d4ece11682271b354ec601f803d1b514ebe210841d1c5944460ed9110a7534ea43ff53ad81ca03b466e53ab90061ffc40792c190364b029d4c81b02514e9e33f8687092d4e9618f91caa747392c2e88e54a743013c0258cf685ab1b6c16a539f9b72378c1118dcc9b7308c41138db8a73b4e6c6c885c51b1d4e6e2e485c71c894e6669585d11a514e5e693851d1a214e56084918ca7270a6c68553919c8e1b6c6f0538f974e2e7c5d5c62917554e3606e9152a39718048e5538b9bea1dec7295389a70e320431c8c8aa70f18ac3178c8290b742fc42d53858c06362a9c1c051009a35129c0c0eb22094dfe6c085cd1be94df639487350a5d4dee72f8e570ef637e29bcd3790ba2173c72953799c8e173472253778c024dd612081fe85d70bac3814fd1a3463f428d0c07f011203f408191a0a6e7230440042d585360b529b8d17701694dbe72b8e4f0ba2365a9b6c47126d710b41f748b3808622ca9b4c62926cf36cc69783131bed0f9e039888907cd4d9621680fd08ea13529b1c5fd00fa01ec32d536187321a0447e4a4d8bfa2914520862914994b6607e92d8a3c7478c168535f86560aea95dc7290e6e17f4300808d02d608741a451678e521c8421a9166a39708fc0ff50f3829a089c97550f19b0235dc1898d14935708dc10e48b38222027c89347878bfa023c046865a8c3705e40ba80348c331adc3ac911480c301340308ebc8a5343cc29f452786ae22cc2a043d98cea19f415f406180a2013c7768edd07b2185c30c861b0a5201843c987870f290186030804f1dba0ccc77180511dda0f6430b8efd06563b6c2938ef90ef626ac535c30f1dc9149e0278edd00c20cac76d8d0d1a1e014477683d90c3614a430b8efd06721cec96484f30a4d14a60288eed009e3b741ec86171dfa186c0308d0f1a1a1c94199832b1dc63b6c8788ef92592140c293ceeb0a523ab21ecc061009e3b740288eed00aa343c686834106720ccc77183d90a46149c3ce8ef90656472c76d90f11df90f66771804f1dba014477690911dd629ac3a6832b1db6472c77e90f10c063be44ce850307b1472e11d92ba94d7014477690911dc6013c76e8d0f239610a421591ed1df20cac77e8eeb14d63b6a95dc42b0cb943c63a68a6b0ef63bac4d5850907b30c4c7564061809e3b740288eed1a1e34343aa80610672149a030c755009e3b740288eed1a1e343403090f102ba057c1ec8ee31df2185c3bd8efc80c30c24004805f21e204dc0308ead257622b2878c755009e3b746878d0d06760d0419990f10281018602f806102b6057c76a8ef90b8e1512535c77b0c0629aa294c3130c062672293c5270a521cea95dc81b02490f66047840d07b20d0495d535d83be07ea9adc237048a188a9acc2ff0eea0d1a913c7470e8a2c5a182c305244d4d5e359828ea6331d0498c535587921bec1e2535381e647ba9a8c6f30dd61a429a7c2e90dfd4d36221856ea69708fc10152718a2211ec287470789ba49c2382c7070cea1c129a4c74b0f4d4d1e0ad8140a1ff43fc2b653458f6647ac3be53438c261df41f885370a5518c61168630a6830fc42518496a67f230c486533d922a237436e51879006461a939c76b24e54cee31c877c8c971f9c325868aa4e71eb49395339923e23243be5337843a0d1299ac0e705a202d48bb8852a6674c5c3be5331a22a19ac1bb532f8efe4cb646488f0a657181c23388cd913a2332994c24104054c9e21883eea64b1ea43b8932385ee1cea990c24f06ed4c7e31382c50dbd455625c9154a3e3248448f8dd1119218243bf81e923e14c3e9878920918f231c477505da0ba247a98ec6390c124c5c3bf531b89ba159298cc6390c0d4c5e463890085fb0bf40968324a62b0a4414681f704b200d2989c13906414c463148606a61f237436f530d8ed60d7c873530b8e8e0e343da530982f64222983c61121014c1632a807501254c0e26a80f709414c0618981f08f0f1e443c383330c3d4bfe08b81150e75493621f86d324994bf636682baa5f74bb43fa52bf82be4afa244c10702491206244867b090111be23e846f0d214be6092835325ef21a441052f588220f4c09192d307c14bce3088208a5e3001c05b52ef8c2208241fc8895108d4bb641f820705260362975c0e5007201340838804a5d3059c079912ca5cf10d426a86ed0dca1a428c4c07100da01a48c4853ea5cb1e4421b865c83db220440d807100da048c094801703da0f8a414c89510514b8e1e983e0893f047c28844998932127a31dc6c90fa50b56400885905a918c6027803d03b618c4104883f106a1fd431d81f2a5c30f844448814a5bf02342b252dd8206135296dc0870ac9))) (q (q (ReplayFast.packedGroup 6 0x53be02c8409006953b611c821ca9d718a465c54e982be050297ec21b25f90d363ba834ca9cf18bc65248ff8eb61ad4317861511fe1dfaa72c6390d2a374442688dd263209d423086e2a9c70ba43568702a9c3374446e860904d21b7aa6fc21b0eea4b341a28627069e1dfa98fc6cd05764c7c30f41e784b608540f354dd8d3a1d1430444ed89d6186c2b8857309da536e227803489d713ac226856ea9b31acc24354d785f24792864c4cd2191535634a86391ba2237498c845f0db9534e31c905da0ba1862987c6b70d2a186431c930ea2b71b34966821b0c4e456a363c6c704a60b7435682bb06560a22a60c90d0cd6530284cc25721314a5625c92948b0f13942c3529f8d664d5c94f828ca65f4cbc36f54d18722093416390a7299f46fca66c84f122d444e8899114a2ff13448bf54cb8d2e1d1c3ac86190c72248448f891d1ba223243fc86090efe0c3c3da54c9a6164574931532185ea0e2c990541f829a507a293c1570a4d043626d810ca60b194c98252798f5a49e29ffc22b27fd4b9e21992e6a55f054495754278822509a95cc22125714ff611393fca77719dc9dd471b80a21c6a97cc14f25f1134e21784d292d705544b551c78f5a471aa1ac0e528694bae0a392eaa5cb091c972459b8fca166aa57c423295d52960a794a4a8f310b4a3c516180aa458296dc24325b5501e0a79406a8371074a0d53cf84424f3aa63c14d02454ba612392e8a5c71054971543f82961222979c22725e54c061159300a5a3091c96851e78eb6479aa1bc169286d50160ac943ea7b30904a02528d84424a328d0c67723414c6634a9318a78f19dc9ec52bb82be4aea942c77525094a9e06e92a6a51708f494549058ebe241247dc75f11f50abe11b82ae91d71dac47550e181e24f1a030c04b00c118ee3b6863a8e270114870444188821c4c0b98386a98b0b7492754c38eae245c3db54c1a17e0dda331c6630cce4a825b5c24316d552fe1f7802d019952f611e81faa97710d437c82450cc152e620f80ef0fe91426218865c89ef13dc284873a8c471dcc31154b7809a052c40154b5844e180ca59c1db03e552c60848151024552be0ab877b0a8952b601f8883100600341f054ab81ea47baa54c6850d1e128295ad2b51075529e36a82d8a94b0c4c09450efa1de0732a3cc04701fa11d4049802707dd20c642b8830a18b03f4a3c40ad848a4312055c0ad01561a42a51c4bb0cad528608182450df20bc2a4fc3d507dd527608084d4a93706bc75b549988ea0fbaa4bc03303f95256362843f0d561a42233c6a3087a15fc233516182b645821a5c5a7069543768f290dd292705dc0b99126a9230ad4a47c0f50151523688f86e0a5b708fc14342c181164b6a15cc2c10d0a0ae2a45c6b9054d14ce3e087c30e961d4c2995489a1d61d4c33e87c487b3094c16d83d90519521e1d28346a90b488c1dd8d50915f0bfc1cf88aea90724546e8860ca8fb0bfc1cf947ca6231a54988548186b6439aa3fc725068d51f61b28346a8f71a5c9854785828a1e12361c7db0d85150e8a988b10a8551a60749468a8f311d4066547784ca0802a3ac10502454bbe06c829325dd4b0ea10840c8237046c961547388c651c604b80dd016d09f613e8690a8df076c103546d8852024a9c3d387212551ae0289186a8d3026405b8815115212b2a33c7890f064bfaa32c09928a94b8623092e128a91bb63768660a8c7133c1f74291904221a41ac4287850e19f4148546187c621fc44583f2905304ec41483f6892305a424852af8a824abc456545fa81a0f8aa2ec3d307e5516e215840ca8b3064414654578eaa0caaa2ac0e908c202daa29c099016d514622f940ea89f1dbc911544d848e024aa25c58f0ae5512633d84a0a88f4bfc0a0544582d64362a21c337067e1ceaa20c82d039950fe0878140a87b09048695435a2ee2204a1a543b89be15c2a1cc81d025150de21985e10ac950d623283e1002602daa19c051259d008e00e8023012550c600d8021012550be20984aca58345dc960537186220d5c97c8863001e4dc2a16c14f0622435c97bd2f7025150ae00b800f08ca4b8405b542988ca02da1ebc3d707dd509e02883d323e55096123865ca847303462d857f190d5086365861ea5cf090402380fd08ea0fbc013802d07ae024c066855b04fa4b9a488c22b007a054c07689108147053495840a18142028c348541f80760734416882f10365076401800902454d7611a935c900b00ec402541b87a618441fa42eb8d5a0baaa0cc597282f1d443e0541582be49d2a09c4dd0a69124602080f90125122e24584910d21504621985df09a9503e20883d307e60f84a06c8811119502e24c843f092e4b549e3c6d3278d125639f87b48927124c24a8690856b0ab415a8690a81303f423680a301994ae605d92b92519501e0848313024950162188660a807013ca00c80127ff21a41a953fd809e105c308880127f7211410553f9821246560a88123232a14fa9fbc22b06a54fd610e802b01b14fce11081db03e9224626e854b0e9a144238dc89122a600141f9410d8216043438d856ca7e31aac24350c5820643129f7cd190c22349a9f6c51d1a994fae7e782af068d4fa636d9380a7cf33742e88cdea7cb38942e88e22a7c7171c72a53e1814a449a9efcd6d0ba235aa9ecc68927b10d7e1af91caa7bb) (ReplayFast.packedGroup 6 0x44f2b0ec5ad0b6e31028eec4cb23b9586e32e870490db21b47fb5283820e051494156199072219ab0bc2cb09521b82a45c24d058e522a96ac6292ba107de35992d503ed58563ee8d50ac271c0433d8496a68b1d6c34b862f26894cfe34b8615267e1ecab08c1492801583e07980d8ac1b18bc3148caaac1715643a68796a6e74dcc3235609885210325edc7690f312f3e5ed91d9179d2f9e1ee850a97b72f9c2d68bdaac0f06442885605a3be08bc118877eac07142c0c68510ac0349f43c255ff8a7241faafec1132bf302940be55f7826a14325f3d5f90fba57dc5f355fb8466461aafcd5f724922f9aa26c435289957de2dc90c3179d57d62be9210abe70ffc24c55f189ba152c297511184424442af7c74b0f7957b6217804700a603d45b5412182a2042409055eb887e12ec23f55e98272579e3aa83288ce304e43aa921e8cd319a436e44698ce211a2af2d4dd1cb24842af1d18b278157860838804aabf10f447255538d42557aaa3c7372a8d54be1d29552a5d31aaca97526b8d4249aa968c05325d1496e21b92d08d531aa492d52fb809e4bea8f8c74123e14bbe11392eea80700f4a0155d786d2575aaefc2db079d57760448660ab8f18acae391e6a35b1a8493581ef2359576e2d295d98d62422aa95c14d100922f610f82088f871ac43e148b98eda54aa337c8b9117a23e43ab866f06f9575e1208320abab0e2c58a55d38b3e1d4a92dc7e324b5574635a86dcab9f032c14355cd8fba460aae5c1d7228d572612883768d231dcc34855c7a62e569aae2ce590f65570e25386990dc1570635b86dcab7f10fc24354f7805a53da567c57d0b022b3aaded0ad0ac956ee2248576ab73163ca1d41378eaa142c28783ed026d56de20b9186ab6b143c289855707dd077e0ef9374ab67168c0cb55b187de144aacfc7eb03ae567aad7c7a50d7e094447247538ea61f02ad6c7a5049e1a6c47255aba6324cec1ee85370a154cee3a0933aa8331f94a0c55a9885e144a8a6c5992299567e261959e826f04dc04955a78e821a7c30455a58ea21e9aad1c5bb187156862cc84dd0a8e48a2acfc5890bd945ae5bd916b17091a4620585348503075c1e5427984f20a0434846c183ae0f3a310c6c10c4156763569050a503189c940464d8c9a1dcc36084030c394c7e3be86dd0a6e4c7a222c0c3088a1212a91c17b2a45555e35a9556ab37198c8895599849a0b1c139559786ee45743dd55958fb6460a91ac6392469538631c94e0a9df09549ba4625a9de1892ac9c593210d564634b87b2ab1f090c871558d810e0bc2267c36b06d2246404984cf0e0523462fa88d12421562e20283daaadb55b430c425b8b2655d210bc25b042d56261c89112ab0f038488253338c724ccc98c46138c5e184a404c6a1101156161cb88fcab0717f432b8e5ea34f469c8df55218eea5482ac0c2c5069e0f32abfc3990c3155f60f7926b1197232c18d557b873a445242dc2f5049e07bc1be885b063555e61cd9320a2930b8c8a452a187321afc12892a086171824185877eaaef1a6c34c8ad0aaeb1aa43f187c2aae70df4ab8d0bf118955be17b835b068955b648e886f264155ae1b181cf079955a685681832151559e2c890acaacb1a141464215842a0d12ab1c7392a1611342bb4b3b8b762ceaa6dc4eb29b615baab0c179089e15daaafc62b24d546e61c7824f0d4a46e2aaec2db0789556e0bd8382990318e464055598ee2488aaabc62f24a2138c36f54c3871a530aaaac2f511a24c2aaa9c25305b64bf2aa8c69511c9553e08492f8aa9b065c0ce809f02f9552e1cb94c8aa9303fc11b82f0aa8f1c843898322aa8b0e9ca2755438ee255061d386c2a11f0e5c847550b8602542aa9fc0f723dd54f60228043065154ee2dd8c2eaa731b1425d8700aa6f08d410e55358d6e1a5c8895533899e4362a61d4c311f954c677281af1f8153f63558047008254ba8abd2c729fa455a963c6ab09764b1aa97c4bb2a5b10fc24150dd84a6450a220c4bb087e481a0fbc2f904ae437447381f70881476e57f862b160d0eb6a80848686bb0eb48ed413385ee04cc1ae8324aa571b2430e5507aa0e2452a94c775068949762fb925ca38f1ddc8e35527903a228aa92c6870e75150e2118542aa471624a1d55218d96187298fc4a30bd1085e10b931eaa3f1b4c24e551d884212b2154c04f00960aa2a8dc7250e5a1e62a8cc8430415545e02b80590c4932c635a8cb0aa2b10f42345513a122125aa88c1df0691543e0ef821c8c2b1ad4317875b0c2919a63348468a4a318bc3ad877e83cf0c040f3474f8e9e4942a86c4e50e75542e181803486f715b4338837a8d5f086c1a2434b8d5e0d2aa84c32f057d541e4268274a46b4c64463c8c70db90a9642888dd054a1b7c1029234aa0718bc65152d58b3a032ca8192d4aa0b08141a788feaa0707440998efea5ab1acc34292d526ae4f140fc90c8aa0319ec347828ea9ff01140208286a10705f4088819c875f1b441d79082a9fb032406180d8a9f7115c37054f989724b1aa7bc03102f945ae3b9916aa93703ec0664f599d9607047aa4f539da607047ac4ec98356526a75aceb51ea607047644eb5835606bc75a4eff8b3a032c0ce4eab9dfe07047554eb3835e3aca658c62f0dbd329e653862b19614c7634a931ca9eb1ae436f54f38ece187aa78c63929cd)) (q (ReplayFast.packedGroup 6 0x1cdc2fe865706ca1d3cb198345078a08ecb1ac2db226158ce2fe865722960d94b1987e9192e32a4344926f17d21d3c8508cbd0e8a189c33b83b9051207a4a6e88bf122646cc8a18c28ac6717f432b87290e420f3cb18c797086e45cab0ecdab1c7e180c71553e182264f82a8fc79518c218ac72f55078e5217f4390865704761e5ca24c4370cb5452e0e394490e521a2439b86770bfa1c84937950717d23184a8f874f2c3a475c19181f90cb610dc3cb83c3229558769bb8bad278e062c9dc474f8c4e32a43008b0f149e1a843a78bad0e924ee417a838b023e55f2a8fc1c72892541c630868924de2fa465487290e6e1c843ca87e107760f0c65e83452a3e2c3c3899547071e36940f78bacaa3f1a2433b860105120a347e781ff0316475aa83c68924de2fa465485fd19661ca439b86770e421de431586571c2e541c85087bf161e0eec1c583452a8e2eb2a83ccbd071a49a2a24cca90bfa32cc344867706ca0d6c32b8c6123962eb43158db31b2a07bc1de939385122c3a851d3931b99326618883131ff92dd61d283cc93bb1a2493749d7886a324a4e9cbb1174618ac5d449d188662dd24e4cfdb0b9241ea4e2c4dd2a0d26f626e8751217526e62a5879292371a8c39f862f267a46a23dec6530caa024a364c6c91236272402c80530b2e1d4424c85df0f7a19d4a2446c99236272402c80530d9212e424c46c98d92277448d89c9218627142da854713791b264eb86c9179e428c4e889b91236272402c80530a6e126464c85df138a433c2bf89d3268b1cfc9a250a380a6016448d90a313914d36272934c9237016402a891b138a547c27287770a69547e48d89c52a3e27742d789bcaa3f01640298c9988923262367c6cf087e128248dc5a90b5626f44ee876f09ba547a3b6c75b12351b26364876d2a2d57a62148433092d56262d485af17ad50f6022943caaa3049400a81f4aa4b1f9c345551f80aa016429a551589721202a83c74d2175240e3b58902a46b30f46228c43187e1a7435b9234a8db0164a3654818b5a16cc63e4c758b1e42b2630cc6123b231d2a06c15d24e94cc62d1819c98c316e46304cbb82a6461a630ccbb074e3182992c3a3190948de35f8fdea4471a94ac451b18afe46a289dc45511c931863e3877118c144a6a0683f6993703648f7923699331b3c2504c858fba1f42630d22319752f7e21f951e920b44dc894890495ef109c206457785ea1d1cacb435d86ba318489d858f215514ce3d595250aed02ce1ae8c6101662f7c64d93251932164c3e18af7190a1a84998853305ea1d2499081ef10e621c46e8885d0c1a0c6c1ee811f0ea246c2299c35d18c24c9464c85930a654cc61c58532a64b0d74630858f16a20d74630921fa1561cac6a8513b86ba137c6304c9b81662f7c1cd9631193542962fa9550a13b21c492350018186121a45dc5f50d3a22ec8d542f385e60df21aec35d0b72326a1aec3a706b9324e2fe865c991b1a8c2bf951498830e9caac4b5196a21a746424b5196a202ccb198bde96a3326c8008c9b19261aec64686bf16a245042dd8c409927326c0598bdf1fbe09441278b5115ee324c486908d226e42727efcfdf22761c3c852513ba22a1c247ef509daa5e3232817c7d521694006059839b17bd3f1634b87b49d330bd49984c93a3563212609c69f0e8a15fc3dd48098bea1e94127880894a31a5ca6440b381660e0a527c24103f902ce059817b18c1136e17f95e886bb488c3b7961c816702cc60985b9193644ec64c83a314a2293c0b98177060a00d426d835d0b460c1490f88af15ee414c137826d200240bc5cac23d03f9136e1828a51149e15e427083eb09b6144c09c948089b71d54a40435da27632641d1921f115e2bdc1ae84db07222e5417c85a31d32061484e44dba0a60624749435d915e2bdc89d8c990d4a0e8c38e87250eaa1b0c1ae9097172a324c5a8824b07221f3c1639506816716e464d913b19320e8c90f88af14a2293c228857f02e605dc89380b32c6a06040c492971f8a06bc77340b38b72326c1d1913b193215fc182921f115e2bdc059905307222e5417c929c816722bc57b80b30b72326c1d1913b193215fc1828a4f14a205cc0bb9127087a05bc90f8183030e138426d8391264a1d545ca44db9f723cc40a681cd105a206c09481230f9e136c87f5325915e2bdc1c89325172958d61d183052276326490f88af15ee29445278e93072213845ca8755264952066428305243e22bc57b8b9504020e440f78ff6a43f0e545288a4f2c6a2e543aa82f921d60e845a8839d19361dc41ad91c72902501490f5635ac6a58dc64c88af15ee0bfcaa18c9324122d44a688c84ac6f44ecb1acc9b24ee0e745a8550d813e00d289cc69d227153063d5950c8cc7198cacd94c10f6958ce1c69257172958c61cb91c316a157263aa804500860c9a8aed15d2b9158be1d394808fe720743f9805f024922e631386391172329a956c1db255a4a32ae7c1e92b9d0eb635983ac91bf0e3c46f915d235543463ae90d0a3cf0d3c8f354c58d5a53129a1c75b26854d3e356934eac5b1a3c23f562ba06a180c7f551038b12440aad7d5af124155ee35f957aac530e64987562784ee039c1385625880a125a8a8c153039a45441a9562390ae0b42360c35b0d8158869368bceac3f062423f52858d22102c9059285027e) (q (ReplayFast.packedGroup 6 0x23541dc8bef0512541e9b38b1527270e2c6d24787a4a6591c3c385fd0cae4f7439a87212a0e08ec3c5912d2cd614422a7d2530e521cdc2fe87210a9e195c9c995c5048a45cc21b879707720d14b1a9546ab8b494ca70d3dd0e6e572434486770c021c8419182fd149e449c9ddc0c105194e4e2fe8657018619dc3908bb30fc21efa2a7d25327ba030c39487370bfa18043909369153a2ecc192832329c207e49dd82db27260b9c10e815901260d141dc94050d1632fcb2c854f26f54eee061868924de2fbc54e8e1724a64f7439487370cee17f43008de3051a4eec6b883751c4e0e9410e8b610692428c087809d224d538639092530e6e0c8c061862d0e52180458a954703fa0d1411e83a51bc60b1c5b053698cee2352929c0c30c5a19dc2fe872106ca0d6c8e5865729ce36cc9298bb321422b0470b87bf04d20efc6f152538bfa0d9432b862d29ce0d6c8e58db301861a2433b872124de385c944925326ce1efc3e283b5077e061c7138de31ae209a41ba8acaa6cf32bc0f78b14a4a7385c344867721420a241478aa117de0ec44598e2706ea35c2061c62d0d1219dc2fe869701860d3c1b2835b2396195ca7392530e8e49bc70b838d07222f3c5f68acb0d6a1d6c14482c5265d494ea7385fd0cae472c1a786970d1219dc5d18ba917621d1435a958324a20efc4838e170512538456040c3818642a492993691bee34bc0a795c526ce36cc115963da5ee0d4aae2d3bd1bc650b470b53698c5a030c854925326d24f74394867f0d0e1a2439b86770bfa18042ff872129ce595c34595c52c7a4ef40ff820106560244044828d068a0d248a180c1074a504401a80d9027e103424d55c58bfa5712b1ec0c3277158ce2be963f18d54da62fe8045136629c49b48a86a4a758cc929545b86264be2929c7370e52541c1a283a50bfa195cb2d96470f0e19fc34385ff24a6516c0a0802901b21282b19c5fd0cae030c39a85ff0e421e2c2889287264d42a639b872106492f9e1dc83448a4f186c85440c38c5a1c845f380c30d165902061cbe700864f7409791270a4e495c5d187af0c5a58cca739659195a37dc2de81d70b320d446ca80c32cc958ce02193dd0e4243e4b1984fd0a963224b1f9403ac7a312a5f3c52724ae2e8c9ee862d0d2e1ca439b85fd0cae59a43c5966b068a23ac1ca83a52cb9149e02193dd0c5a1a5c39487370cee17f40978135224e598431386572c8e596c3bc96632cd21e2c5f394050a2e59ac1a283a50776597c36e84a30a4e22fc48992110af258fc22290d48a4f189c34b86df0dba03bc251874529ba181c11484190a4e37cc7078d911b920c3c0a99402acd7591c021812f224e04d439a8721047644c4896850b030e064406b80aeacd3596c2fe865724a65012b31c7e92c15598602193dd025e449c92b87af2cc237dcb3196590b7a075c2cc8d9502a6030cb3295828187025422880c319c60394b33d0ef016d59960a985bd0c0217fcb3283ef0122103c212842d03fe38fc7258db300a203b401e822b230d599633f86870e6a17f42ff87210a16151c2ab85df081a125ab31c04327ba04bc893872121f258cc27e85012c7e396c80090d5acc615f486a566398ca160460550018d0e19dc800566180864f7431685fd29ce595c314963309fa152c648963f189e16a4639563f8c0217fcb1f565f8d721ad45ac55c5974618a45d44fcfab8a181a497c35b0e521a2439b86770bfa18041a392a5074a551c7e7821c8a4f07a429b86dd0dbe03bc11485271b021744497565d96ae53245f2565b8e521cdc1a392a5074a5922b2cc7ed2b05595e31687210c4e43e4a734be791de1fe447888bf0e6a1c843a292110c0e15e45f3565581e2024ab29c155230d0c5e17a838d062d59460f78db2ac9f063c23f564d9b6a37941358ce4ac9736d46fc83131a61592611d9130925f36846f98d811be200f40aa841f0a8a22c48a98051009e24bc6f78dbb0476434ab23c5fd2c8b022c044865aac87043c01a5641ab06539e2fe94e6ac7f186c8ac563d8b5231aaa73d4e70c7218a465b54e78bfa539c656563b8db637929c9c7290d121cdc33b85fd0c024e4ab1cc7290e6e0acc1588344ac6f043c05756338e521c842ac8798a7234e4472d53d79b2a4f5c6be55e383de2c3a9c9d3eb2549217e17a8749049e07bc8df885f062d452e6d886031c612a3639a8721135710bc28748579b1633646b380e5029a578a3a7c00f298d18b665485fd19661a2433b8601229649bc5f4874f135618b41b0835b2c6e07fc9c9462d99522a3454885fd1966215c6f58d851bae385c119815301d618ac31690f690af215c5d6838b071a2c3c8508cbc90af0f3c6548a93151e17f465986890cee1c8442b862b18c21f8465e838f161e0a34a8fc2fd0182449a42bc7370e420c9418486771b2a37dc6f18153045e03ac86b886710ae0b641c7826d197a338c0c887c493571d3c65485fd19661ca4390963313560ec41dc951eac671a249378be9195217f465987370c021c8416f82db03fa2c3cb1b8323175a0e2c8cd49ab8d1249bc5f48ca90bfa32cc39487370c0258cc587963713560d12b1bc34f06ca0d6c6308bad0e8218ac1c582f5235958ce3a7868924de2fa465485fd19661ca439b90a105ca32f489883452ade0d945d68c61071a18ac70b474f8d1249bc5f4914b0e52) (ReplayFast.packedGroup 6 0xd1446f87e7064649bc31a8a6f16da0e3c70b823b0cba44b421b96028c6b19dc34482890e421cdc1918ac115962c144af93b9071a1a74087818b1b4a37ac6eb954b224e335c11580952669031617580bf0d121cdc33b8721072a0eec1d2839f06460a2406287210e6e0c8c31a8a6fa7720e440c5892f9b4a375c1358cd691bf19fc33b85fd0e061bfc21a810104764c1432e485f9bc236c41358ce08cab374c6d0826b19a5194e115822f1b3d14f62fe860105da0b8c10e42eb817e4f7418c80c30e521cd434487370e420c8c937853d270a0bb417482e305de44c41a2839505d62c1458a895f15822ab4565869d277209441c681590aee385c48c8579225a10dc28542eb8e6e1ca4061853d05c60bb4898834507720e54174868924de02fc1758721017e1cdc1918bb30c6b2db41c78e1a8a7b1a249378721017e1cdc19193dd0cee0a241e28395074a03141758bb317462db446f8171171a163c4d9963e85d70bac5f7936727250bae8538391121a369485f81ef26422f92062cb05162a2b045568acb0d3a532205fd3dd0632030c36a87290cfe1cdc33b86010bfe011405f93bd03fe08041959377043e09941a283491bee1bfc6f183bb278e385c6ca86bd02a62154432835306220304b218d2e817f030c30090af0e6e1c8419280bf008a4f7418c80c30daa19fc344867729c237dc37f87011bc6385c3f5885f045e0564087912705d6031454d8a9f193a32fc3298265051a18d4497809d081e3954685853d2b0d194e18c87290e6e1c4c58a834504da0e946718b61013a428a062c04527ba1cdc39083250cee030c33f86ff10be043c8938df71bc608bc3f5830903d21ca4af280c50e260d141dd8d9501d6170c8a840c5808a1a2433b828d018a518a175c68924de19dc6578be5071e4eec58240bf8e521c84175879926ee02fc3908132817f030c394872105d61e5c3cc86f70c02293c3299377008a4f7439b8325025a02fa175ca6f01861c84a92804527ba1ca433f86770c021c843298655149e1e2c1758703012646dc9c24a6f808a4f74061872114e629bc08081690f7a5492539c7290e421e6437a879694df030c39095250fce274e37c83ce925f10cc39b8721064a059431a46bd845e03ac16c431981861c84313952506310b4e6c08d7d06aa46041694635808a1a2433b828d03f203f4049452784220922238c5fd0bfe148c20643198632189c06187290cfe1cdc33b852713a61c0423886350866131c5d792bb02be521a31ac6270cee030c33f89d30e02130423886270cee030c33f89d30dfe1c042938cad0632539c3f58c890c6a14e4625937d027a131c5d746358186189c33b867f0dfe1c046ef86350d7a2eba31ac5fd194a18dc31a8a7314de030c36a87290e6e050c4978d9101d64e048ef8a87052644c41a2492f8e521cdc1dd815b068d1af608086bd1b2111c64e98527063211c4a7346bd81861fac64485fd194a18dc31a8a7314de1b540e49381150e06c471244718186189c33b867f0dfe1fac644808d012232b423885650d7a16b45f346bd991217ce85685ad18d511c606186270cee19fc37f87eb191202443808a7127ba17fc2f983ef08e258cc9c545f38186189c33b867f0dfe1cd4390850b0a221af42d185f28d7b1a2433b828903f224ba2f9c0c30fd6322439f8c1f2366245435185fd194a1e7c39487370be62c14543834504222d5c35e824d11ca10f45f3c58f18d52a1e1cf8be5071e383c3bd8dea93a7149c6568a710632189c5f380c28a4f0c6431380c30bfa2a1c29389d3196e2f9e394873705da0b8c627913117ce4dea857c23d05d207f24e9c3190a4e539c31580c30e521cdc2fe86010e420bb417182e903fa44c4aa38345073e2fb4191838f2336274a627d38502be4f74394867f0e6e19dc17682e3123244c4219834507721bf2293c5fd150e0c649ee94e70c4e030c394867f0e6a1cdc33b86010bfe1c8437f87eb0a4e18ac5a894810c3614ca293c5fd0c0217fc64885b10b5a313c2938c72950f2a1c3158a96817f449c33b85ff262a02fc857492f8d1219dc30094590401217e952892f06550c66a73885f063253ac33b86890bfa18041b0835b03fe274c14495470722466aaa3cb130c562c324eec04713b9518e2bc963f21a90c6631380c30e42549418c49dd8bfe10b4a3183708633217ca7385fd194a32b43ad873f0c4e19dc061867f0e020d3c39a86890c021c841b0835b06c607fc4e9926f05122f94582838d05ea429c6d28dd7122609ac42e88c919ae0c643c09479023e14dc288485f869e539c06185fd058a53ac1ad83bf05d2274c4ee885f160a0e4470d485faa8e18ac5e7885f1619551e5898bed10bf0e4442f54eb8c4e030c3909524a927524c1c354e781861c843138caf0bfa32e43159525197d4e1639487370bfa18041a382af2549494e9c28d768f0f062c0bf80ae8c5b4ed46c2454f8af631fa061c5fd0e4218b4061854f0c4e539c34587e129d632ba2a7d2530c02153c18487871bee551c85082012b89551e92987871bee153c18487290e6e551c1a2832b2b8b36cc1878e16aa8f030c1cf8bef01862a7492987871bee153c18493dd0e521cdc30085ff1c2e0c44187838b1a5e36cc58a832b278e0d2406096428f0f153c184925301861ca434487370cee17f432b93770f0e0d1447593b92cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x5712b2ccdd91076359c08488271bda053c8d08125104221a44138ded029e435aae2c09901ce02d28d0c827287237b241dc83b2b8a362a41dc83b01ca037c66c8d010082014c9f081ab1a8520ee4138ded234220eca1cc3111c0546862fe821f046608bc7198dd90df210d432d483b8362387ca1c880f10aa468441d83b91c6920ee413811f0e6e1c841938da91bda053c39a8dd92cb220eca418cd8907700ec13580b5258224dc008883b0ffd5966344867705114686413811f0c02578c6ec965904020cac13291a11b860b44149829b23de3402b2cc827023e42a2a1cc8271bda053ca1c5651905a206ca524827904e362c71a83b50362387a995c69f2655590e1189432ac83025c05a4827904e571608f87350e42595aaa3c48f0a55215e15991ee904f551c6c5882722ee359c42b8cd92b8a0ef46ec55c581ce57149df48579ace5904b218dd910ae380c0848827103604941848315239636a242bc16710ae03f40208827106e05440a28e2f1a8610cc86c91611b8608fc6d48e0304d24f3ab21c85700820424413881b0486590c0928151028a38bc6a1843322c1590e300928b1b520c5470156419b16551e6b388271036028a42bc827106e00ecb2c8dc3009e5974aa38dd9044659446c5814d2c820a4c14d8d012792597cb2896591b86551c6ec8223009e590c01d8cd92b8a215ab2fd5471bb259646e1803b009e209c41b965d044659446c5814d2c820a6c68080530526206c30085ff23de029403f8035020a531ab20ce2d2c82590c8ef5641ac8238d2b28d5471bb2209c41b96591b8659748bb811f0e6a1c84b288cd92cb7063c2895651816257149df80bd1ace18d40c18e30ab8b1804132826b253636a2aa3c827106e59646e1965d22ee5714680954719b2025c05a82651b7e596c6d455478c024a2c6d496591b86209c41b881b1c060c549e782652a8e027c6b38109024a0534b2855478d0e19dca4d847f0312063c6b38d8b0212551aae2c827106e59646e1965d1036014cb308da92b8a362c0a6965f0082027489381051c06599618a8124acbf59646e18827106e5974b30965f1b5159860298243104e45dc3008045239607f4945830904ca336496093bf028a359c9f08d42ab8b209c41b96591b8636a4ae2965f99b2596e701826f279d5716ae2965b1c055976716860101de038c07480ed1bb2340466c8d8b251657147018da92cb709949e75643881e590ab2cc3331a860cbc70f81a91b160f0471a4827823e1cd4390882706660cbc6a18e1f035206d46c58d672caf060c2895651877a362ab27c107028a04ea4ebc2470f22275ab21c5fd1c5a107c9d78e2f0f225092b20c5fd0daa1b6c719878d0cad209e6e18841104e0cc4b208e33044e590c10381db1b520d6c8e556439c3e38d414c83bf1bb1590633f8e350d0e17f43c690cd284a58de2158496904f209c6a18145020e04ec28b85fd0bfe146c28f8e2f2c1238aab1ac04f044e1ffab19c3c31c6958c600880b4ac1b11c471555e38e6e1c8419293bcabab103c70793aeab8b1a1c33b964f252d561e12286f70cb5551e0a68124aa4b09bc946551fab8a37da3c3c0430f0d32d62fe865718c232d4588960d2ca1541e315862918c15386a70819f034233aaa75c6df223e3f129f2d3e51b0d4c1633f86770e06040498254e78e5217f439096310f29538669b81b319e1524e02186010bfe02940888034a90f1cdc30087212b920c8c192928b2c6d520e0c48512a8c7463c5f795d51765464639b95c90e42547a714cdcf232238a2a2cc5950316451a9f7d28f0a8a22b440d812527de34ba9ddd3b11c714e569ca8d8ca5234a4421184211c894a469488e54a76b105c20a8e54a6db17fc9b653b19c9618446e353959af218446ca5367a6ce397a9c9c69d0e8a520c90853679b9e184472052bb8c0636ba952ce5f1c6a180c6da5271a4a636526b9cd31272a35ca8dbcca92bc62eb28cdc6890e6e524a8b8c67f0d0e45c28c8c2991bc9030e2cc85f0817f030c05f87210f4d46064278276a20f49acab89320a15f10dc70750a3848e275a707c245192536fe3008b9492d736b466684611b5118d666c84631c590c666be82691b0902fe05f8319048e030c36a867f0d1219dc2fe836506b619744eb8509239610ac21b93b1220e49bc31a918f1b4a382c7078e0700a2428c8a487032c920ef46df8d85044225aa851d1cb1b4a441c3f583c11b0a4ed46448b9903de2bea31ac0bf06b62ecc8e580c30d12441c9378634863302fc18c90af23020d6c8518e16a30302fc18c868923020d6c70b926f231d460605f80c30d1219dc1ad82e923960a22857c0bf0632030c34487371c2e42bc8e58db3230206141c39107231e4d9c5d9518fa31e4642883c6890cee441a8c7c391071e2db28c0c319017e472c6d98e170d1219dc671828f04de2c54560926f231d42be1ad80bea147472c9448bb28a1317f412385089a6b49c41f74ced99ae380c2308e0a989f435464e4be7999635f41358d76953f0a340fe4a9b9a6a33b40d38d52950f08ec10e48df9aee36041878d848a7b10dc64942eb846e44c2062c08b0112324a05fc0c305d614f406280bf0d121cdc33b8721064649bc1448bb30c6b541c5f7453d8e521cdc29e83b70689031617580bf27ba0c6406187290e6a1a2439b85fd0e42073c0e980c5068e) (ReplayFast.packedGroup 6 0x10346a980990176203c8bd85bf295d05863e681611b2d327e40888b08023140468a85ff07de11446658047193e207c4088839017a02ec07380111afa4c04af68d80993f345402987851a6e4f840ca488f9b8610b437c8647199635f407385ff07de114428089d71a2a36040a780bd101e2074094830926ee43c2323c60104ca293c5f3412788a2363c6ca84210d0e17f40778231096a228c40e888f024e048c3c28143029e34dc0498d8108e208e411f93951aee327c645864703de4a4c8ed4e07ac76397a0b0c13b008e05842178e071c8204047e787290e421e541b880531a193f3e7208dc309f2140402387290e6a50dc686848f00a614d49f0819a9c8310bc27c85011356011c3438677090a19fc34387350e6e18042ff8d0d00a6027401a8181023a11c424b4e07885e19fc34385fd1c0e3f3c2a595129c0f13e428089ab0bfa528c4eb84f90a0226ac21786f91b8617f42a590910976196c1208e07282a066a703cd4f0d1219dc14587370e420c9c720964d2c96147c5594161827605846b38e0725a23432703c5ff08620fbc39087290bfa1e5ca514d678862350a0b0c1611acd2eae2fe8bab173d350e34387350cee17fc3908d4307dd359e0eb86770cfe1bf48e08e5f1ace38ca6a1d2870b46381a0b0c13b0cee17fc216936d1b860fbca7c813b0e521cd40b08d0d091e14ac2fe813b212210b439a872126da143c7e885ff07de47048e694051cba350c8b98c3706ba15f462a51738e5219fc3e5813b085a3f4425192350b7e395a0b0c42d0e6a1c849b6850f02c2011c33f86770dfe45cc6864a2d8bfa014c02b8d031a16342467b8611145945ce02989189f9f19fc33b85fd0cae383c3814e218b1e4562703c18b0909361e111826d05364cd23e6c13b008e1cd430085ff0e423f3c3e68d8d00b210941f7845122e64db46e184bd199651c40e081c5101e34dc6c3886508e236449439229066204d49e382011b02024c46f8157043e0d4a3e6c13b0bfe45cc216936d1b860fbc228924319b6037404b94711016205c069880f103a033c39a872125ba351402a87871a4e143c3e68e21076637bc703814f062204a296ed471101e20740d987851ad205fc69352438bfe10b41f78dc326da033c02385fd212212e425d92432393016439487350e6e1cbc39080af025e143c23891c8a4871ca439a86770e4205fc3e2850f08e2152ca4287ed0382353a8b9c0cf0c6938ae0c5818d1c551f36394867f072a0e7405f87cd0fae513ca1b4fcf819e0fc433f86870941394e0a295e09c6b0a4c14d9649199d1be62fe86f922e538c62ff84311c5f168c1f74e2d9ca614746a549ab8e6a17fc39089ab07dd38ae34386770bfe12141f7807d151a1e1e09787869b8717fc21694989b171d1434e8fce9acf393c2e28e569a87350c28c851b1a89350e71d851f1a9134960ad927499b301540898dc290771e2c32b48278e6a17fc39084311a6904ee717883b1c6a04ec31ac6870cfe127209dc6351a86014c09d8d252926359c0cf92431b1518d696e8e2d00a604ec6928e2f104e38c441d85bd0086043c8938095013a336431a80e9016e2054454942f1c564e262148470a5bb38bc41d8e358bbe38d2717c8271c5d490e0eb883aa3431ca439a805500b214c28c8cad7159e2b42719cda906b928b65168a450afa2a0a717c7350e42142a70fc0532485380e37d92dc9bdb05946ecc4330ac936a62fe93889a03043c8934af78dea195a41dc8270cee1c843e286870cee209c57b848719b238c441d8d670ad21cd42b7813b1a4a180409c8d01040236a46ec8e0304de2b3c5774dd998b62e0c0f78ae49a0304ec6928139278e2bde4138e311076359c2b486870e6a15bc09d8d250d121cdc33b87210316362c70183870f8a170c5128bcb18c60e341ba838f1706387c71a8ae5076a464241dc13b1a4a1034680817f035e362a413c13b1a4a061c0c696611acd1036029949285ab17f42ff8af6827704ec4138ded023e08bc1158dd92bc636a209dc83b1c5a209c6f6814f05aa350c08391a1024a04ec07793851bb104ee083804d1c5a209c6f6814f007617f42ff8819103e20948a9840f082638ac206851702750b5641d8e2d104e37b40a7803b00aa5834717881f2c6650e4680804b0ffe20dc16a8da90626501c0928d67020a00540f88dc319b209bc7014dc38c0217fc020950c85ab20ec71696332c1a209ca1c8d01023e1cdc3908325104e047caf18dd9009637b40a7803b0c020cac9bb82011b8638cc13282d4a87338bc40f8055104e37b40a796391b5201149f08d67021250e409256399c5e207cb1c8dd9107638b4b19960d00aa209c6f6814f00760c4ca0381251ace002400a93e10ffe010441b8cd904d607c2b1cc8271bda047caf18da9280e359cb1c94aaac6703bc0768dd92c66362a717c83b1c5a20e471780ef01c659746ec8d011b8659a611b9659856244c2717c83b1c5a58344138ded029e00ec394867f0cee1c848a98051009e012c7158dc31a0259640488429085644c47178e330f320ac43bd8dd90e021b6c6305659807620ec716960d104e37b40a7915300a238ac2388e2f0b8a013c6e18009104e37b40a79659065636a41899651132a07340eb8d8aacb30c2497c560d881e107c209960d1c5d20ee41d8d672cb259860d28d8aacb358ccb2c565f84d6)) (q (ReplayFast.packedGroup 6 0x1a243008501085e05a44d5809307860f04854914304020b4c29380d8864b353420b8d4485a70274052819a82c735b46b8877b1ab904ae008816102764db427c857901721ca433f86770c021c840c7818d1a8602441e183c121521c043cc81ff27724da409b8de319c637dc70b8db304da04ac69741378bfa2e7c5d595070c722e92090c0b9002205843e6813b024204dc27c936d1a0e33a468587290cfe1cdc33b872107860f0467f83250e0233ec3cc8311271d04de09b85e50c6904de0908d0b026e26ac6848ce90d1219dc300872107860f048548cff0f8a33e48a18cfb04020c4467a8269157e2ad42be8ab6826f011c33b85fd0c0217fc39091590c3605ec67f87c500ae016467b8d030c220f0485489a5150504860c680470cee1c84715817f1c42062c21685e50f8a1e1c8e48a2c817300440b0813b0172048471587870dea4d8a090c13b0f9a058405c8121086217fc1f787350e424a1a090c431024e33e409b8cfb0a0233a4a168cfe8173058409d8431024e17fc1f780110cfe1a1c344867700a603cc090816309f205a4242912d013a08ec05c80d882c704ec0088d670243058409d8431026e1ca439a87370bfa1c849b686f5091e196c32b823b0f1614ac2879405069102e61dd82ba802305843e6813b0e6a1c84678801108620484093813701724db4447850e826f1e3428441278bfa561a05cc13b02c21f3467881211a2a36040a78d8f007617fc008843107de114431387350bfa1c846be80ef045e049c649865b0ef21e2c3ef86d51b22209c287841f1996191c2bc812b1aee4ddc18481371af2013c3ff9177103602e40078124826f36046be822f2c920a4c169412b8d121cdc33b872103d20c4c193828b157e362c55c41279b02363c68a814f0bfe10c41f78053008e1a1c33b8601047609046bc8d7721e2049c6c884f9090a027401a8105024a4ffc4104127809e35f40778d15007614dc20f88270c8e4442090c5ff002210c41f78053008e1a1c33b86010a0214146c881211b1e121420f80f1013a00d4087812b026234dc89693770296087c11d82451aee35e46be803d03b603bc97d41218bfe00442808d9108620fbc22885fd1b861bd424790cd0df2332c32d8d8d1b0235f4323821f00a210540ab8fce8023014c093842d01ee004409b958f0a0236442fe848f002259a49ca81211aee365439487211b021e643bd8e41194207bc09c8ba6826f04846bb8127002259a46bc81db0bfa123c9ca8d951b1a105c07b8dc326da1a1c39a87370e42143c2ef95ed21e20c9c5c8856f032a2e1405285a925dd00462168dc326da04846bb87350e422f9c09b80110a1d04de6e186890cee04841458be71b2a17f4247842d26da364c07b80470d0e1cd4280840d1c82354c2ba8d8102c643649ca856915d1049e6ca81211aee08b401e8053008e19fc34486770bfa363c21081270a02364409b8d7d27ae1c0492180ef12aa52dc69b810f224e02745f3828b160e0ccc33b85ff272a1094282844507dd255607785011b22014c02388a30a0a364c2e5812f096a449c231809d199504de0938d8f00a6011c30085ff026e03a4665809d006a043c1df9384826f0484b3481271af2013c2808d911b2a363c2108d77045a00f409b915311620efc6c08505295e172c6c941378a0236440ab83bf1b01049e6ca8d8f084234540938ccb01d204dc4aa814f02a23604af68d9092ab04846bb96691af2076c0278d95045a00f43ff881b12aa4ac46a94955acd235e407a80a525f504de6c78127199603a468a8d95084204846bb822d007a014c023867f0d1219dc9eb870117ce0a2c4aa813727c2394c69b413792aa332c68a8d53277e203c0ca880309f24f52093cd151b1e014c023867f0cee18042ff80f1013a00d40828137029e05446c08d91085e13e4af683ef1b2635f49eb87010b82049a09bc0530bfe1804023809d006a363c6ca81211aee08b409b80ef1afa35dcb348d7903b6041404e80f11a2a4bb46c288192cc904de6ca81211aee08b46c78421026e014c2ff8601008e027401a8105100a3452533c7350e42143a09bc7350bfe1c84028804d1b1a34dc21284711a6904866ca8053008e19fc34386770bfa18042ff81371b1e10840908d810466476c91a8d152bc626ac01d814f1afa4f5c380848501de03c404e8035020a490c6c891730ef2201453c950714cd45ce2178d8f1afa03bc9eb8d950842011c2fe91730a96157c84880931b1a08d4028939526e5490e6c08d950e521c8429b877b0f3245ca91ad1db024236046ca81370e5218043908501081a36443cc877b22e64a2c0cc51db9b2a04846c081370e521c8427c8d910f321dec8b985052bc545ce33f867727ae1c0463041219b2a04dc6c784210c0217fc11f91cb274a07f41848d1500763f446c8815122e6476c23d928b07de35f421293d101de08c46c680510241476e01d826508421a2433b8ccb051a03a496096352cb235e28b9c687240e26aa7e8c053008e1a1c33b85ff085e13e40b583ef2caa121209bc053008e1cd42ff842d26da03dc1f78fd1047e472c049816b026d3f466e18ccb1fa209946df8d7d04da36127e8cd810466123c6c6841700a217fc21683ef08a2370c6658e410a023454af1814f1afa3f3e073890a9c8317fc21683ef08a2370c665936d1b261cd43908d910a1e) (q (ReplayFast.packedGroup 6 0x2dc407881322ee219442c882d097a1f7c9bb82c305a2126c37a826b1b6912f621885fd23d22774284449ba94e0b462fe86570ef2071c0e6835726fd0b0e2fe8daf04d60b0c6f986bd06ae1b543bc8656824304ec02380b3086217fc1f787350e42143c09a922926ee19dc34384850492035400886f9111e191c22885fd26fa1e1c84881211a9236bc13580bd102621641618df30d7a0b4436a81a7033e0a4cb238d0723de35b2161c5fd219a395a124c6f90bfa087c32982290446196c6d095331b3504869c1824904d636c469c8dab0b9a0482124d383121602f420a91771c7a20b42e681cc81ab0044059813b086219dc2ff83ef0d0e121439a922919be33842e680d48243105409040d5827610c437c8cd126ee3334114801102aa223c32380d5198638d466b82690257073441882d081ab00440aa813b08621be4447848f19b6014420a91868167004409d87290e6a1c840598dc30a1e04ac06a82c301ca092466142c38276011c0598dc30e6a1c84216850f025e04ac06a85ff0c02015401a809507de114400882c300da05543ef8d0719be4e94199848f016e36bc6e4928f101e076ca8c42c38276011c0598dc30e6a1c84216850f025e04ac06a85ff0c02015401a809507de114400882c3081a342c6838d091986501421185cd016e145c64f853e858704ec02380550e6a1c842878dc30e5202bc124c48f0a56501206ac13b016610b439a87210a1e04bc2ff8601008e04ac02a80352c7e0fbc22881352452370c0088677019e037c05787c5278e0804a02851701aa126c03784bd097653e404982c306620cec12487290e421e641dc83a726f618c6a40835c858718049e382010022071c09d8047289e0b0c11c823707890b0e394867f0d121cdc1a282c322ca090c3f6964d1b9e38a472f8db50c622a9a24dc64701be012c24d9471101e200c0aa87df066206b471240d580aa19fc10f91990a4e024c19d810301a9126e3238ce319be338466681550b9a2692095c13b016610b439a87210a1e04bc09a92290bfe0fbc6e186890c0204ac24d929f0401126e00880df0bfa04ec9be9091104e1e1c9c18dc30c8e126c6718cdf19c2331c66d8ccd0b9a14744d2c22d0a51126e09d8dc30c8e004406f85ff085a0fbc22880470cfe1804a38880f1006087c8cc852700ae00d4049810301aa069c329832f1a7d04ae2fe813b01664df484887350e42143c09781352452370c008860109361034095861ba78e080224dc0110276370c39a87210a1e17f49be9091104e126c023861b0256248c057461b8022039401c85fd027610b49be9091270617fc1f784511b86011c300805301ee00d40498095043e186a24dccc3198e103424d488f81d60394668461b8f0e186a413d3b51c76108c71f478782aa051c6a4461b8ffe45dc05b8cc70937067c664412b8c8e4e0c6858d071a1233d46618ceb1a06108c0aa85cd045a0394090c51d0a5102ce008813b26f24a4445c888f024211144d280b31a0e33d441387868167004409d81210cfe1a1c0598155028e352402a849a8167269400881c7016617c409d88b9111e0484222812b2522186c516822d04620efc6cf4a2d827622e44478a2d009600449bc9186945b00f41698647030a355a4d2c011024204ac68581a7035a35341988e26816700440908445027622e4447929126f202cc4d28d0b1caa36cc6f1804b02aa00f41149186934b19fc33b80b30e0204ec090801126f21a1c526849b893602e23c3c155007a1e1a059c12b00224de433f8677077e02ca4aac051009e37120b1ce2d1c7904860298011038e04ec02387350e42143c097840d0242449a059d1c101661bf46d48e5e825704ec45c888f0256058a45cc09100f602e2447c7350c0248a40ff4163802211143ef929126f204ec0b18d0b19f633d4119803d230e209e02880491a06109405c416394ce004422287df25224de4025861b104e058c6b68d711aae08cc01e9153116252ba0b1d29100221f7c2228a6726f2186c413816300960614a8f86472bf5209e0258df11bea37dc6ae8da1045a061401e87ff19a645dca3947df82aa1f360a98df282c7299c0088445252204ec33f86870cee17fc30d8163030a12141f7849b884a126a3c3c22d230d191e01e80391999186e0d080108a4f087c898919882c7012c6b88d5d02c6355c119803d21e911160768d0485a700ec01e8d16825704ac029813b151a02e20b0ce5527da38fa095c40d0022071c02985ff0c0204ec023812f006a048604e81988173011c39a86770bfe1c841f7850f088a04bc89340118276058400880b9024204ac16983c10a4e10942478d428a4f014c169852703161f3433b87210f8a011cb1f87290cfe1a1c2fe86010f321e1c10083c303ae0eec30d951f0c8e10b424287010fda1f7c4138ca71172540a413ccb519551f7e0eb85fd14de1f7c6308b090c522c023efd38b159e36a2323c3bb03ae19dc39087c503161ca433f85ff0c8d1f3639a9229278d1e1e39a92288c37149c0c582d30e6a1a2433b860107860a3430d92290401186e1e181d70e520b4c39087990cee149c3e2818b0cfe1cdc2ff83230c3610b4323c3ef0fa64b1c3f6461b8e521c843cc867f0cee4a4438081371caa396c6fb8e171c7e392c6f18ce302ae08bc02880ef04da118c485452794ce0b4e0798053008e) (ReplayFast.packedGroup 6 0xc0598011029a1804945850127720586094881b288102ce09d80030a02180494582d301f6370c27c842f0022011c6968d290b9e03b4059805502be11c45b580931a4e347410f8051082632ea059c13b000614046889385002204ec00185012bda00160d38ce8800702cc09d8e310bfa180431e8003043e058472a80050462089c0fe8ddf1b924a2cb34832f07b208720b0c0030c7a04ec059936d002218042ff8161046208b4124847b07de1094194832f06660dd49458ddd1a7a376c2e8851d23110ca6300939f25164662124c00302c2089c25e863d027602cc9b680110652371c2e88248865300440018161045a18f410f82310a8a04ec059936d038e0ccc19483bf26dd151634486770c022a7c6cf43298bfa180410e832f00220ca41bacda7035234e2194c60103fa0d7ca6285991c650926124939f1a76067c6ac81a7035233dc1688dc0849301b4034821f0c020ccc68c8ccf2332472c0fe830904ca0ca20b0c4bd000601b4034821f0c7a04ec059936d002218049d18d2f0492472c0fe830904ca05846718329a5825102168c0f510ad058600880b30c7a000c09d936d2746092430085ff08f64a2c1f7939f084a46241998160849300448cc832f0666389c0d48d4c800b39541168dae800704ec059850500061af471d8647002204ec059936d1c8a03b472a93cd1a5600eca1982d0800718f409d80b326da00440e3800326de174400280eb077e3772002c0110006174431e813b01664db494886bd04920554002803b0ffe01cc40d88950652209c9ef8375031233721bace39298e4bac00b8d4707ee0ccc9dd42c38e9e02da002c011000604ec059936d0a0a4e62001c63d027602cc9b692910d7a09240088155069e17fc002845107de1414047854500060b0c2948517283e4e5c93a8d1303460cc46914003816604ec9b692910d7a001422885450bfe0fbc03e85050c7a1e1c0088155008e17f40c485990b4a466ca0f8d131a421f7c0018a53138e28f4521838d06ea18ac9f7832f1a451f7e12496528a8b04ec9b6801101da03ac22293ad1bba4f2416d9296800b02cc09d936d252218f43c386bd00090b4641781cd00210b0e01d803d00720b44662424992aa0ccc9c140058022055409d936d008e1f7c1618329095a228c454881d22f6151412480050a0a349c01d80a300e635a4025938327c2340a002c87d286600141fa862b147a16544f743298a2e00440aa813b26da38e4028851d1a8e057493a8d6b104e141469442c382764db400887370c021c8407680eb275a38e46ee82c308f64a2c6948dad0652382c2cc831516e51f7e0aa853f1156222c3ef80ed01d6111471c8ddd07f259a49d847df8a7e22c405c871b1c711af609d86bd01651e1e0088155027602cc9b685fd0bfe392c9d180ed0f0e109484883ef0a2e114405c47878022055409d80b326da4e8c3c38ce31c9603b49488e3f00a200e43ff881b0c7a14142948d2f0a2e0584a63815d020a05023c3ce3f00a2004409d80b326da392c07693a302aa4a442828d2f007620c231ec13b01664db494880110bfe1f7c409863d0f0e39547258ce3274603b4282847b1a5e0fbc01d84251c7e0144418c5290ffe058440d8cd9014635c23c3c13b0166204c31e80110fbe4db494885ff0a0a1e1c6f98df119a634742e880ed08f600ec1f784251bde014429487ff0a3a206c69f80a319b235723c3c0b302761414409863d0e521c843cc80110fbe4db494885990f0e20c47228d2b19be03b40c48805021235b2418c77b0b8e0d723c3c13b0bfe1cd439080b30a0a4a1c1f7842526da1ca43cc801100a238ec71c85d10f0d209e084880490271ca434487370cee17f4300821f104e08c4119822d044e374c6d08dbb03fe07f4af180572cd2204c9f54827843e18046fb822f044a08ac6f18dcd1b66015cb3481ff2bc64e14409c187290d18f6323801101ca04ec059936d252218f4282941f1a5d18f609d80b326da18f4323801101ca00e43ef92910d7a51ac6f7463d8c8e1ca43908799027602cc31e87870a0a34aa31ec64700221ca439087990fbe04ec059936d25221af431e87878ef616641ae463d8c7a38ea35ec5ff084a38ba323c011027602cc9b6939a8c7b08cc00880e50072180402894330ffe203c40d94c70252529400783091b5e51dc05a44bd82761414059449b8bfa126c64944af848e44b224dca730cb508e633f86890bfa180411c821d21b20cbc081920285a333349d28cd28587145c28e94051a8d092602482490c5618dc4948072849301242fe8a63125618f4039412180aa340206ac7492af902e620f84ad220214fa059c0110276011c39a85fd0bfe1c84059843107de143c914813508a24ddc06a8dc3030a032445c80b91926196c869805500a6012402b87790daa1e1c22281211c8a36bc71d8dc9082600f42574121921235ac0cf8d4681ab02cc39a85ff027648a4390850f08620fbc00886870cee121437c80d50242377c6f081550b9a4ddc09d84310cee17fc1f78687090a1be46cf8689051617f412491e9097a132c520899703de2532124c13b086219dc2ff83ef0d0e121437c8011111e04bc22880470c024f7401a80952ccd048606a8011016604ec21886770bfe0fbc34384850df2223c39a922926ee1c84287812f08a204d402386010492048402a8035012a)))) (q (q (ReplayFast.packedGroup 6 0x8c46e940cf8842105c1ec8e39105e016406744ab864a02cca0f8010819319dc16b83250276000c27c850113561a1c24284ab096a032424ec4cb00a2104c24e44b5800a000c09d867f0d1217f4300821f273e3f44a84821c893b0044059814d104e394c6b88cd91a990326255849d08260144001816b0cee001416b8325027613e428089ab0d0e121400880b3029a114421780470192436419488271ca612d46ad8cd91a791276255849d000605ac33f8677000a0b5c3808325027613e428089ab0d0e121400880b3029a114421780470bfa132c06490d91c6636e425a85472122376a265c13b000610bc0088e3f08e21e1a25ac03b08421b6c25a88a3103a5072255c49d000605ac33f8677000a0b5c380813b09f214044d58687090a10bc02385fd1bba392c11880c921b2371c02784ab082e38e484885471c6512ae008813b000613e428083250cee26ac3438485016605344138e531ad633646a3449d80061e3c72785fd0276000c2a590910cee13e43c7855902d619fc00282d70e0214044d58687090a10bc0238e071916032486c936685af000c09d82d70f22142216bc3250276000c21785fd05ae195c32d854b043e090484884ab002202cc0a681cd283e20b4209881b093912ae0598df11b5a59441ec42d7800a04ec001842f0cfe19dc2fe86d50e061e2c32e807b05ad12760598dab294a37ba1ecc32500220c9e059814d03990c96002801101da03ac6ee42d7802202cc0a680050276000c27c850113561144067882f114612ac6ee824981d60732067c81d0cee04ec00184f90a0226ac3438485002202cc0a680470cfe127404e9475224d02ce09d80030a0210bc00880b308e206ac68840b38276000c27c85011356114400880051a3603ac69380b31a52104c69685cf019e12d44548833114e216433b8687090a0734036814705ae34441498cd91a2606849e48ce8819f001409d80030a02346c2fe86d50db634c441d8d2e81670044002813b0006140468d80eb09f226ac22886011b8633140598d2f13ae34740a98249039a20b48bb80bd04ca09ac5278d16816704ec00185011b86331401c801109f201440028d1b01d626ac228842f008e19fc34485fd0462105c0678d1d02d608e40598d1901ee133430882bd19d251c414d880f169a072440140cf882e001409d80030a02346c1188dc3198a00e400884f900a203ac69681530b86461a059c417000a04ec00185011a3608c46e18cc5002213e402880eb135611440e3804702d602cc674805313a208fc68b826b121606540a393e11a2102ce09d80030a0210bc0b5804721b234643088cc509f2001468d89ab08a219fc34485fd019e51c414d82bd101e25dc421809325e608fc0ed8d16800b04ec00184f90a0226ac21780470d0e19dc059848502061be41928d2f000a349c1938233044e3474a228d18800b02cc09d80030a020c9433b84f913561a1c2428011091e00143a7432780220c9409d80030a020c9c68e8153016633140728039085e19dc27c89ab0d0e121437c8d2f07b20144adb4327802202cc09d80030a020c9466280e5007210bc33b84f913561a1c24286f91a5e040c22880472bda2dac674805500920164a388d111a4e203c0a392ce864b0f6409d8003085e19dc27c850113561a1c05984850df2004439b85fd0e420c9407280df19c6330c24796692bda336c66795e3064e334c3088ccd06262e442658559026d0c96192864700211d3e1ec813b000610bc33b84f90a0226ac34380b3090a1be42fe909108e212ec25c854b1c663532192c3d90cee04ec00184f90a0226ac34380b3090a17f43ef874f064a336c35ed091097612e42a58e32864b1f7c3a786bd0022053409d8003085e19dc27c850113561a1c05984850df2114402384bd28e202dc04a8007001e20140d5832500aa11c489381131ad10c96192848f19d51f7e09d8003085e19dc27c850113561a1c05984850df21144008804719c612f4a388d711a16014c9f08787835635323a7c0510022053401d86770276000c27c850113561a1c0598485020611442178047082e1af472987ff100a206c0078129016e0c2466393bd00aa33345b594a519a51af633b813b000613e428089ab0d0e02cc2428103085e011c119822d044e1af46699445199d1af609d8003085e19dc27c850113561a1c05984850df211440089471249609946df91992cd233d2323c14d21de0f66059813b000613e428089ab08a20044124863d19c2039435e8e3d0c8e0f646b746bd8276000c27c80b30cee14044d58687090a10bc24784711a1207046a54647802204ec00184f9016618f467080e5085e19dc28089ab0d0e121437c8e5b0492053401d8451082e191c6849471101e45dc40e94332c6a1e141198dcb1a960ccc6fa46478276000c27c842f0cee14044d586870166121437c863d1cb633841248011008e014cb3493e11b9643cc6a5463d8b86004225ec0e507b3028c93e9452849304ec00184f90a0200442e18d2c816703ec09d8dc3000610bc023867f0d0e02ccaf6916f16d502ce00882490b9202ca1bac41322a502ce00880b3029a1804945813b000614049dc8129104221a46e18df127ee36b2169c41722a50ace15980d8849304ec00180b300220534300928b0a024ee4094882110d2370c124806901da0d4c6f842498276) (ReplayFast.packedGroup 6 0x1e1e0db8eb08e9f3e5c18a8fae8df31ce428946bd8e3a1cac28946819f0249fc7ab464784de24d231ec1d70339167e2cc90fc8a8b277c2da89e28a6b17d48978849237d14262cf87e50f8113ce2d589e2899b26cc4c985ab131d1276935838b234d0ebe3bb875505ee530202dd1d900b6024c1d783a5093a12ac2dc85ad14b2132e2cc84bd8086011c2a3850c895716e42db8a1c893b0ebc51b85bb140e12ac24e9277138112761cd849d093e263c4a1914114561a0499044ab875e28dc8a08a2b0d761d7c51984bd14621cfc84d89c1073612d489b898f123e0bdc25595c8897b010c0238890896b0e6c17a838d2b3512ae46491e7144d127e3aa82f72a79127612986b12789016e1d7805500a6016402d90c1089228ec2db85ad143e453c52e405b80b2014c02a90c10892016c02ec7772825016e2dd85b914110036212949e8013016c006800b0012001c02e83150fe64ada242c03900964e32238c6db0842477a222c237076e0d0a193c4f30a061cea070c3131e6901a6002800307ba1cd4390806901c234dc0c7818b0a25049633b87210f8903860348005024a062c0708d8f01c60c9a070c00500d204940c580e1030a354ca7086012516000c1ee818b002249c439b81850d120e1c6c286770e4206443e285fd2cd202cc2479395025a2f3c5cd838d194503860348125000a062c6be80e1064f33c4192c12f01650496034800307ba1cd43909483039601a4020800500ce036c00183dd0e6a1cdc300811d01660c9c68a8cf1020e038c0708d8f1afa10cc9458011064a35dc9388d791b0a0c5409292ab27e50f6600183dd0e6a1c8428943278e6a01a400183dd0e42596a0e5c00307ba1cd439085108167010430085ff1c3d01a6002800307ba1cd439080b301ce072c03496031af901a69c280b301ba00140349669077a33c2034d385064e00440e5937d05aa0014033806b00d2000c1ec83bd1b2235e49ca8d8d07a614741fb8829112600549fd43d9a70a00141de8d36864f02cc07380e9000a363c6ee83c31c9d072e05980e90396393c07480051b1e039c1e18ddc8397000c0e580b301ce037467c848f1bb60f4c69e806b0a3e0fcca07888d08ca206c6f0878509fa346a0e5c1cb077a4e120e5c0b301ce03740028cf11afa123c00280112cd24e546ca8d8d00a634dc21980db00060f7439487350bfa14d428f8c471422494c5b5823d2bc605944e8413b915614fa059ccc7000a332c09d817f016504ee66380051996000c1ee87350e4206dcb2b8cc8816706dc664400581ca02cc00281ab198d001607280b3000a4eb40088ce301be330cb348ccf091e336c308813b00a64f840e5413b800617f4022813b14c1072e05980e5034a332209dc603199902ce00280ed01b602cc2228053013a59a47058dc70276072c6b582b30346388a0e5c601251636b400183dd0d0e19dc4598d29279e0994b0f80cc827703b40598601000a4a2c6d684452cd2371c0ed809d00d2036c97688348167000c06f80b30276340c1e980050022342c300928b19ea180c020806b01b6072c02a83270866057c04983e3046e21fc67b888b28350c9e02080b30c02001494580df19ea04ec0e580551a06000c0088d0b00d6036c1ee87350e420c9c1ec8cf7046e024c0ac849f19d10f6600183d30c06517ca0d4327808202cc30080052516037c67a813b0396336468180030022342c30186890e6e17f425f84c1064e0ccc67b8cff070e506c308888d179e20dc9f9838b29690c9e06f80b31a0e000c00280111a160f7439487350e421e64719849f0b9a33a40c88d088397037c6818003000a004468586030e521cd46758327086612fc68385310a3a072c61e432781be33ac00183d3000a0044685860300d60c9c683851d28c10c9e06f8003000a01a406d832519ee506c3088893108a4aa2192c05716d64e1209dc00501be02cc394873505aa109c09d83250a5e174c96c86fb1a190c9606f80b30006109c09d83dd0e6a1c8423896068277000c1ee87350e4204ec238850a827706ac67540b381661c840c4800307ba014c45987350a2502ce0028011016603260d28d7081671804002928b013a123c06d81a52cd2000c394867f0d121cdc2fe8d591aae35a4a0d81db0566184444987d30712358c5e78845017e0e649794011886a1be2002c0eb111e06ac69e8cd9034a356a001c0c90276000c27c80110a0226ac22880b3000a338425e8d6f008e0c946a5805527c206bc68443258356004216bc21f046208b42a242c38bfa0f62067c5fd15ed001609d8dc3000a004400184f90192172472340c98c7a001600880b3029a00ec002813b000613e428089ab08a203246e1888f05860b5c192882d105e033c668964319b50c96008813b0192370c002888f064d0b5e16180c90276000c27c8501135617f435e42c3802204ec0648dc3000a223c059814d05ae0b0c192944087b31bd441d4325802204ec001850109f2001444780b3029a26ac228881b019e04a4669830906264ddc66642c3802204ec001850109f203246e18005111e02cc0a689ab08a20b0a16bc0110276000c28084f90192370c002888f016605344d5845113ae0b0e6719441019f45dc40d82c28193001409d800309f214044d586870cee121419282d70192033c7258de3093a08bc6fb40cf8192001406784ab0466)) (q (ReplayFast.packedGroup 6 0x22e200fc05b0086011c01b801f052e2434846845d12ce27a42d789df112226ac4fd445d8b46117214bc01f08ba15e490885a313e1007e25584cd003e2454916883b14d1007e03f8085006e007c36a845109aa010425584a70f5e1f1c26687ed1d3e011c838845b008a401c72686b7097a1a5c3d0805b11ba239436e86e10c0629a44b882970c311336255801f0d6e11742bc85af094e1a5c02d8043008e22444b491af13161d1cac88915121a237485f86e1134a0b1c4dd88af128112f6253869700b6248448e88dd0ff21b8441d82c529fe25c4163894e895700dc3e38043008e12ac5a8874d1122282c2da87df144512ae01b805b12de11742bc801f0eb21cfcac889c11219117601b801f0daa1ebc3e3808100fe020c042845d08a2135425e87ed0cc2215c26684ab06b913362c084a720f512f60218047006e1d34448851309be164222ec0370086011c22e89e9097a1d3428984df09e512f601b845d103a38da22ec037003e1adc36a87af0f8e010c02080470106021424084a3239a164444887ed1052198439e8755099a162c22e44ab8c72448a22ec6970086011436e8f43201a23bc18a87f91f8900de2cc90c3006e12f402080472a2a151201bc01f006e117439e95910af222a222ec037003e010c020858508ba16d42559591099715e431e44ab8e7e167c518445d8b0a228c0218047140e46c439f8747142e262c22e953c806f007c486908d006e1cf438487471146161488b84ab0732132c4dd89771315132e2da849f131d12ae02d89690b6a25b201bc5bd0b3e132c86189131192245446e801f0d2e1adc36a805b006e25b45188927095620cc3ac85170dbe1b743be877f05920b2c25281570a51132e2cf8599003e16d404186d5010a19843d78043008e143425e8537142e21f4507401f8aee192c4d38747003e132c52491b3121a423433985af142919ce02d89790086011c44889ab18c1132e2bb867309962852339c5770b6a430c517464b8aee1d5432588a30b0a28542da8a2e8c9715dc3258c610eaa007c3e38a49109229942d788348c971d542bb8043008e224450a85b50fbe28ba22ec7390f3511661c886a30bea07bc22e909f08b21f3c48a884d127e239222cc45908ca4604339445d87221a8c46288cf117e44bc427891304ee11743e74577893e192c2bb805b0086011c45388bb12c624c44b890a7122a37449358627124a25b42da8969112249b44bd955312e9249602180410b1e05ec0cd48bb8aee127c32588a7003e22ec4a78925123a1fe48d8883b1291249649289412ab616d44a149499286430c4a449258086011c44889ab12ad22ee2bb849f0c96229c02180471176266c853890d211a55ec3ac876114d2224450748bb849a1afc00f86a30f4217d445d839112ca239448a91b11249259621e898f21861f7c2c7874d103922ee12686bf003e1e848d588bb122a10f46e8896508b6000c84f898f21860bfc2c78903103925968d58915109a007c12686bf0f4222ec21e86a304ee07bc492d55b131d229e00f86a3124a259449d88a7139525968b691b4914f17d435f86a30f42093445391b9122a26146e8884d11ca0e440f7909f127f116c13b4925803e1a8c02d8037124a258c498897112ca23d41c890a703de093c17a891512263744426885d1192427c93582712c4e0c5c18d83df0466053cb0290f691eb016c02180470eb21d844bd889112d115de020804511ed007e02d8041008a007c24f857729fa259c4c3893f136e0e6447a49b793e21a7402d896700820114a6488f591ea26da2bbc49f003e27e44d3895314ca1a742fa8576932f095c9e248b984a248da00fc49f003d136e1c78fde803f007c45c805b132e25e426d8c61121a1d644e0d08d2af5265e4cb90a7121a423402d94fd13f6259c4d5c7592af5265e0208047132d23ae2ca90c691731cfc3a389a8803f007c325c7451171007e0218047003e22443b58365142a598c2d78a48803f1ebc02d801f01061f9c03a86ab12ce1d348dc864b136e087447549a58732498a2bbc05b12f21afc3d08041008e22bc35989cf04a20e64931838d0aee21cc2bc88e50876121a26dc05b12f201148dc90a7139e136c4d34589808601040eb85890339265e974898692ef1d5485e494d88b62392494c84d237d242635b86de91731d1c4cd45978b2e43f2454c043008218f241dc745236512ae3e384ab0b76281a2c8c5911076282a2c8c5af0b6a288a221c041008e110c2c893f0914f429c3da838f1309228e021804709ba151c288488f94da18e454545858086011c26f85850a2521f631c86b70d3e1d043ac804126764ccc2da8907120223743fc86dd2362118450d85471d41216602691d490af01040238ea720ea118483e48498eb2010c023873f245a244c464877d21a214dc28884df09ba20ee2d58a069063129c99e458b9062189c3e38041008e4ba42c588330b6a20d45078a6524da18bc53048358c4e18e43158a1524da424a419ca2f0c72289a2c5c58b103920c6313808100860104023808506ba29a4974950714fa49b42b285ab0a1a162c51848298102010c0238085105120be7968315208920a6286931b0a251fce26f8043008e1d443f9481d8102010c02380852b7a1432409c5f522f91fce2c685128fbf010c0238e508f83127c4d6405b810201fc041808500b5) (q (ReplayFast.packedGroup 6 0xe4412690a71baa409c744894d122901d61d19558803b1a5caa5401b8036007c1d389b28037007c4d980750fba264c3eb89a901020074042944f131615940a085390c76006c02d807f01b2007c4d980750fae26a402289a7010602144d0865f0c5e41a477b81bf1ef101d603a801f1aa226ca03ac01f0ee226ca022c01f05460a9407087e700ea19f4020804511ee038400f954324de2a744af89db0e8e0a7a151c01f0546550c54b42a3803e0a94aa18041008a23dc070801f153a257c1c883ab073e29c40f78ff70082011447b801f12be07bc02d8981049a038454e83910f3e01fc00d830d01b2280c76c82a308b10eae020804511ee007c4af874313b60a7e17a801f00b6260412680e1153a0e44352879f008201140238a7103de3fe473f830d1406116423287bb2b2e245414f8928861b038400f8a9d008a23ac2d1844314b23ff42be8a36854b550c4d940e1a05e03820bdc7490755038600f8a71216a1f8454b87410fc62a3c31c869500b6260435c8083010a1984021849f136605ec4af94ff058a0efc36f88f1117e1824070882e82f7016c03f80450106099416381ef05e23fa200fc01f2bb6007c152817b2166255a0bdc4ab02f6127c2668535003e0a9418682c703de31843f085768a6b269c1638934899b05ec00f849f054a01fc02d808305e2010402284cd135224d43f084f39fd61ebc74744cd80fe05ec02d808305e20a9400f8043008a13344ab87e11fd63c9c18a902c899b12ac0bd801f093e0a94186807f00b6020c1788043008a07bc7f58f131fca0c447f183b509e50c3603f805b01060bc40228a65129e29a44cd82c70fc23fac2a2902c854b007c152830d0d62265a186c30d054a020c0bd84ab00b601fc02282f1073e13cc152801f09561afc24f8759010605ec04287790cc20c3403f805b05e2133429a926f0d12266c4a78545205640b43f287f3137a28fc41985a9141d1516021804104de0c547354535808201143a086950c723fa49978e8d20560c3c32344cd80fe05ec02d808305e2127c255804514ca269c4a9839f03de13ca186c2a5010605ec04287790cc2127c2558041008a011c16294ff061a29944d38953073e07bc1ce886d04da3a02186c2c529fe0a94041817b010a1de4330849f09560b1c4a78935073e0e7431c87410eb2011402394d310da0c3c80142a5810605ec04287790cc21d6424f84ab0086011418682a5058a0b1ca7f894f127624d43a08639073214d482e830f06223c72186c759003e05ec25589cf134e14d41c595db12a50a9600f849f2bb605ec255805b00fe020c17882a5129e58a449d42a5810605ec04287790cc212ac15289cb13360e64ab642a5808a18e49878fe9073207bc4c2401f893e007c4d685850b1605ec54584ab0d7e1f1c3d0805b00fe010c0228083054a2a543ac8743099a2564178824d0d3636747f58f130fda3f942c8830d11e223bc2c488f911c215ac51944cd803e0a9454a858502f62a2c33984aa854b162c0218045054a13342a28f1e854b12ac03f817b00b6020c2cb82f10c7a007c5458a6d0d2a161435f876b115e2754128853511fa1d7c4398a810d960a9231ec01f0c951336188854506ca13322cbc5850b16010c0228f131fca0c441b28fe28b0b007c0bd8a8b0b0a12aa2c5c01f02f62a2c255858b0b0b0b142c2458b8f36007c0218045234a007c255858b12b2165c128863c8b2f007c0bd8a8b0f36162c4ac8a6d0d2a165c02180470f8223b448486031e760c5482c47c18b2e12ac35f801f06ca22bc4ea839922c60c3c266458b803e162a3cdc597003e010454a879b1d1e53fc4ac87af84de40b23cdc01f02f62a2c255805b00fe020c33982f08b2f007c0bd8a8b0956016c03f80830b2e0b141788545152a19ce536801f261e192e1cc863d915e27522cfc6b30905165e00f817b151612ac2cb8585858e16122cbc01f0956151454a87590b22270447645918b22007c0bd8a8b09561afc44786de8b23007c0bd8a8b0d361616a7f89588a8b007c3f48a55003e010c023889122d112f6231903282f7151400f817b093e26b425e80450b0a29b43f390548b0b151400f849f135a12f42c2858b83de29b22c2c01f0a8a12ac0bd849f135a2a543ac853513aa01141cf839d1fed05ee00f854502f612f4255826904da1f0400f8041008a0e2c4ea839f073a3a022a2c17b097a01043f185450b0a09ac74b4585897a05ec3f185778a8a01147ff4545808201148e844cd808601147fa83151e5d05eead2801f0f82007c0bd81d719cd05ee00f84bd099a0e2c4ea80430082064c0bd85b91465133600f95a5099a29b229ac2f52541133600f95a5093e26b425584bd049a1afc3d086a103de46fc29a884b117e133484f44f3873a3f9a266c43b008201140238fff1fca39fc37d86f108b6120c4ff44bd803e5694020804511ee2562255c49f00b612ac4bc801f2b4a25f2255c05b12c6007c4be8971095607bc25e44ab91ea1b5400f805b12fa01fc0218041008a011c04284ab0b42259c2668e691e2e3c7c23084651e323c6c2ec84d4899b016c3f9896d12e21d24021804706224c744bd88910b2e25a42d4896e8957016c00f84ab12f912f6aed89308957016c0208045008e168473f8ff912ce11942d28ffc81c30c3c070445d871a00da14bc041008a095c9ab40378732) (ReplayFast.packedGroup 6 0x15ec2848a4284e7097453f82730b4227d21a5c8cb213d09ce139899f007200fc21e834b08d6226445f8a5f007a00fc3a4860c86971a7c52f427394be097453f834b13ea10f42208bcf007200f401f869f08d6226444f889d2bb61aa445f884f12a229dc305824f10121b5c139444184ba29fcaed89510882267c12e8a7f007200fc46a85a10d2627d452f843d08d6233484f444184ba29fc22085a50ce20ed4a44444184ba42d453f425d807200fc267825d13ea1a8c22089431451110612e87b113e90976267825d12a21a9452f8757117e244c4a4425d807e00f44a6825d14ee15e42204757807a00fc3a2860c899f212c3ab8a2904ba29dc362892b0af215fc2be89f514861aac94a915512a20fb41c78391179e267c33887eb099d1d5e12e8a770892212c2bc90c30eae290c4a8858113ea12ec903484b807e00f44a6475792560e3c5e7858f117109763ab89f504ba28a43d8c03d007e430c5218a5f0b024e4a3abc6d50f622f3c3ab91cd14511ec601f80030f5a245c48a893f1f8a1ec44b9924d12a20e441d0899e8f631ec445789508f63245c48a893f1f8a564434b8897109622fc3d84917922e24fe3a28a5e922f374434b803f007a245a44bc039007a566212ec6d50eae2f3c34b8039007a00fc2bf843d08d6225c44f889b116e213c48a91b10e1a1d1c2b6899f02de0be4a6b838712a2092c12e8273058e25ca3d8c03d007e1ec448bc60d14bd1d5e49f89410eae245c4a4493f807a00fc49f89f50afe25369c98a5e928329dc34b8039007a423c4b9894112a2093c13b884d122a25268d58a5e928329dc34b8039007e25044fa89438afe10f43dc912508d5250601f8003249a1ea42dc8a84927f00f401f838f12a24a5452f8a430afa4e4a49dc0e70446462cae24239a79e0c5441c881f0911006e00d82388243006c090493580362742498c01b27c124a600d919a924f006cb1f47bd80361ef2492c01b28d9246600d928483ef006c0fb46258036189247cc01b2b25133e00d84ce91ef006ca8548f58036536a479c01b2ac523b600d91c691d7006c86444ed803613b2470c01b22fd234600d91609177006c5b548b98036421a056c01b015922a600d9314914f006c90748a3803649e2274c01b09d1223e00d91d290fb006c8e240af803602ba43ac01b2219158600d856090db006c479485b8036246242bc01b2279138600d84e09093006c893483580364362419c01b21b520be00d90d2806b006c01a40938036024a25ec465097920a62308e74904f09b4882481d84da09a473047fb84da09a474147f39d2e09ac7ff47c9803610cc3e447e1a33e06fc0d68f5a86eb01441ba46b18e8a1ac206ac6a101a9126e21a849a893b093c24e47df84424ab23e7c73f267d19961c586648913051424447c182124eca3d7c41128b90ace07a82b2801309bc004479b844251ba3c0c7dd23851d2e3b8962e89cf139cac541338eaa04ca17ec75505f90c8e3aa83228e0f1d548f846b18f3e2342086c7a3021919ce3a491ac8ccb1d2442d465f8e8e530a325c75920b9191e6e192e68c7b00fca13459f803610dc122917480871184a56880f016e001c009804286eb03b41ba45978b2e3f1c0e28ed48b2f06c40d78ee886ef1fe443782f52616199c1bb459180a6016424c458b8e961f122c4c7732a2d0abe26e854b055d161602c80550ed2152c26e85308aef041c0a292f48ad739ec7ea84611f9915160aa81530f0114d673884631edd12ae17b84aa899b09b4ae2437180360dc2265c01b289912ae3bb8706893f3a44753877b1d4511660a7831306a5115e114829928dd110e1e9841107c50eae01c80dd0fe90d9e1b3929887471dac3cc431b89ba1da47214317868649641a3430d8eb21d7c63742af8e9a143a152c4331c050a8e13792b8853f1d7429c933a852f1da43a689b881c30e2c12782f503de1d243508915122624346e8884d10ba42fc84f82712c4e0c5c18d837d083a08bc0a78826810b060c0898d2526a6029493b90ad02f9020e43a87570ff6245c2b686650f710206143828d03c207fa03fc01b01262dac122879480b7006c08180ad16d61e52023c347055e0d22022c01b00aa465a021c03f08c210648f9401b893e006a020c6750d0a0a3a00fc7472b21006e00d804501c2007c6208a9d151e0a5c4ed947b003e310400d8045151e016c4c0804112be0b1c14b89db04a2038454e838d122a21348df8a708083010416294fe8083007c620829713b6006c0228a8f003e038454e8697071a0a8c52c804701c2007c54e87470086010426587ba808f007c1518a59053e280c02d898104a2245446e80e1003e2a7434b879f00b6260435c808100fe01040238083010a1b8436f8baf214a18e422b8453152e1fa474e429f8082011c25c829e8547038400f8a9d0d2e016c4c086b90082011c985891511ba1b8425184a714060a7e21f859e852f007c0228c41151e038454e869700361d1c02d89810d720a8c14f8a59054a257c14b8a032366129ca4642a581c2007c54e805b1302534453842a3803e016c4c082c5058e53fc4af429f81c2007c6208a9d00b6260400d808100fe01040238083010a0a7c50184b9052e12044af8579072209343e794cf175d0a7e62088af003e011454780e1153a1a5c3cf805b13021ae400d807f0082011c04182f112be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285e50b835c82fb00ac017817c943703b450d4a3fa86205f251bcde71bca1cea519c41907c528c674f96411de528be9e980b5012e3baa4b9c05312e528b6a1880cc9457205c95349b9936e26e40d681a91d5d28a62b48582944f3e0c76a81b31eb5288e77981a71eed287602980f10125286e06f8ef293eb27d47884a178c5e320250ac369247527c621689f083ab3b1c0e08f5083a307440ea8092942310dc2b24a0f8d2e1cfca7549f181fa27c2505d5bf09a912c68d587450961281e0a48f00940708bc4ffc14f25ee0d624fdc059084a024a4b7c26b12dd27e67be81a71df90db61b687ec93eb3c040d38eac93e350c486242d380a20b4a0b0c14d02c127be21193c293d3519c0a04007a2ee001c05a49e381fa13524efd2d926ca10cc28849dd829e58f24edc6ab2bd5275604c83d325c1120e33b868709050976308825c93a309fca4d49cf939e27441188223202927464e7900f044e40824e7c225046608bc80849cba02e088c81149c786220c547f749c182be2492476c2ff11d926f631c9106893b0bd41c5849d2b0219ca4ddcecb1efe06cc7aa49b99e923e040d38ec2936f26dc0dc81a3036a3ac24dbc6810342067c75c49b3834a1e1e4d981bb0f0d26ce75f81c11e89005e8c6800f002e4b8240ec81d1dbe398c1378ed6935b580405a49ab829e20123f9c7f313563a9422f8e9c9357118423190728fe741c474f846520f5010e20c804289e713cc8e887f28d53094435449a987d600d24d3c42d09a92696317934293431d542fe87752645267e0b381010995136e12784da81c324546e880e124d5266e26e85490a2124d602989348a171c9439c850a932f00a406c4993829e0c4caa8498f884605542e38528931700ec9d54987a92e4c9a40ac8951029261697f934693031e7caaa497d811a5632234c89b08d125ee7e584651cf125ce07a809289eb25944b984f51889259e02b823b01251fee3fd896692f303d41e54977898a12fc0494975970616d45be49738b7254ea4b8c26f12df180c227496d8116024417849698ed257c24b3cffb04d63a5240ec81d1db209ac73249658b6616c42d68c3a92c717242e3907892bf4d7410182df057513962728bce8c93180c20e864892b30e5c58e495784c24a724a9c593287525460b795b8929f3fdc82083131e6118ee3f4925e889f113c573863b0b722c12227d0c315e618ec2d98b04889b11342278034929b151c8a342fb85f607f231dd2490c761f74579463b874e253c92487db0faa2c0c3eb8b01129a2bfc29c93450c762bf24a6d2490faa2c0c2bc857d129a42ac573494fa89e2b724a6c57d09be2b9a495c22f230d1eee2a395ca8dc71cec28583dd00051ac634c84a70dc51aa635c912e8cd31694937867d2115023e047922089df1aa427786b10b1e16948dd84d70b4615e4495866918162f5c3519257171a1d1c1c682f50f76244c4098c6a92871ad45d44941a4ae2de2334c5b70cd124ae33485990b4a1ac464e858f0b5231fa43bc699094e5742354c72b0e721aa41cf88768e13106c1f144ef89de19a626e86b10b32163c61d85ad188913be35885990b1e1d74277835d0b5231f2277c6b10b3216942c784ef18fe16a464e44ef8d6216642c784ef09eb16dc63244ef89ea1ac427787230b46163c2bc92450e121f9c2d48c0b18f21a8c8d990f9094e24543138c6b1ba2226c46e95e524d619a437181e915e202c4162828689eb1ac426e84f50e7216642c7892b0b5a30ec5c6875d216e31f2495cb99188a1d744a746b18d62254492b84dd0b1e24ac2d78b7a927f2ad41c78b648d63254449f858f09ba1ac42d585af186d1ac64a8858f09ba1ac42d78c308d6325444a0857924221ac42d7891511ba1a7427784dd0e46168c2c7892b12862fc2495c5ab12a11ac64a089510b1e13bc26e84d70d621d844a685ab18691ac62bc9211121a42342d586b105ea16bc4958bbe92a3495c4a0858f09ba1ce42d185990af225444a985b51705254e3b087470b6a30048d4890d211a42fcabd8b4112a648245e549538ec20e341cd8e9892a316e4617494fa16e0d724a0c58f0b4a13742cc8940929b1f9c9224943894e570431390f8927f163c2d28599127e13744a0c943128125263158c68928716bc2da8c62928330e42d58c42927f163c2d291bb09ba1ce426b85a30b3216e42dd92570e7e1d645bd8c2f17e248b4489890d1192423485f892b177e269417a838d1d322ce492e839529be30ca495d57b24ee2ce248cd5a90a1d19c633883b521d5245e084945a91f3041c9d948cd8d322374a7d88e486ef0e341bb44e589ca1a42238c23108e10de638c837891971dc4b0a489f883e22760ab9400913310f48d8857f21fd225e1a48323046a543a425c0a101991bb621a84d488171dd43659517226a102c936821904761a4439884e90896482c250843501ee024c0548dfb0dd91a4693691350476086420587750d96545c48c852b0d2204fc0af8857126a1282404c2c729e91e8e3d1955e8f63032ca8092068eaf49cc354c8a724dd1a7e4c8838d138d1a4e0e981cf0f79182e34d8896899f03ec178446b8fd20d943b5960a84e71e441e7425d84ba29fc139902f150909ce12e8a7f04e628a42c9957514ee00fc52f90b114f64c64462908d125623e45e7844187361862139c27304ba29fc3a885a113ea) (ReplayFast.packedGroup 6 0x355639087290f31209e11788269aa3039c11784cc901b026404d8e66899b09b440684cc906b20d49614d4981de08bc4854d478862259a6a2c2e32955350e2e28fd69a7b06dc0de8f568de7274413f802b29791bae37586f29a7706840cf8eb69a7350ec27a4d35a44a13d2095c22f02551c1e31c87069a5b0e6cab64d2b878a1bc41e44d23878a348c1e54be18ed651f25cbcb9717c20e448c94b97972e2d9c1c78ab697c32be41c58be085e71d1c17a82f2988f552c5e7427984f2311a680c23328652b3e5678ef48e671c9c3998346991f276c2578c8e8de71bcc1748d0095cf130426390e2959f3bc42e88ed2857f1b4c15f4a57959e295c8c849a98d662b9c8a1848704b209544d44965a3b22592693c17d03fd022e04595dc9a470d943f64cd38e3a51fa668ccd319a134662d087ec93df055c4f7409f81fa027a689c9e30339336e0c2850c87b710b421383da93a71a9466d46f58dea274a688c36306c2024a683c41328012ac61c6838f15611bb6b2286ec9a0b50149864cff99fe3412324c1e1172908b611686489a0b3f6c2e3907e921f1eac4874d0181fa212a67fc5bf0b863f6267dce332b050f9e00183e70c7a36aa669c39b19a533e6189826b156133de675961a99bb000c232845f19b933d600183dd01962ba2640cc8117712e6e7b98f7d0c223d7a055c17d29ee044c0554b3597362cc42be8b3499e31a946784cf3886e10cc3804cf1849e0bca677c6c5094133ae21b84330e092e962178ba499d3000c20e84111c7d197e1cb865e8433086401a4ce7a0ee4c1c80d4cdf8d8a584a647c6ab2a712d4e6478b5299b71a742274cd3873a2c9a668cbe9072e2d6a667d36714c52f7e21f82b517bd2c660298b18999315242a69430939327242e085c31fad327e64f8f52837f06ec76641b98386071475e41b3836606fc0da81b91d7906fe76281bf1e9506ce7748f6d03663e3a538c0f7169926ce44583f68f0f26cc3c381ab14e133166628d55037633ca662c1a5035e33ba479d56111e532866508d55037a3622647cc9d17c22e5c9b08c8e98673ce478181b51e0130666198c1899771cfc889404381d2010a65acec91eb126ce0b789b289631a7425848098d36202222cc22b08b111161b084449957088495449878482261a498c22129650a962ef82a489cf014c4984447888e139a02dc43300b5246e2a3945888e303bc23844b58e8e12d23b9c6b5123518963b98624994f40c40de8f86994736640d28d74994306940d88d64993f06ac0d78eba99173e840a78f06939f1cfc7e24231939e08c260ece6f04d63d32463c4210c891826463860895732ae460e497ba22e4474484456b92f615aa553c6750cfa0aea4bdcaa712f528ae5158fb297770e441c58bba988f08f462347899e663cac1878f1a8ae71e243f6444d889a15ca640cbcb0afe2f82637c1012821311e17d82029847308c5d3c1a5174d308e7c181b71eb530766118c1c987b06145134c33835e06ac75e4c3181ca02da617c5990bd930667ad81c11da92dae2198b6a975f039c0749038975708ac1128fe083ab07540d58eb2974f06ac7a54ba588661202552cbcf15762a94a648b0a954f118c22f8e7694cb299455349f993f23f725cfc0df01ca399a5cdc5810af62d1a599cb53168215fc5994a2394463f5a4d6cef31d3e025c4d64b7d828a053c7b14a6594ca3c8c1878f129537538454d4a358d660a32500c9ed140215ec51a4a578af62bba4f6c9ed14ae15fc512407f81f601fa5bbc07d00f215925a8cb511e4d2dae047856496a33d0c36d8f3e969b10cc26a4a27944e2d3476281a71e952d360d0819f1d792c6607a807e935b3ddc79f89ad1d3d19463288092819b1ad45e7409f813e0332584cb050322120a582c6770d0e11fa574c6770d0e121a17dc2fb21bd0c865748fbe85f70bec190411d8e6e1cd408e4a65954e0c541888fe2846329941188fe3045a4082581c09125bd26ae7e48d8113563452580c24512e52bfe21f94d895fb054c87a428f8cee1a2414744eb89be13ac8e695b095ef19dc344828c95e750ac23292f495d33e8c36d8fba95cf19ec9154add8cea559255cc6390c5e306251fc1e10401008e0118a3e954f3f9480f83131e492a7e3b8921b062d0a165bb8b710afa2dca13ec28504f92a76588838d15912a5e18889dc952b00d427083da8e9f1d3c7828f09061e3c2a547c22b13b92a3634b933d15092a2e54582c7089e18e455e4a8b962e18e458c4a858e8e3f12533c1ff03c6299a540c639161129961188a6494d311945344a7f9f4a070c7a84a7d809a58424dcc003050e33446eb8de312e2367a340d3c913721a0237cc7250df129ee2e18e4694f319f4b1643178ee20c5a08ec11d109129de0da8f7e94e306bc7574a6181da10848c349b7807e03b453046818d0226dc75f81bf1e89296652c8f0c825703ac0954a6f86262772534d4ad14d229b2118c231045208bc4e78ff294db00fc401880f08ca50a400991f294d3203c9784a65939e2992055c0ab0069299e300873a939f0cac4e74a65845608cc7f44a618832461a52fc269089d296678386db1e1d28ae7d086db1f6927fe18889fe87cf00f4301841d07cd0eae51583aa94ab015c11b80928e9f1d3c18883131f311f863f08ee91f8e069c7b64a4981d203747794a4380764ea24f7c23313dd)) (q (ReplayFast.packedGroup 6 0x2bdc09780c1109108b600b809f0f161e3c2fe85ff0a96582433b82730b161fa43bc8689051208b437689b919ba25bc27388a72321139e13983d922b210362068634845b1e34001803f1b26396c6fa93911c7a36c40a98051045909ce00b809f09fa1e3c39b90df04e610cc30084e704022bdc3f393b68ba7000c01f8005034654ac8828d1a89cf000c1ee8017013e1e2c3c7873709fa437c11885fd0bfe2244b0482730fd21f9c00b878f27721e2c67484330ef2000c01f941114e2278c06d8d031b4e2bf40d18a431a3909ce00b84fd002e027c3c5800307ba4ebc3c6878f007e1cdc2fe86010bfe437c11888912c1209cc10081ff124608d41328af712aa030401a8105135654ac0d18d1b1a5e4fa4694435f82822a6a139c00307ba005c04f878b0f1e1cdc86f8231275e19dc3c687790d124ee41448635252e064c6d389b909ce068c9c18a431b5634bc36d8d28813f005c394867f0cee1c8404f82730dfe1e549d2855906be10cc4f180ae813f19dc00b867f06be10cc13986ff0ba6344c2e980170e521c84139879502d619dc1af86870d1215440cb819d013e0a2416a823f1269174e13980170e521c843ca835f086619dc33f86ff0d12174c4f187cc914f09a41368ccc86bf09cc39487210f2a19dc344835f0f9b0a346b980ae86bf09cc39487210f2a0d7c33b868905121bb694b863484e709cc00b45598ab2005a316c4330ba6591c2d184d4834705340a98d1c824f1de439487350e6e1c8451b8d311bf2592c50140af8d1219dc145800307ba35d200bc72f0dc6072c0c3872f0dc60d946aa80170bfa02bc53985a30dd902be1b28d550e421ca43cb862d024e10ac0578daf1b3a000c6dc81a31b1e354c4ea8d8c83474f7c0d183b927c902be31686890e6e0e1c1b28d550e421ca43cb80170c0202bc527832321660ee45cb8d851ac2068c6ff40af86ca072c31681911aaa1c8439487970dee4d8c9e3812d015e59a439b83b9253118b66dc86890e6e0e1c1b287cd1aaa19dc300878d129618b46d7828d1b3a293c1918653127a363c6c088df1aee0c646be8937114d24f66dc8003007e4f7c6d0809904de02d4407858f100625140b8893c92970d943c68db903961f346aa801700060f7434487370cee18045848191051a293c19186531b22252c4f589950caa25ac1878cec9b8335dc9388319089d36ee02a80531535369e1478da7000536be0c881ca9b4336bc2e88dac92df000c66b8da512de385a6cfc0051afa039c6654d9da7ce332a6b9c60125351e360028d8f01de35f200bc7290e421e343f480170e5219dc2fe87210f26459c008905123d1005e3948721002e1e363f48796802f005c6b981870f1935ce6b9859903313646001803f0ffe461c8bb8d8f1aa651946654d73802e06443c6c7e90be1005e6c885bd1ae61e3400b4d739ae636463f491c09ae71e342f881890ef216f43c680031ae6395a329cd9d0ca608a46d047cd9b3e1f346c84d0380a2012c6814db98006106420d8e44802f000c72b841b0ef2000c72b8e4f1a62005c6724dab800600fc400886906b2374c32a91049b530904a244da79aee361466589711b29367e0ab81551b0136763298dd29b3701f403b84d49b17439c98983430eea54da509c611142536261ad931294830d74520862b148935d6952964d089d34fe33f86771aea1bfa649c07d00f6324a69bcd3f1b02052469b4d3f828e054c69f4d75a1461c0a6acd43f25a64b8a287c14902a63d6a270c4e10a1d272e6ac89ca99df0d0c9ac821c94ef33bc6ba8a771ea9361e7a381a71d8135d60d481a31e8d33be7dc8f65033e3e2a08ac15b022905b62a6816c979b08bc1148fec95db1ddc1a44a87850e53bc1464115828200bc08a933692d325a414b831b08560112169c22705a5281e5be8a0694b300ec01f8f3a93372e7c6a18e7c90ab1374213842d0a561c744cd44398a920ffc21c484395da0b1c5a2471f90862152153c6bf054d101e3b4854b080d185e30b8a868a23118405c40a18396144438f80a08d431a847de4a2b9f263e741108f9486430c84515831114b1150e3bd85428c9f3ea43bd8faa8aab193ca79440b8bfa102a2a9c5550aa6024a328cac1156e16ac55a464f8c9e19424e3c9c71e2a0c3c7944b7f848207ea4dec41f0a511a862e385c51f750206359808084ef07bc35082768c131a54304498180a6016467748138e7e1d1c5bf44078e9a1e6210cc7752a42508420382188efb1d342709272893b26f431c8395093909d634d82c7049a09d2385c63917990e661288399254519be385866e8e2b1cfc3be466f8e2a1c4438b866f0ad90c2e46487430d2a18e4185881286f717d44c0437986f20dea2c6c7510b1a48126b6c63924d535ae830851b1ed119be3d2866e8dc71ca43714a0f8c5e283a4d0c7ab09be26824c0c747130111fe6b4847e911f157c2ae888e8757012c1d542d58cfe0b542504d698cf61a0c37e472d8eaa437c3968794952b215c54a4d6786ba285c9c34d659efe06dc7aa4d639a7a3e040e18f449abb025c6c34d5b807648643e04d59844a08bc8094d43973e037476a48a7807208bc1368d4287131d3493982ff0711120e00183dd09050e2645383888dc71c8439b87350dc5355e11f81fa92c7258c6ab4d4984a64d7a6a1c0ef1a92129c882496392c6350a6abc9631fb1) (ReplayFast.packedGroup 6 0x361468a8d81272a0c445c885ad22d50a2600b8c410fd908b600186c9018e1cdc86f82310ca615e439483872772062414487e32a820f1405f8395045a1bd420e80c885134ee4344867705121cdc86f801700060f749ed81371bc6385c6d985e304d224da063c6530b321ca433f86770312169c09691cb047e428406080c7023a072c0228cf306d9169e364867f0cee169c38080fd039610cc68845a78d1219dc14486530cfe1a1c2d393b708ee109c94b84a08b4f194c344867705121ca42cc80170cfe0ed43e987ed0b4e1bb21b6c36d076a1f4a364c6530b32005c2fe87210cae033c49487950f4e1cdc30086890cee0a3452795e7002e17f432b87290d9215643e5cb970f7f55043e64795802e17f43ca82410cba10dc0e547958d1219dc14480170ca6033c2d186ec8deb068c2d981268d93005c2fe942508564e9a062c0170189194e2cc867f0e6a19dc39086530d921bfc090812d13be2bda364c017081b17f420686568ca31a2433b828b0cfe1ca43e5964b2c9a1942329c67f0cee1c0c31ec01719f6393c2e48d968c5b00a4a4d45e39c2e36546fb8db31a5e35c400281a30456356a090ce5f002e000c1ee87370bfa4a94af381211739176e00b90af0395162e08184331175139e00b85fd089e541c5408b0689071a2433b828d000600fc1ee89b90ca625bc453844f220a0144b0e440da1461bd21c3c6890cee0a2400183dd1b810d9e0a78d5a825b1cdc300812d04010c8e00b85fd0cae34fc33f86770dea1c0a0b3c1a51ac104b66b990de824f000c01f8005230d016e241801700060f742fe8ced00fe385c55c8c1a802f000c1ee8677002e016c03e8077081a049c1b385e3025a0c8c0b34367824e103402d801700060f7434386772bde04b42f08323090e0d9c0bf9159070e126e4f68a01230a16044f2438786460d9c09c93c700b6248c20686890e6e005c0bf83870d92049c33b95ef1c2633846d889cd04de256a1b3c12707b10c8e00b81270477062c1ec412da2e2016a093c40d00b6049c3c793dc824f016c9ee8017031e049c20689d7077a19dc02d807b0d12180414681fd0259049e33b87210f7e10343448737002e060c1c3863d00b61b240c78483031a000c1ee88df21be578c9e393b9131226c449c838f19d902be3f38d9a80b708ec02d8323002e02bc08084330bc219dc00183dd024e062c0b3c7e71415049e19183d880b70c8c0b38017047605a405781010866024c2f086770b16000c1ee87290e42016c3ca93050482282c0c581268647005c05787290e4208ec0b483230786016a191c167002e0634300873721be063c9e38201125208ec05785db06461e2c4dc896f127a4d242d38c6e8647059c00b823b02d202bc39486770e421efc3ca93050c5908ee0b38017015e1ca439b87210f2e355424d823b07760d9a0b3c017015e04040b3843306e1059e00b8167015e040426583c1238102be00b87290e421034057859f128a103400b80af0aba21b2057c3231296249c20680af09ce1f5c4b5497183fa2854100496b8a9613d2273c00307ba2c1433b858b002e1a24273828907b2062c72e8cdd09e64642057c94b081a1e443c7801707b24e940c580ae929724a400b840d0e521c8431e859f11be25161e1879491bf0ef400b463d802e063c0c685d70d121cdc33b8601051a18f486f82010ab2237c859893d972e1f5c3e648df802e06340c7863d0c021a2433b828d0e6e437c10081268c7b1a2433b828d0f1e1e446b9812c8c6b1cd4390800307ba580a2acc73721be4f1c241800307ba375c6908da519ae33b467c8dea881b1c8400b800307ba1cd4b01432383ae005a04fc6890cee0a2c42f844e803737846e5829b1a11005e00d93dd002d01fe0018da50c06385a00bc559002e0c8c03f809f00060f7420682a5200204bc424440d8646103431a8559033118d604f855900060f745828323002e05942ae88750dd9156600b84fd0647005c03f801b013e000c1ee8323054a1564574819719b24e122acc07f013e005c19185a305490c8e00b800307ba19fc34385fd0bfe2244b04849680ff027c394872100361e540089171002e157c04f87290e42006c3ca8017086e216ca73401b813e005c39487210f1e05ac3c8824306464e9403f84330206006c02d892506bf000c1ee85fd254a333a03fc559002e1e443c7835f00fe365c33f86770dfa397c7278e5d0b9e293203fc01702d61ca43c78721013e1e44191855d274a01fc147435f8646005c3c78791274a0644147c28f02590c8e04f801702d61e3c00183dd0e5219fc34385fd0bfe1c84448855d2c122c64250412d8006386c72f8ce512e236d2090ce1b1a620c546da409f8e6e027c31a835f0242437c191800307ba180467a9001025a07f403d88488243027c31a8601128a18d400183dd013e237c00b835f127a1e2c11884512002048469b8069000617f42ff854b0c7a582471f938307cd251667a8200927b0f3c1afc01702d6027c00183dd0c6a2ba446f81850a9604bc059835e91bf18d41ec47cd8b6602fa31ac5a3013d139e394867f0cee17f439087031b521e52116c5fd135e267489c89a2813f08b400b855d0a96027c3f487e70bfa17fc00b96090cfe1a1c98142738d1219dc144800307ba384c6f08e5b1b62452c52f422d84e60f6409c827307b2180411682011246))) (q (q (ReplayFast.packedGroup 6 0x69c685401b802e324c02c8ce900aa01a402b8049000e000c01f8d4b1b9638f472d8147044e0f4c30889b30fe90016003800307ba00148008849025e0f62002c0070c02001431383d9027201fc00d861b1b4d006e00d85c300fe011c00d8005000e0f6409c89270c4e24a49e3802280ff001c023801b000a0f6430085ff025e00d409c89270c4e19dc39080c10f8a24a40118a5700fe0a145dd85c31b0901fe00b85fd0b0215ec63d894918e1008e30082010e42001c33b87c5172e01fca1140058036004400380030c0217fc1ec80231b2a00140978035012a02246718465016e203c8bb8883105a027c2e180050399027e001806f028e0f846a683d3271238fa044c8b3016635c40d08d0a8047005c2068011000e0f640b2801b008e005c00186890cee17f430085ff004636546c790af018a10dc06789670832117c3c69425043e09046bc8d811aee013c493812f006a02540448ccb17ce0a2c53692b906a22b52044c047000e19dc39080c10f8a0c648c84023800e0f6400183dd0c0217fc0028023275e392c22f85cf025e04e401a808919c650d445084ac8113001c33b872101821f1408e8e168047001c1ec8165002e17f48578657018a10dc0678967284a087c120812f0272008c66e80890b9e29ea044c6890cee0a2c00b800306ba27ac6068ad116e619541a881ef136e36b2011c6010bfe00d400389270cfe19dc38186890e4202cc06087c512520af43ed80230b9e295c6ee8dad04d2382a011c0bf0e42001c33b87c5000617f45cb942319022ccc5a98da50c0a00da00dc011008e001c00b800307ba364c1ec801b08a22c145748ded116635bc011819f1a95008e28b800700064e24a078e3c8037001c00883d902ca006c30085ff0046027c044812f027200d413980c10401027e00382a51cb902260038ce10046000c00883d902ca006c72d841d1b260014023803f1bc2027c9d28df502a604840448235169a372c36a804f104e384a090c00707b219dc30085ff03fe07f409888a8813f001c00183dd2296027a08ec929172d006e0038d93000a005c00183dd0bfa42bc32b80c5086e033c36a942512ce087c1208df502a604744ed801a823b001c0018411083238f4723848f2712327a00dc0071b96013c6f08003007e44148ef826510be4a5c00d40cf802e14f2023c0470cfe01643438053094103268d080171926016402b8055000e17f472d8dcb1c7a058c50940c7802e17f44fe89f70c5627ca023c0cf018e0044064811d0bbe19dc33f86ff0b1610cc42d87290e6e17f4300815f008d0476003800307ba19dc8aa85df0d0e1cd400380030bfe1c842a395b5023a1194672832505a9047600b80292b05033e06380170bfa195c33b80110bbe42bc82840c98022031c2ef8008818f00442fe85ff274e151cb044029802e17f455c8c1b2a0e3082011c0070022364c9d393890356352a008c72f000e1b8a004ce5d000f001c004801107824f72008c007001200442eb801700fa0634649805900ae19fc33b85a30052527437f83bd2bc60d7a008c6350013001c2cc801719260164674805500d201e403b807b00fa1a2439b86770c0200242d1858f002200a46cd82a50daa031c0c48023051a425c0fe83b51a6e120a063cdbb000d00a68b88006802301540298d971a9e069c6864009800e015402981cb030e2a6a003c5a50e52001c0c680290b32005c33f80cf09fa00240088017018e03241218ae6818f005c0638cfa819f001c0c68191023a04e49e340098df60022064d37b018e0d72014c5a5000e063401480070b321a2439b86770c020a3449484fd019e25c43448677051a1cdc3008387137225bc453844f01924a745cb40cf80521a2433b828d023a005c0678322823b001c0c389290b3213f409c939d172e059c6c240c980064f8c2e392ba80530644003c0c9000e00a409083bd07860472090c0c9000e005c00183dd0e6a1c8485796028193169400385990e521cd434487370cee1c84014828d019204b44dc95e712de229c090892903062e5c29983c1277216b455a41218cfe19dc37f812081931a2433b8029051a001c2cc80170e521cdc2fe86010cae293caf380c9019e0f042ac89290f95032639b86890cee00a41468601149e579c00b85fd0cae001c2cc87290e6a1c8469f81830a661942014c18f000f16940148599000e0324394867f032604dc11495e31b4e068c90e8da7002e000c1ee87ed1a8a0b8c37d82eb0a4e57549d087cd024d08a60038029077e04de064811d0192000c01f8d971a62397c6728005029a107414793bd1b7e0c2413292c12c6a06ac6e783331a9d0476af1828e8193005c33f8687002258dc70740c79b2e171c72b4029800e062406380c901f6072c2d19297293600a41768cc929d22a6a064c6012516176c39b95e7002e04749dc81370192365208ec60125160efc09040c7800e0ba42cc87210e6a428400389df002e1ca433f863d001348743f64007800600fc34486770d92031c1468d9f025a0e1c4dc896f114e113c004841d05ae139c30186d5199a345c16c814d10a6001c9c04009914e36cc6978ce3251208a4004814d256a262a063c6c90ca6166400b87290e6a1cdc39785fd0e42031c86f8231045a04b4533832b04ca42840c480c10a66212408e81cb020a4e245818ce912aa145c14486d50ba6) (ReplayFast.packedGroup 6 0xccc06990ca8c6b0d3c18883c70c6a0d4a069d0130542034a328c28715ba352231dc6890c760cdc1e3463b8d12408c6f3817f021e056c351934721d2062c175818d06763a3c81d903d2026272c02786a71dc2194431d8baf091e13742954651883e105432890388d4f06ec7c3463b82ae379c536863a8d4b037401c919d28e51a8e1e3868982fe3e1c19881bd20611a1e0af854724e91a0e5bd85bb171919fe21a89668cf3060c81e467788c612b4a9381228cab4acca394653836e05fc7c34651891e40da241c48303563d8231ec03326e9120e0d781a503623b847c38483206118ee15290348907071c19884828c6b0cec4e54503a80a0cd419685030a4208b2297c247105d0af65248a31149228ba09ec13d0eee1534297425784ae0af225bc3ed0901095e3418635060a095c2d1920684af45141db91450206095c473823d019612dc04985a323f50c1e183817323c918d612b80cb253d186e2d188751351179e26185e68c2710dcaeb809282db04d40b646058ab6155c42d4603871a0e3c5514601a4ae2af22ffc5990bd517f689591ed10b5178e2f1893f07220e3456245e397aa2bbc1c58b8a84e31a9426694cd04e1176e3aa88ed24dd14b602a852c8baf47d447d45d3abae09040c582868b4f50149334561a426113a29ec6b5141d0866a908059043107e629e81f917fa1f940fc90b517f907e692b85a717f21a5c2b08bb516de07e45ff853d2a961e0459745a783f22ffc29e87d9249115860fc8bff264a14f22acc73f0eb254d20fcc5a717f21adc34b853d03ae07e42ac8bb50736002401b8acd165e0e94a97863b17ee2fec3af8cba8ab3556c2e941f983f22ed44578acd072215620fcc5a717f21adc34b853d073600241c68acd16de0bdc6c481f917ea15843f48bfb0eb21c1c30c456197ea0d6c3aa853d13c21b0416282e7261e2fec3b585610f2d169e2d385d38b722fc22d3d59f0a7916562cc85e88ab3495c5b7453d97e631042d98bfe8a671da43a6852789ba08b227bc5f50c7219e2273c35b1b15136e1df83bd0fc1133635287b489571dd4a10449b8b2a1eea249d0a71cb235b2245c4371ad257a2243c2e322920e9410d8aa689070f2416883ce87330e64611416782ce11be2dc85bb186911867e381ab1ed902de3928344808f02dc023440d90ae589401a43e78c4e18bcb1043d98d321a9c58743af84a2495438b87a2873347bc60c4297aa7e306204fc2970f3a091c04f400380061df21c4c00307110e1e001944286db000c375436b8006243a13cc00304f102ae00180aa86d3000c5ef435f8006511a13ec00304f90ca600189e8864f000c4c243258006212a191c0030ead0c6600184aa85e7000c95e42eb80060c9a16bc003075d0b5600189028587000ca4842bd8006446215ac003291d0a9600184f6851f000ca4a428d80060ad208dc00302350a2e00184928513000c245428580064d42139c00308dd08ee00192c88463000c85d40a9800602a2116c0030e7508a631795c084031a5cae041cb800627120e4c6a50d462b620dfc36906d625da0d1c545230d06861e983f6825b19f434286fc819f033c096416798f216dc6294163800647dca234137ac321162098c1b1226d04b662c85b718fd04ae1718b74823b1cfcac889131192245446e8697268a1f3c3b98cb124a2013c11184a90239049e21e86970f3e564444c922f122904963ad80c8824326945e7411d82ae26f2067c5b92b45032635a8612818f4b345e740c59aca06940d58f46808f011c6b181ab1e9102fe3ac877e816f06c46b140b3816606f40d881c51d7d02ce05981bf1f0102ce0d281af1d85027e4b4879c812b0e3417940898d7e0e6203fc5bd14ad01a639c88f280b710cc42a4049869e281a023c1a51a7900a60588d42804700e449d401b947e257a00bcb35166500460a9812a80131a9426d40078456264a002c22b122d000e39086770d0e000c1ee8007000a004402383d9001205fc0c587c522b2121c24d40118022001c4938017000a0024023800307ba1ca4343867707b204e40c593c71252121c3df80228023001c0088125003500460028011008e001c00183dd0cee0404219823b1415006e0038927002e0024023800500060f743008b0507b204e40c593c7125233748c88201050a2eec02d4017800a0044004800700060f640c5801708ca33741618ce4802f001c00183dd0d0e19dc0238017002200141ec818b090e24a439087c502724f1c49380cf048242bc004828523222eec4974009800a001c00880491cb600a436a800900d205fc0c5801b1add00a600380491cb6001400183dd0d0e19dc00480690316121c6708c6f005211847234069800e0f62024c005000e005c2fe8657215e10dc36a8de1284a0f646fa817f0316384c6b78d5119c1006e1e1800719c2384c6f082d701ce1332002c007002e000c1ee85fd0c02011c002807b00ae0164649801b1b264e546ca8a4514c6494c0fe90a11506160467a89f68037001402a8069002e324c02c8057009201ec023800700060f742fe860100fe290400d845115d233d419481fd03920f9a00dc01b000a01fc02980550006031c2328089198e069c6614089800e001400d804707b201e403b807b00fa28b40c290a122b2126a00dc005008e005c064801b0a2e2dda03fc005002e324c02a8d4d00a6)) (q (ReplayFast.packedGroup 6 0x1f743ed825e8043015c2058053004200942c880550bc207047bd4057804a166429b81d70bd5009662091d91476009455080dd0b2229742be80570b0a16a450f405794ba01e403e8a9900ae287c2b295fe80af01ec03e80570cc21974372858880af016402b862319ce2a2206ec025154247642c885a3140a29d43a28aa114ba28ec2be8a752422244c4648915113617d449680530042128c02c805700aa01ec03e843d08ce32342d483df01ba287c2c2913515322a2432e875b0c561dfc5cd810d203a05242c14025a3b228ec52e84130b4a009403d87c30ea625840fd89b514ea07bc80544138af6468c502440b80a6015460c440980b2015c54486cb24650f863f28aa087a7151c2964375889215bc0c195ba869b4b5c286800d0a550c763ac93390c310b4e7e381a51f1d0af63a1874124ae2e82151c0cb15fd097e02980590b221b3c6cd4239a8ae08b210bc21723b22e2210bc5b91762085c92442218b660d7210dc2050955085e8ec8b89042e47645c487dd0b5a0d7210bc5b91761080e2ad95f683ff0cfc0ff41fd9f6e06947c441c7845e08cc36f408ba26a49b40458966834345743da4029a282102a013c0e12615008e3bb915b04364214366821704be102431288f7027e0d32010cee500423b54011818100523b8c02a83b30365008e0108ed500b23bb402b8edd00aa3af4012807b00c2399c01c802702fe06347628efb101a042c0118eeb08220f4c23281a107c221fc44187ef101e076c05d92c51db5068673380211daa009c0c68efb00463bac232817f1d8a20340148ee300ae3b74184831f05463b6a011c0551d7a008476a802702fe3b1473380291dc6016477680571dba018429885011df2052c1de80d304da008a013ce6700ae3b7402a8ebd1d5a071c76d81a11246015475e80571dba3ab40e38edb00423b540148ee3004a009c03d807d0612122440f881103fa0fbc1328451017a039c11041a180aa3af402b8edd1cce071c0108ed500523b8c1018309034209b4110c3bd01a5080e02a8ebd00ae3b740e38678834301647768eeb0822015475e81451cce00a42448819103e208c4458811110a22d415e82031df214746ac85410342571c221420380b23bb41e9841100aa3af40148ee300ae3b7403c85e107e6506c31a8efc838f09bc11c4021804219e402a8ebd028e016477680571dba01e403d803d0442071c775820305a63ab411c84bd04ca207c4f883751de50b4e02a8ebd030a1a8a101c1c71dd6015c76e8221007a015475e814700b23bb40308e67173e09bc11c8ead0a0a14c42808efb1df214742e68528838f015c76e8221007a015475e814700b23bb40308411038e399c5cf826f12161ffc11c846522ee3ab477d93c1030e3b120e3c2031d5a06140e38055144d080e02b8edd00aa3af402c8eed00f201dc03d807d0472099451684510aed008602c8eed00ae3b7402a8ebd00f201dc03d807d02723ab41018b9f01d6286c06980211db608e413289f105a628b2010c0591dda015475e8079004201ec13f89d113e20b4e22885771dd5080e18480551d7a04e47568489103e204440d803b028e071c0148ee300b23bb402b8edd004a009c03082d31dfa18ec76d831d08261ffc11180d309a6015c76e822301a600a477180591dda009403d81fd2516099473382bd040652ec3c88ef889a74c9c945933088270164776807900f6343c2088413082a3bac7798ef909a608ea31dc30900aa3af409c8ead0912207c41c803b028e016477680571dba01e403d8061044254941ba91531cce3bcc20894791dd500a602a8ebd0d121a9c014863b1d5914c620884151dd6140477c402982721a9c344805700aa3b741128ebd02920d3c02c8eed131a0d0c3bb84dd0a62140427e8eeb1df6104435f8e6714d2039c01483b701a51afe02a818b18791a9e1848a6b0cf11a8e0cf8ec48d13015475e80590a3e3bb233cc9231db5194e43183528c774a0cb2746358a2e147477c87911bb1080e10f820304463b8c0698435020601141d887e084071054112806100523b540a680390ffe45dc8a9881f294a20145218edb001e0c2412080b504ca080a2c1c22510b112f618a84888907107c0ab8800841b0664283819281a7120c7d680d31ec208340db8f86841b120c7d6867909063eb40698f6103823b843298f27020e070c81883b320464d4c15b90130292272c14981811d1e048c40c8823104a20fc43d964f041a145c28f85b10b6e183c81b85832122123c25e429186220a4447c442782ca47dc0ffc33705d5034e0699039020218ec793815b03fe060404281831d1e3b8481e80dd0c6a103c219842d084e40ec81a903702a22bca31ad02d00aa024c688821f152e408a0ffc0d3207218ec79381ff02a2053c81d902308661a220ffc63b1e4e3e1c08480d32072056c02a86352046267c81f8689086607fa344c0d32072040402a8d1083ff40ec2118f27012210b42139035206e048c40c881f11162214221962b03fe145c957862b034107fe0a0802f06b607fa31acf870d122084434863b1e4e18d481646898c764ac479340d38d1218ec79381c711b2408c81680d31f0e1f0441088690c691a2665380d383023a3c31d8f27010a060c770903d205a51cc407886501a6408c31ac14f0c69034e0428ee103023a3c0c1903d28e6202c40b809701d2) (q (ReplayFast.packedGroup 6 0x8cc211864481470fd470240079a3e37a42fa881b106e001c1958da2813717e42fa83e280db0fec7024063998201b46c1806309fe13c41c381b11bf9018e0368d8300c6347c2fd85f70bea380404d83331b7a0784051409b9c020bcc04d806d1b06018c68f85fb0bee17d46f48239063236f4051c20b1082206c44080a30886357c702852328290c661958a6f1b4508e66608225045636f46d18339068208e2179c1170a4253a20f0c223028f37541df8e188137018c68f805f0bf617e42fb85f5061249941998dbd0252206440f883f110a082c03883e280db057c660806d063215ba036c0631a3e017c66085fb0bea051c70a83df1baa0784444806d1c0213fc278809b05e6368c5e68de9062607d4b0c90d683c3051c70a80631a3e33042fa8823107a0f846af8d250a42078470084ff01360bcc6d180071bd1078608992bf1c0a349428b85f90bee01b42089128828f07840318d1f06e23804036887f1112208c1f0888b1abe051c69243e180be4ac21b8ccc10bf617dc27f84f105e637a4119820b1b7a0ce41a0822c83c3018c68f805f198217d44208847103620dc440889500da380427f84f105e637a40038da3013638540a38d2502974ac46af41478bf217dc28b85231c0a105c1fb409b885e0f7c9ba9329048200cc0f083e1146a4c9a036c15f0bf217d41f183e51466110c207841d08a238247028e150bc20404a4e852306e2446a031c09b00c637a4660822500da36f204dc10f198217ec2fb85f50a0238040368dbd041621044408443257e3812036c33906820baa031ccc10a05017e660805f1b0605340aa8153028e347c7068de90a06350202fc06700da17ec2fb805f1c1a05440a581571a3e35046f4817f065a0ccc19a8d5f1b7a082c4209177198206340c58e1119aa0264a1482a51c01017e04d8d41028a347c033806300be17ec2fc818d02fe062c7088d5f19aa042c04c87ef101650a42808e00827f062c66a410582fe357a04dc06300be01b42fd85f90bee04fc67e85db020a044c0878d5f1a3e026c0a787f11bd22104199820b1b79176e037806d028633042fd85f90bee4d1c95f90e90a2e38141fb8893108a082c2ee413f80de01b40a18cc10bf217dc079813f268e4afc87485171c0a0fdc44988450bb617766de8333067237a4175814f1a3d04fe037806d028617ec2fc85f7006204fc4cb810f0526347c0a78de906660cd46de8209108e22541fa8e05085214bc41a45db8bf617dc10541638742058a2e7c0ed0e3516ae34a87068b3f0e6c004458baa0e32da00cc019279501de03b8eef0b9e3b422c4c34323ee0d122c2c5b90d050e1613181770709046eaa6811b032d13963a3873f00b9033606691d9164503360668b21024216a45924121819a2c8486185b7164503360908b2d019a40bc59541218b3e1612066c59f164a162c59386970b121cfc26e84e5164615f43d989151226457c46485ab165a048434880cc82431dbc348812089cb1394ab38b1e89cb167c59285890b162c9c2c084a70ee613922ecc11d241a2f3a2cfc59f218616e4591459fab9a2cb22c8c5992265162e2c58b2503ae1fac8a6458b8b6656545964589965211ac5949241165a16162d98b248b0716e46004575850e4b2c0c085748aef420c0cc43fd8e461c741fe852a8adf0bdc3aa940506be0cd486f45558b4e1d2a2a9c35b2ade0d0c3bb940489cf1d7c25a41638eaa1eb49378383073e13a4099826102c6139a0fbc1f704ad15063a18759244502a6342867d01ee02a2204c15f08110ca60af83288a6317642ee85d50b2907463f581d123b9008e128809480430084011452d8042184a294c0210bf91476010860484af008412b44ed8042186a274c0210bb51036010840c837f00840df44e18042162a26ac021133d134e01084e0899700842aa44bd8042154a001c021000512be010888e892b008454a438980420e22248c021191d119e0108d10889b00844d440ab804202aa034c02100d11126010844c83a300840e8441380421a4a191c0210645102e01084ae881300843e443e1804212421efc0210b3d0f4e01084ca86e300843de41f7804207da151c02111e9097e01088ea840f008427641fb804223820eec021117102b601080ac82930084896410d8042228a06ec02109d103260108874815f008442d40938042215a03ec02121c500d6010803480f70084049407980420dc203bc5cd0b963b3a02cc73f0d2e1ecc48988c9122a23748af85f70d6a18bc3e793450eb632c49288059038e1b740ab843b2972239441f829503ba081a02cc6b50c5e03249a086dc80ab4cf424a402583563b32010c0210b7200842dd802500a9015e34a92d480ab4764010805500b2015c5064059804201648ec85b51449017692b821680b316bc010405580b2015402e40578b562822029c7590cc500961e990c3141100862c8805300aa008402b85d90bca01dc0128c9e80ef015c25c8590804b00940108057140a01dc51d857f07c101de861805780ee164403c84bb00ad01e602c802514ba164402a8d9b1302112451d85a900ba287a03bc0210b2202bc01285910812297425d807721662a8203bc02515261644251869714ea1d1496a862911e223bc45f87f90c0e46ac90895f507ba15e451d82a324ae4c248c74057804a00842c8807700fa346426a40258042) (ReplayFast.packedGroup 6 0xedc823901901a6272c0a7829b0756104411d905880db38740ff817f20ae06f47c6403182b605046928f8d022e00c4079899723860dd427a403183763b92008c09d01e2036494b80f101361ab4247905b0022269c9b58599006201b47e0914d0bd653a4051c1ab1ed101b62de818b0302178479b8f8d20c2105428c93f88023026c94b86ad01e200447e0818b031e14342f08b4c8023025c0699297052609940d881a50356415c7c68f6900da0cc4008904681374a5c1298e1d0511025e94b8e1d011d01ce70e80ed01d6037c82f902d1dca01cc94b808f84f60a0c144407381da417c23b85c320c901b62e1818920c9018e20a841b20b60f5482c405f8842107c83383df20c1010e8bb88d680671b54047401989ba0d32003c0731b06001c66a81810145001e0198e0d00c6347c021809b000e3504083813b009a017c2fd85f90bee1e1400c8819012e222c67e848f00d900ce021810519fa03dc07e8e05018233540038d4100c6347c083813b00663804216804d0bf617e42fb851f07f6223444987f1108a02640d58d5f0386360ca9f8dfd02d20a4c15b807b117a36f2082c0fd1c0a030466a80071a82018c68f81070276010c0198e01009a17ec2fc85f7012e1fdc3f88845111a042c1fa80731c2a01c46c1820b02d204046a38dbc81fb001c6a08043091e070467e40c1800e35040318d1f020e00cc7008043085a017c23a80fd297e0304091810510323854445810b001a3812085c417028d041602180331c02431413280fd00c6347c0038d411982191c6d181051072207c24483131bd205ac1e9410580c6347c2fd85f512624c046de88331bd1018e0858063020904ee01d80391a3e33540c5810b80e6360a021c0071a82010c0d58d828087010c051cd5f00c7001c0db8d408087028c0218e0d0066380427c8e11000e35040bf8d1f020e05a42178e09009a017c2fd85f701d219540918cfd103203cc9a9883f00f60a4c10f8209100a36f42108d471c29010e0038d4100e6360c02181070216041468f40439c1201cc6c1809b00c6357c0218d1f00be060466a813b0306384209dc0e9083e172c33b4063800e35040da8dfd07763862021c043027e107c02f85cb00c604ea09fc03b007204fc68f40a38302335204dc0070a363502019c03303be00cc2fc85f507c6052c704843300e6360c0b4810100f6087c04d8d1f083a10440518e151c0a210426a943d106e37a40fa8da2829700cc2fc85f51465026e01985f90bea026c70a841d07c5026e01985f90bea0f8c0b285fb0bea01c420c84111c1238140568dd500e6360c0518101108250f441b8da303e609ac09f4073800e06ac6a040338136360c03984190822382470280071a82069c01940738136360c444803f00e5051e2fc85f707e901ce0038d41009a017c0cf81a70352357c67e8dfd05a237540758073045e088c6f4832f1b79028e2fb841b083210742088e0d1c1238547028169020219fca1e8dbd1956368a04dc8891046001c6a0809b0f0a347a04dc87f007e018e0038d41009a17ec2fc818b02fe33546af809902161fba021c18d1c2100ce2478cfc801f02741594007800e36f4007815d066237f40198e010086087c11382231c2a37540a480ff01ea051c6c140438086347c01d80331c02003c0ae80071b7a013c0318e0d00be17ec2fc85f70416211c4228895013608fc0a58dd5035a382420f880101b627ec05141ad885a040c022414b801e026c11f85fb0bee001c6de820b107e010c68f803b006638041988dfd009e018c706805f2972382421688d1008a360c07b8147835a33f204dc5fb0bee001c6de820b108220dc0198e01001e05740318e0d0bea368c49882650136107c2118e091c2a02b41238dd513e209ac66a409b8bf617dc0038dbd0416210441b85f51b4624c40078043108e236c4228d1f007600cc700815d009e017c40080db0816385432182cf028d010e0198e01001e0cd41968cc1054900ce00783311bfa05740038dbd00c638342fd85f90bee17d420d80331a3e043c1198227044638546ea83e3110e21fc422888b041e0a8467e8b01085638141fb8517028100ce0318e0d0836003c1988dfd000e36f402f85fb0bee026c4438889108a208c105820f04460a4c1508dd519fa03d48f7814a801f001c6de80631c1a17ec2fb8de9044a082c4208881001e010c700400f9bd2001c6de82250bf617dc1058841106e073468f81f51b4649940318e0d108e236c0f08e15103645dc02f932926ea0994019932708a2032c0918cd5001e02ea0fac5fb0bea0c4c0fa41cd80c638346f485fb0bee001c6de82250416211c46d81e11c2a20fc415884122ee05641198e010862141470881cd1b0605fc0c58d5f19aa00e4124824504823754b2f8da2849317ec2fb80071b7a08941058845009e018c706807b11a2036c2418e08839b017c2e68249039a375406d8239848a0522119c5fb0bee001c6de820b1082220403181df9c1a010e2fc85f50e11001e66083390682001c0ac804328ae08b426e835e8087018c70683331bd217d42fc83390682330400382a51c02106c1f188871182078470a8159067637f46d1822b008606c46c1404380be06340c58e1119aa29a402180db0cfe3822003c3331bd2018c7068d1f24ca001c43188d703c238540ef84591b4507862fb85f50ef6))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c0088097015602da00fd25702b6032417482db00c601041e18011012e02ac1de83b7058a007c2d9857900ca02147c78099176605c42c08b8d21722de204cc0851f1e41241c68311061e05c479c900518fe043c195844921d20c041a2408581d202f2032cbef0b0215f45de908917ad007e1328065013202f466880e9019a2fbc35c8697003e245446e95c30dc22ef425186b301960fb4a9640638082075c1e18011012e02ac1de83b724ae2e5c13282db05d20214031809981460196824906d1f1e06340c78f391d361f04188954f103e2044032408583ae025c055804105b60ba4042925700c502160ad80c905b609942bc81d701fe0f0c05583bd076e02e40c594050a2e103c05185490f3a41247c78e9b20d60d7404c81570a7e021445680ad047245dc3f980ba81730b6c1de83b70786066c13f80a3000901060ad80ab077a0edc0bf926701720b6c17280410191018e5aa8c9d1732325c00e8be28083056c8fb806302b647dc69280412ad205f2020c0ff030606040bf821d08061524195850d008208e430e4063830605fc03183450e722462075cf4106224132074c397071a2d82060c0a3017b25645b640b98786004404b80ab03ae05fc9338b97016f16cca3140ab82b603fc1de83b7060a0e0c93b909905fe34948fb8345046e2954aa4864d0439028e1cd839d0199001679c9049200a00147c7409f842e2fb41c58b1281370ac40d94097878642d2042d04920d61dec83740738e461cc439c872b09ba0c9c1a3406d938e253a031c71d016d017e06582870f620eb421680c880a3032c2764031886e259a009c1e50c2d00460368013002235aa009c01303ae00660088f69006200447b4801900c6417c0088f6900a23cdc083814503023a5c07481830246419440f84630b82229440880bd095a5474132805f20ce495c99484f280c7018c28b806d80223da40288f37020e05140918819104a593a031c0111ed20064219911b23b2433c27a4051802605fc0088f69006306dc7c6401983563f02009cfc1014600460099405003254c400c8fc1034a3e340188013002217bc8ec95fd070213d2008c031003217fc07b803100260064028858f0b4600440c995fd00b749dc8f740518a1a34d40ce92d7227e4d92018c01300323f040d294151f19004e018905900c6417c00c8fc100a241842e3815501da145c05c845f20ca004c0c481a51f19004e00c8fc100a241842e381550a2e00c482c801320b63a5c072851100b6417a018c01320b600647e0805120c2171c28b806d08a201cc018905e80e7055407680b880db004c006905a80c7004c82d805b803200c67e0848f035e3b92009c0191f82014483081550b8e00c428b83f1082a14fc45588ad111645dc3d783f320b2004c02d905f00da018c18d835c80db3f04228847518623a5a031c05b20be145c0289061082a00647e081550b8e14fc455888b07e60f443d7905907f222c4031871b01d6039406f902d1d2e025c77240638c6e4c9c833405b8a2e0144830841500323f040aa85c70a7e22ac44583f90c1e1ebc82c88b1114a0fc48728e1d01da173c259821f0c661b5483385332129014628b80191f82148c82d805b20be01440a68f3709fa1404832945120b1014600c8fc100b6417c2e480ed00c6152c2a4852320b60144292815f00623874039806d01a606c40d290571f1a109c1988f37208e00ec4954073803254c2036c0191f82172482d897316024d6c121823d20ce285c82389111ffd016e2a5815f006200647e0807300da03ac07280df00b640b474b8ee5230600a4056809720ce12ec6b3407380323f0470e8153029a411c2818f3680db018c291905b00a21484292851700323f0470e806d0b86419427e84f909f63cdc82c8a59045a1ebc446888b10361fd4094821f03da0c240f18ffe80db018c0af80191f823874a9881b1034a24d482b8f8d043e109ca0f8f3680c7148c82d85250032387420890590a0213e411d84ff05fe0c04103811a80b703940398e968063453400cc03102fe3e3403690610032417c20f85c5031a062c8328e9708c651a2018c06d20c23cdc0a8801920be107c2e280310a2e14fc456917700b63e340c0808503063a5c772947320c9016e8308f370a2e417c20f85c527f1006600c8f8d006201b40ad84dd00b6043c87481bb0a56123c772405b820200c404f80191f1a075c28b806d20c2056c79b805b02a2042403d821f0136048c031881f031e168cadc8e97293a460ca4080af0a76034c24280e71dca1c6c247905a80c746542d1841b00c64dac82c409b9e6e3e3483090650b7e026a00cc03100da056c70e817f23ee02140c18ee5038a143400c84dd20ae11cc9a6852b073e1234055409b823e52c4411801910f61144514403183ae00c2036c1d70062148c04d81811f1a01b424c93c9074a06f482b406d8062148404d80f9249206040c790ed0d223e34832856900da3cdc291905b086623442339047000a3ffc11a82412032419c3088c5d0b6631ca04dc06d1e6e00c42908e1d013641940608f8d01e6417c21988d106c2411c0028fff047a0f1c27d838681e703047c68e97013200c4291905b0a2e03cc82c87af102a5152079c09b09f24192060c09b0306419204dce9700da15e40cd806d1e6e00c4291905b0a4a38740428ee5038a415c19883370676) (ReplayFast.packedGroup 6 0x32c0cc819b000a04bc04241a9838606c47ad40838f6e1ee4386870f0cce020c1be4167827248e4277850c820310d4080807a82cb1ae4b0b40558d2e01520a8c3eb0901025e9e482ad05ba025a04fc3bf0bd9027613f823d2812133c3248284811f0274121809f01aa023ca4d40d588f211b4065828d05e1027e25d836c812f0a3c94b408b82d61e44508401b8cd2006c2d9808a8037495c04b801b2b4a2f7200dc09701161d4404f87592bb623543d3867524f62e4c57a82f507164a845a783a500360e6c7fb40978b4a022c845867d0cf619d4aec85a10ea2027c92b8151012e15846968b8e812f55dc3ac87410c72025c4ca8ab716e6264412780d502ca22fc6e888f1120e2424ae0933b0efe03bc16684a51139059631c86b70eb21e84ad59319120e237485284532b81035626f84dd12e9025e3ac87a102ca22fc46480d5012d059648f844082a355dc35b8b6717b22b1c3a18d6d0c7207bc46288bf0c12423446188f10946186448488090bae0e5416280cd25fa2f3a06ac4d72b55022e0b29257205e0544334809f2bb61694a0c81a90116322457d80d51731022e04f866902a240bc92b81652bb650640d485a501162e8c227874305ea0e2c12785f32806312c4a9817902ea05bc1be887111924344313862f04323292045c15102ca027c81795db0b4a1d448598167035a18e43a084a70daa42b4578843d0af64cac1ee91f90a6e15342a4808b161a21dc99680b8835b40bcaed816715c616a432c8af082cf059404f863902a2129c334902f24ae576ca0c81a90f4a16943a886d508a242cc12780d5035a4c64ad383dd03d206cc0da8b810b520a7c5c6890709be163446e851316d6059c35841b58d321b5485691f9171a15342a4843d0116250c27b41b3a05e495c04f815102ca129c33495db283206a43d2824f0b4a035446a867b0d32512c5c6843d0b5213dc5c086b500522ea20d6c639117e37444788907101221dc14f8b1d175245045c040d5849e18e417a838b1ada05f406a88cf02de047c427819b016209da0d4cacb16da2f945f187430c7207bc6b684a70c12374435c86b5120e03345e7829f22822f220b2d5a50ea2495c81781510cd2027c5f48bad2bb614242d2874305ea2c3c1ec8c97195246dc127838b0b5a31e44a9816502de047c33241658ea2137c4a9851302de0f741be95710c19054681785a1183e19a40a8902f0b422ef20a8c5a1205e0544ad28c2882a3576c0a8902f15b2302c04f817102fa25020a8c59302a21f5490f415184b60544aed809f0b36075c3f295d315b230a424e8b7882a3164c0a885a102c905f617a8d6d049e0e2cab94165a15a07e20a8d25704b6576c04f85a115b230a460b8b791ada4c5c14f409fa16642d43ea8165013e1684615409fa16a1f54859816502a232b4aed8b130cd22fb43f18c61013e01744268dd10bea093c1c5909f24d646fc13b86d708b656b204fcbed2bb62c4c127887324ae254c10b809f02de48520b3c1850ff5059685990b50fca08820aac2d70add054685990b50fca1f54318414da2f24d2c1e7414b9fea40243bd900c828f0e3c008413da3f234d201fd257007600f401f8f1f007239b452c832b1e42051c379813d029600347a1862104ba3cf20a3c03f0076296401c8e6d08f63d0492b8146829700ec01e803f1e3e00e47368a591a66291c9b28b51086209044c383d70cb61b2c13e403f8272054401e8039029a3a1401f8e9d02964ca42808563093e0d720a8d5db14a60044457869e829b04e40a6414b8272052c0a6c03d007e0644a0b814714a64e4c51e414b807200fc74e85051d4a00f4742831f028f2644008941714a61a7c1c881dd128e288412b857f13cd04fe0d38eda827b18f4993413b86020852094c1c503863aea091c1c11dcd046e15c90e10575045e1e08010821f32647f883152085042e052953f2c4a00d2084ceab035e06ac75441078d5610bc21b847e820b313c86a854f185903fe2a68549015d03f62dd81f881f303bc0738e9e81ef1fb400840bd817a059c07b84f50986075c61740bd987613d407f80fd03ae033c07c8599185e17ac262810502122efc1c680bd037e0bf4aef8106821348fc1838107a9d20e62082c4f501fe03f406781d701f230bc26284b90b3230ec35b80f310fa0e442cf9405017a2efc1d0839881ff03f406780f9002103f6a0c84f481f330ec07b81670d6e13d43f48c370eb2495c05e84b5177e30ec93b88af167203cc1ce854081ef1fac27a40f381e616e42dd8ada81e72bc42db8ae280ef01dc56740eda80a49d40c940eb871a004200fc7e706ca1dac00f83cf0826473a074c395013503063d286a8817b1f1c2c240bb8762136a042c0cb010902e63a0876c816f19b433740a98d1a02a2055c4dd0279026e1e38005079102660ab8542812f22fc18540858b461132039c74d064501964e48b9680c715742af807a803f0d943f3876b0a5100161e19249077a007c1db8cd3088a03fc0e7807b00e6018c1db83bd0786495c00f8445039e019407f807b068600140d9818d27ea10043ba9521068e0f7c11c850a80cb0f0c1db83bd003e026c1a1400580820d0c399801101fe06cc15893c927ea0364365819b089615e413c806501820012032c0eb030630cc18883151fe9018e0bf818312310106182927719dd007e92b801f00c6)) (q (ReplayFast.packedGroup 6 0x46ac8f580b8834b20c48d94151915e001c55481a51086054456480750b722c4a0a8c15105350696003829b1552556c5648151803a1802058c531056102261128a7c80870e441c5828c800f31040d2824d0d720b1c34d86d5008609cc3cf9257042e0e44542954b122a2fb442688dd24de0e0c13a86e104c60984003801b002205cc05888cd094600d429881511855010e02185bb0045010e34d804303c60a3402e838b0b6616e4044835d050610ec88141e3aab616e41414043873a495c10b83910f42093435c82c70d36429c3a394d1122a444c138884d10a22374388875f03d609d415388090dc2078c02141a598822d7c0d280cd2ab616e45a241a598822d7c0d28276808751c402188c6834b1adc2cf4023851e06940118c57063e2f142cf8345051e31248d5831f178a008c62b81a514321aec62680e10b72085c4d08c36834b2b7c0118c57068a0c7c5e2828f064605bc92b834718c21a5c01b8b3d06720e9415881d703490d2e988805708be418a1a3c31f178a008c62b828f068a312434e8037167a0e943634323a4ae0c7c5e2828f042e0c8c04a869d18910c8e18f8bc50046315c147821705ea204c1a28667073647fa011c31f178a0a3c191816f06721f6c63086970696495c1a3821700462cf21a5c28f06721f6c6308697064605bc18f8bc5049e02542aa8216868f0a3c19c87db18c21a5c1d487dd06ba0c8c0b7831f178a2b7c92b923105b6085c32881f928f602540588581094e11a448a4345863e2f141478341871a0172191d1d9186e16b41914339863e2f141479257065b03ac10b4323a3b230dc18f8bc5051e0d743ee8599028e05c456f8f91035a15fc0fc431f863e01d462b431f8b660d749928c572a46077a18dcbd105ea2e1a14bc29718450c663148877223e20ea16acc41177a0b542dc8bb685ab31045de90c30b662ee214ed11b000a33aa142c2850fd21fac3ee8bed17d22ef48618bd70b6e1f7412490c317ae15fc4ec85bd0bb22f22142c5310fd21fac3ee8313050a2fb4565824917d22db42498be4850b14c43f581d7050a430c5e8894d0b6a2f0a142c7e9050a0a745e985870b762f1214ec7e9050a14c40eb85b5129a2f12142c53103ae0a74861827d0b6a2534142429d853a14c418981d70632473416a43198e7e1a5c3ac86b70f6a245448988dd11924734385931e853b14c418985b505390c4e0eb80cb1dfe04d40978051099212da14ec53103ae25345b18ac309262f020b3c29d0272073c0e9852d02cd0a7614e831917ad0a7614e8239171a0f04008839106250a760e98b8d000a0e0c1cf88af05fe48241828c9b030205fc5788b4916fe2994036829d10390c6611c81d7171a28e41c6801100360eec635869d2356552c0708b490d8e2bc20b3c139039e059c0e995d702910c56008823924ae2e341c6839117ae0c4e4578af086173dd44148f70860f075c1834219982230142be8218860f05fc0c68c411a710c0eadc84f4841f0a1c3f984f315a50586143853718821fcc2798ad5041e2b6439f831c80e301c418889ff0a760582012c1c100490c063f580c285e710dc0b5807a81ef00142ba401b803603da15ec01b05790b7600d857285ab006c2f140cf8036033a03fc01b00fd0b4e00d8d22859f006c5cb42cd80362a9215dc01b2321005e00d8016820b006c08242b980362a7215bc01b28c50ace00d91bc8563006c3f642ad8036321a151c01b195d0a8600d8b46853f006c58d429b80362c42147c01b18a90a3600d8bea8517006c64a42898036318a142c01b178d0a0e00d8c7a84fb006c5ea427b803630e213cc01b193909de00d8b5c84e7006c65f42698036305212ec01b16c1096e00d8c588493006c5f74247803632e2121c01b18a1090600d8c2c847f006c65e423b80362c5211cc01b18fd08ce00d8c768443006c5d9421f80362e2a10ec01b157d086600d8c26842b006c604420f80362b5a0dec01b1555057600d8aee81ab006c57040a780362be204fc01b1615025e00d8c68811f0b4c0d881bd1f05019600d81a5194202cc0238383012e49841e5809b01ea083c9e490e1011e086410a809f00c9025eaac8ca10166011c04b8199032614c40ac9405041e0f1407a80d501b2029c00d8193280a05640cc820d09fa439414583ff0de22c04a8d87ec81ab006c17182df12e61fb41ff831a812f556465080b3008e4f2487080f104324a5c0ae819702b2501410e809705be25cc06a83ff2815087600d83c506ca124448d87ec82bb006c21f853108ee11f41b484971a460f14380815d0a5d086612982db02360ccc1e24215a47a0f2c94b82ad04e506960d281b1037a3dfa0d2cfb9034a3e2a107c15d065a083610681e101d90826180951083e7006c0f9410f821e1e22064c55b0aae0322103c01b0b6616ec62141f583ea081c74582691d01081e137826d1fcd07d67fb902504d63a4a0f9cb970b5a178a0f6c1ef0e920d2a0f4d1cf0ffa01e2080c1cf0ba604020f2c58f05aa0c0c180844883c7093442688cd04e907863bb85268037506400d41df8b7616e405e40c78c4e18bc06341218c4e18bc9668aba818f031c0904195a4ea50140ca41cd87ce2022085d27724de0e0c88483050d1e098c0b9810b006a101425041bf874a48f20dbc447006906d61ad82f70eea0e9435741b38e720c0408c82a2835b) (q (ReplayFast.packedGroup 6 0xfe0028ed51a1e019c030823d01f602740c8807b00ee17c4207803f230d019e4cd809d143500be29192bf0b4e00bca5e402b81f20ee40028ed502a601840058001047a004413282e704fe266c733803906763b74112802b1dda270477c804d1d5a0c44038898a809b0184a0281590a2e50f44c78efc805703e41dc800100160cec76e822504fe399c002899b05d2099476a8153002200ac75683112582218c030898b06b2105c20887791dfa4f64775402b8772000413f8e67007200144cd826501f23b540a98d0f00c2002c0ff815906763be476e8415044a00ac8c38efd015a039a015c0391a024ff4407963080170ee4002814500020e9400583b9000a306200ac77b26e5002e07a80d900562e52000c0f907720044002800b1f360c3c0008a8f1e210006002800b077203e400a806b00de000473e81851f06003c0dd8ed480033e6c1158011061e00043294015816a005201ec6d5099d005607c80050772002c7cd822b00220c3c01e8015074e0ec41d2839f056e03941378e7d001e018476a80df009a5004068829f0c060332026cd9900ce053c287804d03fe3c4206fc0fb000a366412294a1099e3f5c37786e701c60c94a00889d01be050c7ec810700f503960088f9b04560c3c1ca821d126e04547cf80e5251a1f7c31388370ebe44dc431891f06a60d5446481570e2904561d2822b00220c3c01e833b0a1e500406d839881cb3f747cd822b00220c3c7cf8137251a1f7c41b861110c63f4c1a983550a1e4784291940481bf06240c88f8306ce3c4205ac3b12625002e07c81150772004400a83a7000a0e941cf8d89056e02d406d806b01ca037c1cc815304560c3c1a98861107e0e54162833b0016099c0b481db0f36082c15390fb026102d607c822b0772004418785b322a1000641b9177061e09bc00080b4822b0ee408a83b9000a36dc19b81af1db60b44007813f827e064a021c043042d052e15c8216827f056410641159eba069c0cf8edb05a23e1200ac3b902c2045400a82d1174d005608a80f902c20b9c17283b90022001400a813f00c2054c01e830f04560d4c434813500f6103c4008c3d173d005608a80f902c209941dc8011000a005208ac33b01f205840a98265077200445d5814b022a2a5c78f414b81f20ee45d5816102a60ba417382e504ca00441d8815900f6103c0058db703ba0d5c3bc940503fe052c89a865683bb21ac45a8db7280a0cdc0ff851703c24024283853f0b9a402a005c153007a0c3c1a98863106e07c4946800b2802037c07281699dba003c743416184ca03e41dc8011076200146cc8f9b061e08ac0b0833706760cfc7cf813705d64a347ec883702ae194a0b0c3b9000a051617382db073100560a9813f061e08ac1a98863106e07c400a92f913e904fe09f8f5c822b0c3c1a98863103620dc08a41379f363e7c788874f026e4a3208ac1f1251a00549d98f2081f30ec41dc80051f6e07f40d782d11dc5039e0f58ed481ab30747a840b18daa0ac2043c6d50161016e0528113060a103493a808700b501fe4e987b2809b3edc7ec89ef1fb900c636284c10916258a00bc01700fe04141ce81f48033075c0268031009a075c1838019223613d43a684ea8033013400c81d700c6157406a82b1013503562148433086e001466f404d809a00640eb806322361f5c04d404d809a13ec00c91fd01221ea40318771064e2a7a026c06300320c1c21791fd01221af402686d1022a0c5a026c019060e10bc35e87d28033075c00c83a7060500c62c784f480330c1c0eb8063030634940188019223610bc37c86bd069101260ee830a80331de40188d2503ae05a40c083bb03a60c1c00280631396034c00c80d502c2039c13680f915ba132c0248f011ec62df49b8404981a600640b08039139601340248f2f202e05146ae8ee323de0a4ca6290dd1b522d3482784712095012613680e700920a447908d5d1d5a0d5c8f788670526588a0b0ce6d285a3a4207cc30703a607dc06a80631a4a1dac1048b7f051d03560eb83bb0032001418381d303ee06041cf828709e60b3c2d880d515860e345594031874a074c0b4803107760cf40f4830703ae0eec0c1816924ce4d4c6928181072a001488d8dd9053a10bc5d2832b01a613cc10780f9135a1b6c0b0428f8776074c0f441f780c605a41dd852d0e5903de2d98b3a80c7075c1d983c103ee0a3c031835b00320a6c88d842f060e093427a84df0b1e03dc35e86f90ae20cac28a429baab613d2031c36f00c50a3e1d983c10fa1093616785b3056d018e0e9806283ef074c2a48466814f035c0db407f80fe093405341dd8a6a119422f8e7280070c141c481770005054692b8007065a09ca003c2730fd631840038bed24ae085c0a8801d16bd05460038bed04e6495c10b838d05ea13940ee8b1319e2430c0a841dd800e2fb413987eb18c2495c10b947b122a23746e8838d09ca02c4918952f185632b46308cb70cae162c1a5415182e231f2003d2770fd602c40eb8c6104e61a5c0ee8c7d16be001c0a886b9162607dc615857f09ca56442db8915004623748858590851b07ec2f84277871e33c213ac58f1a69030e0eb80c284e302bcace4261937634ec6c3412382463daa0d4c1a908c1093615d807f0afe2b920aac4c12be504ce3d5813302a907ae77c85d11de5078e2a28a608173) (ReplayFast.packedGroup 6 0x26e0eb8596807b075c1ca803d05fe54a201ec395013602e44579277078a03fc08385310f5a084c52a82ff0eea00f408181290bd1067ea069275020e0f120b4c2b302d1052e1b1814a829304d40a4419383723ba40e08f6c809315ac0d5804882db52ac0124145815a1eda09ec0ad0f6500be342868f0152125a012c16d004a00bc75c411b8f06051411640aba61a0e9408d40858b46032c055819d027a04bc3b28001010902ae2d180cb000a28d40d6825504b202aa09ed2950e9a168c065819d026a04bc028855d07da04f202ac6b50c5e01520c4c3b507660e9414b412985d60672091c129024505b601281b1038a3ac20b4c27902cb16b411c416184760b1c12e41598fd2075c00541558d66032c543415392a209da098c2530261053e01f81e482370bdc44b409d84a62a9c08d924e8077027401d40458daa011201fc6d5007d00b6016803a806300c401d402b805600ea0a5c2710075006e36a801a803f007c01d41458daa0b720a1d157007504fe2f3803a825704ac01d4139890e00ea09bd34f007504c61b5803a825b1b54169412799ee00ea08acceb0075041e36a897c81ff1b544b640fb83f600ea07cd4e3007503de363803a81cf1b5492d40e58fce00ea071c6c50075037e263803a81b31b5433040c3898600ea05cc7eb007502d6380803a815f1c1401d40ad8e7e1d1c10b409d80560272055c74d030605fc157801909a502865ab81ef163902763f582808133010c03a8099167e16c45aa80832a462d22041c5b901050266030952301ed020e2db8b3e805b155c01640258386009203ec69902c901be39f82bc80d306cc03440618f8e077a029c57f024d00ee04e808300c200ec039801a807701840b18061115e020c04c809d00c2166401d91b71ffa28fc937403b813a0264041806f122a37440308053007615e42be857f192e30a46548313161e00443f48c6100fa2eb484f955324d60f746598627040649bc88487750c3e29e4109825e810701d4030c09d0132014c01d806100de2fa44868171116e42fc84785ad16b6325c0eb8599010615fc21e85b706f215b462981b1038a135c2a385911da61ddcaa3408381322fa4548803b185232a49188b0f01c249a2030c061013a014c01d80830afa02848d58c83013a1f7400840a191960274029890d217e423c01d80830afe15f42b38a4b169e08649188c8315ea038492b8b928107014c0b8809d0076020c48688b7217e16dc1bc85ad072a3214a278c3e813b0284465803b013a0e3402992570b5a2e4a050c03b013a0e3404c9268813b027403a806181320e9c6428bdd0142513c03040a18b52014a04ec09917d2495c01d8099115e2eb41c88b0e813316e4029407d8ce20be44ab407183ae030c26284bf00f20132037c03b235632a2029c06f18ea01bc26e803b00e2014c5e881cb09d208c44578c6118ce2e1c39e8aeb0722133448a8dd124d6554c9404053a4ae0dcc63c803b170e0c6c3a3838d0b660e6c62f846b00a63182038d54500df476492b806f08de31e2037c07500e22e1c61a803b17a20e3403e83a700de243485f80992b0a2d0a04ccc8518be00ec5c3874718c20e340378913119243443138539259a31b405c8c6680fb00ec5c38bd1071a0c6c61a807118c21d743a38c7900ef0e6c331407188d6490462f85b318f101be01d91ab18cd01ae0b781e480cf075c1ad804c80c3314c03a8bc2809b0f3c000809a808b0ac42cb4043873e042a01dd1d9046600ec2dc85ad047e5734145403f874a0b6c01f86508077090c8ec803a807f0604169403b8b6e08ca01cc18919b500ae0028039000200ac1df808e805b1344180402b8002026c37b86e9000a34ac9aa802d007200ac07f82e905c60bbc01d803f03324f24059403f8a0a10e201dc4dd0326065c2d1949b064a028439384250a5500b601c802b01fe137417482ed05de000400280af007601140ac809b1a561ba40c981970b46526c01683ef014100ee05782ed05de00ec03e803900020b8c0028681032500ee015800502d900e60158d4502aa02ac057402f835e3d5a015c02b0072550c28e82e905c60014017803b007e52ac1268cb4807f001400080648077057ca0a94052b6600ea017c2ed000200bc0209415070500e6aa180388077050431680ec807300e42c7859909e900e617482ed05de00040028039026a550c69a87eb051900e643e850d25ae0fb436181d11a6900be17682ef077e0bcc270812d24dd00ae17482ed00560efc09c82fa805700041ad809a802b010c0a5400f996a3ad41888108801715442ff400180020b441dc800519460014005800105a2003c19b813e80030004005823d0772001400a802b007210240ff802f02264afc24c402f8016000411e8409007600bc24c403b8002001413f8192807303e400283b90076002c19d8f9f044a004400a81bb1f0600e454b8f1080733f640ab8061280a05640c28517030e266c73e8fdb19fe00e435280991fae02b47ee403b835e0052015c1af1b3100561d280050772000476a8d0f0056019c07c800b06763b74112815300c208f4008801503fe10240178ead1de63bb401d83111a0d00560028ed51a1e019c112815300c208f477c8a971d5a056401f8e67007201ac08194a105e201ec0268efd0daa103c7768611002901ae77c8ed500c23bcc073841f230d)))) (q (q (ReplayFast.packedGroup 6 0xe34023869d0bea022c3ae876306ba324400f80852a5e00845aa843d18260304486408b808e1a741bd4077871a0bd402387450ec201da043cc7500d3310413a40658d3a009a023c2ad008e007c34b80690e8e01941848017010e0b3c3da890d217e2f64abc844e810f021c03285b918b5021e620806906120ab4023801f00ca1a5c00b8bd908ba053c5a54069a4ae2e3a032cc411911012692b8b98808f3104644801717b2495c5c782f5055a0d743ac873f071a01da022c719248d00fe042806a804b0e345c2400f808a006401f8069004a0ed40238eb50002075411787870bbe012400789dd0211011e0348019007e3104a0a9405198a065c1948086804b0094a0a80b2807f006401f815f282a03b40458064807f01a401f80191882023c00080f5002e011c8f795f9095e0b7c08880b1010e06742ab855b1439023e034803f00323104047878f076a02c40438017008e155c052857701e2119a047c069007e006462083c509ea17542ef808f0092022c0ce408f8332022e1d293c88093061c0c2850109020122034c01900d2022ca0a8331011d022e0348019035201142cc81890bd9011601f8c4109e900fe01f90c3003201143c5808b009901a600c804c808b310486187ab007e1d342c784df0d1601a408d403fa186006462082c1016256e4a0a803f23de011400080d3013627e436d8a231bb20d8c026409ba1862c0c21b80d8807f310486195b902f205d40588019009a495c62080b116060b0400c816b0aca249401f842f092a05340f34049804201240af81948133430c5e940418f8e01041034095a52a008203acd0523ad01ae620804300d6018e12d91d900c501ce6208c7502c901ae620804318ea16f40b440638b5208e2021cc4104f200b486182390d72097435a8247228216dc12d402d988209e401687771882008434c859924ae151c26e8221005214ac12383f108d609cc3a1862f024a1d6c469915f11e2241c0eb931e8083430c067402da186310412d85b704710086010802d18820902016c017008231040168021128100b616a8063004202e417a838d03ae00b403581c900e6010c095839529922cda039c02103ae00b40358ad9017200ac1a7836306c203ec05786270ce6307a035c0b903ae052c026406385aa1a5c17a8747071a075c01090c3181605c42358c2b139e007413b91ff122a244c59b8ad9072a2374464952f2aae3092020c01705aa0084620804100c6495c5bc838d0035018e16a80410042018c56c8941049e01d434b806b0129018e020807500e6018a03ac021182e16b46054073aa5e053c1b2876b026602aa031c04100420b5459b839714a22502020c02105aa0104072925701d62de2020c0210082302c16a8c2b0e7e495c5bc82f500c6054c56c40638042018c0988b3680c7008492b8b79072e532434e8c1e808300842d68c168043005c92b8063218600842dc8b708043018c861802105aa01041c6801101721a5c01b85b91661008603181d700421fa400580fc8043010416a8075071a00840318073218616e41cd8c07061a2dc430c82f70b56300a03ac06300e6430c16a80410b720e6c2ac8c068043010403180730d2e1adc1d282d5036a54bc0568ab11f8a245446e802101f901ce1d281d70172007c01580432ad60d8407d85950272049a031c2d50736018a036c6970451018e2d9806303f20b540208029181e44dc48e837716e60b5c2c140638b6a16bc8ec8c00808301042d9826880b71fa41b2804c8083430c2dc8214807b1e4c1da879880775014130402f8b6616b418a401787061eb400b926f221219f4347802f058602ec020402f802e0e7c01d830502c622bc0eb803d02e60e1401a926f05fe4824aad801300ea009401793c9080a07d4079403b82e6005c5f0807500b6073c01d829a80b701d400b8173073e0e14182926f22120bfc90480250152103414d4041873e0d0c11b8040808700ac05c83cc802f044c039801702b6349401dc16302fe22bc0c08005073e004c1c281d324de060c1828035147e07d4227803b0a920fa4286403b82c60e7c17f88af002601d4233807b0b1201b41098205042e2b0455d862b1209005e93b839f115e010c01d4013872a005c009802500c60e54182926f04c60e0c089803507aa016a031c39524ee005c457838300760c14089926f04c606da01dc19f281a00ea02dd26f002652a201dc02b0789004e8848383072a49dca9f805b24de19f488492770f5a0ad400b803b072a01d409683832a7e02d48f780db060a22bc0b1803d27920e5401781b10386004c53f80d51e9a3d3c51582d90e3e115a01ecd57297a0f1200bc163115e00f41c1818124ee4d4c17f83c1000a00ec1ca80752ab6073c0b9818300c602c42c4935d0286042c00b93470245018e0e78383072a2f840859274807b49dc1ca80e900c60c141c281d32c1e064c17f8383066a119c0b98d25021a0ff401a403b83ae00ec93b839500ca00f42ca953f004a22bc021819e807b0e540329277013605b41e2839524ee01940b6803d060a53b40d881c301323d3c14c8a7e81370e54343806480770e5401d403d872a00ec1ca8305007a49dc03a809b07820efc457806502ee03fc012940d02260ccc884862481ff0e5403290c32a7e06c40e180990d96483402d8f51058e03ca04dd277072a026c64d81d912f1) (ReplayFast.packedGroup 6 0x344313863f03c63e946bf88d91f4250043278089191607fc7a84039805a001c1ce8023123a1fe47e2802f0072532c2274039802e00b4003839d004624743fc8fc5005e248446e88510d6e1a5c01c86270c5e00ec92b8043955e0b3410d910e8077495c5454039873a1a5c48495c10c960c7416582c902ae107c92b893712665002017c007005a005c02885b906822f4a011c0070d6e00a488a86190b7616e401190c3241a0c32003c02d0d2e00a400b802f007203cc07a80072a96019c10b4039a4ae00b439f802f002e00a402181251f8a245448688dd211a00e401090c3007616dc022810d019a073407f4045887a15fc7e2890d217e24540b8908f016e011404d866b2b5900ee0178017005a1a5c07480812a9603aa01cc029005a00bc02180170b3a1cfc0928fc5122a374434b81d700a64c641ee849b097212049e4800f0a1a00e401d4053809200dcaa58064808700a404a802f002e00b434b802900de010c03b80532186483404180da80a71cfc34b86b900a501de00b90c3241a01da037c265005e005c01686970f3e00a42fb86b50c5e01bc04b80cd013e241c48088dd0ff232c436e813d052a44ea04fc73f03ae49441a782850099025e027862f0d6a1cfc04b810301e20e345428a8d0a7a244c25484a50446478c464835124a1025e35a873f0d2e014eaa5825100a6430c074405382e2014a037c62f0d6a17dc0178017005a1a5c3cf80290c2a1f3c469857f11e21b7422a90c3100e03ac12880da8087042462380aa805f005c01686970052075c1d2802f0e7e010ca97923105b606fc04e8021078a14c4102834f06b60ccc47f80ab179e0e3453b816f2402430c06c857f03863d9a021c02d0052005c017804300de0082022c171008a226203bc0eb0b6e03fa037c3a5002e025c03785bd024a027c08890c3011e15fc2db811d0116483403b409f8e7e3f1448a890d217e226c6e8809f049e028c01b94dd29ca430c13580e9191a05c436c80528147093c17a8d6d248e430c023409f815235b403240978c4e4b3409640438052010624d800f03ae12e42ca402f825203ca016c0290b7a010406a802d008648c41d2806f0b7a005c02192310182430c017406fa4ce01bc6c4402d8082034c35c80290b7a025c94a802c812f010406980b50262005c34d804101aa03041cb809710e6214446e88e9101232c41028627095602ea04bc3972642495c0564041805201042dc90c3050501be389855280a3430c01440418052430c2dc80410c72025a020c02900a20e6c92b80412186186448e886f1242374435b929500421a6403783af043e1d0c47e864b061e569c04b406f813e01040149295004201441cd86191242237434c8909058a430c0eb806f0c960d3c1e283a50b6a0a8204fc0510736186449088dd008200a494a80210d32570425190c303ae16e42c8827a8083495c02880410052075c10e874305ea027c861815c813f0e6c30c891d10de247c464892111ba1adc92a837f037a092c33383a522b6555c04f40518052005c02840919f861dec7d84041802e00a4020839b00a316e402840418052005c2dc80412186568413e956d043d01560708046805f02b408580b5016605c40be40298162006c017802923b2005c00d85b10b6616b405880bd024604e4093873f0d2e49b406c86b50c5e069484080210b82001402a925703e500a600d85b30b5a02c40488cff0a6e003c01490ad01b2013409181390c5e4d1407385c31fb9024600d80b1005f163c017408da4ae03a2040cb4501b6028c30c405fab5e55fa028d0c304f900162bc80cb000a024404692db00be08d402880cb025e06740cd811902262bb41a4801925ad001692b8257019615e40408005033a06648ec81351a4e017a040c0cb24ae0202031cc4100c504e66208168805f3104017413398825622098cc4102c1020e6208082825b3104a7840a198820282058cc41016104ae6208964800f3104003412998820542093cc4102cd02f662080bc820b3104082412598820ada091cc412901046e6208a38822331044ae410d98822b2a085cc41054504266208b58820f31044c14103988225fa07fcc41179103f66208b3e81f731045c040f598822d7a079cc4117d903c66208b1c81d731045eb40e998822e3206dcc41169103666208c7281ab310413940d398820972067cc4104b5030662082488177310412340b5988208ea059cc41047102b66208220815731045d440a998822db2052cc411581026e6208aac811f3104578408b98822b8a03bcc41161901966208be4809331045ab4047988231aa01bcc411745007e62083a50259006e620801b002e2f8c2dc801e804f310469a401f8036476400b8bca8037006c62091d9051216e413c401b8036007c92b91d90b722e0a00fcc410091006e00d8027074a007a013c38d008e1a7401b91d90b722d0200fc38d008e46ac48690bf2af20c248ec85b915ca54bc07b8c5d0d6e139a00dcc41004e0e3418480470d3a47642fa8a5b188a31940328afb0036007c1b2874d010a152c5ed8021235601dc313843d121a12c406083dd16aa22448fc82db0322194200dcc41071a0c24023869d003601dc07b954b16a901de620838d05ea011c34e8745072a0e940d08b5480cb019402340279882011c34e807714b6022c0138afa811731048ec8c6509b2)) (q (ReplayFast.packedGroup 6 0x152c00c87910099002e06f80788013006c2d980038006033c00485b701650026861801b00c6000e001854700e6006a001cc750166000c003c5ad0035000e0008599017204fa000d257005a000400180b3001201ac02080688007000401680ad000e000c01f80b4800700040168003002e0302001c003000e1d3400482f50716002c45f885d24d605ec313834f001e0e8a005c38b049e0bd484e40098006000401680070e9a002400b80c124ae02b417a80850b46152c26e9287016a04948fc811f07ba07b2004c001005a01aa001c001005a042a000c02d0016005492b80030d720074012801b0afa01fc48a88dd0012007c22782c70722570c01085a3001a004c000400d805a495c00f8697001a014a00fc0170012000ca68801e801300540169257003a009400d857d0016000c35c800d001200dc89086270c5202ac93685a901f500763a28747006d000e0038027005a002c006809b24ae0284024922701e2041c00380150e9a15f403f95e501c2189c31480cd0212000c3b3803d24da003a000d0290002414a00ac017000e00543f4800d005a495c04380db01d60074074401f801a002c016809b003a043200ac00700464914003400d802e002c0169257024a001c00a801f00221fa4006401f802a00e400b800b005a495c0928697004200a400d85810f72243485f802f0066007c062816f0b62049404580ff242e03ea00fc14101da18b400f402f8052006c00b800b005a495c0928015001e00e43504029802e002c0169257024a001c3f48010802b31d400b800b005a495c0928015003600e434b80070052101c313801f058a0b8416f802f004204143dc911f0d6100e601c8017001600b492b812503ae006c08b80070e9a101c2a584dd0c4e580c1ee84b10b5a55a4023403983ae00d6095801a8017001c1b2876b08d6006c002800b24620b6c12983a5003e027415f80210276073c0e9821101ae129c03d803905fa0bdc9338075006a029c049818d01ba0a941ed8e488073001c00583a505b60d9404e846b003e54bc00d8005005a1944195818b031e043c01d400b801631d401c862724ae001c235801b000a005c34b80430e8e011406686b9034a448401082c502a90116016801d0b5a036a01cc0070072002e92b8017001600b407f80fd003a03ea01dc0ab007600da021c00708d6006c01685ad01d100ee003846b0036001418c86290042573caf2400b80760014005403b8086145c34b802d004a006c03487b3122a237401d92310042129c2d4804700ae54bc06c403b8a2e009400d8069005a005c01d85a90266197c06d403b8a2e006c03485a90075010e3a292570e8e00b401b403b805a0232002c581000900e63a6854b21f100be25e874d09ba168c94391f90292101a016c5b3001500a61b28006804f11ac00d402583ae016c00340238a96003a005c0070036075c3f4800b000e1fa40078070802b0564003400d8b46009a004c0a5058e03c2002c0050041001e0148007002e16e400480990012001c016839b004624741bb805c8013001c0168009002a16e400686b70d2e00a43ac8025073612d40118921123e2374464925703ae0e94a97955721862e12012c2db002e075c1d2952f2aba0274a828bce802b495c00380150eb2003400486b7005a1a5c01480251242247c46e88c9005e167c1cd84b5009e24cc49b81210dba242405f871501de227a017c00d005a00a40038009002a009448f88c91242237434b80170526075c06383a51212138c05f40258eb2005c35b86970f3e075c30c839b0b72011486189c3158a2d9403091410da60f9c8538bcf122a244c02c88dd119215e498f4015802e001c35b802d005200542cf90c30b722f4a00ac017000e00b4564839b004624741bb8600801b13940164009805a13940168007004a0e74011891d0ff23f1400682c50d2e248446e89090d6e1b8442882a9123e2324014800103ae16f4004802f0eb2013c987805103c603247e388e30121002692b802d0d2e009400682c5000e0e74011892111ba24743fc8fc5002e0054658930f1212189c35b88510072010c0048b6880730e7401c4025800e00b401d8023123a1fe47e29591002e00b4066802524ae180a012c02d019a0e34003803b0046248435b9257000a085c01094d5004900ee009839b019900e62a0844e804b00b4066838d24ae2c5a006c007005a00a41ce80231242247446e87f91f8a00bc01d8039115e495c2dc800d040201b431390c300c20f9c9368024801b00b434b8007073a008c49088dd123a1fe47e29591005e013c35b803b0072001401094d50b7222bc428802900a2012c006404f8d6e071c320864a8097013c02582ab04a2430c4e14051800e00b42dc9257115e00a4022838d1331011686189be801b00b4003839d004624743fc9591007600e40028021094a115422f84a31242237403e88af1f8a00bc3ac8579123e232435b86970052075c2de81a3001a200c43c80450db64c7a022c0070eb20e7401686970052075c4bd8fa71f4a35ec46c862700be3e841c9864f0a020c82006c39d008a1b6c00640458c96055c18e400d8eb20e744bd8cb11f4e35ec313800d00be54845e7403b800e00b41ce8023123a1fe47e2802f0eb2247c464892111ba214442686b70d2e00a40eb85bd214e182c16388e92916202415486e1044e) (q (ReplayFast.packedGroup 3 0x75c05c8c2e800700d463a80030b66006a001c0170036000c00380eb0236495c0748009000a023c02a90a68013000400b800701d6000c92b80e9071a046c00480e50cbe051406d83a5008e03dc070808e8013002c004801b001a004c00080170056038c2d685b10b66003c008838d002a04dc07c8127020255a407d4015811e55a40454013801a005c004801b028e003e2d685b10b6603acab480fe801b000400d803100020134006800f12c6006a007c001009a00ac1e5800b022a05ac2b2800f015e4b941979134801f00040158115009a003606f846680170004015800d015e49142a58019022a002c026400da48a) (ReplayFast.packedGroup 0 0x6000406180010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34319 : (runProg 6 (evenMask 217) (s34319,get4 s34319 0) p34319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h91 h94 h96 h103 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z7535,(R u1 Z4 1)⟩,⟨(R Z915 u114 114),Z4508,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z1797 103),Z5680,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6537 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z165 68),Z3633,(R Z7851 u64 64),(R u68 Z165 68)⟩,⟨Z1115,Z4702,Z1115,Z1115⟩,⟨Z1972,(R Z5838 u114 114),Z1972,Z1972⟩,⟨(R u117 Z2743 117),Z6797,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5180 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2177 106),Z6070,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2908,(R Z7052 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z680 78),Z4250,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1495 u94 94),Z5389,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2362,Z6306,Z2362,Z2362⟩,⟨(R Z3075 u64 64),Z7298,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3418,Z7641,(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4621,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5698,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z6574,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3690,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,Z4732,Z1146,Z1146⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5854 u114 114),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u53 Z2760 53),Z6876,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3884,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1335 u94 94),Z5226,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2219,(R Z6130 u94 94),Z2219,Z2219⟩,⟨(R u121 Z2932 121),(R Z7106 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4294,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1581 96),(R Z5406 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u106 Z2391 106),Z6358,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7423,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3500,(R Z7688 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4652 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z5799,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2684,(R Z6650 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u78 Z262 78),Z3756,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1180,Z5087,Z1180,Z1180⟩,⟨(R u103 Z2062 103),(R Z5914 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2833 117),(R Z6922 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4154,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),Z5285,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2266 u42 42),(R Z6193 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2948 57),(R Z7169 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4390,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u96 Z1651 96),(R Z5553 u114 114),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u47 Z2456 47),Z6414,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨(R Z3207 u94 94),(R (R Z7452 u64 64) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3581,(R (R Z7762 u64 64) u94 94),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z4674 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5820,Z1937,Z1937⟩,⟨(R Z2718 u114 114),Z6717,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3803,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),Z5163,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6014,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2883 u64 64),(R Z6981 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4188,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5312,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2285,(R Z6254 u94 94),Z2285,Z2285⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4480,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),Z5570,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2498,Z6478,Z2498,Z2498⟩,⟨(R u96 Z3303 96),(R Z7500 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z7560 u64 64),(R u1 Z9 1)⟩,⟨Z940,Z4592,Z940,Z940⟩,⟨Z1805,Z5685,Z1805,Z1805⟩,⟨Z2582,(R Z6545 u94 94),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z169 68),Z3641,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1124 u94 94),Z4708,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z5842 u114 114),Z1976,Z1976⟩,⟨(R u117 Z2748 117),(R Z6819 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5184,Z1288,Z1288⟩,⟨(R u106 Z2182 106),Z6086,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2914 57),Z7071,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4268,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1499,Z5394,Z1499,Z1499⟩,⟨(R u78 Z2378 78),Z6316,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3090,(R Z7352 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3430,(R Z7648 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4629,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z5704,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R Z6598 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z214 65),Z3696,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,Z5070,Z1154,Z1154⟩,⟨Z2046,(R Z5859 u114 114),Z2046,Z2046⟩,⟨(R u117 Z2781 117),Z6884,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z3950 u114 114),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1339 u94 94),Z5232,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R u121 Z2936 121),Z7119,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4302,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1588 96),Z5411,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 Z2402 47),Z6370,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7429,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R Z7704 u64 64),Z88⟩,⟨Z1018,Z4658,Z1018,Z1018⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5804 u114 114),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2692,Z6660,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z269 78),Z3778,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1189,Z5112,Z1189,Z1189⟩,⟨Z2067,Z5966,Z2067,Z2067⟩,⟨(R u117 Z2843 117),Z6935,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4162,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),Z5291,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2270 106),Z6214,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2955 57),Z7179,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4396,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5558,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u47 Z2463 47),Z6430,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R Z3233 u64 64),Z7461,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z7789,(R u4 Z153 4)⟩,⟨Z1087,(R Z4682 u114 114),Z1087,Z1087⟩,⟨Z1948,(R Z5826 u114 114),Z1948,Z1948⟩,⟨(R u53 Z2728 53),Z6734,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3809,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1223 96),Z5167,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2894,(R Z7008 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z590 68),Z4218,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1431 96),(R Z5334 u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 Z2299 47),Z6266,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u121 Z3028 121),(R (R Z7256 u64 64) u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z864,Z4486,Z864,Z864⟩,⟨(R u106 Z1740 106),Z5583,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2502 u111 111),(R Z6493 u94 94),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨(R u96 Z3309 96),Z7510,(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,Z7576,(R u1 Z13 1)⟩,⟨(R u91 Z948 91),Z4602,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z5689,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,(R Z6553 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z173 68),Z3647,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1128 u94 94),Z4719,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2013 103),Z5846,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2752 117),(R Z6838 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,Z5190,Z1300,Z1300⟩,⟨(R u106 Z2186 106),Z6102,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2920 57),(R Z7081 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4285,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1518,Z5398,Z1518,Z1518⟩,⟨(R u78 Z2383 78),Z6330,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3098,(R Z7394 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R Z7659 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4638,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5790 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,Z6614,Z2672,Z2672⟩⟩,⟨⟨Z228,Z3729,Z228,Z228⟩,⟨Z1161,Z5076,Z1161,Z1161⟩,⟨(R Z2054 u39 39),Z5864,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2788 117),Z6902,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4122,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1373 91),Z5250,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2239,(R Z6166 u64 64),Z2239,Z2239⟩,⟨(R u121 Z2940 121),(R Z7128 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4308,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u96 Z1637 96),Z5416,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6386,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3177,Z7435,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,(R Z7733 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4664,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨Z2701,(R Z6672 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u15 Z289 15),Z3784,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1203 u32 32),Z5131,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2073,Z5982,Z2073,Z2073⟩,⟨(R u117 Z2847 117),Z6941,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4169,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,Z5295,Z1410,Z1410⟩,⟨Z2274,(R Z6232 u64 64),Z2274,Z2274⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7190,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4408,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1659,Z5562,Z1659,Z1659⟩,⟨Z2472,(R Z6448 u64 64),Z2472,Z2472⟩,⟨(R Z3261 u111 111),Z7472,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,(R Z7807 u64 64),(R u4 Z157 4)⟩,⟨Z1098,(R Z4690 u114 114),Z1098,Z1098⟩,⟨Z1961,Z5830,Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z6756,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3828,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1231,Z5171,Z1231,Z1231⟩,⟨(R u106 Z2164 106),Z6042,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2900,Z7023,Z2900,Z2900⟩⟩,⟨⟨(R u15 Z615 15),(R Z4230 u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1439 96),Z5355,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2344 u111 111),Z6286,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7268,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z885,(R Z4490 u114 114),Z885,Z885⟩,⟨Z1765,Z5672,Z1765,Z1765⟩,⟨Z2506,Z6510,Z2506,Z2506⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R Z7596 u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z4611,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),(R Z5693 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R (R Z6565 u64 64) u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3674,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,Z4728,Z1134,Z1134⟩,⟨(R (R u103 Z2025 103) u111 111),Z5850,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u53 Z2756 53),Z6852,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3880,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,Z5205,Z1311,Z1311⟩,⟨(R u47 Z2194 47),Z6118,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2928 57),Z7089,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4289 u114 114),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1568,Z5402,Z1568,Z1568⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z6348 u64 64),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3102,(R Z7401 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,(R Z7677 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z4647,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,Z5794,Z1865,Z1865⟩,⟨Z2677,Z6630,Z2677,Z2677⟩⟩,⟨⟨Z251,Z3737,Z251,Z251⟩,⟨Z1176,(R Z5082 u114 114),Z1176,Z1176⟩,⟨(R u103 Z2058 103),Z5868,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2810 53),Z6908,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4128,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1381 91),Z5277,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2248,Z6178,Z2248,Z2248⟩,⟨(R u121 Z2944 121),(R Z7144 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4376,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1641 96),Z5525,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6402,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R Z3182 u64 64),(R Z7444 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,(R (R Z7747 u64 64) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z4670,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1929,Z5816,Z1929,Z1929⟩,⟨(R Z2714 u114 114),(R Z6688 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3795,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),Z5137,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2869,(R Z6949 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z574 68),Z4182,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),Z5306,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2280 106),Z6242,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3000 57),Z7198,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4417,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1700 65),(R Z5566 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2494,Z6462,Z2494,Z2494⟩,⟨Z3298,(R Z7482 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3601,(R Z7836 u64 64),(R u68 Z161 68)⟩,⟨Z1103,Z4695,Z1103,Z1103⟩,⟨Z1966,Z5834,Z1966,Z1966⟩,⟨(R u117 Z2739 117),Z6787,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3837,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5176,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2173 106),Z6054,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2904,(R Z7030 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z634 78),Z4238,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨Z3052,Z7285,Z3052,Z3052⟩⟩,⟨⟨Z901,Z4498,Z901,Z901⟩,⟨(R Z1790 u39 39),Z5676,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3331,(R Z7523 u94 94),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7537,(R u1 Z5 1)⟩,⟨(R Z916 u114 114),Z4510,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1799,(R Z5681 u114 114),Z1799,Z1799⟩,⟨Z2576,(R Z6538 u94 94),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z166 68),Z3635,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,Z4704,Z1118,Z1118⟩,⟨Z1973,(R Z5839 u114 114),Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z6800,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3860,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5181 u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2178 106),Z6074,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2909,(R Z7067 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z682 78),Z4251,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1496 u94 94),Z5390,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6309 u94 94),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3084,(R Z7306 u64 64),Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3420,(R Z7642 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4622,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z5699,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z6578,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z208 65),Z3691,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1149,Z5057,Z1149,Z1149⟩,⟨Z2030,(R Z5855 u114 114),Z2030,Z2030⟩,⟨(R u53 Z2761 53),(R Z6877 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3886,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1336 u94 94),Z5227,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,Z6134,Z2224,Z2224⟩,⟨(R u121 Z2933 121),Z7107,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4295,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1583 96),(R Z5407 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6361 u94 94),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7424 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3501,(R Z7693 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4653,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),Z5800,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2689,(R Z6652 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z263 78),Z3763,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1181,Z5106,Z1181,Z1181⟩,⟨(R u103 Z2064 103),Z5954,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2834 117),Z6923,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,⟨(R u91 Z1388 91),Z5288,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2267,Z6202,Z2267,Z2267⟩,⟨(R u57 Z2950 57),(R Z7172 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4391,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u96 Z1652 96),Z5555,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u47 Z2458 47),Z6418,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨(R Z3208 u94 94),Z7456,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3582,(R Z7764 u94 94),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),(R Z4676 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z5821,Z1939,Z1939⟩,⟨(R u53 Z2721 53),Z6719,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3805,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),Z5164,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6022,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2885 u64 64),(R Z6991 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4190,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5331,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2287,Z6258,Z2287,Z2287⟩,⟨(R u57 Z3013 57),(R Z7247 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4482,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1736 u42 42),Z5571,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2499,Z6486,Z2499,Z2499⟩,⟨(R u96 Z3305 96),Z7501,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R Z7563 u64 64),(R u1 Z10 1)⟩,⟨(R Z941 u27 27),Z4594,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z1808 103),Z5686,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2583,(R Z6546 u94 94),Z2583,Z2583⟩⟩,⟨⟨(R u68 Z170 68),Z3642,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,Z4714,Z1125,Z1125⟩,⟨(R u103 Z2007 103),Z5843,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2749 117),Z6820,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1290,Z5185,Z1290,Z1290⟩,⟨(R u106 Z2183 106),Z6094,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2916 57),(R Z7072 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4278,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1505,Z5395,Z1505,Z1505⟩,⟨(R u106 Z2379 106),Z6318,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3095,(R Z7353 u94 94),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,(R Z7650 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4630,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5706,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z6602,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z218 65),Z3725,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,Z5071,Z1155,Z1155⟩,⟨(R Z2051 u39 39),(R Z5860 u114 114),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2782 117),Z6886,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3954,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1340 u94 94),Z5233,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2236 u111 111),Z6150,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2937 121),Z7124,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4303,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u91 Z1592 91),Z5412,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2404 47),Z6374,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7432,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,(R Z7722 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4659,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5806 u114 114),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2697,Z6666,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z274 78),Z3780,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1192,Z5114,Z1192,Z1192⟩,⟨Z2070,Z5970,Z2070,Z2070⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6936 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4163,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1392 91),(R Z5292 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2271 106),Z6218,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2973 121),(R Z7187 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4398 u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5559,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2465,Z6434,Z2465,Z2465⟩,⟨(R Z3258 u111 111),Z7462,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3587,(R Z7790 u64 64),(R u4 Z154 4)⟩,⟨Z1088,(R Z4683 u114 114),Z1088,Z1088⟩,⟨Z1949,(R Z5827 u114 114),Z1949,Z1949⟩,⟨(R u53 Z2729 53),Z6736,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1224,Z5168,Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2895,(R Z7015 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z592 68),Z4220,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),Z5337,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2306 47),Z6270,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7261,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z875,Z4487,Z875,Z875⟩,⟨(R u106 Z1743 106),Z5584,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2503 u111 111),(R Z6494 u94 94),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨(R u96 Z3310 96),(R Z7511 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,(R Z7577 u64 64),(R u1 Z14 1)⟩,⟨(R u91 Z952 91),Z4604,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1825 4),Z5690,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R Z6554 u94 94),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z174 68),Z3649,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,Z4720,Z1129,Z1129⟩,⟨(R u103 Z2016 103),Z5847,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2753,(R Z6839 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5191,Z1302,Z1302⟩,⟨(R u106 Z2187 106),Z6106,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2922 57),Z7083,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4286,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5399,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2384 78),Z6334,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3099,Z7398,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,Z7661,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4642,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z5791,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,Z6622,Z2673,Z2673⟩⟩,⟨⟨Z244,Z3730,Z244,Z244⟩,⟨Z1163,Z5079,Z1163,Z1163⟩,⟨(R Z2055 u39 39),Z5865,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2789 117),Z6905,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4125,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1375 91),Z5251,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2240 u111 111),(R Z6168 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2941 121),(R Z7133 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4310,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1638 96),Z5417,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6394,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨(R Z3179 u64 64),Z7438,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R Z7737 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),Z4665,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,Z5813,Z1925,Z1925⟩,⟨Z2709,Z6674,Z2709,Z2709⟩⟩,⟨⟨(R Z304 u39 39),Z3787,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1204 u32 32),Z5134,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2076,Z5986,Z2076,Z2076⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6942,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4174,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5296,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2276,Z6234,Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7191,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4412,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u1 Z1663 1),Z5563,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z6450,Z2491,Z2491⟩,⟨(R Z3263 u111 111),(R Z7473 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,(R Z7814 u64 64),(R u4 Z158 4)⟩,⟨Z1099,(R Z4691 u114 114),Z1099,Z1099⟩,⟨Z1962,Z5831,Z1962,Z1962⟩,⟨(R u53 Z2736 53),Z6758,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3829,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z5172 u114 114),Z1235,Z1235⟩,⟨(R u106 Z2166 106),Z6044,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2901,(R Z7026 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z631 78),Z4233,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z5356,Z1447,Z1447⟩,⟨(R Z2345 u111 111),(R Z6290 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7277 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z887,(R Z4492 u114 114),Z887,Z887⟩,⟨(R Z1787 u39 39),Z5673,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2507,Z6514,Z2507,Z2507⟩,⟨Z3321,Z7520,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R Z7629 u64 64),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),Z4614,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1833 4),(R Z5694 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,(R (R Z6566 u64 64) u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z186 1),Z3675,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,Z4729,Z1135,Z1135⟩,⟨(R u103 Z2026 103),Z5851,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2757 53),(R Z6855 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,Z5206,Z1313,Z1313⟩,⟨(R u47 Z2196 47),Z6122,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2929 57),Z7091,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4290 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u15 Z1569 15),(R Z5403 u114 114),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2388,Z6350,Z2388,Z2388⟩,⟨Z3103,(R Z7410 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R Z7681 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4648,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5795,Z1871,Z1871⟩,⟨Z2678,Z6634,Z2678,Z2678⟩⟩,⟨⟨(R Z253 u14 14),Z3739,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1177,Z5083,Z1177,Z1177⟩,⟨(R u103 Z2059 103),Z5870,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2817 53),Z6913,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4134,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1384 91),Z5278,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2259,Z6182,Z2259,Z2259⟩,⟨(R u121 Z2945 121),(R Z7151 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4386,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u96 Z1642 96),Z5530,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6406,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3183,(R Z7447 u94 94),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3563,(R (R Z7753 u64 64) u94 94),(R u4 Z143 4)⟩,⟨(R u117 Z1062 117),Z4671,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R Z5817 u114 114),Z1931,Z1931⟩,⟨(R Z2715 u114 114),Z6694,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨(R u96 Z1210 96),Z5157,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R Z6958 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z577 68),Z4184,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5309,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2281 106),Z6246,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3001 57),(R Z7201 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5567,Z1706,Z1706⟩,⟨Z2495,Z6466,Z2495,Z2495⟩,⟨(R u96 Z3299 96),(R Z7485 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,(R Z7839 u64 64),(R u68 Z162 68)⟩,⟨Z1105,Z4697,Z1105,Z1105⟩,⟨Z1968,Z5835,Z1968,Z1968⟩,⟨(R u117 Z2740 117),Z6789,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5177,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2174 106),Z6058,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2905,(R Z7033 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z635 78),Z4242,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1471,Z5382,Z1471,Z1471⟩,⟨Z2350,Z6301,Z2350,Z2350⟩,⟨Z3072,(R Z7286 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z911,Z4502,Z911,Z911⟩,⟨(R Z1791 u39 39),Z5677,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6532 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,(R Z7525 u94 94),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R Z7538 u64 64),(R u1 Z7 1)⟩,⟨Z917,Z4512,Z917,Z917⟩,⟨(R u103 Z1802 103),Z5683,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2579,(R Z6541 u94 94),Z2579,Z2579⟩⟩,⟨⟨(R u68 Z167 68),Z3637,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,Z4705,Z1121,Z1121⟩,⟨Z1974,(R Z5840 u114 114),Z1974,Z1974⟩,⟨(R u117 Z2745 117),(R Z6805 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5182 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2180 106),Z6078,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2910,Z7068,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z683 78),Z4258,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1497 u94 94),Z5392,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u106 Z2375 106),(R Z6310 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3086,(R Z7319 u64 64),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3422,(R Z7643 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4624,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5701,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z6582,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z212 65),Z3692,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,Z5068,Z1151,Z1151⟩,⟨Z2042,(R Z5856 u114 114),Z2042,Z2042⟩,⟨(R u53 Z2762 53),(R Z6880 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3907,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1337 u94 94),Z5228,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2225,Z6138,Z2225,Z2225⟩,⟨(R u121 Z2934 121),(R Z7108 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4296,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5408,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6362 u94 94),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7425,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,(R Z7695 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4656,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z5801,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2690,Z6654,Z2690,Z2690⟩⟩,⟨⟨Z264,Z3775,Z264,Z264⟩,⟨Z1182,Z5107,Z1182,Z1182⟩,⟨(R u103 Z2065 103),Z5958,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6931 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4159,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),Z5289,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2268 u42 42),Z6206,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2951 57),Z7173,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4392,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5556,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u47 Z2459 47),Z6422,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3209 u94 94),Z7457,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3583,(R (R Z7765 u64 64) u94 94),(R u4 Z150 4)⟩,⟨Z1076,(R Z4678 u114 114),Z1076,Z1076⟩,⟨Z1942,Z5822,Z1942,Z1942⟩,⟨(R u53 Z2724 53),(R Z6721 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),Z5165,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),(R Z6026 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2891,(R (R Z7000 u64 64) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z587 68),Z4198,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5332,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2293,Z6260,Z2293,Z2293⟩,⟨(R u121 Z3026 121),(R Z7248 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4484,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1737 u42 42),(R Z5576 u114 114),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2500,(R Z6490 u64 64),Z2500,Z2500⟩,⟨(R u96 Z3306 96),(R Z7502 u94 94),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R Z7566 u64 64),(R u1 Z11 1)⟩,⟨(R Z942 u27 27),Z4596,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1815,(R Z5687 u114 114),Z1815,Z1815⟩,⟨Z2585,(R Z6549 u94 94),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z171 68),Z3644,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1126 u94 94),Z4717,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2009 103),Z5844,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2750 117),Z6827,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3873,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1294,Z5186,Z1294,Z1294⟩,⟨(R u106 Z2184 106),(R Z6098 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2917 57),Z7076,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4280,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1507,Z5396,Z1507,Z1507⟩,⟨(R u106 Z2380 106),Z6322,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3096,(R (R Z7361 u64 64) u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R (R Z7651 u64 64) u94 94),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4632,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5707,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,Z6606,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z219 65),Z3726,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,Z5072,Z1158,Z1158⟩,⟨(R Z2052 u39 39),(R Z5861 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2783 117),(R Z6900 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3970,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1370 91),Z5234,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2237 u111 111),Z6154,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2938 121),Z7126,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4306,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1594,Z5414,Z1594,Z1594⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6378,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,(R Z7729 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4660,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z5808,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2698,(R Z6669 u64 64),Z2698,Z2698⟩⟩,⟨⟨Z277,Z3782,Z277,Z277⟩,⟨Z1195,Z5129,Z1195,Z1195⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨(R u117 Z2845 117),Z6937,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4164,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1393 91),Z5293,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2272 106),Z6226,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7188,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4404,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1657 96),(R Z5560 u114 114),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2467,Z6442,Z2467,Z2467⟩,⟨Z3259,Z7464,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3589,(R Z7793 u64 64),(R u4 Z155 4)⟩,⟨Z1090,(R Z4686 u114 114),Z1090,Z1090⟩,⟨Z1954,Z5828,Z1954,Z1954⟩,⟨(R u53 Z2731 53),(R Z6747 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3826,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),Z5169,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),Z6038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,(R Z7021 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z595,Z4222,Z595,Z595⟩,⟨(R u96 Z1433 96),Z5339,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2320,Z6274,Z2320,Z2320⟩,⟨(R u121 Z3036 121),(R Z7264 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z879,Z4488,Z879,Z879⟩,⟨(R u106 Z1749 106),Z5585,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2504 u111 111),Z6502,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3311,(R Z7512 u94 94),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7586,(R u1 Z15 1)⟩,⟨(R u91 Z954 91),Z4606,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),Z5691,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,(R Z6561 u94 94),Z2635,Z2635⟩⟩,⟨⟨Z175,Z3651,Z175,Z175⟩,⟨Z1130,Z4722,Z1130,Z1130⟩,⟨(R u103 Z2022 103),Z5848,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2754 53),(R Z6842 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5192,Z1305,Z1305⟩,⟨(R u106 Z2188 106),Z6110,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2926 57),Z7086,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4287,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨(R u106 Z2385 106),Z6342,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3100,Z7399,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R Z7666 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4644,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z5792,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2674,(R Z6626 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R Z249 u14 14),Z3732,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1165,Z5080,Z1165,Z1165⟩,⟨Z2056,Z5866,Z2056,Z2056⟩,⟨(R u53 Z2807 53),Z6906,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4126,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1377 91),Z5256,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2241 u111 111),Z6170,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2942 121),(R Z7135 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4312,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1639 96),Z5523,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u47 Z2413 47),(R Z6398 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3180 u64 64),Z7442,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,(R Z7739 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),Z4666,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1926,Z5814,Z1926,Z1926⟩,⟨Z2710,Z6682,Z2710,Z2710⟩⟩,⟨⟨Z310,Z3789,Z310,Z310⟩,⟨Z1205,Z5135,Z1205,Z1205⟩,⟨Z2082,(R Z5989 u94 94),Z2082,Z2082⟩,⟨Z2859,(R Z6945 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),Z4175,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5297,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2278,Z6236,Z2278,Z2278⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7192 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4414,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2492,(R Z6453 u94 94),Z2492,Z2492⟩,⟨(R u96 Z3294 96),Z7475,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3595,(R Z7817 u64 64),(R u68 Z159 68)⟩,⟨Z1100,(R Z4692 u114 114),Z1100,Z1100⟩,⟨Z1963,Z5832,Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z6760,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3830,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5174,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2169 106),Z6046,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2902,Z7027,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z632 78),Z4234,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1450,Z5360,Z1450,Z1450⟩,⟨Z2346,(R Z6292 u64 64),Z2346,Z2346⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7279,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z888,Z4493,Z888,Z888⟩,⟨(R Z1788 u39 39),(R Z5674 u114 114),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6518,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R Z7521 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R Z7632 u64 64),(R u65 Z21 65)⟩,⟨Z966,Z4618,Z966,Z966⟩,⟨(R u4 Z1834 4),(R Z5695 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R (R Z6568 u64 64) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3677,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨(R (R u103 Z2027 103) u111 111),Z5852,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u53 Z2758 53),(R Z6862 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z436,Z3882,Z436,Z436⟩,⟨Z1316,Z5207,Z1316,Z1316⟩,⟨Z2198,Z6126,Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z7093,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4291 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u15 Z1573 15),(R Z5404 u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u78 Z2389 78),Z6353,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3104,Z7411,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3496,(R Z7684 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4649 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5796 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2681,Z6638,Z2681,Z2681⟩⟩,⟨⟨(R Z254 u14 14),Z3741,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1178,Z5085,Z1178,Z1178⟩,⟨(R u103 Z2060 103),Z5871,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2819 53),(R Z6916 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4135,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1385 91),Z5282,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2261,Z6186,Z2261,Z2261⟩,⟨Z2946,(R Z7157 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4388,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u96 Z1649 96),Z5531,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,(R Z6409 u94 94),Z2454,Z2454⟩,⟨Z3205,(R Z7448 u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R Z7754 u94 94),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z4672,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1933,Z5818,Z1933,Z1933⟩,⟨(R Z2716 u114 114),(R Z6698 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3800,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1212,(R Z5159 u114 114),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6006,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2880 u64 64),(R Z6970 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4185,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),Z5310,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2282 106),Z6250,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3002 57),(R Z7214 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4420,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5568,Z1712,Z1712⟩,⟨Z2496,Z6470,Z2496,Z2496⟩,⟨(R u96 Z3300 96),(R Z7488 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R Z7842 u64 64),(R u68 Z163 68)⟩,⟨Z1108,Z4698,Z1108,Z1108⟩,⟨Z1970,Z5836,Z1970,Z1970⟩,⟨(R u117 Z2741 117),(R Z6792 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5178 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2175 106),(R Z6061 u94 94),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2906,(R Z7036 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z651 u79 79),Z4246,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1472,Z5383,Z1472,Z1472⟩,⟨Z2351,Z6302,Z2351,Z2351⟩,⟨(R Z3073 u64 64),(R Z7292 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z913 u114 114),Z4504,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1793,Z5678,Z1793,Z1793⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6533 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R Z7527 u94 94),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R Z7556 u64 64),(R u1 Z8 1)⟩,⟨(R Z938 u27 27),Z4590,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z1803 103),Z5684,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2581,(R Z6542 u94 94),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z168 68),Z3639,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1123 u94 94),Z4706,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z5841 u114 114),Z1975,Z1975⟩,⟨(R u117 Z2747 117),(R Z6817 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5183,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2181 106),Z6082,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2911,Z7070,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z685 78),Z4266,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1498 u94 94),Z5393,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2376,Z6314,Z2376,Z2376⟩,⟨Z3088,(R Z7342 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3424,(R Z7644 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4626 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z5703,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6594,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z3694,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,Z5069,Z1153,Z1153⟩,⟨Z2044,(R Z5858 u114 114),Z2044,Z2044⟩,⟨(R u53 Z2763 53),(R Z6883 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3943,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1338,Z5231,Z1338,Z1338⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R u121 Z2935 121),(R Z7117 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4298,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5409,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u78 Z2394 78),Z6366,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7426,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,(R (R Z7696 u64 64) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4657,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5802 u114 114),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2691,Z6658,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z268 78),Z3776,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1186,Z5108,Z1186,Z1186⟩,⟨(R u103 Z2066 103),Z5962,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2836 117),Z6934,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4161,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1390 91),Z5290,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2269 106),Z6210,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2953 57),(R Z7178 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,Z4393,Z758,Z758⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5557,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u47 Z2461 47),Z6426,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3211,(R Z7460 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3585,(R (R Z7768 u64 64) u94 94),(R u4 Z152 4)⟩,⟨Z1081,(R Z4679 u114 114),Z1081,Z1081⟩,⟨Z1945,(R Z5824 u114 114),Z1945,Z1945⟩,⟨(R u53 Z2725 53),(R Z6730 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3808,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R Z5166 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),(R Z6028 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z7005,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z589 68),Z4206,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1429 91),Z5333,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R u121 Z3027 121),(R Z7253 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z859,Z4485,Z859,Z859⟩,⟨(R Z1738 u42 42),Z5580,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2501 u111 111),(R Z6492 u64 64),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨(R u96 Z3308 96),Z7503,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7567,(R u1 Z12 1)⟩,⟨(R Z943 u27 27),(R Z4598 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨Z2613,(R Z6550 u94 94),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z172 68),Z3645,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1127 u94 94),Z4718,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2010 103),Z5845,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2751 117),(R Z6828 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,Z5189,Z1299,Z1299⟩,⟨(R u106 Z2185 106),(R Z6100 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2918 57),Z7080,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4282,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1509,(R Z5397 u114 114),Z1509,Z1509⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6326,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3097,(R Z7369 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,Z7656,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4634,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5789,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z6610,Z2671,Z2671⟩⟩,⟨⟨Z225,Z3727,Z225,Z225⟩,⟨Z1160,Z5074,Z1160,Z1160⟩,⟨(R Z2053 u39 39),(R Z5862 u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2787 117),Z6901,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3971,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1372 91),Z5249,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2238 u111 111),Z6162,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7127 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4307,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u47 Z2407 47),Z6382,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3158,(R Z7434 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,(R Z7732 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4662,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z5810,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2700,(R Z6670 u64 64),Z2700,Z2700⟩⟩,⟨⟨Z281,Z3783,Z281,Z281⟩,⟨Z1198,Z5130,Z1198,Z1198⟩,⟨Z2072,Z5978,Z2072,Z2072⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6940,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4166 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z5294,Z1394,Z1394⟩,⟨Z2273,(R Z6230 u64 64),Z2273,Z2273⟩,⟨(R u121 Z2976 121),Z7189,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4406,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5561,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2469,(R Z6446 u64 64),Z2469,Z2469⟩,⟨(R Z3260 u111 111),Z7466,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,(R Z7796 u64 64),(R u4 Z156 4)⟩,⟨Z1093,(R Z4689 u114 114),Z1093,Z1093⟩,⟨Z1959,Z5829,Z1959,Z1959⟩,⟨(R u53 Z2732 53),Z6749,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),Z5170,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2163 106),Z6040,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2898,Z7022,Z2898,Z2898⟩⟩,⟨⟨Z599,Z4226,Z599,Z599⟩,⟨(R u96 Z1438 96),Z5354,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2342 u111 111),Z6278,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 Z3037 121),Z7266,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z882,(R Z4489 u114 114),Z882,Z882⟩,⟨(R Z1761 u114 114),Z5586,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2505 u111 111),Z6506,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3317,Z7513,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R Z7587 u64 64),(R u1 Z16 1)⟩,⟨Z956,Z4610,Z956,Z956⟩,⟨(R u4 Z1828 4),Z5692,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R Z6562 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z176 1),Z3671,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1131,Z4726,Z1131,Z1131⟩,⟨(R (R u103 Z2024 103) u111 111),Z5849,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u53 Z2755 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3879,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,(R Z5202 u114 114),Z1310,Z1310⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z7087,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4288,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1567 15),Z5401,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u106 Z2386 106),(R Z6346 u64 64),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3101,Z7400,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7672 u64 64),Z35⟩,⟨(R u68 Z1002 68),Z4646,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5793,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2675,(R Z6628 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R Z250 u14 14),Z3733,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1172,Z5081,Z1172,Z1172⟩,⟨(R u103 Z2057 103),Z5867,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2808 53),(R Z6907 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4127,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1379 91),Z5257,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,Z6174,Z2242,Z2242⟩,⟨(R u121 Z2943 121),(R (R Z7136 u64 64) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4374,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 Z1640 96),Z5524,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6400 u64 64),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3181 u64 64),(R Z7443 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R (R Z7740 u64 64) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z4668,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z5815,Z1928,Z1928⟩,⟨(R Z2713 u114 114),(R Z6686 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u103 Z323 103),Z3794,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1207 u32 32),Z5136,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R Z5990 u94 94),Z2083,Z2083⟩,⟨Z2866,Z6947,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z566 4),Z4178,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5302 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2279 106),Z6238,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2999,Z7193,Z2999,Z2999⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4416,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1692 65),Z5565,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,(R Z6454 u94 94),Z2493,Z2493⟩,⟨(R u96 Z3297 96),(R Z7478 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3596,(R Z7829 u64 64),(R u68 Z160 68)⟩,⟨Z1101,Z4693,Z1101,Z1101⟩,⟨Z1965,Z5833,Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z6785,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3833,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5175,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2171 106),Z6050,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2903,Z7029,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z633 78),Z4236,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1469,Z5361,Z1469,Z1469⟩,⟨(R Z2347 u111 111),Z6294,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7282 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z895,Z4496,Z895,Z895⟩,⟨Z1789,Z5675,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6526,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3325,(R Z7522 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7633 u94 94),(R u65 Z22 65)⟩,⟨Z970,Z4620,Z970,Z970⟩,⟨(R u4 Z1836 4),(R Z5697 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6570,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3679,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1138,Z4731,Z1138,Z1138⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5853 u114 114),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u53 Z2759 53),(R Z6873 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,⟨Z1328,Z5223,Z1328,Z1328⟩,⟨(R u47 Z2207 47),(R Z6129 u94 94),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2931 121),(R Z7094 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4293,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5405 u114 114),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u78 Z2390 78),Z6354,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7422 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,(R Z7687 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4650 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5798,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2683,Z6646,Z2683,Z2683⟩⟩,⟨⟨Z257,Z3749,Z257,Z257⟩,⟨Z1179,Z5086,Z1179,Z1179⟩,⟨(R u103 Z2061 103),Z5872,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2821 53),Z6917,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4142,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),Z5284,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2264 u42 42),Z6190,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2947 57),(R Z7162 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4389,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1650 96),Z5551,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u47 Z2455 47),(R Z6410 u94 94),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R Z3206 u94 94),(R Z7451 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3568,(R (R Z7758 u64 64) u94 94),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R Z4673 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z5819,Z1935,Z1935⟩,⟨Z2717,(R Z6710 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z339 4),Z3801,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),Z5162,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6010,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2881 u64 64),(R Z6972 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4186,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1424 91),Z5311,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2284 106),(R Z6253 u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3010 57),(R Z7226 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5569,Z1724,Z1724⟩,⟨Z2497,Z6474,Z2497,Z2497⟩,⟨Z3301,(R Z7491 u94 94),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,(R Z7845 u64 64),(R u68 Z164 68)⟩,⟨Z1114,Z4701,Z1114,Z1114⟩,⟨Z1971,Z5837,Z1971,Z1971⟩,⟨(R u117 Z2742 117),(R Z6796 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3858,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5179 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2176 106),(R Z6062 u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2907,Z7038,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z679 78),Z4249,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1473,Z5387,Z1473,Z1473⟩,⟨Z2356,Z6304,Z2356,Z2356⟩,⟨(R Z3074 u64 64),(R Z7297 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4506,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z1796 103),Z5679,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6534 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R (R Z7530 u64 64) u94 94),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34319 ok34319)
